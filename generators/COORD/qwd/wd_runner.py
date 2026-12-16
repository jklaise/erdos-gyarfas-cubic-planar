"""Watchdog runner (round 10). Runs the tasks of a manifest one at a time. Before each start it waits until
swap free is at least 1024 MB. While a task runs it polls the RSS of the whole process tree every 2 seconds, and it
kills the tree by PID (SIGKILL) when the sum exceeds the limit. One result row per task is appended to the CSV.
Usage: /usr/bin/python3 -I wd_runner.py MANIFEST.json RESULTS.csv LIMIT_KIB
Manifest: a JSON list of {"tag", "cwd", "cmd", "out", "err", "env_extra" (optional)}.
"""
import csv, json, os, re, signal, subprocess, sys, time

SWAP_MIN_MB = 1024.0
# 2026-12-10 (coordinator): macOS keeps swap in use long after memory is free again, so free swap alone blocked
# every task. A task now waits only when free swap is low AND the free-memory level (kern.memorystatus_level,
# percent) is below MEM_MIN_LEVEL.
MEM_MIN_LEVEL = 25
LEAN_PATH = None


def mem_level():
    out = subprocess.run(['sysctl', '-n', 'kern.memorystatus_level'], capture_output=True, text=True).stdout.strip()
    try:
        return int(out)
    except ValueError:
        return -1


def swap_free_mb():
    out = subprocess.run(['sysctl', 'vm.swapusage'], capture_output=True, text=True).stdout
    m = re.search(r'free = ([\d.]+)M', out)
    t = re.search(r'total = ([\d.]+)M', out)
    # No swap in use at all (total 0, e.g. right after a reboot): memory is not under pressure, so the gate passes.
    if t and float(t.group(1)) == 0.0:
        return 1.0e9
    return float(m.group(1)) if m else -1.0


def ps_table():
    out = subprocess.run(['ps', '-axo', 'pid=,ppid=,rss='], capture_output=True, text=True).stdout
    tab = {}
    for line in out.splitlines():
        f = line.split()
        if len(f) == 3:
            tab[int(f[0])] = (int(f[1]), int(f[2]))
    return tab


def tree(root, tab):
    kids = {}
    for pid, (ppid, _) in tab.items():
        kids.setdefault(ppid, []).append(pid)
    out, stack = [], [root]
    while stack:
        p = stack.pop()
        out.append(p)
        stack.extend(kids.get(p, []))
    return out


def run_task(task, limit_kib):
    limit_kib = int(task.get('limit_kib', limit_kib))  # per-task override (coordinator 2026-12-11)
    waited = 0
    while swap_free_mb() < SWAP_MIN_MB and mem_level() < MEM_MIN_LEVEL:
        time.sleep(15)
        waited += 15
    swap_before = swap_free_mb()
    env = dict(os.environ)
    env['PATH'] = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.36.0/bin') + ':' + env.get('PATH', '')
    env['LEAN_PATH'] = LEAN_PATH
    env.update(task.get('env_extra', {}))
    t0 = time.time()
    with open(task['out'], 'w') as fo, open(task['err'], 'w') as fe:
        cmd = list(task['cmd'])
        if os.environ.get('COORD_NOCLAMP') == '1':  # user OK 2026-12-14: no utility clamp (it kept jobs on E-cores)
            for i in range(len(cmd) - 2):
                if cmd[i].endswith('taskpolicy') and cmd[i + 1] == '-c' and cmd[i + 2].lower() == 'utility':
                    cmd = cmd[:i] + cmd[i + 3:]
                    break
        proc = subprocess.Popen(cmd, stdout=fo, stderr=fe, cwd=task['cwd'], env=env)
    peak_tree, peak_one, killed, events = 0, 0, False, []
    while True:
        rc = proc.poll()
        tab = ps_table()
        pids = [p for p in tree(proc.pid, tab) if p in tab]
        total = sum(tab[p][1] for p in pids)
        peak_tree = max(peak_tree, total)
        if pids:
            peak_one = max(peak_one, max(tab[p][1] for p in pids))
        if total > limit_kib and not killed:
            killed = True
            for p in pids:
                try:
                    os.kill(p, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            events.append({'t': round(time.time() - t0, 1), 'tree_kib': total, 'killed_pids': pids})
        if rc is not None:
            break
        time.sleep(2)
    return {'tag': task['tag'], 'exit': proc.returncode, 'killed': killed,
            'peak_tree_kib': peak_tree, 'peak_single_kib': peak_one, 'wall_s': round(time.time() - t0, 1),
            'swap_free_before_mb': swap_before, 'waited_for_swap_s': waited, 'events': events}


def done_ok(task, results):
    """COORD_SKIPDONE=1 (coordinator 2026-12-14): a task is skipped on a rerun only if its olean is newer than its
    source, its .out has no error line and no sorryAx, and its LAST result row has exit 0 and was not killed."""
    cmd = task['cmd']
    try:
        o, src = cmd[cmd.index('-o') + 1], cmd[-1]
    except (ValueError, IndexError):
        return False
    if not (os.path.exists(o) and os.path.exists(src) and os.path.getmtime(o) > os.path.getmtime(src)):
        return False
    try:
        out = open(task['out']).read()
    except OSError:
        return False
    if re.search(r':\d+:\d+: error', out) or 'sorryAx' in out:
        return False
    last = None
    with open(results, newline='') as fh:
        for row in csv.reader(fh):
            if row and row[0] == task['tag']:
                last = row
    return last is not None and last[1] == '0' and last[2] == 'False'


def main():
    global LEAN_PATH
    manifest, results, limit = sys.argv[1], sys.argv[2], int(sys.argv[3])
    LEAN_PATH = subprocess.run(['/Users/janis.klaise/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake', 'env',
                                'printenv', 'LEAN_PATH'], cwd='/Users/janis.klaise/git/collatz/erdos64/lean',
                               capture_output=True, text=True).stdout.strip()
    tasks = json.load(open(manifest))
    new = not os.path.exists(results)
    with open(results, 'a', newline='') as fh:
        w = csv.writer(fh)
        if new:
            w.writerow(['tag', 'exit', 'killed', 'peak_tree_kib', 'peak_single_kib', 'wall_s', 'swap_free_before_mb',
                        'waited_for_swap_s', 'events'])
        for task in tasks:
            if os.environ.get('COORD_SKIPDONE') == '1' and done_ok(task, results):
                print('skip (done) %s' % task['tag'], file=sys.stderr, flush=True)
                continue
            r = run_task(task, limit)
            w.writerow([r['tag'], r['exit'], r['killed'], r['peak_tree_kib'], r['peak_single_kib'], r['wall_s'],
                        round(r['swap_free_before_mb']), r['waited_for_swap_s'], json.dumps(r['events'])])
            fh.flush()
    with open(results + '.done', 'w') as fh:
        fh.write('DONE\n')


if __name__ == '__main__':
    main()
