"""R10F: write one queue manifest q_0000_c_<tag>.json with several Lean jobs, run one after another by the scheduler's
runner (same job format as r10f_queue.py / r10f_queue_batch.py). Modules are paths below Top/ without `.lean`, at the
top level (R10FOrdBase17) or in a subdirectory (R10FOrd17/O001).

Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_queue_multi.py TAG MOD1 [MOD2 ...]
The manifest is written to a temporary name first and then renamed.
"""
import json
import os
import sys

BASE = "/Users/janis.klaise/git/collatz/erdos64"
Q = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue"
LEAN = "/Users/janis.klaise/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"


def main():
    tag, mods = sys.argv[1], sys.argv[2:]
    name = "q_0000_c_%s.json" % tag
    assert not any(f.startswith(name) for f in os.listdir(Q)), ("tag used", name)
    jobs = []
    for mod in mods:
        src = "%s/lean/Erdos64/Planar/Top/%s.lean" % (BASE, mod)
        assert os.path.exists(src), src
        olean = "%s/lean/.lake/build/lib/lean/Erdos64/Planar/Top/%s.olean" % (BASE, mod)
        os.makedirs(os.path.dirname(olean), exist_ok=True)
        flat = mod.replace("/", "_")
        jobs.append({
            "tag": "%s_%s" % (tag, flat),
            "cwd": BASE + "/lean",
            "cmd": ["/usr/bin/time", "-l", "/usr/sbin/taskpolicy", "-c", "utility", LEAN, "-o", olean, "-R",
                    BASE + "/lean", src],
            "out": "%s/fullproof/lean/R10F/wd/%s_%s.out" % (BASE, tag, flat),
            "err": "%s/fullproof/lean/R10F/wd/%s_%s.err" % (BASE, tag, flat),
        })
    tmp = os.path.join(Q, ".tmp_" + name)
    with open(tmp, "w") as fh:
        json.dump(jobs, fh, indent=1)
    os.rename(tmp, os.path.join(Q, name))
    print("queued", name, len(jobs), "jobs")


if __name__ == "__main__":
    main()
