"""R10F: write one queue manifest q_0000_c_<tag>.json with several Lean jobs (modules in a subdirectory of Top/),
run one after another by the scheduler's runner (same job format as r10f_queue.py).

Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_queue_batch.py TAG SUBDIR MOD1 [MOD2 ...]
  TAG     e.g. r10f_ka
  SUBDIR  e.g. R10FC17 (files lean/Erdos64/Planar/Top/SUBDIR/MODk.lean must exist)
The olean directory .lake/build/lib/lean/Erdos64/Planar/Top/SUBDIR is created if missing. The manifest is written to a
temporary name first and then renamed.
"""
import json
import os
import sys

BASE = "/Users/janis.klaise/git/collatz/erdos64"
# 2026-12-11: the durable queue of the coordinator (the scratchpad queue was lost in the laptop restart)
Q = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue"
LEAN = "/Users/janis.klaise/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"


def main():
    tag, sub, mods = sys.argv[1], sys.argv[2], sys.argv[3:]
    name = "q_0000_c_%s.json" % tag
    assert not any(f.startswith(name) for f in os.listdir(Q)), ("tag used", name)
    odir = "%s/lean/.lake/build/lib/lean/Erdos64/Planar/Top/%s" % (BASE, sub)
    os.makedirs(odir, exist_ok=True)
    jobs = []
    for mod in mods:
        src = "%s/lean/Erdos64/Planar/Top/%s/%s.lean" % (BASE, sub, mod)
        assert os.path.exists(src), src
        jobs.append({
            "tag": "%s_%s_%s" % (tag, sub, mod),
            "cwd": BASE + "/lean",
            "cmd": ["/usr/bin/time", "-l", "/usr/sbin/taskpolicy", "-c", "utility", LEAN, "-o",
                    "%s/%s.olean" % (odir, mod), "-R", BASE + "/lean", src],
            "out": "%s/fullproof/lean/R10F/wd/%s_%s_%s.out" % (BASE, tag, sub, mod),
            "err": "%s/fullproof/lean/R10F/wd/%s_%s_%s.err" % (BASE, tag, sub, mod),
        })
    tmp = os.path.join(Q, ".tmp_" + name)
    with open(tmp, "w") as fh:
        json.dump(jobs, fh, indent=1)
    os.rename(tmp, os.path.join(Q, name))
    print("queued", name, len(jobs), "jobs")


if __name__ == "__main__":
    main()
