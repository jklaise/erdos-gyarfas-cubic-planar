"""R10F: write one Lean queue manifest q_0000_c_<tag>.json (same format as the earlier r10f manifests).

Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_queue.py TAG MODULE
  TAG    e.g. r10f_ab
  MODULE e.g. R10FTList9 (file lean/Erdos64/Planar/Top/MODULE.lean must exist)
The manifest is written to a temporary name first and then renamed, so the scheduler never reads a partial file.
"""
import json
import os
import sys

BASE = "/Users/janis.klaise/git/collatz/erdos64"
# 2026-12-11: the durable queue of the coordinator (the scratchpad queue was lost in the laptop restart)
Q = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue"
LEAN = "/Users/janis.klaise/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"


def main():
    tag, mod = sys.argv[1], sys.argv[2]
    src = "%s/lean/Erdos64/Planar/Top/%s.lean" % (BASE, mod)
    assert os.path.exists(src), src
    name = "q_0000_c_%s.json" % tag
    assert not any(f.startswith(name) for f in os.listdir(Q)), ("tag used", name)
    job = [{
        "tag": "%s_%s" % (tag, mod),
        "cwd": BASE + "/lean",
        "cmd": ["/usr/bin/time", "-l", "/usr/sbin/taskpolicy", "-c", "utility", LEAN, "-o",
                "%s/lean/.lake/build/lib/lean/Erdos64/Planar/Top/%s.olean" % (BASE, mod), "-R", BASE + "/lean", src],
        "out": "%s/fullproof/lean/R10F/wd/%s_%s.out" % (BASE, tag, mod),
        "err": "%s/fullproof/lean/R10F/wd/%s_%s.err" % (BASE, tag, mod),
    }]
    tmp = os.path.join(Q, ".tmp_" + name)
    with open(tmp, "w") as fh:
        json.dump(job, fh, indent=1)
    os.rename(tmp, os.path.join(Q, name))
    print("queued", name)


if __name__ == "__main__":
    main()
