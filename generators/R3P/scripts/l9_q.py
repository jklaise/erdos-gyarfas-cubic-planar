"""Queue Lean compiles (R3P, 12-10): l9_q.py NAME MOD [MOD ...]
NAME = manifest name without .json (e.g. q_0000_r3p_s10_30 or q_0000_l9a_p001); MOD = path below Erdos64/Planar
without .lean (e.g. L9/LmModel). Tasks run in the given order; out/err go to wd/l9/out/<last part>.out/.err."""
import json, os, shutil, sys

ROOT = "/Users/janis.klaise/git/collatz/erdos64/lean"
LEAN = "/Users/janis.klaise/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9"
Q = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue"


def queue(name, mods, outdir=None):
    outdir = outdir or f"{W}/out"
    os.makedirs(outdir, exist_ok=True)
    tasks = []
    for m in mods:
        b = m.split('/')[-1]
        tasks.append({"tag": "r3p_%s_%s" % (name.split('_', 2)[-1], b), "cwd": ROOT,
                      "cmd": ["/usr/bin/time", "-l", "/usr/sbin/taskpolicy", "-c", "utility", LEAN, "-o",
                              f"{ROOT}/.lake/build/lib/lean/Erdos64/Planar/{m}.olean", "-R", ROOT,
                              f"{ROOT}/Erdos64/Planar/{m}.lean"],
                      "out": f"{outdir}/{b}.out", "err": f"{outdir}/{b}.err"})
    fn = name + ".json"
    os.makedirs(f"{W}/man", exist_ok=True)
    json.dump(tasks, open(f"{W}/man/{fn}", "w"), indent=1)
    shutil.copy(f"{W}/man/{fn}", f"{Q}/{fn}.tmp")
    os.rename(f"{Q}/{fn}.tmp", f"{Q}/{fn}")
    return fn


if __name__ == '__main__':
    print("queued", queue(sys.argv[1], sys.argv[2:]))
