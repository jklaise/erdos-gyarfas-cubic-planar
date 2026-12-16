"""Write a queue manifest for RP27: rp27_mkman.py <round> <Dir/Module> [<Dir/Module> ...] (paths under
lean/Erdos64/Planar, e.g. HK/S3/RP27Core or Top/RP27PairAt). Format of K21's k21_mkman.py; manifest name
q_0000_c_rp27_<round>.json (written as .tmp, then renamed). The jobs run in the given order."""
import json, sys, os
Q = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd/queue"  # 12-11: durable queue after the laptop restart
L = "/Users/janis.klaise/git/collatz/erdos64/lean"
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27/wd"
BULK = sys.argv[1] == "--bulk"  # 12-11: bulk manifests q_0000_p_rp27g_<round> (sort after R3P's l9 lanes)
if BULK:
    sys.argv.pop(1)
rnd = sys.argv[1]
assert rnd.replace('_', '').isalnum()
jobs = []
for mod in sys.argv[2:]:
    d, m = mod.rsplit('/', 1)
    assert m.replace('_', '').isalnum() and d in ('HK/S3', 'HK/S4', 'HK/S4/P27C', 'HK/S4/N2S', 'HK/S4/N1R17', 'Top', 'Top/P27R', 'Top/N2S', 'Top/PLC17', 'Top/PLB17', 'Top/PLT17', 'Top/PLT17b'), mod
    assert os.path.exists("%s/Erdos64/Planar/%s.lean" % (L, mod)), mod
    tag = "rp27_%s_%s" % (rnd, m)
    jobs.append(dict(tag=tag, cwd=L, cmd=["/usr/bin/time", "-l", "/usr/sbin/taskpolicy", "-c", "utility",
        "/Users/janis.klaise/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean", "-o",
        "%s/.lake/build/lib/lean/Erdos64/Planar/%s.olean" % (L, mod), "-R", L,
        "%s/Erdos64/Planar/%s.lean" % (L, mod)], out="%s/%s.out" % (W, tag), err="%s/%s.err" % (W, tag)))
p = ("%s/q_0000_p_rp27g_%s.json" if BULK else "%s/q_0000_c_rp27_%s.json") % (Q, rnd)
assert not os.path.exists(p) and not os.path.exists(p + ".done")
json.dump(jobs, open(p + ".tmp", "w"), indent=1)
os.rename(p + ".tmp", p)
print(p)
