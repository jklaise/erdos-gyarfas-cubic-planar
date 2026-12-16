"""R10F run 64 (read-only): the row sizes of the 12 size-9 keys in R3P's type model (em.T, the Python mirror of the
Lean types that the Lean checker accepts), against the rows of r10f_size9b.model()."""
import sys

R3P = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py"
_argv = list(sys.argv)
sys.argv = ["x"]
exec(open(R3P).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _argv
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts")
import r10f_size9b as S9  # noqa: E402

T = {t["key"]: t for t in S9.model()}
k0 = 7
print("em.T fields:", sorted(em.T[k0].keys()))
for k in [1, 2, 3, 4, 5, 7, 8, 11, 12, 21, 22, 36]:
    t = em.T[k]
    fs = t["faces"]
    sizes = [len(fs[i]) if hasattr(fs[i], "__len__") else fs[i] for i in t["rows"]]
    print(k, t["name"], "path", len(t["path"]), "row sizes", sizes, "model rows", T[k]["rows"], "OK" if sizes == T[k]["rows"] else "DIFF")
