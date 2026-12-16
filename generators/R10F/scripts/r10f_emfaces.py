import sys
R3P = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py"
sys.argv = ["x"]
src = open(R3P).read()
sep = "if __name__ == " + chr(39) + "__main__" + chr(39) + ":"
exec(src.rsplit(sep, 1)[0])
for k in [5, 9, 22, 13]:
    t = em.T[k]
    print(k, t["name"], "path", t["path"], "rows", t["rows"], "faces", t["faces"][:6], "outer", t.get("outer"))
