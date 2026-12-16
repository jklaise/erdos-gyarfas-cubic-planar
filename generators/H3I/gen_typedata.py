#!/usr/bin/env python3
"""Generate lean/Erdos64/Planar/HK/S3/TypeData.lean from the frozen type data.

Track H3I. Run from this directory as:  /usr/bin/python3 -I gen_typedata.py

Input: fullproof/lean/types_frozen_2026-11-29.py (loaded by path, never copied).
Choices recorded here (and in the Lean file):
  * key 17 is VARIANT17 (repair R-a of fullproof/lean/FIG/FIG_REPORT_2026-11-29.md, section 5.3);
    the literal entry is kept as a negative control `hk17Literal`.
  * every face is oriented so that the chain face of P-edge k traverses P[k+1] -> P[k] (one
    global choice, seeded at chain face 0 and propagated over shared edges). The frozen data
    violate the consistency of orientations for 16 of the =C types; this script repairs it.
  * vertices are numbered: the path first (in path order), then the other vertices in order of
    first appearance in the frozen face list, then the outer path.
The Python checks below mirror the Lean Boolean `ClusterType.wf`; the Lean kernel re-checks them.
"""
import hashlib
import importlib.util
import json
import os
import sys
from collections import deque

FROZEN = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/types_frozen_2026-11-29.py"
OUT = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/TypeData.lean"


def load_frozen():
    spec = importlib.util.spec_from_file_location("types_frozen_2026_11_29", FROZEN)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


def cyc_edges(lst):
    """Directed edges of a cyclic list: consecutive pairs, the last one closing the cycle."""
    k = len(lst)
    return [(lst[i], lst[(i + 1) % k]) for i in range(k)]


def normalise(faces, path, chain):
    """Orient the faces consistently; chain face k traverses path[k+1] -> path[k].

    faces: list of (name, size, vertex list) in frozen order. Returns (lists, flipped)."""
    names = [nm for nm, _, _ in faces]
    idx = {nm: i for i, nm in enumerate(names)}
    orig = [list(vs) for _, _, vs in faces]
    cur = [list(v) for v in orig]
    flipped = [False] * len(faces)
    done = [False] * len(faces)

    def has(lst, a, b):
        return (a, b) in cyc_edges(lst)

    c0 = idx[chain[0]]
    if not has(cur[c0], path[1], path[0]):
        cur[c0] = cur[c0][::-1]
        flipped[c0] = True
    done[c0] = True
    queue = deque([c0])
    while queue:
        f = queue.popleft()
        ue_f = {frozenset(e) for e in cyc_edges(cur[f])}
        for g in range(len(faces)):
            if done[g]:
                continue
            ue_g = {frozenset(e) for e in cyc_edges(orig[g])}
            common = sorted(ue_f & ue_g, key=lambda s: sorted(s))
            if not common:
                continue
            a, b = sorted(common[0])
            # the other face must traverse the shared edge in the opposite direction
            want = (b, a) if has(cur[f], a, b) else (a, b)
            if has(orig[g], want[0], want[1]):
                cur[g] = list(orig[g])
            else:
                cur[g] = list(orig[g])[::-1]
                flipped[g] = True
            done[g] = True
            queue.append(g)
    if not all(done):
        raise SystemExit("dual graph not connected through shared edges")
    return cur, flipped


def verify_orientation(cur, path, chain, names):
    edges = [e for lst in cur for e in cyc_edges(lst)]
    if len(set(edges)) != len(edges):
        raise SystemExit("directed edge repeated after normalisation")
    for k, nm in enumerate(chain):
        if (path[k + 1], path[k]) not in cyc_edges(cur[names.index(nm)]):
            raise SystemExit("chain rule fails for %s" % nm)


def label_map(path, faces, outer):
    lab = {}
    for v in path:
        lab.setdefault(v, len(lab))
    for _, _, vs in faces:
        for v in vs:
            lab.setdefault(v, len(lab))
    for v in outer:
        lab.setdefault(v, len(lab))
    return lab


def wf_py(n, faces, path, outer, rows, row_sizes, top_sizes):
    """Python mirror of the Lean Boolean `ClusterType.wf`. Returns the list of failed checks."""
    bad = []
    cyc = path + outer[1:-1]
    edges = [e for lst in faces for e in cyc_edges(lst)]
    bnd = cyc_edges(cyc)

    def on_bnd(e):
        return any((b[0] == e[0] and b[1] == e[1]) or (b[0] == e[1] and b[1] == e[0]) for b in bnd)

    def ucount(a, b):
        return sum(1 for e in edges if (e[0] == a and e[1] == b) or (e[0] == b and e[1] == a))

    if not len(path) >= 2:
        bad.append("path length")
    if len(set(path)) != len(path):
        bad.append("path nodup")
    if len(set(cyc)) != len(cyc):
        bad.append("cycle nodup")
    if not (outer[0] == path[-1] and outer[-1] == path[0]):
        bad.append("outer ends")
    if len(rows) + 1 != len(path):
        bad.append("rows length")
    if len(set(rows)) != len(rows):
        bad.append("rows nodup")
    if any(r >= len(faces) for r in rows):
        bad.append("rows range")
    if row_sizes != [len(faces[r]) for r in rows]:
        bad.append("row sizes")
    tops = [len(faces[i]) for i in range(len(faces)) if i not in rows]
    if top_sizes != tops:
        bad.append("top sizes")
    for lst in faces:
        if len(set(lst)) != len(lst):
            bad.append("face nodup")
        if not 3 <= len(lst) <= 9:
            bad.append("face size")
    if len(set(edges)) != len(edges):
        bad.append("directed edges nodup")
    for e in edges:
        if ucount(e[0], e[1]) != (1 if on_bnd(e) else 2):
            bad.append("edge multiplicity")
            break
    for b in bnd:
        if ucount(b[0], b[1]) != 1:
            bad.append("boundary multiplicity")
            break
    for k, r in enumerate(rows):
        if (path[k + 1], path[k]) not in cyc_edges(faces[r]):
            bad.append("path direction")
            break
    if any(not any(v in lst for lst in faces) for v in range(n)):
        bad.append("vertex coverage")
    for v in range(n):
        c = sum(1 for lst in faces if v in lst)
        if v in cyc:
            if c not in (1, 2):
                bad.append("boundary corners")
                break
        elif c != 3:
            bad.append("interior corners")
            break
    if 2 * n + 2 * len(faces) != 2 + sum(len(lst) for lst in faces) + len(cyc):
        bad.append("Euler")
    for i in range(len(faces)):
        for j in range(len(faces)):
            if i != j and not any((v in faces[i]) != (v in faces[j]) for v in range(n)):
                bad.append("distinct vertex sets")
    return bad


def build(spec, name_text, faces_src, path_src, outer_src, chain_src, tops_src, csizes_src):
    """Turn one frozen entry (or a variant) into the numeric data of the Lean structure."""
    faces_in = [(nm, size, vs) for (nm, size, vs) in faces_src]
    cur, flipped = normalise(faces_in, path_src, chain_src)
    names = [nm for nm, _, _ in faces_in]
    verify_orientation(cur, path_src, chain_src, names)
    lab = label_map(path_src, faces_in, outer_src)
    n = len(lab)
    faces = [[lab[v] for v in lst] for lst in cur]
    path = [lab[v] for v in path_src]
    outer = [lab[v] for v in outer_src]
    rows = [names.index(nm) for nm in chain_src]
    row_sizes = [len(faces[r]) for r in rows]
    if row_sizes != list(csizes_src):
        raise SystemExit("row sizes differ from the name for %s" % name_text)
    top_sizes = [len(faces[i]) for i in range(len(faces)) if i not in rows]
    if sorted(top_sizes) != sorted(tops_src):
        raise SystemExit("top sizes differ from the name for %s" % name_text)
    if outer[0] != path[-1] or outer[-1] != path[0]:
        raise SystemExit("outer path does not run from the last to the first path vertex")
    bad = wf_py(n, faces, path, outer, rows, row_sizes, top_sizes)
    return dict(name=name_text, n=n, faces=faces, path=path, outer=outer, rows=rows,
                row_sizes=row_sizes, top_sizes=top_sizes, flipped=flipped, bad=bad)


def lean_nat_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def lean_nat_list_list(xss):
    return "[" + ", ".join(lean_nat_list(xs) for xs in xss) + "]"


def wrap_faces(xss, prefix="  faces := ", indent="    ", width=98):
    """Lean list of lists, broken over lines so that no line exceeds `width` characters."""
    items = [lean_nat_list(xs) for xs in xss]
    lines = []
    cur = prefix + "["
    for k, it in enumerate(items):
        piece = it + (", " if k < len(items) - 1 else "]")
        if len(cur) + len(piece) > width and not cur.endswith("["):
            lines.append(cur.rstrip())
            cur = indent + piece
        else:
            cur += piece
    lines.append(cur)
    return "\n".join(lines)


def doc_block(first, note, width=98):
    import textwrap
    body = textwrap.wrap(first + " " + note, width=width - 4)
    out = ["/-- " + body[0]] + ["  " + b for b in body[1:]]
    out[-1] = out[-1] + " -/"
    return "\n".join(out)


def emit_type(ident, key, text, data, note):
    lines = []
    lines.append(doc_block("Type %d of [HK] §3, the name `%s`." % (key, text), note))
    lines.append("def %s : ClusterType where" % ident)
    lines.append("  name := %s" % json.dumps(data["name"]))
    lines.append("  n := %d" % data["n"])
    lines.append(wrap_faces(data["faces"]))
    lines.append("  path := %s" % lean_nat_list(data["path"]))
    lines.append("  outer := %s" % lean_nat_list(data["outer"]))
    lines.append("  rows := %s" % lean_nat_list(data["rows"]))
    lines.append("  rowSizes := %s" % lean_nat_list(data["row_sizes"]))
    lines.append("  topSizes := %s" % lean_nat_list(data["top_sizes"]))
    return "\n".join(lines) + "\n"


def main():
    frozen = load_frozen()
    results = {}
    report = []
    by_key = {s["key"]: s for s in frozen.SPECS}
    for key in range(1, 37):
        s = by_key[key]
        if key == 17:
            s = frozen.VARIANT17
        text = "(3,6,6,3,6,6,3)" if key == 17 else s["text"]
        data = build(s, text, s["faces"], s["P"], s["Q"], s["chain"], s["tops"], s["csizes"])
        results[key] = data
        report.append((key, s["text"], data["n"], len(data["faces"]), data["flipped"], data["bad"]))
    literal = build(by_key[17], "(3,6,6,3,6,6,3) [literal]", by_key[17]["faces"], by_key[17]["P"],
                    by_key[17]["Q"], by_key[17]["chain"], by_key[17]["tops"], by_key[17]["csizes"])
    bad_keys = [k for k in results if results[k]["bad"]]
    if bad_keys:
        for k, text, n, nf, flipped, bad in report:
            if bad:
                print("FAIL", k, text, bad)
        raise SystemExit("some types fail the Python checks")
    if not literal["bad"]:
        raise SystemExit("the literal type 17 must fail the checks, but it passes")
    print("literal type 17 fails:", sorted(set(literal["bad"])))
    for k, text, n, nf, flipped, bad in report:
        print("%2d %-28s n=%2d faces=%d flipped=%s ok" % (
            k, text, n, nf, [i for i, f in enumerate(flipped) if f]))

    out = []
    sha = sha256(FROZEN)
    out.append("""/-
Erdős Problem 64 for cubic planar graphs: the 36 cluster types of Heckman–Krakovski §3 as data.

Generated by `fullproof/lean/H3I/gen_typedata.py` (Track H3I, 2026-11-29) from the frozen type
data `fullproof/lean/types_frozen_2026-11-29.py`
(sha256 %s). Do not edit by hand.

Conventions.
* A type has `n` vertices `Fin n`, internal faces as cyclic vertex lists, the bold path `P` (from
  `P[0]` to its last vertex), the outer path `outer` (from the last vertex of `P` back to `P[0]`),
  and the row faces `rows` (`rows[k]` is the index of the internal face of the edge `P[k] P[k+1]`).
* Orientation. Each face is listed so that the row face of the edge `P[k] P[k+1]` traverses
  `P[k+1] → P[k]`, and all faces are oriented consistently (two faces that share an edge traverse
  it in opposite directions). The frozen data are not consistently oriented for 16 of the =C types
  (keys 21–36); the generator reorients faces (the generator reverses the faces that
  need it; see `fullproof/lean/H3I/gen_typedata.py`).
* `mirror X` reverses every face, the path, the outer path and the rows. It is again a type with
  the same convention. The clusters use the types `orientedTypes = typeList ++ mirror typeList`.
* Repair R-a for key 17. The frozen literal entry `(3,6,6,3,6,6,3)` is not realisable: its wall
  vertex between the third and fourth 6-faces (row faces 5 and 6) has degree 2 (FIG_REPORT
  §5, item 3). The type `hk17`
  is the repair `VARIANT17` of the frozen file (B45 `VARIANT17`): that wall vertex is deleted and
  one top vertex is added to each of the row faces 5 and 6. The name, the face sizes and `|P| = 8`
  are kept. The literal entry is kept as the negative control `hk17Literal`, which fails `wf`.
-/
""" % sha)
    out.append("module\n\n@[expose] public section\n")
    out.append("namespace Erdos64.Planar.HK.S3\n")
    out.append("""/-- A type of cluster of [HK] §3 as data. The faces are the internal faces (cyclic vertex lists),
`path` is the bold path `P` and `outer` the rest of the outer boundary; see the header. -/
structure ClusterType where
  /-- The name in [HK] (or the name of the mirror image). -/
  name : String
  /-- The number of vertices; they are the elements of `Fin n`. -/
  n : Nat
  /-- The internal faces, each as the cyclic list of its vertices. -/
  faces : List (List (Fin n))
  /-- The bold path `P`, from its first to its last vertex. -/
  path : List (Fin n)
  /-- The rest of the outer boundary: a path from the last vertex of `path` to the first. -/
  outer : List (Fin n)
  /-- The row faces: `rows[k]` indexes `faces`; it is the face of the edge `path[k] path[k+1]`. -/
  rows : List Nat
  /-- The sizes of the row faces in the order of `rows`, as read from the name. -/
  rowSizes : List Nat
  /-- The sizes of the other faces, in the order of `faces`, as read from the name. -/
  topSizes : List Nat

namespace ClusterType

/-- The mirror image: every face is read in the other direction, and the path, the outer path and
the rows are read from the other end. -/
def mirror (X : ClusterType) : ClusterType where
  name := X.name ++ " (mirror)"
  n := X.n
  faces := X.faces.map List.reverse
  path := X.path.reverse
  outer := X.outer.reverse
  rows := X.rows.reverse
  rowSizes := X.rowSizes.reverse
  topSizes := X.topSizes

end ClusterType

/-- The directed edges of a cyclic list: the consecutive pairs, the last one closing the cycle. -/
def cycEdges {n : Nat} (F : List (Fin n)) : List (Fin n × Fin n) :=
  F.zip (F.tail ++ F.take 1)

/-- The number of occurrences of the undirected edge `{a, b}` among the directed edges `E`. -/
def undirCount {n : Nat} (E : List (Fin n × Fin n)) (a b : Fin n) : Nat :=
  (E.filter fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)).length

/-- The sanity checks of a cluster type, as one Boolean function. The checks are: the path and the
outer boundary form a cycle; the row faces and the path agree; the sizes agree with the name; every
face is a simple cycle of length between `3` and `9`; the directed edges of the faces are distinct;
every edge of the faces is on two faces, or on one face if it is on the outer boundary; the row
face of each path edge traverses it as `P[k+1] → P[k]`; every vertex is on a face; every vertex of
the outer boundary lies on one or two faces and every other vertex on three (cubicity); Euler's
formula `V - E + F = 1` for the internal faces; distinct faces have distinct vertex sets. -/
def ClusterType.wf (X : ClusterType) : Bool :=
  let cyc := X.path ++ X.outer.tail.dropLast
  let E := X.faces.flatMap (fun F => cycEdges F)
  let bnd := cycEdges cyc
  let onBnd : Fin X.n × Fin X.n → Bool := fun e =>
    bnd.any fun b => (b.1 == e.1 && b.2 == e.2) || (b.1 == e.2 && b.2 == e.1)
  decide (2 ≤ X.path.length) && decide X.path.Nodup && decide cyc.Nodup &&
    (X.outer.head? == X.path.getLast?) && (X.outer.getLast? == X.path.head?) &&
    decide (X.rows.length + 1 = X.path.length) && decide X.rows.Nodup &&
    X.rows.all (fun r => decide (r < X.faces.length)) &&
    decide (X.rowSizes = X.rows.map fun r => (X.faces.getD r []).length) &&
    decide (X.topSizes = ((List.range X.faces.length).filter fun i => !X.rows.contains i).map
      fun i => (X.faces.getD i []).length) &&
    X.faces.all (fun F => decide F.Nodup && decide (3 ≤ F.length) && decide (F.length ≤ 9)) &&
    decide E.Nodup &&
    E.all (fun e => undirCount E e.1 e.2 == (if onBnd e then 1 else 2)) &&
    bnd.all (fun e => undirCount E e.1 e.2 == 1) &&
    (X.rows.zip (X.path.zip X.path.tail)).all (fun rp =>
      (cycEdges (X.faces.getD rp.1 [])).contains (rp.2.2, rp.2.1)) &&
    (List.finRange X.n).all (fun v => X.faces.any fun F => F.contains v) &&
    (List.finRange X.n).all (fun v =>
      let c := X.faces.countP fun F => F.contains v
      if cyc.contains v then (c == 1 || c == 2) else c == 3) &&
    decide (2 * X.n + 2 * X.faces.length = 2 + (X.faces.map List.length).sum + cyc.length) &&
    (List.range X.faces.length).all fun i => (List.range X.faces.length).all fun j =>
      i == j || (List.finRange X.n).any fun v =>
        (X.faces.getD i []).contains v != (X.faces.getD j []).contains v

""")
    out.append("/-! ### The 36 types of [HK] §3 (keys 1–36 of the frozen data) -/\n")
    notes = {}
    names = {}
    for key in range(1, 37):
        data = results[key]
        ident = "hk%02d" % key
        note = []
        if key == 17:
            note.append("Repair R-a (FIG_REPORT §5, item 3; the VARIANT17 entry of the frozen file): "
                        "the literal wall vertex of degree 2 is deleted, and one top vertex is added "
                        "to each of the row faces 5 and 6.")
        out.append(emit_type(ident, key, by_key[key]["text"] if key != 17 else
                             "(3,6,6,3,6,6,3)", data, " ".join(note)))
        out.append("\n")
        names[key] = ident
    out.append("/-- The 36 types of [HK] §3, in the order of the keys. -/\n")
    import textwrap
    tl = textwrap.wrap("[" + ", ".join(names[k] for k in range(1, 37)) + "]", width=94,
                       initial_indent="  ", subsequent_indent="  ", break_on_hyphens=False)
    out.append("def typeList : List ClusterType :=\n" + "\n".join(tl) + "\n\n")
    out.append("/-- The 72 oriented types: the 36 types and their mirror images. -/\n")
    out.append("def orientedTypes : List ClusterType := typeList ++ typeList.map ClusterType.mirror\n\n")
    out.append("/-! ### Negative control: the literal drawing of key 17 -/\n")
    out.append(emit_type("hk17Literal", 17, "(3,6,6,3,6,6,3) [literal drawing, not realisable]",
                         literal, "Negative control for the sanity checks; not used."))
    out.append("\n")
    out.append("/-! ### Sanity checks (kernel `decide`) -/\n")
    for key in range(1, 37):
        out.append("theorem hk%02d_wf : hk%02d.wf = true := by decide\n" % (key, key))
    out.append("theorem hk17Literal_not_wf : hk17Literal.wf = false := by decide\n\n")
    out.append("theorem typeList_length : typeList.length = 36 := rfl\n\n")
    out.append("theorem typeList_wf : ∀ X ∈ typeList, X.wf = true := by decide\n\n")
    out.append("theorem typeList_mirror_wf : ∀ X ∈ typeList, X.mirror.wf = true := by decide\n\n")
    out.append("theorem orientedTypes_wf : ∀ X ∈ orientedTypes, X.wf = true := by\n"
               "  intro X hX\n"
               "  rcases List.mem_append.1 hX with h | h\n"
               "  · exact typeList_wf X h\n"
               "  · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 h\n"
               "    exact typeList_mirror_wf Y hY\n\n")
    out.append("theorem orientedTypes_faces_le : ∀ X ∈ orientedTypes, ∀ F ∈ X.faces, F.length ≤ 9 := by\n"
               "  decide\n\n")
    out.append("theorem orientedTypes_faces_distinct : ∀ X ∈ orientedTypes,\n"
               "    ∀ m m' : Fin X.faces.length, m ≠ m' →\n"
               "      ∃ v : Fin X.n, (v ∈ X.faces.get m ↔ v ∉ X.faces.get m') := by\n"
               "  decide\n\n")
    out.append("theorem orientedTypes_vertex_covered : ∀ X ∈ orientedTypes, ∀ v : Fin X.n,\n"
               "    ∃ m : Fin X.faces.length, v ∈ X.faces.get m := by\n"
               "  decide\n\n")
    out.append("end Erdos64.Planar.HK.S3\n")
    text = "".join(out)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as fh:
        fh.write(text)
    print("wrote", OUT, "lines:", text.count("\n"))


if __name__ == "__main__":
    main()
