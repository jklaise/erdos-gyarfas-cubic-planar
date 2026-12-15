/-
Erdős Problem 64 for cubic planar graphs: the Boolean core of the decision-tree checker (Track S3T).
-/
module

public import Erdos64.Planar.HK.Interface
public import Erdos64.Planar.HK.S3.TypeData

/-!
# Decision trees over vertex identities: the Boolean core

A *pair* `P` fixes two cluster types on a face of length `L`. Cluster 1 has its path on
`f_0 … f_{m1-1}`. Cluster 2 has its path on `f_a … f_{a+m2-1}` (indices mod `L`). Each non-path
vertex of either cluster is a *decision*. Its label is one of:

* an f-label `j < L` (the vertex is the vertex `f_j`);
* the label of an earlier decided vertex of the other cluster (the two vertices coincide);
* the fresh label `L + depth` (the vertex is new).

A certificate is a tree. A `node` decides the next vertex and lists one child for each candidate
label, in the canonical order of `cands`. A leaf is a refutation witness. This version has one leaf
kind, `m2`: an edge that is consecutive in three pairwise distinct faces.

The file has no graph. `TreeSound.lean` proves that `chkTop` is sound for the real graph.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- A pair of cluster types on a face of length `L`. Vertex ids are natural numbers below the
number of vertices of the type. Index `0` of `faceList` is the face `f` itself. -/
structure Pair where
  /-- The length of the face `f`. -/
  L : ℕ
  /-- The numbers of vertices of cluster 1 and cluster 2. -/
  n1 : ℕ
  n2 : ℕ
  /-- The internal faces of cluster 1 and of cluster 2, as vertex cycles. -/
  faces1 : List (List ℕ)
  faces2 : List (List ℕ)
  /-- The paths of the two clusters. Cluster 2 starts at `f_a`. -/
  path1 : List ℕ
  path2 : List ℕ
  a : ℕ
  /-- The decisions: the non-path vertices of both clusters, as `(side, vertex)`. -/
  order : List (ℕ × ℕ)
  deriving Repr

/-- The decided vertices: `((side, vertex), label)`. -/
abbrev State := List ((ℕ × ℕ) × ℕ)

/-- The faces of the pair as `(side, cycle)`. Side `0` is `f`, whose cycle is `0, …, L-1`. -/
def faceList (P : Pair) : List (ℕ × List ℕ) :=
  (0, List.range P.L) :: (P.faces1.map (fun F => (1, F)) ++ P.faces2.map (fun F => (2, F)))

/-- The label of a decided vertex, by a structural search. -/
def lkp : State → ℕ × ℕ → Option ℕ
  | [], _ => none
  | (k, x) :: st, key => if k = key then some x else lkp st key

/-- The label of a vertex of side `s`: its position on `f` for side `0`, else its decided label. -/
def labOfVert (st : State) (s v : ℕ) : Option ℕ :=
  if s = 0 then some v else lkp st (s, v)

/-- The labels of a face in cyclic order (`none` for an undecided vertex). -/
def labFace (st : State) (fc : ℕ × List ℕ) : List (Option ℕ) :=
  fc.2.map (labOfVert st fc.1)

/-- The labels already given to vertices of side `s`. -/
def usedBy (st : State) (s : ℕ) : List ℕ :=
  (st.filter fun p => p.1.1 == s).map (·.2)

/-- The candidate labels for the next vertex of side `s` at `depth`, in canonical order: the
f-labels not used by side `s`; the labels `≥ L` of the other side not used by side `s`; the fresh
label. -/
def cands (P : Pair) (st : State) (s depth : ℕ) : List ℕ :=
  (List.range P.L).filter (fun j => !(usedBy st s).contains j) ++
    ((st.filter fun p => p.1.1 != s).map (·.2)).filter
      (fun ℓ => decide (P.L ≤ ℓ) && !(usedBy st s).contains ℓ) ++
    [P.L + depth]

/-- Two faces (by index in `faceList`) are known to be different real faces: `f` and an internal
face; two internal faces of one cluster; or two faces whose cycles have different lengths. -/
def distinctChk (P : Pair) (i j : ℕ) : Bool :=
  match (faceList P)[i]?, (faceList P)[j]? with
  | some (si, Fi), some (sj, Fj) =>
    decide (i ≠ j) &&
      ((decide (i = 0) && decide (sj ≠ 0)) || (decide (j = 0) && decide (si ≠ 0)) ||
        (decide (si ≠ 0) && decide (si = sj)) || decide (Fi.length ≠ Fj.length))
  | _, _ => false

/-- The pair of labels at positions `p` and `(p+1) mod n` of a labelled cycle, when both are
decided. -/
def edgeAtL (l : List (Option ℕ)) (p : ℕ) : Option (ℕ × ℕ) :=
  match l[p]?, l[(p + 1) % l.length]? with
  | some (some x), some (some y) => some (x, y)
  | _, _ => none

/-- The pair of labels at positions `p` and `(p+1) mod n` of face `i`, when both are decided. -/
def edgeAt (P : Pair) (st : State) (i p : ℕ) : Option (ℕ × ℕ) :=
  match (faceList P)[i]? with
  | some fc => edgeAtL (labFace st fc) p
  | none => none

/-- Leaf check: an edge of three pairwise distinct faces. The edge is read at three positions. -/
def chkM2 (P : Pair) (st : State) (i p j q k r : ℕ) : Bool :=
  distinctChk P i j && distinctChk P i k && distinctChk P j k &&
    match edgeAt P st i p, edgeAt P st j q, edgeAt P st k r with
    | some (x1, y1), some (x2, y2), some (x3, y3) =>
      decide ((x2 = x1 ∧ y2 = y1 ∨ x2 = y1 ∧ y2 = x1) ∧
        (x3 = x1 ∧ y3 = y1 ∨ x3 = y1 ∧ y3 = x1))
    | _, _, _ => false

/-- The pair data of two cluster types on a face of length `L`, placed at `f_a`, with the decisions
`order`. The vertex ids of the types are the natural numbers of their `Fin`-indices. -/
def pairOf (T1 T2 : ClusterType) (L a : ℕ) (order : List (ℕ × ℕ)) : Pair where
  L := L
  n1 := T1.n
  n2 := T2.n
  faces1 := T1.faces.map (fun F => F.map Fin.val)
  faces2 := T2.faces.map (fun F => F.map Fin.val)
  path1 := T1.path.map Fin.val
  path2 := T2.path.map Fin.val
  a := a
  order := order

/-- The union edge read at positions `(i, p)` has the ends `x` and `y`, in either order. -/
def edgeHas (P : Pair) (st : State) (x y i p : ℕ) : Bool :=
  match edgeAt P st i p with
  | some (a, b) => (decide (a = x) && decide (b = y)) || (decide (a = y) && decide (b = x))
  | none => false

/-- Leaf check: a label `x` with four distinct neighbours `y1 … y4`, each on a union edge read at
the positions `(ik, pk)`. -/
def chkT3 (P : Pair) (st : State) (x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 : ℕ) : Bool :=
  decide [y1, y2, y3, y4].Nodup && edgeHas P st x y1 i1 p1 && edgeHas P st x y2 i2 p2 &&
    edgeHas P st x y3 i3 p3 && edgeHas P st x y4 i4 p4

/-- The positions `p` and `q` are cyclically consecutive in a cycle of length `n`. -/
def posAdj (n p q : ℕ) : Bool := decide (q = (p + 1) % n) || decide (p = (q + 1) % n)

/-- The face of index `i` of `faceList`, with its side. -/
def faceEntry (P : Pair) (i : ℕ) : Option (ℕ × List ℕ) := (faceList P)[i]?

/-- The pair of labels at positions `p` and `q` of a labelled face, when both are decided. -/
def pos2 (st : State) (fc : ℕ × List ℕ) (p q : ℕ) : Option (ℕ × ℕ) :=
  match (labFace st fc)[p]?, (labFace st fc)[q]? with
  | some (some x), some (some y) => some (x, y)
  | _, _ => none

/-- Leaf check: Lemma 1.3 for two distinct faces `i`, `j` and two labels `x ≠ y` read at the
positions `px`, `py` of face `i` and `qx`, `qy` of face `j`, not consecutive in one of them. -/
def chkL13 (P : Pair) (st : State) (i px py j qx qy : ℕ) : Bool :=
  distinctChk P i j &&
    match faceEntry P i, faceEntry P j with
    | some fi, some fj =>
      match pos2 st fi px py, pos2 st fj qx qy with
      | some (x, y), some (x', y') =>
        decide (x = x' ∧ y = y' ∧ x ≠ y) &&
          !(posAdj fi.2.length px py && posAdj fj.2.length qx qy)
      | _, _ => false
    | _, _ => false

/-- The f-label `k` of the unordered f-edge `{k, k+1 mod L}` read at the positions `p`, `p+1` of face
`i`, when both labels are decided. -/
def fEdgeAt (P : Pair) (st : State) (i p : ℕ) : Option ℕ :=
  match edgeAt P st i p with
  | some (x, y) =>
    if x < P.L ∧ y = (x + 1) % P.L then some x
    else if y < P.L ∧ x = (y + 1) % P.L then some y
    else none
  | none => none

/-- The maximality check at the root. Each entry `(i, j, p, q)` names a cluster-1 face `i`, a
cluster-2 face `j`, and the positions of one f-edge in both faces. The entries cover the cluster-1
faces in order. The cluster-2 face `e` is distinct from every cluster-1 face. The check reads only
the initial state, so it needs no decisions. -/
def chkMaxRoot (P : Pair) (st : State) (ms : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ) : Bool :=
  decide (ms.map (fun t => t.1) = (List.range P.faces1.length).map (· + 1)) &&
  ms.all (fun t =>
    decide ((faceEntry P t.1).map Prod.fst = some 1) &&
    decide ((faceEntry P t.2.1).map Prod.fst = some 2) &&
    (match fEdgeAt P st t.1 t.2.2.1, fEdgeAt P st t.2.1 t.2.2.2 with
     | some k, some k' => decide (k = k')
     | _, _ => false)) &&
  decide ((faceEntry P e).map Prod.fst = some 2) &&
  ms.all (fun t => distinctChk P e t.1)

/-- Two faces share one f-label at the positions `p` (face `i`) and `q` (face `j`). -/
def fMatch (P : Pair) (st : State) (i p j q : ℕ) : Bool :=
  match fEdgeAt P st i p, fEdgeAt P st j q with
  | some k, some k' => decide (k = k')
  | _, _ => false

/-- The root same check. Every cluster-1 face matches a cluster-2 face through an f-edge, and every
cluster-2 face matches a cluster-1 face through an f-edge. The first list covers the cluster-1 faces
and the second list covers the cluster-2 faces. The check reads only the initial state. -/
def chkSameRoot (P : Pair) (st : State) (ms ms' : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (ms.map (fun t => t.1) = (List.range P.faces1.length).map (· + 1)) &&
  ms.all (fun t =>
    decide ((faceEntry P t.1).map Prod.fst = some 1) &&
    decide ((faceEntry P t.2.1).map Prod.fst = some 2) &&
    fMatch P st t.1 t.2.2.1 t.2.1 t.2.2.2) &&
  decide (ms'.map (fun t => t.1) = (List.range P.faces2.length).map (· + P.faces1.length + 1)) &&
  ms'.all (fun t =>
    decide ((faceEntry P t.1).map Prod.fst = some 2) &&
    decide ((faceEntry P t.2.1).map Prod.fst = some 1) &&
    fMatch P st t.1 t.2.2.1 t.2.1 t.2.2.2)

/-- The certificate. A `node` lists one child for each candidate label, in the order of `cands`. -/
inductive Cert where
  | node (ch : List Cert) : Cert
  | m2 (i p j q k r : ℕ) : Cert
  | t3 (x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 : ℕ) : Cert
  | l13 (i px py j qx qy : ℕ) : Cert
  deriving Repr

/-- Leaf check. A `node` is not a leaf: it gives `false`. -/
def leafOK (P : Pair) (st : State) : Cert → Bool
  | .node _ => false
  | .m2 i p j q k r => chkM2 P st i p j q k r
  | .t3 x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 => chkT3 P st x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4
  | .l13 i px py j qx qy => chkL13 P st i px py j qx qy

mutual
/-- The tree check. At `depth` the next decision is `P.order[depth]`: it is a vertex of cluster 1
or 2 in range, and it is not decided yet. -/
def chk (P : Pair) (depth : ℕ) (st : State) : Cert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKids P depth st sv (cands P st sv.1 depth) ch
  | c => leafOK P st c

/-- The children of a node: one per candidate label, in order. -/
def chkKids (P : Pair) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List Cert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chk P (depth + 1) ((sv, ℓ) :: st) c && chkKids P depth st sv ls cs
  | _, _ => false
end

/-- The initial state: the placement of the two paths. Cluster 1 starts at `f_0`; cluster 2 starts
at `f_a`. -/
def initState (P : Pair) : State :=
  ((List.range P.path1.length).map fun i => ((1, P.path1.getD i 0), i)) ++
    ((List.range P.path2.length).map fun i => ((2, P.path2.getD i 0), (P.a + i) % P.L))

/-- The check of a whole certificate for the placement of `P`. -/
def chkTop (P : Pair) (c : Cert) : Bool :=
  chk P 0 (initState P) c

end Erdos64.Planar.HK.S3.Tree
