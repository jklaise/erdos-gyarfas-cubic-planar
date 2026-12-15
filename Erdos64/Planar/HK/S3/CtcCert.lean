/-
Erdős Problem 64 for cubic planar graphs: certificates with restricted nodes (Track CTC, definitions only).
-/
module

public import Erdos64.Planar.HK.S3.LgiYDefs

/-!
# Certificates with restricted nodes

`CCert` has the leaves of `YCert` (an `XCert` subtree `x c`, a DL leaf `dl …`) and two node kinds.

* `node ch`: one child per candidate of `ctcCandsN`. This is `cands`, except for a vertex listed in the run's
  no-contact list `nc` (when `4 ≤ L`): then only the labels `≥ L` (no f-label). Each entry of `nc` carries a row
  witness: the vertex is not a path vertex and lies on a face of its side together with two consecutive path vertices
  (`ctcRowWit`). By the row no-contact lemma (`tdx_noContact_face`) such a vertex is never on `f`.
* `nodeR i ch`: a restricted node at the face `i` of the side of the decided vertex `w` (with `w` on it). The f-labels
  kept are those adjacent on `f` to an f-label of a decided vertex of face `i` (`ctcAdjF`); all labels `≥ L` are kept.
  The node is valid (`ctcROK`) when some vertex of face `i` has an f-label (Lemma 1.3), or every vertex of face `i`
  other than `w` is decided (partner lemma).

`cOK` is the side condition of the shortened runs: `xOK3` on every `XCert` subtree. A run is `CRun`, and its check is
`ctcRunChk`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

/-- The path of side `s` (side `1` or `2`). -/
def ctcPathOf (P : Pair) (s : ℕ) : List ℕ := if s = 1 then P.path1 else P.path2

/-- A row witness: `v` is not a path vertex of side `s`, and the face `i` (of side `s ≠ 0`) contains `v` and the path
vertices `t` and `t + 1` of side `s`. -/
def ctcRowWit (P : Pair) (s v i t : ℕ) : Bool :=
  match (faceList P)[i]? with
  | some (s', F) => decide (s' = s) && decide (s ≠ 0) && !((ctcPathOf P s).contains v) && F.contains v &&
      F.contains ((ctcPathOf P s).getD t 0) && F.contains ((ctcPathOf P s).getD (t + 1) 0) &&
      decide (t + 1 < (ctcPathOf P s).length)
  | none => false

/-- The no-contact list of a run passes: every entry carries a row witness. -/
def ctcNcOK (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  nc.all fun e => ctcRowWit P e.1.1 e.1.2 e.2.1 e.2.2

/-- The vertex `sv` is listed in the no-contact list. -/
def ctcNcMem (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (sv : ℕ × ℕ) : Bool :=
  nc.any fun e => e.1 == sv

/-- The candidates of a plain node: `cands`, without the f-labels for a listed vertex when `4 ≤ L`. -/
def ctcCandsN (P : Pair) (st : State) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (sv : ℕ × ℕ) (d : ℕ) : List ℕ :=
  if (ctcNcMem nc sv && decide (4 ≤ P.L)) = true then (cands P st sv.1 d).filter fun ℓ => decide (P.L ≤ ℓ)
  else cands P st sv.1 d

/-- The f-label `ℓ` is adjacent on `f` to an f-label of the labelled face `F`. -/
def ctcAdjF (P : Pair) (st : State) (F : ℕ × List ℕ) (ℓ : ℕ) : Bool :=
  (labFace st F).any fun o => match o with
    | some m => decide (m < P.L) && (decide (ℓ = (m + 1) % P.L) || decide (m = (ℓ + 1) % P.L))
    | none => false

/-- Some vertex of the labelled face `F` has an f-label. -/
def ctcHasF (P : Pair) (st : State) (F : ℕ × List ℕ) : Bool :=
  (labFace st F).any fun o => match o with
    | some m => decide (m < P.L)
    | none => false

/-- The restriction at face `i` is valid for the decided vertex `sv`. -/
def ctcROK (P : Pair) (st : State) (sv : ℕ × ℕ) (i : ℕ) : Bool :=
  match (faceList P)[i]? with
  | some (s', F) => decide (s' = sv.1) && decide (s' ≠ 0) && F.contains sv.2 &&
      (ctcHasF P st (s', F) || F.all fun u => u == sv.2 || (lkp st (s', u)).isSome)
  | none => false

/-- The candidates of a restricted node at the labelled face `F`. -/
def ctcCandsR (P : Pair) (st : State) (s d : ℕ) (F : ℕ × List ℕ) : List ℕ :=
  (cands P st s d).filter fun ℓ => decide (P.L ≤ ℓ) || ctcAdjF P st F ℓ

/-- Certificates with restricted nodes. -/
inductive CCert where
  | node (ch : List CCert) : CCert
  | nodeR (i : ℕ) (ch : List CCert) : CCert
  | x (c : XCert) : CCert
  | dl (i px py j qx qy k : ℕ) : CCert

mutual
/-- The tree check with restricted nodes. -/
def chkC (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) : CCert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsC P nc depth st sv (ctcCandsN P st nc sv depth) ch
  | .nodeR i ch =>
    match P.order[depth]?, (faceList P)[i]? with
    | some sv, some F =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
        chkKidsC P nc depth st sv (ctcCandsR P st sv.1 depth F) ch
    | _, _ => false
  | .x c => chkX P depth st c
  | .dl i px py j qx qy k => chkDL P st i px py j qx qy k

/-- The children of a node: one per candidate label, in order. -/
def chkKidsC (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List CCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chkC P nc (depth + 1) ((sv, ℓ) :: st) c && chkKidsC P nc depth st sv ls cs
  | _, _ => false
end

/-- The check of a whole `CCert` for the placement of `P`: the no-contact list and the tree. -/
def chkTopC (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : CCert) : Bool :=
  ctcNcOK P nc && chkC P nc 0 (initState P) c

mutual
/-- The side condition of the shortened runs: `xOK3` on every `XCert` subtree. -/
def cOK : CCert → Bool
  | .node ch => cOKs ch
  | .nodeR _ ch => cOKs ch
  | .x c => xOK3 c
  | .dl _ _ _ _ _ _ _ => true

/-- The side condition for a list of children. -/
def cOKs : List CCert → Bool
  | [] => true
  | c :: cs => cOK c && cOKs cs
end

/-- One run with a `CCert` tree: orientation `o`, length `K`, placement `a`, decision order, no-contact list, tree. -/
structure CRun where
  o : ℕ
  K : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  nc : List ((ℕ × ℕ) × (ℕ × ℕ))
  tree : CCert

/-- The certificate check of one run of the ordered key pair `(k1, k2)` (any leaf kind). -/
def ctcRunChk (k1 k2 : ℕ) (r : CRun) : Bool :=
  chkTopC (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) r.K r.a r.order) r.nc r.tree

end Erdos64.Planar.HK.S3.Tree
