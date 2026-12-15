/-
Erdős Problem 64 for cubic planar graphs: the DL leaf and the certificates `YCert` (Track LGI, definitions only).
-/
module

public import Erdos64.Planar.HK.S3.TdxPairCore5

/-!
# The DL leaf and `YCert`

The DL leaf is Lemma 1.3 for two cluster faces `i` and `j` that are known to be distinct real faces because of
their labels: face `j` is complete (every vertex has a label), and the label at position `k` of face `i` is not a
label of face `j`. The rest of the leaf is the L13 test of `chkL13` without `distinctChk`: two labels `x ≠ y` at the
positions `px`, `py` of face `i` and `qx`, `qy` of face `j`, not consecutive in one of the two faces.

`YCert` adds the DL leaf to `XCert`: a node has `YCert` children, `x c` is an `XCert` subtree, and `dl …` is a DL
leaf. `yOK` is the side condition of the shortened runs: `xOK3` on every `XCert` subtree. A DL leaf is always
allowed, because `chkDL` itself asks for two cluster faces.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

/-- Two cluster faces `i`, `j`: face `j` is complete, and the label at position `k` of face `i` is decided and is not a
label of face `j`. -/
def dlDist (P : Pair) (st : State) (i j k : ℕ) : Bool :=
  decide (i ≠ 0) && decide (j ≠ 0) &&
    match faceEntry P i, faceEntry P j with
    | some fi, some fj =>
      (labFace st fj).all (fun o => o.isSome) &&
        match (labFace st fi)[k]? with
        | some (some z) => !((labFace st fj).contains (some z))
        | _ => false
    | _, _ => false

/-- The L13 test without the distinctness of the faces: two labels `x ≠ y` read at the positions `px`, `py` of face
`i` and `qx`, `qy` of face `j`, not consecutive in one of them. -/
def l13Part (P : Pair) (st : State) (i px py j qx qy : ℕ) : Bool :=
  match faceEntry P i, faceEntry P j with
  | some fi, some fj =>
    match pos2 st fi px py, pos2 st fj qx qy with
    | some (x, y), some (x', y') =>
      decide (x = x' ∧ y = y' ∧ x ≠ y) &&
        !(posAdj fi.2.length px py && posAdj fj.2.length qx qy)
    | _, _ => false
  | _, _ => false

/-- The DL leaf: Lemma 1.3 for two cluster faces that are distinct by their labels. -/
def chkDL (P : Pair) (st : State) (i px py j qx qy k : ℕ) : Bool :=
  dlDist P st i j k && l13Part P st i px py j qx qy

/-- Certificates with the DL leaf. -/
inductive YCert where
  | node (ch : List YCert) : YCert
  | x (c : XCert) : YCert
  | dl (i px py j qx qy k : ℕ) : YCert

mutual
/-- The tree check with the DL leaf. A node is checked as in `chkX`. -/
def chkY (P : Pair) (depth : ℕ) (st : State) : YCert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsY P depth st sv (cands P st sv.1 depth) ch
  | .x c => chkX P depth st c
  | .dl i px py j qx qy k => chkDL P st i px py j qx qy k

/-- The children of a node: one per candidate label, in order. -/
def chkKidsY (P : Pair) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List YCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chkY P (depth + 1) ((sv, ℓ) :: st) c && chkKidsY P depth st sv ls cs
  | _, _ => false
end

/-- The check of a whole `YCert` for the placement of `P`. -/
def chkTopY (P : Pair) (c : YCert) : Bool :=
  chkY P 0 (initState P) c

mutual
/-- The side condition of the shortened runs: `xOK3` on every `XCert` subtree. -/
def yOK : YCert → Bool
  | .node ch => yOKs ch
  | .x c => xOK3 c
  | .dl _ _ _ _ _ _ _ => true

/-- The side condition for a list of children. -/
def yOKs : List YCert → Bool
  | [] => true
  | c :: cs => yOK c && yOKs cs
end

/-- One run with a `YCert` tree: orientation `o`, length `K`, placement `a`, decision order, tree. -/
structure YRun where
  o : ℕ
  K : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  tree : YCert

/-- The certificate check of one run of the ordered key pair `(k1, k2)` (any leaf kind). -/
def lgiRunChkY (k1 k2 : ℕ) (r : YRun) : Bool :=
  chkTopY (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) r.K r.a r.order) r.tree

end Erdos64.Planar.HK.S3.Tree
