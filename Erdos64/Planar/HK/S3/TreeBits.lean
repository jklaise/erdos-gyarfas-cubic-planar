/-
Erdős Problem 64 for cubic planar graphs: a bitmask checker for the decision tree (Track S3T).

The checker reads the certificates of `chkTop`. Each decided vertex stores its label in one digit
of base `256` in a Nat word (label plus one, zero when undecided). Label sets are Nat numbers whose
base-`2` digits are the membership bits. The arithmetic (`/`, `%`, `^`, `*`, `+`) is accelerated by
the kernel. The equality with `chkTop` is proved for every pair that satisfies `PairOK`. The proof is
in `TreeBitsDig`, `TreeBitsLeaf`, `TreeBitsEq`, `TreeBitsInit`, `TreeBitsInv` and `TreeBitsProof`
(`chkTopB_eq`). `TreeBitsProd` gives the computable check `pairOKb`, the production equality
`chkTopB_prod`, and the soundness `chkTopB_sound`. See `TRACK_S3T_REPORT.md`, section 12.
-/
module

public import Erdos64.Planar.HK.S3.TreeCore

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- Digit `k` of `S` in base `b`. -/
def dig (b S k : ℕ) : ℕ := S / b ^ k % b

/-- Field `k` of a state word holds the label plus one. Zero means undecided. -/
def fld (S k : ℕ) : ℕ := dig 256 S k

/-- Store the label `ℓ` in field `k`. The field must be zero. -/
def setFld (S k ℓ : ℕ) : ℕ := S + (ℓ + 1) * 256 ^ k

/-- Bit `ℓ` of a label set. -/
def hasBit (U ℓ : ℕ) : Bool := dig 2 U ℓ == 1

/-- Add the label `ℓ` to a label set. The label must not be in the set. -/
def addBit (U ℓ : ℕ) : ℕ := U + 2 ^ ℓ

/-- The field of vertex `(s, v)`: side `1` first, then side `2`. -/
def kid (P : Pair) (s v : ℕ) : ℕ := if s = 1 then v else P.n1 + v

/-- The label of vertex `(s, v)`. Side `0` is the face of `f`, whose labels are the positions. -/
def labB (P : Pair) (S s v : ℕ) : Option ℕ :=
  if s = 0 then some v
  else if fld S (kid P s v) = 0 then none
  else some (fld S (kid P s v) - 1)

/-- The cluster faces, in the order of `faceList` after the face of `f`. -/
def clusterFaces (P : Pair) : List (ℕ × List ℕ) :=
  P.faces1.map (fun F => (1, F)) ++ P.faces2.map (fun F => (2, F))

/-- The side and the length of face `i`. Index `0` is the face of `f`. -/
def sideLen (P : Pair) (FL : List (ℕ × List ℕ)) (i : ℕ) : Option (ℕ × ℕ) :=
  if i = 0 then some (0, P.L) else (FL[i - 1]?).map (fun fc => (fc.1, fc.2.length))

/-- The bitmask version of `distinctChk`. -/
def distinctB (P : Pair) (FL : List (ℕ × List ℕ)) (i j : ℕ) : Bool :=
  match sideLen P FL i, sideLen P FL j with
  | some (si, li), some (sj, lj) =>
    decide (i ≠ j) &&
      ((decide (i = 0) && decide (sj ≠ 0)) || (decide (j = 0) && decide (si ≠ 0)) ||
        (decide (si ≠ 0) && decide (si = sj)) || decide (li ≠ lj))
  | _, _ => false

/-- The labels at positions `p` and `p + 1` of face `i`. -/
def edgeB (P : Pair) (FL : List (ℕ × List ℕ)) (S i p : ℕ) : Option (ℕ × ℕ) :=
  if i = 0 then
    if p < P.L then some (p, (p + 1) % P.L) else none
  else
    match FL[i - 1]? with
    | none => none
    | some (s, F) =>
      match F[p]?, F[(p + 1) % F.length]? with
      | some v, some w =>
        match labB P S s v, labB P S s w with
        | some x, some y => some (x, y)
        | _, _ => none
      | _, _ => none

/-- The bitmask version of `edgeHas`. -/
def edgeHasB (P : Pair) (FL : List (ℕ × List ℕ)) (S x y i p : ℕ) : Bool :=
  match edgeB P FL S i p with
  | some (a, b) => (decide (a = x) && decide (b = y)) || (decide (a = y) && decide (b = x))
  | none => false

/-- The bitmask version of the leaf `chkM2`. -/
def m2B (P : Pair) (FL : List (ℕ × List ℕ)) (S i p j q k r : ℕ) : Bool :=
  distinctB P FL i j && distinctB P FL i k && distinctB P FL j k &&
    match edgeB P FL S i p, edgeB P FL S j q, edgeB P FL S k r with
    | some (x1, y1), some (x2, y2), some (x3, y3) =>
      decide ((x2 = x1 ∧ y2 = y1 ∨ x2 = y1 ∧ y2 = x1) ∧ (x3 = x1 ∧ y3 = y1 ∨ x3 = y1 ∧ y3 = x1))
    | _, _, _ => false

/-- The bitmask version of the leaf `chkT3`. The four labels are pairwise distinct. -/
def t3B (P : Pair) (FL : List (ℕ × List ℕ)) (S x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 : ℕ) :
    Bool :=
  decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y1 ≠ y4) &&
    decide (y2 ≠ y3) && decide (y2 ≠ y4) && decide (y3 ≠ y4) &&
    edgeHasB P FL S x y1 i1 p1 && edgeHasB P FL S x y2 i2 p2 &&
    edgeHasB P FL S x y3 i3 p3 && edgeHasB P FL S x y4 i4 p4

/-- The labels at positions `p` and `q` of face `i`. -/
def pos2B (P : Pair) (FL : List (ℕ × List ℕ)) (S i p q : ℕ) : Option (ℕ × ℕ) :=
  if i = 0 then
    if p < P.L ∧ q < P.L then some (p, q) else none
  else
    match FL[i - 1]? with
    | none => none
    | some (s, F) =>
      match F[p]?, F[q]? with
      | some v, some w =>
        match labB P S s v, labB P S s w with
        | some x, some y => some (x, y)
        | _, _ => none
      | _, _ => none

/-- The length of face `i`. -/
def faceLenB (P : Pair) (FL : List (ℕ × List ℕ)) (i : ℕ) : ℕ :=
  if i = 0 then P.L else ((FL[i - 1]?).map (fun fc => fc.2.length)).getD 0

/-- The bitmask version of the leaf `chkL13`. -/
def l13B (P : Pair) (FL : List (ℕ × List ℕ)) (S i px py j qx qy : ℕ) : Bool :=
  distinctB P FL i j &&
    match pos2B P FL S i px py, pos2B P FL S j qx qy with
    | some (x, y), some (x', y') =>
      decide (x = x' ∧ y = y' ∧ x ≠ y) &&
        !(posAdj (faceLenB P FL i) px py && posAdj (faceLenB P FL j) qx qy)
    | _, _ => false

/-- The candidate labels of side `s` at `depth`, in the order of `cands`: the face labels not
used by side `s`, then the labels of the other side that are at least `L` and not used by side `s`,
in the order of the state list (the most recent decision first, so the decision indices run down
from `depth - 1`), then the fresh label `L + depth`. -/
def candsB (P : Pair) (S U1 U2 : ℕ) (s depth : ℕ) : List ℕ :=
  let Us := if s = 1 then U1 else U2
  (List.range P.L).filter (fun j => !hasBit Us j) ++
    ((List.range depth).reverse.filterMap (fun d =>
      match P.order[d]? with
      | none => none
      | some sv =>
        if sv.1 = s then none
        else
          let f := fld S (kid P sv.1 sv.2)
          if f = 0 then none
          else if decide (P.L ≤ f - 1) && !hasBit Us (f - 1) then some (f - 1) else none)) ++
    [P.L + depth]

mutual

/-- The bitmask tree check, with the same certificates as `chk`. -/
def chkB (P : Pair) (FL : List (ℕ × List ℕ)) (depth S U1 U2 : ℕ) : Cert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        (fld S (kid P sv.1 sv.2) == 0) &&
        kidsB P FL depth S U1 U2 sv (candsB P S U1 U2 sv.1 depth) ch
  | .m2 i p j q k r => m2B P FL S i p j q k r
  | .t3 x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 => t3B P FL S x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4
  | .l13 i px py j qx qy => l13B P FL S i px py j qx qy

/-- The children of a node, one per candidate label, in order. -/
def kidsB (P : Pair) (FL : List (ℕ × List ℕ)) (depth S U1 U2 : ℕ) (sv : ℕ × ℕ) :
    List ℕ → List Cert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs =>
    chkB P FL (depth + 1) (setFld S (kid P sv.1 sv.2) ℓ)
      (if sv.1 = 1 then addBit U1 ℓ else U1)
      (if sv.1 = 2 then addBit U2 ℓ else U2) c &&
    kidsB P FL depth S U1 U2 sv ls cs
  | _, _ => false

end

/-- The state word and the two label sets of the initial state. -/
def initB (P : Pair) : ℕ × ℕ × ℕ :=
  let S1 := (List.range P.path1.length).foldl
    (fun S i => setFld S (kid P 1 (P.path1.getD i 0)) i) 0
  let S2 := (List.range P.path2.length).foldl
    (fun S i => setFld S (kid P 2 (P.path2.getD i 0)) ((P.a + i) % P.L)) S1
  let U1 := (List.range P.path1.length).foldl (fun U i => addBit U i) 0
  let U2 := (List.range P.path2.length).foldl (fun U i => addBit U ((P.a + i) % P.L)) 0
  (S2, U1, U2)

/-- The bitmask version of `chkTop`. -/
def chkTopB (P : Pair) (c : Cert) : Bool :=
  let I := initB P
  chkB P (clusterFaces P) 0 I.1 I.2.1 I.2.2 c

end Erdos64.Planar.HK.S3.Tree
