/-
Erdős Problem 64 for cubic planar graphs: the Lean builder of the local models (agent R3P, 2026-12-10): S17B's
`Model` (`fullproof/lean/S17B/s17b_lm.py`) for an arrangement `a` (R10F's `Arr`) and a window `W`, with the gap
faces in the traversal order of G.
-/
module

public import Erdos64.Planar.L9.LmGeo
public import Erdos64.Planar.L9.LmReal
public import Erdos64.Planar.Top.R10FArrReal

/-!
# The model builder `lmOf`

* Labels `Lab`: the f-vertex `f p`, the type vertex `c s v` of slot `s` (off the path), the fresh gap label `g p k`,
  the spoke end `sp p` at the f-vertex `p`.
* Model faces as descriptors `FD`: `cl s m` (face `m` of the oriented type of slot `s`, every slot with a chain
  position in `W`) and `gp p` (the face across the gap f-edge `p ∈ W`, class not B, arcs fit).
* The cycle of `gp p`, in the traversal order of G from the reversed f-dart `p`:
  `[v (p+1), v p] ++ left ++ fresh ++ right.reverse`; `left`: the forced arc R of the slot ending at `p` without its
  first vertex, or `[sp p]` if `p - 1` is a gap position; `right`: the forced arc L of the slot starting at `p + 1`
  without its first vertex, or `[sp (p+1)]`.
* `forcedPairs`: the common-end identification (S17B R-f): the vertex after `z` on the gap face after the slot and
  the vertex before `z` on the gap face before it (both the third neighbour of `z`).
* CNA rules `cnaRule`: K3, K3t, the pair rule, same slot without common label (S17B `_cna`); `cna` = the pairs with
  no common label after the forced identifications and a rule.
* `lmOf a W g`: the model (names numbered by first appearance), with the guide `g` (search order, forced chords,
  witness, cycle hints) that no soundness field reads.
* `lmOK a W`: the Bool side conditions of the soundness proof (positions, slot types, tops, sizes).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr startOf chainOf getW build)

/-! ### Labels and list helpers -/

inductive Lab where
  | f (p : ℕ)
  | c (s v : ℕ)
  | g (p k : ℕ)
  | sp (p : ℕ)
  deriving DecidableEq, Inhabited

/-- The first position of `v` in `l`. -/
def posIn {α : Type} [DecidableEq α] : List α → α → Option ℕ
  | [], _ => none
  | x :: xs, v => if x = v then some 0 else (posIn xs v).map (· + 1)

/-- Keep the first occurrence of every element. -/
def dedupL {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (dedupL xs).filter (fun y => decide (y ≠ x))

/-- No repetition. -/
def nodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && nodupB xs

/-! ### Slots of an arrangement -/

/-- The type key of a class code (inverse of the coding of `classOf`; `0` out of the table). -/
def keyOfCode : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 21 | 7 => 4 | 8 => 5 | 9 => 6 | 10 => 8
  | 11 => 10 | 12 => 11 | 13 => 16 | 14 => 26 | 15 => 12 | 16 => 7 | 17 => 15 | 18 => 31 | 19 => 32
  | 20 => 9 | 21 => 24 | 22 => 25 | _ => 0

/-- The oriented type of slot `s` (`ori = true`: the type chain runs forward, `mirOf = false`). -/
def slotT (a : Arr) (s : ℕ) : ClusterType :=
  Tree.tdxKeyT (keyOfCode (a.cls.getD s 99)) (!(a.ori.getD s true))

/-- The number of chain faces (path edges) of slot `s`. -/
def slotL (a : Arr) (s : ℕ) : ℕ := (chainOf (a.cls.getD s 99)).length

/-- A gap position of the template (`Realises` gives the gap class there). -/
def isGapPos (a : Arr) (p : ℕ) : Bool := getW (build a.cls a.ori a.gl).w p == 1

/-- The slot whose path ends at the f-vertex `p`. -/
def endAt (a : Arr) (p : ℕ) : Option ℕ :=
  (List.range a.cls.length).find? fun s => (startOf a s + slotL a s) % 17 == p

/-- The slot whose path starts at the f-vertex `q`. -/
def startAt (a : Arr) (q : ℕ) : Option ℕ :=
  (List.range a.cls.length).find? fun s => startOf a s % 17 == q

/-- The label of the type vertex `v` of slot `s`: the f-label of its path position, else a cluster label. -/
def labOf (a : Arr) (s v : ℕ) : Lab :=
  match posIn ((slotT a s).path.map Fin.val) v with
  | some i => Lab.f ((startOf a s + i) % 17)
  | none => Lab.c s v

/-! ### Gap faces -/

/-- The labels of the gap face `p` after `v p` (traversal order of G). -/
def leftSide (a : Arr) (p : ℕ) : Option (List Lab) :=
  if isGapPos a ((p + 16) % 17) then some [Lab.sp p]
  else (endAt a p).map fun s => (arcR (slotT a s)).tail.map (labOf a s)

/-- The labels of the gap face `p` after `v (p + 1)` against the traversal order of G. -/
def rightSide (a : Arr) (p : ℕ) : Option (List Lab) :=
  if isGapPos a ((p + 1) % 17) then some [Lab.sp ((p + 1) % 17)]
  else (startAt a ((p + 1) % 17)).map fun s => (arcL (slotT a s)).tail.map (labOf a s)

/-- The cycle of the gap face `p` (traversal order of G from the reversed f-dart `p`); `none` if a side is missing
or the arcs do not fit into the size of the word. -/
def gapCyc (a : Arr) (p : ℕ) : Option (List Lab) :=
  match leftSide a p, rightSide a p with
  | some l, some r =>
    if 2 + l.length + r.length ≤ getW a.word p then
      some ([Lab.f ((p + 1) % 17), Lab.f p] ++ l ++
        (List.range (getW a.word p - 2 - l.length - r.length)).map (Lab.g p) ++ r.reverse)
    else none
  | _, _ => none

/-! ### Model faces -/

inductive FD where
  | cl (s m : ℕ)
  | gp (p : ℕ)
  deriving DecidableEq, Inhabited

/-- Insert by a key (stable for equal keys: before the first larger key). -/
def insKey (key : ℕ → ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insKey key x ys

/-- Insertion sort by a key. -/
def sortKey (key : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => insKey key x (sortKey key xs)

/-- The base position of the window: its first entry (S17B's base `min W` when `W` is sorted). -/
def wBase (W : List ℕ) : ℕ := W.headD 0

/-- A position relative to the base of the window. -/
def relP (W : List ℕ) (p : ℕ) : ℕ := (p + 17 - wBase W) % 17

/-- The slots with a chain position in the window, sorted by their start relative to the base. -/
def cinOf (a : Arr) (W : List ℕ) : List ℕ :=
  sortKey (fun s => (startOf a s + 17 - wBase W) % 17) ((List.range a.cls.length).filter fun s =>
    (List.range (slotL a s)).any fun k => W.contains ((startOf a s + k) % 17))

/-- A gap face of the window that is modelled: gap position, class not B, cycle defined. -/
def gapIn (a : Arr) (p : ℕ) : Bool := isGapPos a p && getW a.word p != 0 && (gapCyc a p).isSome

def descs (a : Arr) (W : List ℕ) : List FD :=
  ((cinOf a W).flatMap fun s => (List.range (slotT a s).faces.length).map (FD.cl s)) ++
    (W.filter (gapIn a)).map FD.gp

def fdCyc (a : Arr) : FD → List Lab
  | .cl s m => ((facesN (slotT a s)).getD m []).map (labOf a s)
  | .gp p => (gapCyc a p).getD []

/-- The f-position of a model face (`none` for a top). -/
def fdPos (a : Arr) : FD → Option ℕ
  | .cl s m => (posIn (slotT a s).rows m).map fun k => (startOf a s + k) % 17
  | .gp p => some p

/-! ### CNA rules -/

/-- K3: `x` is a 3-face at an f-position `q`, `y` is a top or at a position other than `q ± 1`. -/
def k3Rule (a : Arr) (x y : FD) : Bool :=
  (fdCyc a x).length == 3 &&
    match fdPos a x, fdPos a y with
    | some q, some q' => !((q' + 17 - q) % 17 == 1 || (q' + 17 - q) % 17 == 16)
    | some _, none => true
    | none, _ => false

/-- The K3t class of the edge `x → y` of face `m` of `T`: `some (m' + 3)` if another type face `m'` has `y → x`;
else `some 1` if `x → y` is an edge of the arc L; else `some 2` if `y → x` is an edge of the arc R; else `none`. -/
def k3tEdge (T : ClusterType) (m x y : ℕ) : Option ℕ :=
  match (List.range T.faces.length).find? (fun m' => m' != m && (findPair T m' y x).isSome) with
  | some m' => some (m' + 3)
  | none =>
    if (List.range ((arcL T).length - 1)).any
        (fun j => (arcL T).getD j 0 == x && (arcL T).getD (j + 1) 0 == y) then some 1
    else if (List.range ((arcR T).length - 1)).any
        (fun j => (arcR T).getD (j + 1) 0 == x && (arcR T).getD j 0 == y) then some 2
    else none

/-- The K3t data of a 3-face top `m` of `T`: the classes of its three edges (`none` if an edge has none). -/
def k3tData (T : ClusterType) (m : ℕ) : Option (List ℕ) :=
  let F := (facesN T).getD m []
  if F.length == 3 && !T.rows.contains m then
    match k3tEdge T m (F.getD 0 0) (F.getD 1 0), k3tEdge T m (F.getD 1 0) (F.getD 2 0),
        k3tEdge T m (F.getD 2 0) (F.getD 0 0) with
    | some e0, some e1, some e2 => some [e0, e1, e2]
    | _, _, _ => none
  else none

/-- K3t: `x` is a qualifying 3-face top of slot `s` and `y` is none of its allowed neighbours. -/
def k3tRule (a : Arr) (x y : FD) : Bool :=
  match x with
  | .cl s m =>
    match k3tData (slotT a s) m with
    | none => false
    | some es =>
      !(es.any fun e =>
          (decide (3 ≤ e) && y == FD.cl s (e - 3)) ||
          (e == 1 && fdPos a y == some ((startOf a s + 16) % 17)) ||
          (e == 2 && fdPos a y == some ((startOf a s + slotL a s) % 17)))
  | .gp _ => false

/-- The pair rule: `|x| + |y| - 2 ∈ U7`. -/
def pairRule (a : Arr) (x y : FD) : Bool := inU7 ((fdCyc a x).length + (fdCyc a y).length - 2)

/-- Same slot, no common label. -/
def sameRule (a : Arr) (x y : FD) : Bool :=
  match x, y with
  | .cl s _, .cl s' _ => s == s' && !((fdCyc a x).any fun l => (fdCyc a y).contains l)
  | _, _ => false

def cnaRule (a : Arr) (x y : FD) : Bool :=
  k3Rule a x y || k3Rule a y x || k3tRule a x y || k3tRule a y x || pairRule a x y || sameRule a x y

/-! ### Forced identifications (common ends) -/

/-- Common end: the arcs L and R end at the same vertex `z`, and a type face has `arcL[-2], z, arcR[-2]`. -/
def ceOK (T : ClusterType) : Bool :=
  decide (2 ≤ (arcL T).length) && decide (2 ≤ (arcR T).length) &&
    (arcL T).getD ((arcL T).length - 1) 0 == (arcR T).getD ((arcR T).length - 1) 0 &&
    (findTri T ((arcL T).getD ((arcL T).length - 2) 0) ((arcL T).getD ((arcL T).length - 1) 0)
      ((arcR T).getD ((arcR T).length - 2) 0)).isSome

/-- The common-end identifications of the window (labels): for a slot of the window with a common end and both end
gap faces modelled, the label after `z` on the gap face after the slot and the label before `z` on the gap face
before the slot. -/
def forcedPairs (a : Arr) (W : List ℕ) (ds : List FD) : List (Lab × Lab) :=
  (cinOf a W).filterMap fun s =>
    let T := slotT a s
    let pA := (startOf a s + 16) % 17
    let pB := (startOf a s + slotL a s) % 17
    if ceOK T && ds.contains (FD.gp pA) && ds.contains (FD.gp pB) && !isGapPos a (startOf a s % 17) &&
        startAt a (startOf a s % 17) == some s && !isGapPos a ((pB + 16) % 17) && endAt a pB == some s then
      match gapCyc a pA, gapCyc a pB with
      | some cA, some cB =>
        some (cB.getD ((arcR T).length + 1) default, cA.getD (cA.length - (arcL T).length) default)
      | _, _ => none
    else none

/-! ### The model -/

/-- The guide of a certificate run: search order, forced chords, witness cycle, T7 hints. -/
structure Guide where
  order : List (ℕ × ℕ)
  forcedCh : List (ℕ × ℕ)
  wit : List ℕ
  hints : List (List ℕ)

def lmIdx (names : List Lab) (x : Lab) : ℕ := (posIn names x).getD 0

def fposOf (names : List Lab) : List (ℕ × ℕ) :=
  (List.range names.length).filterMap fun i =>
    match names.getD i default with
    | Lab.f p => some (i, p)
    | _ => none

/-- The allowed faces of every f-label: the faces whose f-edge has the label's position as an end. -/
def allowL (fp : List (ℕ × ℕ)) (fcp : List ℕ) : List (ℕ × ℕ) :=
  fp.map fun ip => (ip.1, (List.range fcp.length).foldl (fun acc j =>
    if fcp.getD j 0 != 0 && (ip.2 == fcp.getD j 0 - 1 || ip.2 == fcp.getD j 0 % 17) then acc ||| (1 <<< j)
    else acc) 0)

def fedgesOf (fp : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  fp.filterMap fun ip => (fp.find? fun jq => jq.2 == (ip.2 + 1) % 17).map fun jq => (ip.1, jq.1)

def mergeRep (fz : List (ℕ × ℕ)) (x : ℕ) : ℕ := fz.foldl (fun r e => if r == e.2 then e.1 else r) x

/-- CNA pairs: no common label after the forced identifications, and a CNA rule. -/
def cnaOf (a : Arr) (ds : List FD) (faces : List (List ℕ)) (fz : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range ds.length).flatMap fun i => ((List.range ds.length).filter (fun j => decide (i < j))).filterMap
    fun j =>
      if !(((faces.getD i []).map (mergeRep fz)).any fun l => ((faces.getD j []).map (mergeRep fz)).contains l) &&
          cnaRule a (ds.getD i default) (ds.getD j default) then some (i, j) else none

/-- The sizes at the f-edge starts of the model (positions relative to the base; `0` elsewhere): the only entries
that the T6 leaves read. -/
def szatOf (a : Arr) (W : List ℕ) (fp : List (ℕ × ℕ)) : List ℕ :=
  (List.range 17).map fun q =>
    if (fp.any fun ip => ip.2 == q) && (fp.any fun ip => ip.2 == (q + 1) % 17) then
      getW a.word ((q + wBase W) % 17)
    else 0

/-- **The model of the window `W` of the arrangement `a`** with the guide `g` (positions relative to the base
`wBase W`). -/
def lmOf (a : Arr) (W : List ℕ) (g : Guide) : LModel :=
  let ds := descs a W
  let fl := ds.map (fdCyc a)
  let names := dedupL fl.flatten
  let faces := fl.map fun cy => cy.map (lmIdx names)
  let fp := (fposOf names).map fun ip => (ip.1, relP W ip.2)
  let fcp := ds.map fun d => match fdPos a d with | some p => relP W p + 1 | none => 0
  let fz := (forcedPairs a W ds).map fun xy => (lmIdx names xy.1, lmIdx names xy.2)
  { nl := names.length, faces := faces, fpos := fp, allow := allowL fp fcp, fedges := fedgesOf fp,
    forced := fz, cna := cnaOf a ds faces fz, order := g.order, fcp := fcp, forcedCh := g.forcedCh,
    wit := g.wit, szat := szatOf a W fp, hints := g.hints, K := 17 }

/-! ### Side conditions -/

/-- The type checks of a slot. -/
def slotOK (a : Arr) (s : ℕ) : Bool :=
  decide (a.cls.getD s 99 < 23) && (slotT a s).path.length == slotL a s + 1 && rowOK (slotT a s) &&
    arcOKR (slotT a s) && arcOKL (slotT a s)

/-- Face `m'` of `T` has a vertex that face `m` lacks. -/
def faceSetsDiffer (T : ClusterType) (m m' : ℕ) : Bool :=
  ((facesN T).getD m' []).any fun v => !((facesN T).getD m []).contains v

/-- At most one slot of the window has tops; its tops have pairwise different vertex sets. -/
def topsOK (a : Arr) (W : List ℕ) : Bool :=
  let ts := (cinOf a W).filter fun s =>
    (List.range (slotT a s).faces.length).any fun m => !(slotT a s).rows.contains m
  decide (ts.length ≤ 1) && ts.all fun s =>
    (List.range (slotT a s).faces.length).all fun m => (List.range (slotT a s).faces.length).all fun m' =>
      m == m' || (slotT a s).rows.contains m || (slotT a s).rows.contains m' || faceSetsDiffer (slotT a s) m m'

/-- Two different model faces have different f-positions. -/
def posDistinct (a : Arr) (ds : List FD) : Bool :=
  ds.all fun d => ds.all fun d' => d == d' || match fdPos a d, fdPos a d' with
    | some q, some q' => q != q'
    | _, _ => true

/-- A gap size of a known class. -/
def gapKnown (v : ℕ) : Bool := v == 6 || v == 7 || v == 9 || v == 10

/-- **The side conditions of the soundness proof** (checked per model by `decide`). -/
def lmOK (a : Arr) (W : List ℕ) : Bool :=
  W.all (fun p => decide (p < 17)) && nodupN W &&
  (List.range a.cls.length).all (slotOK a) &&
  topsOK a W &&
  nodupB (descs a W) &&
  posDistinct a (descs a W) &&
  (descs a W).all (fun d => decide ((fdCyc a d).length < 129)) &&
  (W.filter (gapIn a)).all (fun p => gapKnown (getW a.word p)) &&
  (List.range 17).all (fun p => (isGapPos a p && (gapKnown (getW a.word p) || getW a.word p == 0)) ||
    (List.range a.cls.length).any fun s => (List.range (slotL a s)).any fun k =>
      (startOf a s + k) % 17 == p && decide (k < (slotT a s).rows.length) &&
        getW a.word p == ((facesN (slotT a s)).getD ((slotT a s).rows.getD k 0) []).length)

end Erdos64.Planar.L9

end
