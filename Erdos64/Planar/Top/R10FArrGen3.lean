/-
Erdős Problem 64 for cubic planar graphs: pilot (c) of the size-17 engine bridge, the arrangement generator in a
kernel-friendly form (agent R10F, 2026-12-09). Same rules and data as `R10FArrGen2` (which the queue killed at 4.5 GB
in 23 s: a `List` word and `foldl` closures in the kernel). Here the word is a `Nat` with 4 bits per position (the
kernel computes `>>>`, `&&&`, `^^^`, `<<<` on literals), the DFS has explicit branches, and the count of a point is
split by the cyclic order of its clusters (one `decide +kernel` per order). Python twin:
`fullproof/lean/R10F/scripts/r10f_arrgen_twin.py` (run 102: the per-order counts).
-/
module

public import Erdos64.Planar.Top.BrgLP

/-!
# The arrangement generator at length 17, kernel form (pilot)

Positions `0 .. 16`; digit `p` of the word `w` (bits `4p .. 4p + 3`) is the size at position `p`: a chain size
(3, 5, 6, 9), or at a gap position `1` (not assigned), `6`, `7`, `9`, `10`, or `0` (class B).
`countOrder first perm`: the number of (orientations, gap lengths, gap classes) solutions of the cyclic order
`first :: perm` (S17B's `nsol` restricted to this order).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17K

/-- Chain sizes in type order (class codes as in `R10FArrGen2`). -/
def chainOf : ℕ → List ℕ
  | 0 | 1 | 2 => [3]
  | 3 | 4 | 6 => [3, 5]
  | 5 => [5]
  | 7 => [3, 5, 3]
  | 8 => [6, 3, 6]
  | 9 => [6, 3, 6, 5]
  | 10 => [3, 5, 6, 3]
  | 11 => [6, 3, 6, 5, 3]
  | 12 => [3, 6]
  | 13 | 18 | 19 => [5, 3, 9, 3, 5]
  | 14 => [6, 5, 6]
  | 15 => [3, 6, 5]
  | 16 => [3, 6, 6, 3]
  | 17 => [3, 9, 3, 5]
  | 20 => [6, 3, 6, 6, 3]
  | 21 => [6, 6, 5, 3]
  | 22 => [6, 6]
  | _ => []

/-- Forced-arc sums at the end `P[0]` (R-e). -/
def arcL : ℕ → List ℕ
  | 3 | 4 | 7 | 10 => [8]
  | 6 => [8, 8]
  | 12 | 15 | 16 => [9]
  | 17 => [12]
  | 19 => [8, 12]
  | _ => []

/-- Forced-arc sums at the end `P[-1]` (R-e). -/
def arcR : ℕ → List ℕ
  | 6 | 7 | 11 | 21 => [8]
  | 10 | 16 | 20 => [9]
  | 18 | 19 => [8, 12]
  | _ => []

/-- Common end (R-f): the size of the face at the common end vertex, `0` if none. -/
def ceOf : ℕ → ℕ
  | 0 | 1 | 2 | 6 => 3
  | 7 => 5
  | 19 => 9
  | _ => 0

/-- Flank kinds (R-d): 1 S3a, 2 S3b, 3 S3c, 4 S35a, 5 S35b, 0 none. -/
def flankKind : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | _ => 0

/-- The lengths of `U7`. -/
def inU7 (n : ℕ) : Bool := n == 4 || n == 8 || n == 16 || n == 32 || n == 64 || n == 128

/-- Digit `p` of the word. -/
def getW (w p : ℕ) : ℕ := (w >>> (4 * p)) &&& 15

/-- The word with digit `p` set to `v` (`v < 16`). -/
def setW (w p v : ℕ) : ℕ := w ^^^ ((getW w p ^^^ v) <<< (4 * p))

/-- The constraints (as in `R10FArrGen2`). -/
inductive ACon where
  | pair (a b : ℕ)
  | rb (a m b : ℕ)
  | tri (a b s : ℕ)
  | arc (e s : ℕ)
  | fl1 (a b k : ℕ)
  | fl2 (e k : ℕ)

namespace ACon

/-- The positions of a constraint. -/
def pos : ACon → List ℕ
  | pair a b => [a, b]
  | rb a m b => [a, m, b]
  | tri a b _ => [a, b]
  | arc e _ => [e]
  | fl1 a b _ => [a, b]
  | fl2 e _ => [e]

/-- The test of a constraint on an assigned word (`0` = class B). -/
def ok (w : ℕ) : ACon → Bool
  | pair a b =>
    let x := getW w a
    let y := getW w b
    x == 0 || y == 0 || !inU7 (x + y - 2)
  | rb a m b => !(getW w m == 6 && getW w a == 3 && getW w b == 3)
  | tri a b s =>
    let x := getW w a
    let y := getW w b
    x == 0 || y == 0 || !inU7 (x + y + s - 6)
  | arc e s =>
    let x := getW w e
    x == 0 || !inU7 (x + s - 6)
  | fl1 a b k =>
    let x := getW w a
    let y := getW w b
    if k == 1 then (x == 9 && y == 0) || (x == 0 && y == 9)
    else if k == 2 then (x == 10 && y == 0) || (x == 0 && y == 10)
    else (x == 10 && y == 10) || (x == 0 && y == 0)
  | fl2 e k =>
    let x := getW w e
    if k == 4 then x == 9 else x == 10 || x == 0

end ACon

/-- The cluster constraints of a cluster of class `c`, orientation `o`, start `p`. -/
def clusterCons (c : ℕ) (o : Bool) (p : ℕ) : List ACon :=
  let L := (chainOf c).length
  let before := (p + 16) % 17
  let after := (p + L) % 17
  let e0 := if o then before else after
  let eL := if o then after else before
  let k := flankKind c
  (if 1 ≤ k ∧ k ≤ 3 then [ACon.fl1 before after k] else []) ++
  (if k == 4 || k == 5 then [ACon.fl2 e0 k] else []) ++
  (arcL c).map (ACon.arc e0) ++ (arcR c).map (ACon.arc eL) ++
  (if ceOf c == 0 then [] else [ACon.pair e0 eL, ACon.tri e0 eL (ceOf c)])

/-- The chain sizes of one cluster written into the word. -/
def writeChain (o : Bool) (p L : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, w => w
  | s :: ss, j, w => writeChain o p L ss (j + 1) (setW w (if o then p + j else p + L - 1 - j) s)

/-- A template: word, gap positions (increasing), constraints. -/
structure Tpl where
  w : ℕ
  gaps : List ℕ
  cons : List ACon

/-- The template of the clusters `cs` with orientations `os` and gap lengths `gs`, from position `p`. -/
def buildAux : List ℕ → List Bool → List ℕ → ℕ → ℕ → List ℕ → List ACon → Tpl
  | c :: cs, o :: os, g :: gs, p, w, gp, cons =>
    let L := (chainOf c).length
    buildAux cs os gs (p + L + g) (writeChain o p L (chainOf c) 0 w)
      (gp ++ (List.range g).map (fun j => (p + L + j) % 17)) (cons ++ clusterCons c o p)
  | _, _, _, _, w, gp, cons => ⟨w, gp, cons⟩

/-- R-a, R-b at every position and R-c at the chain 3-faces. -/
def globalCons (w : ℕ) : List ACon :=
  (List.range 17).foldr (fun i acc =>
    let a := (i + 16) % 17
    let b := (i + 1) % 17
    ACon.pair i b :: ACon.rb a i b :: ((if getW w i == 3 then [ACon.pair a b, ACon.tri a b 3] else []) ++ acc)) []

/-- The empty word: `1` at every position. -/
def w0 : ℕ := (List.range 17).foldl (fun w p => w + (1 <<< (4 * p))) 0

/-- The template of one cyclic order, orientations and gap lengths. -/
def build (order : List ℕ) (o : List Bool) (gl : List ℕ) : Tpl :=
  let t := buildAux order o gl 0 w0 [] []
  ⟨t.w, t.gaps, globalCons t.w ++ t.cons⟩

/-- The largest gap position of a constraint, `17` if none. -/
def maxGap (w : ℕ) (c : ACon) : ℕ :=
  c.pos.foldl (fun acc q => if getW w q == 1 then (if acc == 17 then q else max acc q) else acc) 17

/-- The count of the gap-class assignments (explicit branches for 6, 7, 9, 10, B). -/
def dfs : List (ℕ × List ACon) → ℕ → ℕ
  | [], _ => 1
  | (g, bin) :: rest, w =>
    (if bin.all (fun c => c.ok (setW w g 6)) then dfs rest (setW w g 6) else 0) +
    (if bin.all (fun c => c.ok (setW w g 7)) then dfs rest (setW w g 7) else 0) +
    (if bin.all (fun c => c.ok (setW w g 9)) then dfs rest (setW w g 9) else 0) +
    (if bin.all (fun c => c.ok (setW w g 10)) then dfs rest (setW w g 10) else 0) +
    (if bin.all (fun c => c.ok (setW w g 0)) then dfs rest (setW w g 0) else 0)

/-- The solutions of one template. -/
def countT (t : Tpl) : ℕ :=
  if (t.cons.filter fun c => maxGap t.w c == 17).all (fun c => c.ok t.w) then
    dfs (t.gaps.map fun g => (g, t.cons.filter fun c => maxGap t.w c == g)) t.w
  else 0

/-- All orientation vectors of length `n`. -/
def orients : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (orients n).foldr (fun o acc => (true :: o) :: (false :: o) :: acc) []

/-- The compositions of `t` into `k` parts, each at least 1. -/
def comps : ℕ → ℕ → List (List ℕ)
  | t, 0 => if t == 0 then [[]] else []
  | t, k + 1 => (List.range t).foldr (fun i acc => (comps (t - (i + 1)) k).map ((i + 1) :: ·) ++ acc) []

/-- **The solutions of one cyclic order** `first :: perm` (all orientations and gap lengths). -/
def countOrder (first : ℕ) (perm : List ℕ) : ℕ :=
  let order := first :: perm
  let m := order.length
  let G := 17 - order.foldl (fun s c => s + (chainOf c).length) 0
  (orients m).foldl (fun acc o => (comps G m).foldl (fun acc gl => acc + countT (build order o gl)) acc) 0

/-- Point 1 of S17B ({S35a, S636, S63653, T66566}), the order S35a, S636, S63653, T66566: 1,200 solutions. -/
theorem count_p1_o1 : countOrder 3 [8, 11, 14] = 1200 := by
  decide +kernel

/-- Point 1, the order S35a, S636, T66566, S63653: 1,400 solutions. -/
theorem count_p1_o2 : countOrder 3 [8, 14, 11] = 1400 := by
  decide +kernel

end Erdos64.Planar.Top.R10F.Arr17K

end

#print axioms Erdos64.Planar.Top.R10F.Arr17K.count_p1_o1
#print axioms Erdos64.Planar.Top.R10F.Arr17K.count_p1_o2
