/-
Erdős Problem 64 for cubic planar graphs: a kernel-light certificate checker for the size-17 IP (positions of
`vars17`, Nat data only) (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17IPGlue

/-!
# A Nat-valued branch-and-bound checker for `IP17`

The variables are the positions `0..38` of `vars17`; a vector is a `List ℕ` (`vars17.map x`).
* `ndot`, `vadd`, `vscale`, `vcomb`, `vle`, `lset`: Nat list operations; `ndot_vadd`, `ndot_vscale`, `ndot_vcomb`,
  `vle_ndot`, `ndot_mono`, `getD_lset`: their algebra.
* `NRow` (`∑ pos x + bn ≤ bp + ∑ neg x`), `NCert` (`dual`: a scale `d > 0` and Nat weights on the problem rows and on
  the bound rows `x ≤ hi`, `x ≥ lo`; `point`: all bounds equal to the counts of a point of `pts`; `split`),
  `NCert.ok` (Bool), `NCert.sound`.
* The data of the IP at 17 by position (`nG30`: 30 times the gains; the rows `nCap` .. `nSgHi`; the start bounds
  `nlo0`, `nhi0`), the bridges from the `ℚ` rows of `T54M17IPTab` (`holds_of_holdsV`, `nrows_F1`, `nrows_F2A`,
  `nrows_F2B`), `ip17_concl`, and `ip17Leaf_of_nok`: a checked Nat certificate gives `IP17Leaf`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open Erdos64.Planar.Top.Brg HK.S3

/-! ### Nat vectors -/

/-- The dot product (truncating). -/
def ndot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + ndot as bs

/-- The sum (padding). -/
def vadd : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: vadd as bs

/-- A multiple. -/
def vscale (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => c * a :: vscale c as

/-- The combination `∑ y_i r_i` (truncating). -/
def vcomb : List ℕ → List (List ℕ) → List ℕ
  | [], _ => []
  | _ :: _, [] => []
  | y :: ys, r :: rs => vadd (vscale y r) (vcomb ys rs)

/-- Pointwise `≤` (missing entries on the right are `0`). -/
def vle : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: as, [] => decide (a = 0) && vle as []
  | a :: as, b :: bs => decide (a ≤ b) && vle as bs

/-- Set the entry `w` (no change beyond the length). -/
def lset : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | _ :: l, 0, a => a :: l
  | b :: l, n + 1, a => b :: lset l n a

theorem ndot_nil_left (xs : List ℕ) : ndot [] xs = 0 := by
  cases xs <;> rfl

theorem ndot_nil_right (as : List ℕ) : ndot as [] = 0 := by
  cases as <;> rfl

theorem ndot_cons_cons (a b : ℕ) (as bs : List ℕ) : ndot (a :: as) (b :: bs) = a * b + ndot as bs := rfl

theorem ndot_vadd : ∀ (a b xs : List ℕ), ndot (vadd a b) xs = ndot a xs + ndot b xs
  | [], b, xs => by
    show ndot b xs = ndot [] xs + ndot b xs
    rw [ndot_nil_left, Nat.zero_add]
  | a :: as, [], xs => by
    show ndot (a :: as) xs = ndot (a :: as) xs + ndot [] xs
    rw [ndot_nil_left, Nat.add_zero]
  | a :: as, b :: bs, [] => by
    simp only [ndot_nil_right, Nat.add_zero]
  | a :: as, b :: bs, x :: xs => by
    show (a + b) * x + ndot (vadd as bs) xs = (a * x + ndot as xs) + (b * x + ndot bs xs)
    rw [ndot_vadd as bs xs]
    ring

theorem ndot_vscale (c : ℕ) : ∀ (a xs : List ℕ), ndot (vscale c a) xs = c * ndot a xs
  | [], xs => by
    show ndot [] xs = c * ndot [] xs
    rw [ndot_nil_left, Nat.mul_zero]
  | a :: as, [] => by
    rw [ndot_nil_right, ndot_nil_right, Nat.mul_zero]
  | a :: as, x :: xs => by
    show c * a * x + ndot (vscale c as) xs = c * (a * x + ndot as xs)
    rw [ndot_vscale c as xs]
    ring

theorem ndot_vcomb : ∀ (ys : List ℕ) (rs : List (List ℕ)) (xs : List ℕ),
    ndot (vcomb ys rs) xs = ndot ys (rs.map fun r => ndot r xs)
  | [], rs, xs => by
    show ndot [] xs = ndot [] (rs.map fun r => ndot r xs)
    rw [ndot_nil_left, ndot_nil_left]
  | y :: ys, [], xs => by
    show ndot [] xs = ndot (y :: ys) []
    rw [ndot_nil_left, ndot_nil_right]
  | y :: ys, r :: rs, xs => by
    show ndot (vadd (vscale y r) (vcomb ys rs)) xs = y * ndot r xs + ndot ys (rs.map fun r => ndot r xs)
    rw [ndot_vadd, ndot_vscale, ndot_vcomb ys rs xs]

theorem vle_ndot : ∀ (a b xs : List ℕ), vle a b = true → ndot a xs ≤ ndot b xs
  | [], b, xs, _ => by
    rw [ndot_nil_left]
    exact Nat.zero_le _
  | a :: as, [], [], _ => by
    simp only [ndot_nil_right, le_refl]
  | a :: as, [], x :: xs, h => by
    simp only [vle, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, h2⟩ := h
    have h3 := vle_ndot as [] xs h2
    rw [ndot_nil_left] at h3
    rw [ndot_cons_cons, ndot_nil_left, ha, Nat.zero_mul, Nat.zero_add]
    exact h3
  | a :: as, b :: bs, [], _ => by
    simp only [ndot_nil_right, le_refl]
  | a :: as, b :: bs, x :: xs, h => by
    simp only [vle, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, h2⟩ := h
    have h3 := vle_ndot as bs xs h2
    rw [ndot_cons_cons, ndot_cons_cons]
    have h4 : a * x ≤ b * x := Nat.mul_le_mul_right x hab
    omega

theorem ndot_mono : ∀ (a xs hs : List ℕ), (∀ j, xs.getD j 0 ≤ hs.getD j 0) → ndot a xs ≤ ndot a hs
  | [], xs, hs, _ => by
    rw [ndot_nil_left]
    exact Nat.zero_le _
  | a :: as, [], hs, _ => by
    rw [ndot_nil_right]
    exact Nat.zero_le _
  | a :: as, x :: xs, [], h => by
    have h0 := h 0
    rw [List.getD_cons_zero, List.getD_nil] at h0
    have ht := ndot_mono as xs [] fun j => by
      have := h (j + 1)
      rw [List.getD_cons_succ, List.getD_nil] at this
      rw [List.getD_nil]
      exact this
    rw [ndot_nil_right] at ht
    rw [ndot_cons_cons, ndot_nil_right]
    have hx : x = 0 := by omega
    rw [hx, Nat.mul_zero, Nat.zero_add]
    exact ht
  | a :: as, x :: xs, y :: ys, h => by
    have h0 := h 0
    rw [List.getD_cons_zero, List.getD_cons_zero] at h0
    have ht := ndot_mono as xs ys fun j => by
      have := h (j + 1)
      rw [List.getD_cons_succ, List.getD_cons_succ] at this
      exact this
    rw [ndot_cons_cons, ndot_cons_cons]
    have h4 : a * x ≤ a * y := Nat.mul_le_mul_left a h0
    omega

theorem getD_lset : ∀ (l : List ℕ) (w a j : ℕ),
    (lset l w a).getD j 0 = if j = w ∧ w < l.length then a else l.getD j 0
  | [], w, a, j => by
    rw [if_neg (by simp)]
    rfl
  | b :: l, 0, a, 0 => by
    rw [if_pos ⟨rfl, by simp⟩]
    rfl
  | b :: l, 0, a, j + 1 => by
    rw [if_neg (fun ⟨e1, _⟩ => by omega)]
    rfl
  | b :: l, w + 1, a, 0 => by
    rw [if_neg (fun ⟨e1, _⟩ => by omega)]
    rfl
  | b :: l, w + 1, a, j + 1 => by
    show (lset l w a).getD j 0 = _
    rw [getD_lset l w a j, List.length_cons, List.getD_cons_succ]
    by_cases h : j = w ∧ w < l.length
    · rw [if_pos h, if_pos ⟨by rw [h.1], by have := h.2; omega⟩]
    · rw [if_neg h, if_neg (fun ⟨e1, e2⟩ => h ⟨by omega, by omega⟩)]

/-- The bounds hold for the vector `xs` (positions; `0` beyond the lists). -/
def NInv (lo hi xs : List ℕ) : Prop := ∀ j, lo.getD j 0 ≤ xs.getD j 0 ∧ xs.getD j 0 ≤ hi.getD j 0

theorem ninv_hi {lo hi xs : List ℕ} (h : NInv lo hi xs) (w k : ℕ) (hx : xs.getD w 0 ≤ k) :
    NInv lo (lset hi w (min (hi.getD w 0) k)) xs := by
  intro j
  refine ⟨(h j).1, ?_⟩
  rw [getD_lset]
  split_ifs with hj
  · rw [hj.1]
    exact le_min (h w).2 hx
  · exact (h j).2

theorem ninv_lo {lo hi xs : List ℕ} (h : NInv lo hi xs) (w k : ℕ) (hx : k + 1 ≤ xs.getD w 0) :
    NInv (lset lo w (max (lo.getD w 0) (k + 1))) hi xs := by
  intro j
  refine ⟨?_, (h j).2⟩
  rw [getD_lset]
  split_ifs with hj
  · rw [hj.1]
    exact max_le (h w).1 hx
  · exact (h j).1

/-! ### Rows and certificates -/

/-- A row `∑ pos x + bn ≤ bp + ∑ neg x`. -/
structure NRow where
  pos : List ℕ
  neg : List ℕ
  bp : ℕ
  bn : ℕ

/-- The row holds for `xs`. -/
def NRow.Holds (r : NRow) (xs : List ℕ) : Prop := ndot r.pos xs + r.bn ≤ r.bp + ndot r.neg xs

theorem ndot_vcomb_map (ys : List ℕ) (prob : List NRow) (f : NRow → List ℕ) (xs : List ℕ) :
    ndot (vcomb ys (prob.map f)) xs = ndot ys (prob.map fun r => ndot (f r) xs) := by
  rw [ndot_vcomb, List.map_map]
  rfl

theorem rows_comb : ∀ (ys : List ℕ) (prob : List NRow) (xs : List ℕ), (∀ r ∈ prob, r.Holds xs) →
    ndot ys (prob.map fun r => ndot r.pos xs) + ndot ys (prob.map NRow.bn) ≤
      ndot ys (prob.map NRow.bp) + ndot ys (prob.map fun r => ndot r.neg xs)
  | [], prob, xs, _ => by
    simp only [ndot_nil_left, le_refl]
  | y :: ys, [], xs, _ => by
    simp only [List.map_nil, ndot_nil_right, le_refl]
  | y :: ys, r :: rs, xs, h => by
    have h1 : ndot r.pos xs + r.bn ≤ r.bp + ndot r.neg xs := h r List.mem_cons_self
    have h2 := rows_comb ys rs xs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    simp only [List.map_cons, ndot_cons_cons]
    have h3 : y * (ndot r.pos xs + r.bn) ≤ y * (r.bp + ndot r.neg xs) := Nat.mul_le_mul_left y h1
    rw [Nat.mul_add, Nat.mul_add] at h3
    omega

/-- A certificate: an LP dual leaf (scale `d`, weights `yp` on the problem rows, `yh` on `x ≤ hi`, `yl` on
`x ≥ lo`, by position), a point leaf (index into `pts`), or a split `x_w ≤ k` / `x_w ≥ k + 1`. -/
inductive NCert where
  | dual (d : ℕ) (yp yh yl : List ℕ)
  | point (i : ℕ)
  | split (w k : ℕ) (c1 c2 : NCert)

/-- **The check.** Gains `G` (scaled by `S`), target `T` (scaled by `S`). -/
def NCert.ok (S T : ℕ) (G vars : List ℕ) (pts : List (List ℕ)) (prob : List NRow) :
    NCert → List ℕ → List ℕ → Bool
  | .dual d yp yh yl, lo, hi =>
      decide (0 < d) &&
        vle (vadd (vscale d G) (vscale S (vadd (vcomb yp (prob.map NRow.neg)) yl)))
          (vscale S (vadd (vcomb yp (prob.map NRow.pos)) yh)) &&
        decide (S * (ndot yp (prob.map NRow.bp) + ndot yh hi) ≤
          T * d + S * (ndot yp (prob.map NRow.bn) + ndot yl lo))
  | .point i, lo, hi =>
      decide (i < pts.length) && decide (lo = vars.map fun v => (pts.getD i []).count v) &&
        decide (hi = vars.map fun v => (pts.getD i []).count v)
  | .split w k c1 c2, lo, hi =>
      NCert.ok S T G vars pts prob c1 lo (lset hi w (min (hi.getD w 0) k)) &&
        NCert.ok S T G vars pts prob c2 (lset lo w (max (lo.getD w 0) (k + 1))) hi

/-- **Soundness of the check.** -/
theorem NCert.sound (S T : ℕ) (G vars : List ℕ) (pts : List (List ℕ)) (prob : List NRow)
    (xs : List ℕ) (hprob : ∀ r ∈ prob, r.Holds xs) :
    ∀ (C : NCert) (lo hi : List ℕ), C.ok S T G vars pts prob lo hi = true → NInv lo hi xs →
      ndot G xs ≤ T ∨
        ∃ i < pts.length, ∀ j, xs.getD j 0 = (vars.map fun v => (pts.getD i []).count v).getD j 0
  | .dual d yp yh yl, lo, hi, hok, hinv => by
    left
    simp only [NCert.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hd, hv⟩, hr⟩ := hok
    have h1 := vle_ndot _ _ xs hv
    rw [ndot_vadd, ndot_vscale, ndot_vscale, ndot_vadd, ndot_vcomb_map, ndot_vscale, ndot_vadd,
      ndot_vcomb_map] at h1
    have h2 := rows_comb yp prob xs hprob
    have h3 : ndot yh xs ≤ ndot yh hi := ndot_mono yh xs hi fun j => (hinv j).2
    have h4 : ndot yl lo ≤ ndot yl xs := ndot_mono yl lo xs fun j => (hinv j).1
    have h2' := Nat.mul_le_mul_left S h2
    have h3' := Nat.mul_le_mul_left S h3
    have h4' := Nat.mul_le_mul_left S h4
    rw [Nat.mul_add, Nat.mul_add] at h2'
    rw [Nat.mul_add, Nat.mul_add] at hr
    rw [Nat.mul_add] at h1
    rw [Nat.mul_add] at h1
    have key : d * ndot G xs ≤ d * T := by
      rw [Nat.mul_comm d T]
      omega
    exact Nat.le_of_mul_le_mul_left key hd
  | .point i, lo, hi, hok, hinv => by
    right
    simp only [NCert.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hi', hlo⟩, hhi⟩ := hok
    refine ⟨i, hi', fun j => ?_⟩
    have := hinv j
    rw [hlo, hhi] at this
    omega
  | .split w k c1 c2, lo, hi, hok, hinv => by
    simp only [NCert.ok, Bool.and_eq_true] at hok
    by_cases hx : xs.getD w 0 ≤ k
    · exact NCert.sound S T G vars pts prob xs hprob c1 lo _ hok.1 (ninv_hi hinv w k hx)
    · exact NCert.sound S T G vars pts prob xs hprob c2 _ hi hok.2 (ninv_lo hinv w k (by omega))

/-! ### The IP at 17 by position -/

/-- `|P|` by position of `vars17`. -/
def nP17 : List ℕ := [2, 2, 2, 3, 3, 2, 3, 4, 4, 5, 5, 6, 3, 6, 4, 4, 5, 5, 6, 6, 6, 5, 3, 5, 6, 8, 6, 4, 5, 3, 4, 5,
  4, 5, 5, 4, 5, 8, 3]
def nFN17 : List ℕ := [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1,
  1, 1, 1, 1, 1, 1, 0]
def nMF17 : List ℕ := [1, 1, 1, 3, 3, 0, 4, 3, 4, 6, 5, 7, 3, 7, 0, 4, 6, 7, 8, 9, 8, 8, 0, 8, 8, 10, 8, 7, 7, 0, 0, 9,
  8, 8, 7, 8, 9, 14, 0]
def nSG17 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
  0, 0, 0, 0, 0, 0, 1]
/-- `6 six + M` by position. -/
def nMA17 : List ℕ := [1, 1, 1, 3, 3, 0, 4, 3, 4, 6, 5, 7, 3, 7, 0, 4, 6, 7, 8, 9, 8, 8, 0, 8, 8, 10, 8, 7, 7, 6, 6, 9,
  8, 8, 7, 8, 9, 14, 6]
/-- 30 times the gains `u17 - |P| / 3` by position. -/
def nG30 : List ℕ := [25, 22, 20, 50, 40, 10, 50, 40, 60, 70, 70, 100, 30, 100, 20, 40, 60, 75, 105, 110, 90, 85, 5,
  60, 85, 120, 70, 40, 65, 30, 40, 60, 55, 80, 65, 55, 80, 120, 30]
/-- The start bounds: `0 ≤ x ≤ 17 / |P|`. -/
def nlo0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]
def nhi0 : List ℕ := [8, 8, 8, 5, 5, 8, 5, 4, 4, 3, 3, 2, 5, 2, 4, 4, 3, 3, 2, 2, 2, 3, 5, 3, 2, 2, 2, 4, 3, 5, 4, 3,
  4, 3, 3, 4, 3, 2, 5]

def nCap : NRow := ⟨nP17, [], 17, 0⟩
def nFnLo : NRow := ⟨nFN17, [], 1, 0⟩
def nFnHi : NRow := ⟨[], nFN17, 0, 2⟩
def nMA : NRow := ⟨nMA17, [], 14, 0⟩
def nSgLo : NRow := ⟨nSG17, [], 2, 0⟩
def nMB : NRow := ⟨nMF17, [], 2, 0⟩
def nSgHi : NRow := ⟨[], nSG17, 0, 3⟩

def nprobF1 : List NRow := [nCap, nFnLo]
def nprobF2A : List NRow := [nCap, nFnHi, nMA, nSgLo]
def nprobF2B : List NRow := [nCap, nFnHi, nMB, nSgHi]

theorem getD_tail (l : List ℕ) (j : ℕ) : l.tail.getD j 0 = l.getD (j + 1) 0 := by
  cases l with
  | nil => simp
  | cons a l => simp

theorem ndot_cons_right (l : List ℕ) (y : ℕ) (ys : List ℕ) :
    ndot l (y :: ys) = l.getD 0 0 * y + ndot l.tail ys := by
  cases l with
  | nil => simp only [ndot_nil_left, List.getD_nil, List.tail_nil, Nat.zero_mul, Nat.zero_add]
  | cons a l => simp only [ndot_cons_cons, List.getD_cons_zero, List.tail_cons]

/-- The `ℚ` sum over a variable list as a dot product of positions. -/
theorem vsum_ndot (a : ℕ → ℚ) (x : ℕ → ℕ) (c : ℚ) : ∀ (vars pos neg : List ℕ),
    (∀ j < vars.length, a (vars.getD j 0) = c * ((pos.getD j 0 : ℚ) - (neg.getD j 0 : ℚ))) →
    vsum vars a x = c * ((ndot pos (vars.map x) : ℚ) - (ndot neg (vars.map x) : ℚ))
  | [], pos, neg, _ => by
    simp only [vsum, List.map_nil, List.sum_nil, ndot_nil_right, Nat.cast_zero, sub_self, mul_zero]
  | v :: vs, pos, neg, h => by
    have h0 := h 0 (by simp)
    rw [List.getD_cons_zero] at h0
    have ih := vsum_ndot a x c vs pos.tail neg.tail fun j hj => by
      have := h (j + 1) (by simp only [List.length_cons]; omega)
      rw [List.getD_cons_succ] at this
      rw [getD_tail, getD_tail]
      exact this
    have e : vsum (v :: vs) a x = a v * (x v : ℚ) + vsum vs a x := by
      unfold vsum
      simp only [List.map_cons, List.sum_cons]
    rw [e, ih, h0, List.map_cons, ndot_cons_right, ndot_cons_right]
    push_cast
    ring

theorem holds_of_holdsV (r : Row) (nr : NRow) (x : ℕ → ℕ)
    (hc : ∀ j < vars17.length, r.a (vars17.getD j 0) = 1 * ((nr.pos.getD j 0 : ℚ) - (nr.neg.getD j 0 : ℚ)))
    (hb : r.b = (nr.bp : ℚ) - (nr.bn : ℚ)) (h : HoldsV vars17 r x) : nr.Holds (vars17.map x) := by
  have e := vsum_ndot r.a x 1 vars17 nr.pos nr.neg hc
  unfold HoldsV at h
  rw [e, hb, one_mul] at h
  unfold NRow.Holds
  have h' : ((ndot nr.pos (vars17.map x) + nr.bn : ℕ) : ℚ) ≤ ((nr.bp + ndot nr.neg (vars17.map x) : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h'

theorem nrows_F1 (x : ℕ → ℕ) (h : ∀ r ∈ probF1, HoldsV vars17 r x) : ∀ r ∈ nprobF1, r.Holds (vars17.map x) := by
  intro r hr
  simp only [nprobF1, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact holds_of_holdsV capRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF1]))
  · exact holds_of_holdsV fnLoRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF1]))

theorem nrows_F2A (x : ℕ → ℕ) (h : ∀ r ∈ probF2A, HoldsV vars17 r x) :
    ∀ r ∈ nprobF2A, r.Holds (vars17.map x) := by
  intro r hr
  simp only [nprobF2A, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact holds_of_holdsV capRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2A]))
  · exact holds_of_holdsV fnHiRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2A]))
  · exact holds_of_holdsV mARow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2A]))
  · exact holds_of_holdsV sgLoRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2A]))

theorem nrows_F2B (x : ℕ → ℕ) (h : ∀ r ∈ probF2B, HoldsV vars17 r x) :
    ∀ r ∈ nprobF2B, r.Holds (vars17.map x) := by
  intro r hr
  simp only [nprobF2B, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact holds_of_holdsV capRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2B]))
  · exact holds_of_holdsV fnHiRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2B]))
  · exact holds_of_holdsV mBRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2B]))
  · exact holds_of_holdsV sgHiRow17 _ x (by decide +kernel) (by decide +kernel) (h _ (by simp [probF2B]))

theorem getD_map_lt (f : ℕ → ℕ) : ∀ (l : List ℕ) (j : ℕ), j < l.length → (l.map f).getD j 0 = f (l.getD j 0)
  | [], j, h => absurd h (by simp)
  | a :: l, 0, _ => rfl
  | a :: l, j + 1, h => by
    rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_map_lt f l j (by simpa using h)

theorem getD_ge : ∀ (l : List ℕ) (j : ℕ), l.length ≤ j → l.getD j 0 = 0
  | [], j, _ => by simp
  | a :: l, 0, h => absurd h (by simp)
  | a :: l, j + 1, h => by
    rw [List.getD_cons_succ]
    exact getD_ge l j (by simpa using h)

theorem exists_getD_of_mem : ∀ (l : List ℕ) (v : ℕ), v ∈ l → ∃ j < l.length, l.getD j 0 = v
  | [], v, h => by simp at h
  | a :: l, v, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, hjv⟩ := exists_getD_of_mem l v h'
      refine ⟨j + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.getD_cons_succ]
      exact hjv

theorem gain_bridge (x : ℕ → ℕ) :
    vsum vars17 gT17 x = 1 / 30 * ((ndot nG30 (vars17.map x) : ℚ) - (ndot [] (vars17.map x) : ℚ)) :=
  vsum_ndot gT17 x (1 / 30) vars17 nG30 [] (by decide +kernel)

/-- The conclusion of `NCert.sound` at 17 gives the conclusion of `IP17Leaf`. -/
theorem ip17_concl (x : ℕ → ℕ)
    (h : ndot nG30 (vars17.map x) ≤ 220 ∨ ∃ i < ptsIP17.length, ∀ j, (vars17.map x).getD j 0 =
      (vars17.map fun v => (ptsIP17.getD i []).count v).getD j 0) :
    vsum vars17 gT17 x ≤ 22 / 3 ∨ ∃ q ∈ ptsIP17, ∀ v ∈ vars17, x v = q.count v := by
  rcases h with h | ⟨i, hi, hj⟩
  · left
    rw [gain_bridge x]
    have h1 : ((ndot nG30 (vars17.map x) : ℕ) : ℚ) ≤ 220 := by exact_mod_cast h
    have h0 : ((ndot [] (vars17.map x) : ℕ) : ℚ) = 0 := by rw [ndot_nil_left, Nat.cast_zero]
    rw [h0]
    linarith
  · right
    refine ⟨ptsIP17.getD i [], getD_mem' _ _ hi, fun v hv => ?_⟩
    obtain ⟨j, hjl, hjv⟩ := exists_getD_of_mem vars17 v hv
    have := hj j
    rw [getD_map_lt x vars17 j hjl, getD_map_lt _ vars17 j hjl, hjv] at this
    exact this

/-- The start bounds hold. -/
theorem ninv0_of (x : ℕ → ℕ) (h : PInv vars17 ctxLo ctxHi [] x) : NInv nlo0 nhi0 (vars17.map x) := by
  have hhi : ∀ j < vars17.length, nhi0.getD j 0 = 17 / ipP17.getD (vars17.getD j 0) 0 := by decide +kernel
  have hlo39 : ∀ j < 39, nlo0.getD j 0 = 0 := by decide +kernel
  have hlen0 : nlo0.length = 39 := by decide +kernel
  have hlo : ∀ j, nlo0.getD j 0 = 0 := by
    intro j
    by_cases hj : j < 39
    · exact hlo39 j hj
    · exact getD_ge nlo0 j (by omega)
  intro j
  refine ⟨by rw [hlo j]; exact Nat.zero_le _, ?_⟩
  by_cases hj : j < vars17.length
  · rw [getD_map_lt x vars17 j hj, hhi j hj]
    exact (h.1 _ (getD_mem' _ _ hj)).2
  · rw [getD_ge (vars17.map x) j (by rw [List.length_map]; omega)]
    exact Nat.zero_le _

/-- **A checked Nat certificate gives the leaf statement.** -/
theorem ip17Leaf_of_nok (prob : List Row) (nprob : List NRow)
    (hrows : ∀ x : ℕ → ℕ, (∀ r ∈ prob, HoldsV vars17 r x) → ∀ r ∈ nprob, r.Holds (vars17.map x))
    (C : NCert) (hok : C.ok 30 220 nG30 vars17 ptsIP17 nprob nlo0 nhi0 = true) : IP17Leaf prob := by
  intro x hR hinv
  exact ip17_concl x (NCert.sound 30 220 nG30 vars17 ptsIP17 nprob (vars17.map x) (hrows x hR) C nlo0 nhi0 hok
    (ninv0_of x hinv))

/-- **The leaf statement from a case tree of checked pieces** (the form of the generated top tree). -/
theorem ip17Leaf_of_tree (prob : List Row) (nprob : List NRow)
    (hrows : ∀ x : ℕ → ℕ, (∀ r ∈ prob, HoldsV vars17 r x) → ∀ r ∈ nprob, r.Holds (vars17.map x))
    (hK : ∀ xs : List ℕ, (∀ r ∈ nprob, r.Holds xs) → NInv nlo0 nhi0 xs →
      ndot nG30 xs ≤ 220 ∨
        ∃ i < ptsIP17.length, ∀ j, xs.getD j 0 = (vars17.map fun v => (ptsIP17.getD i []).count v).getD j 0) :
    IP17Leaf prob := by
  intro x hR hinv
  exact ip17_concl x (hK (vars17.map x) (hrows x hR) (ninv0_of x hinv))

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.NCert.sound
#print axioms Erdos64.Planar.Top.T54M.nrows_F1
#print axioms Erdos64.Planar.Top.T54M.nrows_F2A
#print axioms Erdos64.Planar.Top.T54M.nrows_F2B
#print axioms Erdos64.Planar.Top.T54M.ip17_concl
#print axioms Erdos64.Planar.Top.T54M.ip17Leaf_of_nok
#print axioms Erdos64.Planar.Top.T54M.ip17Leaf_of_tree
