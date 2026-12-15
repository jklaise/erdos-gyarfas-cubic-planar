/-
Erdős Problem 64 for cubic planar graphs: the certificate checker of the size-17 IP (vector form, with point leaves)
(agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17Split

/-!
# A branch-and-bound checker with point leaves

For a vector `x : ℕ → ℕ` over a variable list `vars` (without repetition) and problem rows `prob` that hold for `x`:
* `PCert`: `dual` (an LP dual over the problem rows, the bound rows `x_v ≤ hi v`, `-x_v ≤ -lo v` and the zero-set rows
  `∑_{v ∈ T} x_v ≥ 1`), `point i` (all variables are fixed by the bounds to the counts of the point `i` of `pts`),
  `split1 w k` (`x_w ≤ k` or `x_w ≥ k + 1`), `splitZ T` (`∑_{v ∈ T} x_v = 0` or `≥ 1`).
* `PCert.sound`: if the check passes and the bounds and zero-set rows hold, then `∑ g x ≤ target` or `x` is one of the
  points of `pts`.
The rows and the LP dual check are those of `BrgLP` (`Row`, `comb`, `combRhs`, `dualOK`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open Finset Erdos64.Planar.Top.Brg

/-- The sum `∑ a(v) x(v)` over a variable list. -/
def vsum (vars : List ℕ) (a : ℕ → ℚ) (x : ℕ → ℕ) : ℚ := (vars.map fun v => a v * (x v : ℚ)).sum

/-- A row holds for the vector `x`. -/
def HoldsV (vars : List ℕ) (r : Row) (x : ℕ → ℕ) : Prop := vsum vars r.a x ≤ r.b

theorem vsum_lin (vars : List ℕ) (a b : ℕ → ℚ) (c : ℚ) (x : ℕ → ℕ) :
    vsum vars (fun j => c * a j + b j) x = c * vsum vars a x + vsum vars b x := by
  unfold vsum
  induction vars with
  | nil => simp
  | cons v t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem vsum_zero (vars : List ℕ) (x : ℕ → ℕ) : vsum vars (fun _ => 0) x = 0 := by
  unfold vsum
  induction vars with
  | nil => simp
  | cons v t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem vsum_neg (vars : List ℕ) (a : ℕ → ℚ) (x : ℕ → ℕ) :
    vsum vars (fun j => -a j) x = -vsum vars a x := by
  have h := vsum_lin vars a (fun _ => 0) (-1) x
  rw [vsum_zero] at h
  simp only [add_zero, neg_one_mul] at h
  exact h

theorem vsum_mono (vars : List ℕ) (a b : ℕ → ℚ) (x : ℕ → ℕ) (h : ∀ j ∈ vars, a j ≤ b j) :
    vsum vars a x ≤ vsum vars b x := by
  unfold vsum
  induction vars with
  | nil => simp
  | cons v t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : a v * (x v : ℚ) ≤ b v * (x v : ℚ) :=
      mul_le_mul_of_nonneg_right (h v (by simp)) (by positivity)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    linarith

theorem vsum_natCast (vars : List ℕ) (n : ℕ → ℕ) (x : ℕ → ℕ) :
    vsum vars (fun v => (n v : ℚ)) x = (((vars.map fun v => n v * x v).sum : ℕ) : ℚ) := by
  unfold vsum
  induction vars with
  | nil => simp
  | cons v t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    push_cast
    ring

/-- One term of a sum with nonnegative coefficients is at most the sum. -/
theorem term_le_vsum (vars : List ℕ) (a : ℕ → ℚ) (x : ℕ → ℕ) (ha : ∀ j ∈ vars, 0 ≤ a j) {v : ℕ}
    (hv : v ∈ vars) : a v * (x v : ℚ) ≤ vsum vars a x := by
  unfold vsum
  apply List.single_le_sum
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    exact mul_nonneg (ha j hj) (by positivity)
  · exact List.mem_map.2 ⟨v, hv, rfl⟩

theorem vsum_ind_out (t : List ℕ) (v : ℕ) (c : ℚ) (x : ℕ → ℕ) (hv : v ∉ t) :
    vsum t (fun j => if j = v then c else 0) x = 0 := by
  unfold vsum
  induction t with
  | nil => simp
  | cons u t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hu : u ≠ v := fun h => hv (h ▸ List.mem_cons_self)
    rw [if_neg hu, ih (fun h => hv (List.mem_cons_of_mem _ h))]
    ring

theorem vsum_ind (vars : List ℕ) (hnd : vars.Nodup) (v : ℕ) (c : ℚ) (x : ℕ → ℕ) (hv : v ∈ vars) :
    vsum vars (fun j => if j = v then c else 0) x = c * (x v : ℚ) := by
  induction vars with
  | nil => simp at hv
  | cons u t ih =>
    have hnd' := List.nodup_cons.1 hnd
    have e : vsum (u :: t) (fun j => if j = v then c else 0) x =
        (if u = v then c else 0) * (x u : ℚ) + vsum t (fun j => if j = v then c else 0) x := by
      unfold vsum
      simp only [List.map_cons, List.sum_cons]
    rw [e]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, vsum_ind_out t u c x hnd'.1]
      ring
    · rw [if_neg huv, ih hnd'.2 (by simpa [Ne.symm huv] using hv)]
      ring

/-- **LP duality for vectors** (the easy direction). -/
theorem dualOK_soundV (vars : List ℕ) (g : ℕ → ℚ) (target : ℚ) (L : List (ℚ × Row)) (x : ℕ → ℕ)
    (hok : dualOK vars g target L = true) (hrows : ∀ p ∈ L, HoldsV vars p.2 x) : vsum vars g x ≤ target := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hy, hg⟩, ht⟩ := hok
  have h1 : vsum vars g x ≤ vsum vars (comb L) x := vsum_mono vars g (comb L) x hg
  have h2 : ∀ L' : List (ℚ × Row), (∀ p ∈ L', 0 ≤ p.1 ∧ HoldsV vars p.2 x) →
      vsum vars (comb L') x ≤ combRhs L' := by
    intro L'
    induction L' with
    | nil =>
      intro _
      have e : vsum vars (comb []) x = 0 := vsum_zero vars x
      rw [e]
      simp [combRhs]
    | cons p t ih =>
      intro hp
      have hp0 := hp p (by simp)
      have ht' := ih (fun q hq => hp q (by simp [hq]))
      have e : vsum vars (comb (p :: t)) x = p.1 * vsum vars p.2.a x + vsum vars (comb t) x :=
        vsum_lin vars p.2.a (comb t) p.1 x
      have hr : combRhs (p :: t) = p.1 * p.2.b + combRhs t := rfl
      rw [e, hr]
      have : p.1 * vsum vars p.2.a x ≤ p.1 * p.2.b := mul_le_mul_of_nonneg_left hp0.2 hp0.1
      linarith
  have h3 := h2 L (fun p hp => ⟨hy p hp, hrows p hp⟩)
  linarith

/-- The bound row `x_v ≤ h`. -/
def hiRowV (v h : ℕ) : Row := ⟨fun j => if j = v then 1 else 0, (h : ℚ)⟩

/-- The bound row `-x_v ≤ -l`. -/
def loRowV (v l : ℕ) : Row := ⟨fun j => if j = v then -1 else 0, -(l : ℚ)⟩

/-- The zero-set row `-∑_{v ∈ T} x_v ≤ -1`. -/
def ge1Row (T : List ℕ) : Row := ⟨fun j => if j ∈ T then -1 else 0, -1⟩

/-- A function with one value changed. -/
def upd (f : ℕ → ℕ) (w c : ℕ) : ℕ → ℕ := fun v => if v = w then c else f v

/-- A certificate of the vector program. -/
inductive PCert where
  | dual (yp : List ℚ) (yh yl ys : List (ℕ × ℚ))
  | point (i : ℕ)
  | split1 (w k : ℕ) (c1 c2 : PCert)
  | splitZ (T : List ℕ) (c1 c2 : PCert)

/-- The rows of a dual leaf, with their weights. -/
def dualList (prob : List Row) (lo hi : ℕ → ℕ) (ge1 : List (List ℕ)) (yp : List ℚ) (yh yl ys : List (ℕ × ℚ)) :
    List (ℚ × Row) :=
  yp.zip prob ++ yh.map (fun p => (p.2, hiRowV p.1 (hi p.1))) ++ yl.map (fun p => (p.2, loRowV p.1 (lo p.1))) ++
    ys.map (fun p => (p.2, ge1Row (ge1.getD p.1 [])))

theorem getD_mem' {α : Type*} : ∀ (l : List α) (d : α) {i : ℕ}, i < l.length → l.getD i d ∈ l
  | [], _, _, h => absurd h (by simp)
  | a :: t, d, 0, _ => by simp
  | a :: t, d, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem' t d (by simpa using h))

/-- **The check of a certificate.** -/
def PCert.ok (vars : List ℕ) (g : ℕ → ℚ) (target : ℚ) (pts : List (List ℕ)) (prob : List Row) :
    PCert → (ℕ → ℕ) → (ℕ → ℕ) → List (List ℕ) → Bool
  | .dual yp yh yl ys, lo, hi, ge1 =>
      yl.all (fun p => vars.contains p.1) && ys.all (fun p => decide (p.1 < ge1.length)) &&
        dualOK vars g target (dualList prob lo hi ge1 yp yh yl ys)
  | .point i, lo, hi, _ =>
      decide (i < pts.length) &&
        vars.all (fun v => lo v == (pts.getD i []).count v && hi v == (pts.getD i []).count v)
  | .split1 w k c1 c2, lo, hi, ge1 =>
      vars.contains w && PCert.ok vars g target pts prob c1 lo (upd hi w (min (hi w) k)) ge1 &&
        PCert.ok vars g target pts prob c2 (upd lo w (max (lo w) (k + 1))) hi ge1
  | .splitZ T c1 c2, lo, hi, ge1 =>
      PCert.ok vars g target pts prob c1 lo (fun v => if v ∈ T then 0 else hi v) ge1 &&
        PCert.ok vars g target pts prob c2 lo hi (T :: ge1)

/-- The invariant of a node: the bounds and the zero-set rows hold. -/
def PInv (vars : List ℕ) (lo hi : ℕ → ℕ) (ge1 : List (List ℕ)) (x : ℕ → ℕ) : Prop :=
  (∀ v ∈ vars, lo v ≤ x v ∧ x v ≤ hi v) ∧ ∀ T ∈ ge1, HoldsV vars (ge1Row T) x

/-- **Soundness of the check.** -/
theorem PCert.sound (vars : List ℕ) (hnd : vars.Nodup) (g : ℕ → ℚ) (target : ℚ) (pts : List (List ℕ))
    (prob : List Row) (x : ℕ → ℕ) (hprob : ∀ r ∈ prob, HoldsV vars r x) :
    ∀ (C : PCert) (lo hi : ℕ → ℕ) (ge1 : List (List ℕ)), C.ok vars g target pts prob lo hi ge1 = true →
      PInv vars lo hi ge1 x → vsum vars g x ≤ target ∨ ∃ q ∈ pts, ∀ v ∈ vars, x v = q.count v
  | .dual yp yh yl ys, lo, hi, ge1, hok, hinv => by
    left
    simp only [PCert.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
    obtain ⟨⟨hyl, hys⟩, hd⟩ := hok
    refine dualOK_soundV vars g target _ x hd ?_
    intro p hp
    simp only [dualList, List.mem_append, List.mem_map] at hp
    rcases hp with ((hp | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hprob p.2 (List.of_mem_zip hp).2
    · show vsum vars (fun j => if j = q.1 then 1 else 0) x ≤ ((hi q.1 : ℕ) : ℚ)
      by_cases hv : q.1 ∈ vars
      · rw [vsum_ind vars hnd q.1 1 x hv, one_mul]
        exact_mod_cast (hinv.1 q.1 hv).2
      · have h0 : vsum vars (fun j => if j = q.1 then 1 else 0) x = 0 := vsum_ind_out vars q.1 1 x hv
        rw [h0]
        positivity
    · show vsum vars (fun j => if j = q.1 then -1 else 0) x ≤ -((lo q.1 : ℕ) : ℚ)
      have hv := hyl q hq
      rw [vsum_ind vars hnd q.1 (-1) x hv]
      have := (hinv.1 q.1 hv).1
      have h' : ((lo q.1 : ℕ) : ℚ) ≤ ((x q.1 : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    · have hs := hys q hq
      exact hinv.2 _ (getD_mem' _ _ hs)
  | .point i, lo, hi, ge1, hok, hinv => by
    right
    simp only [PCert.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨hi', hall⟩ := hok
    refine ⟨pts.getD i [], getD_mem' _ _ hi', fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := hall v hv
    have := hinv.1 v hv
    omega
  | .split1 w k c1 c2, lo, hi, ge1, hok, hinv => by
    simp only [PCert.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨-, hok1⟩, hok2⟩ := hok
    by_cases hx : x w ≤ k
    · refine PCert.sound vars hnd g target pts prob x hprob c1 lo (upd hi w (min (hi w) k)) ge1 hok1
        ⟨fun v hv => ?_, hinv.2⟩
      have := hinv.1 v hv
      unfold upd
      split_ifs with h
      · subst h
        omega
      · exact this
    · refine PCert.sound vars hnd g target pts prob x hprob c2 (upd lo w (max (lo w) (k + 1))) hi ge1 hok2
        ⟨fun v hv => ?_, hinv.2⟩
      have := hinv.1 v hv
      unfold upd
      split_ifs with h
      · subst h
        omega
      · exact this
  | .splitZ T c1 c2, lo, hi, ge1, hok, hinv => by
    simp only [PCert.ok, Bool.and_eq_true] at hok
    obtain ⟨hok1, hok2⟩ := hok
    by_cases hz : (vars.map fun v => (if v ∈ T then 1 else 0) * x v).sum = 0
    · refine PCert.sound vars hnd g target pts prob x hprob c1 lo (fun v => if v ∈ T then 0 else hi v) ge1 hok1
        ⟨fun v hv => ?_, hinv.2⟩
      have := hinv.1 v hv
      dsimp only
      split_ifs with h
      · have h0 := (List.sum_eq_zero_iff.1 hz) ((if v ∈ T then 1 else 0) * x v) (List.mem_map.2 ⟨v, hv, rfl⟩)
        rw [if_pos h, one_mul] at h0
        omega
      · exact this
    · refine PCert.sound vars hnd g target pts prob x hprob c2 lo hi (T :: ge1) hok2 ⟨hinv.1, ?_⟩
      intro T' hT'
      rcases List.mem_cons.1 hT' with rfl | h
      · show vsum vars (fun j => if j ∈ T' then -1 else 0) x ≤ -1
        have e1 : vsum vars (fun j => if j ∈ T' then -1 else 0) x =
            -vsum vars (fun j => (((if j ∈ T' then 1 else 0 : ℕ)) : ℚ)) x := by
          rw [← vsum_neg]
          unfold vsum
          congr 1
          refine List.map_congr_left fun j _ => ?_
          by_cases hj : j ∈ T' <;> simp [hj]
        rw [e1, vsum_natCast]
        have hpos : 1 ≤ (vars.map fun v => (if v ∈ T' then 1 else 0) * x v).sum := by omega
        have : (1 : ℚ) ≤ (((vars.map fun v => (if v ∈ T' then 1 else 0) * x v).sum : ℕ) : ℚ) := by
          exact_mod_cast hpos
        linarith
      · exact hinv.2 T' h

/-- The invariant after the branch `x_w ≤ k`. -/
theorem pinv_hi {vars : List ℕ} {lo hi : ℕ → ℕ} {ge1 : List (List ℕ)} {x : ℕ → ℕ} (h : PInv vars lo hi ge1 x)
    (w k : ℕ) (hx : x w ≤ k) : PInv vars lo (upd hi w (min (hi w) k)) ge1 x := by
  refine ⟨fun v hv => ?_, h.2⟩
  have := h.1 v hv
  unfold upd
  split_ifs with hvw
  · subst hvw
    omega
  · exact this

/-- The invariant after the branch `x_w ≥ k + 1`. -/
theorem pinv_lo {vars : List ℕ} {lo hi : ℕ → ℕ} {ge1 : List (List ℕ)} {x : ℕ → ℕ} (h : PInv vars lo hi ge1 x)
    (w k : ℕ) (hx : k + 1 ≤ x w) : PInv vars (upd lo w (max (lo w) (k + 1))) hi ge1 x := by
  refine ⟨fun v hv => ?_, h.2⟩
  have := h.1 v hv
  unfold upd
  split_ifs with hvw
  · subst hvw
    omega
  · exact this

/-- A smoke test of the kernel check: one row `2 x ≤ 15`, the claim `x / 3 ≤ 6`. -/
theorem smoke_pcert : (PCert.split1 0 3 (.dual [1 / 6] [] [] []) (.dual [1 / 6] [] [] [])).ok [0] (fun _ => 1 / 3) 6
    [[0], [0, 0]] [⟨fun _ => 2, 15⟩] (fun _ => 0) (fun _ => 7) [] = true := by
  decide +kernel

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.dualOK_soundV
#print axioms Erdos64.Planar.Top.T54M.PCert.sound
#print axioms Erdos64.Planar.Top.T54M.pinv_hi
#print axioms Erdos64.Planar.Top.T54M.pinv_lo
#print axioms Erdos64.Planar.Top.T54M.smoke_pcert
