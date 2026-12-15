/-
Erdős Problem 64 for cubic planar graphs: `Rows17At` PROVED (Option A, the 120 points), and the size-17 bound from the
engine input on these 120 points (agent T54M, 2026-12-10; second version: T54M17RowsAtA failed in round dp
on the missing olean of T54M17R35Ab).
-/
module

public import Erdos64.Planar.Top.T54M17R35Ac
public import Erdos64.Planar.Top.T54M17RowsWc
public import Erdos64.Planar.Top.T54M17LtA0
public import Erdos64.Planar.Top.T54M17LtA1
public import Erdos64.Planar.Top.T54M17LtA2
public import Erdos64.Planar.Top.T54M17LtA3
public import Erdos64.Planar.Top.T54M17IP

/-!
# `Rows17At` (Option A)

* Links of the light data (`T54M17LtD`) to the type data: `v17L_eq`, `w17_eq_a` (the weight lists are the lists
  `aK3` .. `aS` of `T54M17RowsWc`), `w17F1_eq` and `wt_F1` (the key-1 weight `wF1`).
* `rows17_arithA`: an IP point that passes `rowsA17` is one of the 120 points (the four chunk checks
  `rowsA17_c0` .. `rowsA17_c3`).
* `rows17At_proved : Rows17At H`: from `rows17_geoA` (R35 with the key-1 3-faces by `k1_no5`; R1 in three cases),
  the weights (`wt_type`, `wt_class`, `wt_F1`, `sum_v17N`) and `rows17_arithA`.
* `boundMidLowAt17_A`: `BoundMidLowAt H 17` from N1RestAt, N2S, Uncov27At17, Key27Tab17 and `Arr17Closed H`
  (`IP17` and `Rows17At` are no longer inputs).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Links of the light data -/

theorem v17L_eq : v17L = vars17 := by decide

theorem w17_eq_a : w17K3 = aK3 ∧ w17K5 = aK5 ∧ w17K9 = aK9 ∧ w17KI = aKI ∧ w17K59 = aK59 ∧ w17KF = aKF ∧
    w17B = aB ∧ w17A = aA ∧ w17S = aS :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The key-1 weight by variable value: `1` for the class codes `0, 1, 2`. -/
def cF1 : List ℕ := [1, 1, 1]

theorem w17F1_eq : w17F1 = vars17.map (fun v => cF1.getD v 0) := by decide

theorem wt_F1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : wF1 c = cF1.getD (v17 c) 0 := by
  unfold wF1
  by_cases h : R10F.Arr17K.classOf c < 23
  · rw [v17_lt c h]
    have hx : ∀ x < 23, (if x = 0 ∨ x = 1 ∨ x = 2 then 1 else 0) = cF1.getD x 0 := by decide
    exact hx _ h
  · rw [v17_ge c h]
    have hk := keyOf_spec c
    have hx : ∀ k < 37, cF1.getD (100 + k) 0 = 0 := by decide
    rw [hx (keyOf c) (by omega), if_neg (by omega)]

/-! ### The rows on the IP points -/

/-- **The IP points that pass the rows (Option A) are among the 120 points.** -/
theorem rows17_arithA : ∀ q ∈ ptsIP17, rowsA17 q = true → q ∈ pts120 := by
  intro q hq hB
  have hk : chunk17 q < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : chunk17 q = 0 ∨ chunk17 q = 1 ∨ chunk17 q = 2 ∨ chunk17 q = 3) with h | h | h | h
  · exact rowsA17_c0 q hq h hB
  · exact rowsA17_c1 q hq h hB
  · exact rowsA17_c2 q hq h hB
  · exact rowsA17_c3 q hq h hB

theorem pts120_lt23 : ∀ p ∈ pts120, ∀ x ∈ p, x < 23 := by
  decide +kernel

theorem lt23_mem17 : ∀ k < 23, k ∈ vars17 := by decide

/-! ### `Rows17At` -/

/-- **`Rows17At` PROVED** (Option A: the 120 points `pts120`). -/
theorem rows17At_proved (H : HK.HKData G) : Rows17At H := by
  intro D hf R hFam _ hq
  obtain ⟨q, hq, hcnt⟩ := hq
  obtain ⟨h3e, h5e, h9e, hIe, h59e, hFe, hBe, hAe, hSe⟩ := a_eqs
  obtain ⟨g3, g5, g9, gI, g59, gF, gB, gA, gS⟩ := w17_eq_a
  have conv : ∀ w : List ℕ,
      ∑ c ∈ R, w.getD (v17 c) 0 = wdot17 (vars17.map fun v => w.getD v 0) (wcnt17 q) := by
    intro w
    rw [sum_v17N R (fun v => w.getD v 0), wcnt17, v17L_eq, wdot17_map]
    congr 1
    exact List.map_congr_left fun v hv => by rw [hcnt v hv]
  have e3 : ∑ c ∈ R, (rowIdx c.T 3).card = wdot17 w17K3 (wcnt17 q) := by
    rw [g3, h3e, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_type c).1
  have e5 : ∑ c ∈ R, (rowIdx c.T 5).card = wdot17 w17K5 (wcnt17 q) := by
    rw [g5, h5e, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_type c).2.1
  have e9 : ∑ c ∈ R, (rowIdx c.T 9).card = wdot17 w17K9 (wcnt17 q) := by
    rw [g9, h9e, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_type c).2.2.1
  have eI : ∑ c ∈ R, (insIdx c.T).card = wdot17 w17KI (wcnt17 q) := by
    rw [gI, hIe, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_type c).2.2.2.1
  have e59 : ∑ c ∈ R, (s59Idx c.T).card = wdot17 w17K59 (wcnt17 q) := by
    rw [g59, h59e, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_type c).2.2.2.2.1
  have eF : ∑ c ∈ R, (free3Idx c.T).card = wdot17 w17KF (wcnt17 q) := by
    rw [gF, hFe, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_type c).2.2.2.2.2.1
  have eF1 : ∑ c ∈ R, wF1 c = wdot17 w17F1 (wcnt17 q) := by
    rw [w17F1_eq, ← conv]; exact Finset.sum_congr rfl fun c _ => wt_F1 c
  have eA : ∑ c ∈ R, wA c = wdot17 w17A (wcnt17 q) := by
    rw [gA, hAe, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_class c).1
  have eS : ∑ c ∈ R, wS c = wdot17 w17S (wcnt17 q) := by
    rw [gS, hSe, ← conv]; exact Finset.sum_congr rfl fun c _ => (wt_class c).2.1
  have eB : ∑ c ∈ R, wB c = wdot17 w17B (wcnt17 q) := by
    rw [gB, hBe, ← conv]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold wB
    rw [(wt_class c).2.2, (wt_type c).2.2.2.2.2.2]
    exact cB_split (v17 c) (v17_facts c).1
  obtain ⟨hR35, hR1⟩ := rows17_geoA H D hf R hFam
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hR1
  rw [eF, eF1, e5] at hR35
  rw [e9, eA, eI, eS, e3, e59, eB] at hR1
  have hB : rowsA17 q = true := by
    unfold rowsA17
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨hR35, ?_⟩
    rcases hR1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h1
    · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inr h1
  have hmem := rows17_arithA q hq hB
  have hlt := pts120_lt23 q hmem
  refine ⟨q, hmem, fun k => ?_⟩
  by_cases hk : k < 23
  · rw [← hcnt k (lt23_mem17 k hk)]
    refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
    by_cases hc : R10F.Arr17K.classOf c < 23
    · rw [v17_lt c hc]
    · rw [v17_ge c hc]
      constructor <;> intro h <;> omega
  · have h0 : q.count k = 0 := List.count_eq_zero.2 fun hm => by
      have := hlt k hm
      omega
    rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hck
    have hge := v17_ge c (by omega)
    have hv := (v17_facts c).1
    have hpos : 0 < (R.filter fun c' => v17 c' = v17 c).card :=
      Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, rfl⟩⟩
    rw [hcnt _ hv] at hpos
    have := hlt _ (List.count_pos_iff.1 hpos)
    rw [hge] at this
    omega

/-- **Faces of length 17**: `IP17` and `Rows17At` are PROVED; the inputs are N1RestAt, N2S, the (27,27) pieces and
the engine on the 120 points (`Arr17Closed`). -/
theorem boundMidLowAt17_A (H : HK.HKData G) (hRest : N1RestAt H 17) (hN2 : N2S H 17) (hU27 : Uncov27At17 H)
    (hK27 : Key27Tab17 H) (hA : Arr17Closed H) : BoundMidLowAt H 17 :=
  boundMidLowAt17_main H hRest hN2 hU27 hK27 ip17_proved (rows17At_proved H) hA

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.rows17_arithA
#print axioms Erdos64.Planar.Top.T54M.rows17At_proved
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt17_A
