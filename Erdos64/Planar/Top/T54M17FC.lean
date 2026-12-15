/-
Erdős Problem 64 for cubic planar graphs: Form C at length 17, `MRowFAt H 17` from N1 and N2 (with N3) (agent T54M,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M18FC

/-!
# Form C at length 17

`mrowFAt17`: the =F M-row with the six-step term at 17 (`∑ MF + 6 min(σ, 2) ≤ α(17) - 17 - 1 = 14`) from `N1F H 17`
and `N2S H 17`. The proof is `mrowFAt18` at 17: if the row fails, `∑ MF + 6 s ≥ 15` with `s = min(σ, 2)`; Lemma 4.2'
gives values of the =F members (in their text sets) with sum `15 - 6 s`; `s` six-type members get the value 6 (their
value-6 routes); the values sum to `α(17) - 17 = 15`; the routes are pairwise disjoint off `f` (N1F for two =F members,
N2S for a six-type member and another member); `BR10.compose_routes_false` (R2) closes a cycle of length 32.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem alpha17_rhs : (HK.S4.alpha 17 : ℚ) - ((17 : ℕ) : ℚ) - 1 = 14 := by
  rw [HK.S4.alpha_eq_of_sandwich (x := 17) (k := 4) (by norm_num) (by norm_num)]
  norm_num

/-- **Form C: the =F M-row with the six-step term at 17** from N1 and N2 (with N3). -/
theorem mrowFAt17 (H : HK.HKData G) (hN1 : N1F H 17) (hN2 : N2S H 17) : MRowFAt H 17 := by
  intro d₀ hf R hR hdisj h2
  have ha := alpha17_rhs
  have hα : HK.S4.alpha 17 = 32 := by
    have h : (HK.S4.alpha 17 : ℚ) = 32 := by
      push_cast at ha
      linarith
    exact_mod_cast h
  have hkf : ∀ c : Cluster H (H.ρ.face d₀), keyFN (keyOf c) ≤ 1 ∧ keySix (keyOf c) ≤ 1 ∧
      (keySix (keyOf c) = 1 → keyFN (keyOf c) = 0) ∧ (keyFN (keyOf c) = 0 → keyMF (keyOf c) = 0) ∧
      (keyFN (keyOf c) = 1 → keyMF (keyOf c) ≤ HK.S4.extM (fIdxF (keyOf c)) ∧
        (keyOf c = 11 ∨ keyOf c = 12 ∨ (keyIsP (keyOf c) = true ∧ fIdxF (keyOf c) = HK.S4.fIdx (keyOf c)))) :=
    fun c => keyF_facts (keyOf c) (by have := (keyOf_spec c).2.1; omega)
  set F := R.filter fun c => keyFN (keyOf c) = 1 with hFdef
  set S6 := R.filter fun c => keySix (keyOf c) = 1 with hSdef
  have hFc : ∑ c ∈ R, keyFN (keyOf c) = F.card := by
    rw [hFdef, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (hkf c).1
    split_ifs with h <;> omega
  have hSc : ∑ c ∈ R, keySix (keyOf c) = S6.card := by
    rw [hSdef, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (hkf c).2.1
    split_ifs with h <;> omega
  have hMF : ∑ c ∈ R, keyMF (keyOf c) = ∑ c ∈ F, keyMF (keyOf c) := by
    rw [hFdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rfl
    · have h0 : keyFN (keyOf c) = 0 := by
        have := (hkf c).1
        omega
      exact (hkf c).2.2.2.1 h0
  have hF2 : 2 ≤ F.card := by
    rw [← hFc]
    exact h2
  by_contra hcon
  push_neg at hcon
  set s := min S6.card 2 with hs
  have hs2 : s ≤ 2 := min_le_right _ _
  have hsS : s ≤ S6.card := min_le_left _ _
  obtain ⟨MFn, hMFn⟩ : ∃ m, m = ∑ c ∈ F, keyMF (keyOf c) := ⟨_, rfl⟩
  have hcon' : 15 ≤ MFn + 6 * s := by
    have e1 : ∑ c ∈ R, (keyMF (keyOf c) : ℚ) = ((MFn : ℕ) : ℚ) := by
      rw [hMFn, ← hMF, Nat.cast_sum]
    have e2 : ∑ c ∈ R, (keySix (keyOf c) : ℚ) = ((S6.card : ℕ) : ℚ) := by
      rw [← hSc, Nat.cast_sum]
    have e3 : min ((S6.card : ℕ) : ℚ) 2 = ((s : ℕ) : ℚ) := by
      rw [hs, Nat.cast_min, Nat.cast_ofNat]
    rw [e1, e2, e3] at hcon
    have h13 : (14 : ℚ) < ((MFn + 6 * s : ℕ) : ℚ) := by
      push_cast
      linarith
    have h13' : 14 < MFn + 6 * s := by exact_mod_cast h13
    omega
  -- the `=F` members and their values
  set L := F.toList with hL
  have hLnd : L.Nodup := Finset.nodup_toList F
  have hLmem : ∀ c ∈ L, c ∈ R ∧ keyFN (keyOf c) = 1 := fun c hc =>
    Finset.mem_filter.1 (Finset.mem_toList.1 hc)
  have hLlen : L.length = F.card := Finset.length_toList F
  have htops : MFn ≤ (L.map fun c => HK.S4.extM (fIdxF (keyOf c))).sum := by
    rw [hMFn, hL, Finset.sum_map_toList]
    exact Finset.sum_le_sum fun c hc => ((hkf c).2.2.2.2 (Finset.mem_filter.1 hc).2).1
  have hIcc := HK.S4.sum_eq_Icc_of_admissible
    (Ω := fun c : Cluster H (H.ρ.face d₀) => HK.S4.extSet (fIdxF (keyOf c)))
    (M := fun c => HK.S4.extM (fIdxF (keyOf c))) (fun c => HK.S4.admissible_extSet _)
    (fun c c' => HK.S4.pair_extSet _ _) L (by omega)
  have ht : 15 - 6 * s ∈ (L.map fun c => HK.S4.extSet (fIdxF (keyOf c))).sum := by
    rw [hIcc]
    exact Set.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
  obtain ⟨w, hw, hwsum⟩ := (HK.S4.mem_list_sum_iff _ _).1 ht
  have hw' := List.forall₂_map_left_iff.1 hw
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hw'
  -- the six-type members at the value 6
  set X := S6.toList.take s with hX
  have hXnd : X.Nodup := (Finset.nodup_toList S6).sublist (List.take_sublist _ _)
  have hXmem : ∀ c ∈ X, c ∈ R ∧ keySix (keyOf c) = 1 := fun c hc =>
    Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_mem_take hc))
  have hXlen : X.length = s := by
    rw [hX, List.length_take, Finset.length_toList]
    omega
  -- the entries
  set A : List (Cluster H (H.ρ.face d₀) × ℕ) := L.zip w ++ X.map fun c => (c, 6) with hA
  have hcls : ∀ a ∈ A, a.1 ∈ R ∧ ((keyFN (keyOf a.1) = 1 ∧ a.2 ∈ HK.S4.extSet (fIdxF (keyOf a.1))) ∨
      (keySix (keyOf a.1) = 1 ∧ a.2 = 6)) := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · have h1 := (hLmem a.1 (List.of_mem_zip h).1)
      exact ⟨h1.1, Or.inl ⟨h1.2, hzip h⟩⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact ⟨(hXmem c hc).1, Or.inr ⟨(hXmem c hc).2, rfl⟩⟩
  have hfst : A.map Prod.fst = L ++ X := by
    rw [hA, List.map_append, List.map_fst_zip (le_of_eq hlen), List.map_map]
    exact congrArg (L ++ ·) (List.map_id' X)
  have hnd : (A.map Prod.fst).Nodup := by
    rw [hfst]
    refine hLnd.append hXnd ?_
    intro c hc hc'
    have h1 := (hLmem c hc).2
    have h2' := (hkf c).2.2.1 (hXmem c hc').2
    omega
  set Z := (A.filter fun a => decide (0 < a.2)).map fun a => (a.1, a.2, fcRoute a.1 a.2) with hZ
  have hZmem : ∀ e ∈ Z, ∃ a ∈ A, 0 < a.2 ∧ e = (a.1, a.2, fcRoute a.1 a.2) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    rw [List.mem_filter] at ha
    exact ⟨a, ha.1, by simpa using ha.2, rfl⟩
  have hZR : ∀ e ∈ Z, e.1 ∈ R := by
    intro e he
    obtain ⟨a, ha, -, rfl⟩ := hZmem e he
    exact (hcls a ha).1
  have hZok : ∀ e ∈ Z, EntOK e := by
    intro e he
    obtain ⟨a, ha, hpos, rfl⟩ := hZmem e he
    exact (fcRoute_spec a.1 a.2 hpos (hcls a ha).2).1
  have hApw : A.Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.1 hnd
  have hZd : Z.Pairwise EntRel := by
    rw [hZ, List.pairwise_map]
    refine (hApw.filter _).imp_of_mem fun {a b} ha hb hne => ⟨hne, ?_⟩
    rw [List.mem_filter] at ha hb
    have hpa : 0 < a.2 := by simpa using ha.2
    have hpb : 0 < b.2 := by simpa using hb.2
    obtain ⟨haR, hac⟩ := hcls a ha.1
    obtain ⟨hbR, hbc⟩ := hcls b hb.1
    intro v hv v' hv' heq
    rcases hac with ⟨haF, haω⟩ | ⟨haS, haω⟩
    · rcases hbc with ⟨hbF, hbω⟩ | ⟨hbS, hbω⟩
      · exact hN1 d₀ hf a.1 b.1 (hR _ haR) (hR _ hbR) hne (hdisj _ haR _ hbR hne) haF hbF v v'
          (fun h30 => (fcRoute_spec a.1 a.2 hpa (Or.inl ⟨haF, haω⟩)).2 h30 _ (mem_toFin_val' hv))
          (fun h30 => (fcRoute_spec b.1 b.2 hpb (Or.inl ⟨hbF, hbω⟩)).2 h30 _ (mem_toFin_val' hv')) heq
      · have hv'' : v'.1 ∈ sixRoute (keyOf b.1) (mirOf b.1) := by
          rw [← fcRoute_six b.1 hbS, ← hbω]
          exact mem_toFin_val' hv'
        have h := hN2 d₀ hf b.1 a.1 (hR _ hbR) (hR _ haR) (Ne.symm hne) (hdisj _ hbR _ haR (Ne.symm hne)) hbS
          v' v hv'' heq.symm
        rw [heq]
        exact h
    · have hv'' : v.1 ∈ sixRoute (keyOf a.1) (mirOf a.1) := by
        rw [← fcRoute_six a.1 haS, ← haω]
        exact mem_toFin_val' hv
      exact hN2 d₀ hf a.1 b.1 (hR _ haR) (hR _ hbR) hne (hdisj _ haR _ hbR hne) haS v v' hv'' heq
  have hsum : (Z.map fun a => a.2.1).sum = HK.S4.alpha 17 - 17 := by
    have h1 : (Z.map fun a => a.2.1) = (A.filter fun a => decide (0 < a.2)).map Prod.snd := by
      rw [hZ, List.map_map]
      rfl
    have h3 : (A.map Prod.snd).sum = w.sum + 6 * s := by
      rw [hA, List.map_append, List.sum_append, List.map_snd_zip (le_of_eq hlen.symm), List.map_map]
      have h4 : ∀ Y : List (Cluster H (H.ρ.face d₀)), (Y.map (Prod.snd ∘ fun c => (c, 6))).sum = 6 * Y.length := by
        intro Y
        induction Y with
        | nil => rfl
        | cons y Y ih =>
          rw [List.map_cons, List.sum_cons, ih, List.length_cons]
          show 6 + 6 * Y.length = 6 * (Y.length + 1)
          omega
      rw [h4 X, hXlen]
    rw [h1, sum_snd_filter_pos A, h3, hwsum, hα]
    omega
  obtain ⟨c₀, hc₀⟩ : ∃ c, c ∈ F := Finset.card_pos.1 (by omega)
  exact compose_routes_false H d₀ 17 hf (by norm_num) (by norm_num) R hdisj c₀ (Finset.mem_filter.1 hc₀).1 Z
    hZR hZok hZd hsum

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.alpha17_rhs
#print axioms Erdos64.Planar.Top.T54M.mrowFAt17
