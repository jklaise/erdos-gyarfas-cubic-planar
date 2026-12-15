/-
Erdős Problem 64 for cubic planar graphs: the (27,27) replacement under R10 with the M-row on the kept members
(agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Repl

/-!
# The replacement bridge with `MRowAtW`

RP27's check (COMPUTED, BR10 memo 6.4): at every open size the integer program closes when the replacement clusters
(`A`, variable `111`) are outside `=P` and outside the M-row. So the M-row input is `MRowAtW H n` on the kept
members `R0 \ D` (a path-disjoint subfamily of `Π_f`), and field 12 of `Repl27At` is not needed.

* `pFormRo`, `mRowWo`: the `=P` form and the weakened M-row with the variable `111` at `0`.
* `repl27BndA_mono`, `repl27BndP_mono`: the bounds are monotone in their values.
* `br10_face_repl2`: `BoundMidR10At H n` from `Repl27Fam`, `Repl27Bnd`, `MRowAtW` and the inputs of
  `br10_face_repl`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The `=P` form with the replacement variable `111` outside `=P`. -/
def pFormRo (j : ℕ) : ℤ := if j = 111 then 0 else pForm (j / 3)

/-- The weakened M-row with the replacement variable `111` at `M = 0`. -/
def mRowWo (b : ℚ) : Row := ⟨fun j => if j = 111 then 0 else (keyMW (j / 3) : ℚ), b⟩

theorem repl27BndA_mono (H : HK.HKData G) (n : ℕ) {uA uA' : ℚ} (h : uA ≤ uA') (hB : Repl27BndA H n uA) :
    Repl27BndA H n uA' :=
  fun d₀ hd R0 D A hF a ha => (hB d₀ hd R0 D A hF a ha).trans h

theorem repl27BndP_mono (H : HK.HKData G) (n : ℕ) {uP uP' : ℚ} (h : uP ≤ uP') (hB : Repl27BndP H n uP) :
    Repl27BndP H n uP' :=
  fun d₀ hd R0 D A hF c hc hcD hk => (hB d₀ hd R0 D A hF c hc hcD hk).trans h

open scoped Classical in
/-- **A face size under R10 with the (27,27) replacement, M-row on the kept members** (RP27's check, BR10 memo 6.4:
the IP closes with the replacement clusters outside `=P` and outside the M-row). As `br10_face_repl`, with
`Repl27Fam`, `Repl27Bnd` and the weakened M-row `MRowAtW H n` (on `R0 \ D ⊆ Π_f`) in place of `Repl27At`. -/
theorem br10_face_repl2 (H : HK.HKData G) (n : ℕ) (h25 : 25 ≤ n) (hE : Exc10 H) (uA uP : ℚ)
    (hF : Repl27Fam H n) (hB : Repl27Bnd H n uA uP) (hMW : MRowAtW H n) (u : ℕ → ℕ → ℚ)
    (hT : ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c ∈ PiF H (H.ρ.face d₀), keyOf c ≠ 27 →
      chf H c ≤ u (keyOf c) (nR c))
    (vm : ℕ → ℕ) (hEnd : R10EndAt H n vm)
    (vars : List ℕ) (hvars : ∀ k v : ℕ, 1 ≤ k → k ≤ 36 → v ≤ 2 → v ≤ vm k → 3 * k + v ∈ vars)
    (hA : 111 ∈ vars) (b : ℚ) (hb : (HK.S4.alpha n : ℚ) - n - 1 ≤ b) (CA CB : Cert)
    (hCA : CA.ok vars (fun j => URr u uA uP j - 2 / 3 * (pvRr j : ℚ)) ((n : ℚ) - 4 - 2 / 3 * (n : ℚ))
      [capRow pvRr n, loRow pFormRo 1, pairRow] = true)
    (hCB : CB.ok vars (fun j => URr u uA uP j - 2 / 3 * (pvRr j : ℚ)) ((n : ℚ) - 4 - 2 / 3 * (n : ℚ))
      [capRow pvRr n, hiRow pFormRo 1, pairRow, mRowWo b] = true) :
    BoundMidR10At H n := by
  intro d₀ hf
  obtain ⟨R0, D, A, hFam⟩ := hF d₀ hf
  have hBA := hB.1 d₀ hf R0 D A hFam
  have hBP := hB.2 d₀ hf R0 D A hFam
  obtain ⟨hR, hcov, hinj, hhit, hAdisj, hVcov, hEcov, hA1, hcard, -, -⟩ := hFam
  have h4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  set K := R0.filter (fun c => c ∉ D) with hK
  have hKR : ∀ c ∈ K, c ∈ R0 ∧ c ∉ D := fun c hc => Finset.mem_filter.1 hc
  have hRK : ∀ c ∈ R0, c ∉ D → c ∈ K := fun c hc hcD => Finset.mem_filter.2 ⟨hc, hcD⟩
  have hKP : ∀ c ∈ K, c ∈ PiF H (H.ρ.face d₀) := fun c hc => hR c (hKR c hc).1
  -- the kept members have disjoint paths (pairs of `cnsSetB` and the hit field)
  have hdK : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
    refine brg_disjoint_S2 H n Tree.cnsSetB (pairsB H n) hf K hKP
      (fun c hc c' hc' h1 h2 => hinj c (hKR c hc).1 c' (hKR c' hc').1 h1 h2)
      (cns_sep_of_pathSep H n (lgi_cnsPathSep H n h4) d₀ (le_of_eq hf.symm) K hKP)
      (Tree.cns_uncov_of_no2727 K ?_)
    intro c hc c' hc' hne hov m m' hT hT'
    rcases hhit c (hKR c hc).1 c' (hKR c' hc').1 hne hov m m' hT hT' with h | h
    · exact (hKR c hc).2 h
    · exact (hKR c' hc').2 h
  -- the family `K ∪ A`
  set Fm := K ∪ A with hFm
  have hmem : ∀ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) → c ∈ Fm := by
    intro c h
    rcases h with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (hRK c h.1 h.2)
  have hmem' : ∀ c ∈ Fm, c ∈ A ∨ (c ∈ R0 ∧ c ∉ D) := by
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact Or.inr (hKR c h)
    · exact Or.inl h
  have hFK : ∀ c ∈ Fm, c ∉ A → c ∈ K := by
    intro c hc hcA
    rcases Finset.mem_union.1 hc with h | h
    · exact h
    · exact absurd h hcA
  have hdisj : ∀ c ∈ Fm, ∀ c' ∈ Fm, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
    intro c hc c' hc' hne x hx hx'
    rcases Finset.mem_union.1 hc with hcK | hcA
    · rcases Finset.mem_union.1 hc' with hc'K | hc'A
      · exact hdK c hcK c' hc'K hne x hx hx'
      · exact hAdisj c' hc'A c (Or.inr (hKR c hcK)) (Ne.symm hne) x hx' hx
    · exact hAdisj c hcA c' (hmem' c' hc') hne x hx hx'
  have hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ Fm, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i := by
    intro d hd hdir
    obtain ⟨c, hc, i, hi, hdi⟩ := brg_cover_reps H n (m2_chainPosAt H n h4) d₀ hf R0 hR hcov d hd hdir
    by_cases hcD : c ∈ D
    · have hdir' : dir H (H.ρ.fdart c.d₀ i).symm ≠ 0 := by rw [← hdi]; exact hdir
      obtain ⟨c', hc'm, j, hj, hdj⟩ := hEcov c hc hcD i hi hdir'
      exact ⟨c', hmem c' hc'm, j, hj, hdi.trans hdj⟩
    · exact ⟨c, hmem c (Or.inr ⟨hc, hcD⟩), i, hi, hdi⟩
  have hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ Fm, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3 := by
    intro d hd hnot
    apply brg_vs_reps H n (m3_vsAt H n h4) d₀ hf R0 hcov d hd
    intro c hc hx
    by_cases hcD : c ∈ D
    · obtain ⟨c', hc'm, hx'⟩ := hVcov c hc hcD d.fst hx
      exact hnot c' (hmem c' hc'm) hx'
    · exact hnot c (hmem c (Or.inr ⟨hc, hcD⟩)) hx
  -- the variables
  set v : Cluster H (H.ρ.face d₀) → ℕ := fun c => if c ∈ A then 111 else vR c with hvdef
  have hvA : ∀ c ∈ A, v c = 111 := fun c hc => by rw [hvdef]; exact if_pos hc
  have hvK : ∀ c, c ∉ A → v c = vR c := fun c hc => by rw [hvdef]; exact if_neg hc
  have hdiv : ∀ c : Cluster H (H.ρ.face d₀), vR c / 3 = keyOf c := by
    intro c
    have := nR_le_two c
    unfold vR
    omega
  have hmod : ∀ c : Cluster H (H.ρ.face d₀), vR c % 3 = nR c := by
    intro c
    have := nR_le_two c
    unfold vR
    omega
  have hne111 : ∀ c : Cluster H (H.ρ.face d₀), vR c ≠ 111 := by
    intro c
    have := nR_le_two c
    obtain ⟨-, h36, -⟩ := keyOf_spec c
    unfold vR
    omega
  have e1 : Fm.filter (fun c => c ∈ A) = A := by
    ext c
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hmem c (Or.inl h), h⟩
  have hFAK : Fm.filter (fun c => c ∉ A) ⊆ K := by
    intro c hc
    rw [Finset.mem_filter] at hc
    exact hFK c hc.1 hc.2
  refine br10_core H d₀ n hf h25 hE Fm hdisj hcover hvs v pvRr ?_ (URr u uA uP) ?_ vars ?_ pFormRo
    [pairRow] [mRowWo b] ?_ ?_ CA CB hCA hCB
  · -- path lengths
    intro c hc
    by_cases hcA : c ∈ A
    · rw [hvA c hcA]
      unfold pvRr
      rw [if_pos rfl, pathLen_keyOf c, hA1 c hcA]
      exact tdxM_one
    · rw [hvK c hcA]
      unfold pvRr
      rw [if_neg (hne111 c), hdiv c]
      exact pathLen_keyOf c
  · -- per-member bounds
    intro c hc
    by_cases hcA : c ∈ A
    · rw [hvA c hcA]
      unfold URr
      rw [if_pos rfl, hf]
      exact hBA c hcA
    · have hcK := hFK c hc hcA
      rw [hvK c hcA]
      unfold URr
      rw [if_neg (hne111 c)]
      by_cases h27 : keyOf c = 27
      · rw [if_pos (by rw [hdiv c]; exact h27), hf]
        exact hBP c (hKR c hcK).1 (hKR c hcK).2 h27
      · rw [if_neg (by rw [hdiv c]; exact h27)]
        have h1 := hT d₀ hf c (hKP c hcK) h27
        have h2 := block_le_nR H hE d₀ c hn1
        unfold UR
        rw [hdiv c, hmod c]
        linarith
  · -- the variables occur
    intro c hc
    by_cases hcA : c ∈ A
    · rw [hvA c hcA]
      exact hA
    · rw [hvK c hcA]
      have hcK := hFK c hc hcA
      obtain ⟨h1, h36, -⟩ := keyOf_spec c
      unfold vR
      exact hvars (keyOf c) (nR c) h1 h36 (nR_le_two c) (hEnd d₀ hf c (hKP c hcK))
  · -- the pairing row
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    show ∑ c ∈ Fm, pairRow.a (v c) ≤ 0
    have hterm : ∀ c ∈ Fm, pairRow.a (v c) =
        (if c ∈ A then (1 : ℚ) else 0) - (if c ∉ A ∧ keyOf c = 27 then (1 : ℚ) else 0) := by
      intro c _
      by_cases hcA : c ∈ A
      · rw [hvA c hcA]
        simp [pairRow, hcA]
      · rw [hvK c hcA]
        show (if vR c = 111 then (1 : ℚ) else if vR c / 3 = 27 then -1 else 0) = _
        rw [if_neg (hne111 c), hdiv c]
        by_cases h27 : keyOf c = 27
        · simp [hcA, h27]
        · simp [hcA, h27]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, e1]
    have e2 : R0.filter (fun c => c ∉ D ∧ keyOf c = 27) ⊆ Fm.filter (fun c => c ∉ A ∧ keyOf c = 27) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      obtain ⟨hcR, hcD, h27⟩ := hc
      refine ⟨hmem c (Or.inr ⟨hcR, hcD⟩), ?_, h27⟩
      intro hcA
      have := hA1 c hcA
      omega
    have hc2 := Finset.card_le_card e2
    have hq : (A.card : ℚ) ≤ ((Fm.filter (fun c => c ∉ A ∧ keyOf c = 27)).card : ℚ) := by
      exact_mod_cast hcard.trans hc2
    linarith
  · -- the M-row (on the kept members, from `MRowAtW`)
    intro h2 r hr
    rw [List.mem_singleton] at hr
    subst hr
    show ∑ c ∈ Fm, (mRowWo b).a (v c) ≤ b
    have hZ : ∑ c ∈ Fm, pFormRo (v c) = ∑ c ∈ Fm.filter (fun c => c ∉ A), pForm (keyOf c) := by
      rw [← Finset.sum_filter_add_sum_filter_not Fm (fun c => c ∈ A), e1]
      have h0 : ∑ c ∈ A, pFormRo (v c) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        rw [hvA c hc]
        unfold pFormRo
        rw [if_pos rfl]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro c hc
      have hcA := (Finset.mem_filter.1 hc).2
      rw [hvK c hcA]
      unfold pFormRo
      rw [if_neg (hne111 c), hdiv c]
    have hQ : ∑ c ∈ Fm, (mRowWo b).a (v c) = ∑ c ∈ Fm.filter (fun c => c ∉ A), (keyMW (keyOf c) : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Fm (fun c => c ∈ A), e1]
      have h0 : ∑ c ∈ A, (mRowWo b).a (v c) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        rw [hvA c hc]
        show (if (111 : ℕ) = 111 then (0 : ℚ) else (keyMW (111 / 3) : ℚ)) = 0
        rw [if_pos rfl]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro c hc
      have hcA := (Finset.mem_filter.1 hc).2
      rw [hvK c hcA]
      show (if vR c = 111 then (0 : ℚ) else (keyMW (vR c / 3) : ℚ)) = _
      rw [if_neg (hne111 c), hdiv c]
    have hpF : ∑ c ∈ Fm.filter (fun c => c ∉ A), pForm (keyOf c) ≤ ∑ c ∈ K, pForm (keyOf c) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hFAK (fun c _ _ => ?_)
      unfold pForm
      split_ifs <;> norm_num
    have hmF : ∑ c ∈ Fm.filter (fun c => c ∉ A), (keyMW (keyOf c) : ℚ) ≤ ∑ c ∈ K, (keyMW (keyOf c) : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFAK (fun c _ _ => by positivity)
    have h2' : 2 ≤ ∑ c ∈ K, pForm (keyOf c) := by
      rw [hZ] at h2
      linarith
    have hm := hMW d₀ hf K hKP hdK h2'
    rw [hQ]
    linarith

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.repl27BndA_mono
#print axioms Erdos64.Planar.Top.BR10.repl27BndP_mono
#print axioms Erdos64.Planar.Top.BR10.br10_face_repl2
