/-
Erdős Problem 64 for cubic planar graphs: the M-row at faces of length 12 (agent S12, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S12Local

/-!
# The M-row at length 12 (`MRowAt H 12`), with no conditions

At length 12 the T-list leaves the keys 1-4 (`keyOf_mem12`); the `=P` keys are 1, 2, 4 with text `M` 1, 3, 3,
and the right-hand side is `α(12) - 12 - 1 = 3`. A path-disjoint family with at least two `=P` members and
`∑ M ≥ 4` has a key-2 or key-4 member together with a second `=P` member, or four key-1 members.
* First case: the 5-face of the first member and a 3-face of the second form with `f` a tree of faces of total
  length `12 + 5 + 3 = 2·2 + 16`.
* Second case: four 3-faces form with `f` a tree of total length `12 + 4·3 = 2·4 + 16`.
Both contradict [HK] 2.2(1) (`item22_one`). The faces are distinct and not adjacent by Lemma 1.3 and the
disjointness of the paths (`sep_core`), and two 3-faces are not adjacent by [HK] 2.3(1).
No route composition (R2) and no route compatibility (R3) is needed at 12.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S12

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three faces as a sequence. -/
def faces3 {α : Type*} (f P T : α) : ℕ → α := fun i => if i = 0 then f else if i = 1 then P else T

/-- Five faces as a sequence. -/
def faces5 {α : Type*} (f T1 T2 T3 T4 : α) : ℕ → α := fun i =>
  if i = 0 then f else if i = 1 then T1 else if i = 2 then T2 else if i = 3 then T3 else T4

/-- **The tree `f, P, T`.** A 5-face and a 3-face, both adjacent to a face of length 12 and not adjacent to
each other: `12 + 5 + 3 = 2·2 + 16`, against [HK] 2.2(1). -/
theorem mrow_tree2 (H : HK.HKData G) (f P T : H.ρ.Face) (hf : H.ρ.faceLen f = 12)
    (hP : H.ρ.faceLen P = 5) (hT : H.ρ.faceLen T = 3)
    (hPf : H.FaceAdj P f) (hTf : H.FaceAdj T f) (hTP : ¬ H.FaceAdj T P) : False := by
  have hinj : ∀ i ≤ 2, ∀ j ≤ 2, faces3 f P T i = faces3 f P T j → i = j := by
    intro i hi j hj hij
    have hl := congrArg H.ρ.faceLen hij
    interval_cases i <;> interval_cases j <;> simp [faces3] at hl <;> first | rfl | omega
  have htree : ∀ i, 1 ≤ i → i ≤ 2 → ∃! j, j < i ∧ H.FaceAdj (faces3 f P T i) (faces3 f P T j) := by
    intro i hi1 hi2
    interval_cases i
    · refine ⟨0, ⟨by norm_num, by simpa [faces3] using hPf⟩, fun j hjp => ?_⟩
      have := hjp.1
      omega
    · refine ⟨0, ⟨by norm_num, by simpa [faces3] using hTf⟩, fun j hjp => ?_⟩
      obtain ⟨hj, hadj⟩ := hjp
      interval_cases j
      · rfl
      · exact absurd (by simpa [faces3] using hadj) hTP
  exact H.item22_one 2 4 (by norm_num) (by norm_num) (faces3 f P T) hinj htree
    (by simp [Finset.sum_range_succ, faces3, hf, hP, hT])

/-- **The tree `f, T1, T2, T3, T4`.** Four distinct 3-faces adjacent to a face of length 12:
`12 + 4·3 = 2·4 + 16`, against [HK] 2.2(1) (two 3-faces are not adjacent, [HK] 2.3(1)). -/
theorem mrow_tree4 (H : HK.HKData G) (f T1 T2 T3 T4 : H.ρ.Face) (hf : H.ρ.faceLen f = 12)
    (h1 : H.ρ.faceLen T1 = 3) (h2 : H.ρ.faceLen T2 = 3) (h3 : H.ρ.faceLen T3 = 3)
    (h4 : H.ρ.faceLen T4 = 3) (a1 : H.FaceAdj T1 f) (a2 : H.FaceAdj T2 f) (a3 : H.FaceAdj T3 f)
    (a4 : H.FaceAdj T4 f) (n12 : T1 ≠ T2) (n13 : T1 ≠ T3) (n14 : T1 ≠ T4) (n23 : T2 ≠ T3)
    (n24 : T2 ≠ T4) (n34 : T3 ≠ T4) : False := by
  have hinj : ∀ i ≤ 4, ∀ j ≤ 4, faces5 f T1 T2 T3 T4 i = faces5 f T1 T2 T3 T4 j → i = j := by
    intro i hi j hj hij
    have hl := congrArg H.ρ.faceLen hij
    interval_cases i <;> interval_cases j <;> simp [faces5] at hij hl <;>
      first
      | rfl
      | omega
      | exact absurd hij n12
      | exact absurd hij n13
      | exact absurd hij n14
      | exact absurd hij n23
      | exact absurd hij n24
      | exact absurd hij n34
      | exact absurd hij.symm n12
      | exact absurd hij.symm n13
      | exact absurd hij.symm n14
      | exact absurd hij.symm n23
      | exact absurd hij.symm n24
      | exact absurd hij.symm n34
  have htree : ∀ i, 1 ≤ i → i ≤ 4 →
      ∃! j, j < i ∧ H.FaceAdj (faces5 f T1 T2 T3 T4 i) (faces5 f T1 T2 T3 T4 j) := by
    intro i hi1 hi4
    have adj0 : H.FaceAdj (faces5 f T1 T2 T3 T4 i) (faces5 f T1 T2 T3 T4 0) := by
      interval_cases i
      · simpa [faces5] using a1
      · simpa [faces5] using a2
      · simpa [faces5] using a3
      · simpa [faces5] using a4
    refine ⟨0, ⟨by omega, adj0⟩, fun j hjp => ?_⟩
    obtain ⟨hj, hadj⟩ := hjp
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact h0
    · exfalso
      interval_cases i <;> interval_cases j <;> simp [faces5] at hadj <;>
        first
        | exact H.item23_one _ _ h2 h1 (Ne.symm n12) hadj
        | exact H.item23_one _ _ h3 h1 (Ne.symm n13) hadj
        | exact H.item23_one _ _ h3 h2 (Ne.symm n23) hadj
        | exact H.item23_one _ _ h4 h1 (Ne.symm n14) hadj
        | exact H.item23_one _ _ h4 h2 (Ne.symm n24) hadj
        | exact H.item23_one _ _ h4 h3 (Ne.symm n34) hadj
  exact H.item22_one 4 4 (by norm_num) (by norm_num) (faces5 f T1 T2 T3 T4) hinj htree
    (by simp [Finset.sum_range_succ, faces5, hf, h1, h2, h3, h4])

/-! ### Clusters of a face of length 12 -/

theorem disj_fvert {H : HK.HKData G} {F : H.ρ.Face} (c c' : Cluster H F)
    (hd : ∀ x ∈ c'.pathVerts, x ∉ c.pathVerts) (a b : ℕ) (ha : a < c'.T.path.length)
    (hb : b < c.T.path.length) : H.ρ.fvert c'.d₀ a ≠ H.ρ.fvert c.d₀ b := by
  intro h
  apply hd _ (fvert_mem_pathVerts c' a ha)
  rw [h]
  exact fvert_mem_pathVerts c b hb

/-- `sep_core` for two clusters of `f` with disjoint paths. -/
theorem sep_clusters {H : HK.HKData G} {F : H.ρ.Face} (c c' : Cluster H F) (hF : H.ρ.faceLen F = 12)
    (hd : ∀ x ∈ c'.pathVerts, x ∉ c.pathVerts) (i j : ℕ) (hi : i + 1 < c.T.path.length)
    (hj : j + 1 < c'.T.path.length) (h3 : H.ρ.faceLen (H.ρ.nbr c'.d₀ j) = 3) :
    H.ρ.nbr c.d₀ i ≠ H.ρ.nbr c'.d₀ j ∧ ¬ H.FaceAdj (H.ρ.nbr c.d₀ i) (H.ρ.nbr c'.d₀ j) :=
  sep_core H c.d₀ c'.d₀ (c.face_d₀.trans c'.face_d₀.symm) (by rw [c.face_d₀, hF]; norm_num) i j h3
    ⟨disj_fvert c c' hd j i (by omega) (by omega), disj_fvert c c' hd j (i + 1) (by omega) (by omega)⟩
    ⟨disj_fvert c c' hd (j + 1) i (by omega) (by omega),
      disj_fvert c c' hd (j + 1) (i + 1) (by omega) (by omega)⟩

theorem faceAdj_f {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (j : ℕ) :
    H.FaceAdj (H.ρ.nbr c.d₀ j) F := by
  have h := faceAdj_nbr H c.d₀ j
  rw [c.face_d₀] at h
  exact h

/-- A cluster of key 1, 2 or 4 has a 3-face across one of its path edges. -/
theorem tri_of_key {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F)
    (hk : keyOf c = 1 ∨ keyOf c = 2 ∨ keyOf c = 4) :
    ∃ j, j + 1 < c.T.path.length ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ j) = 3 := by
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  rcases hk with hk | hk | hk <;> rw [hk] at hm
  · obtain ⟨hp, h3, -⟩ := rows_k1 c m hm
    exact ⟨0, by omega, h3⟩
  · cases m
    · obtain ⟨hp, h3, -⟩ := rows_k2f c hm
      exact ⟨0, by omega, h3⟩
    · obtain ⟨hp, -, h3⟩ := rows_k2t c hm
      exact ⟨1, by omega, h3⟩
  · obtain ⟨hp, h3, -, -⟩ := rows_k4 c m hm
    exact ⟨0, by omega, h3⟩

/-- A cluster of key 2 or 4 has a 5-face across one of its path edges. -/
theorem pent_of_key {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hk : keyOf c = 2 ∨ keyOf c = 4) :
    ∃ j, j + 1 < c.T.path.length ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ j) = 5 := by
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  rcases hk with hk | hk <;> rw [hk] at hm
  · cases m
    · obtain ⟨hp, -, h5⟩ := rows_k2f c hm
      exact ⟨1, by omega, h5⟩
    · obtain ⟨hp, h5, -⟩ := rows_k2t c hm
      exact ⟨0, by omega, h5⟩
  · obtain ⟨hp, -, h5, -⟩ := rows_k4 c m hm
    exact ⟨1, by omega, h5⟩

/-! ### The M-row at 12 -/

/-- **The M-row at faces of length 12** ([HK] 4.5(1), row (17) with `w = 0`), with no conditions. -/
theorem s12_mrow (H : HK.HKData G) : MRowAt H 12 := by
  intro d₀ hf R hR hdisj h2
  have hα : (HK.S4.alpha 12 : ℚ) - ((12 : ℕ) : ℚ) - 1 = 3 := by
    rw [HK.S4.alpha_eq_of_sandwich (x := 12) (k := 3) (by norm_num) (by norm_num)]
    norm_num
  have hkey : ∀ c ∈ R, keyOf c = 1 ∨ keyOf c = 2 ∨ keyOf c = 3 ∨ keyOf c = 4 := by
    intro c _
    have h := keyOf_mem12 H hf c
    simpa [allowed12] using h
  -- (a) no member of key 2 or 4: its 5-face, a 3-face of another `=P` member and `f` form a tree
  have no24 : ∀ c ∈ R, keyOf c ≠ 2 ∧ keyOf c ≠ 4 := by
    intro c hc
    by_contra hcon
    have h24 : keyOf c = 2 ∨ keyOf c = 4 := by
      by_contra h'
      exact hcon ⟨fun h => h' (Or.inl h), fun h => h' (Or.inr h)⟩
    have hpc : pForm (keyOf c) = 1 := by
      rcases h24 with h | h <;> rw [h] <;> decide
    have hsplit : pForm (keyOf c) + ∑ c' ∈ R.erase c, pForm (keyOf c') = ∑ c' ∈ R, pForm (keyOf c') :=
      Finset.add_sum_erase R (fun c' => pForm (keyOf c')) hc
    have hrest : ∑ c' ∈ R.erase c, pForm (keyOf c') ≠ 0 := by omega
    obtain ⟨c', hc', hpc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest
    obtain ⟨hne, hc'R⟩ := Finset.mem_erase.1 hc'
    have hk' : keyOf c' = 1 ∨ keyOf c' = 2 ∨ keyOf c' = 4 := by
      rcases hkey c' hc'R with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd (by rw [h]; decide) hpc'
      · exact Or.inr (Or.inr h)
    obtain ⟨j5, hj5, h5⟩ := pent_of_key c h24
    obtain ⟨j3, hj3, h3⟩ := tri_of_key c' hk'
    have hsep := sep_clusters c c' hf (hdisj c' hc'R c hc hne) j5 j3 hj5 hj3 h3
    exact mrow_tree2 H _ _ _ hf h5 h3 (faceAdj_f c j5) (faceAdj_f c' j3)
      (fun h => hsep.2 (H.faceAdj_comm h))
  -- (b) the M-sum is the number of key-1 members
  have hsum : ∑ c ∈ R, (keyM (keyOf c) : ℚ) = ∑ c ∈ R, (if keyOf c = 1 then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro c hc
    rcases hkey c hc with h | h | h | h
    · rw [h, show keyM 1 = 1 from rfl]
      simp
    · exact absurd h (no24 c hc).1
    · rw [h, show keyM 3 = 0 from rfl]
      simp
    · exact absurd h (no24 c hc).2
  -- (c) at most three key-1 members: four 3-faces and `f` form a tree
  have hcard : (R.filter (fun c => keyOf c = 1)).card ≤ 3 := by
    by_contra hlt
    push_neg at hlt
    have tri : ∀ c ∈ R, keyOf c = 1 →
        c.T.path.length = 2 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
      intro c _ hk
      obtain ⟨-, -, m, hm⟩ := keyOf_spec c
      rw [hk] at hm
      obtain ⟨hp, h3, -⟩ := rows_k1 c m hm
      exact ⟨hp, h3⟩
    have sp : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.T.path.length = 2 → b.T.path.length = 2 →
        H.ρ.faceLen (H.ρ.nbr b.d₀ 0) = 3 → H.ρ.nbr a.d₀ 0 ≠ H.ρ.nbr b.d₀ 0 := by
      intro a ha b hb hab hpa hpb h3b
      exact (sep_clusters a b hf (hdisj b hb a ha (Ne.symm hab)) 0 0 (by omega) (by omega) h3b).1
    obtain ⟨c1, hc1⟩ := Finset.card_pos.1 (show 0 < (R.filter (fun c => keyOf c = 1)).card by omega)
    have hS1 : 3 ≤ ((R.filter (fun c => keyOf c = 1)).erase c1).card := by
      rw [Finset.card_erase_of_mem hc1]
      omega
    obtain ⟨c2, hc2⟩ := Finset.card_pos.1
      (show 0 < ((R.filter (fun c => keyOf c = 1)).erase c1).card by omega)
    have hS2 : 2 ≤ (((R.filter (fun c => keyOf c = 1)).erase c1).erase c2).card := by
      rw [Finset.card_erase_of_mem hc2]
      omega
    obtain ⟨c3, hc3⟩ := Finset.card_pos.1
      (show 0 < (((R.filter (fun c => keyOf c = 1)).erase c1).erase c2).card by omega)
    have hS3 : 1 ≤ ((((R.filter (fun c => keyOf c = 1)).erase c1).erase c2).erase c3).card := by
      rw [Finset.card_erase_of_mem hc3]
      omega
    obtain ⟨c4, hc4⟩ := Finset.card_pos.1
      (show 0 < ((((R.filter (fun c => keyOf c = 1)).erase c1).erase c2).erase c3).card by omega)
    simp only [Finset.mem_erase, Finset.mem_filter] at hc1 hc2 hc3 hc4
    obtain ⟨p1, t1⟩ := tri c1 hc1.1 hc1.2
    obtain ⟨p2, t2⟩ := tri c2 hc2.2.1 hc2.2.2
    obtain ⟨p3, t3⟩ := tri c3 hc3.2.2.1 hc3.2.2.2
    obtain ⟨p4, t4⟩ := tri c4 hc4.2.2.2.1 hc4.2.2.2.2
    exact mrow_tree4 H _ _ _ _ _ hf t1 t2 t3 t4 (faceAdj_f c1 0) (faceAdj_f c2 0) (faceAdj_f c3 0)
      (faceAdj_f c4 0)
      (sp c1 hc1.1 c2 hc2.2.1 (Ne.symm hc2.1) p1 p2 t2)
      (sp c1 hc1.1 c3 hc3.2.2.1 (Ne.symm hc3.2.1) p1 p3 t3)
      (sp c1 hc1.1 c4 hc4.2.2.2.1 (Ne.symm hc4.2.2.1) p1 p4 t4)
      (sp c2 hc2.2.1 c3 hc3.2.2.1 (Ne.symm hc3.1) p2 p3 t3)
      (sp c2 hc2.2.1 c4 hc4.2.2.2.1 (Ne.symm hc4.2.1) p2 p4 t4)
      (sp c3 hc3.2.2.1 c4 hc4.2.2.2.1 (Ne.symm hc4.1) p3 p4 t4)
  rw [hsum, Finset.sum_boole]
  have hc : ((R.filter (fun c => keyOf c = 1)).card : ℚ) ≤ 3 := by exact_mod_cast hcard
  linarith

end Erdos64.Planar.Top.S12

end

#print axioms Erdos64.Planar.Top.S12.mrow_tree2
#print axioms Erdos64.Planar.Top.S12.mrow_tree4
#print axioms Erdos64.Planar.Top.S12.s12_mrow
