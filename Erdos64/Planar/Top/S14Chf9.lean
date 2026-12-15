/-
Erdős Problem 64 for cubic planar graphs: the chf table at length 14 for nine keys (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Chf14

/-!
# The chf table at 14 for the keys 3, 5, 6, 19, 22, 23, 25, 26, 36

`chf_le_tab14` with the type facts checked by `decide +kernel` (`keys9_chk`): the rows are as in the type, the end
rows are not 3-rows, every 3-row is inside the path, no type 3-face passes through an end vertex of the path, and
`tab14 ≤ u14`. The end faces are not 3-faces (`endX_ne3`), the OT4-free 5-rows send at most `1/3` (`ot4_dir_le`),
and links are attributed (`link_attr`), all with the pairs of `pairs14` at 14.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The nine keys. -/
def keys9 : List ℕ := [3, 5, 6, 19, 22, 23, 25, 26, 36]

/-- No type 3-face passes through an end vertex of the path. -/
def endChkB (T : ClusterType) : Bool :=
  (List.finRange T.path.length).all fun j =>
    (decide (j.val ≠ 0) && decide (j.val + 1 ≠ T.path.length)) || no3B T (T.path.get j)

/-- The type facts of `chf_le_tab14`. -/
def chk9B (T : ClusterType) : Bool :=
  decide (2 ≤ T.path.length) && decide (T.rowSizes.getD 0 0 ≠ 3) &&
    decide (T.rowSizes.getD (T.path.length - 2) 0 ≠ 3) &&
    (List.range (T.path.length - 1)).all (fun k =>
      decide (T.rowSizes.getD k 0 ≠ 3) || (decide (1 ≤ k) && decide (k + 2 < T.path.length))) &&
    endChkB T

theorem chk9B_spec {T : ClusterType} (h : chk9B T = true) :
    2 ≤ T.path.length ∧ T.rowSizes.getD 0 0 ≠ 3 ∧ T.rowSizes.getD (T.path.length - 2) 0 ≠ 3 ∧
      (∀ k < T.path.length - 1, T.rowSizes.getD k 0 = 3 → 1 ≤ k ∧ k + 2 < T.path.length) ∧
      (∀ j : Fin T.path.length, (j.val = 0 ∨ j.val + 1 = T.path.length) → no3B T (T.path.get j) = true) := by
  unfold chk9B endChkB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hp, h0⟩, h1⟩, h3⟩, he⟩ := h
  refine ⟨hp, h0, h1, fun k hk hk3 => ?_, fun j hj => ?_⟩
  · rcases h3 k hk with h | h
    · exact absurd hk3 h
    · exact h
  · rcases he j (List.mem_finRange j) with h | h
    · omega
    · exact h

theorem keys9_chk : ∀ k ∈ keys9, ∀ m : Bool, S1315.rowChkP (Tree.tdxKeyT k m) ∧
    chk9B (Tree.tdxKeyT k m) = true ∧ tab14 (Tree.tdxKeyT k m) ≤ u14 k := by
  decide +kernel

/-- **The chf table at 14 for the nine keys**, from the pairs of `pairs14` at 14. -/
theorem s14_chf9 (H : HK.HKData G) (hP : ∀ p ∈ pairs14, TdxPairAt H 14 p.1 p.2) :
    ChfTableAt H 14 keys9 u14 := by
  intro d₀ hf c hc k m hk hT
  have hS : ∀ p ∈ {p : ℕ × ℕ | p ∈ pairs14}, TdxPairAt H 14 p.1 p.2 := hP
  obtain ⟨hrowT, hchkT, htabT⟩ := keys9_chk k hk m
  have hrow : S1315.rowChkP c.T := by rw [hT]; exact hrowT
  have hchk : chk9B c.T = true := by rw [hT]; exact hchkT
  have hk1 : 1 ≤ k ∧ k ≤ 36 := by
    simp only [keys9, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have hcov : ∀ (c' : Cluster H (H.ρ.face d₀)) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' →
      k' ≤ 36 → Tree.cnsSort k k' ∈ {p : ℕ × ℕ | p ∈ pairs14} :=
    fun c' k' m' hT' h1 h36 => hcov14 H hf c c' k k' m m' hT hT' hk1.1 hk1.2 h1 h36
  have hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet :=
    fun i hi => S1315.link_attr H 14 (by norm_num) {p : ℕ × ℕ | p ∈ pairs14} hS hf (hcov14 H hf) c hc i hi
  obtain ⟨hp2, he0, he1, h3int, hend⟩ := chk9B_spec hchk
  have hdf0 : H.ρ.face (H.ρ.fdart c.d₀ 13) = H.ρ.face d₀ := (H.ρ.face_fdart c.d₀ 13).trans c.face_d₀
  have h0 : c.φ (c.T.path.get ⟨0, by omega⟩) = (H.ρ.fdart c.d₀ 13).snd := by
    rw [c.path_eq ⟨0, by omega⟩, H.ρ.snd_fdart]
    exact (fvert_eq_iff_mod H c.d₀ _ (13 + 1)).2 (by rw [c.face_d₀, hf]; norm_num)
  have hX0 : H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 3 :=
    endX_ne3 H 14 (by norm_num) _ hS hf c hc k m hT hcov (H.ρ.fdart c.d₀ 13) hdf0 ⟨0, by omega⟩
      (Or.inr h0) (hend ⟨0, by omega⟩ (Or.inl rfl))
  have hdf1 : H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)) = H.ρ.face d₀ :=
    (H.ρ.face_fdart c.d₀ _).trans c.face_d₀
  have hX1 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 3 :=
    endX_ne3 H 14 (by norm_num) _ hS hf c hc k m hT hcov (H.ρ.fdart c.d₀ (c.T.path.length - 1)) hdf1
      ⟨c.T.path.length - 1, by omega⟩ (Or.inl (c.path_eq ⟨c.T.path.length - 1, by omega⟩))
      (hend ⟨c.T.path.length - 1, by omega⟩ (Or.inr (by simp only; omega)))
  have h5 : ∀ k', k' + 1 < c.T.path.length → c.T.rowSizes.getD k' 0 = 5 → ot4ChkB c.T k' = true →
      dir H (H.ρ.fdart c.d₀ k').symm ≤ 1 / 3 :=
    fun k' hk' h5' hB => ot4_dir_le H 14 (by norm_num) _ hS hf c hc k m hT hcov k' hk'
      (by rw [S1315.nbr_len_row c hrow k' hk']; exact h5') hB
  calc chf H c ≤ tab14 c.T := chf_le_tab14 H hf c hrow hp2 hA hX0 hX1 he0 he1 h3int h5
    _ = tab14 (Tree.tdxKeyT k m) := by rw [hT]
    _ ≤ u14 k := htabT

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.chk9B_spec
#print axioms Erdos64.Planar.Top.S14.keys9_chk
#print axioms Erdos64.Planar.Top.S14.s14_chf9
