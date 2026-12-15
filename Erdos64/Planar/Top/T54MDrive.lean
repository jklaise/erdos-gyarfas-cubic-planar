/-
Erdős Problem 64 for cubic planar graphs: the per-key driver with the (3,5,3) windows at a face of general length
(agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MGen

/-!
# The driver: `chf H c ≤ u` from the type data and a finite check

`chf_driveW`: for a cluster `c ∈ Π_f` of key `k` at a face of length `n` with `11 ≤ n ≤ 128`, given the pairs of
a set `S` at `n` that covers the pairs `(k, k')`, the bound `chf H c ≤ u` follows from the type data `DatW` (the
data `DatP` of `L72Drive.lean` with the 10-exclusion flags off, and the window flags `wn`) and the finite check
`FinW` (`tabW ≤ u` for all clamped end lengths `3..11` allowed by `AllowW`: the end windows of `L72` and, for every
window, not both faces before and after the window of length `9`). Both are checked per key by `decide +kernel`.
`uW`: the per-key values (the maximum of `tabW` over the end lengths, both orientations; COMPUTED by
`fullproof/lean/T54M/scripts/gen_keys.py`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The per-key bounds of the driver (index = key). -/
def uW (k : ℕ) : ℚ := [0, 3 / 2, 17 / 6, 1, 10 / 3, 10 / 3, 4, 11 / 3, 9 / 2, 5, 35 / 6, 2, 8 / 3, 11 / 3, 29 / 6,
  13 / 3, 17 / 3, 20 / 3, 13 / 3, 8 / 3, 23 / 6, 17 / 6, 2, 8 / 3, 9 / 2, 2, 2, 11 / 3, 19 / 6, 13 / 3, 23 / 6,
  17 / 3, 17 / 3, 19 / 6, 13 / 3, 20 / 3, 2].getD k 0

/-- The allowed clamped end lengths: the end windows of `AllowP` and the window ends. -/
def AllowW (rs : List ℕ) (wn w0 wk : List Bool) (x0 xk : ℕ) : Prop :=
  AllowP rs w0 wk x0 xk ∧
    ∀ s < rs.length, wn.getD s false = true →
      ¬ (bSz rs (rs.length + 1) x0 xk s = 9 ∧ eSz rs (rs.length + 1) xk (s + 3) = 9)

instance (rs : List ℕ) (wn w0 wk : List Bool) (x0 xk : ℕ) : Decidable (AllowW rs wn w0 wk x0 xk) := by
  unfold AllowW
  infer_instance

/-- The finite check: `tabW ≤ u` for every pair of clamped end lengths `3..11` allowed by `AllowW`. -/
def FinW (rs : List ℕ) (sf o4 wn w0 wk : List Bool) (u : ℚ) : Prop :=
  ∀ a < 9, ∀ b < 9, AllowW rs wn w0 wk (a + 3) (b + 3) →
    tabW rs (rs.length + 1) sf o4 wn (a + 3) (b + 3) ≤ u

instance (rs : List ℕ) (sf o4 wn w0 wk : List Bool) (u : ℚ) : Decidable (FinW rs sf o4 wn w0 wk u) := by
  unfold FinW
  infer_instance

/-- The type data used by the driver. -/
def DatW (T : ClusterType) (rs : List ℕ) (sf o4 wn w0 wk : List Bool) : Prop :=
  DatP T rs sf o4 w0 wk ∧ w0.getD 4 false = false ∧ wk.getD 4 false = false ∧ wn.length ≤ rs.length ∧
    ∀ s < rs.length, wn.getD s false = true →
      s + 3 < rs.length + 1 ∧ rs.getD s 0 = 3 ∧ rs.getD (s + 1) 0 = 5 ∧ rs.getD (s + 2) 0 = 3

instance (T : ClusterType) (rs : List ℕ) (sf o4 wn w0 wk : List Bool) :
    Decidable (DatW T rs sf o4 wn w0 wk) := by
  unfold DatW
  infer_instance

/-! ### Pairs -/

theorem sortA (kc k' : ℕ) (h1 : 1 ≤ kc) (h36 : kc ≤ 36) (h1' : 1 ≤ k') (h36' : k' ≤ 36) :
    Tree.cnsSort kc k' ∈ Tree.cnsSetA := by
  unfold Tree.cnsSort Tree.cnsSetA
  split_ifs with h
  · simp only [Set.mem_setOf_eq]
    exact ⟨h1, h, h36'⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨h1', by omega, h36⟩

/-- Every pair `(kc, k')` is in `cnsSetA`. -/
theorem hcovA {H : HK.HKData G} {f : H.ρ.Face} (kc : ℕ) (h1 : 1 ≤ kc) (h36 : kc ≤ 36) :
    ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ Tree.cnsSetA :=
  fun _ k' _ _ h1' h36' => sortA kc k' h1 h36 h1' h36'

/-! ### The end lengths read from the dart before the path -/

theorem eSz_c {H : HK.HKData G} {d₀ : G.Dart} (c : Cluster H (H.ρ.face d₀)) (hrow : S1315.rowChkP c.T)
    (j : ℕ) (hj : j < c.T.path.length) :
    cl (H.ρ.faceLen (H.ρ.nbr c.d₀ j)) =
      eSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) j := by
  unfold eSz
  by_cases h : j + 1 < c.T.path.length
  · rw [if_pos h, S1315.nbr_len_row c hrow j h]
  · rw [if_neg h, show j = c.T.path.length - 1 by omega]

theorem bSz_c {H : HK.HKData G} {d₀ : G.Dart} (c : Cluster H (H.ρ.face d₀)) (hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (hrow : S1315.rowChkP c.T) (k : ℕ) (hk : k < c.T.path.length) :
    cl (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) k)) =
      bSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) k := by
  rcases k with _ | j
  · unfold bSz
    rw [if_pos rfl]
    rfl
  · rw [nbr_pre c hn1 j]
    have h0 : j + 1 ≠ 0 := by omega
    unfold bSz
    rw [if_neg h0, Nat.add_sub_cancel]
    exact eSz_c c hrow j (by omega)

/-! ### The driver -/

/-- **The driver** for a key `k`, given the pairs of a set `S` that covers the pairs `(k, k')` at the length of
`f`. -/
theorem chf_driveW (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H (H.ρ.faceLen (H.ρ.face d₀)) p.1 p.2)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (k : ℕ) (m : Bool)
    (hT : c.T = Tree.tdxKeyT k m)
    (hcov : ∀ (c' : Cluster H (H.ρ.face d₀)) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' →
      1 ≤ k' → k' ≤ 36 → Tree.cnsSort k k' ∈ S)
    (rs : List ℕ) (sf o4 wn w0 wk : List Bool) (u : ℚ)
    (hdat : DatW (Tree.tdxKeyT k m) rs sf o4 wn w0 wk) (hfin : FinW rs sf o4 wn w0 wk u) :
    chf H c ≤ u := by
  rw [← hT] at hdat
  unfold DatW at hdat
  obtain ⟨hdatP, hw04, hwk4, hwnl, hwnD⟩ := hdat
  unfold DatP at hdatP
  obtain ⟨hrs, hpl, hl1, hrow, hno10, hsfT, ho4T, w00, w01, w02, w03, wk0, wk1, wk2, wk3⟩ := hdatP
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hp : 2 ≤ c.T.path.length := by omega
  have hrow' : ∀ j, j + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ j) = rs.getD j 0 := by
    intro j hj
    rw [S1315.nbr_len_row c hrow j hj, hrs]
  -- free spokes: the link is zero (attribution with the pairs of the key)
  have hsf : ∀ i < c.T.path.length, sf.getD i false = true → lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
    intro i hi hf
    exact S1315.lnk_zero_of_free H c i hi (link_attr_k H _ h4 _ hS rfl c hc k m hT hcov i hi)
      (S1315.spokeFreeB_spec (hsfT i (by omega) hf))
  -- OT4-C
  have hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 → o4.getD j false = true →
      dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3 := by
    intro j hj h5 ho
    have h5' : H.ρ.faceLen (H.ρ.nbr c.d₀ j) = 5 := by rw [S1315.nbr_len_row c hrow j hj]; exact h5
    exact S14.ot4_dir_le H _ (by omega) _ hS rfl c hc k m hT hcov j hj h5' (ho4T j (by omega) ho)
  -- the windows
  have hwn : ∀ s, wn.getD s false = true → s + 3 < c.T.path.length ∧ c.T.rowSizes.getD s 0 = 3 ∧
      c.T.rowSizes.getD (s + 1) 0 = 5 ∧ c.T.rowSizes.getD (s + 2) 0 = 3 := by
    intro s hs
    have hsl : s < wn.length := by
      by_contra h
      have hn : wn[s]? = none := List.getElem?_eq_none (by omega)
      rw [List.getD_eq_getElem?_getD, hn] at hs
      exact Bool.false_ne_true hs
    obtain ⟨a1, a2, a3, a4⟩ := hwnD s (by omega) hs
    rw [hrs, hpl]
    exact ⟨a1, a2, a3, a4⟩
  have hgen := chf_genW H d₀ hn h128 c sf o4 wn hp hrow hsf hO hwn
  have htab : ∀ x y : ℕ, tabW c.T.rowSizes c.T.path.length sf o4 wn x y =
      tabW rs (rs.length + 1) sf o4 wn x y := by
    intro x y
    rw [hrs, hpl]
  rw [htab] at hgen
  -- the allowed end lengths
  have hA0 : AllowP rs w0 wk (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    have key : ∀ (b : Bool) (P : Prop), (b = true → P) → (b = false ∨ P) := by
      intro b P h
      cases b
      · exact Or.inl rfl
      · exact Or.inr (h rfl)
    unfold AllowP
    refine ⟨key _ _ (fun hw => ?_), key _ _ (fun hw => ?_), key _ _ (fun hw => ?_), key _ _ (fun hw => ?_),
      key _ _ (fun hw => ?_), key _ _ (fun hw => ?_), key _ _ (fun hw => ?_), key _ _ (fun hw => ?_),
      key _ _ (fun hw => ?_), key _ _ (fun hw => ?_)⟩
    · exact cl_ne _ _ (by norm_num) (endX3_start H _ h4 _ hS rfl c hc k m hT hcov (by omega)
        (S14.endNoB_spec (w00 hw) ⟨0, by omega⟩ rfl))
    · exact cl_ne _ _ (by norm_num) (endX5_start H _ h4 _ hS rfl c hc k m hT hcov (by omega)
        (S14.endNoB_spec (w01 hw) ⟨0, by omega⟩ rfl))
    · by_cases h3 : rs.getD 0 0 = 3
      · exact Or.inr (cl_ne _ _ (by norm_num) (w1_startN H _ h4 _ hS rfl c hc k m hT hcov hp
          (by rw [hrow' 0 (by omega)]; exact h3) (S14.endNoB_spec (w02 hw) ⟨0, by omega⟩ rfl)))
      · exact Or.inl h3
    · by_cases h3 : rs.getD 0 0 = 3
      · by_cases h6 : rs.getD 1 0 = 6
        · obtain ⟨hw9, hl2⟩ := w03 hw
          exact Or.inr (Or.inr (cl_ne _ _ (by norm_num) (w2_startN H _ h4 _ hS rfl c hc k m hT hcov (by omega)
            (by rw [hrow' 0 (by omega)]; exact h3) (by rw [hrow' 1 (by omega)]; exact h6)
            (S14.endNoB_spec hw9 ⟨0, by omega⟩ rfl))))
        · exact Or.inr (Or.inl h6)
      · exact Or.inl h3
    · exact absurd (hw04.symm.trans hw) Bool.false_ne_true
    · exact cl_ne _ _ (by norm_num) (endX3_end H _ h4 _ hS rfl c hc k m hT hcov (by omega)
        (S14.endNoB_spec (wk0 hw) ⟨c.T.path.length - 1, by omega⟩
          (show c.T.path.length - 1 = rs.length by omega)))
    · exact cl_ne _ _ (by norm_num) (endX5_end H _ h4 _ hS rfl c hc k m hT hcov (by omega)
        (S14.endNoB_spec (wk1 hw) ⟨c.T.path.length - 1, by omega⟩
          (show c.T.path.length - 1 = rs.length by omega)))
    · by_cases h3 : rs.getD (rs.length - 1) 0 = 3
      · exact Or.inr (cl_ne _ _ (by norm_num) (w1_endN H _ h4 _ hS rfl c hc k m hT hcov hp
          (by rw [hrow' (c.T.path.length - 2) (by omega), show c.T.path.length - 2 = rs.length - 1 by omega];
              exact h3)
          (S14.endNoB_spec (wk2 hw) ⟨c.T.path.length - 1, by omega⟩
            (show c.T.path.length - 1 = rs.length by omega))))
      · exact Or.inl h3
    · by_cases h3 : rs.getD (rs.length - 1) 0 = 3
      · by_cases h6 : rs.getD (rs.length - 2) 0 = 6
        · obtain ⟨hw9, hl2⟩ := wk3 hw
          exact Or.inr (Or.inr (cl_ne _ _ (by norm_num) (w2_endN H _ h4 _ hS rfl c hc k m hT hcov (by omega)
            (by rw [hrow' (c.T.path.length - 3) (by omega), show c.T.path.length - 3 = rs.length - 2 by omega];
                exact h6)
            (by rw [hrow' (c.T.path.length - 2) (by omega), show c.T.path.length - 2 = rs.length - 1 by omega];
                exact h3)
            (S14.endNoB_spec hw9 ⟨c.T.path.length - 1, by omega⟩
              (show c.T.path.length - 1 = rs.length by omega)))))
        · exact Or.inr (Or.inl h6)
      · exact Or.inl h3
    · exact absurd (hwk4.symm.trans hw) Bool.false_ne_true
  have hA : AllowW rs wn w0 wk (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    refine ⟨hA0, ?_⟩
    intro s hs hw h99
    obtain ⟨hs3, a2, a3, a4⟩ := hwn s hw
    apply win_ends_c H d₀ hn h128 c hrow s hs3 a2 a3 a4
    have hb := bSz_c c hn1 hrow s (by omega)
    have he := eSz_c c hrow (s + 3) hs3
    rw [← hpl, ← hrs, ← hb, ← he] at h99
    unfold cl at h99
    omega
  -- the finite check at the actual clamped lengths
  have hx0 := H.three_le_faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))
  have hxk := H.three_le_faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))
  have ha : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) := by unfold cl; omega
  have hb : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) := by unfold cl; omega
  unfold FinW at hfin
  have hf := hfin (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3) (by unfold cl; omega)
    (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3) (by unfold cl; omega) (by rw [ha, hb]; exact hA)
  rw [ha, hb] at hf
  exact hgen.trans hf

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.sortA
#print axioms Erdos64.Planar.Top.T54M.bSz_c
#print axioms Erdos64.Planar.Top.T54M.chf_driveW
