/-
Erdős Problem 64 for cubic planar graphs: I-72 for one key other than 27 from its type data and a finite check
(agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.L72Tab

/-!
# The driver for a key other than 27

`i72_drive`: for a cluster `c ∈ Π_f` of key `k ≠ 27` at a face of length at least `72`, `CnsI72 H d₀ c` follows
from `Exc10`, the type data `DatP` (rows `rs`, free spokes `sf`, OT4 flags `o4`, window flags `w0`, `wk` at the two
ends; checked per key by `decide +kernel`) and the finite check `FinP` (`tabR ≤ 17/18 |P|` for all clamped end
lengths `3..11` that the windows allow; checked per key by `decide +kernel`).

Window flags at an end (index: fact): `0`: the end face is not a 3-face (`endX3_*`, no type 3-face through the end
vertex); `1`: not a 5-face (`endX5_*`); `2`: not a 6-face when the end row is a 3-row (W1); `3`: not a 9-face when
the end row is a 3-row followed by a 6-row (W2); `4`: not a 10-face (an extra hypothesis `h10`, used by key 32).
All facts except `4` use the pairs of the key at `|f|` (`pairsB`, `hcovB`), which need `k ≠ 27`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The windows: which clamped end lengths remain possible (a flag `false` switches its window off). -/
def AllowP (rs : List ℕ) (w0 wk : List Bool) (x0 xk : ℕ) : Prop :=
  (w0.getD 0 false = false ∨ x0 ≠ 3) ∧ (w0.getD 1 false = false ∨ x0 ≠ 5) ∧
  (w0.getD 2 false = false ∨ rs.getD 0 0 ≠ 3 ∨ x0 ≠ 6) ∧
  (w0.getD 3 false = false ∨ rs.getD 0 0 ≠ 3 ∨ rs.getD 1 0 ≠ 6 ∨ x0 ≠ 9) ∧
  (w0.getD 4 false = false ∨ x0 ≠ 10) ∧
  (wk.getD 0 false = false ∨ xk ≠ 3) ∧ (wk.getD 1 false = false ∨ xk ≠ 5) ∧
  (wk.getD 2 false = false ∨ rs.getD (rs.length - 1) 0 ≠ 3 ∨ xk ≠ 6) ∧
  (wk.getD 3 false = false ∨ rs.getD (rs.length - 1) 0 ≠ 3 ∨ rs.getD (rs.length - 2) 0 ≠ 6 ∨ xk ≠ 9) ∧
  (wk.getD 4 false = false ∨ xk ≠ 10)

instance (rs : List ℕ) (w0 wk : List Bool) (x0 xk : ℕ) : Decidable (AllowP rs w0 wk x0 xk) := by
  unfold AllowP
  infer_instance

/-- The finite check: `tabR ≤ 17/18 |P|` for every pair of clamped end lengths `3..11` allowed by the windows. -/
def FinP (rs : List ℕ) (sf o4 w0 wk : List Bool) : Prop :=
  ∀ a < 9, ∀ b < 9, AllowP rs w0 wk (a + 3) (b + 3) →
    tabR rs (rs.length + 1) sf o4 (a + 3) (b + 3) ≤ 17 / 18 * ((rs.length + 1 : ℕ) : ℚ)

instance (rs : List ℕ) (sf o4 w0 wk : List Bool) : Decidable (FinP rs sf o4 w0 wk) := by
  unfold FinP
  infer_instance

/-- The type data used by the driver. -/
def DatP (T : ClusterType) (rs : List ℕ) (sf o4 w0 wk : List Bool) : Prop :=
  T.rowSizes = rs ∧ T.path.length = rs.length + 1 ∧ 1 ≤ rs.length ∧ S1315.rowChkP T ∧
  (∀ j < rs.length, rs.getD j 0 ≠ 10) ∧
  (∀ i < rs.length + 1, sf.getD i false = true → S1315.spokeFreeB T i = true) ∧
  (∀ j < rs.length, o4.getD j false = true → S14.ot4ChkB T j = true) ∧
  (w0.getD 0 false = true → S14.endNoB T 3 0 = true) ∧ (w0.getD 1 false = true → S14.endNoB T 5 0 = true) ∧
  (w0.getD 2 false = true → S14.endNoB T 6 0 = true) ∧
  (w0.getD 3 false = true → S14.endNoB T 9 0 = true ∧ 2 ≤ rs.length) ∧
  (wk.getD 0 false = true → S14.endNoB T 3 rs.length = true) ∧
  (wk.getD 1 false = true → S14.endNoB T 5 rs.length = true) ∧
  (wk.getD 2 false = true → S14.endNoB T 6 rs.length = true) ∧
  (wk.getD 3 false = true → S14.endNoB T 9 rs.length = true ∧ 2 ≤ rs.length)

instance (T : ClusterType) (rs : List ℕ) (sf o4 w0 wk : List Bool) : Decidable (DatP T rs sf o4 w0 wk) := by
  unfold DatP
  infer_instance

theorem cl_ne (x v : ℕ) (hv : v ≤ 10) (h : x ≠ v) : cl x ≠ v := by
  unfold cl
  omega

/-- **The driver** for a key `k ≠ 27`. -/
theorem i72_drive (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (k : ℕ) (m : Bool)
    (hT : c.T = Tree.tdxKeyT k m) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (hk27 : k ≠ 27)
    (rs : List ℕ) (sf o4 w0 wk : List Bool)
    (hdat : DatP (Tree.tdxKeyT k m) rs sf o4 w0 wk) (hfin : FinP rs sf o4 w0 wk)
    (h10 : (w0.getD 4 false = true → H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 10) ∧
      (wk.getD 4 false = true → H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 10)) :
    CnsI72 H d₀ c := by
  rw [← hT] at hdat
  unfold DatP at hdat
  obtain ⟨hrs, hpl, hl1, hrow, hno10, hsfT, ho4T, w00, w01, w02, w03, wk0, wk1, wk2, wk3⟩ := hdat
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov : ∀ (c' : Cluster H (H.ρ.face d₀)) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' →
      1 ≤ k' → k' ≤ 36 → Tree.cnsSort k k' ∈ Tree.cnsSetB := hcovB k hk1 hk36 hk27
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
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
  have hno10' : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 ≠ 10 := by
    intro j hj
    rw [hrs]
    exact hno10 j (by omega)
  have hgen := i72_gen H hE d₀ (by omega) c sf o4 hp hrow hno10' hsf hO
  have htab : ∀ x y : ℕ, tabR c.T.rowSizes c.T.path.length sf o4 x y = tabR rs (rs.length + 1) sf o4 x y := by
    intro x y
    rw [hrs, hpl]
  rw [htab] at hgen
  -- the windows
  have hA : AllowP rs w0 wk (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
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
    · exact cl_ne _ _ (by norm_num) (h10.1 hw)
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
    · exact cl_ne _ _ (by norm_num) (h10.2 hw)
  -- the finite check at the actual clamped lengths
  have hx0 := H.three_le_faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))
  have hxk := H.three_le_faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))
  have ha : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) := by unfold cl; omega
  have hb : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) := by unfold cl; omega
  unfold FinP at hfin
  have hf := hfin (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3) (by unfold cl; omega)
    (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3) (by unfold cl; omega) (by rw [ha, hb]; exact hA)
  rw [ha, hb] at hf
  unfold CnsI72
  have hpq : ((c.T.path.length : ℕ) : ℚ) = ((rs.length + 1 : ℕ) : ℚ) := by rw [hpl]
  rw [hpq]
  linarith

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.i72_drive
