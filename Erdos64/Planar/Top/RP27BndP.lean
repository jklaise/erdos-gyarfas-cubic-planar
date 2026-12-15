/-
Erdős Problem 64 for cubic planar graphs: BR10's `Repl27BndP` (key 27 at one face length) and `BoundMidR10` with the
(27,27) inputs filled in (agent RP27).
-/
module

public import Erdos64.Planar.Top.RP27BR10
public import Erdos64.Planar.Top.RP27AtTop
public import Erdos64.Planar.Top.BR10Top3

/-!
# Key 27 at one face length, and `BoundMidR10`

* `p27_k27_bnd`: a key-27 cluster of `Π_f` has `chf + R10 block weight ≤ 13/3` on a face of length `n ≥ 12`, given
  `Exc10`. A copy of L72's `l72_i72_k27` (which needs `72 ≤ n` only in its statement) with the bound `13/3` (the
  maximum of L72's finite check) in place of `17/18 · 5`, and with `Key27End6` at `n` from `p27_end_ne6` /
  `p27_start_ne6` (`RP27Bridge.lean`). `lnk27_attrN`, `i72_tailb`, `FinPb`: the copies of `lnk27_attr`, `i72_tail`,
  `FinP` for a general length and a general bound.
* `p27_repl27BndP`: BR10's `Repl27BndP H n (13/3)` for every `n ≥ 12`.
* `p27_boundMidR10`: BR10's `br10_boundMidR10_2` with `h27`, `hF`, `hBA`, `hBP` filled in by RP27's theorems.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree HK.S5 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Link attribution for key 27** (`L72.lnk27_attr` for a general face length `n ≥ 4`). -/
theorem lnk27_attrN (H : HK.HKData G) (n : ℕ) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n) (h4 : 4 ≤ n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (m : Bool) (hT : c.T = Tree.tdxKeyT 27 m) (i : ℕ)
    (hi : i < c.T.path.length) (R TR : H.ρ.Face) (hR6 : H.ρ.faceLen R = 6) (hTR : TR ∈ c.faceSet)
    (hTR3 : H.ρ.faceLen TR = 3) (hRT : H.FaceAdj R TR)
    (hside : R = H.ρ.face (H.ρ.spoke c.d₀ i).symm ∨ R = H.ρ.face (H.ρ.spoke c.d₀ i)) :
    lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet := by
  intro hx
  obtain ⟨-, hcase⟩ := m3b_lnk_cases H _ hx
  have hadj : ∀ len, H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))) = len + 1 →
      H.FaceAdj R (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))) := by
    intro len hlen
    rcases hside with hR | hR
    · rw [hR]
      exact sender_adj_first H _
    · have h := sender_adj_last H (H.ρ.spoke c.d₀ i).symm len hlen
      rw [SimpleGraph.Dart.symm_symm] at h
      rw [hR]
      exact h
  rcases hcase with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h5, -⟩
  · have e := H.item23_three R TR _ hR6 hTR3 h3 hRT (hadj 2 (by rw [h3]))
    rw [← e]
    exact hTR
  · have e := H.item23_three R TR _ hR6 hTR3 h3 hRT (hadj 2 (by rw [h3]))
    rw [← e]
    exact hTR
  · have hdf : H.ρ.face (H.ρ.fdart c.d₀ i) = f := (H.ρ.face_fdart c.d₀ i).trans c.face_d₀
    obtain ⟨c', hc', hs, hu⟩ := S1315.link_sender H (H.ρ.fdart c.d₀ i) hdf (by omega) hx
    obtain ⟨k', hk1', hk36', m', hT'⟩ := Tree.tdx_type_cases c'.T c'.mem
    by_cases hk27 : k' = 27
    · exfalso
      obtain ⟨mm, hmm⟩ := (c'.mem_faceSet_iff _).1 hs
      have hlen : H.ρ.faceLen (H.ρ.face (Tree.m3bD H (H.ρ.fdart c.d₀ i))) ∈ c'.T.faces.map List.length := by
        rw [← hmm, c'.dart_len mm]
        exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩
      rw [hT', hk27] at hlen
      have h27 : ∀ mm' : Bool, ∀ x ∈ (Tree.tdxKeyT 27 mm').faces.map List.length, x ≠ 5 := by decide
      exact h27 m' _ hlen h5
    · have hx0 : (H.ρ.fdart c.d₀ i).fst ∈ c.pathVerts := S12.fvert_mem_pathVerts c i hi
      have hfs := brg_bridge_S H n Tree.cnsSetB (pairsB H n) hL c c' hc hc' _ hx0 hu 27 k' m m' hT hT'
        (sort27 k' hk1' hk36' hk27)
      rw [hfs]
      exact hs

/-- `L72.FinP` with a general bound `b` in place of `17/18 · |P|`. -/
def FinPb (rs : List ℕ) (sf o4 w0 wk : List Bool) (b : ℚ) : Prop :=
  ∀ a < 9, ∀ b' < 9, AllowP rs w0 wk (a + 3) (b' + 3) → tabR rs (rs.length + 1) sf o4 (a + 3) (b' + 3) ≤ b

instance (rs : List ℕ) (sf o4 w0 wk : List Bool) (b : ℚ) : Decidable (FinPb rs sf o4 w0 wk b) := by
  unfold FinPb
  infer_instance

/-- **The tail of the driver with a general bound** (`L72.i72_tail` with `FinPb`). -/
theorem i72_tailb (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (rs : List ℕ) (sf o4 w0 wk : List Bool)
    (hrs : c.T.rowSizes = rs) (hpl : c.T.path.length = rs.length + 1) (hl1 : 1 ≤ rs.length)
    (hrow : S1315.rowChkP c.T) (hno10 : ∀ j < rs.length, rs.getD j 0 ≠ 10)
    (hsf : ∀ i < c.T.path.length, sf.getD i false = true → lnk H (H.ρ.spoke c.d₀ i).symm = 0)
    (hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 → o4.getD j false = true →
      dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3)
    (hA : AllowP rs w0 wk (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))))
    (b : ℚ) (hfin : FinPb rs sf o4 w0 wk b) :
    chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤ b := by
  have hp : 2 ≤ c.T.path.length := by omega
  have hno10' : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 ≠ 10 := by
    intro j hj
    rw [hrs]
    exact hno10 j (by omega)
  have hgen := i72_gen H hE d₀ hn c sf o4 hp hrow hno10' hsf hO
  have htab : ∀ x y : ℕ, tabR c.T.rowSizes c.T.path.length sf o4 x y = tabR rs (rs.length + 1) sf o4 x y := by
    intro x y
    rw [hrs, hpl]
  rw [htab] at hgen
  have hx0 := H.three_le_faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))
  have hxk := H.three_le_faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))
  have ha : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) := by unfold cl; omega
  have hb : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) := by unfold cl; omega
  unfold FinPb at hfin
  have hf := hfin (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3) (by unfold cl; omega)
    (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3) (by unfold cl; omega) (by rw [ha, hb]; exact hA)
  rw [ha, hb] at hf
  linarith

theorem fin27f_b : FinPb [6, 6, 6, 3] [true, false, true, false, false] [false, false, false, false]
    [false, false, false, false, false] [false, false, true, false, false] (13 / 3) := by
  decide +kernel

theorem fin27t_b : FinPb [3, 6, 6, 6] [false, false, true, false, true] [false, false, false, false]
    [false, false, true, false, false] [false, false, false, false, false] (13 / 3) := by
  decide +kernel

/-- **Key 27, orientation `false`, at a face of length `n ≥ 12`**: `chf + R10 block weight ≤ 13/3`. -/
theorem p27_k27f_bnd (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 27 false) :
    chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      13 / 3 := by
  have hoff : Pair27Off H (H.ρ.faceLen (H.ρ.face d₀)) := Tree.p27_off_all H _
  obtain ⟨hl, hp, hrowT⟩ := k27_dat false
  rw [← hT] at hl hp hrowT
  have hrs : c.T.rowSizes = [6, 6, 6, 3] := by rw [hT]; decide
  have h0 : 0 < c.T.faces.length := by omega
  have h1 : 1 < c.T.faces.length := by omega
  have h3 : 3 < c.T.faces.length := by omega
  have hLF : H.ρ.nbr c.d₀ 0 = H.ρ.face (c.dart ⟨0, h0⟩) := by
    have h := path_dart_symm c 0 h0 4 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 0).symm = _
    rw [← h, H.ρ.face_fdart]
  have hMID : H.ρ.nbr c.d₀ 1 = H.ρ.face (c.dart ⟨1, h1⟩) := by
    have h := path_dart_symm c 1 h1 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 1).symm = _
    rw [← h, H.ρ.face_fdart]
  have hLF6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, h0⟩)) = 6 := by
    rw [face_len_tv c 0 h0, hT]; decide
  have hMID6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, h1⟩)) = 6 := by
    rw [face_len_tv c 1 h1, hT]; decide
  have hTRI3 : H.ρ.faceLen (H.ρ.face (c.dart ⟨3, h3⟩)) = 3 := by
    rw [face_len_tv c 3 h3, hT]; decide
  have hadjLF : H.FaceAdj (H.ρ.face (c.dart ⟨0, h0⟩)) (H.ρ.face (c.dart ⟨3, h3⟩)) :=
    faceAdj_of_tdart c _ _ 2 2 (tdart_symm c 0 3 h0 h3 2 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hadjMID : H.FaceAdj (H.ρ.face (c.dart ⟨1, h1⟩)) (H.ρ.face (c.dart ⟨3, h3⟩)) :=
    faceAdj_of_tdart c _ _ 0 1 (tdart_symm c 1 3 h1 h3 0 1 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hTRI : H.ρ.face (c.dart ⟨3, h3⟩) ∈ c.faceSet := c.face_dart_mem_faceSet _
  have hsf : ∀ i < c.T.path.length, [true, false, true, false, false].getD i false = true →
      lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
    intro i hi hf
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact S1315.lnk_zero_of_free H c 0 hi
        (lnk27_attrN H _ rfl (by omega) c hc false hT 0 hi _ _ hLF6 hTRI hTRI3 hadjLF
          (Or.inr (by rw [H.ρ.face_spoke, hLF])))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 2 hi
        (lnk27_attrN H _ rfl (by omega) c hc false hT 2 hi _ _ hMID6 hTRI hTRI3 hadjMID
          (Or.inl ((H.ρ.face_spoke_succ_symm c.d₀ H.cubic 1).trans hMID).symm))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · simp at hf
  have hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 →
      [false, false, false, false].getD j false = true → dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3 := by
    intro j hj h5 _
    exfalso
    rw [hrs] at h5
    have hj4 : j < 4 := by omega
    interval_cases j <;> simp at h5
  have hK6 := p27_end_ne6 H hn hoff c hc hT
  have hA : AllowP [6, 6, 6, 3] [false, false, false, false, false] [false, false, true, false, false]
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    unfold AllowP
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
      Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK6)), Or.inl rfl, Or.inl rfl⟩
  exact i72_tailb H hE d₀ (by omega) c [6, 6, 6, 3] _ _ _ _ hrs (by rw [hp]; rfl) (by norm_num) hrowT
    (by decide) hsf hO hA (13 / 3) fin27f_b

/-- **Key 27, orientation `true`, at a face of length `n ≥ 12`**: `chf + R10 block weight ≤ 13/3`. -/
theorem p27_k27t_bnd (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 27 true) :
    chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      13 / 3 := by
  have hoff : Pair27Off H (H.ρ.faceLen (H.ρ.face d₀)) := Tree.p27_off_all H _
  obtain ⟨hl, hp, hrowT⟩ := k27_dat true
  rw [← hT] at hl hp hrowT
  have hrs : c.T.rowSizes = [3, 6, 6, 6] := by rw [hT]; decide
  have h0 : 0 < c.T.faces.length := by omega
  have h2 : 2 < c.T.faces.length := by omega
  have h3 : 3 < c.T.faces.length := by omega
  have h5 : 5 < c.T.faces.length := by omega
  have hRT : H.ρ.nbr c.d₀ 1 = H.ρ.face (c.dart ⟨2, h2⟩) := by
    have h := path_dart_symm c 2 h2 0 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 1).symm = _
    rw [← h, H.ρ.face_fdart]
  have hLF : H.ρ.nbr c.d₀ 3 = H.ρ.face (c.dart ⟨0, h0⟩) := by
    have h := path_dart_symm c 0 h0 0 3 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart c.d₀ 3).symm = _
    rw [← h, H.ρ.face_fdart]
  have hRT6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨2, h2⟩)) = 6 := by
    rw [face_len_tv c 2 h2, hT]; decide
  have hLF6 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, h0⟩)) = 6 := by
    rw [face_len_tv c 0 h0, hT]; decide
  have hT3R3 : H.ρ.faceLen (H.ρ.face (c.dart ⟨5, h5⟩)) = 3 := by
    rw [face_len_tv c 5 h5, hT]; decide
  have hTRI3 : H.ρ.faceLen (H.ρ.face (c.dart ⟨3, h3⟩)) = 3 := by
    rw [face_len_tv c 3 h3, hT]; decide
  have hadjRT : H.FaceAdj (H.ρ.face (c.dart ⟨2, h2⟩)) (H.ρ.face (c.dart ⟨5, h5⟩)) :=
    faceAdj_of_tdart c _ _ 1 2 (tdart_symm c 2 5 h2 h5 1 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hadjLF : H.FaceAdj (H.ρ.face (c.dart ⟨0, h0⟩)) (H.ρ.face (c.dart ⟨3, h3⟩)) :=
    faceAdj_of_tdart c _ _ 2 2 (tdart_symm c 0 3 h0 h3 2 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hsf : ∀ i < c.T.path.length, [false, false, true, false, true].getD i false = true →
      lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
    intro i hi hf
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · simp at hf
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 2 hi
        (lnk27_attrN H _ rfl (by omega) c hc true hT 2 hi _ _ hRT6 (c.face_dart_mem_faceSet _) hT3R3 hadjRT
          (Or.inl ((H.ρ.face_spoke_succ_symm c.d₀ H.cubic 1).trans hRT).symm))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 4 hi
        (lnk27_attrN H _ rfl (by omega) c hc true hT 4 hi _ _ hLF6 (c.face_dart_mem_faceSet _) hTRI3 hadjLF
          (Or.inl ((H.ρ.face_spoke_succ_symm c.d₀ H.cubic 3).trans hLF).symm))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
  have hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 →
      [false, false, false, false].getD j false = true → dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3 := by
    intro j hj h5' _
    exfalso
    rw [hrs] at h5'
    have hj4 : j < 4 := by omega
    interval_cases j <;> simp at h5'
  have hK6 := p27_start_ne6 H hn hoff c hc hT
  have hA : AllowP [3, 6, 6, 6] [false, false, true, false, false] [false, false, false, false, false]
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    unfold AllowP
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK6)), Or.inl rfl, Or.inl rfl,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  exact i72_tailb H hE d₀ (by omega) c [3, 6, 6, 6] _ _ _ _ hrs (by rw [hp]; rfl) (by norm_num) hrowT
    (by decide) hsf hO hA (13 / 3) fin27t_b

/-- **Key 27 at a face of length `n ≥ 12`**: `chf + R10 block weight ≤ 13/3`, given `Exc10`. -/
theorem p27_k27_bnd (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool) (hT : c.T = Tree.tdxKeyT 27 m) :
    chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      13 / 3 := by
  cases m
  · exact p27_k27f_bnd H hE d₀ hn c hc hT
  · exact p27_k27t_bnd H hE d₀ hn c hc hT

/-- **BR10's `Repl27BndP H n (13/3)`** for every face length `n ≥ 12`, given `Exc10`. -/
theorem p27_repl27BndP (H : HK.HKData G) (hE : Exc10 H) (n : ℕ) (h12 : 12 ≤ n) :
    BR10.Repl27BndP H n (13 / 3) := by
  intro d₀ hn R0 D A hfam c hc _ hk
  subst hn
  obtain ⟨-, -, m, hT⟩ := keyOf_spec c
  rw [hk] at hT
  exact p27_k27_bnd H hE d₀ h12 c (hfam.1 c hc) m hT

/-- **`BoundMidR10 H`** (faces of length 25 to 71 under R10): BR10's `br10_boundMidR10_2` with the (27,27) inputs
`h27`, `hF`, `hBA`, `hBP` filled in by RP27. -/
theorem p27_boundMidR10 (H : HK.HKData G) (hE : Exc10 H)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → BR10.R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.MRowAtW H n)
    (hEnd33 : BR10.R10EndAt H 33 BR10.br10vm33) (hEnd34 : BR10.R10EndAt H 34 BR10.br10vm34)
    (hEnd35 : BR10.R10EndAt H 35 BR10.br10vm35) (hEnd36 : BR10.R10EndAt H 36 BR10.br10vm36)
    (hEnd37 : BR10.R10EndAt H 37 BR10.br10vm37) (hEnd38 : BR10.R10EndAt H 38 BR10.br10vm38)
    (hEnd39 : BR10.R10EndAt H 39 BR10.br10vm39) (hEnd65 : BR10.R10EndAt H 65 BR10.br10vm65)
    (hEnd66 : BR10.R10EndAt H 66 BR10.br10vm66) (hEnd67 : BR10.R10EndAt H 67 BR10.br10vm67)
    (hEnd68 : BR10.R10EndAt H 68 BR10.br10vm68) (hEnd69 : BR10.R10EndAt H 69 BR10.br10vm69)
    (hEnd70 : BR10.R10EndAt H 70 BR10.br10vm70) (hEnd71 : BR10.R10EndAt H 71 BR10.br10vm71)
    (h16 : ChfTableAt H 33 [16] (fun _ => 16 / 3)) (h21 : ChfTableAt H 33 [21] (fun _ => 8 / 3)) :
    BoundMidR10 H :=
  BR10.br10_boundMidR10_2 H hE (p27_pair27_step1 H) hR3 hMW
    (fun n hn => p27_repl27Fam H n (by omega))
    (fun n hn => BR10.repl27BndA_mono H n (by norm_num) (p27_repl27BndA H hE n (by omega)))
    (fun n hn => p27_repl27BndP H hE n (by omega))
    hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39 hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71 h16 h21

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_k27_bnd
#print axioms Erdos64.Planar.Top.RP27.p27_repl27BndP
#print axioms Erdos64.Planar.Top.RP27.p27_boundMidR10
