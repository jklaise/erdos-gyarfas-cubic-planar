/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 for key 27 without the pair (27, 27), and T54M's named input
`Key27Tab17` (agent RP27, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.RP27Bridge
public import Erdos64.Planar.Top.T54M17TabB
public import Erdos64.Planar.Top.S12Local

/-!
# Key 27 without the pair (27, 27)

T54M's `t54m_k27` uses the pairs of `cnsSetA`, with `(27, 27)`, for the free spokes and the end windows. The bound
`uW 27 = 11/3` needs less (COMPUTED: `fullproof/lean/RP27/Repl17/repl17_tab2.py`):
* the free spokes of `RP27.lnk27_attrN` (copied here as `lnk27_attrW`; pairs of `cnsSetB` only);
* the windows W1 and W2 at the end with the 3-row (`p27_end_ne6`, `p27_end_ne9`, `p27_start_ne6`, `p27_start_ne9`,
  from `Pair27Off`);
* no 3-face at the end with the 6-row (`p27_start_ne3`, `p27_end_ne3`): that row is a 6-face next to the top 3-face of
  the type, and a 6-face touches at most one 3-face ([HK] 2.3 (3), `item23_three`); the top 3-face does not contain the
  end vertex of the path.
`k27_tailW`: the end of T54M's `chf_driveW`, with the flags as hypotheses. `fin27f_w`, `fin27t_w`: the finite checks at
`uW 27`. `p27_k27_tabW`: `chf ≤ uW 27` for every key-27 cluster of `Π_f` at a face of length `12..128`, with or
without a key-27 cluster that overlaps it. `p27_key27Tab17`: T54M's named input `Key27Tab17`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree HK.S5 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Link attribution for key 27** at a general face length `n ≥ 4` (a copy of `RP27.lnk27_attrN`, which lives in a
module with heavier imports). -/
theorem lnk27_attrW (H : HK.HKData G) (n : ℕ) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n) (h4 : 4 ≤ n)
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

/-! ### No 3-face at the end with the 6-row -/

/-- **No 3-face before the path of a plain key-27 cluster.** Row 0 is a 6-face next to the top 3-face; a second 3-face
next to it is the top 3-face ([HK] 2.3 (3)), which does not contain the first path vertex. -/
theorem p27_start_ne3 (H : HK.HKData G) {f : H.ρ.Face} (h12 : 12 ≤ H.ρ.faceLen f)
    (p : Cluster H f) (hT : p.T = tdxKeyT 27 false) :
    H.ρ.faceLen (H.ρ.nbr p.d₀ (H.ρ.faceLen f - 1)) ≠ 3 := by
  intro h3
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  obtain ⟨hl, hp, -⟩ := k27_dat false
  rw [← hT] at hl hp
  have h0 : 0 < p.T.faces.length := by omega
  have h3' : 3 < p.T.faces.length := by omega
  have hLF : H.ρ.nbr p.d₀ 0 = H.ρ.face (p.dart ⟨0, h0⟩) := by
    have h := path_dart_symm p 0 h0 4 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart p.d₀ 0).symm = _
    rw [← h, H.ρ.face_fdart]
  have hLF6 : H.ρ.faceLen (H.ρ.face (p.dart ⟨0, h0⟩)) = 6 := by
    rw [face_len_tv p 0 h0, hT]; decide
  have hTRI3 : H.ρ.faceLen (H.ρ.face (p.dart ⟨3, h3'⟩)) = 3 := by
    rw [face_len_tv p 3 h3', hT]; decide
  have hadjLF : H.FaceAdj (H.ρ.face (p.dart ⟨0, h0⟩)) (H.ρ.face (p.dart ⟨3, h3'⟩)) :=
    faceAdj_of_tdart p _ _ 2 2 (tdart_symm p 0 3 h0 h3' 2 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hadjX : H.FaceAdj (H.ρ.face (p.dart ⟨0, h0⟩)) (H.ρ.nbr p.d₀ (H.ρ.faceLen f - 1)) := by
    have h := S12.faceAdj_spoke H (H.ρ.fdart p.d₀ (H.ρ.faceLen f - 1)) 0
    rw [L72.nbr_pre p hn1 0, hLF] at h
    exact h
  have e := H.item23_three _ _ _ hLF6 hTRI3 h3 hadjLF hadjX
  have hX : H.ρ.nbr p.d₀ (H.ρ.faceLen f - 1) ∈ p.faceSet := by
    rw [← e]
    exact p.face_dart_mem_faceSet _
  have hin : p.φ (p.T.path.get ⟨0, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr p.d₀ (H.ρ.faceLen f - 1)) := by
    rw [L72.phi0_pre p hn1 (by omega)]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart p.d₀ (H.ρ.faceLen f - 1)).symm
  exact S14.in_faceSet_absurd p _ hX _ hin
    (by rw [h3]; exact noLen_of_eq hT 3 0 (by omega) (by decide +kernel) (by decide +kernel))

/-- **No 3-face after the path of a mirror key-27 cluster.** Row 3 is a 6-face next to the top 3-face; a second 3-face
next to it is the top 3-face ([HK] 2.3 (3)), which does not contain the last path vertex. -/
theorem p27_end_ne3 (H : HK.HKData G) {f : H.ρ.Face} (e : Cluster H f) (hT : e.T = tdxKeyT 27 true) :
    H.ρ.faceLen (H.ρ.nbr e.d₀ (e.T.path.length - 1)) ≠ 3 := by
  intro h3
  obtain ⟨hl, hp, -⟩ := k27_dat true
  rw [← hT] at hl hp
  have h0 : 0 < e.T.faces.length := by omega
  have h3' : 3 < e.T.faces.length := by omega
  rw [show e.T.path.length - 1 = 4 by omega] at h3
  have hLF : H.ρ.nbr e.d₀ 3 = H.ρ.face (e.dart ⟨0, h0⟩) := by
    have h := path_dart_symm e 0 h0 0 3 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
    show H.ρ.face (H.ρ.fdart e.d₀ 3).symm = _
    rw [← h, H.ρ.face_fdart]
  have hLF6 : H.ρ.faceLen (H.ρ.face (e.dart ⟨0, h0⟩)) = 6 := by
    rw [face_len_tv e 0 h0, hT]; decide
  have hTRI3 : H.ρ.faceLen (H.ρ.face (e.dart ⟨3, h3'⟩)) = 3 := by
    rw [face_len_tv e 3 h3', hT]; decide
  have hadjLF : H.FaceAdj (H.ρ.face (e.dart ⟨0, h0⟩)) (H.ρ.face (e.dart ⟨3, h3'⟩)) :=
    faceAdj_of_tdart e _ _ 2 2 (tdart_symm e 0 3 h0 h3' 2 2 (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide))
  have hadjX : H.FaceAdj (H.ρ.face (e.dart ⟨0, h0⟩)) (H.ρ.nbr e.d₀ 4) := by
    have h := S12.faceAdj_spoke H e.d₀ 3
    rw [hLF] at h
    exact H.faceAdj_comm h
  have e' := H.item23_three _ _ _ hLF6 hTRI3 h3 hadjLF hadjX
  have hX : H.ρ.nbr e.d₀ 4 ∈ e.faceSet := by
    rw [← e']
    exact e.face_dart_mem_faceSet _
  have hin : e.φ (e.T.path.get ⟨4, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr e.d₀ 4) := by
    rw [e.path_eq ⟨4, by omega⟩]
    exact H.ρ.snd_mem_faceVerts (H.ρ.fdart e.d₀ 4).symm
  exact S14.in_faceSet_absurd e _ hX _ hin
    (by rw [h3]; exact noLen_of_eq hT 3 4 (by omega) (by decide +kernel) (by decide +kernel))

/-! ### The tail of T54M's driver with the flags as hypotheses -/

/-- **The tail of `T54M.chf_driveW`**: from the free spokes, the OT4 facts, the allowed end lengths and the finite
check (no 3-5-3 windows: `wn = []`). -/
theorem k27_tailW (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (rs : List ℕ)
    (sf o4 w0 wk : List Bool) (hrs : c.T.rowSizes = rs) (hpl : c.T.path.length = rs.length + 1)
    (hl1 : 1 ≤ rs.length) (hrow : S1315.rowChkP c.T)
    (hsf : ∀ i < c.T.path.length, sf.getD i false = true → lnk H (H.ρ.spoke c.d₀ i).symm = 0)
    (hO : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 5 → o4.getD j false = true →
      dir H (H.ρ.fdart c.d₀ j).symm ≤ 1 / 3)
    (hA : AllowP rs w0 wk (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))))
    (u : ℚ) (hfin : T54M.FinW rs sf o4 [] w0 wk u) : chf H c ≤ u := by
  have hp : 2 ≤ c.T.path.length := by omega
  have hwn : ∀ s, ([] : List Bool).getD s false = true → s + 3 < c.T.path.length ∧
      c.T.rowSizes.getD s 0 = 3 ∧ c.T.rowSizes.getD (s + 1) 0 = 5 ∧ c.T.rowSizes.getD (s + 2) 0 = 3 := by
    intro s hs
    simp at hs
  have hgen := T54M.chf_genW H d₀ hn h128 c sf o4 [] hp hrow hsf hO hwn
  have htab : ∀ x y : ℕ, T54M.tabW c.T.rowSizes c.T.path.length sf o4 [] x y =
      T54M.tabW rs (rs.length + 1) sf o4 [] x y := by
    intro x y
    rw [hrs, hpl]
  rw [htab] at hgen
  have hAW : T54M.AllowW rs [] w0 wk (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    refine ⟨hA, ?_⟩
    intro s _ hs
    simp at hs
  have hx0 := H.three_le_faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))
  have hxk := H.three_le_faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))
  have ha : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) := by unfold cl; omega
  have hb : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3 + 3 =
      cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) := by unfold cl; omega
  unfold T54M.FinW at hfin
  have hf := hfin (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) - 3) (by unfold cl; omega)
    (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) - 3) (by unfold cl; omega)
    (by rw [ha, hb]; exact hAW)
  rw [ha, hb] at hf
  exact hgen.trans hf

/-! ### The finite checks at `uW 27` with the flags that avoid (27, 27) -/

theorem fin27f_w : T54M.FinW [6, 6, 6, 3] [true, false, true, false, false] [false, false, false, false] []
    [true, false, false, false, false] [false, false, true, true, false] (T54M.uW 27) := by
  decide +kernel

theorem fin27t_w : T54M.FinW [3, 6, 6, 6] [false, false, true, false, true] [false, false, false, false] []
    [false, false, true, true, false] [true, false, false, false, false] (T54M.uW 27) := by
  decide +kernel

/-! ### Key 27 at a face of length `12..128` -/

/-- **Key 27, orientation `false`**: `chf ≤ uW 27`, without the pair (27, 27). -/
theorem p27_k27f_tab (H : HK.HKData G) (d₀ : G.Dart) (hn : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (hT : c.T = Tree.tdxKeyT 27 false) : chf H c ≤ T54M.uW 27 := by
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
        (lnk27_attrW H _ rfl (by omega) c hc false hT 0 hi _ _ hLF6 hTRI hTRI3 hadjLF
          (Or.inr (by rw [H.ρ.face_spoke, hLF])))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 2 hi
        (lnk27_attrW H _ rfl (by omega) c hc false hT 2 hi _ _ hMID6 hTRI hTRI3 hadjMID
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
  have hK9 := p27_end_ne9 H hn hoff c hc hT
  have hX3 := p27_start_ne3 H hn c hT
  have hA : AllowP [6, 6, 6, 3] [true, false, false, false, false] [false, false, true, true, false]
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    unfold AllowP
    exact ⟨Or.inr (cl_ne _ _ (by norm_num) hX3), Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
      Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK6)),
      Or.inr (Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK9))), Or.inl rfl⟩
  exact k27_tailW H d₀ (by omega) h128 c [6, 6, 6, 3] _ _ _ _ hrs (by rw [hp]; rfl) (by norm_num) hrowT hsf hO hA
    _ fin27f_w

/-- **Key 27, orientation `true`**: `chf ≤ uW 27`, without the pair (27, 27). -/
theorem p27_k27t_tab (H : HK.HKData G) (d₀ : G.Dart) (hn : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (hT : c.T = Tree.tdxKeyT 27 true) : chf H c ≤ T54M.uW 27 := by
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
        (lnk27_attrW H _ rfl (by omega) c hc true hT 2 hi _ _ hRT6 (c.face_dart_mem_faceSet _) hT3R3 hadjRT
          (Or.inl ((H.ρ.face_spoke_succ_symm c.d₀ H.cubic 1).trans hRT).symm))
        (S1315.spokeFreeB_spec (by rw [hT]; decide))
    · simp at hf
    · exact S1315.lnk_zero_of_free H c 4 hi
        (lnk27_attrW H _ rfl (by omega) c hc true hT 4 hi _ _ hLF6 (c.face_dart_mem_faceSet _) hTRI3 hadjLF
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
  have hK9 := p27_start_ne9 H hn hoff c hc hT
  have hX3 := p27_end_ne3 H c hT
  have hA : AllowP [3, 6, 6, 6] [false, false, true, true, false] [true, false, false, false, false]
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
    unfold AllowP
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK6)),
      Or.inr (Or.inr (Or.inr (cl_ne _ _ (by norm_num) hK9))), Or.inl rfl,
      Or.inr (cl_ne _ _ (by norm_num) hX3), Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  exact k27_tailW H d₀ (by omega) h128 c [3, 6, 6, 6] _ _ _ _ hrs (by rw [hp]; rfl) (by norm_num) hrowT hsf hO hA
    _ fin27t_w

/-- **Table 5.4 for key 27 without the pair (27, 27)**: every key-27 cluster of `Π_f` at a face of length `12..128`
has `chf ≤ uW 27 = 11/3`. -/
theorem p27_k27_tabW (H : HK.HKData G) (d₀ : G.Dart) (hn : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (m : Bool) (hT : c.T = Tree.tdxKeyT 27 m) : chf H c ≤ T54M.uW 27 := by
  cases m
  · exact p27_k27f_tab H d₀ hn h128 c hc hT
  · exact p27_k27t_tab H d₀ hn h128 c hc hT

/-- **T54M's named input `Key27Tab17`**, PROVED without the pair (27, 27). -/
theorem p27_key27Tab17 (H : HK.HKData G) : T54M.Key27Tab17 H := by
  intro d₀ hf c hc m hT
  exact p27_k27_tabW H d₀ (by omega) (by omega) c hc m hT

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_start_ne3
#print axioms Erdos64.Planar.Top.RP27.p27_end_ne3
#print axioms Erdos64.Planar.Top.RP27.k27_tailW
#print axioms Erdos64.Planar.Top.RP27.p27_k27_tabW
#print axioms Erdos64.Planar.Top.RP27.p27_key27Tab17
