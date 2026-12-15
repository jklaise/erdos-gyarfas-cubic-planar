/-
Erdős Problem 64 for cubic planar graphs: the (27,27) bridge, the end windows of key 27 and `Key27End6`
(agent RP27).
-/
module

public import Erdos64.Planar.HK.S3.RP27Off
public import Erdos64.Planar.Top.L72Key27

/-!
# The (27,27) bridge and the end windows of key 27

* `p27_bridge`: two key-27 clusters of `Π_f` with a common path vertex have the same face set, or they are the
  survivor pair `Surv27 e p` (the mirror cluster `e` first, the plain cluster `p` starting two positions later), in
  one order or the other. From `Pair27Off` (`HK/S3/RP27Off.lean`, every face length).
* `attr27`: attribution through a cluster for a key-27 cluster `c` (as `S14.attr_via`): a cluster with a 3- or 5-face
  across the inner path dart `j` of `c` has its faces in `F(c)`, when `j < 2` for the mirror type and `2 ≤ j` for the
  plain type (then the survivor relation cannot hold, by the path positions).
* The windows of key 27 at a general face length `n ≥ 12`: the face before the path of a mirror key-27 cluster of
  `Π_f`, and the face after the path of a plain one, are not 6-faces (`W1`) and not 9-faces (`W2`).
* `p27_key27End6`: L72's named input `Key27End6` (both halves).
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The survivor relation of (27,27)**: `e` is a mirror key-27 cluster and `p` a plain one whose path starts two
positions after the path of `e` (P341's placement `(a = 2, d = -1)`). -/
def Surv27 {H : HK.HKData G} {f : H.ρ.Face} (e p : Cluster H f) : Prop :=
  e.T = tdxKeyT 27 true ∧ p.T = tdxKeyT 27 false ∧ p.d₀ = H.ρ.fdart e.d₀ 2

theorem tdxM27 : tdxM 27 = 5 := by decide

theorem keyT27_rows_true : (tdxKeyT 27 true).rowSizes = [3, 6, 6, 6] := by decide +kernel

theorem keyT27_rows_false : (tdxKeyT 27 false).rowSizes = [6, 6, 6, 3] := by decide +kernel

theorem keyT27_ne : tdxKeyT 27 true ≠ tdxKeyT 27 false := by
  intro h
  have h1 := keyT27_rows_true
  rw [h, keyT27_rows_false] at h1
  simp at h1

theorem keyT27_m_true {T : ClusterType} {m : Bool} (h1 : T = tdxKeyT 27 m) (h2 : T = tdxKeyT 27 true) :
    m = true := by
  cases m
  · exact absurd (h2.symm.trans h1) keyT27_ne
  · rfl

theorem keyT27_m_false {T : ClusterType} {m : Bool} (h1 : T = tdxKeyT 27 m) (h2 : T = tdxKeyT 27 false) :
    m = false := by
  cases m
  · rfl
  · exact absurd (h1.symm.trans h2) keyT27_ne

theorem path_len27 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m : Bool} (hT : c.T = tdxKeyT 27 m) :
    c.T.path.length = 5 := by
  rw [hT, tdxKeyT_len, tdxM27]

theorem rowChk27 (m : Bool) : S1315.rowChkP (tdxKeyT 27 m) := by
  cases m <;> decide +kernel

/-- The face across the path edge `k` of a key-27 cluster has the row size `k` of its type. -/
theorem row27 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m : Bool} (hT : c.T = tdxKeyT 27 m)
    (k : ℕ) (hk : k < 4) : H.ρ.faceLen (H.ρ.nbr c.d₀ k) = (tdxKeyT 27 m).rowSizes.getD k 0 := by
  have hchk : S1315.rowChkP c.T := by rw [hT]; exact rowChk27 m
  have hl := path_len27 c hT
  rw [S1315.nbr_len_row c hchk k (by omega), hT]

/-- `noLenB` along an equality of types. -/
theorem noLen_of_eq {T T' : ClusterType} (h : T = T') (s i : ℕ) (hi : i < T.path.length)
    (hi' : i < T'.path.length) (hb : S14.noLenB T' s (T'.path.get ⟨i, hi'⟩) = true) :
    S14.noLenB T s (T.path.get ⟨i, hi⟩) = true := by
  subst h
  exact hb

/-- The key pair `(27, k')` with `k' ≠ 27` is in `cnsSetB`. -/
theorem sortB27 (k' : ℕ) (h1 : 1 ≤ k') (h36 : k' ≤ 36) (h27 : k' ≠ 27) : Tree.cnsSort 27 k' ∈ Tree.cnsSetB := by
  unfold Tree.cnsSort Tree.cnsSetB
  split_ifs with h
  · simp only [Set.mem_setOf_eq, ne_eq, Prod.mk.injEq, not_and]
    exact ⟨by norm_num, h, h36, fun _ e => absurd e h27⟩
  · simp only [Set.mem_setOf_eq, ne_eq, Prod.mk.injEq, not_and]
    exact ⟨h1, by omega, by norm_num, fun e _ => absurd e h27⟩

/-! ### The bridge -/

/-- **The (27,27) bridge.** Two key-27 clusters of `Π_f` with a common path vertex have the same face set, or they are
the survivor pair in one order or the other. -/
theorem p27_bridge (H : HK.HKData G) {f : H.ρ.Face} (hoff : Pair27Off H (H.ρ.faceLen f))
    (c c' : Cluster H f) (hc : c ∈ PiF H f) (hc' : c' ∈ PiF H f) (m m' : Bool)
    (hT : c.T = tdxKeyT 27 m) (hT' : c'.T = tdxKeyT 27 m')
    (hov : ∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) :
    c.faceSet = c'.faceSet ∨ Surv27 c c' ∨ Surv27 c' c := by
  obtain ⟨a, ha, hda, hrange⟩ := tdx_overlap_range H c c' hov
  have hT1 : c.T = tdxT1 27 (tdxOrient m m') := by rw [tdxT1_orient]; exact hT
  have hT2 : c'.T = tdxT2 27 (tdxOrient m m') := by rw [tdxT2_orient]; exact hT'
  rw [hT1, hT2] at hrange
  by_cases hs : p27Surv (tdxOrient m m') a (H.ρ.faceLen f)
  · right
    rcases hs with ⟨ho, ha2⟩ | ⟨ho, ha2⟩
    · left
      cases m <;> cases m' <;> simp [tdxOrient] at ho
      exact ⟨hT, hT', by rw [hda, ha2]⟩
    · right
      cases m <;> cases m' <;> simp [tdxOrient] at ho
      refine ⟨hT', hT, ?_⟩
      rw [hda, S12.fdart_fdart', show 2 + a = H.ρ.faceLen (H.ρ.face c.d₀) by rw [c.face_d₀]; omega]
      exact (H.ρ.fdart_faceLen c.d₀).symm
  · left
    exact hoff f c c' (tdxOrient m m') (H.ρ.faceLen f) a (tdxOrient_lt m m') hT1 hT2 rfl le_rfl ha hrange hs
      hda hc hc'

/-! ### Attribution through a cluster, for key 27 -/

/-- **Attribution for key 27.** Let `c ∈ Π_f` be a key-27 cluster and `c1` a cluster of `f` that contains the 3- or
5-face across the inner path dart `j` of `c`. If `j < 2` for the mirror type and `2 ≤ j` for the plain type, then
`F(c1) ⊆ F(c)`. -/
theorem attr27 (H : HK.HKData G) {f : H.ρ.Face} (h12 : 12 ≤ H.ρ.faceLen f) (hoff : Pair27Off H (H.ρ.faceLen f))
    (c : Cluster H f) (hc : c ∈ PiF H f) (mc : Bool) (hT : c.T = tdxKeyT 27 mc)
    (c1 : Cluster H f) (j : ℕ) (hj : j + 1 < 5) (hjm : (mc = true → j < 2) ∧ (mc = false → 2 ≤ j))
    (hd1 : H.ρ.face (H.ρ.fdart c.d₀ j).symm ∈ c1.faceSet)
    (h35 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ j).symm) = 3 ∨
      H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ j).symm) = 5) :
    c1.faceSet ⊆ c.faceSet := by
  have hlen := path_len27 c hT
  have hdf : H.ρ.face (H.ρ.fdart c.d₀ j) = f := (H.ρ.face_fdart c.d₀ j).trans c.face_d₀
  obtain ⟨Y, hY, hsub⟩ := exists_mem_piF H _ c1
  obtain ⟨i, hi, hdi⟩ := Tree.m2_core Y (by omega) hdf (hsub hd1) h35
  have hY0 : H.ρ.fvert c.d₀ j ∈ Y.pathVerts := by
    have e : H.ρ.fvert c.d₀ j = H.ρ.fvert Y.d₀ i := congrArg (fun x : G.Dart => x.fst) hdi
    rw [e]
    exact S12.fvert_mem_pathVerts Y i (by omega)
  have hc0 : H.ρ.fvert c.d₀ j ∈ c.pathVerts := S12.fvert_mem_pathVerts c j (by omega)
  obtain ⟨kY, hk1, hk36, mY, hTY⟩ := Tree.tdx_type_cases Y.T Y.mem
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hYfL : H.ρ.faceLen (H.ρ.face Y.d₀) = H.ρ.faceLen f := by rw [Y.face_d₀]
  by_cases hk : kY = 27
  · subst hk
    have hYl := path_len27 Y hTY
    rcases p27_bridge H hoff c Y hc hY mc mY hT hTY ⟨_, hc0, hY0⟩ with hfs | hs | hs
    · rw [hfs]
      exact hsub
    · exfalso
      obtain ⟨hcm, -, hYd⟩ := hs
      have hj2 := hjm.1 (keyT27_m_true hT hcm)
      have e1 : H.ρ.fdart c.d₀ j = H.ρ.fdart c.d₀ (i + 2) := by
        rw [hdi, hYd, S12.fdart_fdart']
      have := H.ρ.fdart_injOn c.d₀ (by rw [hfL]; omega) (by rw [hfL]; omega) e1
      omega
    · exfalso
      obtain ⟨-, hcm, hcd⟩ := hs
      have hj2 := hjm.2 (keyT27_m_false hT hcm)
      have e1 : H.ρ.fdart Y.d₀ (j + 2) = H.ρ.fdart Y.d₀ i := by
        rw [← hdi, hcd, S12.fdart_fdart']
      have := H.ρ.fdart_injOn Y.d₀ (by rw [hYfL]; omega) (by rw [hYfL]; omega) e1
      omega
  · have hS := L72.pairsB H (H.ρ.faceLen f)
    rw [brg_bridge_S H (H.ρ.faceLen f) Tree.cnsSetB hS rfl c Y hc hY _ hc0 hY0 27 kY mc mY hT hTY
      (sortB27 kY hk1 hk36 hk)]
    exact hsub

/-! ### The windows of key 27 (a general face length `n ≥ 12`) -/

/-- **W1 at the start of a mirror key-27 cluster**: the face before the path is not a 6-face. -/
theorem p27_start_ne6 (H : HK.HKData G) {f : H.ρ.Face} (h12 : 12 ≤ H.ρ.faceLen f)
    (hoff : Pair27Off H (H.ρ.faceLen f)) (e : Cluster H f) (he : e ∈ PiF H f) (hT : e.T = tdxKeyT 27 true) :
    H.ρ.faceLen (H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1)) ≠ 6 := by
  intro h6
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hl := path_len27 e hT
  have h3 : H.ρ.faceLen (H.ρ.nbr e.d₀ 0) = 3 := by
    rw [row27 e hT 0 (by norm_num), keyT27_rows_true]
    rfl
  have e0 : H.ρ.face (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)) = f := L72.face_pre e
  have hn0 : H.ρ.nbr (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)) 0 = H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1) := rfl
  have hnx : H.ρ.nbr (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)) 1 = H.ρ.nbr e.d₀ 0 := L72.nbr_pre e hn1 0
  obtain ⟨c1, hX1, hT1⟩ := S14.exists_cluster_six_three H (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1))
    (by rw [hn0]; exact h6) (by rw [hnx]; exact h3)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn0] at hX1
  rw [hnx] at hT1
  have hsub := attr27 H h12 hoff e he true hT c2 0 (by norm_num)
    ⟨fun _ => by norm_num, fun h => absurd h (by decide)⟩ (by rw [hfs]; exact hT1) (Or.inl h3)
  have hX : H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1) ∈ e.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : e.φ (e.T.path.get ⟨0, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1)) := by
    rw [L72.phi0_pre e hn1 (by omega)]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)).symm
  exact S14.in_faceSet_absurd e _ hX _ hin
    (by rw [h6]; exact noLen_of_eq hT 6 0 (by omega) (by decide +kernel) (by decide +kernel))

/-- **W2 at the start of a mirror key-27 cluster**: the face before the path is not a 9-face. -/
theorem p27_start_ne9 (H : HK.HKData G) {f : H.ρ.Face} (h12 : 12 ≤ H.ρ.faceLen f)
    (hoff : Pair27Off H (H.ρ.faceLen f)) (e : Cluster H f) (he : e ∈ PiF H f) (hT : e.T = tdxKeyT 27 true) :
    H.ρ.faceLen (H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1)) ≠ 9 := by
  intro h9
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hl := path_len27 e hT
  have h3 : H.ρ.faceLen (H.ρ.nbr e.d₀ 0) = 3 := by
    rw [row27 e hT 0 (by norm_num), keyT27_rows_true]
    rfl
  have h6 : H.ρ.faceLen (H.ρ.nbr e.d₀ 1) = 6 := by
    rw [row27 e hT 1 (by norm_num), keyT27_rows_true]
    rfl
  have e0 : H.ρ.face (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)) = f := L72.face_pre e
  have hn0 : H.ρ.nbr (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)) 0 = H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1) := rfl
  have hnx : H.ρ.nbr (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)) 1 = H.ρ.nbr e.d₀ 0 := L72.nbr_pre e hn1 0
  have hn2 : H.ρ.nbr (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)) 2 = H.ρ.nbr e.d₀ 1 := L72.nbr_pre e hn1 1
  obtain ⟨c1, hX1, hT1, -⟩ := S14.exists_cluster_nine_three_six H (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1))
    (by rw [e0]; omega) (by rw [hn0]; exact h9) (by rw [hnx]; exact h3) (by rw [hn2]; exact h6)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn0] at hX1
  rw [hnx] at hT1
  have hsub := attr27 H h12 hoff e he true hT c2 0 (by norm_num)
    ⟨fun _ => by norm_num, fun h => absurd h (by decide)⟩ (by rw [hfs]; exact hT1) (Or.inl h3)
  have hX : H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1) ∈ e.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : e.φ (e.T.path.get ⟨0, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr e.d₀ (H.ρ.faceLen f - 1)) := by
    rw [L72.phi0_pre e hn1 (by omega)]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart e.d₀ (H.ρ.faceLen f - 1)).symm
  exact S14.in_faceSet_absurd e _ hX _ hin
    (by rw [h9]; exact noLen_of_eq hT 9 0 (by omega) (by decide +kernel) (by decide +kernel))

/-- **W1 at the end of a plain key-27 cluster**: the face after the path is not a 6-face. -/
theorem p27_end_ne6 (H : HK.HKData G) {f : H.ρ.Face} (h12 : 12 ≤ H.ρ.faceLen f)
    (hoff : Pair27Off H (H.ρ.faceLen f)) (p : Cluster H f) (hp : p ∈ PiF H f) (hT : p.T = tdxKeyT 27 false) :
    H.ρ.faceLen (H.ρ.nbr p.d₀ (p.T.path.length - 1)) ≠ 6 := by
  intro h6
  have hl := path_len27 p hT
  have h3 : H.ρ.faceLen (H.ρ.nbr p.d₀ 3) = 3 := by
    rw [row27 p hT 3 (by norm_num), keyT27_rows_false]
    rfl
  rw [show p.T.path.length - 1 = 4 by omega] at h6
  set D := H.ρ.fdart p.d₀ 3 with hD
  have e0 : H.ρ.face D = f := (H.ρ.face_fdart p.d₀ _).trans p.face_d₀
  have hn0 : H.ρ.nbr D 0 = H.ρ.nbr p.d₀ 3 := rfl
  have hn1 : H.ρ.nbr D 1 = H.ρ.nbr p.d₀ 4 := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart p.d₀ 3) 1).symm = H.ρ.face (H.ρ.fdart p.d₀ 4).symm
    rw [S12.fdart_fdart']
  obtain ⟨c1, hT1, hX1⟩ := S14.exists_cluster_three_six H D (by rw [hn0]; exact h3) (by rw [hn1]; exact h6)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn0] at hT1
  rw [hn1] at hX1
  have hsub := attr27 H h12 hoff p hp false hT c2 3 (by norm_num)
    ⟨fun h => absurd h (by decide), fun _ => by norm_num⟩ (by rw [hfs]; exact hT1) (Or.inl h3)
  have hX : H.ρ.nbr p.d₀ 4 ∈ p.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : p.φ (p.T.path.get ⟨4, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr p.d₀ 4) := by
    rw [p.path_eq ⟨4, by omega⟩]
    exact H.ρ.snd_mem_faceVerts (H.ρ.fdart p.d₀ 4).symm
  exact S14.in_faceSet_absurd p _ hX _ hin
    (by rw [h6]; exact noLen_of_eq hT 6 4 (by omega) (by decide +kernel) (by decide +kernel))

/-- **W2 at the end of a plain key-27 cluster**: the face after the path is not a 9-face. -/
theorem p27_end_ne9 (H : HK.HKData G) {f : H.ρ.Face} (h12 : 12 ≤ H.ρ.faceLen f)
    (hoff : Pair27Off H (H.ρ.faceLen f)) (p : Cluster H f) (hp : p ∈ PiF H f) (hT : p.T = tdxKeyT 27 false) :
    H.ρ.faceLen (H.ρ.nbr p.d₀ (p.T.path.length - 1)) ≠ 9 := by
  intro h9
  have hl := path_len27 p hT
  have h3 : H.ρ.faceLen (H.ρ.nbr p.d₀ 3) = 3 := by
    rw [row27 p hT 3 (by norm_num), keyT27_rows_false]
    rfl
  have h6 : H.ρ.faceLen (H.ρ.nbr p.d₀ 2) = 6 := by
    rw [row27 p hT 2 (by norm_num), keyT27_rows_false]
    rfl
  rw [show p.T.path.length - 1 = 4 by omega] at h9
  set D := H.ρ.fdart p.d₀ 2 with hD
  have e0 : H.ρ.face D = f := (H.ρ.face_fdart p.d₀ _).trans p.face_d₀
  have hn0 : H.ρ.nbr D 0 = H.ρ.nbr p.d₀ 2 := rfl
  have hn1 : H.ρ.nbr D 1 = H.ρ.nbr p.d₀ 3 := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart p.d₀ 2) 1).symm = H.ρ.face (H.ρ.fdart p.d₀ 3).symm
    rw [S12.fdart_fdart']
  have hn2 : H.ρ.nbr D 2 = H.ρ.nbr p.d₀ 4 := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart p.d₀ 2) 2).symm = H.ρ.face (H.ρ.fdart p.d₀ 4).symm
    rw [S12.fdart_fdart']
  have hf4 : 4 ≤ H.ρ.faceLen (H.ρ.face D) := by rw [e0]; omega
  obtain ⟨c1, -, hT1, hX1⟩ := S14.exists_cluster_six_three_nine H D hf4
    (by rw [hn0]; exact h6) (by rw [hn1]; exact h3) (by rw [hn2]; exact h9)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn1] at hT1
  rw [hn2] at hX1
  have hsub := attr27 H h12 hoff p hp false hT c2 3 (by norm_num)
    ⟨fun h => absurd h (by decide), fun _ => by norm_num⟩ (by rw [hfs]; exact hT1) (Or.inl h3)
  have hX : H.ρ.nbr p.d₀ 4 ∈ p.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : p.φ (p.T.path.get ⟨4, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr p.d₀ 4) := by
    rw [p.path_eq ⟨4, by omega⟩]
    exact H.ρ.snd_mem_faceVerts (H.ρ.fdart p.d₀ 4).symm
  exact S14.in_faceSet_absurd p _ hX _ hin
    (by rw [h9]; exact noLen_of_eq hT 9 4 (by omega) (by decide +kernel) (by decide +kernel))

/-! ### `Key27End6` -/

/-- **L72's named input `Key27End6`**, PROVED from `Pair27Off` (both halves). -/
theorem p27_key27End6 (H : HK.HKData G) : L72.Key27End6 H := by
  intro d₀ h72 c hc
  have h12 : 12 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hoff : Pair27Off H (H.ρ.faceLen (H.ρ.face d₀)) := Tree.p27_off_all H _
  exact ⟨fun hT => p27_end_ne6 H h12 hoff c hc hT, fun hT => p27_start_ne6 H h12 hoff c hc hT⟩

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_bridge
#print axioms Erdos64.Planar.Top.RP27.attr27
#print axioms Erdos64.Planar.Top.RP27.p27_start_ne9
#print axioms Erdos64.Planar.Top.RP27.p27_end_ne9
#print axioms Erdos64.Planar.Top.RP27.p27_key27End6
