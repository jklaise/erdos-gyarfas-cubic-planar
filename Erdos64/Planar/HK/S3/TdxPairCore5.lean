/-
Erdős Problem 64 for cubic planar graphs: the hybrid generic core with SUB1, h22 and T4 in the shortened runs
(Track TDX, pilot).
-/
module

public import Erdos64.Planar.HK.S3.TdxPairCore4
public import Erdos64.Planar.HK.S3.TdxWShortXR3

/-!
# The hybrid core with SUB1, h22 and T4

`tdx_pairOK_of_runs5` is `tdx_pairOK_of_runs4` with the side condition `xOK3` in place of `xOK2` for the runs of the
shortened classes: the T4 leaf is also allowed there (`TdxWShortXR3.lean`). The direct cover is `tdxCoverD3`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The list has a run with the orientation `o`, the length `K`, the placement `a`, and `xOK3`. -/
def tdxHasRunS3 (runs : List Run612) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a && xOK3 r.tree

theorem tdxHasRunS3_spec {runs : List Run612} {o K a : ℕ} (h : tdxHasRunS3 runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a ∧ xOK3 r.tree = true := by
  unfold tdxHasRunS3 at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

/-- The W core for one run with SUB1, h22 and T4. -/
theorem tdx_pairW_core3 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (used : ℕ → Bool) (hL : H.ρ.faceLen f = L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (order : List (ℕ × ℕ)) (tree : XCert)
    (hrun : chkTopX (pairOf c1.T c2.T (sig used L) (sig used a) order) tree = true)
    (hx : xOK3 tree = true) (h0 : used 0 = true)
    (hctc : ∀ (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L),
      CtcHypW (realOfW H c1 c2 L a order hL hd hm1 hm2) used) : False := by
  have hm1 : c1.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c2
  have hX := tdx_xLeafTransfersR3_realOfW c1 c2 L a order hL hd hm1 hm2 hPi1 hPi2
    (hkItemsOf H) (used := used) h0 (by omega)
  apply chkTopX_short_soundR3W (realOfW H c1 c2 L a order hL hd hm1 hm2) (hctc hm1 hm2) hX
    (show a < L from haL) tree hx
  show chkTopX (pairOf c1.T c2.T (sig used L) (sig used a) order) tree = true
  exact hrun

/-- The case of one block with a given run, with SUB1, h22 and T4. -/
theorem tdx_pairW_block5 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (k1 k2 o L a e r : ℕ)
    (rr : Run612) (hc1 : c1.T = tdxT1 k1 o) (hc2 : c2.T = tdxT2 k2 o) (hL : H.ρ.faceLen f = L)
    (h4 : 4 ≤ L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hPi1 : c1 ∈ PiF H f)
    (hPi2 : c2 ∈ PiF H f) (hrc1 : tdxRowCovT c1.T = true) (hrc2 : tdxRowCovT c2.T = true)
    (hgap : e + 3 + r ≤ L) (hro : rr.o = o) (hrK : rr.K = e + 3 + r)
    (hra : sig (usedER L e r) a = rr.a)
    (hck : chkTopX (pairOf (tdxT1 k1 rr.o) (tdxT2 k2 rr.o) rr.K rr.a rr.order) rr.tree = true)
    (hx : xOK3 rr.tree = true)
    (hpos1 : ∀ i, i < c1.T.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < c2.T.path.length → usedER L e r ((a + i) % L) = true) : False := by
  have hsL : sig (usedER L e r) L = e + 3 + r := (tdx_sig_usedER hgap).2.2
  refine tdx_pairW_core3 c1 c2 L a (usedER L e r) hL haL hd hPi1 hPi2 rr.order rr.tree ?_ hx
    (usedER_le (Nat.zero_le e)) ?_
  · rw [hsL, hra, hc1, hc2, ← hro, ← hrK]
    exact hck
  · intro hm1 hm2
    exact tdx_pairW_ctcER c1 c2 L a e r hL h4 hd hrc1 hrc2 hpos1 hpos2 rr.order hm1 hm2

/-- The shortened cover with a widening `δ < Dmax - (m1 + m2)` for every class. -/
def tdxCoverS5 (k1 k2 Dmax : ℕ) (runs : List Run612) : Bool :=
  (List.range 4).all fun o =>
    ((List.range (tdxM k1)).all fun a =>
      tdxRigClass k1 k2 o a ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          tdxHasRunS3 runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3) a) &&
    ((List.range (tdxM k2)).all fun r =>
      decide (r = 0) ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          tdxHasRunS3 runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r)
            (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3))

theorem tdxCoverS5_spec1 {k1 k2 Dmax : ℕ} {runs : List Run612} (h : tdxCoverS5 k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (ha : a < tdxM k1) (hnr : tdxRigClass k1 k2 o a = false) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧
      tdxHasRunS3 runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3) a = true := by
  unfold tdxCoverS5 at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1 a (List.mem_range.2 ha)
  rw [hnr, Bool.false_or, List.any_eq_true] at h2
  obtain ⟨δ, hδ, hrun⟩ := h2
  exact ⟨δ, List.mem_range.1 hδ, hrun⟩

theorem tdxCoverS5_spec2 {k1 k2 Dmax : ℕ} {runs : List Run612} (h : tdxCoverS5 k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (r : ℕ) (hr0 : 1 ≤ r) (hr : r < tdxM k2) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧
      tdxHasRunS3 runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r)
        (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3) = true := by
  unfold tdxCoverS5 at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 r (List.mem_range.2 hr)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h2
  rcases h2 with h2 | ⟨δ, hδ, hrun⟩
  · omega
  · exact ⟨δ, hδ, hrun⟩

/-- **The hybrid generic core with SUB1, h22 and T4 in the shortened runs.** -/
theorem tdx_pairOK_of_runs5 (H : HK.HKData G) (Lmin k1 k2 Dmax : ℕ) (runs : List Run612)
    (hok : runs.all (tdxRunChkD k1 k2) = true) (hcovD : tdxCoverD3 k1 k2 Dmax runs = true)
    (hcovS : tdxCoverS5 k1 k2 Dmax runs = true) (hdat : tdxPairData k1 k2 = true)
    (hDm : tdxM k1 + tdxM k2 + 1 ≤ Dmax) (h128 : Dmax ≤ 128) : TdxPairOK H Lmin k1 k2 := by
  intro f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov hd hPi1 hPi2
  by_cases hrig : tdxRigClass k1 k2 o a = true
  · simp only [tdxRigClass, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrig
    obtain ⟨⟨hkk, ho03⟩, ha0⟩ := hrig
    subst hkk
    subst ha0
    have hT : c1.T = c2.T := by rw [hc1, hc2]; exact tdx_diag_T _ o ho03
    rw [tdx_diag_same c1 c2 hT hd]
  · exfalso
    have hnr : tdxRigClass k1 k2 o a = false := by simpa using hrig
    simp only [tdxPairData, Bool.and_eq_true, decide_eq_true_eq] at hdat
    obtain ⟨⟨⟨⟨⟨hr1, hr1m⟩, hr2⟩, hr2m⟩, hm1two⟩, hm2two⟩ := hdat
    have hrc1 : tdxRowCovT c1.T = true := by
      rw [hc1]
      exact tdxRowCov_key (by simp [hr1, hr1m]) _
    have hrc2 : tdxRowCovT c2.T = true := by
      rw [hc2]
      exact tdxRowCov_key (by simp [hr2, hr2m]) _
    rw [tdxT1_len, tdxT2_len] at hov
    have hl1 : c1.T.path.length = tdxM k1 := by rw [hc1, tdxT1_len]
    have hl2 : c2.T.path.length = tdxM k2 := by rw [hc2, tdxT2_len]
    have hm1L : tdxM k1 ≤ L := by rw [← hl1, ← hL]; exact tdx_path_le c1
    have hm2L : tdxM k2 ≤ L := by rw [← hl2, ← hL]; exact tdx_path_le c2
    have h3L : 3 ≤ L := by rw [← hL]; exact H.three_le_faceLen f
    by_cases hsmall : L ≤ Dmax
    · -- the direct case through the original realization
      obtain ⟨rr, hrr, hro, hrK, hra⟩ :=
        tdxCoverD3_spec hcovD o ho L h3L hm1L hm2L hsmall a haL hov hnr
      have hck := List.all_eq_true.1 hok rr hrr
      unfold tdxRunChkD at hck
      rw [hro, hrK, hra] at hck
      have hm1 : c1.T.path.length ≤ L := by omega
      have hm2 : c2.T.path.length ≤ L := by omega
      exact chkTopX_sound_pi2 c1 c2 L a rr.order hL hd hm1 hm2 (by omega) hPi1 hPi2 (hkItemsOf H)
        rr.tree (by rw [hc1, hc2]; exact hck)
    · push_neg at hsmall
      by_cases h1 : a < tdxM k1
      · obtain ⟨he1, he2, he3⟩ := tdxE1_spec (tdxM k1) (tdxM k2) a
        have he3' := he3 h1 (by omega)
        obtain ⟨δ, hδ, hrunS⟩ := tdxCoverS5_spec1 hcovS o ho a h1 hnr
        obtain ⟨rr, hrr, hro, hrK, hra, hx⟩ := tdxHasRunS3_spec hrunS
        have hck := List.all_eq_true.1 hok rr hrr
        unfold tdxRunChkD at hck
        have hgap : tdxE1 (tdxM k1) (tdxM k2) a + δ + 3 + 0 ≤ L := by omega
        exact tdx_pairW_block5 c1 c2 k1 k2 o L a (tdxE1 (tdxM k1) (tdxM k2) a + δ) 0 rr hc1 hc2 hL
          (by omega) haL hd hPi1 hPi2 hrc1 hrc2 hgap hro hrK
          (by rw [hra]; exact (tdx_sig_usedER hgap).1 a (by omega)) hck hx
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            rw [Nat.mod_eq_of_lt (by omega)]
            exact usedER_le (by omega))
      · have h2 : L < a + tdxM k2 := by omega
        obtain ⟨he1, he2, he3⟩ := tdxE2_spec (tdxM k1) (tdxM k2) (L - a)
        have he3' := he3 (by omega) (by omega)
        obtain ⟨δ, hδ, hrunS⟩ := tdxCoverS5_spec2 hcovS o ho (L - a) (by omega) (by omega)
        obtain ⟨rr, hrr, hro, hrK, hra, hx⟩ := tdxHasRunS3_spec hrunS
        have hck := List.all_eq_true.1 hok rr hrr
        unfold tdxRunChkD at hck
        have hgap : tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ + 3 + (L - a) ≤ L := by omega
        have hsa : sig (usedER L (tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ) (L - a)) a =
            tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ + 3 := by
          have := (tdx_sig_usedER hgap).2.1
          rw [show L - (L - a) = a by omega] at this
          exact this
        exact tdx_pairW_block5 c1 c2 k1 k2 o L a (tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ) (L - a) rr
          hc1 hc2 hL (by omega) haL hd hPi1 hPi2 hrc1 hrc2 hgap hro hrK (by rw [hsa, hra]) hck hx
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            by_cases hai : a + i < L
            · rw [Nat.mod_eq_of_lt hai]
              exact usedER_ge (by omega)
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              exact usedER_le (by omega))

#print axioms tdx_pairOK_of_runs5

end Erdos64.Planar.HK.S3.Tree
