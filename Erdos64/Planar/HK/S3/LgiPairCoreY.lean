/-
Erdős Problem 64 for cubic planar graphs: the generic pair core with `YCert` runs (the DL leaf) (Track LGI).
-/
module

public import Erdos64.Planar.HK.S3.LgiYSound

/-!
# The generic core with `YCert` runs

`lgi_pairOK_of_runsY` is `tdx_pairOK_of_runs5` (TdxPairCore5.lean) with `YRun` records (`YCert` trees) in place of
`Run612` records. The direct runs (`L ≤ Dmax`) are checked by `chkTopY_sound_pi2` on the original realization. The
runs of the shortened classes must pass `yOK` (`xOK3` on every `XCert` subtree) and are checked by
`chkTopY_short_soundW` on the W path. The covers `lgiCoverDY` and `lgiCoverSY` are `tdxCoverD3` and `tdxCoverS5`
over `YRun` lists.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The list has a run with the orientation `o`, the length `K` and the placement `a`. -/
def lgiHasRunY (runs : List YRun) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a

theorem lgiHasRunY_spec {runs : List YRun} {o K a : ℕ} (h : lgiHasRunY runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  unfold lgiHasRunY at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1, hp.1.2, hp.2⟩

/-- The list has a run with the orientation `o`, the length `K`, the placement `a`, and `yOK`. -/
def lgiHasRunSY (runs : List YRun) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a && yOK r.tree

theorem lgiHasRunSY_spec {runs : List YRun} {o K a : ℕ} (h : lgiHasRunSY runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a ∧ yOK r.tree = true := by
  unfold lgiHasRunSY at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

/-- The direct cover up to `Dmax`. -/
def lgiCoverDY (k1 k2 Dmax : ℕ) (runs : List YRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range (Dmax + 1)).all fun K =>
      decide (K < 3) || decide (K < tdxM k1) || decide (K < tdxM k2) ||
        (List.range K).all fun a' =>
          (decide (tdxM k1 ≤ a') && decide (a' + tdxM k2 ≤ K)) || tdxRigClass k1 k2 o a' ||
            lgiHasRunY runs o K a'

theorem lgiCoverDY_spec {k1 k2 Dmax : ℕ} {runs : List YRun} (h : lgiCoverDY k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (K : ℕ) (h3 : 3 ≤ K) (hK1a : tdxM k1 ≤ K) (hK1b : tdxM k2 ≤ K)
    (hK2 : K ≤ Dmax) (a : ℕ) (haK : a < K) (hov : a < tdxM k1 ∨ K < a + tdxM k2)
    (hnr : tdxRigClass k1 k2 o a = false) : ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  apply lgiHasRunY_spec
  unfold lgiCoverDY at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 K (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · omega
  · omega
  · omega
  · have h3' := List.all_eq_true.1 h2 a (List.mem_range.2 haK)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3'
    rcases h3' with (⟨h3a, h3b⟩ | h3') | h3'
    · omega
    · rw [hnr] at h3'
      exact absurd h3' (by decide)
    · exact h3'

/-- The W core for one run with a `YCert` tree. -/
theorem lgi_pairW_coreY {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (used : ℕ → Bool) (hL : H.ρ.faceLen f = L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (order : List (ℕ × ℕ)) (tree : YCert)
    (hrun : chkTopY (pairOf c1.T c2.T (sig used L) (sig used a) order) tree = true)
    (hx : yOK tree = true) (h0 : used 0 = true)
    (hctc : ∀ (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L),
      CtcHypW (realOfW H c1 c2 L a order hL hd hm1 hm2) used) : False := by
  have hm1 : c1.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c2
  have hX := tdx_xLeafTransfersR3_realOfW c1 c2 L a order hL hd hm1 hm2 hPi1 hPi2
    (hkItemsOf H) (used := used) h0 (by omega)
  apply chkTopY_short_soundW (realOfW H c1 c2 L a order hL hd hm1 hm2) (hctc hm1 hm2) hX
    (show a < L from haL) tree hx
  show chkTopY (pairOf c1.T c2.T (sig used L) (sig used a) order) tree = true
  exact hrun

/-- The case of one block with a given `YCert` run. -/
theorem lgi_pairW_blockY {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (k1 k2 o L a e r : ℕ)
    (rr : YRun) (hc1 : c1.T = tdxT1 k1 o) (hc2 : c2.T = tdxT2 k2 o) (hL : H.ρ.faceLen f = L)
    (h4 : 4 ≤ L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hPi1 : c1 ∈ PiF H f)
    (hPi2 : c2 ∈ PiF H f) (hrc1 : tdxRowCovT c1.T = true) (hrc2 : tdxRowCovT c2.T = true)
    (hgap : e + 3 + r ≤ L) (hro : rr.o = o) (hrK : rr.K = e + 3 + r)
    (hra : sig (usedER L e r) a = rr.a)
    (hck : chkTopY (pairOf (tdxT1 k1 rr.o) (tdxT2 k2 rr.o) rr.K rr.a rr.order) rr.tree = true)
    (hx : yOK rr.tree = true)
    (hpos1 : ∀ i, i < c1.T.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < c2.T.path.length → usedER L e r ((a + i) % L) = true) : False := by
  have hsL : sig (usedER L e r) L = e + 3 + r := (tdx_sig_usedER hgap).2.2
  refine lgi_pairW_coreY c1 c2 L a (usedER L e r) hL haL hd hPi1 hPi2 rr.order rr.tree ?_ hx
    (usedER_le (Nat.zero_le e)) ?_
  · rw [hsL, hra, hc1, hc2, ← hro, ← hrK]
    exact hck
  · intro hm1 hm2
    exact tdx_pairW_ctcER c1 c2 L a e r hL h4 hd hrc1 hrc2 hpos1 hpos2 rr.order hm1 hm2

/-- The shortened cover with a widening `δ < Dmax - (m1 + m2)` for every class. -/
def lgiCoverSY (k1 k2 Dmax : ℕ) (runs : List YRun) : Bool :=
  (List.range 4).all fun o =>
    ((List.range (tdxM k1)).all fun a =>
      tdxRigClass k1 k2 o a ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          lgiHasRunSY runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3) a) &&
    ((List.range (tdxM k2)).all fun r =>
      decide (r = 0) ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          lgiHasRunSY runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r)
            (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3))

theorem lgiCoverSY_spec1 {k1 k2 Dmax : ℕ} {runs : List YRun} (h : lgiCoverSY k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (ha : a < tdxM k1) (hnr : tdxRigClass k1 k2 o a = false) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧
      lgiHasRunSY runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3) a = true := by
  unfold lgiCoverSY at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1 a (List.mem_range.2 ha)
  rw [hnr, Bool.false_or, List.any_eq_true] at h2
  obtain ⟨δ, hδ, hrun⟩ := h2
  exact ⟨δ, List.mem_range.1 hδ, hrun⟩

theorem lgiCoverSY_spec2 {k1 k2 Dmax : ℕ} {runs : List YRun} (h : lgiCoverSY k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (r : ℕ) (hr0 : 1 ≤ r) (hr : r < tdxM k2) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧
      lgiHasRunSY runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r)
        (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3) = true := by
  unfold lgiCoverSY at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 r (List.mem_range.2 hr)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h2
  rcases h2 with h2 | ⟨δ, hδ, hrun⟩
  · omega
  · exact ⟨δ, hδ, hrun⟩

/-- **The generic core with `YCert` runs (the DL leaf).** -/
theorem lgi_pairOK_of_runsY (H : HK.HKData G) (Lmin k1 k2 Dmax : ℕ) (runs : List YRun)
    (hok : runs.all (lgiRunChkY k1 k2) = true) (hcovD : lgiCoverDY k1 k2 Dmax runs = true)
    (hcovS : lgiCoverSY k1 k2 Dmax runs = true) (hdat : tdxPairData k1 k2 = true)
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
        lgiCoverDY_spec hcovD o ho L h3L hm1L hm2L hsmall a haL hov hnr
      have hck := List.all_eq_true.1 hok rr hrr
      unfold lgiRunChkY at hck
      rw [hro, hrK, hra] at hck
      have hm1 : c1.T.path.length ≤ L := by omega
      have hm2 : c2.T.path.length ≤ L := by omega
      exact chkTopY_sound_pi2 c1 c2 L a rr.order hL hd hm1 hm2 (by omega) hPi1 hPi2 (hkItemsOf H)
        rr.tree (by rw [hc1, hc2]; exact hck)
    · push_neg at hsmall
      by_cases h1 : a < tdxM k1
      · obtain ⟨he1, he2, he3⟩ := tdxE1_spec (tdxM k1) (tdxM k2) a
        have he3' := he3 h1 (by omega)
        obtain ⟨δ, hδ, hrunS⟩ := lgiCoverSY_spec1 hcovS o ho a h1 hnr
        obtain ⟨rr, hrr, hro, hrK, hra, hx⟩ := lgiHasRunSY_spec hrunS
        have hck := List.all_eq_true.1 hok rr hrr
        unfold lgiRunChkY at hck
        have hgap : tdxE1 (tdxM k1) (tdxM k2) a + δ + 3 + 0 ≤ L := by omega
        exact lgi_pairW_blockY c1 c2 k1 k2 o L a (tdxE1 (tdxM k1) (tdxM k2) a + δ) 0 rr hc1 hc2 hL
          (by omega) haL hd hPi1 hPi2 hrc1 hrc2 hgap hro hrK
          (by rw [hra]; exact (tdx_sig_usedER hgap).1 a (by omega)) hck hx
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            rw [Nat.mod_eq_of_lt (by omega)]
            exact usedER_le (by omega))
      · have h2 : L < a + tdxM k2 := by omega
        obtain ⟨he1, he2, he3⟩ := tdxE2_spec (tdxM k1) (tdxM k2) (L - a)
        have he3' := he3 (by omega) (by omega)
        obtain ⟨δ, hδ, hrunS⟩ := lgiCoverSY_spec2 hcovS o ho (L - a) (by omega) (by omega)
        obtain ⟨rr, hrr, hro, hrK, hra, hx⟩ := lgiHasRunSY_spec hrunS
        have hck := List.all_eq_true.1 hok rr hrr
        unfold lgiRunChkY at hck
        have hgap : tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ + 3 + (L - a) ≤ L := by omega
        have hsa : sig (usedER L (tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ) (L - a)) a =
            tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ + 3 := by
          have := (tdx_sig_usedER hgap).2.1
          rw [show L - (L - a) = a by omega] at this
          exact this
        exact lgi_pairW_blockY c1 c2 k1 k2 o L a (tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ) (L - a) rr
          hc1 hc2 hL (by omega) haL hd hPi1 hPi2 hrc1 hrc2 hgap hro hrK (by rw [hsa, hra]) hck hx
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            by_cases hai : a + i < L
            · rw [Nat.mod_eq_of_lt hai]
              exact usedER_ge (by omega)
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              exact usedER_le (by omega))

#print axioms lgi_pairOK_of_runsY

end Erdos64.Planar.HK.S3.Tree
