/-
Erdős Problem 64 for cubic planar graphs: the CTC core at one face length (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.HK.S3.CtcCore
public import Erdos64.Planar.Top.BrgBridge

/-!
# The CTC core at one face length

`ctc_pairOK_of_runs` (`HK/S3/CtcCore.lean`) gives `TdxPairOK H Lmin k1 k2` for all lengths from direct runs (lengths
up to `Dmax`) and shortened runs (larger lengths). For a pair that is false at some length (for example `(27,27)` at
`17`), only a per-length statement can hold. `ctc_pairAt_of_runs` is the direct branch of `ctc_pairOK_of_runs` for
one length `n`: a run list that passes `ctcRunChk` and covers every overlapping class at `n` (`ctcCoverAt`) gives
`TdxPairAt H n k1 k2`. The proof is a copy of that branch.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The direct cover at the single length `n`. -/
def ctcCoverAt (k1 k2 n : ℕ) (runs : List CRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range n).all fun a' =>
      (decide (tdxM k1 ≤ a') && decide (a' + tdxM k2 ≤ n)) || ctcRigClass k1 k2 o a' ||
        ctcHasRun runs o n a'

theorem ctcCoverAt_spec {k1 k2 n : ℕ} {runs : List CRun} (h : ctcCoverAt k1 k2 n runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (haK : a < n) (hov : a < tdxM k1 ∨ n < a + tdxM k2)
    (hnr : ctcRigClass k1 k2 o a = false) : ∃ r ∈ runs, r.o = o ∧ r.K = n ∧ r.a = a := by
  apply ctcHasRun_spec
  unfold ctcCoverAt at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h3' := List.all_eq_true.1 h1 a (List.mem_range.2 haK)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3'
  rcases h3' with (⟨h3a, h3b⟩ | h3') | h3'
  · omega
  · rw [hnr] at h3'
    exact absurd h3' (by decide)
  · exact h3'

/-- **The CTC core at one length**: the direct branch of `ctc_pairOK_of_runs` for the length `n`. -/
theorem ctc_pairAt_of_runs (H : HK.HKData G) (n k1 k2 : ℕ) (runs : List CRun)
    (hok : runs.all (ctcRunChk k1 k2) = true) (hcov : ctcCoverAt k1 k2 n runs = true)
    (hdat : ctcPairData k1 k2 = true) (h128 : n ≤ 128) : TdxPairAt H n k1 k2 := by
  intro f c1 c2 o a ho hc1 hc2 hL haL hov hd hPi1 hPi2
  simp only [ctcPairData, Bool.and_eq_true, decide_eq_true_eq] at hdat
  obtain ⟨⟨⟨⟨⟨hk1, hk1'⟩, hk2⟩, hk2'⟩, hm1two⟩, hm2two⟩ := hdat
  by_cases hrig : ctcRigClass k1 k2 o a = true
  · simp only [ctcRigClass, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrig
    obtain ⟨⟨hkk, ha0⟩, hcase⟩ := hrig
    subst hkk
    subst ha0
    have hd0 : c1.d₀ = c2.d₀ := by rw [hd]; rfl
    rcases hcase with ho03 | ⟨ho12, hmir⟩
    · have hT : c1.T = c2.T := by rw [hc1, hc2]; exact tdx_diag_T _ o ho03
      rw [tdx_diag_same c1 c2 hT hd]
    · rcases ho12 with rfl | rfl
      · exact ctc_mirror_key _ hmir c1 c2 hc1 hc2 hd0
      · exact (ctc_mirror_key _ hmir c2 c1 hc2 hc1 hd0.symm).symm
  · exfalso
    have hnr : ctcRigClass k1 k2 o a = false := by simpa using hrig
    rw [tdxT1_len, tdxT2_len] at hov
    have hl1 : c1.T.path.length = tdxM k1 := by rw [hc1, tdxT1_len]
    have hl2 : c2.T.path.length = tdxM k2 := by rw [hc2, tdxT2_len]
    have hm1L : tdxM k1 ≤ n := by rw [← hl1, ← hL]; exact tdx_path_le c1
    have hm2L : tdxM k2 ≤ n := by rw [← hl2, ← hL]; exact tdx_path_le c2
    have h3L : 3 ≤ n := by rw [← hL]; exact H.three_le_faceLen f
    obtain ⟨rr, hrr, hro, hrK, hra⟩ := ctcCoverAt_spec hcov o ho a haL hov hnr
    have hck := List.all_eq_true.1 hok rr hrr
    unfold ctcRunChk at hck
    rw [hro, hrK, hra] at hck
    have hm1 : c1.T.path.length ≤ n := by omega
    have hm2 : c2.T.path.length ≤ n := by omega
    exact chkTopC_sound_pi2 c1 c2 n a rr.order hL hd hm1 hm2 (by omega) hPi1 hPi2 (hkItemsOf H)
      rr.nc rr.tree (by rw [hc1, hc2]; exact hck)

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.ctc_pairAt_of_runs
