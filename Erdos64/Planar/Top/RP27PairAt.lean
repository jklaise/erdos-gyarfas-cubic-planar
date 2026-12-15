/-
Erdős Problem 64 for cubic planar graphs: the pair (27,27) at one face length from `Pair27Off` and exact runs of the
two survivor classes (agent RP27).
-/
module

public import Erdos64.Planar.HK.S3.RP27Core
public import Erdos64.Planar.Top.R3TdxAt

/-!
# (27,27) at one face length

`Pair27Off H n` (`HK/S3/RP27Core.lean`) covers every overlapping placement of two key-27 clusters except the two
survivor classes `(o = 2, a = 2)` and `(o = 1, a = n - 2)`. At a length `n ≤ 128` these two classes are refuted by
exact `RCert` runs (checked with `ac = false`, as in `R3P.r_pairAt_of_runs`). Together they give the full pair
statement `TdxPairAt H n 27 27`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The run list has a run for each of the two survivor classes at the length `n`. -/
def p27SurvCov (n : ℕ) (runs : List R3P.ORun) : Bool :=
  runs.any (fun r => r.o == 2 && r.K == n && r.a == 2) && runs.any (fun r => r.o == 1 && r.K == n && r.a == n - 2)

theorem p27SurvCov_spec {n : ℕ} {runs : List R3P.ORun} (h : p27SurvCov n runs = true) (o a : ℕ)
    (hs : p27Surv o a n) : ∃ r ∈ runs, r.o = o ∧ r.K = n ∧ r.a = a := by
  unfold p27SurvCov at h
  rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at h
  obtain ⟨⟨r1, hr1, h1⟩, ⟨r2, hr2, h2⟩⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, hsa⟩
  · exact ⟨r1, hr1, h1.1.1, h1.1.2, h1.2⟩
  · exact ⟨r2, hr2, h2.1.1, h2.1.2, by omega⟩

/-- **(27,27) at one length** from `Pair27Off` and exact runs of the survivor classes. -/
theorem p27_pairAt_of_off (H : HK.HKData G) (n : ℕ) (hoff : Pair27Off H n) (runs : List R3P.ORun)
    (hok : runs.all (R3P.oRunChk 27 27) = true) (hsv : p27SurvCov n runs = true) (h128 : n ≤ 128) :
    TdxPairAt H n 27 27 := by
  intro f c1 c2 o a ho hc1 hc2 hL haL hov hd hPi1 hPi2
  by_cases hs : p27Surv o a n
  · exfalso
    obtain ⟨rr, hrr, hro, hrK, hra⟩ := p27SurvCov_spec hsv o a hs
    have hck := List.all_eq_true.1 hok rr hrr
    unfold R3P.oRunChk at hck
    rw [hro, hrK, hra] at hck
    have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
    have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
    exact chkTopR_false_pi2 c1 c2 n a rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc rr.tree
      (by rw [hc1, hc2]; exact hck)
  · exact hoff f c1 c2 o n a ho hc1 hc2 hL le_rfl haL hov hs hd hPi1 hPi2

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_pairAt_of_off
