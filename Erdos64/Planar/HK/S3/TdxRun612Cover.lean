/-
Erdős Problem 64 for cubic planar graphs: every overlapping (6,12) placement at the lengths 5 to 10 has a run
(Track TDX, Tier A).
-/
module

public import Erdos64.Planar.HK.S3.TdxRun612S

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3

/-- The run list has a run with the orientation `o`, the length `K` and the placement `a`. -/
def tdxHas612 (o K a : ℕ) : Bool := tdxRuns612.any (fun r => r.o == o && r.K == K && r.a == a)

/-- The cover check: every orientation `o < 4`, every length `5 ≤ K ≤ 10` and every overlapping placement `a < K`
(not `5 ≤ a < K - 3`) has a run. -/
def tdxCover612 : Bool :=
  (List.range 4).all (fun o => (List.range 11).all (fun K => (List.range K).all (fun a =>
    decide (K < 5) || (decide (5 ≤ a) && decide (a + 3 < K)) || tdxHas612 o K a)))

theorem tdxCover612_true : tdxCover612 = true := by decide +kernel

theorem tdxHas612_spec {o K a : ℕ} (h : tdxHas612 o K a = true) :
    ∃ r ∈ tdxRuns612, r.o = o ∧ r.K = K ∧ r.a = a := by
  unfold tdxHas612 at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1, hp.1.2, hp.2⟩

/-- Every overlapping placement at the lengths 5 to 10 has a run. -/
theorem tdxRuns612_cover (o : ℕ) (ho : o < 4) (K : ℕ) (hK : K < 11) (h5 : 5 ≤ K) (a : ℕ) (haK : a < K)
    (ha : a < 5 ∨ K - 3 ≤ a) : ∃ r ∈ tdxRuns612, r.o = o ∧ r.K = K ∧ r.a = a := by
  apply tdxHas612_spec
  have h := tdxCover612_true
  unfold tdxCover612 at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 K (List.mem_range.2 hK)
  have h3 := List.all_eq_true.1 h2 a (List.mem_range.2 haK)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  rcases h3 with (h3 | ⟨h3a, h3b⟩) | h3
  · omega
  · omega
  · exact h3

#print axioms tdxRuns612_cover

end Erdos64.Planar.HK.S3.Tree
