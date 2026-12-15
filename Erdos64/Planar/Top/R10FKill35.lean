/-
Erdős Problem 64 for cubic planar graphs: no S5 together with an S636 on a face of length 10 (agent R10F,
2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FFP35Runs
public import Erdos64.Planar.Top.R10FFPair10

/-!
# The (3,5) kill at length 10

`fp35_kill : R3KillAt H 10 3 5`: an S5 (key `3`) and an S636 (key `5`) of `Π_f` are never placed P-disjointly on a
face of length `10` (runs of `R10FFP35Runs.lean`, checked with `ac = false`). `noS5S636_10`: in a path-disjoint family
of `Π_f` on a `10`-face, a member of key `3` and a member of key `5` do not both occur. No named input.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem fp35_cov : killCoverAt 3 5 10 fp35Runs = true := by decide +kernel

/-- No S5 (key `3`) and S636 (key `5`) at a P-disjoint placement on a `10`-face. -/
theorem fp35_kill (H : HK.HKData G) : R3KillAt H 10 3 5 :=
  r3KillAt_of_runs H 10 3 5 fp35Runs fp35Runs_ok fp35_cov (by norm_num)

/-- **No S5 with an S636** in a path-disjoint family of `Π_f` on a `10`-face. -/
theorem noS5S636_10 (H : HK.HKData G) (d₀ : G.Dart) (hd : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ R) (h3 : keyOf c = 3)
    (c' : Cluster H (H.ρ.face d₀)) (hc' : c' ∈ R) : keyOf c' ≠ 5 := by
  intro h5
  refine kill_pair H d₀ 10 hd R hR hdisj c hc c' hc' (by rw [h3, h5]; decide) ?_
  rw [h3, h5]
  exact fp35_kill H

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.fp35_kill
#print axioms Erdos64.Planar.Top.R10F.noS5S636_10
