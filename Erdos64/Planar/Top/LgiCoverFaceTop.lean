/-
Erdős Problem 64 for cubic planar graphs: the named input `CnsCoverFace` (M-1, [HK] 5.3(1)) of `CnsLarge.lean` is
proved (Track LGI).
-/
module

public import Erdos64.Planar.Top.CnsLarge
public import Erdos64.Planar.HK.S3.LgiClusterFive

/-!
# [HK] 5.3(1), face form

`lgi_cnsCoverFace`: `CnsCoverFace H n0` holds for every `n0`. Let `d` be a dart of `f` such that the face `g` across
`d` sends a direct amount to `f` (`dir H d.symm ≠ 0`). Then `g` has length `3` or `5` (`dir_sender`). The single face
`g` is a cluster of `f` of the type `(3)` (`exists_cluster_three`) or `(5)` (`lgi_exists_cluster_five`), and every
cluster lies under a cluster of `Π_f` (`exists_mem_piF`). So `g` is in the face set of a cluster of `Π_f`.
-/

@[expose] public section

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input M-1 ([HK] 5.3(1), face form) is PROVED**, for every lower bound `n0`. -/
theorem lgi_cnsCoverFace (H : HK.HKData G) (n0 : ℕ) : CnsCoverFace H n0 := by
  intro d₀ _ d hd hdir
  have hnbr : H.ρ.nbr d 0 = H.ρ.face d.symm := by
    unfold RotationSystem.nbr
    rw [H.ρ.fdart_zero]
  have h35 : H.ρ.faceLen (H.ρ.face d.symm) = 3 ∨ H.ρ.faceLen (H.ρ.face d.symm) = 5 := by
    by_contra hc
    rw [not_or] at hc
    exact hdir (dir_sender H d.symm hc.1 hc.2)
  obtain ⟨c, hc⟩ : ∃ c : Cluster H (H.ρ.face d), H.ρ.face d.symm ∈ c.faceSet := by
    rcases h35 with h3 | h5
    · obtain ⟨c, -, hfs⟩ := exists_cluster_three H d (by rw [hnbr]; exact h3)
      refine ⟨c, ?_⟩
      rw [hfs, hnbr]
      exact Finset.mem_singleton_self _
    · obtain ⟨c, -, -, hfs⟩ := lgi_exists_cluster_five H d (by rw [hnbr]; exact h5)
      refine ⟨c, ?_⟩
      rw [hfs, hnbr]
      exact Finset.mem_singleton_self _
  obtain ⟨c', hc', hsub⟩ := exists_mem_piF H (H.ρ.face d) c
  rw [← hd]
  exact ⟨c', hc', hsub hc⟩

#print axioms lgi_cnsCoverFace

end Erdos64.Planar.Top
