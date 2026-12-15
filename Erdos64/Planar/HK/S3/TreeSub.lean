module

public import Erdos64.Planar.HK.S3.ConstructCluster

/-!
Erdos64 for cubic planar graphs: the SUB leaf (Track S3, round 11).

A cluster of `PiF` has no strictly larger face set (`not_ssubset_of_mem_piF`). So if `c ∈ PiF H f` and the face set
of `c` is contained in the face set of another cluster `c'` of the same face, with some face of `c'` outside it, then
`False`. The hypotheses are taken on the clusters. The label-level SUB check (edge-set equality of the faces of the
two sides) is a separate bridge, not part of this file.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- SUB leaf, abstract form. -/
theorem sub_sound {H : HK.HKData G} {f : H.ρ.Face} {c c' : Cluster H f}
    (hc : c ∈ PiF H f) (h2 : c.faceSet ⊆ c'.faceSet) (h3 : ∃ x ∈ c'.faceSet, x ∉ c.faceSet) : False := by
  obtain ⟨x, hx, hxn⟩ := h3
  refine not_ssubset_of_mem_piF hc (Finset.ssubset_iff_subset_ne.2 ⟨h2, ?_⟩)
  intro h
  exact hxn (by rw [h]; exact hx)

#print axioms sub_sound

end Erdos64.Planar.HK.S3
