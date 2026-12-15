/-
Erdős Problem 64 for cubic planar graphs: soundness of T4, layer one (Track S3T, item 2).

The soundness of a T4 witness goes through `mkCluster`. Its internal darts are shifts of the darts of the
configuration faces. This file proves the two obligations on such darts that depend only on the
realization: the shifted dart lies on a face different from `f` (`hne`), and its face has the length of
the cluster face (`hlen`). The check `t4Check` of `TreeT4` is not used here. Linking the check to the
lengths of the realized faces is layer two.
-/
module

public import Erdos64.Planar.HK.S3.TreeSound
public import Erdos64.Planar.HK.S3.TreeBitsEq

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cluster face of the configuration, at index `ci` of `clusterFaces`, has the realized dart
`Dr (ci + 1)`. Any shift of that dart lies on the same face, which is not `f`. -/
theorem t4_shift_face_ne {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {ci side : ℕ} {cyc : List ℕ} (hcf : (clusterFaces P)[ci]? = some (side, cyc)) (hs : side ≠ 0)
    (r : ℕ) : H.ρ.face (H.ρ.fdart (Rl.Dr (ci + 1)) r) ≠ f := by
  rw [H.ρ.face_fdart]
  have hfl : (faceList P)[ci + 1]? = some (side, cyc) := by
    rw [faceList_getElem?_succ]
    exact hcf
  exact Rl.hdistF (ci + 1) side cyc hfl hs

/-- The shifted dart of a cluster face has the length of that face. -/
theorem t4_shift_face_len {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {ci side : ℕ} {cyc : List ℕ} (hcf : (clusterFaces P)[ci]? = some (side, cyc))
    (r : ℕ) : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (Rl.Dr (ci + 1)) r)) = cyc.length := by
  rw [H.ρ.face_fdart]
  have hfl : (faceList P)[ci + 1]? = some (side, cyc) := by
    rw [faceList_getElem?_succ]
    exact hcf
  exact Rl.hlen (ci + 1) side cyc hfl

end Erdos64.Planar.HK.S3.Tree
