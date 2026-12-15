/-
Erdős Problem 64 for cubic planar graphs: the poles of the necklace lie on both exceptional faces.
-/
module

public import Erdos64.Planar.Necklace.FaceFields

/-!
# The poles lie on both exceptional faces

A pole `(s, j)` or `(t, j)` of the necklace lies on the exceptional faces `F1` and `F2`, and
`F1 ≠ F2`
(`pole_mem_faceVerts`, `F1_ne_F2`). This is the conclusion of the pole property of `HKData`.
-/

-- The linters `unusedDecidableInType` and `unusedFintypeInType` flag the instance binders that
-- the proofs use internally (finite sums over darts and decidable membership). Removing them
-- from the statements would change the statements, so the linters are off in this file.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

@[expose] public section

namespace Erdos64.Planar.Necklace

open SimpleGraph Finset Function Erdos64.Planar

variable {W : Type*} [DecidableEq W] {R : SimpleGraph W} {k : ℕ} (s t : W)

section Fin

variable [Fintype W] [DecidableRel R.Adj]

/-- Two darts over exceptional faces with the same `R`-face lie in one face of the necklace. -/
theorem face_dartOf_eq_of_exc [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) {δ δ0 : R.Dart} (i j : ZMod k)
    (hδ0 : ρR.face δ0 ∈ excF s t hst ρR) (h : ρR.face δ = ρR.face δ0) :
    (rotSys (k := k) s t ρR).face (dartOf s t δ i) =
      (rotSys (k := k) s t ρR).face (dartOf s t δ0 j) := by
  rw [face_eq_iff_labN s t hst ρR hbr, labN_dartOf, labN_dartOf, lab_iff_of_exc s t hst ρR hδ0]
  exact h

/-- The two exceptional faces are different. -/
theorem F1_ne_F2 [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) :
    F1 (k := k) s t hst ρR ≠ F2 (k := k) s t hst ρR := by
  intro h
  unfold F1 F2 at h
  rw [face_eq_iff_labN s t hst ρR hbr, labN_dartOf, labN_dartOf] at h
  exact hbr (congrArg Prod.fst h)

/-- A pole `(s, j)` or `(t, j)` is a vertex of both exceptional faces. -/
theorem pole_mem_faceVerts [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) (z : W × ZMod k)
    (hz : z.1 = s ∨ z.1 = t) :
    z ∈ (rotSys (k := k) s t ρR).faceVerts (F1 s t hst ρR) ∧
      z ∈ (rotSys (k := k) s t ρR).faceVerts (F2 s t hst ρR) := by
  obtain ⟨z1, j⟩ := z
  change z1 = s ∨ z1 = t at hz
  have hE1 : ρR.face (dst s t hst) ∈ excF s t hst ρR := by simp [excF]
  have hE2 : ρR.face (dst s t hst).symm ∈ excF s t hst ρR := by simp [excF]
  rcases hz with h | h
  · rw [h]
    refine ⟨Finset.mem_image.2 ⟨dartOf s t (dst s t hst) j, ?_, ?_⟩,
      Finset.mem_image.2 ⟨dartOf s t (ρR.facePerm (dst s t hst).symm) j, ?_, ?_⟩⟩
    · rw [(rotSys (k := k) s t ρR).mem_darts]
      exact face_dartOf_eq_of_exc s t hst ρR hbr j 0 hE1 rfl
    · rfl
    · rw [(rotSys (k := k) s t ρR).mem_darts]
      exact face_dartOf_eq_of_exc s t hst ρR hbr j 0 hE2 (ρR.face_facePerm _)
    · rw [fst_dartOf, ρR.fst_facePerm]
      rfl
  · rw [h]
    refine ⟨Finset.mem_image.2 ⟨dartOf s t (ρR.facePerm (dst s t hst)) j, ?_, ?_⟩,
      Finset.mem_image.2 ⟨dartOf s t (dst s t hst).symm j, ?_, ?_⟩⟩
    · rw [(rotSys (k := k) s t ρR).mem_darts]
      exact face_dartOf_eq_of_exc s t hst ρR hbr j 0 hE1 (ρR.face_facePerm _)
    · rw [fst_dartOf, ρR.fst_facePerm]
      rfl
    · rw [(rotSys (k := k) s t ρR).mem_darts]
      exact face_dartOf_eq_of_exc s t hst ρR hbr j 0 hE2 rfl
    · rfl

end Fin

end Erdos64.Planar.Necklace
