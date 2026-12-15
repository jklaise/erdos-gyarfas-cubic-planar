/-
Erdős Problem 64 for cubic planar graphs: the face fields of the necklace `N_k` (Track N).
-/
module

public import Erdos64.Planar.Necklace.Faces

/-!
# Face fields of the necklace

The exceptional faces `F1 = face (dartOf (dst s t) 0)` and `F2 = face (dartOf (dst s t).symm 0)`,
their lengths `k * faceLen (face dst)` and `k * faceLen (face dst.symm)`, the face cycles
(`tailsDistinct_necklace`), and the sheets of the normal faces (`sheet_face_necklace`).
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

/-- The first exceptional face: the face of the connector `(s, 0) → (t, 1)`. -/
noncomputable def F1 (hst : R.Adj s t) (ρR : RotationSystem R) :
    (rotSys (k := k) s t ρR).Face :=
  (rotSys (k := k) s t ρR).face (dartOf s t (dst s t hst) 0)

/-- The second exceptional face: the face of the connector `(t, 0) → (s, -1)`. -/
noncomputable def F2 (hst : R.Adj s t) (ρR : RotationSystem R) :
    (rotSys (k := k) s t ρR).Face :=
  (rotSys (k := k) s t ρR).face (dartOf s t (dst s t hst).symm 0)

omit [DecidableEq W] [Fintype W] [DecidableRel R.Adj] in
theorem lab_iff_of_not_exc (hst : R.Adj s t) (ρR : RotationSystem R) {δ δ0 : R.Dart}
    {i j : ZMod k} (hδ0 : ρR.face δ0 ∉ excF s t hst ρR) :
    lab s t hst ρR (δ, i) = lab s t hst ρR (δ0, j) ↔ ρR.face δ = ρR.face δ0 ∧ i = j := by
  constructor
  · intro h
    have h1 : ρR.face δ = ρR.face δ0 := congrArg Prod.fst h
    refine ⟨h1, ?_⟩
    have hδ : ρR.face δ ∉ excF s t hst ρR := by rw [h1]; exact hδ0
    have h2 := congrArg Prod.snd h
    simpa [lab, hδ, hδ0] using h2
  · rintro ⟨h1, rfl⟩
    change (ρR.face δ, if ρR.face δ ∈ excF s t hst ρR then 0 else i) =
      (ρR.face δ0, if ρR.face δ0 ∈ excF s t hst ρR then 0 else i)
    rw [h1]

omit [DecidableEq W] [Fintype W] [DecidableRel R.Adj] in
theorem lab_iff_of_exc (hst : R.Adj s t) (ρR : RotationSystem R) {δ δ0 : R.Dart}
    {i j : ZMod k} (hδ0 : ρR.face δ0 ∈ excF s t hst ρR) :
    lab s t hst ρR (δ, i) = lab s t hst ρR (δ0, j) ↔ ρR.face δ = ρR.face δ0 := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    have hδ : ρR.face δ ∈ excF s t hst ρR := by rw [h]; exact hδ0
    simp [lab, hδ0, h]

/-- The darts of the exceptional faces: a dart whose `R`-face is exceptional lies in `F1` or
`F2`. -/
theorem face_mem_F [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) (d : (necklace R s t k).Dart)
    (hd : ρR.face (dartDec s t d).1 ∈ excF s t hst ρR) :
    (rotSys (k := k) s t ρR).face d ∈ ({F1 s t hst ρR, F2 s t hst ρR} : Finset _) := by
  obtain ⟨⟨δ, i⟩, rfl⟩ := (dartEquiv R s t k).surjective d
  have hd' : ρR.face δ ∈ excF s t hst ρR := hd
  simp only [excF, Finset.mem_insert, Finset.mem_singleton] at hd'
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hd' with h | h
  · left
    unfold F1
    rw [face_eq_iff_labN s t hst ρR hbr]
    change labN s t hst ρR (dartOf s t δ i) = labN s t hst ρR (dartOf s t (dst s t hst) 0)
    rw [labN_dartOf, labN_dartOf, lab_iff_of_exc s t hst ρR (by simp [excF])]
    exact h
  · right
    unfold F2
    rw [face_eq_iff_labN s t hst ρR hbr]
    change labN s t hst ρR (dartOf s t δ i) = labN s t hst ρR (dartOf s t (dst s t hst).symm 0)
    rw [labN_dartOf, labN_dartOf, lab_iff_of_exc s t hst ρR (by simp [excF])]
    exact h

/-- The faces of the necklace have distinct tails when the faces of `R` do. -/
theorem tailsDistinct_necklace [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm)
    (hRtd : ∀ f : ρR.Face, ρR.TailsDistinct f) (f : (rotSys (k := k) s t ρR).Face) :
    (rotSys (k := k) s t ρR).TailsDistinct f := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  intro e1 he1 e2 he2 htail
  have he1' : (rotSys (k := k) s t ρR).face e1 = (rotSys (k := k) s t ρR).face d :=
    (rotSys (k := k) s t ρR).mem_darts.1 he1
  have he2' : (rotSys (k := k) s t ρR).face e2 = (rotSys (k := k) s t ρR).face d :=
    (rotSys (k := k) s t ρR).mem_darts.1 he2
  have hl : labN s t hst ρR e1 = labN s t hst ρR e2 :=
    (face_eq_iff_labN s t hst ρR hbr e1 e2).1 (he1'.trans he2'.symm)
  obtain ⟨⟨δ1, i1⟩, rfl⟩ := (dartEquiv R s t k).surjective e1
  obtain ⟨⟨δ2, i2⟩, rfl⟩ := (dartEquiv R s t k).surjective e2
  change labN s t hst ρR (dartOf s t δ1 i1) = labN s t hst ρR (dartOf s t δ2 i2) at hl
  rw [labN_dartOf, labN_dartOf] at hl
  change (dartOf s t δ1 i1).fst = (dartOf s t δ2 i2).fst at htail
  rw [fst_dartOf, fst_dartOf, Prod.mk.injEq] at htail
  have hface : ρR.face δ1 = ρR.face δ2 := congrArg Prod.fst hl
  have hδ : δ1 = δ2 :=
    hRtd (ρR.face δ1) δ1 (ρR.mem_darts.2 rfl) δ2 (ρR.mem_darts.2 hface.symm) htail.1
  subst hδ
  rw [htail.2]

/-- The darts of the face of `dartOf δ0 0` are the darts `dartOf δ i` with `δ` on the face of
`δ0`. -/
theorem faceLen_dartOf_zero [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) (δ0 : R.Dart)
    (hδ0 : ρR.face δ0 ∈ excF s t hst ρR) :
    (rotSys (k := k) s t ρR).faceLen ((rotSys (k := k) s t ρR).face (dartOf s t δ0 0)) =
      k * ρR.faceLen (ρR.face δ0) := by
  have hdarts : (rotSys (k := k) s t ρR).darts
      ((rotSys (k := k) s t ρR).face (dartOf s t δ0 0)) =
      (ρR.darts (ρR.face δ0) ×ˢ (univ : Finset (ZMod k))).image (dartEquiv R s t k) := by
    ext d
    obtain ⟨⟨δ, i⟩, rfl⟩ := (dartEquiv R s t k).surjective d
    rw [(rotSys (k := k) s t ρR).mem_darts, mem_image]
    constructor
    · intro h
      have hl := (face_eq_iff_labN s t hst ρR hbr _ _).1 h
      change labN s t hst ρR (dartOf s t δ i) = labN s t hst ρR (dartOf s t δ0 0) at hl
      rw [labN_dartOf, labN_dartOf, lab_iff_of_exc s t hst ρR hδ0] at hl
      refine ⟨(δ, i), ?_, rfl⟩
      rw [mem_product, ρR.mem_darts]
      exact ⟨hl, mem_univ _⟩
    · rintro ⟨⟨δ', i'⟩, hmem, heq⟩
      rw [mem_product, ρR.mem_darts] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((dartEquiv R s t k).injective heq)
      rw [face_eq_iff_labN s t hst ρR hbr _ _]
      change labN s t hst ρR (dartOf s t δ' i') = labN s t hst ρR (dartOf s t δ0 0)
      rw [labN_dartOf, labN_dartOf, lab_iff_of_exc s t hst ρR hδ0]
      exact hmem.1
  unfold RotationSystem.faceLen
  rw [hdarts, card_image_of_injective _ (dartEquiv R s t k).injective, card_product, card_univ,
    ZMod.card, mul_comm]

/-- The lengths of the exceptional faces are at least `129` when `k ≥ 43`. -/
theorem exc_len_necklace [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hreg : R.IsRegularOfDegree 3)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) (hk : 43 ≤ k)
    (f : (rotSys (k := k) s t ρR).Face) (hf : f ∈ ({F1 s t hst ρR, F2 s t hst ρR} : Finset _)) :
    129 ≤ (rotSys (k := k) s t ρR).faceLen f := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have h3 : 3 ≤ ρR.faceLen (ρR.face (dst s t hst)) := ρR.three_le_faceLen hreg _
  have h3' : 3 ≤ ρR.faceLen (ρR.face (dst s t hst).symm) := ρR.three_le_faceLen hreg _
  rcases hf with rfl | rfl
  · unfold F1
    rw [faceLen_dartOf_zero s t hst ρR hbr (dst s t hst) (by simp [excF])]
    calc 129 ≤ k * 3 := by omega
      _ ≤ k * ρR.faceLen (ρR.face (dst s t hst)) := Nat.mul_le_mul_left _ h3
  · unfold F2
    rw [faceLen_dartOf_zero s t hst ρR hbr (dst s t hst).symm (by simp [excF])]
    calc 129 ≤ k * 3 := by omega
      _ ≤ k * ρR.faceLen (ρR.face (dst s t hst).symm) := Nat.mul_le_mul_left _ h3'

omit [Fintype W] [DecidableRel R.Adj] in
/-- The exceptional faces are at most two. -/
theorem exc_card_necklace (hst : R.Adj s t) (ρR : RotationSystem R) :
    ({F1 s t hst ρR, F2 s t hst ρR} : Finset (rotSys (k := k) s t ρR).Face).card ≤ 2 :=
  Finset.card_le_two

/-- The vertices of a normal face lie in one sheet. -/
theorem sheet_face_necklace [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm)
    (f : (rotSys (k := k) s t ρR).Face) (hf : f ∉ ({F1 s t hst ρR, F2 s t hst ρR} : Finset _))
    (x : W × ZMod k) (hx : x ∈ (rotSys (k := k) s t ρR).faceVerts f)
    (y : W × ZMod k) (hy : y ∈ (rotSys (k := k) s t ρR).faceVerts f) :
    x.2.val = y.2.val := by
  obtain ⟨d0, rfl⟩ := Quotient.exists_rep f
  have hE : ρR.face (dartDec s t d0).1 ∉ excF s t hst ρR := fun h =>
    hf (face_mem_F s t hst ρR hbr d0 h)
  have key : ∀ z ∈ (rotSys (k := k) s t ρR).faceVerts ((rotSys (k := k) s t ρR).face d0),
      z.2 = d0.fst.2 := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    have h1 : (rotSys (k := k) s t ρR).face d = (rotSys (k := k) s t ρR).face d0 :=
      (rotSys (k := k) s t ρR).mem_darts.1 hd
    have h2 := (face_eq_iff_labN s t hst ρR hbr d d0).1 h1
    unfold labN at h2
    exact ((lab_iff_of_not_exc s t hst ρR hE).1 h2).2
  rw [key x hx, key y hy]

end Fin

end Erdos64.Planar.Necklace
