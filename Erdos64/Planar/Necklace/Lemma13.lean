/-
Erdős Problem 64 for cubic planar graphs: Lemma 1.3 of Heckman–Krakovski for the necklace `N_k`
(Track N). The faces of the necklace are described by their `R`-faces and sheets (`Faces.lean`,
`FaceFields.lean`). Lemma 1.3 for `R` (Track M, `Consequences.lean`) gives the common edge.
-/
module

public import Erdos64.Planar.Necklace.FaceFields
public import Erdos64.Planar.Map.Consequences

/-!
# Lemma 1.3 for the necklace

Let `R` be cubic, `3`-edge-connected and planar, with the rotation system `ρR`, and let `s t` be an
edge of `R`. Let `f ≠ g` be faces of the necklace `N_k = necklace R s t k`, at least one of them
not exceptional (not `F1` or `F2`). If `x ≠ y` lie on both `f` and `g`, then `x` and `y` are
adjacent in `N_k`, and the edge `s(x, y)` lies on both faces (`lemma13_necklace`).

The proof transports the statement to `R`:

* Vertices (`mem_faceVerts_necklace`): a vertex `(a, i)` of a face of `N_k` has `a` on the
  `R`-face of the face, and if that `R`-face is normal, `i` is the sheet of the face.
* Darts (`face_dartOf_eq_iff`, `dartOf_mem_darts_iff`): `dartOf δ i` lies on the face of
  `dartOf δ0 j0` iff the `R`-faces agree and, for a normal face, the sheets agree.
* Twists (`dtwist_eq_zero_of_edge_eq`): an edge `s(a, b)` of a normal face of `R` has twist `0`,
  and so does every dart with this edge. Then the edges of `N_k` in the sheet `i` are the edges
  `s((a, i), (b, i))` (`edge_dartOf_of_dtwist_eq_zero`, `sym2_of_edge_eq`).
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

/-! ### Darts of `R` and their twists -/

/-- If the twist of the dart `δ` of `R` is `0`, so is the twist of every dart `δ'` with the same
edge. -/
theorem dtwist_eq_zero_of_edge_eq {δ δ' : R.Dart} (h : dtwist s t k δ = 0)
    (he : δ'.edge = δ.edge) : dtwist s t k δ' = 0 := by
  have he' : s(δ'.fst, δ'.snd) = s(δ.fst, δ.snd) := he
  have h' : twist s t k δ.fst δ.snd = 0 := h
  change twist s t k δ'.fst δ'.snd = 0
  rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact h'
  · rw [h1, h2, twist_antisymm (s := s) (t := t) (k := k) δ.adj, neg_eq_zero]
    exact h'

/-- The edge of the dart `dartOf δ i` when the twist of `δ` is `0`: it joins `(δ.fst, i)` and
`(δ.snd, i)`. -/
theorem edge_dartOf_of_dtwist_eq_zero (δ : R.Dart) (i : ZMod k) (h : dtwist s t k δ = 0) :
    (dartOf s t δ i).edge = s((δ.fst, i), (δ.snd, i)) := by
  have h' : twist s t k δ.fst δ.snd = 0 := h
  change s((δ.fst, i), (δ.snd, i + twist s t k δ.fst δ.snd)) = s((δ.fst, i), (δ.snd, i))
  rw [h', add_zero]

omit [DecidableEq W] in
/-- The edge `s(a, b)` of `R` lifted to the sheet `i`. -/
theorem sym2_of_edge_eq (δ : R.Dart) (i : ZMod k) {a b : W} (he : δ.edge = s(a, b)) :
    s((δ.fst, i), (δ.snd, i)) = s((a, i), (b, i)) := by
  have he' : s(δ.fst, δ.snd) = s(a, b) := he
  rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]

/-! ### Faces of the necklace -/

/-- The dart `dartOf δ i` lies on the face of `dartOf δ0 j0` iff the `R`-faces of `δ` and `δ0`
agree and, if this face is normal, the sheets agree. -/
theorem face_dartOf_eq_iff [NeZero k] [Fintype W] [DecidableRel R.Adj] (hst : R.Adj s t)
    (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) (δ δ0 : R.Dart) (i j0 : ZMod k) :
    (rotSys (k := k) s t ρR).face (dartOf s t δ i) =
        (rotSys (k := k) s t ρR).face (dartOf s t δ0 j0) ↔
      ρR.face δ = ρR.face δ0 ∧ (ρR.face δ0 ∈ excF s t hst ρR ∨ i = j0) := by
  rw [face_eq_iff_labN s t hst ρR hbr, labN_dartOf, labN_dartOf]
  by_cases hE : ρR.face δ0 ∈ excF s t hst ρR
  · rw [lab_iff_of_exc s t hst ρR hE]
    exact ⟨fun h => ⟨h, Or.inl hE⟩, fun h => h.1⟩
  · rw [lab_iff_of_not_exc s t hst ρR hE]
    exact ⟨fun h => ⟨h.1, Or.inr h.2⟩, fun h => ⟨h.1, h.2.resolve_left hE⟩⟩

/-- The dart `dartOf δ i` lies on the face `f` of `dartOf δ0 j0` iff the `R`-faces of `δ` and `δ0`
agree and, if this face is normal, the sheets agree. -/
theorem dartOf_mem_darts_iff [NeZero k] [Fintype W] [DecidableRel R.Adj] (hst : R.Adj s t)
    (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm)
    {f : (rotSys (k := k) s t ρR).Face} {δ0 : R.Dart} {j0 : ZMod k}
    (hf0 : (rotSys (k := k) s t ρR).face (dartOf s t δ0 j0) = f) (δ : R.Dart) (i : ZMod k) :
    dartOf s t δ i ∈ (rotSys (k := k) s t ρR).darts f ↔
      ρR.face δ = ρR.face δ0 ∧ (ρR.face δ0 ∈ excF s t hst ρR ∨ i = j0) := by
  rw [(rotSys (k := k) s t ρR).mem_darts, ← hf0]
  exact face_dartOf_eq_iff s t hst ρR hbr δ δ0 i j0

/-- Every face of the necklace contains a dart `dartOf δ j`. -/
theorem exists_dartOf_face [Fintype W] [DecidableRel R.Adj] (ρR : RotationSystem R)
    (f : (rotSys (k := k) s t ρR).Face) :
    ∃ (δ : R.Dart) (j : ZMod k), (rotSys (k := k) s t ρR).face (dartOf s t δ j) = f := by
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  refine ⟨(dartDec s t d).1, (dartDec s t d).2, ?_⟩
  rw [dartOf_dartDec]
  exact hd

/-- The vertices of a face of the necklace: a vertex `(a, i)` of the face `f = face (dartOf δ0 j0)`
has `a` on the `R`-face of `δ0`, and if this face is normal, `i = j0`. -/
theorem mem_faceVerts_necklace [NeZero k] [Fintype W] [DecidableRel R.Adj] (hst : R.Adj s t)
    (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm)
    {f : (rotSys (k := k) s t ρR).Face} {δ0 : R.Dart} {j0 : ZMod k}
    (hf0 : (rotSys (k := k) s t ρR).face (dartOf s t δ0 j0) = f) {x : W × ZMod k}
    (hx : x ∈ (rotSys (k := k) s t ρR).faceVerts f) :
    x.1 ∈ ρR.faceVerts (ρR.face δ0) ∧ (ρR.face δ0 ∈ excF s t hst ρR ∨ x.2 = j0) := by
  obtain ⟨e, he, hex⟩ := Finset.mem_image.1 hx
  obtain ⟨⟨δ, i⟩, rfl⟩ := (dartEquiv R s t k).surjective e
  change (dartOf s t δ i).fst = x at hex
  rw [fst_dartOf] at hex
  subst hex
  have hd : dartOf s t δ i ∈ (rotSys (k := k) s t ρR).darts f := he
  obtain ⟨hδ, hi⟩ := (dartOf_mem_darts_iff s t hst ρR hbr hf0 δ i).1 hd
  refine ⟨?_, hi⟩
  rw [RotationSystem.faceVerts, Finset.mem_image]
  exact ⟨δ, ρR.mem_darts.2 hδ, rfl⟩

/-! ### Lemma 1.3 for the necklace -/

/-- Lemma 1.3 for the necklace, with the normal face `f` given by its hypothesis `hf`. The vertices
are `(a, i)` and `(b, j)`. -/
theorem lemma13_core [NeZero k] [Fintype W] [DecidableRel R.Adj] (hst : R.Adj s t)
    (hreg : R.IsRegularOfDegree 3) (hconn : R.Connected) (h3 : R.IsEdgeConnected 3)
    (ρR : RotationSystem R)
    (heuler : Nat.card W + ρR.numFaces = Nat.card R.edgeSet + 2)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm)
    (f g : (rotSys (k := k) s t ρR).Face) (hfg : f ≠ g)
    (hf : f ∉ ({F1 s t hst ρR, F2 s t hst ρR} : Finset _))
    (a b : W) (i j : ZMod k) (hxy : (a, i) ≠ (b, j))
    (hxf : (a, i) ∈ (rotSys (k := k) s t ρR).faceVerts f)
    (hyf : (b, j) ∈ (rotSys (k := k) s t ρR).faceVerts f)
    (hxg : (a, i) ∈ (rotSys (k := k) s t ρR).faceVerts g)
    (hyg : (b, j) ∈ (rotSys (k := k) s t ρR).faceVerts g) :
    (necklace R s t k).Adj (a, i) (b, j) ∧
      s((a, i), (b, j)) ∈ (rotSys (k := k) s t ρR).faceEdges f ∧
      s((a, i), (b, j)) ∈ (rotSys (k := k) s t ρR).faceEdges g := by
  obtain ⟨δf, jf, hf0⟩ := exists_dartOf_face s t ρR f
  obtain ⟨δg, jg, hg0⟩ := exists_dartOf_face s t ρR g
  obtain ⟨hxf1, hxf2⟩ := mem_faceVerts_necklace s t hst ρR hbr hf0 hxf
  obtain ⟨hyf1, hyf2⟩ := mem_faceVerts_necklace s t hst ρR hbr hf0 hyf
  obtain ⟨hxg1, hxg2⟩ := mem_faceVerts_necklace s t hst ρR hbr hg0 hxg
  obtain ⟨hyg1, -⟩ := mem_faceVerts_necklace s t hst ρR hbr hg0 hyg
  -- `f` is not exceptional: its `R`-face is normal
  have hnf : ρR.face δf ∉ excF s t hst ρR := by
    intro h
    apply hf
    rw [← hf0]
    exact face_mem_F s t hst ρR hbr (dartOf s t δf jf) h
  have hi : i = jf := hxf2.resolve_left hnf
  have hj : j = jf := hyf2.resolve_left hnf
  have hji : j = i := hj.trans hi.symm
  have hab : a ≠ b := fun h => hxy (Prod.ext h hji.symm)
  have hxf1' : a ∈ ρR.faceVerts (ρR.face δf) := hxf1
  have hyf1' : b ∈ ρR.faceVerts (ρR.face δf) := hyf1
  have hxg1' : a ∈ ρR.faceVerts (ρR.face δg) := hxg1
  have hyg1' : b ∈ ρR.faceVerts (ρR.face δg) := hyg1
  -- the `R`-faces of `f` and `g` are different, since `f ≠ g`
  have hFne : ρR.face δf ≠ ρR.face δg := by
    intro heq
    have hng : ρR.face δg ∉ excF s t hst ρR := by
      rw [← heq]
      exact hnf
    have hjg : jf = jg := hi.symm.trans (hxg2.resolve_left hng)
    apply hfg
    rw [← hf0, ← hg0]
    exact (face_dartOf_eq_iff s t hst ρR hbr δf δg jf jg).2 ⟨heq, Or.inr hjg⟩
  -- Lemma 1.3 for `R`: `a` and `b` are adjacent in `R`, and `s(a, b)` lies on both `R`-faces
  obtain ⟨hadj, hEf, hEg⟩ := ρR.common_edge_of_two_faces hreg hconn heuler h3 (ρR.face δf)
    (ρR.face δg) hFne hab hxf1' hxg1' hyf1' hyg1'
  obtain ⟨δa, hδa, hδa_e⟩ := Finset.mem_image.1 hEf
  have hδa0 : dtwist s t k δa = 0 :=
    dtwist_eq_zero_of_not_mem s t hst ρR (by rw [ρR.mem_darts.1 hδa]; exact hnf)
  -- the twist of the edge `s(a, b)` is `0`, since it lies on the normal face `f`
  have htw : twist s t k a b = 0 :=
    dtwist_eq_zero_of_edge_eq s t (δ := δa) (δ' := ⟨(a, b), hadj⟩) hδa0 hδa_e.symm
  have hsg : ρR.face δg ∈ excF s t hst ρR ∨ i = jg := by
    by_cases hng : ρR.face δg ∈ excF s t hst ρR
    · exact Or.inl hng
    · exact Or.inr (hxg2.resolve_left hng)
  -- the adjacency in `N_k`: the twist is `0`, so the sheets agree
  have hadjN : (necklace R s t k).Adj (a, i) (b, j) := by
    rw [adj_necklace]
    refine ⟨hadj, ?_⟩
    change j = i + twist s t k a b
    rw [htw, add_zero]
    exact hji
  -- the edge on `f`: the dart `dartOf δa i` lies on `f`
  have hmemf : dartOf s t δa i ∈ (rotSys (k := k) s t ρR).darts f :=
    (dartOf_mem_darts_iff s t hst ρR hbr hf0 δa i).2 ⟨ρR.mem_darts.1 hδa, Or.inr hi⟩
  have hfe : s((a, i), (b, j)) ∈ (rotSys (k := k) s t ρR).faceEdges f := by
    rw [RotationSystem.faceEdges, Finset.mem_image]
    refine ⟨dartOf s t δa i, hmemf, ?_⟩
    rw [hji, edge_dartOf_of_dtwist_eq_zero s t δa i hδa0]
    exact sym2_of_edge_eq δa i hδa_e
  -- the edge on `g`: the dart `dartOf δb i` lies on `g`
  have hge : s((a, i), (b, j)) ∈ (rotSys (k := k) s t ρR).faceEdges g := by
    obtain ⟨δb, hδb, hδb_e⟩ := Finset.mem_image.1 hEg
    have hδb0 : dtwist s t k δb = 0 :=
      dtwist_eq_zero_of_edge_eq s t (δ := ⟨(a, b), hadj⟩) (δ' := δb) htw hδb_e
    have hmemg : dartOf s t δb i ∈ (rotSys (k := k) s t ρR).darts g :=
      (dartOf_mem_darts_iff s t hst ρR hbr hg0 δb i).2 ⟨ρR.mem_darts.1 hδb, hsg⟩
    rw [RotationSystem.faceEdges, Finset.mem_image]
    refine ⟨dartOf s t δb i, hmemg, ?_⟩
    rw [hji, edge_dartOf_of_dtwist_eq_zero s t δb i hδb0]
    exact sym2_of_edge_eq δb i hδb_e
  exact ⟨hadjN, hfe, hge⟩

/-- **Lemma 1.3 for the necklace.** Let `R` be a connected cubic `3`-edge-connected planar graph
with the rotation system `ρR`, and let `s t` be an edge of `R`. Let `f ≠ g` be faces of the
rotation system of `N_k = necklace R s t k`, with `f` or `g` not exceptional (not `F1`, `F2`).
If `x ≠ y` lie on both `f` and `g`, then `x` and `y` are adjacent in `N_k`, and the edge `s(x, y)`
lies on both `f` and `g`. -/
theorem lemma13_necklace [Fintype W] [DecidableRel R.Adj] [NeZero k] (hst : R.Adj s t)
    (hreg : R.IsRegularOfDegree 3) (hconn : R.Connected) (h3 : R.IsEdgeConnected 3)
    (ρR : RotationSystem R)
    (heuler : Nat.card W + ρR.numFaces = Nat.card R.edgeSet + 2)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm)
    (f g : (rotSys (k := k) s t ρR).Face) (hfg : f ≠ g)
    (hnorm : f ∉ ({F1 s t hst ρR, F2 s t hst ρR} : Finset _) ∨
      g ∉ ({F1 s t hst ρR, F2 s t hst ρR} : Finset _))
    (x y : W × ZMod k) (hxy : x ≠ y)
    (hxf : x ∈ (rotSys (k := k) s t ρR).faceVerts f)
    (hyf : y ∈ (rotSys (k := k) s t ρR).faceVerts f)
    (hxg : x ∈ (rotSys (k := k) s t ρR).faceVerts g)
    (hyg : y ∈ (rotSys (k := k) s t ρR).faceVerts g) :
    (necklace R s t k).Adj x y ∧ s(x, y) ∈ (rotSys (k := k) s t ρR).faceEdges f ∧
      s(x, y) ∈ (rotSys (k := k) s t ρR).faceEdges g := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  rcases hnorm with hf | hg
  · exact lemma13_core s t hst hreg hconn h3 ρR heuler hbr f g hfg hf a b i j hxy hxf hyf hxg hyg
  · obtain ⟨h1, h2, h3'⟩ :=
      lemma13_core s t hst hreg hconn h3 ρR heuler hbr g f hfg.symm hg a b i j hxy hxg hyg hxf hyf
    exact ⟨h1, h3', h2⟩

end Erdos64.Planar.Necklace
