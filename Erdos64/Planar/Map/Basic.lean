/-
Erdős Problem 64 for cubic planar graphs. Track M, target M0: the faces of a rotation system.
-/
module

public import Erdos64.Planar.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Faces of a rotation system

Let `ρ : Erdos64.Planar.RotationSystem G` be a rotation system of a simple graph `G` (see
`Erdos64/Planar/Defs.lean`). The faces of `ρ` are the orbits of the face permutation `ρ.facePerm`.
This file defines the faces and proves their basic properties:

* `ρ.face d` is the face of the dart `d`; `ρ.face_eq_iff`, `ρ.face_facePerm`, `ρ.face_rot`.
* `ρ.darts f` is the finset of darts of the face `f`; `ρ.faceLen f` is its number of darts;
  `ρ.faceVerts f` and `ρ.faceEdges f` are its tails and its edges; `ρ.TailsDistinct f` says that
  the tails of its darts are distinct.
* `ρ.sum_faceLen`: the face lengths add up to the number of darts, which is twice the number of
  edges (`ρ.sum_faceLen_eq_two_mul_card_edgeFinset`).
* `ρ.faceLen_face`: the length of the face of `d` is the minimal period of `d` under `ρ.facePerm`.
* `ρ.numFaces_eq_card`, and `ρ.numFaces_eq_natCard_range`: a function on the darts that is
  constant on faces and separates them counts the faces.

The general counting lemma for orbits is `Erdos64.Planar.card_orbits_eq_natCard_range`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset Function

section Orbits

variable {α : Type*}

/-- A permutation of a finite type has positive minimal period at every point. -/
theorem minimalPeriod_perm_pos [Finite α] (f : Equiv.Perm α) (x : α) :
    0 < minimalPeriod f x := by
  refine minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts.2 ⟨orderOf f, orderOf_pos f, ?_⟩)
  change (⇑f)^[orderOf f] x = x
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

/-- The orbit of `x` under a permutation `f` of a finite type has `minimalPeriod f x` elements:
if the finset `T` consists of the points `y` with `f.SameCycle x y`, then `T.card` is the minimal
period of `x`. -/
theorem card_eq_minimalPeriod_of_mem_iff [Finite α] (f : Equiv.Perm α) (x : α)
    (T : Finset α) (hT : ∀ y, y ∈ T ↔ f.SameCycle x y) :
    T.card = minimalPeriod f x := by
  classical
  have hp := minimalPeriod_perm_pos f x
  have hper : IsPeriodicPt f (minimalPeriod f x) x := isPeriodicPt_minimalPeriod f x
  have himage : T = (Finset.range (minimalPeriod f x)).image (fun i => (⇑f)^[i] x) := by
    ext y
    rw [hT, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := hy.exists_nat_pow_eq
      refine ⟨i % minimalPeriod f x, Finset.mem_range.2 (Nat.mod_lt _ hp), ?_⟩
      rw [hper.iterate_mod_apply, Equiv.Perm.iterate_eq_pow]
      exact hi
    · rintro ⟨i, -, rfl⟩
      rw [Equiv.Perm.iterate_eq_pow]
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl f x)
  rw [himage, Finset.card_image_of_injOn, Finset.card_range]
  rw [Finset.coe_range]
  exact Function.iterate_injOn_Iio_minimalPeriod

/-- Counting orbits. Let `π` be a permutation of a finite type, and let `p` be a function that is
constant on the orbits of `π` and takes different values on different orbits. Then the number of
orbits of `π` is the number of values of `p`. -/
theorem card_orbits_eq_natCard_range {β : Type*} [Finite α] (π : Equiv.Perm α) (p : α → β)
    (hp₁ : ∀ a, p (π a) = p a) (hp₂ : ∀ a b, p a = p b → π.SameCycle a b) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) = Nat.card (Set.range p) := by
  have hiter : ∀ (n : ℕ) (a : α), p ((⇑π)^[n] a) = p a := by
    intro n a
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hp₁, ih]
  have hconst : ∀ a b, π.SameCycle a b → p a = p b := by
    intro a b h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn, ← Equiv.Perm.iterate_eq_pow]
    exact (hiter n a).symm
  let g : Quotient (Equiv.Perm.SameCycle.setoid π) → Set.range p :=
    Quotient.lift (fun a => (⟨p a, a, rfl⟩ : Set.range p))
      (fun a b h => Subtype.ext (hconst a b h))
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          have hab : p a = p b := congrArg Subtype.val hxy
          exact Quotient.sound (hp₂ a b hab)
    · rintro ⟨y, a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective g hbij)

end Orbits

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : RotationSystem G)

/-- The face permutation sends `d.symm` to the rotation of `d`. -/
theorem facePerm_apply (d : G.Dart) : ρ.facePerm d = ρ.rot d.symm := rfl

/-- The face permutation at the reversed dart is the rotation: `ρ.facePerm d.symm = ρ.rot d`. -/
theorem facePerm_symm_apply (d : G.Dart) : ρ.facePerm d.symm = ρ.rot d := by
  rw [facePerm_apply, Dart.symm_symm]

/-- The face permutation moves a dart to a dart whose tail is the head of the dart. -/
theorem fst_facePerm (d : G.Dart) : (ρ.facePerm d).fst = d.snd := by
  simpa [facePerm_apply] using ρ.fst_rot d.symm

/-- The faces of `ρ`: the orbits of the face permutation `ρ.facePerm`. -/
abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)

noncomputable instance : DecidableEq ρ.Face := Classical.decEq _

/-- The face of the dart `d`: the orbit of `d` under the face permutation. -/
def face (d : G.Dart) : ρ.Face := Quotient.mk _ d

/-- Two darts have the same face if and only if they lie in one orbit of the face permutation. -/
theorem face_eq_iff (d e : G.Dart) : ρ.face d = ρ.face e ↔ ρ.facePerm.SameCycle d e :=
  ⟨fun h => Quotient.exact h,
    fun h => Quotient.sound (s := Equiv.Perm.SameCycle.setoid ρ.facePerm) h⟩

/-- The face permutation keeps the face of a dart. -/
theorem face_facePerm (d : G.Dart) : ρ.face (ρ.facePerm d) = ρ.face d :=
  (ρ.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- Iterates of the face permutation keep the face of a dart. -/
theorem face_facePerm_iterate (n : ℕ) (d : G.Dart) :
    ρ.face ((⇑ρ.facePerm)^[n] d) = ρ.face d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', face_facePerm, ih]

/-- The rotation of a dart has the face of the reversed dart: `ρ.face (ρ.rot d) = ρ.face d.symm`. -/
theorem face_rot (d : G.Dart) : ρ.face (ρ.rot d) = ρ.face d.symm := by
  rw [← facePerm_symm_apply ρ d, face_facePerm]

section Finite

variable [Fintype V] [DecidableRel G.Adj]

noncomputable instance : Fintype ρ.Face := Fintype.ofFinite _

/-- The number of faces is the cardinality of the type of faces. -/
theorem numFaces_eq_card : ρ.numFaces = Fintype.card ρ.Face :=
  Nat.card_eq_fintype_card

/-- The darts of the face `f`. -/
noncomputable def darts (f : ρ.Face) : Finset G.Dart := univ.filter fun d => ρ.face d = f

/-- A dart is a dart of the face `f` if and only if its face is `f`. -/
theorem mem_darts {f : ρ.Face} {d : G.Dart} : d ∈ ρ.darts f ↔ ρ.face d = f := by
  simp [darts]

/-- The length of the face `f`: the number of its darts. -/
noncomputable def faceLen (f : ρ.Face) : ℕ := (ρ.darts f).card

/-- The face `f` has distinct tails: the darts of `f` have pairwise distinct tails, so the face
visits each vertex at most once. -/
def TailsDistinct (f : ρ.Face) : Prop :=
  ∀ d ∈ ρ.darts f, ∀ e ∈ ρ.darts f, d.fst = e.fst → d = e

/-- The face lengths add up to the number of darts. -/
theorem sum_faceLen : ∑ f : ρ.Face, ρ.faceLen f = Fintype.card G.Dart := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G.Dart))
    (t := (univ : Finset ρ.Face)) (f := ρ.face) (fun d _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  exact h.symm

/-- The face lengths add up to twice the number of edges. -/
theorem sum_faceLen_eq_two_mul_card_edgeFinset :
    ∑ f : ρ.Face, ρ.faceLen f = 2 * #G.edgeFinset := by
  rw [sum_faceLen, dart_card_eq_twice_card_edges]

/-- The length of the face of `d` is the minimal period of `d` under the face permutation. -/
theorem faceLen_face (d : G.Dart) : ρ.faceLen (ρ.face d) = minimalPeriod (⇑ρ.facePerm) d := by
  unfold faceLen
  apply card_eq_minimalPeriod_of_mem_iff
  intro e
  rw [mem_darts, eq_comm, face_eq_iff]

/-- Counting faces: a function on the darts that is constant on the faces and takes different
values on different faces has as many values as there are faces. -/
theorem numFaces_eq_natCard_range {β : Type*} (p : G.Dart → β)
    (hp₁ : ∀ d, p (ρ.facePerm d) = p d) (hp₂ : ∀ d e, p d = p e → ρ.facePerm.SameCycle d e) :
    ρ.numFaces = Nat.card (Set.range p) :=
  card_orbits_eq_natCard_range ρ.facePerm p hp₁ hp₂

end Finite

section Edges

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The vertices of the face `f`: the tails of its darts. -/
noncomputable def faceVerts (f : ρ.Face) : Finset V :=
  (ρ.darts f).image (fun d : G.Dart => d.fst)

/-- The edges of the face `f`. -/
noncomputable def faceEdges (f : ρ.Face) : Finset (Sym2 V) :=
  (ρ.darts f).image (fun d : G.Dart => d.edge)

end Edges

end RotationSystem

end Erdos64.Planar
