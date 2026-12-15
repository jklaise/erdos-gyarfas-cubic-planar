/-
Erdős Problem 64 for cubic planar graphs. Track D: the rotation system of `R = G[A] + st`.
-/
module

public import Erdos64.Planar.Decomp.Faces

/-!
# The rotation system of `R = G[A] + st`

Let `M` be a minimum split and `ρ` a rotation system of `G`. The darts of `rGraph M` correspond to
the darts of `G` with tail in `A` (`MinSplit.dartEquiv`). The rotation of `G` at the vertices of `A`
restricts to the darts with tail in `A`, since the rotation keeps the tail; transporting it gives a
rotation system `rRot M ρ` of `rGraph M`.

* `Erdos64.Planar.Decomp.MinSplit.rRot`: the rotation system of `rGraph M`.
* `Erdos64.Planar.Decomp.MinSplit.facesOf_le_numFaces_rRot`: the faces of `ρ` meeting `A` are at
most
  the faces of `rRot M ρ`.
-/

@[expose] public section

namespace Erdos64.Planar.Decomp

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} {G : SimpleGraph V}

namespace MinSplit

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (M : MinSplit G)

/-- The rotation of `G` restricted to the darts with tail in `A`. -/
def rotA (ρ : RotationSystem G) : Equiv.Perm {δ : G.Dart // δ.fst ∈ M.A} :=
  ρ.rot.subtypePerm (p := fun δ : G.Dart => δ.fst ∈ M.A) (fun δ => by rw [ρ.fst_rot])

theorem rotA_val (ρ : RotationSystem G) (x : {δ : G.Dart // δ.fst ∈ M.A}) :
    (rotA M ρ x).1 = ρ.rot x.1 :=
  rfl

/-- The rotation of `rGraph M`: the rotation of `G` on the darts with tail in `A`, transported by
the equivalence `dartEquiv`. -/
def rotR (ρ : RotationSystem G) : Equiv.Perm (rGraph M).Dart :=
  M.dartEquiv.trans ((rotA M ρ).trans M.dartEquiv.symm)

theorem dartEquiv_rotR (ρ : RotationSystem G) (d : (rGraph M).Dart) :
    M.dartEquiv (rotR M ρ d) = rotA M ρ (M.dartEquiv d) :=
  M.dartEquiv.apply_symm_apply _

theorem toG_rotR (ρ : RotationSystem G) (d : (rGraph M).Dart) :
    toG M (rotR M ρ d) = ρ.rot (toG M d) :=
  congrArg Subtype.val (dartEquiv_rotR M ρ d)

theorem rotR_fst (ρ : RotationSystem G) (d : (rGraph M).Dart) :
    (rotR M ρ d).fst.1 = d.fst.1 := by
  have h := toG_fst M (rotR M ρ d)
  rw [toG_rotR, ρ.fst_rot, toG_fst] at h
  exact h.symm

theorem rotR_iter (ρ : RotationSystem G) (n : ℕ) (d : (rGraph M).Dart) :
    (⇑(rotR M ρ))^[n] d = M.dartEquiv.symm ((⇑(rotA M ρ))^[n] (M.dartEquiv d)) := by
  induction n with
  | zero => exact (M.dartEquiv.symm_apply_apply d).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    apply M.dartEquiv.injective
    rw [dartEquiv_rotR, M.dartEquiv.apply_symm_apply, M.dartEquiv.apply_symm_apply]

theorem rotA_iter_val (ρ : RotationSystem G) (n : ℕ) (x : {δ : G.Dart // δ.fst ∈ M.A}) :
    ((⇑(rotA M ρ))^[n] x).1 = (⇑ρ.rot)^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem sameCycle_rotR (ρ : RotationSystem G) (d d' : (rGraph M).Dart) (h : d.fst = d'.fst) :
    (rotR M ρ).SameCycle d d' := by
  have hfst : (toG M d).fst = (toG M d').fst := by
    rw [toG_fst, toG_fst]
    exact congrArg Subtype.val h
  obtain ⟨n, hn⟩ := (ρ.sameCycle_of_fst_eq (toG M d) (toG M d') hfst).exists_nat_pow_eq
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, rotR_iter]
  have hA : (⇑(rotA M ρ))^[n] (M.dartEquiv d) = M.dartEquiv d' := by
    apply Subtype.ext
    rw [rotA_iter_val]
    exact hn
  rw [hA, M.dartEquiv.symm_apply_apply]

/-- The rotation system of `rGraph M` obtained from the rotation system of `G`. -/
def rRot (ρ : RotationSystem G) : RotationSystem (rGraph M) where
  rot := rotR M ρ
  fst_rot d := Subtype.ext (rotR_fst M ρ d)
  sameCycle_of_fst_eq d d' h := sameCycle_rotR M ρ d d' h

/-- The faces of `G` at the vertices of `A`, and the faces of the rotation of `R`, have the same
count, up to the orbit structure: the rotation of `R` has at least as many faces as `G` has faces
meeting `A`. -/
theorem face_toG_rotR (ρ : RotationSystem G) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (d : (rGraph M).Dart) :
    ρ.face (toG M d.symm).symm = ρ.face (toG M d) := by
  by_cases h₁ : d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst
  · have hd : toG M d = M.d₁ := toG_cond₁ M d h₁
    have hds : toG M d.symm = M.d₂ := by
      apply toG_cond₂ M d.symm
      · exact fun h => M.fst_ne (h₁.1.symm.trans h.2)
      · exact ⟨h₁.2, h₁.1⟩
    rw [hds, hd]
    exact (M.face_d₁ ρ hconn heuler).symm
  by_cases h₂ : d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst
  · have hd : toG M d = M.d₂ := toG_cond₂ M d h₁ h₂
    have hds : toG M d.symm = M.d₁ := toG_cond₁ M d.symm ⟨h₂.2, h₂.1⟩
    rw [hds, hd]
    exact (M.face_d₂ ρ hconn heuler).symm
  have hn : ¬ (d.symm.fst.1 = M.d₁.fst ∧ d.symm.snd.1 = M.d₂.fst) := fun h => h₂ ⟨h.2, h.1⟩
  have hn' : ¬ (d.symm.fst.1 = M.d₂.fst ∧ d.symm.snd.1 = M.d₁.fst) := fun h => h₁ ⟨h.2, h.1⟩
  have hsymm : (toG M d.symm).symm = toG M d := by
    apply Dart.ext
    rw [show ((toG M d.symm).symm).toProd = ((toG M d.symm).toProd).swap from rfl,
      toG_neither M d.symm hn hn', toG_neither M d h₁ h₂]
    rfl
  rw [hsymm]

theorem facesOf_le_numFaces_rRot (ρ : RotationSystem G) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) :
    (facesOf ρ (· ∈ M.A)).card ≤ (rRot M ρ).numFaces := by
  apply card_le_numFaces_of_const (rRot M ρ) (fun d => ρ.face (toG M d)) ?_
    (facesOf ρ (· ∈ M.A)) ?_
  · intro d
    rw [RotationSystem.facePerm_apply]
    change ρ.face (toG M (rotR M ρ d.symm)) = _
    rw [toG_rotR, ρ.face_rot]
    exact face_toG_rotR M ρ hconn heuler d
  · intro f hf
    obtain ⟨δ, hδ, rfl⟩ := (mem_facesOf ρ _ f).1 hf
    refine ⟨M.dartEquiv.symm ⟨δ, hδ⟩, ?_⟩
    congr 1
    exact congrArg Subtype.val (M.dartEquiv.apply_symm_apply ⟨δ, hδ⟩)

end MinSplit

end Erdos64.Planar.Decomp
