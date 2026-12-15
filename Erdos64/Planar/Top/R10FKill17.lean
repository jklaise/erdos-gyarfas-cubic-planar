/-
Erdős Problem 64 for cubic planar graphs: the kill interface of the size-17 certificates (agent R10F, 2026-12-10).
The certificate checker `chkLoop` (`R10FCert17b.lean`) accepts five leaf records. This file states, as `Prop`s, what
the soundness proof `certOrder_sound` needs from each kill record, so that the kill lemmas can be proved separately
against fixed statements.
-/
module

public import Erdos64.Planar.Top.R10FCert17b
public import Erdos64.Planar.Top.R10FGapCover

/-!
# The kill interface at 17

A *live* arrangement (`Live H D R a`) is an arrangement `a` that is valid for some point (`validArr`) and realised
(`Realises`) by a family `R` at a face of length 17 in the context `Ctx17` (the hypotheses on `R` of
`R10FGlue.Arr17ClosedR`: `FamOK`, the two parts of `FamRest17`, REPS, `GapCover`).

The leaf records of the certificates and who proves them:
* `10` (template pruned) and `13` (pruned child): a constraint of `build` with all positions assigned fails. R10F
  (locality of `ACon.ok`).
* `20 i r` (RUN): `RunSoundAt H`. T54M.
* `21 n (k a b v)*n` (FAM): `FamSoundAt H`. T54M.
* `22 s p` (MAX): `MaxSoundAt H`. R10F.
* `23 x` (placeholder for a local-model kill): `Closed H order o gl w` for the task word `w` of the leaf (the list of
  these obligations is read from the certificates). R3P.

The kill obligations are stated on the full word of a live arrangement. The checker applies a kill at a node of the
tree, to a partial word `w` (value `1` = not assigned). The step from `w` to the full word (every kill check that is
true on `w` is true on each word that extends `w`) is part of R10F's tree walk, not of the kill lemmas.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- REPS: every cluster of `Π_f` has a member of `R` with the same face set and the same path vertices. -/
def Reps (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) : Prop :=
  ∀ c ∈ PiF H (H.ρ.face D), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
    c'.pathVerts.toFinset = c.pathVerts.toFinset

/-- **The context at a face of length 17**: the hypotheses on `R` of `R10FGlue.Arr17ClosedR` (`FamRest17` written
out). -/
def Ctx17 (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) : Prop :=
  H.ρ.faceLen (H.ρ.face D) = 17 ∧ FamOK H D R ∧
    (∀ d : G.Dart, H.ρ.face d = H.ρ.face D → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
    (∀ d : G.Dart, H.ρ.face d = H.ρ.face D → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) ∧
    Reps H D R ∧ GapCover H D R

/-- **A live arrangement**: valid for some point, and realised by a family in the context `Ctx17`. -/
def Live (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) : Prop :=
  Ctx17 H D R ∧ (∃ p, validArr p a = true) ∧ Realises H D R a

/-- **Kill obligation of the record `20 i r` (RUN)**: no live arrangement passes a RUN kill on its full word. -/
def RunSoundAt (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (i r : ℕ), Live H D R a →
    runKill (slots a.cls a.ori a.gl 0) a.word i r = true → False

/-- **Kill obligation of the record `21 n (k a b v)*n` (FAM)**: no live arrangement passes a FAM kill on its full word
(`obs` = the `4 n` naturals of the record). -/
def FamSoundAt (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (obs : List ℕ), Live H D R a →
    famKill (slots a.cls a.ori a.gl 0) a.word obs = true → False

/-- **Kill obligation of the record `22 s p` (MAX)**: no live arrangement passes a MAX kill on its full word. -/
def MaxSoundAt (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (s pid : ℕ), Live H D R a →
    maxKill (slots a.cls a.ori a.gl 0) a.word s pid = true → False

/-- An arrangement of the template `(order, o, gl)` that extends the partial word `w`: every assigned position of `w`
(value not `1`) has the same value in the word of `a`. -/
def Ext (order : List ℕ) (o : List Bool) (gl : List ℕ) (w : ℕ) (a : Arr) : Prop :=
  a.cls = order ∧ a.ori = o ∧ a.gl = gl ∧ ∀ j < 17, getW w j ≠ 1 → getW a.word j = getW w j

/-- **A closed task** (the obligation of a placeholder leaf `23 x` at the task word `w` of the template
`(order, o, gl)`): no live arrangement extends `w`. -/
def Closed (H : HK.HKData G) (order : List ℕ) (o : List Bool) (gl : List ℕ) (w : ℕ) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr), Live H D R a → Ext order o gl w a → False

/-- The context `Ctx17` from the hypotheses of `R10FGlue.Arr17ClosedR` (in the order of that input). -/
theorem ctx17_of (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D)))
    (h17 : H.ρ.faceLen (H.ρ.face D) = 17) (hF : FamOK H D R)
    (hcov : ∀ d : G.Dart, H.ρ.face d = H.ρ.face D → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face D → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)
    (hreps : Reps H D R) (hgap : GapCover H D R) : Ctx17 H D R :=
  ⟨h17, hF, hcov, hvs, hreps, hgap⟩

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.ctx17_of
