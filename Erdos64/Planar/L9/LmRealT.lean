/-
Erdős Problem 64 for cubic planar graphs: the fixed target of the certificate soundness (agent R3P, 2026-12-11;
coordinator decision 12-11 05:3x). Definitions only; the proofs of `lmRealT_of_realises` and `lmWC_lmOf` are in
`L9/LmRealTP.lean`.
-/
module

public import Erdos64.Planar.L9.LmBuildMain
public import Erdos64.Planar.L9.LcCode
public import Erdos64.Planar.L9.LmWB

/-!
# The target `LcSoundT`

* `LmRealT H m`: a realisation `LmRealS` whose model faces without an f-position contain no vertex of `f`.
* `lmWC m`: every f-label lies on a model face; every f-position entry is at most `K`.
* `LcSoundT H`: an accepted certificate refutes every such realisation of a model with `lmWF`, `lmWX`, `lmWB`,
  `lmWC`, whose forced chords are adjacent.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

/-- **A realisation whose faces without an f-position avoid `f`.** -/
structure LmRealT {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : HK.HKData G) (m : LModel) extends LmRealS H m where
  htop : ∀ i < m.faces.length, m.fcp.getD i 0 = 0 → ∀ p, H.ρ.fvert D p ∉ H.ρ.faceVerts (H.ρ.face (Df i))

/-- **Every f-label lies on a model face, and every f-position entry is at most `K`** (the second part is the
bound of RP27's L11 bridge `l11P_false`). -/
def lmWC (m : LModel) : Bool :=
  (m.fpos.all fun p => m.faces.any fun f => f.contains p.1) && m.fcp.all fun q => decide (q ≤ m.K)

/-- **The fixed target of the certificate soundness.** -/
def LcSoundT {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : HK.HKData G) : Prop :=
  ∀ (m : LModel) (Rl : LmRealT H m) (c : LC), lmWF m = true → lmWX m = true → lmWB m = true → lmWC m = true →
    (∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2))) → lcRefuted m c = true → False

end Erdos64.Planar.L9

end
