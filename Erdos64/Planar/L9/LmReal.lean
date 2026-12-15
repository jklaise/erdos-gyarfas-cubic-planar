/-
Erdős Problem 64 for cubic planar graphs: the statements of the soundness of the local-model certificates (agent R3P,
2026-12-10): what the core needs from a realisation of a local model (`LmReal`), the core statement `LcSound`, and the
FAM2 pair form, derived from it.
-/
module

public import Erdos64.Planar.L9.LcCert
public import Erdos64.Planar.HK.S2.Base

/-!
# Soundness statements for L9

* `LmReal H m`: a realisation of the local model `m` in the graph of `H`: the dart `D` of `f` (position 0 of the
  model), the image `psi` of every label, the dart `Df i` of every model face; the faces have the model's length and
  read the images of their labels in order; f-labels sit at their positions; model faces are pairwise distinct, not
  `f`, not exceptional (`f` too); forced identifications hold; CNA pairs are not adjacent; an f-label lies on a model
  face only if the allow mask says so (C4.5 / lemma13); a face with an f-position carries that f-edge (L11).
  The builder (R10F's `Realises` of an arrangement, a window, S17B's construction) must produce this structure.
* `lmWF m`: Boolean well-formedness of the model data (checked per model by `decide`).
* `LcSound`: a certificate that `lcRefuted` accepts refutes every realisation (RUNL windows: no forced chord; with
  forced chords as a hypothesis).
* `lcSoundPair_of`: the FAM2 form: if the only forced chord is `p`, the two faces of `p` are not adjacent.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

/-- What the core soundness of L9 needs from a realisation of the local model `m`. -/
structure LmReal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : HK.HKData G) (m : LModel) where
  /-- The dart of `f` at position 0 of the model. -/
  D : G.Dart
  /-- The image of every label. -/
  psi : ℕ → V
  /-- The dart of every model face. -/
  Df : ℕ → G.Dart
  hK : H.ρ.faceLen (H.ρ.face D) = m.K
  hlen : ∀ i, i < m.faces.length → H.ρ.faceLen (H.ρ.face (Df i)) = (m.faces.getD i []).length
  hface : ∀ i k, i < m.faces.length → k < (m.faces.getD i []).length →
    H.ρ.fvert (Df i) k = psi ((m.faces.getD i []).getD k 0)
  hfpos : ∀ x p, (x, p) ∈ m.fpos → psi x = H.ρ.fvert D p
  hdist : ∀ i j, i < j → j < m.faces.length → H.ρ.face (Df i) ≠ H.ρ.face (Df j)
  hdistf : ∀ i, i < m.faces.length → H.ρ.face (Df i) ≠ H.ρ.face D
  hnormf : H.ρ.face D ∉ H.exc
  hnorm : ∀ i, i < m.faces.length → H.ρ.face (Df i) ∉ H.exc
  hforced : ∀ a b, (a, b) ∈ m.forced → psi a = psi b
  hcna : ∀ i j, (i, j) ∈ m.cna → ¬ H.FaceAdj (H.ρ.face (Df i)) (H.ρ.face (Df j))
  hallow : ∀ i x p, i < m.faces.length → (x, p) ∈ m.fpos →
    psi x ∈ H.ρ.faceVerts (H.ρ.face (Df i)) → (allowOf m x).testBit i = true
  hfcp : ∀ i p, i < m.faces.length → m.fcp.getD i 0 = p + 1 →
    s(H.ρ.fvert D p, H.ρ.fvert D (p + 1)) ∈ H.ρ.faceEdges (H.ρ.face (Df i))

/-- Well-formedness of the model data: length 17, f-labels and their positions without repetition and below 17, and
every f-edge joins f-labels at consecutive positions. -/
def lmWF (m : LModel) : Bool :=
  m.K == 17 && nodupN (m.fpos.map (·.1)) && nodupN (m.fpos.map (·.2)) && m.fpos.all (fun p => decide (p.2 < 17)) &&
    m.fedges.all fun e => m.fpos.any fun p => p.1 == e.1 && m.fpos.any fun q => q.1 == e.2 && q.2 == (p.2 + 1) % 17

/-- **The core soundness of the local-model certificates** (statement): an accepted certificate refutes every
realisation of the model whose forced chords are adjacent pairs (RUNL windows have no forced chord). -/
def LcSound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (H : HK.HKData G)
    (m : LModel) (Rl : LmReal H m) (c : LC), lmWF m = true →
    (∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2))) → lcRefuted m c = true → False

/-- **The FAM2 form**: a model whose only forced chord is `p` and whose certificate is accepted shows that the two
faces of `p` are not adjacent. -/
theorem lcSoundPair_of (hS : LcSound) {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) (m : LModel) (Rl : LmReal H m) (c : LC) (p : ℕ × ℕ)
    (hwf : lmWF m = true) (hp : m.forcedCh = [p]) (h : lcRefuted m c = true) :
    ¬ H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2)) := by
  intro hadj
  refine hS H m Rl c hwf (fun q hq => ?_) h
  rw [hp, List.mem_singleton] at hq
  subst hq
  exact hadj

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lcSoundPair_of
