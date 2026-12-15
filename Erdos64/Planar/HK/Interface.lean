/-
Erdős Problem 64 for cubic planar graphs: the interface of the Heckman–Krakovski core.
-/
module

public import Erdos64.Planar.HK.Local

/-!
# The interface `HKData`

The proof of Heckman and Krakovski (Electron. J. Combin. 20(2) (2013) #P7) shows that a
`3`-connected cubic plane graph has a cycle of length `4, 8, 16, 32, 64` or `128`. Our proof applies
their argument to every graph that satisfies the hypotheses below. Two kinds of graphs satisfy them:
the `3`-edge-connected cubic planar graphs (no exceptional face, one sheet), and the necklace graphs
built from such a graph (two exceptional faces, one sheet per copy).

`Erdos64.Planar.HK.HKData G` bundles a rotation system of `G` with these hypotheses:

* `G` is `3`-regular and connected, and the rotation system satisfies Euler's formula;
* every face visits each vertex at most once (`faceCycle`);
* a set `exc` of at most two *exceptional* faces, each of length at least `129`, such that two
  different faces that are not both exceptional and that have two different common vertices `x`
  and `y` have the common edge `xy` (Lemma 1.3 of Heckman–Krakovski);
* a function `sheet` such that the vertices of a non-exceptional face are in one sheet, two vertices
  of one sheet stay connected after the deletion of any two other vertices (`factS`), no vertex
  separates `G` (`noCut`), and the two vertices of a `2`-vertex-cut both lie on two different
  exceptional faces (`poleCut`);
* no cycle of `G` has length `4, 8, 16, 32, 64` or `128` (`noU7`).
-/

@[expose] public section

namespace Erdos64.Planar.HK

open SimpleGraph Finset

/-- The lengths that a cycle of a counterexample cannot have. -/
def U7 : Finset ℕ := {4, 8, 16, 32, 64, 128}

/-- The hypotheses of the Heckman–Krakovski core for the graph `G`. -/
structure HKData {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  /-- The rotation system. -/
  ρ : RotationSystem G
  /-- `G` is `3`-regular. -/
  cubic : G.IsRegularOfDegree 3
  /-- `G` is connected. -/
  connected : G.Connected
  /-- Euler's formula. -/
  euler : Fintype.card V + ρ.numFaces = Fintype.card G.edgeSet + 2
  /-- Each face visits each vertex at most once. -/
  faceCycle : ∀ f : ρ.Face, ρ.TailsDistinct f
  /-- The exceptional faces. -/
  exc : Finset ρ.Face
  /-- There are at most two exceptional faces. -/
  exc_card : exc.card ≤ 2
  /-- Each exceptional face has length at least `129`. -/
  exc_len : ∀ f ∈ exc, 129 ≤ ρ.faceLen f
  /-- Lemma 1.3 of Heckman–Krakovski for each pair of faces that are not both exceptional. -/
  lemma13 : ∀ f g : ρ.Face, f ≠ g → (f ∉ exc ∨ g ∉ exc) → ∀ x y : V, x ≠ y →
    x ∈ ρ.faceVerts f → y ∈ ρ.faceVerts f → x ∈ ρ.faceVerts g → y ∈ ρ.faceVerts g →
    G.Adj x y ∧ s(x, y) ∈ ρ.faceEdges f ∧ s(x, y) ∈ ρ.faceEdges g
  /-- The sheet of a vertex. -/
  sheet : V → ℕ
  /-- The vertices of a face that is not exceptional are in one sheet. -/
  sheet_face : ∀ f ∉ exc, ∀ x ∈ ρ.faceVerts f, ∀ y ∈ ρ.faceVerts f, sheet x = sheet y
  /-- Fact S: two vertices of one sheet stay connected after the deletion of two other vertices. -/
  factS : ∀ a b y y' : V, sheet y = sheet y' → y ≠ a → y ≠ b → y' ≠ a → y' ≠ b →
    ∃ p : G.Walk y y', ∀ z ∈ p.support, z ≠ a ∧ z ≠ b
  /-- No vertex separates `G`. -/
  noCut : ∀ a y y' : V, y ≠ a → y' ≠ a → ∃ p : G.Walk y y', ∀ z ∈ p.support, z ≠ a
  /-- The pole property: both vertices of a `2`-vertex-cut lie on two different exceptional
  faces. -/
  poleCut : ∀ a b y y' : V, y ≠ a → y ≠ b → y' ≠ a → y' ≠ b →
    (¬ ∃ p : G.Walk y y', ∀ z ∈ p.support, z ≠ a ∧ z ≠ b) →
    ∀ z ∈ ({a, b} : Finset V), ∃ F₁ ∈ exc, ∃ F₂ ∈ exc, F₁ ≠ F₂ ∧
      z ∈ ρ.faceVerts F₁ ∧ z ∈ ρ.faceVerts F₂
  /-- No cycle of `G` has length `4, 8, 16, 32, 64` or `128`. -/
  noU7 : ∀ l : List V, Erdos64.IsCyc G.Adj l → l.length ∉ U7

namespace HKData

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (H : HKData G)

/-- A face is *normal* if it is not exceptional. -/
def Normal (f : H.ρ.Face) : Prop := f ∉ H.exc

/-- A face of length at most `128` is normal. -/
theorem normal_of_faceLen_le {f : H.ρ.Face} (hf : H.ρ.faceLen f ≤ 128) : H.Normal f :=
  fun h => by have := H.exc_len f h; omega

/-- Every face has length at least `3`. -/
theorem three_le_faceLen (f : H.ρ.Face) : 3 ≤ H.ρ.faceLen f :=
  H.ρ.three_le_faceLen H.cubic f

/-- The vertex list of a face is a cycle of `G`. -/
theorem isCyc_faceList (d : G.Dart) : Erdos64.IsCyc G.Adj (H.ρ.faceList d) :=
  H.ρ.isCyc_faceList d (H.faceCycle _) (H.three_le_faceLen _)

/-- No face has length `4, 8, 16, 32, 64` or `128`. -/
theorem faceLen_notMem_U7 (f : H.ρ.Face) : H.ρ.faceLen f ∉ U7 := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  have h := H.noU7 _ (H.isCyc_faceList d)
  rwa [RotationSystem.length_faceList] at h

end HKData

end Erdos64.Planar.HK
