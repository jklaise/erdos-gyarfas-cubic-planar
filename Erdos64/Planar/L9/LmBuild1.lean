/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 1 (agent R3P, 2026-12-10): a
face that carries an edge of the 17-face `f` meets `f` only in the two ends of that edge (lemma13), so it carries no
second f-edge; this gives the allow masks of the chain and gap faces and the distinctness of faces at different
f-positions.
-/
module

public import Erdos64.Planar.HK.S2.Base
public import Erdos64.Planar.HK.S3.ConstructCluster

/-!
# Builder soundness, part 1: faces along `f` (lemma13)

* `fedge_pos`: an edge of `f` (length 17) joins two consecutive positions.
* `face_meets_f`: a face `X ≠ f` (one of them not exceptional) that contains the ends of the f-edge at position `p`
  meets `f` only at positions `p` and `p + 1` (modulo 17).
* `face_two_fedges_false`: such a face cannot also contain the ends of the f-edge at another position.
* `face_ne_of_fpos`: two faces that carry the f-edges at different positions are different faces.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An edge of `f` (length 17) between the vertices at positions `p` and `q` joins consecutive positions. -/
theorem fedge_pos (H : HK.HKData G) (D : G.Dart) (hK : H.ρ.faceLen (H.ρ.face D) = 17) {p q : ℕ}
    (h : s(H.ρ.fvert D p, H.ρ.fvert D q) ∈ H.ρ.faceEdges (H.ρ.face D)) :
    q % 17 = (p + 1) % 17 ∨ p % 17 = (q + 1) % 17 := by
  obtain ⟨j, -, hje⟩ := (H.ρ.mem_faceEdges_iff_exists D _).1 h
  rw [H.ρ.edge_fdart] at hje
  rcases Sym2.eq_iff.1 hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := (HK.S3.fvert_eq_iff_mod H D j p).1 h1
    have e2 := (HK.S3.fvert_eq_iff_mod H D (j + 1) q).1 h2
    rw [hK] at e1 e2
    left
    omega
  · have e1 := (HK.S3.fvert_eq_iff_mod H D j q).1 h1
    have e2 := (HK.S3.fvert_eq_iff_mod H D (j + 1) p).1 h2
    rw [hK] at e1 e2
    right
    omega

/-- **A face along the f-edge at position `p` meets `f` only at positions `p` and `p + 1`.** -/
theorem face_meets_f (H : HK.HKData G) (D : G.Dart) (hK : H.ρ.faceLen (H.ρ.face D) = 17) {X : H.ρ.Face}
    (hX : X ≠ H.ρ.face D) (hn : X ∉ H.exc ∨ H.ρ.face D ∉ H.exc) {p q : ℕ}
    (ha : H.ρ.fvert D p ∈ H.ρ.faceVerts X) (hb : H.ρ.fvert D (p + 1) ∈ H.ρ.faceVerts X)
    (hq : H.ρ.fvert D q ∈ H.ρ.faceVerts X) :
    q % 17 = p % 17 ∨ q % 17 = (p + 1) % 17 := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hq1, hq2⟩ := hc
  have hfa := H.ρ.fvert_mem_faceVerts_ex D p
  have hfb := H.ρ.fvert_mem_faceVerts_ex D (p + 1)
  have hfq := H.ρ.fvert_mem_faceVerts_ex D q
  have hne1 : H.ρ.fvert D p ≠ H.ρ.fvert D q := by
    intro h
    have e := (HK.S3.fvert_eq_iff_mod H D p q).1 h
    rw [hK] at e
    exact hq1 e.symm
  have hne2 : H.ρ.fvert D (p + 1) ≠ H.ρ.fvert D q := by
    intro h
    have e := (HK.S3.fvert_eq_iff_mod H D (p + 1) q).1 h
    rw [hK] at e
    exact hq2 e.symm
  obtain ⟨-, -, e1⟩ := H.lemma13 X (H.ρ.face D) hX hn _ _ hne1 ha hq hfa hfq
  obtain ⟨-, -, e2⟩ := H.lemma13 X (H.ρ.face D) hX hn _ _ hne2 hb hq hfb hfq
  have k1 := fedge_pos H D hK e1
  have k2 := fedge_pos H D hK e2
  omega

/-- **A face along `f` carries no second f-edge.** -/
theorem face_two_fedges_false (H : HK.HKData G) (D : G.Dart) (hK : H.ρ.faceLen (H.ρ.face D) = 17)
    {X : H.ρ.Face} (hX : X ≠ H.ρ.face D) (hn : X ∉ H.exc ∨ H.ρ.face D ∉ H.exc) {p q : ℕ} (hp : p < 17)
    (hq : q < 17) (hpq : p ≠ q)
    (hp1 : H.ρ.fvert D p ∈ H.ρ.faceVerts X) (hp2 : H.ρ.fvert D (p + 1) ∈ H.ρ.faceVerts X)
    (hq1 : H.ρ.fvert D q ∈ H.ρ.faceVerts X) (hq2 : H.ρ.fvert D (q + 1) ∈ H.ρ.faceVerts X) : False := by
  have a := face_meets_f H D hK hX hn hp1 hp2 hq1
  have b := face_meets_f H D hK hX hn hp1 hp2 hq2
  omega

/-- **Faces at different f-positions are different faces.** -/
theorem face_ne_of_fpos (H : HK.HKData G) (D : G.Dart) (hK : H.ρ.faceLen (H.ρ.face D) = 17)
    {X Y : H.ρ.Face} (hX : X ≠ H.ρ.face D) (hn : X ∉ H.exc ∨ H.ρ.face D ∉ H.exc) {p q : ℕ} (hp : p < 17)
    (hq : q < 17) (hpq : p ≠ q)
    (hp1 : H.ρ.fvert D p ∈ H.ρ.faceVerts X) (hp2 : H.ρ.fvert D (p + 1) ∈ H.ρ.faceVerts X)
    (hq1 : H.ρ.fvert D q ∈ H.ρ.faceVerts Y) (hq2 : H.ρ.fvert D (q + 1) ∈ H.ρ.faceVerts Y) : X ≠ Y := by
  intro hXY
  subst hXY
  exact face_two_fedges_false H D hK hX hn hp hq hpq hp1 hp2 hq1 hq2

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.fedge_pos
#print axioms Erdos64.Planar.L9.face_meets_f
#print axioms Erdos64.Planar.L9.face_two_fedges_false
#print axioms Erdos64.Planar.L9.face_ne_of_fpos
