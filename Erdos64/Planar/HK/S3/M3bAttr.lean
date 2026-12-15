/-
Erdős Problem 64 for cubic planar graphs: the attribution step of M-3 (b), no link at a vertex of `f` off the paths
(agent M3).
-/
module

public import Erdos64.Planar.HK.S3.M2ChainCore

/-!
# M-3 (b): attribution of a link to a path of `Π_f`

Setting. A link enters `f` at a vertex `u` of `f` from a sender face `s` through the edge `u v`, `v ∈ s`. The two
faces at `u` other than `f` are two `6`-faces `h_a`, `h_b` at `v`, and `s` is vertex-disjoint from `f`. The closure
`c0` of `s` (a cluster of type 22, 36 or 25, built elsewhere) contains `s`, `h_a`, `h_b` and has `u` on its path.

`m3b_attr`: for every cluster `c` of `f` with `F(c0) ⊆ F(c)`, `u` is a path vertex of `c`, or `s` is a `5`-face and
the type of `c` has at most `6` faces. The proof reads the faces `s`, `h_a`, `h_b` in the type of `c` and calls one
finite check over the 72 oriented types (`m3bCheck`, `decide +kernel`). Each failure of the plain attribution is
excluded by M-2 facts: an off-path vertex on a face with a path vertex is not on `f` (`m2_offRow_absurd`, Lemma 1.3),
a vertex on three faces of the type is not on `f` (`m2_inner_absurd`). The check leaves only key 25 (the 5-top,
`(a, b) = (15, 10), (12, 11)`), where the type has 6 faces.

`m3b_exists_piF`: in that last case `F(c) = F(c0)` by a count (`c0` has 6 faces), so `c0` itself is in `Π_f`. So
`u` is a path vertex of some cluster of `Π_f`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The type check -/

/-- **The type check of M-3 (b).** For every face `ms` of length `3` or `5` with no path vertex (unless it has
length `5` and the type has at most `6` faces), every vertex `b` of `ms`, every two other faces `ma ≠ mb` of length
`6` at `b`, and every vertex `a ≠ b` of `ma` on `mb`: `a` is on the path, or `m2OffRow T a`, or `m2Inner T a`. -/
def m3bCheck (T : ClusterType) : Bool :=
  (List.finRange T.faces.length).all fun ms =>
    (decide ((T.faces.get ms).length ≠ 3) && decide ((T.faces.get ms).length ≠ 5)) ||
    ((T.path.any fun p => decide (p ∈ T.faces.get ms)) ||
    ((decide ((T.faces.get ms).length = 5) && decide (T.faces.length ≤ 6)) ||
    ((T.faces.get ms).all fun b =>
      (List.finRange T.faces.length).all fun ma =>
        decide (ma = ms) || (decide ((T.faces.get ma).length ≠ 6) || (decide (b ∉ T.faces.get ma) ||
        ((List.finRange T.faces.length).all fun mb =>
          decide (mb = ms) || (decide (mb = ma) || (decide ((T.faces.get mb).length ≠ 6) ||
          (decide (b ∉ T.faces.get mb) ||
          ((T.faces.get ma).all fun a =>
            decide (a = b) || (decide (a ∉ T.faces.get mb) || (decide (a ∈ T.path) ||
              (m2OffRow T a || m2Inner T a)))))))))))))

theorem m3bCheck_all : ∀ X ∈ orientedTypes, m3bCheck X = true := by decide +kernel

theorem m3bCheck_spec {T : ClusterType} (h : m3bCheck T = true) {ms ma mb : Fin T.faces.length}
    (hsa : ms ≠ ma) (hsb : ms ≠ mb) (hab : ma ≠ mb)
    (hls : (T.faces.get ms).length = 3 ∨ (T.faces.get ms).length = 5)
    (hnp : ∀ p ∈ T.path, p ∉ T.faces.get ms)
    (hla : (T.faces.get ma).length = 6) (hlb : (T.faces.get mb).length = 6)
    {a b : Fin T.n} (hbs : b ∈ T.faces.get ms) (hba : b ∈ T.faces.get ma) (hbb : b ∈ T.faces.get mb)
    (haa : a ∈ T.faces.get ma) (hamb : a ∈ T.faces.get mb) (hne : a ≠ b) :
    a ∈ T.path ∨ m2OffRow T a = true ∨ m2Inner T a = true ∨
      ((T.faces.get ms).length = 5 ∧ T.faces.length ≤ 6) := by
  unfold m3bCheck at h
  rw [List.all_eq_true] at h
  have h1 := h ms (List.mem_finRange ms)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at h1
  rcases h1 with ⟨h3, h5⟩ | ⟨p, hp, hpF⟩ | hexc | h1
  · rcases hls with hls | hls
    · exact absurd hls h3
    · exact absurd hls h5
  · exact absurd hpF (hnp p hp)
  · exact Or.inr (Or.inr (Or.inr hexc))
  · rcases h1 b hbs ma (List.mem_finRange ma) with h2 | h2 | h2 | h2
    · exact absurd h2.symm hsa
    · exact absurd hla h2
    · exact absurd hba h2
    · rcases h2 mb (List.mem_finRange mb) with h3 | h3 | h3 | h3 | h3
      · exact absurd h3.symm hsb
      · exact absurd h3.symm hab
      · exact absurd hlb h3
      · exact absurd hbb h3
      · rcases h3 a haa with h4 | h4 | h4 | h4 | h4
        · exact absurd h4 hne
        · exact absurd hamb h4
        · exact Or.inl h4
        · exact Or.inr (Or.inl h4)
        · exact Or.inr (Or.inr (Or.inl h4))

/-! ### The attribution core -/

/-- **The attribution core of M-3 (b).** Let `c0`, `c` be clusters of `f` (`|f| ≥ 4`) with `F(c0) ⊆ F(c)`. In
`c0` let `ms`, `ma`, `mb` be three distinct faces, `ma` and `mb` of length `6`, `ms` of length `3` or `5` and
vertex-disjoint from `f`; let `b0` lie on all three, and `a0 ≠ b0` on `ma` and `mb`, with `φ0 a0` on `f`. Then
`φ0 a0` is a path vertex of `c`, or `ms` has length `5` and the type of `c` has at most `6` faces. -/
theorem m3b_attr {H : HK.HKData G} {f : H.ρ.Face} (c0 c : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    (hsub : c0.faceSet ⊆ c.faceSet) {ms ma mb : Fin c0.T.faces.length}
    (hsa : ms ≠ ma) (hsb : ms ≠ mb) (hab : ma ≠ mb)
    (hls : (c0.T.faces.get ms).length = 3 ∨ (c0.T.faces.get ms).length = 5)
    (hla : (c0.T.faces.get ma).length = 6) (hlb : (c0.T.faces.get mb).length = 6)
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (c0.dart ms))) (H.ρ.faceVerts f))
    {a0 b0 : Fin c0.T.n} (hb0s : b0 ∈ c0.T.faces.get ms) (hb0a : b0 ∈ c0.T.faces.get ma)
    (hb0b : b0 ∈ c0.T.faces.get mb) (ha0a : a0 ∈ c0.T.faces.get ma) (ha0b : a0 ∈ c0.T.faces.get mb)
    (hne : a0 ≠ b0) (hu : c0.φ a0 ∈ H.ρ.faceVerts f) :
    c0.φ a0 ∈ c.pathVerts ∨ ((c0.T.faces.get ms).length = 5 ∧ c.T.faces.length ≤ 6) := by
  -- the three faces in the type of `c`
  obtain ⟨ms', hms'⟩ := (c.mem_faceSet_iff _).1 (hsub (c0.face_dart_mem_faceSet ms))
  obtain ⟨ma', hma'⟩ := (c.mem_faceSet_iff _).1 (hsub (c0.face_dart_mem_faceSet ma))
  obtain ⟨mb', hmb'⟩ := (c.mem_faceSet_iff _).1 (hsub (c0.face_dart_mem_faceSet mb))
  have hinj0 := c0.dart_face_injective
  have hsa' : ms' ≠ ma' := by
    intro h
    subst h
    exact hsa (hinj0 (hms'.symm.trans hma'))
  have hsb' : ms' ≠ mb' := by
    intro h
    subst h
    exact hsb (hinj0 (hms'.symm.trans hmb'))
  have hab' : ma' ≠ mb' := by
    intro h
    subst h
    exact hab (hinj0 (hma'.symm.trans hmb'))
  -- the lengths
  have hls' : (c.T.faces.get ms').length = 3 ∨ (c.T.faces.get ms').length = 5 := by
    rw [← c.dart_len ms', hms', c0.dart_len ms]
    exact hls
  have hla' : (c.T.faces.get ma').length = 6 := by
    rw [← c.dart_len ma', hma', c0.dart_len ma]
    exact hla
  have hlb' : (c.T.faces.get mb').length = 6 := by
    rw [← c.dart_len mb', hmb', c0.dart_len mb]
    exact hlb
  -- `ms'` has no path vertex: its face is disjoint from `f`
  have hnp : ∀ p ∈ c.T.path, p ∉ c.T.faces.get ms' := by
    intro p hp hpF
    have h1 : c.φ p ∈ H.ρ.faceVerts f := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
      rw [← hi]
      exact c.pathVerts_mem i
    have h2 : c.φ p ∈ H.ρ.faceVerts (H.ρ.face (c0.dart ms)) := by
      rw [← hms']
      exact (c.mem_face_iff ms' p).1 hpF
    exact Finset.disjoint_left.1 hdisj h2 h1
  -- the preimages of `u = φ0 a0` and `v = φ0 b0`
  have hua : c0.φ a0 ∈ H.ρ.faceVerts (H.ρ.face (c.dart ma')) := by
    rw [hma']
    exact (c0.mem_face_iff ma a0).1 ha0a
  obtain ⟨a, ha, hφa⟩ := m2_preimage c ma' hua
  have hamb : a ∈ c.T.faces.get mb' := by
    rw [c.mem_face_iff mb' a, hφa, hmb']
    exact (c0.mem_face_iff mb a0).1 ha0b
  have hvs : c0.φ b0 ∈ H.ρ.faceVerts (H.ρ.face (c.dart ms')) := by
    rw [hms']
    exact (c0.mem_face_iff ms b0).1 hb0s
  obtain ⟨b, hb, hφb⟩ := m2_preimage c ms' hvs
  have hba : b ∈ c.T.faces.get ma' := by
    rw [c.mem_face_iff ma' b, hφb, hma']
    exact (c0.mem_face_iff ma b0).1 hb0a
  have hbb : b ∈ c.T.faces.get mb' := by
    rw [c.mem_face_iff mb' b, hφb, hmb']
    exact (c0.mem_face_iff mb b0).1 hb0b
  have hne' : a ≠ b := by
    intro h
    apply hne
    apply c0.inj
    rw [← hφa, ← hφb, h]
  have haf : c.φ a ∈ H.ρ.faceVerts f := by
    rw [hφa]
    exact hu
  rcases m3bCheck_spec (m3bCheck_all c.T c.mem) hsa' hsb' hab' hls' hnp hla' hlb' hb hba hbb ha hamb
      hne' with hP | hO | hI | ⟨h5, h6⟩
  · left
    rw [← hφa]
    show c.φ a ∈ c.T.path.map c.φ
    exact List.mem_map.2 ⟨a, hP, rfl⟩
  · exact (m2_offRow_absurd c h4 hO haf).elim
  · exact (m2_inner_absurd c hI haf).elim
  · right
    refine ⟨?_, h6⟩
    rw [← c0.dart_len ms, ← hms', c.dart_len ms']
    exact h5

/-! ### The `Π_f` finish -/

/-- The face set of a cluster has as many faces as its type. -/
theorem m3b_card_faceSet {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    c.faceSet.card = c.T.faces.length := by
  unfold Cluster.faceSet
  rw [Finset.card_image_of_injective _ c.dart_face_injective, Finset.card_univ, Fintype.card_fin]

/-- **The `Π_f` finish of M-3 (b).** Let `c0` be a cluster of `f` (`|f| ≥ 4`) with the data of `m3b_attr`, `a0`
a path vertex of `c0`, and, if `ms` has length `5`, at least `6` faces. Then `φ0 a0` is a path vertex of a cluster
of `Π_f`. -/
theorem m3b_exists_piF {H : HK.HKData G} {f : H.ρ.Face} (c0 : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    {ms ma mb : Fin c0.T.faces.length}
    (hsa : ms ≠ ma) (hsb : ms ≠ mb) (hab : ma ≠ mb)
    (hls : (c0.T.faces.get ms).length = 3 ∨ (c0.T.faces.get ms).length = 5)
    (hla : (c0.T.faces.get ma).length = 6) (hlb : (c0.T.faces.get mb).length = 6)
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (c0.dart ms))) (H.ρ.faceVerts f))
    {a0 b0 : Fin c0.T.n} (hb0s : b0 ∈ c0.T.faces.get ms) (hb0a : b0 ∈ c0.T.faces.get ma)
    (hb0b : b0 ∈ c0.T.faces.get mb) (ha0a : a0 ∈ c0.T.faces.get ma) (ha0b : a0 ∈ c0.T.faces.get mb)
    (hne : a0 ≠ b0) (ha0P : a0 ∈ c0.T.path)
    (hcard : (c0.T.faces.get ms).length = 5 → 6 ≤ c0.T.faces.length) :
    ∃ c ∈ PiF H f, c0.φ a0 ∈ c.pathVerts := by
  have hu0 : c0.φ a0 ∈ c0.pathVerts := by
    show c0.φ a0 ∈ c0.T.path.map c0.φ
    exact List.mem_map.2 ⟨a0, ha0P, rfl⟩
  have hu : c0.φ a0 ∈ H.ρ.faceVerts f := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha0P
    rw [← hi]
    exact c0.pathVerts_mem i
  obtain ⟨c, hc, hsub⟩ := exists_mem_piF H f c0
  rcases m3b_attr c0 c h4 hsub hsa hsb hab hls hla hlb hdisj hb0s hb0a hb0b ha0a ha0b hne hu with
    h | ⟨h5, h6⟩
  · exact ⟨c, hc, h⟩
  · refine ⟨c0, ?_, hu0⟩
    have hc2 : ∀ c'' : Cluster H f, c.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c.faceSet := hc
    have h0 := m3b_card_faceSet c0
    have h1 := m3b_card_faceSet c
    have h6' := hcard h5
    have heq : c0.faceSet = c.faceSet :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    show ∀ c'' : Cluster H f, c0.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c0.faceSet
    intro c'' h''
    rw [heq] at h'' ⊢
    exact hc2 c'' h''

#print axioms m3bCheck_all
#print axioms m3b_attr
#print axioms m3b_exists_piF

end Erdos64.Planar.HK.S3.Tree
