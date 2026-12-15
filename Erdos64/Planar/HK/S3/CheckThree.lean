/-
Erdős Problem 64 for cubic planar graphs: track S3L, a prototype of the engine-refutation
framework. Two clusters of type `(3)` of a face `f` with `9 ≤ |f|` and overlapping paths have
equal face sets.
-/
module

public import Erdos64.Planar.HK.S3.ClusterExample

/-!
# Two triangle clusters with overlapping paths

Let `f` be a face with `9 ≤ |f|` (Hypothesis A of the blueprint, [HK] 600–606). A cluster of type
`(3)` is one triangle on one edge of `f`, with path `P = (f_0, f_1)` (after placing the cluster at
the dart `d`). The lemmas below prove:

* `four_nbrs_false`, `no_cyc4`: the two generic refutations (degree 3, and `noU7` for a 4-cycle).
* `no_skip`: Lemma 1.3 for `f` and a normal face `g` through `f_0` and `f_2` is impossible.
* `tri_aux`: the facts of one `(3)`-cluster (its face, its path, its apex).
* `two_triangles`: two triangles on consecutive edges of `f` are impossible.
* `three_three_overlap`: the main claim.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Generic refutations -/

/-- A vertex of a cubic graph has at most three neighbours: four distinct neighbours give False. -/
theorem four_nbrs_false (H : HK.HKData G) (v a b c d : V) (ha : G.Adj v a) (hb : G.Adj v b)
    (hc : G.Adj v c) (hd : G.Adj v d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have hsub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have h1 : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, had]
  have h2 : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
  have hcard : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hcd]
  have h := Finset.card_le_card hsub
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, H.cubic v] at h
  omega

/-- A cycle `a b c d` of length four contradicts `noU7`. -/
theorem no_cyc4 (H : HK.HKData G) (a b c d : V) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  have hC : Erdos64.IsCyc G.Adj [a, b, c, d] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp [List.nodup_cons, h1, h2, h3, h4, h5, h6]
    · simp [Erdos64.IsPath, hab, hbc, hcd]
    · intro x y hx hy
      simp only [List.head?_cons, Option.some.injEq] at hx
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
      subst hx
      subst hy
      exact hda
  exact H.noU7 _ hC (by simp [HK.U7])

/-- Distinct vertices of a face, given by their indices below the length of the face. -/
theorem fvert_ne (H : HK.HKData G) (d : G.Dart) {i j : ℕ} (hi : i < H.ρ.faceLen (H.ρ.face d))
    (hj : j < H.ρ.faceLen (H.ρ.face d)) (hij : i ≠ j) : H.ρ.fvert d i ≠ H.ρ.fvert d j :=
  fun h => hij (H.ρ.fvert_injOn d (H.faceCycle _) hi hj h)

/-- Lemma 1.3 for a face `f` and a normal face `g ≠ f` that contains `f_0` and `f_2` is
impossible when `|f| ≥ 4`: the two vertices must be consecutive on `f`. -/
theorem no_skip (H : HK.HKData G) (d : G.Dart) (hn : 4 ≤ H.ρ.faceLen (H.ρ.face d))
    (g : H.ρ.Face) (hg : H.Normal g) (hgf : g ≠ H.ρ.face d)
    (h0 : H.ρ.fvert d 0 ∈ H.ρ.faceVerts g) (h2 : H.ρ.fvert d 2 ∈ H.ρ.faceVerts g) : False := by
  have hf0 : H.ρ.fvert d 0 ∈ H.ρ.faceVerts (H.ρ.face d) := H.ρ.fvert_mem_faceVerts_ex d 0
  have hf2 : H.ρ.fvert d 2 ∈ H.ρ.faceVerts (H.ρ.face d) := H.ρ.fvert_mem_faceVerts_ex d 2
  have hne : H.ρ.fvert d 0 ≠ H.ρ.fvert d 2 := fvert_ne H d (by omega) (by omega) (by norm_num)
  obtain ⟨-, hedge, -⟩ := H.lemma13 (H.ρ.face d) g (Ne.symm hgf) (Or.inr hg)
    (H.ρ.fvert d 0) (H.ρ.fvert d 2) hne hf0 hf2 h0 h2
  rw [H.ρ.mem_faceEdges_iff_exists] at hedge
  obtain ⟨j, hj, hjedge⟩ := hedge
  rw [H.ρ.edge_fdart] at hjedge
  rcases Sym2.eq_iff.1 hjedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · have hj0 : j = 0 := H.ρ.fvert_injOn d (H.faceCycle _) hj (by omega) h1
    subst hj0
    have := H.ρ.fvert_injOn d (H.faceCycle _) (by omega : 0 + 1 < H.ρ.faceLen (H.ρ.face d))
      (by omega : 2 < H.ρ.faceLen (H.ρ.face d)) h2'
    omega
  · have hj2 : j = 2 := H.ρ.fvert_injOn d (H.faceCycle _) hj (by omega) h1
    subst hj2
    have := H.ρ.fvert_injOn d (H.faceCycle _) (by omega : 2 + 1 < H.ρ.faceLen (H.ρ.face d))
      (by omega : 0 < H.ρ.faceLen (H.ρ.face d)) h2'
    omega

/-! ### Rotation facts used by the claim -/

/-- Darts of the face of a dart: the index adds up. -/
theorem fdart_fdart (H : HK.HKData G) (d : G.Dart) (j k : ℕ) :
    H.ρ.fdart (H.ρ.fdart d j) k = H.ρ.fdart d (k + j) := by
  unfold RotationSystem.fdart
  rw [← Function.iterate_add_apply]

/-- The face on the other side of the `j`-th edge is not the face of `d`. -/
theorem nbr_ne_face (H : HK.HKData G) (d : G.Dart) (j : ℕ) : H.ρ.nbr d j ≠ H.ρ.face d := by
  intro h
  have hne := H.face_ne_face_symm (H.ρ.fdart d j)
  rw [H.ρ.face_fdart] at hne
  exact hne h.symm

/-- The face on the other side of `(fdart d j)` seen from `fdart d j` is the same as from `d`
(the first edge of the dart `fdart d j` is the `j`-th edge of `d`). -/
theorem nbr_fdart (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.ρ.nbr (H.ρ.fdart d j) 0 = H.ρ.nbr d j := by
  unfold RotationSystem.nbr
  rw [fdart_fdart H d j 0, Nat.zero_add]

/-- The vertex `f_0` lies on the face on the other side of the first edge. -/
theorem fvert_zero_mem_nbr (H : HK.HKData G) (d : G.Dart) :
    H.ρ.fvert d 0 ∈ H.ρ.faceVerts (H.ρ.nbr d 0) :=
  H.ρ.snd_mem_faceVerts (H.ρ.fdart d 0).symm

/-- The vertex `f_2` lies on the face on the other side of the second edge. -/
theorem fvert_two_mem_nbr (H : HK.HKData G) (d : G.Dart) :
    H.ρ.fvert d 2 ∈ H.ρ.faceVerts (H.ρ.nbr d 1) := by
  have h := H.ρ.fst_mem_faceVerts (H.ρ.fdart d 1).symm
  have e : (H.ρ.fdart d 1).symm.fst = H.ρ.fvert d 2 := H.ρ.snd_fdart d 1
  rw [e] at h
  exact h

/-- A dart whose face is not the face of `d`, and whose edge is the first edge of `d`, lies on
the face on the other side of that edge. -/
theorem face_eq_nbr (H : HK.HKData G) (d D : G.Dart) (hD : H.ρ.face D ≠ H.ρ.face d)
    (hedge : (H.ρ.fdart d 0).edge ∈ H.ρ.faceEdges (H.ρ.face D)) :
    H.ρ.face D = H.ρ.nbr d 0 := by
  rcases (H.ρ.mem_faceEdges_iff (H.ρ.fdart d 0) (H.ρ.face D)).1 hedge with h | h
  · exact absurd (h.trans (H.ρ.face_fdart d 0)) hD
  · exact h

/-- Position lemma: if `f_p = f_q` with `p < |f|` and `q ≤ |f|`, then `p = q`, or `q = |f|` and
`p = 0`. -/
theorem idx_of_fvert_eq (H : HK.HKData G) (d : G.Dart) {p q : ℕ}
    (hp : p < H.ρ.faceLen (H.ρ.face d)) (hq : q ≤ H.ρ.faceLen (H.ρ.face d))
    (h : H.ρ.fvert d p = H.ρ.fvert d q) :
    p = q ∨ (q = H.ρ.faceLen (H.ρ.face d) ∧ p = 0) := by
  rcases Nat.lt_or_ge q (H.ρ.faceLen (H.ρ.face d)) with hq' | hq'
  · exact Or.inl (H.ρ.fvert_injOn d (H.faceCycle _) hp hq' h)
  · have hqe : q = H.ρ.faceLen (H.ρ.face d) := le_antisymm hq hq'
    refine Or.inr ⟨hqe, ?_⟩
    rw [hqe, H.ρ.fvert_faceLen] at h
    exact H.ρ.fvert_injOn d (H.faceCycle _) hp (by omega) h

/-- The overlap of two paths of length two on `f` (at `0` and at `a`) forces `a = 0`, `a = 1`
or `a + 1 = |f|`. -/
theorem overlap_cases (H : HK.HKData G) (d : G.Dart) (a : ℕ)
    (hn4 : 4 ≤ H.ρ.faceLen (H.ρ.face d)) (ha : a < H.ρ.faceLen (H.ρ.face d))
    (v : V) (hv1 : v = H.ρ.fvert d 0 ∨ v = H.ρ.fvert d 1)
    (hv2 : v = H.ρ.fvert d (0 + a) ∨ v = H.ρ.fvert d (1 + a)) :
    a = 0 ∨ a = 1 ∨ a + 1 = H.ρ.faceLen (H.ρ.face d) := by
  rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
  · have := idx_of_fvert_eq H d (p := 0) (q := 0 + a) (by omega) (by omega) h
    omega
  · have := idx_of_fvert_eq H d (p := 0) (q := 1 + a) (by omega) (by omega) h
    omega
  · have := idx_of_fvert_eq H d (p := 1) (q := 0 + a) (by omega) (by omega) h
    omega
  · have := idx_of_fvert_eq H d (p := 1) (q := 1 + a) (by omega) (by omega) h
    omega

/-! ### The facts of one triangle cluster -/

/-- The facts of a cluster of type `(3)` (or its mirror) placed at the dart `d`. The data of the
cluster are variables, so that the type can be substituted. -/
theorem tri_aux (H : HK.HKData G) (F : H.ρ.Face) (T : ClusterType) (hn : T.n = 3)
    (hT : T = hk01 ∨ T = hk01.mirror) (d : G.Dart) (hd : H.ρ.face d = F)
    (φ : Fin T.n → V) (dart : Fin T.faces.length → G.Dart)
    (hinj : Function.Injective φ)
    (hpath : ∀ i : Fin T.path.length, φ (T.path.get i) = H.ρ.fvert d i)
    (hface : ∀ m, H.ρ.face (dart m) ≠ F)
    (hlen : ∀ m, H.ρ.faceLen (H.ρ.face (dart m)) = (T.faces.get m).length)
    (hvert : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (dart m) i = φ ((T.faces.get m).get i)) :
    (∃ m : Fin T.faces.length, H.ρ.face (dart m) = H.ρ.nbr d 0) ∧
    (∀ m : Fin T.faces.length, H.ρ.face (dart m) = H.ρ.nbr d 0) ∧
    (∀ x, x ∈ T.path.map φ ↔ x = H.ρ.fvert d 0 ∨ x = H.ρ.fvert d 1) ∧
    (∃ A : V, A ≠ H.ρ.fvert d 0 ∧ A ≠ H.ρ.fvert d 1 ∧ G.Adj A (H.ρ.fvert d 0) ∧
      G.Adj A (H.ρ.fvert d 1) ∧ A ∈ H.ρ.faceVerts (H.ρ.nbr d 0)) := by
  have hfd : ∀ m, H.ρ.face (dart m) ≠ H.ρ.face d := fun m => by rw [hd]; exact hface m
  rcases hT with rfl | rfl
  · -- the type (3): the triangle has vertices `2, 1, 0` in this order
    have hD3 : H.ρ.faceLen (H.ρ.face (dart ⟨0, by decide⟩)) = 3 := by
      rw [hlen]; rfl
    have v0 : H.ρ.fvert (dart ⟨0, by decide⟩) 0 = φ ⟨2, by omega⟩ := hvert _ ⟨0, by decide⟩
    have v1 : H.ρ.fvert (dart ⟨0, by decide⟩) 1 = φ ⟨1, by omega⟩ := hvert _ ⟨1, by decide⟩
    have v2 : H.ρ.fvert (dart ⟨0, by decide⟩) 2 = φ ⟨0, by omega⟩ := hvert _ ⟨2, by decide⟩
    have p0 : φ ⟨0, by omega⟩ = H.ρ.fvert d 0 := hpath ⟨0, by decide⟩
    have p1 : φ ⟨1, by omega⟩ = H.ρ.fvert d 1 := hpath ⟨1, by decide⟩
    have hE : (H.ρ.fdart d 0).edge = (H.ρ.fdart (dart ⟨0, by decide⟩) 1).edge := by
      rw [H.ρ.edge_fdart, H.ρ.edge_fdart]
      change s(H.ρ.fvert d 0, H.ρ.fvert d 1) =
        s(H.ρ.fvert (dart ⟨0, by decide⟩) 1, H.ρ.fvert (dart ⟨0, by decide⟩) 2)
      rw [v1, v2, p0, p1, Sym2.eq_swap]
    have hedge : (H.ρ.fdart d 0).edge ∈ H.ρ.faceEdges (H.ρ.face (dart ⟨0, by decide⟩)) := by
      rw [hE]
      have := H.ρ.edge_mem_faceEdges (H.ρ.fdart (dart ⟨0, by decide⟩) 1)
      rwa [H.ρ.face_fdart] at this
    have hfaceD : H.ρ.face (dart ⟨0, by decide⟩) = H.ρ.nbr d 0 :=
      face_eq_nbr H d _ (hfd _) hedge
    have a01 : G.Adj (H.ρ.fvert (dart ⟨0, by decide⟩) 0) (H.ρ.fvert (dart ⟨0, by decide⟩) 1) :=
      H.ρ.adj_fvert_succ _ 0
    have a12 : G.Adj (H.ρ.fvert (dart ⟨0, by decide⟩) 1) (H.ρ.fvert (dart ⟨0, by decide⟩) 2) :=
      H.ρ.adj_fvert_succ _ 1
    have a20 : G.Adj (H.ρ.fvert (dart ⟨0, by decide⟩) 2) (H.ρ.fvert (dart ⟨0, by decide⟩) 0) := by
      have h3 : H.ρ.fvert (dart ⟨0, by decide⟩) 3 = H.ρ.fvert (dart ⟨0, by decide⟩) 0 := by
        have := H.ρ.fvert_add_len _ 3 hD3 0
        simpa using this
      have := H.ρ.adj_fvert_succ (dart ⟨0, by decide⟩) 2
      rwa [h3] at this
    refine ⟨⟨⟨0, by decide⟩, hfaceD⟩, ?_, ?_, ?_⟩
    · intro m
      obtain ⟨mv, hmv⟩ := m
      have hlen1 : hk01.faces.length = 1 := rfl
      have hmv0 : mv = 0 := by omega
      subst hmv0
      exact hfaceD
    · intro x
      change x ∈ [φ ⟨0, by omega⟩, φ ⟨1, by omega⟩] ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false, p0, p1]
    · refine ⟨φ ⟨2, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← p0]
        intro h
        have := congrArg Fin.val (hinj h)
        simp at this
      · rw [← p1]
        intro h
        have := congrArg Fin.val (hinj h)
        simp at this
      · rw [← p0]
        have := a20.symm
        rw [v0, v2] at this
        exact this
      · rw [← p1]
        have := a01
        rw [v0, v1] at this
        exact this
      · rw [← hfaceD, ← v0]
        exact H.ρ.fvert_mem_faceVerts_ex _ 0
  · -- the mirror of the type (3): the triangle has vertices `0, 1, 2` in this order, and the
    -- path is `1, 0`
    have hD3 : H.ρ.faceLen (H.ρ.face (dart ⟨0, by decide⟩)) = 3 := by
      rw [hlen]; rfl
    have v0 : H.ρ.fvert (dart ⟨0, by decide⟩) 0 = φ ⟨0, by omega⟩ := hvert _ ⟨0, by decide⟩
    have v1 : H.ρ.fvert (dart ⟨0, by decide⟩) 1 = φ ⟨1, by omega⟩ := hvert _ ⟨1, by decide⟩
    have v2 : H.ρ.fvert (dart ⟨0, by decide⟩) 2 = φ ⟨2, by omega⟩ := hvert _ ⟨2, by decide⟩
    have p0 : φ ⟨1, by omega⟩ = H.ρ.fvert d 0 := hpath ⟨0, by decide⟩
    have p1 : φ ⟨0, by omega⟩ = H.ρ.fvert d 1 := hpath ⟨1, by decide⟩
    have hE : (H.ρ.fdart d 0).edge = (H.ρ.fdart (dart ⟨0, by decide⟩) 0).edge := by
      rw [H.ρ.edge_fdart, H.ρ.edge_fdart]
      change s(H.ρ.fvert d 0, H.ρ.fvert d 1) =
        s(H.ρ.fvert (dart ⟨0, by decide⟩) 0, H.ρ.fvert (dart ⟨0, by decide⟩) 1)
      rw [v0, v1, p0, p1, Sym2.eq_swap]
    have hedge : (H.ρ.fdart d 0).edge ∈ H.ρ.faceEdges (H.ρ.face (dart ⟨0, by decide⟩)) := by
      rw [hE]
      exact H.ρ.edge_mem_faceEdges _
    have hfaceD : H.ρ.face (dart ⟨0, by decide⟩) = H.ρ.nbr d 0 :=
      face_eq_nbr H d _ (hfd _) hedge
    have a01 : G.Adj (H.ρ.fvert (dart ⟨0, by decide⟩) 0) (H.ρ.fvert (dart ⟨0, by decide⟩) 1) :=
      H.ρ.adj_fvert_succ _ 0
    have a12 : G.Adj (H.ρ.fvert (dart ⟨0, by decide⟩) 1) (H.ρ.fvert (dart ⟨0, by decide⟩) 2) :=
      H.ρ.adj_fvert_succ _ 1
    have a20 : G.Adj (H.ρ.fvert (dart ⟨0, by decide⟩) 2) (H.ρ.fvert (dart ⟨0, by decide⟩) 0) := by
      have h3 : H.ρ.fvert (dart ⟨0, by decide⟩) 3 = H.ρ.fvert (dart ⟨0, by decide⟩) 0 := by
        have := H.ρ.fvert_add_len _ 3 hD3 0
        simpa using this
      have := H.ρ.adj_fvert_succ (dart ⟨0, by decide⟩) 2
      rwa [h3] at this
    refine ⟨⟨⟨0, by decide⟩, hfaceD⟩, ?_, ?_, ?_⟩
    · intro m
      obtain ⟨mv, hmv⟩ := m
      have hlen1 : hk01.mirror.faces.length = 1 := rfl
      have hmv0 : mv = 0 := by omega
      subst hmv0
      exact hfaceD
    · intro x
      change x ∈ [φ ⟨1, by omega⟩, φ ⟨0, by omega⟩] ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false, p0, p1]
    · refine ⟨φ ⟨2, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← p0]
        intro h
        have := congrArg Fin.val (hinj h)
        simp at this
      · rw [← p1]
        intro h
        have := congrArg Fin.val (hinj h)
        simp at this
      · have := a12.symm
        rw [v1, v2] at this
        rw [← p0]
        exact this
      · have := a20
        rw [v2, v0] at this
        rw [← p1]
        exact this
      · rw [← hfaceD, ← v2]
        exact H.ρ.fvert_mem_faceVerts_ex _ 2

/-! ### Two triangles on consecutive edges -/

/-- Two triangles of `(3)`-clusters on the two consecutive edges `f_0 f_1` and `f_1 f_2` of a face
`F` are impossible. -/
theorem two_triangles (H : HK.HKData G) (F : H.ρ.Face) (d : G.Dart) (hF : H.ρ.face d = F)
    (hn : 4 ≤ H.ρ.faceLen F) (c c' : Cluster H F) (hc : c.d₀ = d)
    (hc' : c'.d₀ = H.ρ.fdart d 1)
    (hT : c.T = hk01 ∨ c.T = hk01.mirror) (hT' : c'.T = hk01 ∨ c'.T = hk01.mirror) : False := by
  have hn4 : 4 ≤ H.ρ.faceLen (H.ρ.face d) := by rw [hF]; exact hn
  have hnT : c.T.n = 3 := by rcases hT with h | h <;> rw [h] <;> rfl
  have hnT' : c'.T.n = 3 := by rcases hT' with h | h <;> rw [h] <;> rfl
  obtain ⟨⟨m0, hm0⟩, -, -, ⟨x, hx0, hx1, hxa0, hxa1, hxF⟩⟩ :=
    tri_aux H F c.T hnT hT c.d₀ c.face_d₀ c.φ c.dart c.inj c.path_eq c.dart_face_ne
      c.dart_len c.dart_vert
  obtain ⟨⟨m1, hm1⟩, -, -, ⟨y, hy1, hy2, hya1, hya2, hyF⟩⟩ :=
    tri_aux H F c'.T hnT' hT' c'.d₀ c'.face_d₀ c'.φ c'.dart c'.inj c'.path_eq c'.dart_face_ne
      c'.dart_len c'.dart_vert
  rw [hc] at hm0 hx0 hx1 hxa0 hxa1 hxF
  rw [hc'] at hm1 hy1 hy2 hya1 hya2 hyF
  have hq1 : H.ρ.fvert (H.ρ.fdart d 1) 0 = H.ρ.fvert d 1 := by
    simp [H.ρ.fvert_fdart]
  have hq2 : H.ρ.fvert (H.ρ.fdart d 1) 1 = H.ρ.fvert d 2 := by
    simp [H.ρ.fvert_fdart]
  rw [hq1] at hy1 hya1
  rw [hq2] at hy2 hya2
  rw [nbr_fdart H d 1] at hm1 hyF
  have hnorm0 : H.Normal (H.ρ.nbr d 0) := by
    apply c.normal_of_mem_faceSet
    rw [← hm0]
    exact c.face_dart_mem_faceSet m0
  have hnorm1 : H.Normal (H.ρ.nbr d 1) := by
    apply c'.normal_of_mem_faceSet
    rw [← hm1]
    exact c'.face_dart_mem_faceSet m1
  have hP0 : H.ρ.fvert d 0 ∈ H.ρ.faceVerts (H.ρ.nbr d 0) := fvert_zero_mem_nbr H d
  have hP2 : H.ρ.fvert d 2 ∈ H.ρ.faceVerts (H.ρ.nbr d 1) := fvert_two_mem_nbr H d
  -- the apex of `c` is not `f_2`, and the apex of `c'` is not `f_0` (Lemma 1.3)
  have hx2 : x ≠ H.ρ.fvert d 2 := by
    intro hx
    exact no_skip H d hn4 (H.ρ.nbr d 0) hnorm0 (nbr_ne_face H d 0) hP0 (hx ▸ hxF)
  have hy0 : y ≠ H.ρ.fvert d 0 := by
    intro hy
    exact no_skip H d hn4 (H.ρ.nbr d 1) hnorm1 (nbr_ne_face H d 1) (hy ▸ hyF) hP2
  have hd02 : H.ρ.fvert d 0 ≠ H.ρ.fvert d 2 := fvert_ne H d (by omega) (by omega) (by norm_num)
  have hd01 : H.ρ.fvert d 0 ≠ H.ρ.fvert d 1 := fvert_ne H d (by omega) (by omega) (by norm_num)
  have hd21 : H.ρ.fvert d 2 ≠ H.ρ.fvert d 1 := fvert_ne H d (by omega) (by omega) (by norm_num)
  by_cases hxy : x = y
  · -- the common apex gives the 4-cycle `f_0 x f_2 f_1`
    subst hxy
    exact no_cyc4 H (H.ρ.fvert d 0) x (H.ρ.fvert d 2) (H.ρ.fvert d 1) hxa0.symm hya2
      (H.ρ.adj_fvert_succ d 1).symm (H.ρ.adj_fvert_succ d 0).symm
      (Ne.symm hx0) hd02 hd01 hx2 hx1 hd21
  · -- otherwise `f_1` has four distinct neighbours `f_0, f_2, x, y`
    exact four_nbrs_false H (H.ρ.fvert d 1) (H.ρ.fvert d 0) (H.ρ.fvert d 2) x y
      (H.ρ.adj_fvert_succ d 0).symm (H.ρ.adj_fvert_succ d 1) hxa1.symm hya1.symm
      hd02 (Ne.symm hx0) (Ne.symm hy0) (Ne.symm hx2) (Ne.symm hy2) hxy

/-! ### The claim -/

/-- Two clusters of type `(3)` of a face `f` with `9 ≤ |f|` and a common path vertex have equal
face sets. -/
theorem three_three_overlap (H : HK.HKData G) (f : H.ρ.Face) (hf : 9 ≤ H.ρ.faceLen f)
    (c1 c2 : Cluster H f) (h1 : c1.T = hk01 ∨ c1.T = hk01.mirror)
    (h2 : c2.T = hk01 ∨ c2.T = hk01.mirror)
    (hov : ∃ v, v ∈ c1.pathVerts ∧ v ∈ c2.pathVerts) : c1.faceSet = c2.faceSet := by
  have hn4 : 4 ≤ H.ρ.faceLen (H.ρ.face c1.d₀) := by rw [c1.face_d₀]; omega
  have hn1 : c1.T.n = 3 := by rcases h1 with h | h <;> rw [h] <;> rfl
  have hn2 : c2.T.n = 3 := by rcases h2 with h | h <;> rw [h] <;> rfl
  have hd1 : H.ρ.face c1.d₀ = f := c1.face_d₀
  obtain ⟨a, ha, hadef⟩ := H.ρ.exists_fdart_eq c1.d₀ (c2.face_d₀.trans hd1.symm)
  obtain ⟨⟨m1, hm1⟩, hall1, hpath1, -⟩ :=
    tri_aux H f c1.T hn1 h1 c1.d₀ hd1 c1.φ c1.dart c1.inj c1.path_eq c1.dart_face_ne
      c1.dart_len c1.dart_vert
  obtain ⟨⟨m2, hm2⟩, hall2, hpath2, -⟩ :=
    tri_aux H f c2.T hn2 h2 c2.d₀ c2.face_d₀ c2.φ c2.dart c2.inj c2.path_eq c2.dart_face_ne
      c2.dart_len c2.dart_vert
  obtain ⟨v, hv1, hv2⟩ := hov
  have hv1' := (hpath1 v).1 hv1
  have hv2' := (hpath2 v).1 hv2
  rw [← hadef, H.ρ.fvert_fdart, H.ρ.fvert_fdart] at hv2'
  rcases overlap_cases H c1.d₀ a hn4 ha v hv1' hv2' with rfl | rfl | hlast
  · -- the first edges agree: the two triangles are the same face
    have hc2 : c2.d₀ = c1.d₀ := by
      rw [H.ρ.fdart_zero] at hadef
      exact hadef.symm
    have key1 : ∀ g, g ∈ c1.faceSet ↔ g = H.ρ.nbr c1.d₀ 0 := by
      intro g
      constructor
      · intro hg
        obtain ⟨m, hm⟩ := (c1.mem_faceSet_iff g).1 hg
        rw [← hm]
        exact hall1 m
      · rintro rfl
        exact (c1.mem_faceSet_iff _).2 ⟨m1, hm1⟩
    have key2 : ∀ g, g ∈ c2.faceSet ↔ g = H.ρ.nbr c2.d₀ 0 := by
      intro g
      constructor
      · intro hg
        obtain ⟨m, hm⟩ := (c2.mem_faceSet_iff g).1 hg
        rw [← hm]
        exact hall2 m
      · rintro rfl
        exact (c2.mem_faceSet_iff _).2 ⟨m2, hm2⟩
    ext g
    rw [key1 g, key2 g, hc2]
  · -- the second edges agree (`f_1 f_2` against `f_0 f_1`): impossible
    exfalso
    exact two_triangles H f c1.d₀ hd1 (by omega) c1 c2 rfl hadef.symm h1 h2
  · -- the first edge of `c1` is the second edge of `c2`: impossible
    exfalso
    have hfl : 1 + a = H.ρ.faceLen (H.ρ.face c1.d₀) := by omega
    have hc1 : c1.d₀ = H.ρ.fdart c2.d₀ 1 := by
      rw [← hadef, fdart_fdart H c1.d₀ a 1, hfl, H.ρ.fdart_faceLen]
    exact two_triangles H f c2.d₀ c2.face_d₀ (by omega) c2 c1 rfl hc1 h2 h1

end Erdos64.Planar.HK.S3
