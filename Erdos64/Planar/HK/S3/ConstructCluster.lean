/-
Erdős Problem 64 for cubic planar graphs: track S3I, constructed clusters.
-/
module

public import Erdos64.Planar.HK.S3.ClusterExample

/-!
# Constructed clusters from anchors

`mkCluster` builds a `Cluster H f` from anchors. Type vertex `v` is the vertex `fvert (A v) (k v)`
of an explicit dart `A v`, at index `k v`. Internal face `m` is carried by an explicit dart `B m`.
The arguments of `mkCluster` are the obligations of `Cluster`: injectivity, the path, the faces
and the vertex equalities of the internal faces.

Vertex equalities on one face are `Nat` congruences. These lemmas turn them into arithmetic:

* `fvert_add_mul_faceLen`: a shift of the index by a multiple of the length does not move a vertex.
* `fvert_eq_iff_mod`: two indices of one dart give the same vertex if and only if they agree modulo
  the length of the face.
* `fvert_fdart_eq_iff`: the same for the darts `fdart E s` and `fdart E s'` of one face.

* `not_ssubset_of_mem_piF`: a cluster of `PiF` has no strictly larger face set.
* `exists_cluster_three_mk`: the cluster of type `(3)` of `ClusterExample.lean`, built with
  `mkCluster`. It is a test of the constructor.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A shift of the index by a multiple of the length of the face does not move the vertex. -/
theorem fvert_add_mul_faceLen (H : HK.HKData G) (E : G.Dart) (j k : ℕ) :
    H.ρ.fvert E (j + H.ρ.faceLen (H.ρ.face E) * k) = H.ρ.fvert E j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, H.ρ.fvert_add_faceLen E, ih]

/-- Two indices of one dart give the same vertex if and only if they agree modulo the length of
the face. -/
theorem fvert_eq_iff_mod (H : HK.HKData G) (E : G.Dart) (a b : ℕ) :
    H.ρ.fvert E a = H.ρ.fvert E b ↔
      a % H.ρ.faceLen (H.ρ.face E) = b % H.ρ.faceLen (H.ρ.face E) := by
  have hL : 0 < H.ρ.faceLen (H.ρ.face E) := H.ρ.faceLen_pos E
  have key : ∀ x : ℕ, H.ρ.fvert E x = H.ρ.fvert E (x % H.ρ.faceLen (H.ρ.face E)) := by
    intro x
    conv_lhs => rw [← Nat.mod_add_div x (H.ρ.faceLen (H.ρ.face E))]
    rw [fvert_add_mul_faceLen]
  constructor
  · intro h
    rw [key a, key b] at h
    exact H.ρ.fvert_injOn E (H.faceCycle _) (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) h
  · intro h
    rw [key a, key b, h]

/-- Two positions of the darts `fdart E s` and `fdart E s'` of one face have the same vertex if and
only if the indices `a + s` and `b + s'` agree modulo the length of the face. -/
theorem fvert_fdart_eq_iff (H : HK.HKData G) (E : G.Dart) (s a s' b : ℕ) :
    H.ρ.fvert (H.ρ.fdart E s) a = H.ρ.fvert (H.ρ.fdart E s') b ↔
      (a + s) % H.ρ.faceLen (H.ρ.face E) = (b + s') % H.ρ.faceLen (H.ρ.face E) := by
  rw [H.ρ.fvert_fdart, H.ρ.fvert_fdart, fvert_eq_iff_mod]

/-- Build a cluster of `f` from anchors. Type vertex `v` is the vertex `fvert (A v) (k v)`, and
internal face `m` is carried by the dart `B m`. The hypotheses are the obligations of `Cluster`. -/
noncomputable def mkCluster (H : HK.HKData G) (f : H.ρ.Face) (T : ClusterType)
    (hT : T ∈ orientedTypes) (d₀ : G.Dart) (hd₀ : H.ρ.face d₀ = f)
    (A : Fin T.n → G.Dart) (k : Fin T.n → ℕ)
    (hinj : Function.Injective fun v => H.ρ.fvert (A v) (k v))
    (hpath : ∀ i : Fin T.path.length,
      H.ρ.fvert (A (T.path.get i)) (k (T.path.get i)) = H.ρ.fvert d₀ i)
    (B : Fin T.faces.length → G.Dart)
    (hne : ∀ m, H.ρ.face (B m) ≠ f)
    (hlen : ∀ m, H.ρ.faceLen (H.ρ.face (B m)) = (T.faces.get m).length)
    (hvert : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (B m) i = H.ρ.fvert (A ((T.faces.get m).get i)) (k ((T.faces.get m).get i))) :
    Cluster H f where
  T := T
  mem := hT
  d₀ := d₀
  face_d₀ := hd₀
  φ := fun v => H.ρ.fvert (A v) (k v)
  inj := hinj
  path_eq := hpath
  dart := B
  dart_face_ne := hne
  dart_len := hlen
  dart_vert := hvert

/-- A cluster of `PiF` has no strictly larger face set: membership in `PiF` forbids it. -/
theorem not_ssubset_of_mem_piF {H : HK.HKData G} {f : H.ρ.Face} {c c' : Cluster H f}
    (hc : c ∈ PiF H f) (hsub : c.faceSet ⊂ c'.faceSet) : False := by
  have hc' : ∀ c'' : Cluster H f, c.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c.faceSet := hc
  obtain ⟨h1, h2⟩ := Finset.ssubset_iff_subset_ne.1 hsub
  exact h2 (Finset.Subset.antisymm h1 (hc' c' h1))

/-- The cluster of type `(3)` on the first edge of `f`, built with `mkCluster`. The apex is the
vertex `fvert dm 2` of the triangle `dm`. -/
theorem exists_cluster_three_mk (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 3) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk01 ∧ c.faceSet = {H.ρ.nbr d₀ 0} := by
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  have hfm : H.ρ.nbr d₀ 0 = H.ρ.face dm := by rw [hdm]; rfl
  rw [hfm] at h3 ⊢
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 3 := h3
  have h0 : H.ρ.fvert dm 0 = H.ρ.fvert d₀ 1 := by
    rw [hdm]; exact H.ρ.fvert_symm_zero d₀ 0
  have h1 : H.ρ.fvert dm 1 = H.ρ.fvert d₀ 0 := by
    rw [hdm]; exact H.ρ.fvert_symm_one d₀ 0
  have hne : H.ρ.face d₀ ≠ H.ρ.face dm := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 0)
    rw [H.ρ.face_fdart] at h
    rw [hdm]
    exact h
  have hA : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 :=
    ne_fvert (H := H) d₀ _ rfl (by have := H.three_le_faceLen (H.ρ.face d₀); omega)
      (by have := H.three_le_faceLen (H.ρ.face d₀); omega) (by norm_num)
  have hz0 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 0 := by
    rw [← h1]
    exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
  have hz1 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 1 := by
    rw [← h0]
    exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
  refine ⟨mkCluster H (H.ρ.face d₀) hk01 (by simp [orientedTypes, typeList]) d₀ rfl
    ![d₀, d₀, H.ρ.fdart dm 2] ![0, 1, 0] ?_ ?_ (fun _ => H.ρ.fdart dm 2) ?_ ?_ ?_, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij hA
      | exact absurd hij hA.symm
      | exact absurd hij hz0
      | exact absurd hij hz0.symm
      | exact absurd hij hz1
      | exact absurd hij hz1.symm
  · intro i
    fin_cases i <;> rfl
  · intro m
    rw [H.ρ.face_fdart]
    exact hne.symm
  · intro m
    rw [H.ρ.face_fdart, hlen]
    fin_cases m
    rfl
  · intro m i
    fin_cases m
    fin_cases i
    · rfl
    · change H.ρ.fvert (H.ρ.fdart dm 2) 1 = H.ρ.fvert d₀ 1
      rw [← h0, H.ρ.fvert_fdart]
      exact (fvert_eq_iff_mod H dm (1 + 2) 0).2 (by rw [hlen])
    · change H.ρ.fvert (H.ρ.fdart dm 2) 2 = H.ρ.fvert d₀ 0
      rw [← h1, H.ρ.fvert_fdart]
      exact (fvert_eq_iff_mod H dm (2 + 2) 1).2 (by rw [hlen])
  · change Finset.univ.image (fun _ : Fin hk01.faces.length => H.ρ.face (H.ρ.fdart dm 2)) =
      {H.ρ.face dm}
    rw [Finset.image_const ⟨⟨0, by decide⟩, Finset.mem_univ _⟩, H.ρ.face_fdart]

end Erdos64.Planar.HK.S3
