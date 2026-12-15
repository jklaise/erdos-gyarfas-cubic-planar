/-
Erdős Problem 64 for cubic planar graphs: path separation for clusters with one face set (Track LGI).
-/
module

public import Erdos64.Planar.HK.S3.TdxBridge
public import Erdos64.Planar.HK.S3.TdxNoContact

/-!
# Path separation

`lgi_pathSub`: let `c`, `c'` be two clusters of a face `f` with `|f| ≥ 4`, with `F(c) ⊆ F(c')` and a common path
vertex. Then every path vertex of `c` is a path vertex of `c'`. With `F(c) = F(c')` this is the named input `CnsPathSep`
of `Top/CnsLarge.lean` (`lgi_cnsPathSep`, `Top/LgiPathSepTop.lean`). No face-structure map is built and no finite check
over pairs of types is needed. Two facts about the 72 oriented types are checked by `decide +kernel`:

* `lgiPathEdgeFace`: every path edge `p_j p_{j+1}` lies on a face of the type;
* `lgiPathFaceRow`: every face that contains a path vertex `p_j` also contains `p_{j-1}` or `p_{j+1}`.

The step (`lgi_edge_transfer`): a path edge `u v` of `c` lies on a face `R` of `c` (first fact), `R` is a face of `c'`
(face sets), and if `u` is a path vertex `p'_j` of `c'`, then `R` contains `p'_{j±1}` (second fact). A face of a cluster
is normal and is not `f`, so by Lemma 1.3 it carries no three distinct vertices of `f` (`lgi_face_three`). So `v` is
the path neighbour `p'_{j±1}`. The common path vertex starts a walk along the path of `c` in both directions.

The common path vertex is needed: for key 25 two clusters with one face set can have disjoint paths.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Two facts about the types -/

/-- Every face that contains a path vertex `p_j` also contains `p_{j-1}` or `p_{j+1}`. -/
def lgiPathFaceRow (T : ClusterType) : Bool :=
  T.faces.all fun F => (List.finRange T.path.length).all fun j =>
    !(F.contains (T.path.get j)) ||
      (List.finRange T.path.length).any fun j' =>
        (decide (j'.val + 1 = j.val) || decide (j.val + 1 = j'.val)) && F.contains (T.path.get j')

/-- Every path edge `p_j p_{j+1}` lies on a face. -/
def lgiPathEdgeFace (T : ClusterType) : Bool :=
  (List.finRange T.path.length).all fun j =>
    (List.finRange T.path.length).all fun j' =>
      !(decide (j.val + 1 = j'.val)) ||
        T.faces.any fun F => F.contains (T.path.get j) && F.contains (T.path.get j')

theorem lgi_pathFaceRow_all : ∀ X ∈ orientedTypes, lgiPathFaceRow X = true := by decide +kernel

theorem lgi_pathEdgeFace_all : ∀ X ∈ orientedTypes, lgiPathEdgeFace X = true := by decide +kernel

theorem lgiPathFaceRow_spec {T : ClusterType} (h : lgiPathFaceRow T = true) {F : List (Fin T.n)}
    (hF : F ∈ T.faces) (j : Fin T.path.length) (hj : T.path.get j ∈ F) :
    ∃ j' : Fin T.path.length, (j'.val + 1 = j.val ∨ j.val + 1 = j'.val) ∧ T.path.get j' ∈ F := by
  unfold lgiPathFaceRow at h
  rw [List.all_eq_true] at h
  have h1 := h F hF
  simp only [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | ⟨j', -, h3, h4⟩
  · have hc : F.contains (T.path.get j) = true := List.contains_iff_mem.2 hj
    rw [hc] at h2
    exact absurd h2 (by decide)
  · exact ⟨j', h3, List.contains_iff_mem.1 h4⟩

theorem lgiPathEdgeFace_spec {T : ClusterType} (h : lgiPathEdgeFace T = true) (j j' : Fin T.path.length)
    (hjj : j.val + 1 = j'.val) : ∃ F ∈ T.faces, T.path.get j ∈ F ∧ T.path.get j' ∈ F := by
  unfold lgiPathEdgeFace at h
  rw [List.all_eq_true] at h
  have h1 := h j (List.mem_finRange j)
  simp only [List.all_eq_true] at h1
  have h2 := h1 j' (List.mem_finRange j')
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h2
  rcases h2 with h2 | ⟨F, hF, h3, h4⟩
  · simp [hjj] at h2
  · exact ⟨F, hF, List.contains_iff_mem.1 h3, List.contains_iff_mem.1 h4⟩

/-! ### No three vertices of `f` on a face of a cluster -/

/-- Two distinct vertices of `f` on a face of the cluster are consecutive on `f` (Lemma 1.3). Positions are read
from the start dart `c.d₀`. -/
theorem lgi_adj_pos {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : Fin c.T.faces.length)
    {p q : ℕ} (hp : p < H.ρ.faceLen f) (hq : q < H.ρ.faceLen f) (hpq : p ≠ q)
    (hpR : H.ρ.fvert c.d₀ p ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)))
    (hqR : H.ρ.fvert c.d₀ q ∈ H.ρ.faceVerts (H.ρ.face (c.dart m))) :
    q = (p + 1) % H.ρ.faceLen f ∨ p = (q + 1) % H.ρ.faceLen f := by
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hp' : p < H.ρ.faceLen (H.ρ.face c.d₀) := by rw [hL]; exact hp
  have hq' : q < H.ρ.faceLen (H.ρ.face c.d₀) := by rw [hL]; exact hq
  have hne : H.ρ.fvert c.d₀ p ≠ H.ρ.fvert c.d₀ q :=
    fun h => hpq (H.ρ.fvert_injOn c.d₀ (H.faceCycle _) hp' hq' h)
  have hRf : H.ρ.face (c.dart m) ≠ H.ρ.face c.d₀ := by
    rw [c.face_d₀]
    exact c.dart_face_ne m
  have hnorm : H.Normal (H.ρ.face (c.dart m)) :=
    c.normal_of_mem_faceSet (c.face_dart_mem_faceSet m)
  obtain ⟨-, -, he⟩ := H.lemma13 _ _ hRf (Or.inl hnorm) _ _ hne hpR hqR
    (H.ρ.fvert_mem_faceVerts_ex c.d₀ p) (H.ρ.fvert_mem_faceVerts_ex c.d₀ q)
  have := adj_pos_of_edge H c.d₀ hp' hq' he
  rw [hL] at this
  exact this

/-- **No three vertices of `f` on a face of a cluster**, when `|f| ≥ 4`. -/
theorem lgi_face_three {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    (m : Fin c.T.faces.length) {p1 p2 p3 : ℕ} (h1 : p1 < H.ρ.faceLen f) (h2 : p2 < H.ρ.faceLen f)
    (h3 : p3 < H.ρ.faceLen f) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1R : H.ρ.fvert c.d₀ p1 ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)))
    (h2R : H.ρ.fvert c.d₀ p2 ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)))
    (h3R : H.ρ.fvert c.d₀ p3 ∈ H.ρ.faceVerts (H.ρ.face (c.dart m))) : False := by
  have a1 := lgi_adj_pos c m h1 h2 h12 h1R h2R
  have a2 := lgi_adj_pos c m h1 h3 h13 h1R h3R
  have a3 := lgi_adj_pos c m h2 h3 h23 h2R h3R
  rcases tdx_succ_mod h1 with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
  rcases tdx_succ_mod h2 with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
  rcases tdx_succ_mod h3 with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;>
  (rw [e1, e2] at a1; rw [e1, e3] at a2; rw [e2, e3] at a3; omega)

/-! ### The step and the walk -/

/-- **The step.** Let `u ≠ v` lie on a face of `c'`, with `v` on `f` and `u` a path vertex of `c'`. Then `v` is a path
vertex of `c'`. -/
theorem lgi_edge_transfer {H : HK.HKData G} {f : H.ρ.Face} (c' : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    (hrow : lgiPathFaceRow c'.T = true) (m' : Fin c'.T.faces.length) {u v : V}
    (hu : u ∈ H.ρ.faceVerts (H.ρ.face (c'.dart m'))) (hv : v ∈ H.ρ.faceVerts (H.ρ.face (c'.dart m')))
    (hvf : v ∈ H.ρ.faceVerts f) (huv : u ≠ v) (hup : u ∈ c'.pathVerts) : v ∈ c'.pathVerts := by
  have hup' : u ∈ c'.T.path.map c'.φ := hup
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hup'
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hp
  have hpF : c'.T.path.get j ∈ c'.T.faces.get m' := (c'.mem_face_iff m' _).2 hu
  obtain ⟨j', hjj', hj'F⟩ :=
    lgiPathFaceRow_spec hrow (List.mem_iff_get.2 ⟨m', rfl⟩) j hpF
  have hu2 : c'.φ (c'.T.path.get j') ∈ H.ρ.faceVerts (H.ρ.face (c'.dart m')) :=
    (c'.mem_face_iff m' _).1 hj'F
  by_cases hv2 : v = c'.φ (c'.T.path.get j')
  · rw [hv2]
    show c'.φ (c'.T.path.get j') ∈ c'.T.path.map c'.φ
    exact List.mem_map.2 ⟨_, List.mem_iff_get.2 ⟨j', rfl⟩, rfl⟩
  · exfalso
    have hlen := tdx_path_le c'
    have hf : H.ρ.face c'.d₀ = f := c'.face_d₀
    have hvf' : v ∈ H.ρ.faceVerts (H.ρ.face c'.d₀) := by rw [hf]; exact hvf
    obtain ⟨q, hq, hqv⟩ := (H.ρ.mem_faceVerts_iff_exists c'.d₀ v).1 hvf'
    rw [hf] at hq
    have e1 := c'.path_eq j
    have e2 := c'.path_eq j'
    have hjL : (j : ℕ) < H.ρ.faceLen f := by have := j.2; omega
    have hj'L : (j' : ℕ) < H.ρ.faceLen f := by have := j'.2; omega
    refine lgi_face_three c' h4 m' hjL hj'L hq ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · intro hjq
      apply huv
      rw [e1, hjq]
      exact hqv
    · intro hjq
      apply hv2
      rw [e2, hjq]
      exact hqv.symm
    · rw [← e1]
      exact hu
    · rw [← e2]
      exact hu2
    · rw [hqv]
      exact hv

/-- **Path separation.** Two clusters of `f` (`|f| ≥ 4`) with `F(c) ⊆ F(c')` and a common path vertex: every path
vertex of `c` is a path vertex of `c'`. -/
theorem lgi_pathSub {H : HK.HKData G} {f : H.ρ.Face} (c c' : Cluster H f)
    (h4 : 4 ≤ H.ρ.faceLen f) (hsub : c.faceSet ⊆ c'.faceSet)
    (hx : ∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) :
    ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts := by
  have hedge : lgiPathEdgeFace c.T = true := lgi_pathEdgeFace_all c.T c.mem
  have hrow : lgiPathFaceRow c'.T = true := lgi_pathFaceRow_all c'.T c'.mem
  have hlen := tdx_path_le c
  have hf : H.ρ.face c.d₀ = f := c.face_d₀
  -- the step from position `i` to `i + 1` and back
  have step : ∀ i (hi : i + 1 < c.T.path.length),
      (c.φ (c.T.path.get ⟨i, by omega⟩) ∈ c'.pathVerts →
        c.φ (c.T.path.get ⟨i + 1, hi⟩) ∈ c'.pathVerts) ∧
      (c.φ (c.T.path.get ⟨i + 1, hi⟩) ∈ c'.pathVerts →
        c.φ (c.T.path.get ⟨i, by omega⟩) ∈ c'.pathVerts) := by
    intro i hi
    obtain ⟨F, hF, h1, h2⟩ := lgiPathEdgeFace_spec hedge ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
    obtain ⟨m, rfl⟩ := List.mem_iff_get.1 hF
    have hR1 := (c.mem_face_iff m _).1 h1
    have hR2 := (c.mem_face_iff m _).1 h2
    obtain ⟨m', hm'⟩ := (c'.mem_faceSet_iff _).1 (hsub (c.face_dart_mem_faceSet m))
    rw [← hm'] at hR1 hR2
    have e1 := c.path_eq ⟨i, by omega⟩
    have e2 := c.path_eq ⟨i + 1, hi⟩
    have hv1f : c.φ (c.T.path.get ⟨i, by omega⟩) ∈ H.ρ.faceVerts f := by
      have h0 := H.ρ.fvert_mem_faceVerts_ex c.d₀ i
      rw [hf] at h0
      rw [e1]
      exact h0
    have hv2f : c.φ (c.T.path.get ⟨i + 1, hi⟩) ∈ H.ρ.faceVerts f := by
      have h0 := H.ρ.fvert_mem_faceVerts_ex c.d₀ (i + 1)
      rw [hf] at h0
      rw [e2]
      exact h0
    have hne : c.φ (c.T.path.get ⟨i, by omega⟩) ≠ c.φ (c.T.path.get ⟨i + 1, hi⟩) := by
      intro h
      rw [e1, e2] at h
      have hi1 : i < H.ρ.faceLen (H.ρ.face c.d₀) := by rw [hf]; omega
      have hi2 : i + 1 < H.ρ.faceLen (H.ρ.face c.d₀) := by rw [hf]; omega
      have := H.ρ.fvert_injOn c.d₀ (H.faceCycle _) hi1 hi2 h
      omega
    exact ⟨fun hp => lgi_edge_transfer c' h4 hrow m' hR1 hR2 hv2f hne hp,
      fun hp => lgi_edge_transfer c' h4 hrow m' hR2 hR1 hv1f (Ne.symm hne) hp⟩
  -- the common path vertex
  obtain ⟨x0, hx0, hx0'⟩ := hx
  have hx0m : x0 ∈ c.T.path.map c.φ := hx0
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hx0m
  obtain ⟨⟨i0, hi0⟩, rfl⟩ := List.mem_iff_get.1 hp0
  -- the walk
  have hup : ∀ d, ∀ hd : i0 + d < c.T.path.length,
      c.φ (c.T.path.get ⟨i0 + d, hd⟩) ∈ c'.pathVerts := by
    intro d
    induction d with
    | zero => intro _; exact hx0'
    | succ d ih =>
      intro hd
      exact (step (i0 + d) hd).1 (ih (by omega))
  have hdown : ∀ d, ∀ hd : d ≤ i0, c.φ (c.T.path.get ⟨i0 - d, by omega⟩) ∈ c'.pathVerts := by
    intro d
    induction d with
    | zero => intro _; exact hx0'
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 : i0 - d = (i0 - (d + 1)) + 1 := by omega
      have h3 := (step (i0 - (d + 1)) (by omega)).2
      have h4' : c.T.path.get ⟨i0 - d, by omega⟩ = c.T.path.get ⟨i0 - (d + 1) + 1, by omega⟩ := by
        congr 1
        exact Fin.ext (by show i0 - d = i0 - (d + 1) + 1; omega)
      rw [h4'] at h1
      exact h3 h1
  intro x hx
  have hxm : x ∈ c.T.path.map c.φ := hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hxm
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.1 hp
  by_cases hle : i0 ≤ i
  · have h1 := hup (i - i0) (by omega)
    have h2 : c.T.path.get ⟨i0 + (i - i0), by omega⟩ = c.T.path.get ⟨i, hi⟩ := by
      congr 1
      exact Fin.ext (by show i0 + (i - i0) = i; omega)
    rw [h2] at h1
    exact h1
  · have h1 := hdown (i0 - i) (by omega)
    have h2 : c.T.path.get ⟨i0 - (i0 - i), by omega⟩ = c.T.path.get ⟨i, hi⟩ := by
      congr 1
      exact Fin.ext (by show i0 - (i0 - i) = i; omega)
    rw [h2] at h1
    exact h1

#print axioms lgi_pathFaceRow_all
#print axioms lgi_pathEdgeFace_all
#print axioms lgi_pathSub

end Erdos64.Planar.HK.S3.Tree
