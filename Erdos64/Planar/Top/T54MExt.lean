/-
Erdős Problem 64 for cubic planar graphs: helpers for extensions of a cluster by an end face (agent T54M,
2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MRel

/-!
# Extension helpers

For `rel_ext_false` with one new face `X` (the dart `E` of `X`, length `L`) whose new vertices are the vertices
`fvert E (npos[l'])` of `X`:
* `phiI_of_tv`: an old label read through `tv`;
* `not_mem_faceSet_len`: a face whose length is not a face length of the type is not a face of `c`;
* `rel_path_start` / `rel_path_end`: the path of `T'` with one new vertex before / after the path of `c`;
* `injN_face`: injectivity for the new labels from distinct positions on `X` and "no old vertex at a new position";
* `newface_vert`: the vertex condition of the new face from a position table.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S3 L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem phiI_of_tv {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (sinv : List ℕ) (newv : ℕ → V)
    (l' m k : ℕ) (hm : m < c.T.faces.length)
    (h : (tv c.T m k).map Fin.val = some (sinv.getD l' c.T.n)) :
    phiI c sinv newv l' = H.ρ.fvert (c.dart ⟨m, hm⟩) k := by
  cases htv : tv c.T m k with
  | none => rw [htv] at h; exact absurd h (by simp)
  | some v =>
    rw [htv] at h
    have hl : v.val = sinv.getD l' c.T.n := by simpa using h
    rw [L72.fvert_tv c m hm k v htv, phiI_old c sinv newv l' v hl.symm]

theorem fvert_tv_nat {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : ℕ) (hm : m < c.T.faces.length)
    (k : ℕ) (v : Fin c.T.n) (l : ℕ) (hl : v.val = l) (h : (tv c.T m k).map Fin.val = some l) :
    H.ρ.fvert (c.dart ⟨m, hm⟩) k = c.φ v := by
  cases htv : tv c.T m k with
  | none => rw [htv] at h; exact absurd h (by simp)
  | some w =>
    rw [htv] at h
    have hw : w = v := Fin.ext (by simp at h; omega)
    rw [L72.fvert_tv c m hm k w htv, hw]

theorem not_mem_faceSet_len {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (g : H.ρ.Face)
    (h : ∀ m < c.T.faces.length, faceLenOf c.T m ≠ H.ρ.faceLen g) : g ∉ c.faceSet := by
  intro hg
  obtain ⟨m, rfl⟩ := (Cluster.mem_faceSet_iff c g).1 hg
  apply h m.val m.isLt
  rw [faceLenOf_get, c.dart_len]

/-- The path of `T'`: a new vertex (the vertex of `f` before the path of `c`), then the path of `c`. -/
theorem rel_path_start {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hn : 1 ≤ H.ρ.faceLen f)
    (T' : ClusterType) (sinv : List ℕ) (newv : ℕ → V)
    (h0 : phiI c sinv newv (pathLab T' 0) = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1))
    (h : ∀ i < T'.path.length, 1 ≤ i →
      i - 1 < c.T.path.length ∧ sinv.getD (pathLab T' i) c.T.n = pathLab c.T (i - 1)) :
    ∀ i < T'.path.length, phiI c sinv newv (pathLab T' i) =
      H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) i := by
  intro i hi
  rw [H.ρ.fvert_fdart]
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [Nat.zero_add]
    exact h0
  · obtain ⟨hi', he⟩ := h i hi hi1
    rw [phiI_old c sinv newv _ (c.T.path.get ⟨i - 1, hi'⟩) (by rw [he, pathLab_get c.T ⟨i - 1, hi'⟩])]
    rw [c.path_eq ⟨i - 1, hi'⟩]
    have e : i + (H.ρ.faceLen f - 1) = (i - 1) + H.ρ.faceLen (H.ρ.face c.d₀) := by
      rw [c.face_d₀]
      omega
    rw [e, H.ρ.fvert_add_faceLen]

/-- The path of `T'`: the path of `c`, then a new vertex (the vertex of `f` after the path of `c`). -/
theorem rel_path_end {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (T' : ClusterType) (sinv : List ℕ)
    (newv : ℕ → V)
    (hlast : phiI c sinv newv (pathLab T' c.T.path.length) = H.ρ.fvert c.d₀ c.T.path.length)
    (h : ∀ i < T'.path.length, i < c.T.path.length →
      sinv.getD (pathLab T' i) c.T.n = pathLab c.T i)
    (hl : T'.path.length = c.T.path.length + 1) :
    ∀ i < T'.path.length, phiI c sinv newv (pathLab T' i) = H.ρ.fvert c.d₀ i := by
  intro i hi
  by_cases hi' : i < c.T.path.length
  · rw [phiI_old c sinv newv _ (c.T.path.get ⟨i, hi'⟩) (by rw [h i hi hi', pathLab_get c.T ⟨i, hi'⟩])]
    exact c.path_eq ⟨i, hi'⟩
  · have e : i = c.T.path.length := by omega
    rw [e]
    exact hlast

/-- Injectivity for the new labels: they sit at distinct positions of the face of `E`, and no old vertex sits at
a new position. -/
theorem injN_face {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (sinv : List ℕ) (E : G.Dart) (L : ℕ)
    (hL : H.ρ.faceLen (H.ρ.face E) = L) (npos : List ℕ) (n' : ℕ)
    (hpos : ∀ a < n', c.T.n ≤ sinv.getD a c.T.n → npos.getD a 0 < L)
    (hnn : ∀ a < n', ∀ b < n', c.T.n ≤ sinv.getD a c.T.n → c.T.n ≤ sinv.getD b c.T.n →
      npos.getD a 0 = npos.getD b 0 → a = b)
    (hno : ∀ a < n', c.T.n ≤ sinv.getD a c.T.n → ∀ v : Fin c.T.n, c.φ v ≠ H.ρ.fvert E (npos.getD a 0)) :
    ∀ a < n', ∀ b < n', c.T.n ≤ sinv.getD a c.T.n →
      phiI c sinv (fun l => H.ρ.fvert E (npos.getD l 0)) a =
        phiI c sinv (fun l => H.ρ.fvert E (npos.getD l 0)) b → a = b := by
  intro a ha b hb hna hab
  rw [phiI_new c sinv _ a hna] at hab
  by_cases hnb : c.T.n ≤ sinv.getD b c.T.n
  · rw [phiI_new c sinv _ b hnb] at hab
    apply hnn a ha b hb hna hnb
    by_contra hne
    exact ne_fvert E L hL (hpos a ha hna) (hpos b hb hnb) hne hab
  · rw [phiI_old c sinv _ b ⟨sinv.getD b c.T.n, by omega⟩ rfl] at hab
    exact absurd hab.symm (hno a ha hna _)

/-- The vertex condition of the new face `fdart E r` from a position table: the new labels sit at the positions
`npos`, the old labels at positions where the face of `E` meets `c` (`hold`). -/
theorem newface_vert {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (sinv : List ℕ) (E : G.Dart) (L : ℕ)
    (hL : H.ρ.faceLen (H.ρ.face E) = L) (npos : List ℕ) (r : ℕ) (T' : ClusterType) (m' : ℕ)
    (hnew : ∀ i < faceLenOf T' m', c.T.n ≤ sinv.getD (labOf T' m' i) c.T.n →
      (i + r) % L = npos.getD (labOf T' m' i) 0)
    (hold : ∀ i < faceLenOf T' m', sinv.getD (labOf T' m' i) c.T.n < c.T.n →
      H.ρ.fvert E ((i + r) % L) = phiI c sinv (fun l => H.ρ.fvert E (npos.getD l 0)) (labOf T' m' i)) :
    ∀ i < faceLenOf T' m', H.ρ.fvert (H.ρ.fdart E r) i =
      phiI c sinv (fun l => H.ρ.fvert E (npos.getD l 0)) (labOf T' m' i) := by
  intro i hi
  have hmod : H.ρ.fvert E (i + r) = H.ρ.fvert E ((i + r) % L) := by
    apply (fvert_eq_iff_mod H E _ _).2
    rw [hL, Nat.mod_mod]
  rw [H.ρ.fvert_fdart, hmod]
  by_cases hn : c.T.n ≤ sinv.getD (labOf T' m' i) c.T.n
  · rw [phiI_new c sinv _ _ hn, hnew i hi hn]
  · exact hold i hi (by omega)

/-! ### Old vertices off the new face -/

/-- The tail of a dart whose head lies on a normal face `X` lies off `X`, unless `X` is one of the two faces of the
edge (`lemma13`). -/
theorem not_mem_of_edge (H : HK.HKData G) (X : H.ρ.Face) (hXn : X ∉ H.exc) (d : G.Dart)
    (hy : d.snd ∈ H.ρ.faceVerts X) (h1 : X ≠ H.ρ.face d) (h2 : X ≠ H.ρ.face d.symm) :
    d.fst ∉ H.ρ.faceVerts X := by
  intro hx
  obtain ⟨-, he, -⟩ := H.lemma13 X (H.ρ.face d) h1 (Or.inl hXn) d.fst d.snd d.adj.ne hx hy
    (H.ρ.fst_mem_faceVerts d) (H.ρ.snd_mem_faceVerts d)
  have he' : d.edge ∈ H.ρ.faceEdges X := he
  rcases (H.ρ.mem_faceEdges_iff d X).1 he' with h | h
  · exact h1 h
  · exact h2 h

/-- Two vertices of a face `g` that are not adjacent do not both lie on a normal face `X ≠ g` (`lemma13`). -/
theorem not_mem_of_nonadj (H : HK.HKData G) (X g : H.ρ.Face) (hXg : X ≠ g) (hXn : X ∉ H.exc) (x y : V)
    (hxy : x ≠ y) (hy : y ∈ H.ρ.faceVerts X) (hxg : x ∈ H.ρ.faceVerts g) (hyg : y ∈ H.ρ.faceVerts g)
    (hna : ¬ G.Adj x y) : x ∉ H.ρ.faceVerts X := by
  intro hx
  exact hna (H.lemma13 X g hXg (Or.inl hXn) x y hxy hx hy hxg hyg).1

/-- A vertex that is none of the three neighbours of `d.fst` is not adjacent to it. -/
theorem not_adj_of_star (H : HK.HKData G) (d : G.Dart) (x : V) (h0 : x ≠ d.snd) (h1 : x ≠ (H.ρ.rot d).snd)
    (h2 : x ≠ (H.ρ.rot (H.ρ.rot d)).snd) : ¬ G.Adj x d.fst := by
  intro hadj
  rcases Tree.rot_star3 H.ρ H.cubic d ⟨(d.fst, x), hadj.symm⟩ rfl with h | h | h
  · exact h0 (congrArg (fun e : G.Dart => e.snd) h)
  · exact h1 (congrArg (fun e : G.Dart => e.snd) h)
  · exact h2 (congrArg (fun e : G.Dart => e.snd) h)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.rel_path_start
#print axioms Erdos64.Planar.Top.T54M.injN_face
#print axioms Erdos64.Planar.Top.T54M.newface_vert
