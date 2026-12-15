/-
Erdős Problem 64 for cubic planar graphs: K3 and the positions of a family along `f` (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17Main
public import Erdos64.Planar.Top.T54M19Row
public import Erdos64.Planar.Top.BR10Glue

/-!
# K3 and the position infrastructure (Step 18, part 1)

For a dart `D` of a face `f` of length `L`, position `j` is the edge `fdart D j` of `f`; the face across it is
`nbr D j`.
* `nbr_add_len`, `spoke_add_len`, `spoke_symm_face`: periodicity, and the reverse spoke at `j` lies on `nbr D (j + L - 1)`.
* `tri_dart1`, `tri_dart2`: the darts of a 3-face `nbr D j`. **K3** (`k3_adj`): a face adjacent to the 3-face `nbr D j`
  is that face, `f`, `nbr D (j + L - 1)` or `nbr D (j + 1)`. `flanks_adj`: the two flanks of a 3-face are adjacent.
* Positions of clusters: `exists_off` (the offset `a` with `c.d₀ = fdart D a`), `nbr_offP`, `fvert_mem_pathVertsP`,
  `pos_ne` (two members of a path-disjoint family have different positions on their paths), `pos_ne_self`,
  `row_lenP` (the face across the path edge `k` has the row size `k` of the type), `pathLen_le_eight`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Periodicity and spokes -/

theorem nbr_add_len (H : HK.HKData G) (D : G.Dart) (j : ℕ) :
    H.ρ.nbr D (j + H.ρ.faceLen (H.ρ.face D)) = H.ρ.nbr D j := by
  show H.ρ.face (H.ρ.fdart D (j + H.ρ.faceLen (H.ρ.face D))).symm = H.ρ.face (H.ρ.fdart D j).symm
  rw [H.ρ.fdart_add_faceLen D j]

theorem spoke_add_len (H : HK.HKData G) (D : G.Dart) (j : ℕ) :
    H.ρ.spoke D (j + H.ρ.faceLen (H.ρ.face D)) = H.ρ.spoke D j := by
  show H.ρ.rot (H.ρ.fdart D (j + H.ρ.faceLen (H.ρ.face D))) = H.ρ.rot (H.ρ.fdart D j)
  rw [H.ρ.fdart_add_faceLen D j]

/-- The reverse of the spoke at the vertex `j` lies on the face across the edge `j + L - 1`. -/
theorem spoke_symm_face (H : HK.HKData G) (D : G.Dart) (L : ℕ) (hL : H.ρ.faceLen (H.ρ.face D) = L) (j : ℕ) :
    H.ρ.face (H.ρ.spoke D j).symm = H.ρ.nbr D (j + L - 1) := by
  have hL1 : 1 ≤ L := hL ▸ H.ρ.faceLen_pos D
  have h := H.ρ.face_spoke_succ_symm D H.cubic (j + L - 1)
  have e : j + L - 1 + 1 = j + H.ρ.faceLen (H.ρ.face D) := by omega
  rw [e, spoke_add_len] at h
  exact h

/-- `rot` of the spoke at `j + 1` is the reverse of the edge `j`. -/
theorem rot_spoke_succP (H : HK.HKData G) (D : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.spoke D (j + 1)) = (H.ρ.fdart D j).symm := by
  show H.ρ.rot (H.ρ.rot (H.ρ.fdart D (j + 1))) = (H.ρ.fdart D j).symm
  rw [H.ρ.fdart_succ, H.ρ.facePerm_apply, H.ρ.rot_rot_rot H.cubic]

theorem rot_injective (H : HK.HKData G) {d d' : G.Dart} (h : H.ρ.rot d = H.ρ.rot d') : d = d' := by
  have h' : H.ρ.facePerm d.symm = H.ρ.facePerm d'.symm := by
    rw [H.ρ.facePerm_symm_apply, H.ρ.facePerm_symm_apply, h]
  have := congrArg SimpleGraph.Dart.symm (H.ρ.facePerm.injective h')
  simpa only [SimpleGraph.Dart.symm_symm] using this

/-! ### The darts of a 3-face across an edge of `f` -/

theorem tri_dart1 (H : HK.HKData G) (D : G.Dart) (j : ℕ) :
    H.ρ.fdart (H.ρ.fdart D j).symm 1 = H.ρ.spoke D j := by
  show H.ρ.facePerm (H.ρ.fdart D j).symm = H.ρ.rot (H.ρ.fdart D j)
  rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]

theorem tri_dart2 (H : HK.HKData G) (D : G.Dart) (j : ℕ) (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3) :
    H.ρ.fdart (H.ρ.fdart D j).symm 2 = (H.ρ.spoke D (j + 1)).symm := by
  have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D j).symm) = 3 := h3
  have hc := H.ρ.fdart_faceLen (H.ρ.fdart D j).symm
  rw [h3', show (3 : ℕ) = 2 + 1 from rfl, H.ρ.fdart_succ, H.ρ.facePerm_apply] at hc
  have hr : H.ρ.rot (H.ρ.fdart (H.ρ.fdart D j).symm 2).symm = H.ρ.rot (H.ρ.spoke D (j + 1)) := by
    rw [hc, rot_spoke_succP]
  have := congrArg SimpleGraph.Dart.symm (rot_injective H hr)
  rw [SimpleGraph.Dart.symm_symm] at this
  exact this

/-- **K3.** A face adjacent to the 3-face `nbr D j` is that face, `f`, or a face across the edge `j + L - 1` or
`j + 1` of `f`. -/
theorem k3_adj (H : HK.HKData G) (D : G.Dart) (L : ℕ) (hL : H.ρ.faceLen (H.ρ.face D) = L) (j : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3) (g : H.ρ.Face) (hg : H.FaceAdj g (H.ρ.nbr D j)) :
    g = H.ρ.nbr D j ∨ g = H.ρ.face D ∨ g = H.ρ.nbr D (j + L - 1) ∨ g = H.ρ.nbr D (j + 1) := by
  obtain ⟨e, heg, heT⟩ := hg
  have hT : H.ρ.face (H.ρ.fdart D j).symm = H.ρ.nbr D j := rfl
  have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D j).symm) = 3 := h3
  rw [← hT] at heT
  obtain ⟨k, hk, hke⟩ := (H.ρ.mem_faceEdges_iff_exists (H.ρ.fdart D j).symm e).1 heT
  rw [h3'] at hk
  interval_cases k
  · rw [H.ρ.fdart_zero] at hke
    rw [← hke] at heg
    rcases (H.ρ.mem_faceEdges_iff _ g).1 heg with h | h
    · exact Or.inl h
    · right; left
      rw [h, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]
  · rw [tri_dart1] at hke
    rw [← hke] at heg
    rcases (H.ρ.mem_faceEdges_iff _ g).1 heg with h | h
    · left
      rw [h, H.ρ.face_spoke]
    · right; right; left
      rw [h, spoke_symm_face H D L hL]
  · rw [tri_dart2 H D j h3] at hke
    rw [← hke] at heg
    rcases (H.ρ.mem_faceEdges_iff _ g).1 heg with h | h
    · left
      rw [h, spoke_symm_face H D L hL]
      have e1 : j + 1 + L - 1 = j + H.ρ.faceLen (H.ρ.face D) := by omega
      rw [e1, nbr_add_len]
    · right; right; right
      rw [h, SimpleGraph.Dart.symm_symm, H.ρ.face_spoke]

/-- **The two flanks of a 3-face are adjacent** (they share the third edge at the apex). -/
theorem flanks_adj (H : HK.HKData G) (D : G.Dart) (L : ℕ) (hL : H.ρ.faceLen (H.ρ.face D) = L) (j : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3) : H.FaceAdj (H.ρ.nbr D (j + L - 1)) (H.ρ.nbr D (j + 1)) := by
  set δ := H.ρ.rot (H.ρ.spoke D (j + 1)).symm with hδ
  -- `rot` of the reverse spoke at `j` is the reverse spoke at `j + 1` (the 3-face closes)
  have h2 : H.ρ.rot (H.ρ.spoke D j).symm = (H.ρ.spoke D (j + 1)).symm := by
    have := tri_dart2 H D j h3
    rw [show (2 : ℕ) = 1 + 1 from rfl, H.ρ.fdart_succ, tri_dart1, H.ρ.facePerm_apply] at this
    exact this
  have hf1 : H.ρ.face δ = H.ρ.nbr D (j + 1) := by
    rw [hδ, ← H.ρ.facePerm_apply, H.ρ.face_facePerm, H.ρ.face_spoke]
  have hf2 : H.ρ.face δ.symm = H.ρ.nbr D (j + L - 1) := by
    have hrot : H.ρ.facePerm δ.symm = (H.ρ.spoke D j).symm := by
      rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, hδ, ← h2, H.ρ.rot_rot_rot H.cubic]
    rw [← H.ρ.face_facePerm, hrot, spoke_symm_face H D L hL]
  refine ⟨δ.edge, ?_, ?_⟩
  · rw [← hf2]
    exact H.ρ.edge_mem_faceEdges_symm δ
  · rw [← hf1]
    exact H.ρ.edge_mem_faceEdges δ

/-! ### Positions of clusters along `f` -/

theorem exists_off (H : HK.HKData G) (D : G.Dart) (c : Cluster H (H.ρ.face D)) :
    ∃ a < H.ρ.faceLen (H.ρ.face D), c.d₀ = H.ρ.fdart D a := by
  obtain ⟨a, ha, h⟩ := H.ρ.exists_fdart_eq D c.face_d₀
  exact ⟨a, ha, h.symm⟩

theorem nbr_offP (H : HK.HKData G) (D : G.Dart) (c : Cluster H (H.ρ.face D)) {a : ℕ}
    (ha : c.d₀ = H.ρ.fdart D a) (k : ℕ) : H.ρ.nbr c.d₀ k = H.ρ.nbr D (a + k) := by
  rw [ha, nbr_fdart19]

theorem fvert_mem_pathVertsP {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (i : ℕ)
    (hi : i < c.T.path.length) : H.ρ.fvert c.d₀ i ∈ c.pathVerts := by
  rw [← c.path_eq ⟨i, hi⟩]
  exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩

/-- **Two members of a path-disjoint family have different positions** on their paths. -/
theorem pos_ne (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    {c c' : Cluster H (H.ρ.face D)} (hc : c ∈ R) (hc' : c' ∈ R) (hne : c ≠ c') {a a' : ℕ}
    (ha : c.d₀ = H.ρ.fdart D a) (ha' : c'.d₀ = H.ρ.fdart D a') {i i' : ℕ} (hi : i < c.T.path.length)
    (hi' : i' < c'.T.path.length) :
    (a + i) % H.ρ.faceLen (H.ρ.face D) ≠ (a' + i') % H.ρ.faceLen (H.ρ.face D) := by
  intro h
  have h1 : H.ρ.fvert D (a + i) = H.ρ.fvert D (a' + i') := (fvert_eq_iff_mod H D _ _).2 h
  have hx : H.ρ.fvert D (a + i) ∈ c.pathVerts := by
    have := fvert_mem_pathVertsP c i hi
    rwa [ha, H.ρ.fvert_fdart, Nat.add_comm] at this
  have hx' : H.ρ.fvert D (a' + i') ∈ c'.pathVerts := by
    have := fvert_mem_pathVertsP c' i' hi'
    rwa [ha', H.ρ.fvert_fdart, Nat.add_comm] at this
  exact hdisj c hc c' hc' hne _ hx (h1 ▸ hx')

/-- The path of a cluster has at most `8` vertices. -/
theorem pathLen_le_eight {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : c.T.path.length ≤ 8 := by
  rw [pathLen_keyOf]
  obtain ⟨h1, h36, -⟩ := keyOf_spec c
  have : ∀ k < 37, Tree.tdxM k ≤ 8 := by decide +kernel
  exact this _ (by omega)

/-- Two positions on one path differ (the path is shorter than `f`). -/
theorem pos_ne_self {L a i i' : ℕ} (hL : 8 ≤ L) (hi : i < 8) (hi' : i' < 8) (hne : i ≠ i') :
    (a + i) % L ≠ (a + i') % L := by
  intro h
  have h1 : i ≡ i' [MOD L] := Nat.ModEq.add_left_cancel' a h
  have hiL : i < L := by omega
  have hi'L : i' < L := by omega
  unfold Nat.ModEq at h1
  rw [Nat.mod_eq_of_lt hiL, Nat.mod_eq_of_lt hi'L] at h1
  exact hne h1

/-- **The face across the path edge `k`** has the row size `k` of the type. -/
theorem row_lenP (H : HK.HKData G) (D : G.Dart) (c : Cluster H (H.ρ.face D)) {a : ℕ} (ha : c.d₀ = H.ρ.fdart D a)
    (k : ℕ) (hk : k + 1 < c.T.path.length) : H.ρ.faceLen (H.ρ.nbr D (a + k)) = c.T.rowSizes.getD k 0 := by
  obtain ⟨h1, h36, m, hT⟩ := keyOf_spec c
  have hchk : S1315.rowChkP c.T := by
    rw [hT]
    exact (BR10.no10_type (keyOf c) m h1 h36).1
  rw [← nbr_offP H D c ha k]
  exact S1315.nbr_len_row c hchk k hk

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k3_adj
#print axioms Erdos64.Planar.Top.T54M.flanks_adj
#print axioms Erdos64.Planar.Top.T54M.pos_ne
#print axioms Erdos64.Planar.Top.T54M.pos_ne_self
#print axioms Erdos64.Planar.Top.T54M.row_lenP
#print axioms Erdos64.Planar.Top.T54M.pathLen_le_eight
