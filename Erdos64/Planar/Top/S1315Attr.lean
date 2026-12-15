/-
Erdős Problem 64 for cubic planar graphs: link attribution (agent S1315, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.M3bTop
public import Erdos64.Planar.Top.BrgBridge
public import Erdos64.Planar.Top.S12Local

/-!
# Link attribution

A nonzero link into a vertex `u` of `f` comes from a `3`- or `5`-face (Rules 7(b), 8, 11). M-3 (b) builds the
closure of the sender (a cluster of type 36, 22 or 25, agent M3) and finds a cluster of `Π_f` that contains the
closure and has `u` on its path. Here the same proofs keep the inclusion of the face sets (`exists_piF_sub`,
`link36_sub`, `link22_sub`, `link25_sub`, `link_sender`; copies of `m3b_exists_piF`, `m3b_link36`, `m3b_link22`,
`m3b_link25`, `m3b_noLink` with the stronger conclusion).

`link_attr`: if `u` is a path vertex of a cluster `c ∈ Π_f` and the pairs of [HK] 3.4(1) hold at the length of
`f` for all keys that occur, then the sender of a nonzero link into `u` is a face of `c`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S1315

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `m3b_exists_piF` with the inclusion of the face sets kept. -/
theorem exists_piF_sub {H : HK.HKData G} {f : H.ρ.Face} (c0 : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    {ms ma mb : Fin c0.T.faces.length}
    (hsa : ms ≠ ma) (hsb : ms ≠ mb) (hab : ma ≠ mb)
    (hls : (c0.T.faces.get ms).length = 3 ∨ (c0.T.faces.get ms).length = 5)
    (hla : (c0.T.faces.get ma).length = 6) (hlb : (c0.T.faces.get mb).length = 6)
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (c0.dart ms))) (H.ρ.faceVerts f))
    {a0 b0 : Fin c0.T.n} (hb0s : b0 ∈ c0.T.faces.get ms) (hb0a : b0 ∈ c0.T.faces.get ma)
    (hb0b : b0 ∈ c0.T.faces.get mb) (ha0a : a0 ∈ c0.T.faces.get ma) (ha0b : a0 ∈ c0.T.faces.get mb)
    (hne : a0 ≠ b0) (ha0P : a0 ∈ c0.T.path)
    (hcard : (c0.T.faces.get ms).length = 5 → 6 ≤ c0.T.faces.length) :
    ∃ c ∈ PiF H f, c0.faceSet ⊆ c.faceSet ∧ c0.φ a0 ∈ c.pathVerts := by
  have hu0 : c0.φ a0 ∈ c0.pathVerts := by
    show c0.φ a0 ∈ c0.T.path.map c0.φ
    exact List.mem_map.2 ⟨a0, ha0P, rfl⟩
  have hu : c0.φ a0 ∈ H.ρ.faceVerts f := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha0P
    rw [← hi]
    exact c0.pathVerts_mem i
  obtain ⟨c, hc, hsub⟩ := exists_mem_piF H f c0
  rcases Tree.m3b_attr c0 c h4 hsub hsa hsb hab hls hla hlb hdisj hb0s hb0a hb0b ha0a ha0b hne hu with
    h | ⟨h5, h6⟩
  · exact ⟨c, hc, hsub, h⟩
  · refine ⟨c0, ?_, subset_rfl, hu0⟩
    have hc2 : ∀ c'' : Cluster H f, c.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c.faceSet := hc
    have h0 := Tree.m3b_card_faceSet c0
    have h1 := Tree.m3b_card_faceSet c
    have h6' := hcard h5
    have heq : c0.faceSet = c.faceSet :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    show ∀ c'' : Cluster H f, c0.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c0.faceSet
    intro c'' h''
    rw [heq] at h'' ⊢
    exact hc2 c'' h''

/-- `m3b_link25` with the sender in the face set. -/
theorem link25_sub (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h4 : 4 ≤ H.ρ.faceLen f) (hP : HK.S2.Setup5.Pent H (Tree.m3bD H d))
    (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr (Tree.m3bD H d) k) = 6)
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (Tree.m3bD H d))) (H.ρ.faceVerts f)) :
    ∃ c ∈ PiF H f, H.ρ.face (Tree.m3bD H d) ∈ c.faceSet ∧ d.fst ∈ c.pathVerts := by
  have hface : H.ρ.face ((Tree.m3bClo25 H d hdf hP hL hdisj).dart (⟨2, by decide⟩ : Fin hk25.faces.length)) =
      H.ρ.face (Tree.m3bD H d) :=
    H.ρ.face_fdart (Tree.m3bD H d) 1
  have hdisj' : Disjoint (H.ρ.faceVerts (H.ρ.face
      ((Tree.m3bClo25 H d hdf hP hL hdisj).dart (⟨2, by decide⟩ : Fin hk25.faces.length)))) (H.ρ.faceVerts f) := by
    rw [hface]
    exact hdisj
  obtain ⟨c, hc, hsub, hu⟩ := exists_piF_sub (Tree.m3bClo25 H d hdf hP hL hdisj) h4
    (ms := (⟨2, by decide⟩ : Fin hk25.faces.length)) (ma := (⟨1, by decide⟩ : Fin hk25.faces.length))
    (mb := (⟨0, by decide⟩ : Fin hk25.faces.length))
    (a0 := (⟨1, by decide⟩ : Fin hk25.n)) (b0 := (⟨3, by decide⟩ : Fin hk25.n))
    Tree.m3b25_sa Tree.m3b25_sb Tree.m3b25_ab Tree.m3b25_ls Tree.m3b25_la Tree.m3b25_lb hdisj'
    Tree.m3b25_bs Tree.m3b25_ba Tree.m3b25_bb Tree.m3b25_aa
    Tree.m3b25_ab' Tree.m3b25_ne Tree.m3b25_P Tree.m3b25_card
  have hφ : (Tree.m3bClo25 H d hdf hP hL hdisj).φ (⟨1, by decide⟩ : Fin hk25.n) = d.fst :=
    (Tree.m3bPath25 H d hP hL ⟨1, by decide⟩).trans (Tree.m3bS_fvert1 H d)
  refine ⟨c, hc, ?_, ?_⟩
  · rw [← hface]
    exact hsub ((Tree.m3bClo25 H d hdf hP hL hdisj).face_dart_mem_faceSet _)
  · rw [← hφ]
    exact hu

/-- `m3b_link22` with the sender in the face set. -/
theorem link22_sub (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h4 : 4 ≤ H.ρ.faceLen f) (hS : HK.S2.Conf H (Tree.m3bD H d))
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (Tree.m3bD H d))) (H.ρ.faceVerts f)) :
    ∃ c ∈ PiF H f, H.ρ.face (Tree.m3bD H d) ∈ c.faceSet ∧ d.fst ∈ c.pathVerts := by
  have hface : H.ρ.face ((Tree.m3bClo22 H d hdf hS hdisj).dart (⟨2, by decide⟩ : Fin hk22.faces.length)) =
      H.ρ.face (Tree.m3bD H d) :=
    H.ρ.face_fdart (Tree.m3bD H d) 1
  have hdisj' : Disjoint (H.ρ.faceVerts (H.ρ.face
      ((Tree.m3bClo22 H d hdf hS hdisj).dart (⟨2, by decide⟩ : Fin hk22.faces.length)))) (H.ρ.faceVerts f) := by
    rw [hface]
    exact hdisj
  obtain ⟨c, hc, hsub, hu⟩ := exists_piF_sub (Tree.m3bClo22 H d hdf hS hdisj) h4
    (ms := (⟨2, by decide⟩ : Fin hk22.faces.length)) (ma := (⟨1, by decide⟩ : Fin hk22.faces.length))
    (mb := (⟨0, by decide⟩ : Fin hk22.faces.length))
    (a0 := (⟨1, by decide⟩ : Fin hk22.n)) (b0 := (⟨3, by decide⟩ : Fin hk22.n))
    Tree.m3b22_sa Tree.m3b22_sb Tree.m3b22_ab Tree.m3b22_ls Tree.m3b22_la Tree.m3b22_lb hdisj'
    Tree.m3b22_bs Tree.m3b22_ba Tree.m3b22_bb Tree.m3b22_aa
    Tree.m3b22_ab' Tree.m3b22_ne Tree.m3b22_P Tree.m3b22_card
  have hφ : (Tree.m3bClo22 H d hdf hS hdisj).φ (⟨1, by decide⟩ : Fin hk22.n) = d.fst :=
    Tree.m3b_spoke0_snd H d
  refine ⟨c, hc, ?_, ?_⟩
  · rw [← hface]
    exact hsub ((Tree.m3bClo22 H d hdf hS hdisj).face_dart_mem_faceSet _)
  · rw [← hφ]
    exact hu

/-- `m3b_link36` with the sender in the face set. -/
theorem link36_sub (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h4 : 4 ≤ H.ρ.faceLen f) (h3 : H.ρ.faceLen (H.ρ.face (Tree.m3bD H d)) = 3)
    (hS : HK.S2.S669.Conf9 H (H.ρ.fdart (Tree.m3bD H d) 2))
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (Tree.m3bD H d))) (H.ρ.faceVerts f)) :
    ∃ c ∈ PiF H f, H.ρ.face (Tree.m3bD H d) ∈ c.faceSet ∧ d.fst ∈ c.pathVerts := by
  have hface : H.ρ.face ((Tree.m3bClo36 H d hdf h3 hS hdisj).dart (⟨2, by decide⟩ : Fin hk36.faces.length)) =
      H.ρ.face (Tree.m3bD H d) :=
    (H.ρ.face_fdart (H.ρ.fdart (Tree.m3bD H d) 2) 2).trans (H.ρ.face_fdart (Tree.m3bD H d) 2)
  have hdisj' : Disjoint (H.ρ.faceVerts (H.ρ.face
      ((Tree.m3bClo36 H d hdf h3 hS hdisj).dart (⟨2, by decide⟩ : Fin hk36.faces.length)))) (H.ρ.faceVerts f) := by
    rw [hface]
    exact hdisj
  obtain ⟨c, hc, hsub, hu⟩ := exists_piF_sub (Tree.m3bClo36 H d hdf h3 hS hdisj) h4
    (ms := (⟨2, by decide⟩ : Fin hk36.faces.length)) (ma := (⟨1, by decide⟩ : Fin hk36.faces.length))
    (mb := (⟨0, by decide⟩ : Fin hk36.faces.length))
    (a0 := (⟨1, by decide⟩ : Fin hk36.n)) (b0 := (⟨3, by decide⟩ : Fin hk36.n))
    Tree.m3b36_sa Tree.m3b36_sb Tree.m3b36_ab Tree.m3b36_ls Tree.m3b36_la Tree.m3b36_lb hdisj'
    Tree.m3b36_bs Tree.m3b36_ba Tree.m3b36_bb Tree.m3b36_aa
    Tree.m3b36_ab' Tree.m3b36_ne Tree.m3b36_P Tree.m3b36_card
  have hφ : (Tree.m3bClo36 H d hdf h3 hS hdisj).φ (⟨1, by decide⟩ : Fin hk36.n) = d.fst := by
    show (H.ρ.rot (H.ρ.fdart (H.ρ.fdart (Tree.m3bD H d) 2) 1)).snd = d.fst
    rw [Tree.m3b_fdart21 H (Tree.m3bD H d) h3, Tree.m3b_rot_D]
    exact H.ρ.fst_rot d
  refine ⟨c, hc, ?_, ?_⟩
  · rw [← hface]
    exact hsub ((Tree.m3bClo36 H d hdf h3 hS hdisj).face_dart_mem_faceSet _)
  · rw [← hφ]
    exact hu

/-- **The sender of a nonzero link lies in a cluster of `Π_f` with the receiving vertex on its path**
(`m3b_noLink` with the stronger conclusion). -/
theorem link_sender (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h4 : 4 ≤ H.ρ.faceLen f) (hx : lnk H (H.ρ.rot d).symm ≠ 0) :
    ∃ c ∈ PiF H f, H.ρ.face (Tree.m3bD H d) ∈ c.faceSet ∧ d.fst ∈ c.pathVerts := by
  obtain ⟨hsemi, hcase⟩ := m3b_lnk_cases H _ hx
  have hrecv : H.ρ.rot (H.ρ.rot (H.ρ.rot d).symm.symm) = d := by
    rw [SimpleGraph.Dart.symm_symm]
    exact H.ρ.rot_rot_rot H.cubic d
  rw [hrecv] at hsemi
  have hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (Tree.m3bD H d))) (H.ρ.faceVerts f) := by
    rw [← hdf]
    obtain ⟨hne, hna⟩ := hsemi
    exact H.disjoint_faceVerts_of_not_faceAdj hne hna
  rcases hcase with ⟨h3, h0, h1, h2⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h5, hall⟩
  · -- Rule 7(b): the closure of type 36, read at `E = fdart D 2`
    have h3' : H.ρ.faceLen (H.ρ.face (Tree.m3bD H d)) = 3 := h3
    have hS : HK.S2.S669.Conf9 H (H.ρ.fdart (Tree.m3bD H d) 2) := by
      refine ⟨?_, h2, ?_, ?_⟩
      · rw [H.ρ.face_fdart]
        exact h3'
      · show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (Tree.m3bD H d) 2) 1).symm) = 6
        rw [Tree.m3b_fdart21 H _ h3']
        exact h0
      · show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (Tree.m3bD H d) 2) 2).symm) = 9
        rw [Tree.m3b_fdart22 H _ h3']
        exact h1
    exact link36_sub H d hdf h4 h3' hS hdisj
  · -- Rule 8: the closure of type 22
    have hS : HK.S2.Conf H (Tree.m3bD H d) := ⟨h3, h0, h1, h2⟩
    exact link22_sub H d hdf h4 hS hdisj
  · -- Rule 11: the closure of type 25
    have h5' : H.ρ.faceLen (H.ρ.face (Tree.m3bD H d)) = 5 := h5
    have hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr (Tree.m3bD H d) k) = 6 :=
      fun k hk => hall k (by omega)
    have hP : HK.S2.Setup5.Pent H (Tree.m3bD H d) := by
      refine ⟨h5', fun i => ?_⟩
      have hm := nz_mod H (Tree.m3bD H d) h5' i
      have h6 : nz H (Tree.m3bD H d) (i % 5) = 6 := hall (i % 5) (Nat.mod_lt _ (by norm_num))
      show nz H (Tree.m3bD H d) i ≠ 3
      omega
    exact link25_sub H d hdf h4 hP hL hdisj

/-- **Link attribution.** Let `c ∈ Π_f`, and let the pairs of `S` hold at the length `n` of `f`, where `S`
contains the sorted key pair of any two clusters of `f`. Then the sender of a nonzero link into the path vertex
`i` of `c` is a face of `c`. -/
theorem link_attr (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (hcov : ∀ (c c' : Cluster H f) (k k' : ℕ) (m m' : Bool), c.T = Tree.tdxKeyT k m →
      c'.T = Tree.tdxKeyT k' m' → 1 ≤ k → k ≤ 36 → 1 ≤ k' → k' ≤ 36 → Tree.cnsSort k k' ∈ S)
    (c : Cluster H f) (hc : c ∈ PiF H f) (i : ℕ) (hi : i < c.T.path.length)
    (hx : lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0) :
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet := by
  have hdf : H.ρ.face (H.ρ.fdart c.d₀ i) = f := (H.ρ.face_fdart c.d₀ i).trans c.face_d₀
  obtain ⟨c', hc', hs, hu⟩ := link_sender H (H.ρ.fdart c.d₀ i) hdf (by omega) hx
  have hx0 : (H.ρ.fdart c.d₀ i).fst ∈ c.pathVerts := S12.fvert_mem_pathVerts c i hi
  obtain ⟨k, hk1, hk36, m, hT⟩ := Tree.tdx_type_cases c.T c.mem
  obtain ⟨k', hk1', hk36', m', hT'⟩ := Tree.tdx_type_cases c'.T c'.mem
  have hfs := brg_bridge_S H n S hS hL c c' hc hc' _ hx0 hu k k' m m' hT hT'
    (hcov c c' k k' m m' hT hT' hk1 hk36 hk1' hk36')
  rw [hfs]
  exact hs

end Erdos64.Planar.Top.S1315

end

#print axioms Erdos64.Planar.Top.S1315.exists_piF_sub
#print axioms Erdos64.Planar.Top.S1315.link_sender
#print axioms Erdos64.Planar.Top.S1315.link_attr
