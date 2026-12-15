/-
Erdős Problem 64 for cubic planar graphs: a cluster face and the face `f` (Track CTC).
-/
module

public import Erdos64.Planar.HK.S3.TdxWNoContact

/-!
# A cluster face and the face `f`

For a cluster face `F` (an internal face of a cluster type, side `s ≠ 0`) of a realization:

* `ctc_adj0` / `ctc_adj0W` (Lemma 1.3): two different positions of `f` whose vertices lie on `F` are adjacent on `f`.
* `ctc_face_block` / `ctc_face_blockW`: for `L ≥ 4`, the positions of `f` with a vertex of `F` lie in
  `{k, (k + 1) % L}` for one `k < L`.
* `ctc_partner_graph`: a vertex on two different faces `F ≠ f` has a neighbour on `F` such that the edge between
  them is an edge of `f` (`exists_dart_faces` of `Map/Cubic.lean`).
* `ctc_partner` / `ctc_partnerW`: a vertex `v` of `F` on `f` at `j` has another vertex `u` of `F` on `f` at `j ± 1`.

Both realizations (`Realization`, with `hnorm`; `RealizationW`, with `hnormS`) get the same statements.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three distinct positions of a cycle of length at least 4 are not pairwise adjacent. -/
theorem ctc_no_triangle {L p q r : ℕ} (h4 : 4 ≤ L) (hp : p < L) (hq : q < L) (hr : r < L)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (a1 : q = (p + 1) % L ∨ p = (q + 1) % L) (a2 : r = (p + 1) % L ∨ p = (r + 1) % L)
    (a3 : r = (q + 1) % L ∨ q = (r + 1) % L) : False := by
  rcases tdx_succ_mod hp with ⟨e1, hp1⟩ | ⟨e1, hp1⟩ <;>
  rcases tdx_succ_mod hq with ⟨e2, hq1⟩ | ⟨e2, hq1⟩ <;>
  rcases tdx_succ_mod hr with ⟨e3, hr1⟩ | ⟨e3, hr1⟩ <;>
  (rw [e1, e2] at a1; rw [e1, e3] at a2; rw [e2, e3] at a3; omega)

/-- **Partner (graph level).** A vertex `x` on two different faces `F ≠ f` has a neighbour `y` on both faces such
that the edge `xy` is an edge of `f`. -/
theorem ctc_partner_graph (H : HK.HKData G) {f F : H.ρ.Face} (hne : F ≠ f) {x : V}
    (hxf : x ∈ H.ρ.faceVerts f) (hxF : x ∈ H.ρ.faceVerts F) :
    ∃ y, y ≠ x ∧ y ∈ H.ρ.faceVerts F ∧ y ∈ H.ρ.faceVerts f ∧ s(x, y) ∈ H.ρ.faceEdges f := by
  obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hxf
  obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 hxF
  have ha' : H.ρ.face a = f := H.ρ.mem_darts.1 ha
  have hb' : H.ρ.face b = F := H.ρ.mem_darts.1 hb
  have hab : a.fst = b.fst := hax.trans hbx.symm
  have hfab : H.ρ.face a ≠ H.ρ.face b := by
    rw [ha', hb']
    exact fun h => hne h.symm
  obtain ⟨d, hdfst, hd⟩ := H.ρ.exists_dart_faces H.cubic a b hab hfab
  have hdx : d.fst = x := hdfst.trans hax
  have hedge : d.edge = s(x, d.snd) := by
    rw [← hdx]
    rfl
  have hsnd_of : ∀ g : H.ρ.Face, (H.ρ.face d = g ∨ H.ρ.face d.symm = g) → d.snd ∈ H.ρ.faceVerts g := by
    rintro g (hg | hg)
    · refine Finset.mem_image.2 ⟨H.ρ.facePerm d, H.ρ.mem_darts.2 ?_, H.ρ.fst_facePerm d⟩
      rw [H.ρ.face_facePerm]
      exact hg
    · exact Finset.mem_image.2 ⟨d.symm, H.ρ.mem_darts.2 hg, rfl⟩
  refine ⟨d.snd, ?_, ?_, ?_, ?_⟩
  · intro h
    have hadj := d.adj
    rw [hdx, h] at hadj
    exact hadj.ne rfl
  · rcases hd with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hsnd_of F (Or.inr (h2.trans hb'))
    · exact hsnd_of F (Or.inl (h1.trans hb'))
  · rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hsnd_of f (Or.inl (h1.trans ha'))
    · exact hsnd_of f (Or.inr (h2.trans ha'))
  · rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Finset.mem_image.2 ⟨d, H.ρ.mem_darts.2 (h1.trans ha'), hedge⟩
    · refine Finset.mem_image.2 ⟨d.symm, H.ρ.mem_darts.2 (h2.trans ha'), ?_⟩
      rw [Dart.edge_symm]
      exact hedge

/-! ### The W realization -/

section W

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

theorem ctc_memFW (Rl : RealizationW H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) :
    ∀ w ∈ F, Rl.Vr s w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
  intro w hw
  obtain ⟨q, hq, hqw⟩ := List.mem_iff_getElem.1 hw
  have h1 := Rl.hface i s F hi q hq
  have h2 : F.getD q 0 = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    simpa using hqw
  rw [h2] at h1
  rw [← h1]
  exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr i) q

theorem ctc_faceVert_ofW (Rl : RealizationW H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) {y : V}
    (hy : y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i))) : ∃ u ∈ F, Rl.Vr s u = y := by
  obtain ⟨p, hp, hpy⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr i) y).1 hy
  rw [Rl.hlen i s F hi] at hp
  exact ⟨F.getD p 0, getD_mem_list F hp, by rw [← hpy, Rl.hface i s F hi p hp]⟩

theorem ctc_hlen0W (Rl : RealizationW H P f) : H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) = P.L := by
  have hF0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  rw [Rl.hlen 0 0 (List.range P.L) hF0]
  simp

theorem ctc_hfpW (Rl : RealizationW H P f) : ∀ p, p < P.L → H.ρ.fvert (Rl.Dr 0) p = Rl.R p := by
  intro p hp
  have hF0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  have h1 := Rl.hface 0 0 (List.range P.L) hF0 p (by simpa using hp)
  rw [h1, Rl.hR0 p hp]
  simp [List.getD_eq_getElem?_getD, hp]

theorem ctc_mem0W (Rl : RealizationW H P f) :
    ∀ p, p < P.L → Rl.R p ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
  intro p hp
  rw [← ctc_hfpW Rl p hp]
  exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) p

theorem ctc_onf_posW (Rl : RealizationW H P f) {y : V}
    (hy : y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0))) : ∃ p, p < P.L ∧ Rl.R p = y := by
  obtain ⟨p, hp, hpy⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr 0) y).1 hy
  rw [ctc_hlen0W Rl] at hp
  exact ⟨p, hp, by rw [← ctc_hfpW Rl p hp, hpy]⟩

/-- **Lemma 1.3 for a cluster face and `f`** (W realization). -/
theorem ctc_adj0W (Rl : RealizationW H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) (hs : s ≠ 0) {p q : ℕ} (hp : p < P.L) (hq : q < P.L)
    (hpq : p ≠ q) (hpF : Rl.R p ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)))
    (hqF : Rl.R q ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i))) :
    q = (p + 1) % P.L ∨ p = (q + 1) % P.L := by
  have hne : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr 0) := by
    rw [Rl.face0]
    exact Rl.hdistF i s F hi hs
  have hnorm : H.Normal (H.ρ.face (Rl.Dr i)) := by
    apply H.normal_of_faceLen_le
    rw [Rl.hlen i s F hi]
    exact Rl.hnormS i s F hi hs
  have hRinj : Rl.R p ≠ Rl.R q := by
    rw [Rl.hR0 p hp, Rl.hR0 q hq]
    exact Rl.hV0inj p q hp hq hpq
  obtain ⟨-, -, he⟩ := H.lemma13 _ _ hne (Or.inl hnorm) (Rl.R p) (Rl.R q) hRinj
    hpF hqF (ctc_mem0W Rl p hp) (ctc_mem0W Rl q hq)
  have := adj_pos_of_edge H (Rl.Dr 0) (p := p) (q := q) (by rw [ctc_hlen0W Rl]; exact hp)
    (by rw [ctc_hlen0W Rl]; exact hq) (by rw [ctc_hfpW Rl p hp, ctc_hfpW Rl q hq]; exact he)
  rw [ctc_hlen0W Rl] at this
  exact this

/-- **The block of a cluster face on `f`** (W realization). -/
theorem ctc_face_blockW (Rl : RealizationW H P f) (h4 : 4 ≤ P.L) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) (hs : s ≠ 0) :
    ∃ k, k < P.L ∧ ∀ j, j < P.L → (∃ v ∈ F, Rl.Vr s v = Rl.R j) → j = k ∨ j = (k + 1) % P.L := by
  classical
  have hS : ∀ j, j < P.L → (∃ v ∈ F, Rl.Vr s v = Rl.R j) →
      Rl.R j ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
    rintro j - ⟨v, hv, hvj⟩
    rw [← hvj]
    exact ctc_memFW Rl hi v hv
  by_cases h0 : ∃ j0, j0 < P.L ∧ ∃ v ∈ F, Rl.Vr s v = Rl.R j0
  · obtain ⟨j0, hj0, hS0⟩ := h0
    by_cases h1 : ∃ j1, j1 < P.L ∧ j1 ≠ j0 ∧ ∃ v ∈ F, Rl.Vr s v = Rl.R j1
    · obtain ⟨j1, hj1, hne, hS1⟩ := h1
      have a01 := ctc_adj0W Rl hi hs hj0 hj1 (Ne.symm hne) (hS j0 hj0 hS0) (hS j1 hj1 hS1)
      rcases a01 with a | a
      · refine ⟨j0, hj0, fun j hj hSj => ?_⟩
        by_contra hc
        push_neg at hc
        have hj1' : j ≠ j1 := by rw [a]; exact hc.2
        exact ctc_no_triangle h4 hj0 hj1 hj (Ne.symm hne) (Ne.symm hc.1) (Ne.symm hj1') (Or.inl a)
          (ctc_adj0W Rl hi hs hj0 hj (Ne.symm hc.1) (hS j0 hj0 hS0) (hS j hj hSj))
          (ctc_adj0W Rl hi hs hj1 hj (Ne.symm hj1') (hS j1 hj1 hS1) (hS j hj hSj))
      · refine ⟨j1, hj1, fun j hj hSj => ?_⟩
        by_contra hc
        push_neg at hc
        have hj0' : j ≠ j0 := by rw [a]; exact hc.2
        exact ctc_no_triangle h4 hj1 hj0 hj hne (Ne.symm hc.1) (Ne.symm hj0') (Or.inl a)
          (ctc_adj0W Rl hi hs hj1 hj (Ne.symm hc.1) (hS j1 hj1 hS1) (hS j hj hSj))
          (ctc_adj0W Rl hi hs hj0 hj (Ne.symm hj0') (hS j0 hj0 hS0) (hS j hj hSj))
    · refine ⟨j0, hj0, fun j hj hSj => Or.inl ?_⟩
      by_contra hc
      exact h1 ⟨j, hj, hc, hSj⟩
  · refine ⟨0, by omega, fun j hj hSj => ?_⟩
    exact absurd ⟨j, hj, hSj⟩ h0

/-- **Partner** (W realization). A vertex `v` of the cluster face `F` on `f` at `j` has another vertex `u` of `F` on
`f` at `j ± 1`. -/
theorem ctc_partnerW (Rl : RealizationW H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) (hs : s ≠ 0) {v j : ℕ} (hv : v ∈ F) (hj : j < P.L)
    (hvj : Rl.Vr s v = Rl.R j) :
    ∃ u ∈ F, u ≠ v ∧ ∃ j', j' < P.L ∧ Rl.Vr s u = Rl.R j' ∧
      (j' = (j + 1) % P.L ∨ j = (j' + 1) % P.L) := by
  have hne : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr 0) := by
    rw [Rl.face0]
    exact Rl.hdistF i s F hi hs
  have hxF := ctc_memFW Rl hi v hv
  have hxf : Rl.Vr s v ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    rw [hvj]
    exact ctc_mem0W Rl j hj
  obtain ⟨y, hyx, hyF, hyf, hye⟩ := ctc_partner_graph H hne hxf hxF
  obtain ⟨u, hu, hyu⟩ := ctc_faceVert_ofW Rl hi hyF
  obtain ⟨j', hj', hj'y⟩ := ctc_onf_posW Rl hyf
  refine ⟨u, hu, ?_, j', hj', hyu.trans hj'y.symm, ?_⟩
  · rintro rfl
    exact hyx hyu.symm
  · have he : s(H.ρ.fvert (Rl.Dr 0) j, H.ρ.fvert (Rl.Dr 0) j') ∈
        H.ρ.faceEdges (H.ρ.face (Rl.Dr 0)) := by
      rw [ctc_hfpW Rl j hj, ctc_hfpW Rl j' hj', ← hvj, hj'y]
      exact hye
    have := adj_pos_of_edge H (Rl.Dr 0) (by rw [ctc_hlen0W Rl]; exact hj)
      (by rw [ctc_hlen0W Rl]; exact hj') he
    rw [ctc_hlen0W Rl] at this
    exact this

end W

/-! ### The original realization -/

section R

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

theorem ctc_memF (Rl : Realization H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) :
    ∀ w ∈ F, Rl.Vr s w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
  intro w hw
  obtain ⟨q, hq, hqw⟩ := List.mem_iff_getElem.1 hw
  have h1 := Rl.hface i s F hi q hq
  have h2 : F.getD q 0 = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    simpa using hqw
  rw [h2] at h1
  rw [← h1]
  exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr i) q

theorem ctc_faceVert_of (Rl : Realization H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) {y : V}
    (hy : y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i))) : ∃ u ∈ F, Rl.Vr s u = y := by
  obtain ⟨p, hp, hpy⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr i) y).1 hy
  rw [Rl.hlen i s F hi] at hp
  exact ⟨F.getD p 0, getD_mem_list F hp, by rw [← hpy, Rl.hface i s F hi p hp]⟩

theorem ctc_hlen0 (Rl : Realization H P f) : H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) = P.L := by
  have hF0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  rw [Rl.hlen 0 0 (List.range P.L) hF0]
  simp

theorem ctc_hfp (Rl : Realization H P f) : ∀ p, p < P.L → H.ρ.fvert (Rl.Dr 0) p = Rl.R p := by
  intro p hp
  have hF0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  have h1 := Rl.hface 0 0 (List.range P.L) hF0 p (by simpa using hp)
  rw [h1, Rl.hR0 p hp]
  simp [List.getD_eq_getElem?_getD, hp]

theorem ctc_mem0 (Rl : Realization H P f) :
    ∀ p, p < P.L → Rl.R p ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
  intro p hp
  rw [← ctc_hfp Rl p hp]
  exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) p

theorem ctc_onf_pos (Rl : Realization H P f) {y : V}
    (hy : y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0))) : ∃ p, p < P.L ∧ Rl.R p = y := by
  obtain ⟨p, hp, hpy⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr 0) y).1 hy
  rw [ctc_hlen0 Rl] at hp
  exact ⟨p, hp, by rw [← ctc_hfp Rl p hp, hpy]⟩

/-- **Lemma 1.3 for a cluster face and `f`** (original realization). -/
theorem ctc_adj0 (Rl : Realization H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) (hs : s ≠ 0) {p q : ℕ} (hp : p < P.L) (hq : q < P.L)
    (hpq : p ≠ q) (hpF : Rl.R p ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)))
    (hqF : Rl.R q ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i))) :
    q = (p + 1) % P.L ∨ p = (q + 1) % P.L := by
  have hne : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr 0) := by
    rw [Rl.face0]
    exact Rl.hdistF i s F hi hs
  have hnorm : H.Normal (H.ρ.face (Rl.Dr i)) := by
    apply H.normal_of_faceLen_le
    rw [Rl.hlen i s F hi]
    exact Rl.hnorm i s F hi
  have hRinj : Rl.R p ≠ Rl.R q := by
    rw [Rl.hR0 p hp, Rl.hR0 q hq]
    exact Rl.hV0inj p q hp hq hpq
  obtain ⟨-, -, he⟩ := H.lemma13 _ _ hne (Or.inl hnorm) (Rl.R p) (Rl.R q) hRinj
    hpF hqF (ctc_mem0 Rl p hp) (ctc_mem0 Rl q hq)
  have := adj_pos_of_edge H (Rl.Dr 0) (p := p) (q := q) (by rw [ctc_hlen0 Rl]; exact hp)
    (by rw [ctc_hlen0 Rl]; exact hq) (by rw [ctc_hfp Rl p hp, ctc_hfp Rl q hq]; exact he)
  rw [ctc_hlen0 Rl] at this
  exact this

/-- **Partner** (original realization). -/
theorem ctc_partner (Rl : Realization H P f) {i s : ℕ} {F : List ℕ}
    (hi : (faceList P)[i]? = some (s, F)) (hs : s ≠ 0) {v j : ℕ} (hv : v ∈ F) (hj : j < P.L)
    (hvj : Rl.Vr s v = Rl.R j) :
    ∃ u ∈ F, u ≠ v ∧ ∃ j', j' < P.L ∧ Rl.Vr s u = Rl.R j' ∧
      (j' = (j + 1) % P.L ∨ j = (j' + 1) % P.L) := by
  have hne : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr 0) := by
    rw [Rl.face0]
    exact Rl.hdistF i s F hi hs
  have hxF := ctc_memF Rl hi v hv
  have hxf : Rl.Vr s v ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    rw [hvj]
    exact ctc_mem0 Rl j hj
  obtain ⟨y, hyx, hyF, hyf, hye⟩ := ctc_partner_graph H hne hxf hxF
  obtain ⟨u, hu, hyu⟩ := ctc_faceVert_of Rl hi hyF
  obtain ⟨j', hj', hj'y⟩ := ctc_onf_pos Rl hyf
  refine ⟨u, hu, ?_, j', hj', hyu.trans hj'y.symm, ?_⟩
  · rintro rfl
    exact hyx hyu.symm
  · have he : s(H.ρ.fvert (Rl.Dr 0) j, H.ρ.fvert (Rl.Dr 0) j') ∈
        H.ρ.faceEdges (H.ρ.face (Rl.Dr 0)) := by
      rw [ctc_hfp Rl j hj, ctc_hfp Rl j' hj', ← hvj, hj'y]
      exact hye
    have := adj_pos_of_edge H (Rl.Dr 0) (by rw [ctc_hlen0 Rl]; exact hj)
      (by rw [ctc_hlen0 Rl]; exact hj') he
    rw [ctc_hlen0 Rl] at this
    exact this

end R

#print axioms ctc_partner_graph
#print axioms ctc_face_blockW
#print axioms ctc_partnerW
#print axioms ctc_adj0
#print axioms ctc_partner

end Erdos64.Planar.HK.S3.Tree
