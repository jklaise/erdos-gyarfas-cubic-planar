/-
Erdős Problem 64 for cubic planar graphs: the HK leaves 2.2 (1), 2.3 (1), 2.3 (2) and 2.3 (4) with
label-level witnesses (Track S3L).

* `t23Chk P st n i j p q` (2.3 (1) with `n = 3`, 2.3 (2) with `n = 5`): distinct faces `i`, `j` of
  length `n` with a common label edge (edge `p` of `i`, edge `q` of `j`). Soundness: `item23_one`,
  `item23_two`.
* `t234Chk P st x i1 p1 i2 p2 i3 p3` (2.3 (4)): a label `x` on faces of lengths `3`, `5`, `6` at the
  positions `p1`, `p2`, `p3`. The three darts at the vertex of `x` are the three corners, so the
  corner lengths sum to `14 = 6 + 2 ^ 3`, which `item22_two 3` excludes.
* `h22Chk P st m idx` (2.2 (1)): an ordered list `idx` of faces, pairwise without a common label edge
  in the sense of `notSub`, each face after the first sharing a label edge with exactly one earlier
  face, with the length sum `2 n + 2 ^ m`. Soundness: `item22_one`.
-/
module

public import Erdos64.Planar.HK.S3.LeafFaces
public import Erdos64.Planar.Map.Cubic

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two faces of `H` share an edge. This is `HKData.FaceAdj` of `HK/S2/Base.lean`, which the S3 files
do not import; the two definitions have the same body. -/
def FaceAdjS (H : HK.HKData G) (f g : H.ρ.Face) : Prop :=
  ∃ e : Sym2 V, e ∈ H.ρ.faceEdges f ∧ e ∈ H.ρ.faceEdges g

/-- The four HK items used by the leaves, as hypotheses on the HK data `H`. They are the statements
`item23_one`, `item23_two`, `item22_one`, `item22_two` of `HK/S2/BaseItems.lean`. That file cannot be
imported together with the S3 files: `HK/S2/BaseFace.lean` and `HK/S3/ClusterExample.lean` both declare
`Erdos64.Planar.RotationSystem.fvert_mem_faceVerts`. -/
structure HKItems (H : HK.HKData G) : Prop where
  i23_one : ∀ f g : H.ρ.Face, H.ρ.faceLen f = 3 → H.ρ.faceLen g = 3 → f ≠ g → ¬ FaceAdjS H f g
  i23_two : ∀ f g : H.ρ.Face, H.ρ.faceLen f = 5 → H.ρ.faceLen g = 5 → f ≠ g → ¬ FaceAdjS H f g
  i23_three : ∀ f g h : H.ρ.Face, H.ρ.faceLen f = 6 → H.ρ.faceLen g = 3 → H.ρ.faceLen h = 3 →
    FaceAdjS H f g → FaceAdjS H f h → g = h
  i22_one : ∀ (n m : ℕ), 2 ≤ m → m ≤ 7 → ∀ (f : ℕ → H.ρ.Face),
    (∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) →
    (∀ i, 1 ≤ i → i ≤ n → ∃! j, j < i ∧ FaceAdjS H (f i) (f j)) →
    ∑ i ∈ Finset.range (n + 1), H.ρ.faceLen (f i) ≠ 2 * n + 2 ^ m
  i22_two : ∀ d : G.Dart, H.ρ.faceLen (H.ρ.face d) + H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) +
    H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 6 + 2 ^ 3

/-! ### Darts at one vertex -/

/-- The darts with one tail form the rotation orbit of one of them: a dart `e` with the tail of `d` is
`d`, `rot d`, or `rot (rot d)` in a cubic graph. -/
theorem rot_star3 (ρ : RotationSystem G) (hreg : G.IsRegularOfDegree 3) (d e : G.Dart)
    (h : e.fst = d.fst) : e = d ∨ e = ρ.rot d ∨ e = ρ.rot (ρ.rot d) := by
  obtain ⟨n, hn⟩ := (ρ.sameCycle_of_fst_eq d e h.symm).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  have h3 : (⇑ρ.rot)^[n % Function.minimalPeriod (⇑ρ.rot) d] d = (⇑ρ.rot)^[n] d :=
    Function.iterate_mod_minimalPeriod_eq
  rw [ρ.minimalPeriod_rot_of_cubic hreg d] at h3
  have hpe : (⇑ρ.rot)^[n % 3] d = e := h3.trans hn
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · left
    rw [h0] at hpe
    exact hpe.symm
  · right
    left
    rw [h1] at hpe
    exact hpe.symm
  · right
    right
    rw [h2] at hpe
    exact hpe.symm

/-- The faces of the darts with one tail are the faces of `d`, `rot d`, `rot (rot d)`. -/
theorem rot_star_faces (ρ : RotationSystem G) (hreg : G.IsRegularOfDegree 3) (d e : G.Dart)
    (h : e.fst = d.fst) :
    ρ.face e = ρ.face d ∨ ρ.face e = ρ.face (ρ.rot d) ∨
      ρ.face e = ρ.face (ρ.rot (ρ.rot d)) := by
  rcases rot_star3 ρ hreg d e h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Three distinct corner faces at one vertex, of lengths `3`, `5`, `6` through the darts `e2`, `e3`
with the tail of `d`, give the total `14`, which `item22_two 3` excludes. -/
theorem three_faces_False {H : HK.HKData G} (hI : HKItems H) (d e2 e3 : G.Dart) (h2 : e2.fst = d.fst)
    (h3 : e3.fst = d.fst) (hA : H.ρ.faceLen (H.ρ.face d) = 3)
    (hB : H.ρ.faceLen (H.ρ.face e2) = 5) (hC : H.ρ.faceLen (H.ρ.face e3) = 6) : False := by
  have l2 : H.ρ.faceLen (H.ρ.face e2) = H.ρ.faceLen (H.ρ.face d) ∨
      H.ρ.faceLen (H.ρ.face e2) = H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) ∨
      H.ρ.faceLen (H.ρ.face e2) = H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) := by
    rcases rot_star_faces H.ρ H.cubic d e2 h2 with e | e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inr (Or.inr (by rw [e]))
  have l3 : H.ρ.faceLen (H.ρ.face e3) = H.ρ.faceLen (H.ρ.face d) ∨
      H.ρ.faceLen (H.ρ.face e3) = H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) ∨
      H.ρ.faceLen (H.ρ.face e3) = H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) := by
    rcases rot_star_faces H.ρ H.cubic d e3 h3 with e | e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inr (Or.inr (by rw [e]))
  have hfin : H.ρ.faceLen (H.ρ.face d) + H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) +
      H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 14 := by
    omega
  exact hI.i22_two d (hfin.trans (by norm_num))

/-! ### Label-level facts about faces -/

/-- A face entry of a given positive length: the face is in `faceList` with that cycle length. -/
theorem entry_of_faceLenP {P : Pair} {i n : ℕ} (h : faceLenP P i = n) (hn : n ≠ 0) :
    ∃ s c, (faceList P)[i]? = some (s, c) ∧ c.length = n := by
  unfold faceLenP at h
  rcases hfe : faceEntry P i with _ | ⟨s, c⟩
  · rw [hfe] at h
    exact absurd (show n = 0 from h.symm) hn
  · rw [hfe] at h
    exact ⟨s, c, hfe, h⟩

/-- A complete face is in `faceList`. -/
theorem entry_of_done {P : Pair} {st : State} {i : ℕ} (h : faceDone P st i = true) :
    ∃ s c, (faceList P)[i]? = some (s, c) := by
  unfold faceDone at h
  rcases hfe : faceEntry P i with _ | ⟨s, c⟩
  · rw [hfe] at h
    simp at h
  · exact ⟨s, c, hfe⟩

/-- The data of a complete face of a good state. -/
theorem face_data_of_done {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} {i : ℕ} (hd : faceDone P st i = true) :
    ∃ s c, (faceList P)[i]? = some (s, c) ∧
      (∀ p, p < c.length → ∃ a, (labFace st (s, c))[p]? = some (some a)) ∧
      H.ρ.faceLen (H.ρ.face (Rl.Dr i)) = c.length := by
  obtain ⟨s, c, hc⟩ := entry_of_done hd
  exact ⟨s, c, hc, faceDone_spec hc hd, Rl.hlen i s c hc⟩

/-- The label at a position of a face, as a Boolean. -/
def labAtF (P : Pair) (st : State) (i p x : ℕ) : Bool :=
  match faceEntry P i with
  | some fc => decide ((labFace st fc)[p]? = some (some x))
  | none => false

theorem labAtF_spec {P : Pair} {st : State} {i p x s : ℕ} {c : List ℕ}
    (he : (faceList P)[i]? = some (s, c)) (h : labAtF P st i p x = true) :
    (labFace st (s, c))[p]? = some (some x) := by
  have hfe : faceEntry P i = some (s, c) := he
  unfold labAtF at h
  rw [hfe] at h
  simpa using h

/-- A real edge of a face at a position: the two ends are realised by the labels there. -/
theorem faceAdj_of_edge {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i j p q x y : ℕ}
    (he : edgeAt P st i p = some (x, y)) (ho : edgeHas P st x y j q = true) :
    FaceAdjS H (H.ρ.face (Rl.Dr i)) (H.ρ.face (Rl.Dr j)) := by
  obtain ⟨s1, c1, hi1, hx1, hy1⟩ := edgeAt_spec P st i p x y he
  obtain ⟨a, b, hab, hab2⟩ := edgeHas_spec ho
  obtain ⟨s2, c2, hj2, hx2, hy2⟩ := edgeAt_spec P st j q a b hab
  have h1 := edge_at_real Rl hG hi1 hx1 hy1
  have h2 := edge_at_real Rl hG hj2 hx2 hy2
  show ∃ e : Sym2 V, e ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr i)) ∧
    e ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr j))
  refine ⟨s(Rl.R x, Rl.R y), h1, ?_⟩
  rcases hab2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb] at h2
    exact h2
  · rw [Sym2.eq_swap]
    rw [ha, hb] at h2
    exact h2

/-- A shared label edge gives adjacency of the real faces. -/
theorem sharesEdge_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i j : ℕ} (h : sharesEdge P st i j = true) :
    FaceAdjS H (H.ρ.face (Rl.Dr i)) (H.ρ.face (Rl.Dr j)) := by
  unfold sharesEdge at h
  obtain ⟨e, he, hq⟩ := List.any_eq_true.1 h
  obtain ⟨x, y⟩ := e
  obtain ⟨p, -, hpe⟩ := mem_labEdges he
  obtain ⟨q, -, hqe⟩ := List.any_eq_true.1 hq
  exact faceAdj_of_edge Rl hG hpe hqe

/-- Adjacent complete faces of a good state share a label edge. -/
theorem faceAdj_sharesEdge {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i j s1 s2 : ℕ} {c1 c2 : List ℕ}
    (hi : (faceList P)[i]? = some (s1, c1)) (hj : (faceList P)[j]? = some (s2, c2))
    (hdi : ∀ p, p < c1.length → ∃ a, (labFace st (s1, c1))[p]? = some (some a))
    (hdj : ∀ p, p < c2.length → ∃ a, (labFace st (s2, c2))[p]? = some (some a))
    (h : FaceAdjS H (H.ρ.face (Rl.Dr i)) (H.ρ.face (Rl.Dr j))) :
    sharesEdge P st i j = true := by
  unfold FaceAdjS at h
  obtain ⟨e, he1, he2⟩ := h
  have hlen1 := Rl.hlen i s1 c1 hi
  obtain ⟨q, hq, hqe⟩ := (H.ρ.mem_faceEdges_iff_exists (Rl.Dr i) e).1 he1
  have hq' : q < c1.length := by
    rw [← hlen1]
    exact hq
  obtain ⟨a, b, ha, hb, hedge⟩ := real_edge_pos Rl hG hi hdi hq'
  have he : s(Rl.R a, Rl.R b) = e := hedge.symm.trans hqe
  have hA : a < P.L ∨ a ∈ st.map Prod.snd := lab_mem Rl hi ha
  have hB : b < P.L ∨ b ∈ st.map Prod.snd := lab_mem Rl hi hb
  have he2' : s(Rl.R a, Rl.R b) ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr j)) := by
    rw [he]
    exact he2
  obtain ⟨q2, hq2, hq2e⟩ := label_of_real_edge Rl hG hj hdj hA hB he2'
  have hmemE : (a, b) ∈ labEdges P st i :=
    List.mem_filterMap.2 ⟨q, List.mem_range.2 (by rw [faceLenP_eq hi]; exact hq'),
      edgeAt_of_labs hi hq' ha hb⟩
  have hany : (List.range (faceLenP P j)).any (fun q' => edgeHas P st a b j q') = true :=
    List.any_eq_true.2 ⟨q2, List.mem_range.2 (by rw [faceLenP_eq hj]; exact hq2), hq2e⟩
  unfold sharesEdge
  exact List.any_eq_true.2 ⟨(a, b), hmemE, hany⟩

/-! ### 2.3 (1) and 2.3 (2): two distinct faces of one length with a common label edge -/

/-- The label-level check of HK 2.3 (1) (`n = 3`) and 2.3 (2) (`n = 5`). -/
def t23Chk (P : Pair) (st : State) (n i j p q : ℕ) : Bool :=
  distinctChk P i j && decide (faceLenP P i = n) && decide (faceLenP P j = n) &&
    (match edgeAt P st i p with
     | some (x, y) => edgeHas P st x y j q
     | none => false)

/-- Soundness of the 2.3 check for a length `n` with the item `hitem`. -/
theorem t23_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {n i j p q : ℕ} (hn : n ≠ 0)
    (hitem : ∀ g k : H.ρ.Face, H.ρ.faceLen g = n → H.ρ.faceLen k = n → g ≠ k → ¬ FaceAdjS H g k)
    (h : t23Chk P st n i j p q = true) : False := by
  unfold t23Chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hli⟩, hlj⟩, hm⟩ := h
  rcases hE : edgeAt P st i p with _ | ⟨x, y⟩
  · simp [hE] at hm
  · simp only [hE] at hm
    obtain ⟨si, ci, hi, hci⟩ := entry_of_faceLenP hli hn
    obtain ⟨sj, cj, hj, hcj⟩ := entry_of_faceLenP hlj hn
    have hadj := faceAdj_of_edge Rl hG hE hm
    have hne := distinct_real Rl hd
    have hL1 : H.ρ.faceLen (H.ρ.face (Rl.Dr i)) = n := by
      rw [Rl.hlen i si ci hi, hci]
    have hL2 : H.ρ.faceLen (H.ρ.face (Rl.Dr j)) = n := by
      rw [Rl.hlen j sj cj hj, hcj]
    exact hitem _ _ hL1 hL2 hne hadj

/-- HK 2.3 (1): two distinct `3`-faces are not adjacent. -/
theorem t231_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) {st : State} (hG : Good Rl st) {i j p q : ℕ}
    (h : t23Chk P st 3 i j p q = true) : False :=
  t23_sound (n := 3) Rl hG (by norm_num) (fun g k hg hk hgk => hI.i23_one g k hg hk hgk) h

/-- HK 2.3 (2): two distinct `5`-faces are not adjacent. -/
theorem t232_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) {st : State} (hG : Good Rl st) {i j p q : ℕ}
    (h : t23Chk P st 5 i j p q = true) : False :=
  t23_sound (n := 5) Rl hG (by norm_num) (fun g k hg hk hgk => hI.i23_two g k hg hk hgk) h

/-! ### 2.3 (4): three corner faces of lengths 3, 5, 6 at one vertex -/

/-- The label-level check of HK 2.3 (4): the label `x` is at position `p1` of face `i1` (length 3),
`p2` of `i2` (length 5), and `p3` of `i3` (length 6). -/
def t234Chk (P : Pair) (st : State) (x i1 p1 i2 p2 i3 p3 : ℕ) : Bool :=
  decide (faceLenP P i1 = 3) && decide (faceLenP P i2 = 5) && decide (faceLenP P i3 = 6) &&
    labAtF P st i1 p1 x && labAtF P st i2 p2 x && labAtF P st i3 p3 x

theorem t234_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) {st : State} (hG : Good Rl st) {x i1 p1 i2 p2 i3 p3 : ℕ}
    (h : t234Chk P st x i1 p1 i2 p2 i3 p3 = true) : False := by
  unfold t234Chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl1, hl2⟩, hl3⟩, hx1⟩, hx2⟩, hx3⟩ := h
  obtain ⟨s1, c1, he1, hc1⟩ := entry_of_faceLenP hl1 (by norm_num)
  obtain ⟨s2, c2, he2, hc2⟩ := entry_of_faceLenP hl2 (by norm_num)
  obtain ⟨s3, c3, he3, hc3⟩ := entry_of_faceLenP hl3 (by norm_num)
  have k1 := labAtF_spec he1 hx1
  have k2 := labAtF_spec he2 hx2
  have k3 := labAtF_spec he3 hx3
  have r1 : H.ρ.fvert (Rl.Dr i1) p1 = Rl.R x := labAt_real Rl hG he1 (lt_of_labFace k1) k1
  have r2 : H.ρ.fvert (Rl.Dr i2) p2 = Rl.R x := labAt_real Rl hG he2 (lt_of_labFace k2) k2
  have r3 : H.ρ.fvert (Rl.Dr i3) p3 = Rl.R x := labAt_real Rl hG he3 (lt_of_labFace k3) k3
  have f1 : (H.ρ.fdart (Rl.Dr i1) p1).fst = Rl.R x := r1
  have f2 : (H.ρ.fdart (Rl.Dr i2) p2).fst = Rl.R x := r2
  have f3 : (H.ρ.fdart (Rl.Dr i3) p3).fst = Rl.R x := r3
  have hA : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (Rl.Dr i1) p1)) = 3 := by
    rw [H.ρ.face_fdart, Rl.hlen i1 s1 c1 he1, hc1]
  have hB : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (Rl.Dr i2) p2)) = 5 := by
    rw [H.ρ.face_fdart, Rl.hlen i2 s2 c2 he2, hc2]
  have hC : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (Rl.Dr i3) p3)) = 6 := by
    rw [H.ρ.face_fdart, Rl.hlen i3 s3 c3 he3, hc3]
  have t2 : (H.ρ.fdart (Rl.Dr i2) p2).fst = (H.ρ.fdart (Rl.Dr i1) p1).fst := by
    rw [f1, f2]
  have t3 : (H.ρ.fdart (Rl.Dr i3) p3).fst = (H.ρ.fdart (Rl.Dr i1) p1).fst := by
    rw [f1, f3]
  exact three_faces_False hI (H.ρ.fdart (Rl.Dr i1) p1) (H.ρ.fdart (Rl.Dr i2) p2)
    (H.ρ.fdart (Rl.Dr i3) p3) t2 t3 hA hB hC

/-! ### 2.3 (3): a 6-face with two distinct 3-faces that share label edges with it -/

/-- The label-level check of HK 2.3 (3): the face `f` (length 6) has a label edge at position `p` shared
with `g` (position `q`), and a label edge at position `p'` shared with `h` (position `s`); `g` and `h`
are distinct faces of length 3. -/
def t233Chk (P : Pair) (st : State) (f g h p q p' s : ℕ) : Bool :=
  decide (faceLenP P f = 6) && decide (faceLenP P g = 3) && decide (faceLenP P h = 3) &&
    distinctChk P g h &&
    (match edgeAt P st f p with
     | some (x, y) => edgeHas P st x y g q
     | none => false) &&
    (match edgeAt P st f p' with
     | some (u, v) => edgeHas P st u v h s
     | none => false)

theorem t233_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) {st : State} (hG : Good Rl st) {i j k p q p' s : ℕ}
    (h : t233Chk P st i j k p q p' s = true) : False := by
  unfold t233Chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hli, hlj⟩, hlk⟩, hd⟩, hm1⟩, hm2⟩ := h
  rcases hE1 : edgeAt P st i p with _ | ⟨x, y⟩
  · simp [hE1] at hm1
  rcases hE2 : edgeAt P st i p' with _ | ⟨u, v⟩
  · simp [hE2] at hm2
  simp only [hE1] at hm1
  simp only [hE2] at hm2
  obtain ⟨si, ci, hi, hci⟩ := entry_of_faceLenP hli (by norm_num)
  obtain ⟨sj, cj, hj, hcj⟩ := entry_of_faceLenP hlj (by norm_num)
  obtain ⟨sk, ck, hk, hck⟩ := entry_of_faceLenP hlk (by norm_num)
  have ha1 := faceAdj_of_edge Rl hG hE1 hm1
  have ha2 := faceAdj_of_edge Rl hG hE2 hm2
  have hL1 : H.ρ.faceLen (H.ρ.face (Rl.Dr i)) = 6 := by
    rw [Rl.hlen i si ci hi, hci]
  have hL2 : H.ρ.faceLen (H.ρ.face (Rl.Dr j)) = 3 := by
    rw [Rl.hlen j sj cj hj, hcj]
  have hL3 : H.ρ.faceLen (H.ρ.face (Rl.Dr k)) = 3 := by
    rw [Rl.hlen k sk ck hk, hck]
  have heq := hI.i23_three (H.ρ.face (Rl.Dr i)) (H.ρ.face (Rl.Dr j)) (H.ρ.face (Rl.Dr k)) hL1 hL2
    hL3 ha1 ha2
  exact distinct_real Rl hd heq

/-! ### 2.2 (1): an induced tree of faces -/

theorem h22_sum_range_getD (g : ℕ → ℕ) : ∀ (l : List ℕ),
    ∑ t ∈ Finset.range l.length, g (l.getD t 0) = (l.map g).sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [h22_sum_range_getD g l]
    omega

/-- A list of length one is a singleton. -/
theorem exists_of_length_one {α : Type*} : ∀ (l : List α), l.length = 1 → ∃ a, l = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], h => absurd h (by simp)
  | a :: b :: l, h => absurd h (by simp only [List.length_cons]; omega)

/-- The label-level check of HK 2.2 (1): the faces `idx` are distinct (no `notSub` pair fails), each
face after the first shares a label edge with exactly one earlier face, the lengths sum to
`2 (len - 1) + 2 ^ m`, and `2 ≤ m ≤ 7`. -/
def h22Chk (P : Pair) (st : State) (m : ℕ) (idx : List ℕ) : Bool :=
  decide (2 ≤ m ∧ m ≤ 7) && decide (idx ≠ []) &&
  decide ((idx.map (faceLenP P)).sum = 2 * (idx.length - 1) + 2 ^ m) &&
  idx.all (fun i => faceDone P st i) &&
  (List.range idx.length).all (fun a => (List.range idx.length).all (fun b =>
    decide (¬ a < b) || notSub P st (idx.getD a 0) (idx.getD b 0))) &&
  (List.range idx.length).all (fun t =>
    decide (¬ 1 ≤ t) || (((List.range t).filter (fun s =>
      sharesEdge P st (idx.getD t 0) (idx.getD s 0))).length == 1))

theorem h22_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) {st : State} (hG : Good Rl st) {m : ℕ} {idx : List ℕ}
    (h : h22Chk P st m idx = true) : False := by
  unfold h22Chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hmr, hne⟩, hsumc⟩, hdone⟩, hdist⟩, htr⟩ := h
  obtain ⟨hm2, hm7⟩ := hmr
  have hpos : 0 < idx.length := by
    cases idx with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  obtain ⟨n, hn⟩ : ∃ n, idx.length = n + 1 := ⟨idx.length - 1, by omega⟩
  have hdat : ∀ t, t < idx.length → ∃ s c, (faceList P)[idx.getD t 0]? = some (s, c) ∧
      (∀ p, p < c.length → ∃ a, (labFace st (s, c))[p]? = some (some a)) ∧
      H.ρ.faceLen (H.ρ.face (Rl.Dr (idx.getD t 0))) = c.length := by
    intro t ht
    exact face_data_of_done Rl (hdone (idx.getD t 0) (getD_mem_list idx ht))
  have hinj : ∀ i ≤ n, ∀ j ≤ n, H.ρ.face (Rl.Dr (idx.getD i 0)) =
      H.ρ.face (Rl.Dr (idx.getD j 0)) → i = j := by
    intro i hi j hj hij
    by_contra hne'
    have hi' : i < idx.length := by omega
    have hj' : j < idx.length := by omega
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have hnot : notSub P st (idx.getD i 0) (idx.getD j 0) = true :=
        (hdist i hi' j hj').resolve_left (not_not.mpr hlt)
      obtain ⟨sj, cj, hcj, hdj, -⟩ := hdat j hj'
      exact face_ne_of_notSub Rl hG hcj hdj hnot hij
    · have hnot : notSub P st (idx.getD j 0) (idx.getD i 0) = true :=
        (hdist j hj' i hi').resolve_left (not_not.mpr hgt)
      obtain ⟨si, ci, hci, hdi, -⟩ := hdat i hi'
      exact face_ne_of_notSub Rl hG hci hdi hnot hij.symm
  have htree : ∀ i, 1 ≤ i → i ≤ n → ∃! j, j < i ∧
      FaceAdjS H (H.ρ.face (Rl.Dr (idx.getD i 0))) (H.ρ.face (Rl.Dr (idx.getD j 0))) := by
    intro i hi1 hin
    have hi' : i < idx.length := by omega
    have hcnt : ((List.range i).filter (fun s =>
        sharesEdge P st (idx.getD i 0) (idx.getD s 0))).length = 1 :=
      (htr i hi').resolve_left (not_not.mpr hi1)
    obtain ⟨s0, hs0⟩ := exists_of_length_one _ hcnt
    have hmem0 : s0 ∈ (List.range i).filter (fun s =>
        sharesEdge P st (idx.getD i 0) (idx.getD s 0)) := by
      rw [hs0]
      exact List.mem_singleton_self s0
    obtain ⟨hr0, hsh0⟩ := List.mem_filter.1 hmem0
    refine ExistsUnique.intro s0 ⟨List.mem_range.1 hr0, sharesEdge_sound Rl hG hsh0⟩ ?_
    rintro y ⟨hyi, hyadj⟩
    have hy' : y < idx.length := by omega
    obtain ⟨si, ci, hi2, hdi2, -⟩ := hdat i hi'
    obtain ⟨sy, cy, hy2, hdy2, -⟩ := hdat y hy'
    have hsh := faceAdj_sharesEdge Rl hG hi2 hy2 hdi2 hdy2 hyadj
    have hymem : y ∈ (List.range i).filter (fun s =>
        sharesEdge P st (idx.getD i 0) (idx.getD s 0)) :=
      List.mem_filter.2 ⟨List.mem_range.2 hyi, hsh⟩
    rw [hs0] at hymem
    exact List.mem_singleton.1 hymem
  have hsumF : ∑ i ∈ Finset.range (n + 1), H.ρ.faceLen (H.ρ.face (Rl.Dr (idx.getD i 0))) =
      2 * n + 2 ^ m := by
    have hA : ∀ t ∈ Finset.range (n + 1), H.ρ.faceLen (H.ρ.face (Rl.Dr (idx.getD t 0))) =
        faceLenP P (idx.getD t 0) := by
      intro t ht
      have ht' : t < idx.length := by
        have := Finset.mem_range.1 ht
        omega
      obtain ⟨s, c, hc, -, hl⟩ := hdat t ht'
      rw [hl, faceLenP_eq hc]
    rw [Finset.sum_congr rfl hA, ← hn]
    have hsL := h22_sum_range_getD (faceLenP P) idx
    rw [hsL, hsumc, hn, Nat.add_sub_cancel]
  exact hI.i22_one n m hm2 hm7 (fun t => H.ρ.face (Rl.Dr (idx.getD t 0))) hinj htree hsumF

#print axioms t231_sound
#print axioms t232_sound
#print axioms t234_sound
#print axioms h22_sound

end Erdos64.Planar.HK.S3.Tree
