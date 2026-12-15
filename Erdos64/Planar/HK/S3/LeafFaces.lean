/-
Erdős Problem 64 for cubic planar graphs: label-level facts about faces for the new leaves (Track S3L).

A face of the state is complete when each of its positions carries a decided label (`faceDone`).
For a good state, a real edge of a complete face is an edge of the face at some position
(`label_of_real_edge`). A shared f-edge gives the equality of two real faces for any good state
(`entry_face_eq_st`, a copy of `entry_face_eq` with an arbitrary state in place of `initState`).
-/
module

public import Erdos64.Planar.HK.S3.TreeSound

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of positions of face `i` of `faceList` (`0` when there is no such face). -/
def faceLenP (P : Pair) (i : ℕ) : ℕ :=
  match faceEntry P i with
  | some fc => fc.2.length
  | none => 0

/-- Face `i` is complete: each of its positions carries a decided label. -/
def faceDone (P : Pair) (st : State) (i : ℕ) : Bool :=
  match faceEntry P i with
  | some fc => (labFace st fc).all (fun o => o.isSome)
  | none => false

/-- The label edges of face `i`: the pairs of labels at the positions `p` and `p+1`, where both are
decided. -/
def labEdges (P : Pair) (st : State) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range (faceLenP P i)).filterMap (fun p => edgeAt P st i p)

/-- Face `i` has a label edge that is not a label edge of face `j`. -/
def notSub (P : Pair) (st : State) (i j : ℕ) : Bool :=
  (labEdges P st i).any (fun e =>
    !((List.range (faceLenP P j)).any (fun q => edgeHas P st e.1 e.2 j q)))

/-- Faces `i` and `j` share a label edge. -/
def sharesEdge (P : Pair) (st : State) (i j : ℕ) : Bool :=
  (labEdges P st i).any (fun e =>
    (List.range (faceLenP P j)).any (fun q => edgeHas P st e.1 e.2 j q))

/-- The number of positions of a face of `faceList` is the length of its cycle. -/
theorem faceLenP_eq {P : Pair} {j s : ℕ} {cyc : List ℕ} (hj : (faceList P)[j]? = some (s, cyc)) :
    faceLenP P j = cyc.length := by
  unfold faceLenP faceEntry
  rw [hj]

/-- A label edge of face `i` comes from a position of face `i`. -/
theorem mem_labEdges {P : Pair} {st : State} {i : ℕ} {e : ℕ × ℕ} (h : e ∈ labEdges P st i) :
    ∃ p, p < faceLenP P i ∧ edgeAt P st i p = some e := by
  unfold labEdges at h
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.1 h
  exact ⟨p, List.mem_range.1 hp, hpe⟩

/-- A complete face: the labels of the face are decided at every position. -/
theorem faceDone_spec {P : Pair} {st : State} {j s : ℕ} {cyc : List ℕ}
    (hj : (faceList P)[j]? = some (s, cyc)) (hd : faceDone P st j = true) :
    ∀ p, p < cyc.length → ∃ a, (labFace st (s, cyc))[p]? = some (some a) := by
  intro p hp
  have hfe : faceEntry P j = some (s, cyc) := hj
  simp only [faceDone, hfe] at hd
  have hl : (labFace st (s, cyc)).length = cyc.length := by simp [labFace]
  have hp' : p < (labFace st (s, cyc)).length := by rw [hl]; exact hp
  have hall := List.all_eq_true.1 hd _ (List.getElem_mem hp')
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hall
  exact ⟨a, by rw [List.getElem?_eq_getElem hp', ha]⟩

/-- Two decided labels at the positions `q` and `q+1` (modulo the length) of a face give its edge. -/
theorem edgeAt_of_labs {P : Pair} {st : State} {j s : ℕ} {cyc : List ℕ} {q a b : ℕ}
    (hj : (faceList P)[j]? = some (s, cyc)) (hq : q < cyc.length)
    (ha : (labFace st (s, cyc))[q]? = some (some a))
    (hb : (labFace st (s, cyc))[(q + 1) % cyc.length]? = some (some b)) :
    edgeAt P st j q = some (a, b) := by
  have h1 : edgeAt P st j q = edgeAtL (labFace st (s, cyc)) q := by
    unfold edgeAt
    rw [hj]
  have hl : (labFace st (s, cyc)).length = cyc.length := by simp [labFace]
  rw [h1]
  unfold edgeAtL
  rw [hl, ha, hb]

/-- A shared label pair of an edge gives `edgeHas` at that position. -/
theorem edgeHas_of_edgeAt {P : Pair} {st : State} {i p x y a b : ℕ}
    (he : edgeAt P st i p = some (a, b)) (ho : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    edgeHas P st x y i p = true := by
  unfold edgeHas
  rw [he]
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- On a complete face, the real edge at position `p` is the edge of its two decided labels. -/
theorem real_edge_pos {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {j s : ℕ} {cyc : List ℕ} (hj : (faceList P)[j]? = some (s, cyc))
    (hd : ∀ p, p < cyc.length → ∃ a, (labFace st (s, cyc))[p]? = some (some a))
    {p : ℕ} (hp : p < cyc.length) :
    ∃ a b, (labFace st (s, cyc))[p]? = some (some a) ∧
      (labFace st (s, cyc))[(p + 1) % cyc.length]? = some (some b) ∧
      (H.ρ.fdart (Rl.Dr j) p).edge = s(Rl.R a, Rl.R b) := by
  obtain ⟨a, ha⟩ := hd p hp
  have hq : (p + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
  obtain ⟨b, hb⟩ := hd ((p + 1) % cyc.length) hq
  refine ⟨a, b, ha, hb, ?_⟩
  have hlen := Rl.hlen j s cyc hj
  have hp' : p < H.ρ.faceLen (H.ρ.face (Rl.Dr j)) := by rw [hlen]; exact hp
  have hfs := fvert_succ_mod H (Rl.Dr j) hp'
  rw [hlen] at hfs
  rw [H.ρ.edge_fdart, ← hfs, labAt_real Rl hG hj hp ha, labAt_real Rl hG hj hq hb]

/-- A real edge of a complete face `j`, with both ends realised by labels `x`, `y` of the state, is
an edge of face `j` at some position. -/
theorem label_of_real_edge {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {j s : ℕ} {cyc : List ℕ} (hj : (faceList P)[j]? = some (s, cyc))
    (hd : ∀ p, p < cyc.length → ∃ a, (labFace st (s, cyc))[p]? = some (some a))
    {x y : ℕ} (hx : x < P.L ∨ x ∈ st.map Prod.snd) (hy : y < P.L ∨ y ∈ st.map Prod.snd)
    (he : s(Rl.R x, Rl.R y) ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr j))) :
    ∃ q, q < cyc.length ∧ edgeHas P st x y j q = true := by
  have hlen := Rl.hlen j s cyc hj
  obtain ⟨q, hq, hqe⟩ := (H.ρ.mem_faceEdges_iff_exists (Rl.Dr j) _).1 he
  have hq' : q < cyc.length := by rw [← hlen]; exact hq
  obtain ⟨a, b, ha, hb, hedge⟩ := real_edge_pos Rl hG hj hd hq'
  have he2 : s(Rl.R a, Rl.R b) = s(Rl.R x, Rl.R y) := hedge.symm.trans hqe
  have hA : a < P.L ∨ a ∈ st.map Prod.snd := lab_mem Rl hj ha
  have hB : b < P.L ∨ b ∈ st.map Prod.snd := lab_mem Rl hj hb
  have hab : edgeAt P st j q = some (a, b) := edgeAt_of_labs hj hq' ha hb
  refine ⟨q, hq', ?_⟩
  rcases Sym2.eq_iff.1 he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hax : a = x := hG.2.2 a x hA hx h1
    have hby : b = y := hG.2.2 b y hB hy h2
    exact edgeHas_of_edgeAt hab (Or.inl ⟨hax, hby⟩)
  · have hay : a = y := hG.2.2 a y hA hy h1
    have hbx : b = x := hG.2.2 b x hB hx h2
    exact edgeHas_of_edgeAt hab (Or.inr ⟨hay, hbx⟩)

/-- The real faces of two complete faces that differ are not equal when some label edge of the
first is not a label edge of the second. -/
theorem face_ne_of_notSub {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i j s2 : ℕ} {c2 : List ℕ} (hj : (faceList P)[j]? = some (s2, c2))
    (hdj : ∀ p, p < c2.length → ∃ a, (labFace st (s2, c2))[p]? = some (some a))
    (hn : notSub P st i j = true) :
    H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr j) := by
  intro heq
  unfold notSub at hn
  obtain ⟨e, he, hq⟩ := List.any_eq_true.1 hn
  obtain ⟨p, -, hpe⟩ := mem_labEdges he
  obtain ⟨x, y⟩ := e
  obtain ⟨s1, c1, hi1, hx1, hy1⟩ := edgeAt_spec P st i p x y hpe
  have hedge := edge_at_real Rl hG hi1 hx1 hy1
  have hx : x < P.L ∨ x ∈ st.map Prod.snd := lab_mem Rl hi1 hx1
  have hy : y < P.L ∨ y ∈ st.map Prod.snd := lab_mem Rl hi1 hy1
  rw [heq] at hedge
  obtain ⟨q, hq', hqe⟩ := label_of_real_edge Rl hG hj hdj hx hy hedge
  have hmem : (List.range (faceLenP P j)).any (fun q => edgeHas P st x y j q) = true :=
    List.any_eq_true.2 ⟨q, List.mem_range.2 (by rw [faceLenP_eq hj]; exact hq'), hqe⟩
  have hq2 : (List.range (faceLenP P j)).any (fun q => edgeHas P st x y j q) = false := by
    simpa using hq
  rw [hmem] at hq2
  exact absurd hq2 (by decide)

/-- The f-edge equality of two faces, for any good state: a copy of `entry_face_eq`. -/
theorem entry_face_eq_st {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i j si sj : ℕ} {ci cj : List ℕ} {p q k : ℕ}
    (hi : (faceList P)[i]? = some (si, ci)) (hj : (faceList P)[j]? = some (sj, cj))
    (hsi : si ≠ 0) (hsj : sj ≠ 0)
    (hk1 : fEdgeAt P st i p = some k) (hk2 : fEdgeAt P st j q = some k) :
    H.ρ.face (Rl.Dr i) = H.ρ.face (Rl.Dr j) := by
  obtain ⟨hkL, x, y, hE1, hxy1⟩ := fedge_spec hk1
  obtain ⟨hkL', x', y', hE2, hxy2⟩ := fedge_spec hk2
  obtain ⟨s1, c1, hi1, hx1, hy1⟩ := edgeAt_spec P st i p x y hE1
  obtain ⟨s2, c2, hj2, hx2, hy2⟩ := edgeAt_spec P st j q x' y' hE2
  have hedge1 := edge_at_real Rl hG hi1 hx1 hy1
  have hedge2 := edge_at_real Rl hG hj2 hx2 hy2
  have hfe1 : (H.ρ.fdart (Rl.Dr 0) k).edge ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr i)) := by
    rw [f_edge_eq Rl hkL]
    rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedge1
    · rw [Sym2.eq_swap]
      exact hedge1
  have hfe2 : (H.ρ.fdart (Rl.Dr 0) k).edge ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr j)) := by
    rw [f_edge_eq Rl hkL']
    rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedge2
    · rw [Sym2.eq_swap]
      exact hedge2
  have hne_i : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (H.ρ.fdart (Rl.Dr 0) k) := by
    rw [H.ρ.face_fdart, Rl.face0]
    exact Rl.hdistF i si ci hi hsi
  have hne_j : H.ρ.face (Rl.Dr j) ≠ H.ρ.face (H.ρ.fdart (Rl.Dr 0) k) := by
    rw [H.ρ.face_fdart, Rl.face0]
    exact Rl.hdistF j sj cj hj hsj
  have hn1 := face_eq_nbr H (H.ρ.fdart (Rl.Dr 0) k) (Rl.Dr i) hne_i hfe1
  have hn2 := face_eq_nbr H (H.ρ.fdart (Rl.Dr 0) k) (Rl.Dr j) hne_j hfe2
  exact hn1.trans hn2.symm

#print axioms label_of_real_edge
#print axioms entry_face_eq_st

end Erdos64.Planar.HK.S3.Tree
