/-
Erdős Problem 64 for cubic planar graphs: the charge of a cluster read from its type (agent S1315, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S1315Attr

/-!
# The charge of a cluster read from its type

With link attribution (`link_attr`), the sender of a nonzero link into the path vertex `i` of `c ∈ Π_f` is a face
of `c`. It is vertex-disjoint from `f`, has length `3` or `5`, and contains the far end of the spoke at `i`
(`sender_vertex`: then every other type face through that vertex contains the path vertex `i`). The decidable
check `spokeFreeP T i` excludes all faces of the type; then the link is `0` (`lnk_zero_of_free`). Every link is at
most `1` (`lnk_le_one`).

The face across the path edge `k` is the row face of the type (`rowChkP`, `nbr_len_row`), so its length is
`T.rowSizes[k]`, and the direct amount across it is at most `dirB` of that length (`dir_le_row`).

`chf_le_tab`: if every path vertex sends at most `1/3` to `f`, then `chf H c ≤ tab c.T`, a number computed from
the type alone.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S1315

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The far end of a spoke on a face of the cluster -/

/-- A vertex of the face of `dart m` is the image of a vertex of the type face `m`. -/
theorem mem_face_dart {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : Fin c.T.faces.length) {x : V}
    (hx : x ∈ H.ρ.faceVerts (H.ρ.face (c.dart m))) : ∃ t, t ∈ c.T.faces.get m ∧ c.φ t = x := by
  obtain ⟨t, ht⟩ := (c.exists_vertex_iff x).2 ⟨_, c.face_dart_mem_faceSet m, hx⟩
  refine ⟨t, (c.mem_face_iff m t).2 ?_, ht⟩
  rw [ht]
  exact hx

/-- **The sender at a spoke.** If the face at the far end of the spoke at the path vertex `i` that does not
contain the spoke is the face of `dart m`, then some vertex `t` of the type face `m` is that far end, and every
other type face through `t` contains the path vertex `i`. -/
theorem sender_vertex (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (i : ℕ) (hi : i < c.T.path.length)
    (m : Fin c.T.faces.length)
    (hm : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) = H.ρ.face (c.dart m)) :
    ∃ t, t ∈ c.T.faces.get m ∧ ∀ h : Fin c.T.faces.length, h ≠ m → t ∈ c.T.faces.get h →
      c.T.path.get ⟨i, hi⟩ ∈ c.T.faces.get h := by
  set x := (H.ρ.spoke c.d₀ i).symm with hxdef
  have hC : x.fst ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.rot (H.ρ.rot x))) := by
    have h1 : (H.ρ.rot (H.ρ.rot x)).fst = x.fst := by rw [H.ρ.fst_rot, H.ρ.fst_rot]
    rw [← h1]
    exact H.ρ.fst_mem_faceVerts _
  have hw : x.fst ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) := by
    rw [← hm]
    exact hC
  obtain ⟨t, ht, hφ⟩ := mem_face_dart c m hw
  refine ⟨t, ht, fun h hne hth => ?_⟩
  have hA : x.fst ∈ H.ρ.faceVerts (H.ρ.face x) := H.ρ.fst_mem_faceVerts x
  have hB : x.fst ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.rot x)) := by
    rw [← H.ρ.fst_rot x]
    exact H.ρ.fst_mem_faceVerts _
  have hAB : H.ρ.face (H.ρ.rot x) ≠ H.ρ.face x := H.ρ.face_rot_ne H.cubic x (H.faceCycle _)
  have hCA : H.ρ.face (H.ρ.rot (H.ρ.rot x)) ≠ H.ρ.face x := H.ρ.face_rot_rot_ne H.cubic x (H.faceCycle _)
  have hCB : H.ρ.face (H.ρ.rot (H.ρ.rot x)) ≠ H.ρ.face (H.ρ.rot x) :=
    H.ρ.face_rot_rot_ne_face_rot H.cubic x (H.faceCycle _)
  have hg : x.fst ∈ H.ρ.faceVerts (H.ρ.face (c.dart h)) := by
    rw [← hφ]
    exact (c.mem_face_iff h t).1 hth
  have hgC : H.ρ.face (c.dart h) ≠ H.ρ.face (H.ρ.rot (H.ρ.rot x)) := by
    rw [hm]
    exact fun e => hne (c.dart_face_injective e)
  have hor : H.ρ.face (c.dart h) = H.ρ.face x ∨ H.ρ.face (c.dart h) = H.ρ.face (H.ρ.rot x) := by
    by_contra hno
    obtain ⟨hn1, hn2⟩ := not_or.1 hno
    exact hgC (H.eq_of_faces_at_vertex hA hB hAB.symm hg hC hn1 hn2 hCA hCB)
  have hv : x.snd = c.φ (c.T.path.get ⟨i, hi⟩) := by
    rw [c.path_eq ⟨i, hi⟩]
    exact H.ρ.fst_spoke c.d₀ i
  have hvA : x.snd ∈ H.ρ.faceVerts (H.ρ.face x) := H.ρ.snd_mem_faceVerts x
  have hfB : H.ρ.face (H.ρ.rot x) = H.ρ.face (H.ρ.spoke c.d₀ i) := by
    rw [H.ρ.face_rot, hxdef, SimpleGraph.Dart.symm_symm]
  have hvB : x.snd ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.rot x)) := by
    rw [hfB]
    exact H.ρ.fst_mem_faceVerts _
  rw [c.mem_face_iff h, ← hv]
  rcases hor with e | e <;> rw [e]
  · exact hvA
  · exact hvB

/-- **No face of the type can send a link at the spoke `i`**: every type face meets the path, or has a length
other than `3` and `5`, or each of its vertices lies on another type face that misses the path vertex `i`. -/
def spokeFreeP (T : ClusterType) (i : ℕ) : Prop :=
  ∀ m : Fin T.faces.length, (∃ v ∈ T.path, v ∈ T.faces.get m) ∨
    ((T.faces.get m).length ≠ 3 ∧ (T.faces.get m).length ≠ 5) ∨
    (∀ t ∈ T.faces.get m, ∃ h : Fin T.faces.length, h ≠ m ∧ t ∈ T.faces.get h ∧
      ∀ j : Fin T.path.length, j.val = i → T.path.get j ∉ T.faces.get h)

/-- The Boolean form of `spokeFreeP`. -/
def spokeFreeB (T : ClusterType) (i : ℕ) : Bool :=
  (List.finRange T.faces.length).all fun m =>
    (T.path.any fun v => decide (v ∈ T.faces.get m)) ||
    (decide ((T.faces.get m).length ≠ 3) && decide ((T.faces.get m).length ≠ 5)) ||
    (T.faces.get m).all fun t => (List.finRange T.faces.length).any fun h =>
      decide (h ≠ m) && decide (t ∈ T.faces.get h) &&
        (List.finRange T.path.length).all fun j =>
          decide (j.val ≠ i) || decide (T.path.get j ∉ T.faces.get h)

theorem spokeFreeB_spec {T : ClusterType} {i : ℕ} (hB : spokeFreeB T i = true) : spokeFreeP T i := by
  intro m
  unfold spokeFreeB at hB
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
  rcases hB m (List.mem_finRange m) with (⟨v, hv, hvm⟩ | h1) | h1
  · exact Or.inl ⟨v, hv, hvm⟩
  · exact Or.inr (Or.inl h1)
  · refine Or.inr (Or.inr fun t ht => ?_)
    obtain ⟨h, -, ⟨hne, hth⟩, hall⟩ := h1 t ht
    refine ⟨h, hne, hth, fun j hj => ?_⟩
    rcases hall j (List.mem_finRange j) with h' | h'
    · exact absurd hj h'
    · exact h'

/-- **A link at a free spoke is zero** (given link attribution at that spoke). -/
theorem lnk_zero_of_free (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (i : ℕ)
    (hi : i < c.T.path.length)
    (hA : lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet)
    (hfree : spokeFreeP c.T i) : lnk H (H.ρ.spoke c.d₀ i).symm = 0 := by
  by_contra hx
  obtain ⟨m, hm⟩ := (c.mem_faceSet_iff _).1 (hA hx)
  obtain ⟨hsemi, hcase⟩ := m3b_lnk_cases H _ hx
  have hrecv : H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm.symm) = H.ρ.fdart c.d₀ i := by
    rw [SimpleGraph.Dart.symm_symm]
    exact H.ρ.rot_rot_rot H.cubic _
  rw [hrecv, H.ρ.face_fdart, c.face_d₀] at hsemi
  have hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))))
      (H.ρ.faceVerts f) :=
    H.disjoint_faceVerts_of_not_faceAdj hsemi.1 hsemi.2
  have hlen : H.ρ.faceLen (H.ρ.face (c.dart m)) = 3 ∨ H.ρ.faceLen (H.ρ.face (c.dart m)) = 5 := by
    rw [hm]
    rcases hcase with h | h | h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr h.1
  rcases hfree m with ⟨v, hv, hvm⟩ | ⟨h3, h5⟩ | hV
  · have h1 : c.φ v ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) := (c.mem_face_iff m v).1 hvm
    have h2 : c.φ v ∈ H.ρ.faceVerts f := by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hv
      exact c.pathVerts_mem j
    rw [hm] at h1
    exact Finset.disjoint_left.1 hdisj h1 h2
  · rw [c.dart_len m] at hlen
    rcases hlen with h | h
    · exact h3 h
    · exact h5 h
  · obtain ⟨t, ht, hall⟩ := sender_vertex H c i hi m hm.symm
    obtain ⟨h, hne, hth, hnot⟩ := hV t ht
    exact hnot ⟨i, hi⟩ rfl (hall h hne hth)

/-- The three link rules are exclusive. -/
theorem ite_sum_le_one (A B C : Prop) {iA : Decidable A} {iB : Decidable B} {iC : Decidable C} (hAB : ¬ (A ∧ B))
    (hAC : ¬ (A ∧ C)) (hBC : ¬ (B ∧ C)) :
    (if A then (2 / 3 : ℚ) else 0) + (if B then 1 else 0) + (if C then 1 / 6 else 0) ≤ 1 := by
  by_cases hA : A
  · have hB : ¬ B := fun hB => hAB ⟨hA, hB⟩
    have hC : ¬ C := fun hC => hAC ⟨hA, hC⟩
    rw [if_pos hA, if_neg hB, if_neg hC]
    norm_num
  · rw [if_neg hA]
    by_cases hB : B
    · have hC : ¬ C := fun hC => hBC ⟨hB, hC⟩
      rw [if_pos hB, if_neg hC]
      norm_num
    · rw [if_neg hB]
      by_cases hC : C
      · rw [if_pos hC]
        norm_num
      · rw [if_neg hC]
        norm_num

/-- Every link is at most `1`. -/
theorem lnk_le_one (H : HK.HKData G) (x : G.Dart) : lnk H x ≤ 1 := by
  unfold lnk
  by_cases hs : Semi H (H.ρ.face (H.ρ.rot (H.ρ.rot x))) (H.ρ.face (H.ρ.rot (H.ρ.rot x.symm)))
  · rw [if_pos hs]
    exact ite_sum_le_one _ _ _ (fun h => by obtain ⟨⟨-, -, a, -⟩, ⟨-, -, b, -⟩⟩ := h; omega)
      (fun h => by obtain ⟨⟨a, -⟩, ⟨b, -⟩⟩ := h; omega) (fun h => by obtain ⟨⟨a, -⟩, ⟨b, -⟩⟩ := h; omega)
  · rw [if_neg hs]
    norm_num

/-! ### Rows and direct amounts -/

/-- Every path edge `p_k p_{k+1}` lies on a type face of length `T.rowSizes[k]`, at cyclically consecutive
positions (`p_{k+1}` then `p_k`). -/
def rowChkP (T : ClusterType) : Prop :=
  ∀ k k' : Fin T.path.length, k'.val = k.val + 1 → ∃ r : Fin T.faces.length,
    (T.faces.get r).length = T.rowSizes.getD k.val 0 ∧ ∃ i i' : Fin (T.faces.get r).length,
      i'.val = (i.val + 1) % (T.faces.get r).length ∧ (T.faces.get r).get i = T.path.get k' ∧
        (T.faces.get r).get i' = T.path.get k

/-- `row_face_nbr` (S12) with cyclic positions: the type face `r` with `p_{k+1}`, `p_k` at the cyclically
consecutive positions `i`, `i'` is the face across the edge `k` of `f`. -/
theorem row_face_nbr_w {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (r : Fin c.T.faces.length)
    (i i' : Fin (c.T.faces.get r).length) (hi : i'.val = (i.val + 1) % (c.T.faces.get r).length)
    (k k' : Fin c.T.path.length) (hk : k'.val = k.val + 1)
    (h1 : (c.T.faces.get r).get i = c.T.path.get k') (h2 : (c.T.faces.get r).get i' = c.T.path.get k) :
    H.ρ.face (c.dart r) = H.ρ.nbr c.d₀ k := by
  have e1 : H.ρ.fdart (c.dart r) ((i.val + 1) % H.ρ.faceLen (H.ρ.face (c.dart r))) =
      H.ρ.fdart (c.dart r) (i.val + 1) := fdart_mod_face H _ _
  have e2 : (i.val + 1) % H.ρ.faceLen (H.ρ.face (c.dart r)) = i'.val := by
    rw [c.dart_len r]
    exact hi.symm
  have hm : H.ρ.fvert (c.dart r) (i.val + 1) = H.ρ.fvert (c.dart r) i'.val := by
    show (H.ρ.fdart (c.dart r) (i.val + 1)).fst = (H.ρ.fdart (c.dart r) i'.val).fst
    rw [← e1, e2]
  have hx : H.ρ.fdart (c.dart r) i = (H.ρ.fdart c.d₀ k).symm := by
    apply SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
    · change H.ρ.fvert (c.dart r) i = (H.ρ.fdart c.d₀ k).snd
      rw [c.dart_vert r i, h1, c.path_eq k', H.ρ.snd_fdart, hk]
    · change (H.ρ.fdart (c.dart r) i).snd = H.ρ.fvert c.d₀ k
      rw [H.ρ.snd_fdart, hm, c.dart_vert r i', h2, c.path_eq k]
  rw [← H.ρ.face_fdart (c.dart r) i, hx]
  rfl

instance (T : ClusterType) : Decidable (rowChkP T) := by
  unfold rowChkP
  infer_instance

/-- The face across the path edge `k` has the row size `k` of the type. -/
theorem nbr_len_row {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hchk : rowChkP c.T) (k : ℕ)
    (hk : k + 1 < c.T.path.length) : H.ρ.faceLen (H.ρ.nbr c.d₀ k) = c.T.rowSizes.getD k 0 := by
  obtain ⟨r, hlen, i, i', hii, h1, h2⟩ := hchk ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
  rw [← row_face_nbr_w c r i i' hii ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl h1 h2, c.dart_len r]
  exact hlen

theorem dir5_le_two_thirds (H : HK.HKData G) (d : G.Dart) : dir5 H d ≤ 2 / 3 := by
  unfold dir5
  split_ifs <;> norm_num

/-- The bound of the direct amount of a face of length `s` (not `3`). -/
def dirB (s : ℕ) : ℚ := if s = 5 then 2 / 3 else 0

theorem dir_le_row (H : HK.HKData G) (d : G.Dart) (k : ℕ) {s : ℕ} (hs : H.ρ.faceLen (H.ρ.nbr d k) = s)
    (h3 : s ≠ 3) : dir H (H.ρ.fdart d k).symm ≤ dirB s := by
  have hf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d k).symm) = s := hs
  unfold dir dirB
  rw [hf]
  split_ifs with ha hb
  all_goals first
    | exact absurd ha h3
    | exact dir5_le_two_thirds H _
    | norm_num

/-! ### The charge bound -/

/-- The link bound at the spoke `i`: `0` at a free spoke, else `1`. -/
def lnkB (T : ClusterType) (i : ℕ) : ℚ := if spokeFreeB T i then 0 else 1

/-- The charge bound of a type: `1/3` and the link bound per path vertex, and the direct bound per path edge. -/
def tab (T : ClusterType) : ℚ :=
  ((List.range T.path.length).map fun i => 1 / 3 + lnkB T i).sum +
    ((List.range (T.path.length - 1)).map fun k => dirB (T.rowSizes.getD k 0)).sum

theorem sum_range_list (n : ℕ) (g : ℕ → ℚ) : ∑ i ∈ range n, g i = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

/-- **The charge of a cluster from its type.** If every path vertex sends at most `1/3` to `f`, links are
attributed (`link_attr`), the rows are as in the type, and no row has length `3`, then `chf H c ≤ tab c.T`. -/
theorem chf_le_tab (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f)
    (hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤ 1 / 3)
    (hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet)
    (hrow : rowChkP c.T) (hno3 : ∀ k, k + 1 < c.T.path.length → c.T.rowSizes.getD k 0 ≠ 3) :
    chf H c ≤ tab c.T := by
  have h1 : ∑ i ∈ range c.T.path.length,
      (ownAmt H (H.ρ.fdart c.d₀ i) + lnk H (H.ρ.spoke c.d₀ i).symm) ≤
      ∑ i ∈ range c.T.path.length, (1 / 3 + lnkB c.T i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have ho := hown i hi'
    have hl : lnk H (H.ρ.spoke c.d₀ i).symm ≤ lnkB c.T i := by
      unfold lnkB
      split_ifs with hf
      · exact le_of_eq (lnk_zero_of_free H c i hi' (hA i hi') (spokeFreeB_spec hf))
      · exact lnk_le_one H _
    linarith
  have h2 : ∑ i ∈ range (c.T.path.length - 1), dir H (H.ρ.fdart c.d₀ i).symm ≤
      ∑ k ∈ range (c.T.path.length - 1), dirB (c.T.rowSizes.getD k 0) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k + 1 < c.T.path.length := by
      have := Finset.mem_range.1 hk
      omega
    exact dir_le_row H c.d₀ k (nbr_len_row c hrow k hk') (hno3 k hk')
  have e : tab c.T = ∑ i ∈ range c.T.path.length, (1 / 3 + lnkB c.T i) +
      ∑ k ∈ range (c.T.path.length - 1), dirB (c.T.rowSizes.getD k 0) := by
    unfold tab
    rw [sum_range_list, sum_range_list]
  rw [e]
  unfold chf
  linarith

end Erdos64.Planar.Top.S1315

end

#print axioms Erdos64.Planar.Top.S1315.sender_vertex
#print axioms Erdos64.Planar.Top.S1315.lnk_zero_of_free
#print axioms Erdos64.Planar.Top.S1315.lnk_le_one
#print axioms Erdos64.Planar.Top.S1315.nbr_len_row
#print axioms Erdos64.Planar.Top.S1315.chf_le_tab
