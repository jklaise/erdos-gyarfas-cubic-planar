/-
Erdős Problem 64 for cubic planar graphs: the value of a link at a spoke from the type of the sender (agent T54M,
2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MAppend
public import Erdos64.Planar.Top.T54MDrive

/-!
# The link at a spoke from the type face that sends it

With link attribution (`link_attr_k`), a nonzero link at the spoke `i` of a cluster `c` comes from a face of `c`
(`S1315.lnk_zero_of_free`). As in `S1315.spokeFreeP`, a type face is excluded as a sender if it meets the path, or
if each of its vertices lies on another type face that misses the path vertex `i`. Otherwise its length and its
type neighbours bound the link:
* `lnk_le_not3`: a sender of length other than `3` sends at most `1/6` (Rule 11 only);
* `lnk_le_three_n6`: a `3`-face sender with a neighbour of length other than `6` sends at most `2/3` (Rule 7(b)
  only, Rule 8 is off).
`spokeValP T i sv` (Boolean form `spokeValB`, `spokeValB_spec`): every type face is excluded, or has length other
than `3` and `1/6 ≤ sv`, or is a `3`-face with a type neighbour (a common type edge, `typeEdgeB`) of length other
than `6` and `2/3 ≤ sv`. `lnk_le_of_spokeVal`: then the link at the spoke `i` is at most `sv`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The link from the length of the sender -/

theorem lnk_le_not3 (H : HK.HKData G) (x : G.Dart) (h : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot x))) ≠ 3) :
    lnk H x ≤ 1 / 6 := by
  unfold lnk
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem lnk_le_three_n6 (H : HK.HKData G) (x : G.Dart)
    (hl3 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot x))) = 3)
    (k : ℕ) (hk : k < 3) (hk6 : nz H (H.ρ.rot (H.ρ.rot x)) k ≠ 6) : lnk H x ≤ 2 / 3 := by
  unfold lnk
  interval_cases k <;> split_ifs <;> first | (exfalso; omega) | norm_num

/-! ### Type edges -/

/-- A type edge shared by the faces `m` and `h`, read without wrap: the positions `i, i+1` of `m` carry the
labels of the positions `j+1, j` of `h`. -/
def typeEdgeB (T : ClusterType) (m h : Fin T.faces.length) : Bool :=
  (List.range ((T.faces.get m).length - 1)).any fun i =>
    (List.range ((T.faces.get h).length - 1)).any fun j =>
      decide (labOf T m.val i = labOf T h.val (j + 1)) && decide (labOf T m.val (i + 1) = labOf T h.val j)

/-- Two type faces whose darts are reverses are adjacent (as `L72.faceAdj_of_tdart`). -/
theorem faceAdj_of_tdartT {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m m' : Fin c.T.faces.length)
    (i j : ℕ) (h : H.ρ.fdart (c.dart m) i = (H.ρ.fdart (c.dart m') j).symm) :
    H.FaceAdj (H.ρ.face (c.dart m)) (H.ρ.face (c.dart m')) := by
  refine ⟨(H.ρ.fdart (c.dart m) i).edge, ?_, ?_⟩
  · have h1 := H.ρ.edge_mem_faceEdges (H.ρ.fdart (c.dart m) i)
    rw [H.ρ.face_fdart] at h1
    exact h1
  · rw [h, SimpleGraph.Dart.edge_symm]
    have h1 := H.ρ.edge_mem_faceEdges (H.ρ.fdart (c.dart m') j)
    rw [H.ρ.face_fdart] at h1
    exact h1

/-- Two faces of a cluster with a common type edge are adjacent. -/
theorem faceAdj_of_typeEdge {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m h : Fin c.T.faces.length)
    (hB : typeEdgeB c.T m h = true) : H.FaceAdj (H.ρ.face (c.dart m)) (H.ρ.face (c.dart h)) := by
  unfold typeEdgeB at hB
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨i, hi, j, hj, ha, hb⟩ := hB
  have e1 : H.ρ.fvert (c.dart m) i = c.φ ((c.T.faces.get m).get ⟨i, by omega⟩) := c.dart_vert m ⟨i, by omega⟩
  have e2 : H.ρ.fvert (c.dart m) (i + 1) = c.φ ((c.T.faces.get m).get ⟨i + 1, by omega⟩) :=
    c.dart_vert m ⟨i + 1, by omega⟩
  have e3 : H.ρ.fvert (c.dart h) j = c.φ ((c.T.faces.get h).get ⟨j, by omega⟩) := c.dart_vert h ⟨j, by omega⟩
  have e4 : H.ρ.fvert (c.dart h) (j + 1) = c.φ ((c.T.faces.get h).get ⟨j + 1, by omega⟩) :=
    c.dart_vert h ⟨j + 1, by omega⟩
  have l1 := labOf_get c.T m ⟨i, by omega⟩
  have l2 := labOf_get c.T m ⟨i + 1, by omega⟩
  have l3 := labOf_get c.T h ⟨j, by omega⟩
  have l4 := labOf_get c.T h ⟨j + 1, by omega⟩
  refine faceAdj_of_tdartT c m h i j ?_
  apply SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
  · change H.ρ.fvert (c.dart m) i = (H.ρ.fdart (c.dart h) j).snd
    rw [H.ρ.snd_fdart, e1, e4]
    exact congrArg c.φ (Fin.ext (l1.symm.trans (ha.trans l4)))
  · change (H.ρ.fdart (c.dart m) i).snd = H.ρ.fvert (c.dart h) j
    rw [H.ρ.snd_fdart, e2, e3]
    exact congrArg c.φ (Fin.ext (l2.symm.trans (hb.trans l3)))

/-- The face adjacent to a face across one of its edges is one of its neighbours `nbr e k`. -/
theorem exists_nbr_of_faceAdj (H : HK.HKData G) (e : G.Dart) (g : H.ρ.Face) (hne : H.ρ.face e ≠ g)
    (hadj : H.FaceAdj (H.ρ.face e) g) : ∃ k < H.ρ.faceLen (H.ρ.face e), H.ρ.nbr e k = g := by
  obtain ⟨ed, he1, he2⟩ := hadj
  obtain ⟨k, hk, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists e ed).1 he1
  refine ⟨k, hk, ?_⟩
  rcases (H.ρ.mem_faceEdges_iff (H.ρ.fdart e k) g).1 he2 with h | h
  · rw [H.ρ.face_fdart] at h
    exact absurd h.symm hne
  · exact h.symm

/-! ### The spoke check -/

/-- **The spoke check with a value `sv`.** Every type face is excluded as a sender at the spoke `i`, or bounds its
link by `sv`. -/
def spokeValP (T : ClusterType) (i : ℕ) (sv : ℚ) : Prop :=
  ∀ m : Fin T.faces.length, (∃ v ∈ T.path, v ∈ T.faces.get m) ∨
    ((T.faces.get m).length ≠ 3 ∧ 1 / 6 ≤ sv) ∨
    ((T.faces.get m).length = 3 ∧ 2 / 3 ≤ sv ∧
      ∃ h : Fin T.faces.length, h ≠ m ∧ (T.faces.get h).length ≠ 6 ∧ typeEdgeB T m h = true) ∨
    (∀ t ∈ T.faces.get m, ∃ h : Fin T.faces.length, h ≠ m ∧ t ∈ T.faces.get h ∧
      ∀ j : Fin T.path.length, j.val = i → T.path.get j ∉ T.faces.get h)

/-- The Boolean form of `spokeValP`. -/
def spokeValB (T : ClusterType) (i : ℕ) (sv : ℚ) : Bool :=
  (List.finRange T.faces.length).all fun m =>
    (T.path.any fun v => decide (v ∈ T.faces.get m)) ||
    (decide ((T.faces.get m).length ≠ 3) && decide (1 / 6 ≤ sv)) ||
    (decide ((T.faces.get m).length = 3) && decide (2 / 3 ≤ sv) &&
      (List.finRange T.faces.length).any fun h =>
        decide (h ≠ m) && decide ((T.faces.get h).length ≠ 6) && typeEdgeB T m h) ||
    (T.faces.get m).all fun t => (List.finRange T.faces.length).any fun h =>
      decide (h ≠ m) && decide (t ∈ T.faces.get h) &&
        (List.finRange T.path.length).all fun j =>
          decide (j.val ≠ i) || decide (T.path.get j ∉ T.faces.get h)

theorem spokeValB_spec {T : ClusterType} {i : ℕ} {sv : ℚ} (hB : spokeValB T i sv = true) :
    spokeValP T i sv := by
  intro m
  unfold spokeValB at hB
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
  rcases hB m (List.mem_finRange m) with ((⟨v, hv, hvm⟩ | h1) | ⟨⟨h3, hs⟩, h, -, ⟨hne, h6⟩, hte⟩) | h1
  · exact Or.inl ⟨v, hv, hvm⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, hs, h, hne, h6, hte⟩))
  · refine Or.inr (Or.inr (Or.inr fun t ht => ?_))
    obtain ⟨h, -, ⟨hne, hth⟩, hall⟩ := h1 t ht
    refine ⟨h, hne, hth, fun j hj => ?_⟩
    rcases hall j (List.mem_finRange j) with h' | h'
    · exact absurd hj h'
    · exact h'

/-- **The link at a spoke is at most the value of the spoke check** (given link attribution at that spoke). -/
theorem lnk_le_of_spokeVal (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (i : ℕ)
    (hi : i < c.T.path.length)
    (hA : lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet)
    (sv : ℚ) (hsv : 0 ≤ sv) (hP : spokeValP c.T i sv) : lnk H (H.ρ.spoke c.d₀ i).symm ≤ sv := by
  by_cases hx : lnk H (H.ρ.spoke c.d₀ i).symm = 0
  · rw [hx]; exact hsv
  obtain ⟨m, hm⟩ := (c.mem_faceSet_iff _).1 (hA hx)
  obtain ⟨hsemi, -⟩ := m3b_lnk_cases H _ hx
  have hrecv : H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm.symm) = H.ρ.fdart c.d₀ i := by
    rw [SimpleGraph.Dart.symm_symm]
    exact H.ρ.rot_rot_rot H.cubic _
  rw [hrecv, H.ρ.face_fdart, c.face_d₀] at hsemi
  have hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))))
      (H.ρ.faceVerts f) :=
    H.disjoint_faceVerts_of_not_faceAdj hsemi.1 hsemi.2
  have hl : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))) =
      (c.T.faces.get m).length := by
    rw [← hm]
    exact c.dart_len m
  rcases hP m with ⟨v, hv, hvm⟩ | ⟨h3, hs⟩ | ⟨h3, hs, h, hne, h6, hte⟩ | hV
  · exfalso
    have h1 : c.φ v ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) := (c.mem_face_iff m v).1 hvm
    have h2 : c.φ v ∈ H.ρ.faceVerts f := by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hv
      exact c.pathVerts_mem j
    rw [hm] at h1
    exact Finset.disjoint_left.1 hdisj h1 h2
  · refine (lnk_le_not3 H _ ?_).trans hs
    rw [hl]
    exact h3
  · have hadj := faceAdj_of_typeEdge c m h hte
    rw [hm] at hadj
    have hne' : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ≠ H.ρ.face (c.dart h) := by
      rw [← hm]
      exact fun e => hne (c.dart_face_injective e).symm
    obtain ⟨k, hk, hke⟩ := exists_nbr_of_faceAdj H _ _ hne' hadj
    have hl3 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm))) = 3 := by
      rw [hl]
      exact h3
    rw [hl3] at hk
    refine (lnk_le_three_n6 H _ hl3 k hk ?_).trans hs
    unfold nz
    rw [hke, c.dart_len h]
    exact h6
  · exfalso
    obtain ⟨t, ht, hall⟩ := S1315.sender_vertex H c i hi m hm.symm
    obtain ⟨h, hne, hth, hnot⟩ := hV t ht
    exact hnot ⟨i, hi⟩ rfl (hall h hne hth)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.lnk_le_not3
#print axioms Erdos64.Planar.Top.T54M.lnk_le_three_n6
#print axioms Erdos64.Planar.Top.T54M.faceAdj_of_typeEdge
#print axioms Erdos64.Planar.Top.T54M.spokeValB_spec
#print axioms Erdos64.Planar.Top.T54M.lnk_le_of_spokeVal
