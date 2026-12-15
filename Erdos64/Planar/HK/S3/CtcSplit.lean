/-
Erdős Problem 64 for cubic planar graphs: checking one large `CCert` tree in pieces (Track CTC, run splitting).
-/
module

public import Erdos64.Planar.HK.S3.CtcCore

/-!
# Run splitting

A run whose tree is too large for one `decide +kernel` is checked in pieces. A piece is a slice of the children of a
node, checked as a `chkKidsC` fact by `decide +kernel` in its own declaration (and module). A node is then checked from
the facts of its slices:

* `ctcNodeN`, `ctcNodeRN`: the Boolean facts of a node at depth `d` and state `st`: the decided vertex is `sv`, it is in
  range and not decided, the node is valid (for `nodeR`), and its candidate list is `ls`.
* `ctc_node_split`, `ctc_nodeR_split`: a node whose facts hold and whose children pass `chkKidsC` passes `chkC`.
* `ctc_kids_append`: two passing slices of children give a passing concatenation.
* `ctc_kids_single`: one child that passes `chkC` at depth `d + 1` is a passing slice.
* `ctc_top_split`: the run check from the no-contact list and the root fact.

Nothing here is new mathematics: these are the equations of `chkC` and `chkKidsC`, so that a pair file can assemble the
check of one run from many small `decide +kernel` facts.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- The facts of a plain node: the decided vertex `sv` at depth `d`, in range and not decided, candidates `ls`. -/
def ctcNodeN (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) :
    Bool :=
  (P.order[d]? == some sv) && decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
    !((st.map Prod.fst).contains sv) && (ctcCandsN P st nc sv d == ls)

/-- The facts of a restricted node at face `i`: as `ctcNodeN`, the restriction is valid, candidates `ls`. -/
def ctcNodeRN (P : Pair) (d : ℕ) (st : State) (sv : ℕ × ℕ) (i : ℕ) (ls : List ℕ) : Bool :=
  (P.order[d]? == some sv) && decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
    !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
    match (faceList P)[i]? with
    | some F => ctcCandsR P st sv.1 d F == ls
    | none => false

/-- **A plain node from its children.** -/
theorem ctc_node_split {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State} {sv : ℕ × ℕ}
    {ls : List ℕ} {ch : List CCert} (h : ctcNodeN P nc d st sv ls = true)
    (hk : chkKidsC P nc d st sv ls ch = true) : chkC P nc d st (.node ch) = true := by
  unfold ctcNodeN at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hsv, hr⟩, hnd⟩, hls⟩ := h
  rw [chkC, hsv]
  simp only [Bool.and_eq_true]
  refine ⟨⟨hr, hnd⟩, ?_⟩
  rw [hls]
  exact hk

/-- **A restricted node from its children.** -/
theorem ctc_nodeR_split {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State} {sv : ℕ × ℕ}
    {i : ℕ} {ls : List ℕ} {ch : List CCert} (h : ctcNodeRN P d st sv i ls = true)
    (hk : chkKidsC P nc d st sv ls ch = true) : chkC P nc d st (.nodeR i ch) = true := by
  unfold ctcNodeRN at h
  rcases hF : (faceList P)[i]? with _ | F
  · rw [hF] at h
    simp at h
  · rw [hF] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hsv, hr⟩, hnd⟩, hok⟩, hls⟩ := h
    rw [chkC, hsv, hF]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨hr, hnd⟩, hok⟩, ?_⟩
    rw [hls]
    exact hk

theorem ctc_kids_nil {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State} {sv : ℕ × ℕ} :
    chkKidsC P nc d st sv [] [] = true := by
  rw [chkKidsC]

/-- **One child as a slice.** -/
theorem ctc_kids_single {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State} {sv : ℕ × ℕ}
    {ℓ : ℕ} {c : CCert} (d' : ℕ) (hd : d + 1 = d') (h : chkC P nc d' ((sv, ℓ) :: st) c = true) :
    chkKidsC P nc d st sv [ℓ] [c] = true := by
  subst hd
  rw [chkKidsC]
  simp only [h, ctc_kids_nil, Bool.and_self]

/-- **Two slices of children.** -/
theorem ctc_kids_append {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State} {sv : ℕ × ℕ} :
    ∀ (ls1 : List ℕ) (cs1 : List CCert) {ls2 : List ℕ} {cs2 : List CCert},
      chkKidsC P nc d st sv ls1 cs1 = true → chkKidsC P nc d st sv ls2 cs2 = true →
      chkKidsC P nc d st sv (ls1 ++ ls2) (cs1 ++ cs2) = true
  | [], [], _, _, _, h2 => by simpa using h2
  | ℓ :: ls1, c :: cs1, _, _, h1, h2 => by
    rw [chkKidsC] at h1
    simp only [Bool.and_eq_true] at h1
    show chkKidsC P nc d st sv (ℓ :: (ls1 ++ _)) (c :: (cs1 ++ _)) = true
    rw [chkKidsC]
    simp only [Bool.and_eq_true]
    exact ⟨h1.1, ctc_kids_append ls1 cs1 h1.2 h2⟩
  | [], _ :: _, _, _, h1, _ => by simp [chkKidsC] at h1
  | _ :: _, [], _, _, h1, _ => by simp [chkKidsC] at h1

/-- **The run check from the root.** -/
theorem ctc_top_split {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {c : CCert} (hnc : ctcNcOK P nc = true)
    (h : chkC P nc 0 (initState P) c = true) : chkTopC P nc c = true := by
  unfold chkTopC
  simp only [hnc, h, Bool.and_self]

#print axioms ctc_node_split
#print axioms ctc_nodeR_split
#print axioms ctc_kids_append
#print axioms ctc_kids_single
#print axioms ctc_top_split

end Erdos64.Planar.HK.S3.Tree
