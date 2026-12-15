/-
Erdős Problem 64 for cubic planar graphs: class certificates for the survivor pairs (agent RP27, Boolean part).
-/
module

public import Erdos64.Planar.HK.S4.R3Cert

/-!
# Class certificates: Boolean part

`ClsCert` is the tree format of the class completeness `R3PairAtCls H n k1 k2 cl` (`RP27CSound.lean`): at one face
length `n`, two clusters with P-disjoint paths either share no vertex off `f`, or their vertices carry exactly the
labels of a listed class state.

* `node`, `nodeR`: the nodes of `RCert` (same candidate lists, `ctcCandsN` and `ctcCandsR`).
* `r c`: an `RCert` subtree, checked by `chkR true` (all R3 leaves, the accepting leaf `acc` included).
* `cls i`: the class leaf. Entry `i` of the class list `cl` is `(o, a, κ)` for the run's orientation `o` and placement
  `a`, every vertex of both sides is decided, and its label is its label in `κ` (`clsChk`).

The class list of a length is one list of `(o, a, κ)`; the runs refer to it by index.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3

/-- The class check: every vertex of both sides is decided, and its label is its label in the class state `κ`. -/
def clsChk (P : Pair) (st κ : State) : Bool :=
  (List.range P.n1).all (fun v => (lkp st (1, v)).isSome && lkp st (1, v) == lkp κ (1, v)) &&
    (List.range P.n2).all (fun w => (lkp st (2, w)).isSome && lkp st (2, w) == lkp κ (2, w))

/-- The class leaf check: entry `i` of `cl` is a class of the run `(o, a)`, and the state has its labels. -/
def clsLeafChk (P : Pair) (cl : List (ℕ × ℕ × State)) (o a i : ℕ) (st : State) : Bool :=
  match cl[i]? with
  | some e => (e.1 == o) && (e.2.1 == a) && clsChk P st e.2.2
  | none => false

/-- Class certificates. -/
inductive ClsCert where
  | node (ch : List ClsCert) : ClsCert
  | nodeR (i : ℕ) (ch : List ClsCert) : ClsCert
  | r (c : RCert) : ClsCert
  | cls (i : ℕ) : ClsCert

mutual
/-- The tree check of an `ClsCert` for the run `(o, a)` with the class list `cl`. -/
def chkCls (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (cl : List (ℕ × ℕ × State)) (o a : ℕ) (depth : ℕ)
    (st : State) : ClsCert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsCls P nc cl o a depth st sv (ctcCandsN P st nc sv depth) ch
  | .nodeR i ch =>
    match P.order[depth]?, (faceList P)[i]? with
    | some sv, some F =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
        chkKidsCls P nc cl o a depth st sv (ctcCandsR P st sv.1 depth F) ch
    | _, _ => false
  | .r c => chkR true P nc depth st c
  | .cls i => clsLeafChk P cl o a i st

/-- The children of a node: one per candidate label, in order. -/
def chkKidsCls (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (cl : List (ℕ × ℕ × State)) (o a : ℕ) (depth : ℕ)
    (st : State) (sv : ℕ × ℕ) : List ℕ → List ClsCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs =>
    chkCls P nc cl o a (depth + 1) ((sv, ℓ) :: st) c && chkKidsCls P nc cl o a depth st sv ls cs
  | _, _ => false
end

/-- The check of a whole `ClsCert` for the run `(o, a)`: the no-contact list and the tree. -/
def chkTopCls (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (cl : List (ℕ × ℕ × State)) (o a : ℕ) (c : ClsCert) :
    Bool :=
  ctcNcOK P nc && chkCls P nc cl o a 0 (initState P) c

/-- One class run at a fixed face length: orientation `o`, placement `a`, decision order, no-contact list, tree. -/
structure ClsRun where
  o : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  nc : List ((ℕ × ℕ) × (ℕ × ℕ))
  tree : ClsCert

/-- The check of one class run of the ordered key pair `(k1, k2)` at the face length `n`. -/
def clsRunChk (k1 k2 n : ℕ) (cl : List (ℕ × ℕ × State)) (r : ClsRun) : Bool :=
  chkTopCls (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) n r.a r.order) r.nc cl r.o r.a r.tree

/-- The P-disjoint cover at the length `n`: a class run for every orientation and every P-disjoint placement. -/
def clsCoverAt (k1 k2 n : ℕ) (runs : List ClsRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range n).all fun a =>
      !(decide (tdxM k1 ≤ a) && decide (a + tdxM k2 ≤ n)) || runs.any (fun r => r.o == o && r.a == a)

theorem clsCoverAt_spec {k1 k2 n : ℕ} {runs : List ClsRun} (h : clsCoverAt k1 k2 n runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (ha1 : tdxM k1 ≤ a) (ha2 : a + tdxM k2 ≤ n) (han : a < n) :
    ∃ r ∈ runs, r.o = o ∧ r.a = a := by
  unfold clsCoverAt at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 a (List.mem_range.2 han)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with (h2 | h2) | ⟨r, hr, hro, hra⟩
  · omega
  · omega
  · exact ⟨r, hr, hro, hra⟩

/-! ### Split equations (a run checked in pieces) -/

theorem cls_node_split {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {cl : List (ℕ × ℕ × State)} {o a d : ℕ}
    {st : State} {sv : ℕ × ℕ} {ls : List ℕ} {ch : List ClsCert} (h : rNodeN P nc d st sv ls = true)
    (hk : chkKidsCls P nc cl o a d st sv ls ch = true) : chkCls P nc cl o a d st (.node ch) = true := by
  unfold rNodeN at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hsv, hr⟩, hnd⟩, hls⟩ := h
  rw [chkCls, hsv]
  simp only [Bool.and_eq_true]
  refine ⟨⟨hr, hnd⟩, ?_⟩
  rw [hls]
  exact hk

theorem cls_nodeR_split {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {cl : List (ℕ × ℕ × State)} {o a d : ℕ}
    {st : State} {sv : ℕ × ℕ} {i : ℕ} {ls : List ℕ} {ch : List ClsCert} (h : rNodeRN P d st sv i ls = true)
    (hk : chkKidsCls P nc cl o a d st sv ls ch = true) : chkCls P nc cl o a d st (.nodeR i ch) = true := by
  unfold rNodeRN at h
  rcases hF : (faceList P)[i]? with _ | F
  · rw [hF] at h
    simp at h
  · rw [hF] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hsv, hr⟩, hnd⟩, hok⟩, hls⟩ := h
    rw [chkCls, hsv, hF]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨hr, hnd⟩, hok⟩, ?_⟩
    rw [hls]
    exact hk

theorem cls_kids_nil {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {cl : List (ℕ × ℕ × State)} {o a d : ℕ}
    {st : State} {sv : ℕ × ℕ} : chkKidsCls P nc cl o a d st sv [] [] = true := by
  rw [chkKidsCls]

theorem cls_kids_single {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {cl : List (ℕ × ℕ × State)} {o a d : ℕ}
    {st : State} {sv : ℕ × ℕ} {ℓ : ℕ} {c : ClsCert} (d' : ℕ) (hd : d + 1 = d')
    (h : chkCls P nc cl o a d' ((sv, ℓ) :: st) c = true) : chkKidsCls P nc cl o a d st sv [ℓ] [c] = true := by
  subst hd
  rw [chkKidsCls]
  simp only [h, cls_kids_nil, Bool.and_self]

theorem cls_kids_append {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {cl : List (ℕ × ℕ × State)} {o a d : ℕ}
    {st : State} {sv : ℕ × ℕ} :
    ∀ (ls1 : List ℕ) (cs1 : List ClsCert) {ls2 : List ℕ} {cs2 : List ClsCert},
      chkKidsCls P nc cl o a d st sv ls1 cs1 = true → chkKidsCls P nc cl o a d st sv ls2 cs2 = true →
      chkKidsCls P nc cl o a d st sv (ls1 ++ ls2) (cs1 ++ cs2) = true
  | [], [], _, _, _, h2 => by simpa using h2
  | ℓ :: ls1, c :: cs1, _, _, h1, h2 => by
    rw [chkKidsCls] at h1
    simp only [Bool.and_eq_true] at h1
    show chkKidsCls P nc cl o a d st sv (ℓ :: (ls1 ++ _)) (c :: (cs1 ++ _)) = true
    rw [chkKidsCls]
    simp only [Bool.and_eq_true]
    exact ⟨h1.1, cls_kids_append ls1 cs1 h1.2 h2⟩
  | [], _ :: _, _, _, h1, _ => by simp [chkKidsCls] at h1
  | _ :: _, [], _, _, h1, _ => by simp [chkKidsCls] at h1

theorem cls_top_split {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {cl : List (ℕ × ℕ × State)} {o a : ℕ}
    {c : ClsCert} (hnc : ctcNcOK P nc = true) (h : chkCls P nc cl o a 0 (initState P) c = true) :
    chkTopCls P nc cl o a c = true := by
  unfold chkTopCls
  simp only [hnc, h, Bool.and_self]

end Erdos64.Planar.HK.S3.Tree

end
