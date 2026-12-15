/-
Erdős Problem 64 for cubic planar graphs: certificates for the R3 pairs (agent R3P, definitions only).
-/
module

public import Erdos64.Planar.HK.S3.CtcCert

/-!
# R3 certificates: Boolean part

`RCert` is the tree format of the R3 production (`R3PairAt H n k1 k2`: two clusters with P-disjoint paths share no
vertex off `f`). It has the nodes of `CCert` (`node` with `ctcCandsN`, `nodeR` with `ctcCandsR`), the refutation
leaves of `CCert` (`x` with an `XCert` subtree, `dl`), and four new leaf kinds:

* `acc`: the accepting leaf. Every vertex of both sides is decided, and no label `≥ L` is used by both sides
  (`accChk`). It is allowed only when the check runs with `ac = true` (the R3 form). With `ac = false` the tree is a
  pure refutation tree (an `RCert` tree with no `acc` leaf proves `False`).
* `t1f`: a T1 cycle with free f-positions (`t1fCheck` = `t1Check` without the anchoring of f-edges, `edgeOKf`).
  Sound on the direct realization (exact face length).
* `wl2`: a label `u ≥ L` with two f-neighbours `x`, `y` at f-positions that are not consecutive (`wl2Chk`).
* `h235`: [HK] 2.3 (5), two adjacent `9`-faces (`t23Chk` with length `9`).

The soundness is in `R3Sound.lean`. This file has only Boolean definitions and the split equations, so that the
certificate modules import little.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3

/-- The accepting check: every vertex of both sides is decided, and no label `≥ L` is used by both sides. -/
def accChk (P : Pair) (st : State) : Bool :=
  (List.range P.n1).all (fun v => (lkp st (1, v)).isSome) &&
    (List.range P.n2).all (fun w => (lkp st (2, w)).isSome) &&
    (usedBy st 1).all (fun ℓ => decide (ℓ < P.L) || !((usedBy st 2).contains ℓ))

/-- An edge witness with free f-positions: as `edgeOK`, without the anchoring on face `0`. -/
def edgeOKf (P : Pair) (st : State) (x y : ℕ) (w : ℕ × ℕ) : Bool :=
  match (faceList P)[w.1]? with
  | none => false
  | some (s, cyc) =>
    decide (w.2 < cyc.length) &&
      ((((labFace st (s, cyc))[w.2]? == some (some x)) &&
          ((labFace st (s, cyc))[(w.2 + 1) % cyc.length]? == some (some y))) ||
        (((labFace st (s, cyc))[w.2]? == some (some y)) &&
          ((labFace st (s, cyc))[(w.2 + 1) % cyc.length]? == some (some x))))

/-- The T1 check with free f-positions. -/
def t1fCheck (P : Pair) (st : State) (w : T1Witness) : Bool :=
  decide (w.cyc.length ∈ [4, 8, 16, 32, 64, 128]) && decide w.cyc.Nodup &&
    (w.edges.length == w.cyc.length) &&
    (List.range w.cyc.length).all (fun q =>
      edgeOKf P st (w.cyc.getD q 0) (w.cyc.getD ((q + 1) % w.cyc.length) 0) (w.edges.getD q (0, 0)))

/-- The WL leaf in its two-chord form: the label `u ≥ L` has the f-neighbours `x ≠ y` (union edges read at
`(i1, p1)` and `(i2, p2)`), and `x`, `y` are not consecutive on `f`. -/
def wl2Chk (P : Pair) (st : State) (u x i1 p1 y i2 p2 : ℕ) : Bool :=
  decide (P.L ≤ u) && decide (x < P.L) && decide (y < P.L) && decide (x ≠ y) && !posAdj P.L x y &&
    edgeHas P st u x i1 p1 && edgeHas P st u y i2 p2

/-- R3 certificates. -/
inductive RCert where
  | node (ch : List RCert) : RCert
  | nodeR (i : ℕ) (ch : List RCert) : RCert
  | x (c : XCert) : RCert
  | dl (i px py j qx qy k : ℕ) : RCert
  | acc : RCert
  | t1f (w : T1Witness) : RCert
  | wl2 (u x i1 p1 y i2 p2 : ℕ) : RCert
  | h235 (i j p q : ℕ) : RCert

mutual
/-- The tree check of an `RCert`. With `ac = false` the `acc` leaf fails. -/
def chkR (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) : RCert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsR ac P nc depth st sv (ctcCandsN P st nc sv depth) ch
  | .nodeR i ch =>
    match P.order[depth]?, (faceList P)[i]? with
    | some sv, some F =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
        chkKidsR ac P nc depth st sv (ctcCandsR P st sv.1 depth F) ch
    | _, _ => false
  | .x c => chkX P depth st c
  | .dl i px py j qx qy k => chkDL P st i px py j qx qy k
  | .acc => ac && accChk P st
  | .t1f w => t1fCheck P st w
  | .wl2 u x i1 p1 y i2 p2 => wl2Chk P st u x i1 p1 y i2 p2
  | .h235 i j p q => t23Chk P st 9 i j p q

/-- The children of a node: one per candidate label, in order. -/
def chkKidsR (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List RCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chkR ac P nc (depth + 1) ((sv, ℓ) :: st) c && chkKidsR ac P nc depth st sv ls cs
  | _, _ => false
end

/-- The check of a whole `RCert` for the placement of `P`: the no-contact list and the tree. -/
def chkTopR (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : RCert) : Bool :=
  ctcNcOK P nc && chkR ac P nc 0 (initState P) c

/-- One R3 run at a fixed face length: orientation `o`, placement `a`, decision order, no-contact list, tree. -/
structure RRun where
  o : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  nc : List ((ℕ × ℕ) × (ℕ × ℕ))
  tree : RCert

/-- The check of one R3 run of the ordered key pair `(k1, k2)` at the face length `n`. -/
def r3RunChk (k1 k2 n : ℕ) (r : RRun) : Bool :=
  chkTopR true (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) n r.a r.order) r.nc r.tree

/-- The P-disjoint cover at the length `n`: a run for every orientation and every P-disjoint placement. -/
def r3CoverAt (k1 k2 n : ℕ) (runs : List RRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range n).all fun a =>
      !(decide (tdxM k1 ≤ a) && decide (a + tdxM k2 ≤ n)) || runs.any (fun r => r.o == o && r.a == a)

theorem r3CoverAt_spec {k1 k2 n : ℕ} {runs : List RRun} (h : r3CoverAt k1 k2 n runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (ha1 : tdxM k1 ≤ a) (ha2 : a + tdxM k2 ≤ n) (han : a < n) :
    ∃ r ∈ runs, r.o = o ∧ r.a = a := by
  unfold r3CoverAt at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 a (List.mem_range.2 han)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with (h2 | h2) | ⟨r, hr, hro, hra⟩
  · omega
  · omega
  · exact ⟨r, hr, hro, hra⟩

/-! ### Split equations (a run checked in pieces) -/

/-- The facts of a plain node (same as `ctcNodeN`). -/
def rNodeN (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) :
    Bool :=
  (P.order[d]? == some sv) && decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
    !((st.map Prod.fst).contains sv) && (ctcCandsN P st nc sv d == ls)

/-- The facts of a restricted node at face `i` (same as `ctcNodeRN`). -/
def rNodeRN (P : Pair) (d : ℕ) (st : State) (sv : ℕ × ℕ) (i : ℕ) (ls : List ℕ) : Bool :=
  (P.order[d]? == some sv) && decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
    !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
    match (faceList P)[i]? with
    | some F => ctcCandsR P st sv.1 d F == ls
    | none => false

theorem r_node_split {ac : Bool} {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State}
    {sv : ℕ × ℕ} {ls : List ℕ} {ch : List RCert} (h : rNodeN P nc d st sv ls = true)
    (hk : chkKidsR ac P nc d st sv ls ch = true) : chkR ac P nc d st (.node ch) = true := by
  unfold rNodeN at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hsv, hr⟩, hnd⟩, hls⟩ := h
  rw [chkR, hsv]
  simp only [Bool.and_eq_true]
  refine ⟨⟨hr, hnd⟩, ?_⟩
  rw [hls]
  exact hk

theorem r_nodeR_split {ac : Bool} {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State}
    {sv : ℕ × ℕ} {i : ℕ} {ls : List ℕ} {ch : List RCert} (h : rNodeRN P d st sv i ls = true)
    (hk : chkKidsR ac P nc d st sv ls ch = true) : chkR ac P nc d st (.nodeR i ch) = true := by
  unfold rNodeRN at h
  rcases hF : (faceList P)[i]? with _ | F
  · rw [hF] at h
    simp at h
  · rw [hF] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hsv, hr⟩, hnd⟩, hok⟩, hls⟩ := h
    rw [chkR, hsv, hF]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨hr, hnd⟩, hok⟩, ?_⟩
    rw [hls]
    exact hk

theorem r_kids_nil {ac : Bool} {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State}
    {sv : ℕ × ℕ} : chkKidsR ac P nc d st sv [] [] = true := by
  rw [chkKidsR]

theorem r_kids_single {ac : Bool} {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State}
    {sv : ℕ × ℕ} {ℓ : ℕ} {c : RCert} (d' : ℕ) (hd : d + 1 = d')
    (h : chkR ac P nc d' ((sv, ℓ) :: st) c = true) : chkKidsR ac P nc d st sv [ℓ] [c] = true := by
  subst hd
  rw [chkKidsR]
  simp only [h, r_kids_nil, Bool.and_self]

theorem r_kids_append {ac : Bool} {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : ℕ} {st : State}
    {sv : ℕ × ℕ} :
    ∀ (ls1 : List ℕ) (cs1 : List RCert) {ls2 : List ℕ} {cs2 : List RCert},
      chkKidsR ac P nc d st sv ls1 cs1 = true → chkKidsR ac P nc d st sv ls2 cs2 = true →
      chkKidsR ac P nc d st sv (ls1 ++ ls2) (cs1 ++ cs2) = true
  | [], [], _, _, _, h2 => by simpa using h2
  | ℓ :: ls1, c :: cs1, _, _, h1, h2 => by
    rw [chkKidsR] at h1
    simp only [Bool.and_eq_true] at h1
    show chkKidsR ac P nc d st sv (ℓ :: (ls1 ++ _)) (c :: (cs1 ++ _)) = true
    rw [chkKidsR]
    simp only [Bool.and_eq_true]
    exact ⟨h1.1, r_kids_append ls1 cs1 h1.2 h2⟩
  | [], _ :: _, _, _, h1, _ => by simp [chkKidsR] at h1
  | _ :: _, [], _, _, h1, _ => by simp [chkKidsR] at h1

theorem r_top_split {ac : Bool} {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {c : RCert}
    (hnc : ctcNcOK P nc = true) (h : chkR ac P nc 0 (initState P) c = true) : chkTopR ac P nc c = true := by
  unfold chkTopR
  simp only [hnc, h, Bool.and_self]

end Erdos64.Planar.HK.S3.Tree

end
