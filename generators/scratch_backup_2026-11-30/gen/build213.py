import sys
sys.path.insert(0, '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/gen')
import gen213 as g

HEADER = r'''/-
Erdős Problem 64 for cubic planar graphs: [HK] item 2.13 (two non-consecutive `6`-faces are disjoint)
in the setting S2.2A (track H2b3; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, item 2.13).
-/
module

public import Erdos64.Planar.HK.S2.Item212

/-!
# Item 2.13: non-consecutive `6`-faces are disjoint

In the setting `Pent H d₀` (`Setup5.lean`, `Item212.lean`), let `f0 = H.ρ.nbr d₀ 0` and
`f2 = H.ρ.nbr d₀ 2` both have length `6`. Then they are vertex-disjoint. Every other pair of
non-consecutive faces `nbr d₀ i`, `nbr d₀ (i+2)` is the same statement at the rotated dart.

Labels. `P0 j = fvert (ed 0) j` (positions of `f0`: `x1, x0, y0, a0, b0, y1`) and
`P2 j = fvert (ed 2) j` (positions of `f2`: `x3, x2, y2, a2, b2, y3`), with `a0 = P0 3`,
`b0 = P0 4`, `a2 = P2 3`, `b2 = P2 4`.

Proof (blueprint 2.13, in these labels). Suppose `w` is common. Then `b2` is a vertex of `f0`
(`b2_mem_V0`: a common edge of `f0` and `f2` has its two ends in `{a2, b2, y3}`, and the only
edges of `f2` inside that set contain `b2`). So `b2 ∈ {y0, a0, b0}`. Case (d): `y3 ∉ f0`; then the
three cases `b2 = y0, a0, b0` give three `8`-cycles. Case (e): `y3 = a0` or `y3 = b0`. For
`y3 = b0`, the neighbours of `y3` force `b2 = a0`, giving an `8`-cycle. For `y3 = a0`, `b2 = y0` or
`b2 = b0`, each giving an `8`-cycle. Every cycle has length `8 ∈ U7`, contradicting `noU7`.
Distinctness of the eight labels in each cycle: `General` facts (70 pairs, generated from the
table of atoms; the eight exceptional pairs are handled in the case where they occur, by `three_contra`
(two vertices of the common edge) or by the positions in `f0` or `f2`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices of `f0 = H.ρ.nbr d₀ 0` by position. -/
def P0 (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : V := H.ρ.fvert (ed H d₀ 0) j

/-- The vertices of `f2 = H.ρ.nbr d₀ 2` by position. -/
def P2 (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : V := H.ρ.fvert (ed H d₀ 2) j

/-- An `8`-cycle with distinct vertices contradicts `noU7`. -/
theorem noU7_eight (H : HK.HKData G) {a b c d e f g h : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h)
    (hha : G.Adj h a) (hn : [a, b, c, d, e, f, g, h].Nodup) : False :=
  H.noU7 _ (isCyc_of_isChain (x := a) (by simp) hn (by simp)
    (by simp [hab, hbc, hcd, hde, hef, hfg, hgh, hha])) (by simp [U7])

/-- A vertex of a cubic graph has exactly three neighbours: a fourth one is one of them. -/
theorem adj_three (hreg : G.IsRegularOfDegree 3) {v p q r w : V} (hp : G.Adj v p)
    (hq : G.Adj v q) (hr : G.Adj v r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hw : G.Adj v w) : w = p ∨ w = q ∨ w = r := by
  classical
  have hsub : ({p, q, r} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  have heq : ({p, q, r} : Finset V) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    exact (Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩).ge
  have hw' : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).2 hw
  rw [← heq] at hw'
  simpa using hw'

section Item213

variable {H : HK.HKData G} {d₀ : G.Dart}

/-! ### Walk identities of `f0` and `f2` -/

theorem P0_0 : P0 H d₀ 0 = H.ρ.fvert d₀ 1 := fvert_ed_zero 0

theorem P0_1 : P0 H d₀ 1 = H.ρ.fvert d₀ 0 := fvert_ed_one 0

theorem P0_2 : P0 H d₀ 2 = yv H d₀ 0 := fvert_ed_two 0

theorem P0_5 (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) : P0 H d₀ 5 = yv H d₀ 1 :=
  fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = 5 + 1 from h0)

theorem P0_six (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) : P0 H d₀ 6 = P0 H d₀ 0 := by
  have h := H.ρ.fvert_add_faceLen (ed H d₀ 0) 0
  rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = 6 from h0, zero_add] at h
  exact h

theorem P2_0 : P2 H d₀ 0 = H.ρ.fvert d₀ 3 := fvert_ed_zero 2

theorem P2_1 : P2 H d₀ 1 = H.ρ.fvert d₀ 2 := fvert_ed_one 2

theorem P2_2 : P2 H d₀ 2 = yv H d₀ 2 := fvert_ed_two 2

theorem P2_5 (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) : P2 H d₀ 5 = yv H d₀ 3 :=
  fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ 2)) = 5 + 1 from h2)

theorem P2_six (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) : P2 H d₀ 6 = P2 H d₀ 0 := by
  have h := H.ρ.fvert_add_faceLen (ed H d₀ 2) 0
  rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 2)) = 6 from h2, zero_add] at h
  exact h

theorem adjP0_34 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := H.ρ.adj_fvert_succ _ 3

theorem adjP0_23 : G.Adj (P0 H d₀ 2) (P0 H d₀ 3) := H.ρ.adj_fvert_succ _ 2

theorem adjP0_45 : G.Adj (P0 H d₀ 4) (P0 H d₀ 5) := H.ρ.adj_fvert_succ _ 4

theorem adjP2_23 : G.Adj (P2 H d₀ 2) (P2 H d₀ 3) := H.ρ.adj_fvert_succ _ 2

theorem adjP2_34 : G.Adj (P2 H d₀ 3) (P2 H d₀ 4) := H.ρ.adj_fvert_succ _ 3

theorem adjP2_45 : G.Adj (P2 H d₀ 4) (P2 H d₀ 5) := H.ρ.adj_fvert_succ _ 4

/-! ### Positions, and the vertices of the faces -/

theorem P0_inj (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) {p q : ℕ} (hp : p < 6) (hq : q < 6)
    (e : P0 H d₀ p = P0 H d₀ q) : p = q :=
  H.ρ.fvert_injOn (ed H d₀ 0) (H.faceCycle _) (i := p) (j := q)
    (by rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = 6 from h0]; exact hp)
    (by rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = 6 from h0]; exact hq) e

theorem P2_inj (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) {p q : ℕ} (hp : p < 6) (hq : q < 6)
    (e : P2 H d₀ p = P2 H d₀ q) : p = q :=
  H.ρ.fvert_injOn (ed H d₀ 2) (H.faceCycle _) (i := p) (j := q)
    (by rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 2)) = 6 from h2]; exact hp)
    (by rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 2)) = 6 from h2]; exact hq) e

theorem ne_P0 (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) {p q : ℕ} (hp : p < 6) (hq : q < 6)
    (hpq : p ≠ q) : P0 H d₀ p ≠ P0 H d₀ q :=
  fun e => hpq (P0_inj h0 hp hq e)

theorem ne_P2 (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) {p q : ℕ} (hp : p < 6) (hq : q < 6)
    (hpq : p ≠ q) : P2 H d₀ p ≠ P2 H d₀ q :=
  fun e => hpq (P2_inj h2 hp hq e)

theorem mem_F (hP : Pent H d₀) {i : ℕ} (hi : i < 5) :
    H.ρ.fvert d₀ i ∈ H.ρ.faceVerts (H.ρ.face d₀) :=
  (H.ρ.mem_faceVerts_iff_exists d₀ _).2 ⟨i, by rw [hP.len5]; exact hi, rfl⟩

theorem mem_P0 (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) {p : ℕ} (hp : p < 6) :
    P0 H d₀ p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) :=
  (H.ρ.mem_faceVerts_iff_exists (ed H d₀ 0) _).2
    ⟨p, by rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = 6 from h0]; exact hp, rfl⟩

theorem mem_P2 (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) {p : ℕ} (hp : p < 6) :
    P2 H d₀ p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 2) :=
  (H.ρ.mem_faceVerts_iff_exists (ed H d₀ 2) _).2
    ⟨p, by rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 2)) = 6 from h2]; exact hp, rfl⟩

/-- A label of the face `f0` at a position `p ≥ 2` is not a vertex of `f`. -/
theorem P0_ne_x (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) {p : ℕ}
    (hp2 : 2 ≤ p) (hp : p < 6) {i : ℕ} (hi : i < 5) : P0 H d₀ p ≠ H.ρ.fvert d₀ i := by
  intro e
  have hw : P0 H d₀ p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := mem_P0 h0 hp
  have hw' : P0 H d₀ p ∈ H.ρ.faceVerts (H.ρ.face d₀) := by
    rw [e]
    exact mem_F hP hi
  rcases inter_F_nbr hP 0 hw' hw with e' | e'
  · have : p = 1 := P0_inj h0 hp (by norm_num) (by rw [P0_1]; exact e')
    omega
  · have : p = 0 := P0_inj h0 hp (by norm_num) (by rw [P0_0]; exact e')
    omega

/-- A label of the face `f2` at a position `p ≥ 2` is not a vertex of `f`. -/
theorem P2_ne_x (hP : Pent H d₀) (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) {p : ℕ}
    (hp2 : 2 ≤ p) (hp : p < 6) {i : ℕ} (hi : i < 5) : P2 H d₀ p ≠ H.ρ.fvert d₀ i := by
  intro e
  have hw : P2 H d₀ p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 2) := mem_P2 h2 hp
  have hw' : P2 H d₀ p ∈ H.ρ.faceVerts (H.ρ.face d₀) := by
    rw [e]
    exact mem_F hP hi
  rcases inter_F_nbr hP 2 hw' hw with e' | e'
  · have : p = 1 := P2_inj h2 hp (by norm_num) (by rw [P2_1]; exact e')
    omega
  · have : p = 0 := P2_inj h2 hp (by norm_num) (by rw [P2_0]; exact e')
    omega

/-- `x i` (`i ≥ 2`) is not a vertex of `f0`. -/
theorem x_notin_V0 (hP : Pent H d₀) {i : ℕ} (hi : i < 5) (hi2 : 2 ≤ i) :
    H.ρ.fvert d₀ i ∉ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := by
  intro h
  rcases inter_F_nbr hP 0 (mem_F hP hi) h with e | e
  · have := fvert_inj hP hi (by norm_num) e
    omega
  · have := fvert_inj hP hi (by norm_num) e
    omega

/-- `x i` (`i ≠ 2, 3`) is not a vertex of `f2`. -/
theorem x_notin_V2 (hP : Pent H d₀) {i : ℕ} (hi : i < 5) (hi2 : i ≠ 2) (hi3 : i ≠ 3) :
    H.ρ.fvert d₀ i ∉ H.ρ.faceVerts (H.ρ.nbr d₀ 2) := by
  intro h
  rcases inter_F_nbr hP 2 (mem_F hP hi) h with e | e
  · exact hi2 (fvert_inj hP hi (by norm_num) e)
  · exact hi3 (fvert_inj hP hi (by norm_num) e)

theorem yv1_mem_nbr1 : yv H d₀ 1 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 1) := by
  have h := H.ρ.snd_mem_faceVerts (H.ρ.spoke d₀ 1)
  rw [face_spoke'] at h
  exact h

theorem yv2_mem_nbr1 : yv H d₀ 2 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 1) := by
  have h := H.ρ.fst_mem_faceVerts (H.ρ.spoke d₀ 2).symm
  have e : H.ρ.face (H.ρ.spoke d₀ 2).symm = H.ρ.nbr d₀ 1 := face_spoke_symm' 1
  rw [e] at h
  exact h

theorem normal_nbr {k : ℕ} (h : H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) : H.Normal (H.ρ.nbr d₀ k) :=
  H.normal_of_faceLen_le (by rw [h]; norm_num)

/-- `y 2` is not a vertex of `f0`. -/
theorem yv2_notin_V0 (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) :
    yv H d₀ 2 ∉ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := by
  intro h
  rcases inter_nbr_succ 0 (Or.inl (normal_nbr h0)) h yv2_mem_nbr1 with e | e
  · exact y_ne_x_all hP (j := 2) (i := 0 + 1) (by norm_num) (by norm_num) e
  · exact item212 hP 2 (0 + 1) (by norm_num) (by norm_num) (by norm_num) e

/-- `y 1` is not a vertex of `f2`. -/
theorem y1_notin_V2 (hP : Pent H d₀) (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) :
    yv H d₀ 1 ∉ H.ρ.faceVerts (H.ρ.nbr d₀ 2) := by
  intro h
  rcases inter_nbr_succ 1 (Or.inr (normal_nbr h2)) yv1_mem_nbr1 h with e | e
  · exact y_ne_x_all hP (j := 1) (i := 1 + 1) (by norm_num) (by norm_num) e
  · exact item212 hP 1 (1 + 1) (by norm_num) (by norm_num) (by norm_num) e

theorem P0_ne_yv2 (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6) {p : ℕ}
    (hp : p < 6) : P0 H d₀ p ≠ yv H d₀ 2 := by
  intro e
  exact yv2_notin_V0 hP h0 (by rw [← e]; exact mem_P0 h0 hp)

theorem P2_ne_yv1 (hP : Pent H d₀) (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) {p : ℕ}
    (hp : p < 6) : P2 H d₀ p ≠ yv H d₀ 1 := by
  intro e
  exact y1_notin_V2 hP h2 (by rw [← e]; exact mem_P2 h2 hp)

/-- The label `x 1` and `x 0` and the other two `f`-vertices are not both in one face. -/
theorem nbr0_ne_nbr2 (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6)
    (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) : H.ρ.nbr d₀ 0 ≠ H.ρ.nbr d₀ 2 := by
  intro e
  have hx : H.ρ.fvert d₀ 0 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 2) := by
    rw [← e, ← P0_1]
    exact mem_P0 h0 (by norm_num)
  exact x_notin_V2 hP (i := 0) (by norm_num) (by norm_num) (by norm_num) hx

/-- Three distinct common vertices of `f0` and `f2` are impossible: a common edge contains them. -/
theorem three_contra (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6)
    (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) {u v w : V}
    (hu : u ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0)) (hu2 : u ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 2))
    (hv : v ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0)) (hv2 : v ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 2))
    (hw : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0)) (hw2 : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 2))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : False := by
  have hfg := nbr0_ne_nbr2 hP h0 h2
  have hn : H.Normal (H.ρ.nbr d₀ 0) ∨ H.Normal (H.ρ.nbr d₀ 2) := Or.inl (normal_nbr h0)
  obtain ⟨e, he0, he2, hue⟩ := H.ρ.exists_common_edge H.cubic hfg hu hu2
  have hve := H.common_vertex_mem_edge hfg (Or.inl (normal_nbr h0)) he0 he2 hv hv2
  have hwe := H.common_vertex_mem_edge hfg (Or.inl (normal_nbr h0)) he0 he2 hw hw2
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mem_iff] at hue hve hwe
    rcases hue with h1 | h1 <;> rcases hve with h2' | h2' <;> rcases hwe with h3 | h3 <;>
      first
      | exact huv (h1.trans h2'.symm)
      | exact huw (h1.trans h3.symm)
      | exact hvw (h2'.trans h3.symm)

/-- The vertex `b2 = P2 4` lies on `f0` (blueprint 2.13 step 6): a common edge of `f0` and `f2` has
`b2` as an end, since the other edges of `f2` with both ends in `f0` do not exist. -/
theorem b2_mem_V0 (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6)
    (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) {u : V} (hu : u ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0))
    (hu2 : u ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 2)) :
    P2 H d₀ 4 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := by
  have hfg := nbr0_ne_nbr2 hP h0 h2
  obtain ⟨e, he0, he2, -⟩ := H.ρ.exists_common_edge H.cubic hfg hu hu2
  obtain ⟨j, hj, hje⟩ := (H.ρ.mem_faceEdges_iff_exists (ed H d₀ 2) e).1 he2
  rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 2)) = 6 from h2] at hj
  rw [H.ρ.edge_fdart] at hje
  have hend : ∀ x, x ∈ e → x ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) :=
    fun x hx => H.mem_faceVerts_of_mem_faceEdges he0 hx
  have h60 : P2 H d₀ (5 + 1) = P2 H d₀ 0 := P2_six h2
  interval_cases j
  · have hm : P2 H d₀ 0 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) :=
      hend _ (by rw [← hje]; exact Sym2.mem_mk_left _ _)
    rw [P2_0] at hm
    exact (x_notin_V0 hP (i := 3) (by norm_num) (by norm_num) hm).elim
  · have hm : P2 H d₀ 1 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) :=
      hend _ (by rw [← hje]; exact Sym2.mem_mk_left _ _)
    rw [P2_1] at hm
    exact (x_notin_V0 hP (i := 2) (by norm_num) (by norm_num) hm).elim
  · have hm : P2 H d₀ 2 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) :=
      hend _ (by rw [← hje]; exact Sym2.mem_mk_left _ _)
    rw [P2_2] at hm
    exact (yv2_notin_V0 hP h0 hm).elim
  · exact hend (P2 H d₀ 4) (by rw [← hje]; exact Sym2.mem_mk_right _ _)
  · exact hend (P2 H d₀ 4) (by rw [← hje]; exact Sym2.mem_mk_left _ _)
  · have hm : P2 H d₀ 0 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) :=
      hend _ (by rw [← hje, ← h60]; exact Sym2.mem_mk_right _ _)
    rw [P2_0] at hm
    exact (x_notin_V0 hP (i := 3) (by norm_num) (by norm_num) hm).elim
'''

# Main theorem template. @@GENERAL@@ is the generated block; @@NODUP_k@@ are the simp facts.
MAIN = r'''
/-- **[HK] item 2.13, base form.** If `f0 = nbr d₀ 0` and `f2 = nbr d₀ 2` have length `6`, then
they are vertex-disjoint. -/
theorem item213_base (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6)
    (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) :
    Disjoint (H.ρ.faceVerts (H.ρ.nbr d₀ 0)) (H.ρ.faceVerts (H.ρ.nbr d₀ 2)) := by
  rw [Finset.disjoint_left]
  intro w hw0 hw2
@@GENERAL@@
  have hb2 : P2 H d₀ 4 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := b2_mem_V0 hP h0 h2 hw0 hw2
  have hb2c : P2 H d₀ 4 = yv H d₀ 0 ∨ P2 H d₀ 4 = P0 H d₀ 3 ∨ P2 H d₀ 4 = P0 H d₀ 4 := by
    obtain ⟨j, hj, hjv⟩ := (H.ρ.mem_faceVerts_iff_exists (ed H d₀ 0) (P2 H d₀ 4)).1 hb2
    rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = 6 from h0] at hj
    have hPj : P0 H d₀ j = P2 H d₀ 4 := hjv
    interval_cases j
    · exact (P2_ne_x hP h2 (p := 4) (i := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hPj]; exact P0_0)).elim
    · exact (P2_ne_x hP h2 (p := 4) (i := 0) (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hPj]; exact P0_1)).elim
    · exact Or.inl (by rw [← hPj]; exact P0_2)
    · exact Or.inr (Or.inl hPj.symm)
    · exact Or.inr (Or.inr hPj.symm)
    · exact (P2_ne_yv1 hP h2 (p := 4) (by norm_num) (by rw [← hPj]; exact P0_5 h0)).elim
  -- the neighbours of `y 3` (in `f0`, when `y 3 ∈ f0`) and the case split
  by_cases hy3 : yv H d₀ 3 ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0)
  · obtain ⟨j, hj, hjv⟩ := (H.ρ.mem_faceVerts_iff_exists (ed H d₀ 0) (yv H d₀ 3)).1 hy3
    rw [show H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = 6 from h0] at hj
    have hPj : P0 H d₀ j = yv H d₀ 3 := hjv
    interval_cases j
    · exact (y_ne_x_all hP (j := 3) (i := 1) (by norm_num) (by norm_num)
        (by rw [← hPj]; exact P0_0)).elim
    · exact (y_ne_x_all hP (j := 3) (i := 0) (by norm_num) (by norm_num)
        (by rw [← hPj]; exact P0_1)).elim
    · exact (item212 hP 3 0 (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hPj, P0_2])).elim
    · -- case (e), `y 3 = a0`
      have hB : yv H d₀ 3 = P0 H d₀ 3 := hPj.symm
      have hPP3 : P0 H d₀ 3 = P2 H d₀ 5 := hB.symm.trans (P2_5 h2).symm
@@CASEB@@
    · -- case (e), `y 3 = b0`
      have hA : yv H d₀ 3 = P0 H d₀ 4 := hPj.symm
@@CASEA@@
    · exact (item212 hP 3 1 (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hPj, P0_5 h0])).elim
  · -- case (d): `y 3` is not on `f0`
    have N_y3_a0 : yv H d₀ 3 ≠ P0 H d₀ 3 := fun e => hy3 (by rw [e]; exact mem_P0 h0 (by norm_num))
    have N_y3_b0 : yv H d₀ 3 ≠ P0 H d₀ 4 := fun e => hy3 (by rw [e]; exact mem_P0 h0 (by norm_num))
    have adj_y3_5 : G.Adj (yv H d₀ 3) (H.ρ.fvert d₀ 3) := (adj_spoke 3).symm
    rcases hb2c with hb | hb | hb
@@CASED1@@
@@CASED2@@
@@CASED3@@

end Item213

end Erdos64.Planar.HK.S2
'''

if __name__ == '__main__':
    out = HEADER + MAIN.replace('@@GENERAL@@', g.general_block())
    # the caller fills the remaining placeholders by hand; write the partial file
    open(sys.argv[1], 'w').write(out)
    print('written', sys.argv[1], out.count('\n'))
