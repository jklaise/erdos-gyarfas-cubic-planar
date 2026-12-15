/-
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

open Erdos64.Planar.HK.S2.Setup5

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

theorem x_ne (hP : Pent H d₀) {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
    H.ρ.fvert d₀ i ≠ H.ρ.fvert d₀ j :=
  fun e => hij (fvert_inj hP hi hj e)

theorem fvert_mod (hP : Pent H d₀) (m : ℕ) : H.ρ.fvert d₀ m = H.ρ.fvert d₀ (m % 5) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 5 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have e : H.ρ.fvert d₀ m = H.ρ.fvert d₀ (m - 5) := by
        have h5 := fvert_add_five hP (m - 5)
        rwa [show m - 5 + 5 = m by omega] at h5
      rw [e, ih (m - 5) (by omega)]
      congr 1
      omega

theorem fvert_mod_eq (hP : Pent H d₀) {m i : ℕ} (h : m % 5 = i) :
    H.ρ.fvert d₀ m = H.ρ.fvert d₀ i := by
  rw [fvert_mod hP m, h]

/-- `y j` is not a vertex of `f` (all indices below `5`). -/
theorem y_ne_x_all (hP : Pent H d₀) {j i : ℕ} (hj : j < 5) (hi : i < 5) :
    yv H d₀ j ≠ H.ρ.fvert d₀ i := by
  obtain ⟨k, hk, hmod⟩ : ∃ k, k < 5 ∧ (j + k) % 5 = i := ⟨(i + 5 - j) % 5, by omega, by omega⟩
  rw [← fvert_mod_eq hP hmod]
  interval_cases k
  · exact y_ne_self_gen j
  · exact y_ne_next_gen j
  · exact y_ne_two_gen hP j
  · exact y_ne_three_gen hP j
  · exact y_ne_prev_gen hP j

theorem adjY0A0 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := by
  have h := (H.ρ.adj_fvert_succ (ed H d₀ 0) 2)
  rw [show H.ρ.fvert (ed H d₀ 0) (2 + 1) = P0 H d₀ 3 from rfl] at h
  rw [show H.ρ.fvert (ed H d₀ 0) 2 = yv H d₀ 0 from fvert_ed_two 0] at h
  exact h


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
    (_h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) : H.ρ.nbr d₀ 0 ≠ H.ρ.nbr d₀ 2 := by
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

/-- **[HK] item 2.13, base form.** If `f0 = nbr d₀ 0` and `f2 = nbr d₀ 2` have length `6`, then
they are vertex-disjoint. -/
theorem item213_base (hP : Pent H d₀) (h0 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6)
    (h2 : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6) :
    Disjoint (H.ρ.faceVerts (H.ρ.nbr d₀ 0)) (H.ρ.faceVerts (H.ρ.nbr d₀ 2)) := by
  rw [Finset.disjoint_left]
  intro w hw0 hw2
  have N_x0_x1 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x0_x2 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x0_x3 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 3 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x0_x4 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 4 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x0_y0 : H.ρ.fvert d₀ 0 ≠ yv H d₀ 0 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x0_y1 : H.ρ.fvert d₀ 0 ≠ yv H d₀ 1 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x0_y2 : H.ρ.fvert d₀ 0 ≠ yv H d₀ 2 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x0_y3 : H.ρ.fvert d₀ 0 ≠ yv H d₀ 3 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x0_a0 : H.ρ.fvert d₀ 0 ≠ P0 H d₀ 3 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x0_b0 : H.ρ.fvert d₀ 0 ≠ P0 H d₀ 4 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x0_a2 : H.ρ.fvert d₀ 0 ≠ P2 H d₀ 3 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x0_b2 : H.ρ.fvert d₀ 0 ≠ P2 H d₀ 4 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x1_x2 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 2 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x1_x3 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 3 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x1_x4 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 4 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x1_y0 : H.ρ.fvert d₀ 1 ≠ yv H d₀ 0 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x1_y1 : H.ρ.fvert d₀ 1 ≠ yv H d₀ 1 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x1_y2 : H.ρ.fvert d₀ 1 ≠ yv H d₀ 2 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x1_y3 : H.ρ.fvert d₀ 1 ≠ yv H d₀ 3 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x1_a0 : H.ρ.fvert d₀ 1 ≠ P0 H d₀ 3 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x1_b0 : H.ρ.fvert d₀ 1 ≠ P0 H d₀ 4 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x1_a2 : H.ρ.fvert d₀ 1 ≠ P2 H d₀ 3 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x1_b2 : H.ρ.fvert d₀ 1 ≠ P2 H d₀ 4 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x2_x3 : H.ρ.fvert d₀ 2 ≠ H.ρ.fvert d₀ 3 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x2_x4 : H.ρ.fvert d₀ 2 ≠ H.ρ.fvert d₀ 4 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x2_y0 : H.ρ.fvert d₀ 2 ≠ yv H d₀ 0 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x2_y1 : H.ρ.fvert d₀ 2 ≠ yv H d₀ 1 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x2_y2 : H.ρ.fvert d₀ 2 ≠ yv H d₀ 2 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x2_y3 : H.ρ.fvert d₀ 2 ≠ yv H d₀ 3 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x2_a0 : H.ρ.fvert d₀ 2 ≠ P0 H d₀ 3 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x2_b0 : H.ρ.fvert d₀ 2 ≠ P0 H d₀ 4 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x2_a2 : H.ρ.fvert d₀ 2 ≠ P2 H d₀ 3 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x2_b2 : H.ρ.fvert d₀ 2 ≠ P2 H d₀ 4 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x3_x4 : H.ρ.fvert d₀ 3 ≠ H.ρ.fvert d₀ 4 := (x_ne hP (by norm_num) (by norm_num) (by norm_num))
  have N_x3_y0 : H.ρ.fvert d₀ 3 ≠ yv H d₀ 0 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x3_y1 : H.ρ.fvert d₀ 3 ≠ yv H d₀ 1 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x3_y2 : H.ρ.fvert d₀ 3 ≠ yv H d₀ 2 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x3_y3 : H.ρ.fvert d₀ 3 ≠ yv H d₀ 3 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x3_a0 : H.ρ.fvert d₀ 3 ≠ P0 H d₀ 3 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x3_b0 : H.ρ.fvert d₀ 3 ≠ P0 H d₀ 4 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x3_a2 : H.ρ.fvert d₀ 3 ≠ P2 H d₀ 3 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x3_b2 : H.ρ.fvert d₀ 3 ≠ P2 H d₀ 4 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x4_y0 : H.ρ.fvert d₀ 4 ≠ yv H d₀ 0 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x4_y1 : H.ρ.fvert d₀ 4 ≠ yv H d₀ 1 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x4_y2 : H.ρ.fvert d₀ 4 ≠ yv H d₀ 2 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x4_y3 : H.ρ.fvert d₀ 4 ≠ yv H d₀ 3 := (Ne.symm (y_ne_x_all hP (by norm_num) (by norm_num)))
  have N_x4_a0 : H.ρ.fvert d₀ 4 ≠ P0 H d₀ 3 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x4_b0 : H.ρ.fvert d₀ 4 ≠ P0 H d₀ 4 := (Ne.symm (P0_ne_x hP h0 (by norm_num) (by norm_num) (by norm_num)))
  have N_x4_a2 : H.ρ.fvert d₀ 4 ≠ P2 H d₀ 3 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_x4_b2 : H.ρ.fvert d₀ 4 ≠ P2 H d₀ 4 := (Ne.symm (P2_ne_x hP h2 (by norm_num) (by norm_num) (by norm_num)))
  have N_y0_y1 : yv H d₀ 0 ≠ yv H d₀ 1 := (item212 hP 0 1 (by norm_num) (by norm_num) (by norm_num))
  have N_y0_y2 : yv H d₀ 0 ≠ yv H d₀ 2 := (item212 hP 0 2 (by norm_num) (by norm_num) (by norm_num))
  have N_y0_y3 : yv H d₀ 0 ≠ yv H d₀ 3 := (item212 hP 0 3 (by norm_num) (by norm_num) (by norm_num))
  have N_y0_a0 : yv H d₀ 0 ≠ P0 H d₀ 3 := (by rw [← P0_2]; exact ne_P0 h0 (by norm_num) (by norm_num) (by norm_num))
  have N_y0_b0 : yv H d₀ 0 ≠ P0 H d₀ 4 := (by rw [← P0_2]; exact ne_P0 h0 (by norm_num) (by norm_num) (by norm_num))
  have N_y1_y2 : yv H d₀ 1 ≠ yv H d₀ 2 := (item212 hP 1 2 (by norm_num) (by norm_num) (by norm_num))
  have N_y1_y3 : yv H d₀ 1 ≠ yv H d₀ 3 := (item212 hP 1 3 (by norm_num) (by norm_num) (by norm_num))
  have N_y1_a0 : yv H d₀ 1 ≠ P0 H d₀ 3 := (by rw [← P0_5 h0]; exact ne_P0 h0 (by norm_num) (by norm_num) (by norm_num))
  have N_y1_b0 : yv H d₀ 1 ≠ P0 H d₀ 4 := (by rw [← P0_5 h0]; exact ne_P0 h0 (by norm_num) (by norm_num) (by norm_num))
  have N_y1_a2 : yv H d₀ 1 ≠ P2 H d₀ 3 := (Ne.symm (P2_ne_yv1 hP h2 (by norm_num)))
  have N_y1_b2 : yv H d₀ 1 ≠ P2 H d₀ 4 := (Ne.symm (P2_ne_yv1 hP h2 (by norm_num)))
  have N_y2_y3 : yv H d₀ 2 ≠ yv H d₀ 3 := (item212 hP 2 3 (by norm_num) (by norm_num) (by norm_num))
  have N_y2_a0 : yv H d₀ 2 ≠ P0 H d₀ 3 := (Ne.symm (P0_ne_yv2 hP h0 (by norm_num)))
  have N_y2_b0 : yv H d₀ 2 ≠ P0 H d₀ 4 := (Ne.symm (P0_ne_yv2 hP h0 (by norm_num)))
  have N_y2_a2 : yv H d₀ 2 ≠ P2 H d₀ 3 := (by rw [← P2_2]; exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num))
  have N_y2_b2 : yv H d₀ 2 ≠ P2 H d₀ 4 := (by rw [← P2_2]; exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num))
  have N_y3_a2 : yv H d₀ 3 ≠ P2 H d₀ 3 := (by rw [← P2_5 h2]; exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num))
  have N_y3_b2 : yv H d₀ 3 ≠ P2 H d₀ 4 := (by rw [← P2_5 h2]; exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num))
  have N_a0_b0 : P0 H d₀ 3 ≠ P0 H d₀ 4 := (ne_P0 h0 (by norm_num) (by norm_num) (by norm_num))
  have N_a2_b2 : P2 H d₀ 3 ≠ P2 H d₀ 4 := (ne_P2 h2 (by norm_num) (by norm_num) (by norm_num))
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
      rcases hb2c with hb' | hb' | hb'
      · -- leaf 6: `b2 = y 0`
        have N_y0_a2 : yv H d₀ 0 ≠ P2 H d₀ 3 := by
          rw [← hb']
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have N_a0_a2 : P0 H d₀ 3 ≠ P2 H d₀ 3 := by
          rw [hPP3]
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have N_b0_a2 : P0 H d₀ 4 ≠ P2 H d₀ 3 := by
          intro e
          exact three_contra hP h0 h2 (u := yv H d₀ 0) (v := P0 H d₀ 3) (w := P0 H d₀ 4)
            (by rw [← P0_2]; exact mem_P0 h0 (by norm_num))
            (by rw [← hb']; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [hPP3]; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [e]; exact mem_P2 h2 (by norm_num))
            N_y0_a0 N_y0_b0 N_a0_b0
        have hnd6 : [H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2, yv H d₀ 2, P2 H d₀ 3, yv H d₀ 0, P0 H d₀ 3, P0 H d₀ 4, yv H d₀ 1].Nodup := by
          simp [List.nodup_cons, N_x1_x2, N_x1_y2, N_x1_a2, N_x1_y0, N_x1_a0, N_x1_b0, N_x1_y1, N_x2_y2, N_x2_a2, N_x2_y0, N_x2_a0, N_x2_b0, N_x2_y1, N_y2_a2, (Ne.symm N_y0_y2), N_y2_a0, N_y2_b0, (Ne.symm N_y1_y2), (Ne.symm N_y0_a2), (Ne.symm N_a0_a2), (Ne.symm N_b0_a2), (Ne.symm N_y1_a2), N_y0_a0, N_y0_b0, N_y0_y1, N_a0_b0, (Ne.symm N_y1_a0), (Ne.symm N_y1_b0)]
        have e1 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := adj_12
        have e2 : G.Adj (H.ρ.fvert d₀ 2) (yv H d₀ 2) := adj_spoke 2
        have e3 : G.Adj (yv H d₀ 2) (P2 H d₀ 3) := by
          have h := (adjP2_23 (H := H) (d₀ := d₀))
          rw [P2_2] at h
          exact h
        have e4 : G.Adj (P2 H d₀ 3) (yv H d₀ 0) := by
          have h := (adjP2_34 (H := H) (d₀ := d₀))
          rw [hb'] at h
          exact h
        have e5 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
        have e6 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
        have e7 : G.Adj (P0 H d₀ 4) (yv H d₀ 1) := by
          have h := (adjP0_45 (H := H) (d₀ := d₀))
          rw [P0_5 h0] at h
          exact h
        have e8 : G.Adj (yv H d₀ 1) (H.ρ.fvert d₀ 1) := (adj_spoke 1).symm
        exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd6
      · -- `b2 = a0` would give `b2 = y 3 = a0 `, contradicting positions `4 ≠ 5`
        exact absurd (P2_inj h2 (by norm_num) (by norm_num) (hb'.trans hPP3)) (by norm_num)
      · -- leaf 5: `b2 = b0`
        have N_y0_a2 : yv H d₀ 0 ≠ P2 H d₀ 3 := by
          intro e
          exact three_contra hP h0 h2 (u := yv H d₀ 0) (v := P0 H d₀ 3) (w := P0 H d₀ 4)
            (by rw [← P0_2]; exact mem_P0 h0 (by norm_num))
            (by rw [e]; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [hPP3]; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [← hb']; exact mem_P2 h2 (by norm_num))
            N_y0_a0 N_y0_b0 N_a0_b0
        have N_a0_a2 : P0 H d₀ 3 ≠ P2 H d₀ 3 := by
          rw [hPP3]
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have N_b0_a2 : P0 H d₀ 4 ≠ P2 H d₀ 3 := by
          rw [← hb']
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have hnd5 : [H.ρ.fvert d₀ 0, yv H d₀ 0, P0 H d₀ 3, P0 H d₀ 4, P2 H d₀ 3, yv H d₀ 2, H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 1].Nodup := by
          simp [List.nodup_cons, N_x0_y0, N_x0_a0, N_x0_b0, N_x0_a2, N_x0_y2, N_x0_x2, N_x0_x1, N_y0_a0, N_y0_b0, N_y0_a2, N_y0_y2, (Ne.symm N_x2_y0), (Ne.symm N_x1_y0), N_a0_b0, N_a0_a2, (Ne.symm N_y2_a0), (Ne.symm N_x2_a0), (Ne.symm N_x1_a0), N_b0_a2, (Ne.symm N_y2_b0), (Ne.symm N_x2_b0), (Ne.symm N_x1_b0), (Ne.symm N_y2_a2), (Ne.symm N_x2_a2), (Ne.symm N_x1_a2), (Ne.symm N_x2_y2), (Ne.symm N_x1_y2), (Ne.symm N_x1_x2)]
        have g1 : G.Adj (H.ρ.fvert d₀ 0) (yv H d₀ 0) := adj_spoke 0
        have g2 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
        have g3 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
        have g4 : G.Adj (P0 H d₀ 4) (P2 H d₀ 3) := by
          have h := (adjP2_34 (H := H) (d₀ := d₀))
          rw [hb'] at h
          exact h.symm
        have g5 : G.Adj (P2 H d₀ 3) (yv H d₀ 2) := by
          have h := (adjP2_23 (H := H) (d₀ := d₀))
          rw [P2_2] at h
          exact h.symm
        have g6 : G.Adj (yv H d₀ 2) (H.ρ.fvert d₀ 2) := (adj_spoke 2).symm
        have g7 : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 1) := adj_12.symm
        have g8 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 0) := adj_01.symm
        exact noU7_eight H g1 g2 g3 g4 g5 g6 g7 g8 hnd5
    · -- case (e), `y 3 = b0`
      have hA : yv H d₀ 3 = P0 H d₀ 4 := hPj.symm
      have hyb : P0 H d₀ 4 = P2 H d₀ 5 := hA.symm.trans (P2_5 h2).symm
      have adj_y3_x3 : G.Adj (yv H d₀ 3) (H.ρ.fvert d₀ 3) := (adj_spoke 3).symm
      have adj_y3_a0 : G.Adj (yv H d₀ 3) (P0 H d₀ 3) := by
        have h := (adjP0_34 (H := H) (d₀ := d₀))
        rw [← hA] at h
        exact h.symm
      have adj_y3_y1 : G.Adj (yv H d₀ 3) (yv H d₀ 1) := by
        have h := (adjP0_45 (H := H) (d₀ := d₀))
        rw [P0_5 h0, ← hA] at h
        exact h
      have adj_y3_b2 : G.Adj (yv H d₀ 3) (P2 H d₀ 4) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [P2_5 h2] at h
        exact h.symm
      have hb2a : P2 H d₀ 4 = P0 H d₀ 3 := by
        rcases adj_three H.cubic adj_y3_x3 adj_y3_a0 adj_y3_y1 N_x3_a0 N_x3_y1
          (Ne.symm N_y1_a0) adj_y3_b2 with e | e | e
        · exact (P2_ne_x hP h2 (p := 4) (i := 3) (by norm_num) (by norm_num) (by norm_num) e).elim
        · exact e
        · exact (P2_ne_yv1 hP h2 (p := 4) (by norm_num) e).elim
      have N_a0_a2 : P0 H d₀ 3 ≠ P2 H d₀ 3 := by
        rw [← hb2a]
        exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
      have N_y0_a2 : yv H d₀ 0 ≠ P2 H d₀ 3 := by
        intro e
        exact three_contra hP h0 h2 (u := yv H d₀ 0) (v := P0 H d₀ 3) (w := P0 H d₀ 4)
          (by rw [← P0_2]; exact mem_P0 h0 (by norm_num))
          (by rw [e]; exact mem_P2 h2 (by norm_num))
          (mem_P0 h0 (by norm_num))
          (by rw [← hb2a]; exact mem_P2 h2 (by norm_num))
          (mem_P0 h0 (by norm_num))
          (by rw [hyb]; exact mem_P2 h2 (by norm_num))
          N_y0_a0 N_y0_b0 N_a0_b0
      have k2 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
      have k3 : G.Adj (P0 H d₀ 3) (P2 H d₀ 3) := by
        have h := (adjP2_34 (H := H) (d₀ := d₀))
        rw [hb2a] at h
        exact h.symm
      have k4 : G.Adj (P2 H d₀ 3) (yv H d₀ 2) := by
        have h := (adjP2_23 (H := H) (d₀ := d₀))
        rw [P2_2] at h
        exact h.symm
      have hnd4 : [H.ρ.fvert d₀ 0, yv H d₀ 0, P0 H d₀ 3, P2 H d₀ 3, yv H d₀ 2, H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 3, H.ρ.fvert d₀ 4].Nodup := by
        simp [List.nodup_cons, N_x0_y0, N_x0_a0, N_x0_a2, N_x0_y2, N_x0_x2, N_x0_x3, N_x0_x4, N_y0_a0, N_y0_a2, N_y0_y2, (Ne.symm N_x2_y0), (Ne.symm N_x3_y0), (Ne.symm N_x4_y0), N_a0_a2, (Ne.symm N_y2_a0), (Ne.symm N_x2_a0), (Ne.symm N_x3_a0), (Ne.symm N_x4_a0), (Ne.symm N_y2_a2), (Ne.symm N_x2_a2), (Ne.symm N_x3_a2), (Ne.symm N_x4_a2), (Ne.symm N_x2_y2), (Ne.symm N_x3_y2), (Ne.symm N_x4_y2), N_x2_x3, N_x2_x4, N_x3_x4]
      exact noU7_eight H (adj_spoke 0) k2 k3 k4 (adj_spoke 2).symm adj_23 adj_34 (adj_40 hP)
        hnd4
    · exact (item212 hP 3 1 (by norm_num) (by norm_num) (by norm_num)
        (by rw [← hPj, P0_5 h0])).elim
  · -- case (d): `y 3` is not on `f0`
    have N_y3_a0 : yv H d₀ 3 ≠ P0 H d₀ 3 := fun e => hy3 (by rw [e]; exact mem_P0 h0 (by norm_num))
    have N_y3_b0 : yv H d₀ 3 ≠ P0 H d₀ 4 := fun e => hy3 (by rw [e]; exact mem_P0 h0 (by norm_num))
    have adj_y3_5 : G.Adj (yv H d₀ 3) (H.ρ.fvert d₀ 3) := (adj_spoke 3).symm
    rcases hb2c with hb | hb | hb
    · -- leaf 1: `b2 = y 0`
      have e1 : G.Adj (yv H d₀ 3) (yv H d₀ 0) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [hb, P2_5 h2] at h
        exact h.symm
      have e2 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
      have e3 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
      have e4 : G.Adj (P0 H d₀ 4) (yv H d₀ 1) := by
        have h := (adjP0_45 (H := H) (d₀ := d₀))
        rw [P0_5 h0] at h
        exact h
      have e5 : G.Adj (yv H d₀ 1) (H.ρ.fvert d₀ 1) := (adj_spoke 1).symm
      have e6 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := adj_12
      have e7 : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 3) := adj_23
      have e8 : G.Adj (H.ρ.fvert d₀ 3) (yv H d₀ 3) := adj_spoke 3
      have hnd1 : [yv H d₀ 3, yv H d₀ 0, P0 H d₀ 3, P0 H d₀ 4, yv H d₀ 1, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 3].Nodup := by
        simp [List.nodup_cons, (Ne.symm N_y0_y3), N_y3_a0, N_y3_b0, (Ne.symm N_y1_y3), (Ne.symm N_x1_y3), (Ne.symm N_x2_y3), (Ne.symm N_x3_y3), N_y0_a0, N_y0_b0, N_y0_y1, (Ne.symm N_x1_y0), (Ne.symm N_x2_y0), (Ne.symm N_x3_y0), N_a0_b0, (Ne.symm N_y1_a0), (Ne.symm N_x1_a0), (Ne.symm N_x2_a0), (Ne.symm N_x3_a0), (Ne.symm N_y1_b0), (Ne.symm N_x1_b0), (Ne.symm N_x2_b0), (Ne.symm N_x3_b0), (Ne.symm N_x1_y1), (Ne.symm N_x2_y1), (Ne.symm N_x3_y1), N_x1_x2, N_x1_x3, N_x2_x3]
      exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd1
    · -- leaf 2: `b2 = a0`
      have e1 : G.Adj (yv H d₀ 3) (P0 H d₀ 3) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [hb, P2_5 h2] at h
        exact h.symm
      have e2 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
      have e3 : G.Adj (P0 H d₀ 4) (yv H d₀ 1) := by
        have h := (adjP0_45 (H := H) (d₀ := d₀))
        rw [P0_5 h0] at h
        exact h
      have e4 : G.Adj (yv H d₀ 1) (H.ρ.fvert d₀ 1) := (adj_spoke 1).symm
      have e5 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 0) := adj_01.symm
      have e6 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 4) := (adj_40 hP).symm
      have e7 : G.Adj (H.ρ.fvert d₀ 4) (H.ρ.fvert d₀ 3) := adj_34.symm
      have e8 : G.Adj (H.ρ.fvert d₀ 3) (yv H d₀ 3) := adj_spoke 3
      have hnd2 : [yv H d₀ 3, P0 H d₀ 3, P0 H d₀ 4, yv H d₀ 1, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 4, H.ρ.fvert d₀ 3].Nodup := by
        simp [List.nodup_cons, N_y3_a0, N_y3_b0, (Ne.symm N_y1_y3), (Ne.symm N_x1_y3), (Ne.symm N_x0_y3), (Ne.symm N_x4_y3), (Ne.symm N_x3_y3), N_a0_b0, (Ne.symm N_y1_a0), (Ne.symm N_x1_a0), (Ne.symm N_x0_a0), (Ne.symm N_x4_a0), (Ne.symm N_x3_a0), (Ne.symm N_y1_b0), (Ne.symm N_x1_b0), (Ne.symm N_x0_b0), (Ne.symm N_x4_b0), (Ne.symm N_x3_b0), (Ne.symm N_x1_y1), (Ne.symm N_x0_y1), (Ne.symm N_x4_y1), (Ne.symm N_x3_y1), (Ne.symm N_x0_x1), N_x1_x4, N_x1_x3, N_x0_x4, N_x0_x3, (Ne.symm N_x3_x4)]
      exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd2
    · -- leaf 3: `b2 = b0`
      have e1 : G.Adj (yv H d₀ 3) (P0 H d₀ 4) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [hb, P2_5 h2] at h
        exact h.symm
      have e2 : G.Adj (P0 H d₀ 4) (P0 H d₀ 3) := adjP0_34.symm
      have e3 : G.Adj (P0 H d₀ 3) (yv H d₀ 0) := adjY0A0.symm
      have e4 : G.Adj (yv H d₀ 0) (H.ρ.fvert d₀ 0) := (adj_spoke 0).symm
      have e5 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 1) := adj_01
      have e6 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := adj_12
      have e7 : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 3) := adj_23
      have e8 : G.Adj (H.ρ.fvert d₀ 3) (yv H d₀ 3) := adj_spoke 3
      have hnd3 : [yv H d₀ 3, P0 H d₀ 4, P0 H d₀ 3, yv H d₀ 0, H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 3].Nodup := by
        simp [List.nodup_cons, N_y3_b0, N_y3_a0, (Ne.symm N_y0_y3), (Ne.symm N_x0_y3), (Ne.symm N_x1_y3), (Ne.symm N_x2_y3), (Ne.symm N_x3_y3), (Ne.symm N_a0_b0), (Ne.symm N_y0_b0), (Ne.symm N_x0_b0), (Ne.symm N_x1_b0), (Ne.symm N_x2_b0), (Ne.symm N_x3_b0), (Ne.symm N_y0_a0), (Ne.symm N_x0_a0), (Ne.symm N_x1_a0), (Ne.symm N_x2_a0), (Ne.symm N_x3_a0), (Ne.symm N_x0_y0), (Ne.symm N_x1_y0), (Ne.symm N_x2_y0), (Ne.symm N_x3_y0), N_x0_x1, N_x0_x2, N_x0_x3, N_x1_x2, N_x1_x3, N_x2_x3]
      exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd3

theorem nbr_fdart (i k : ℕ) : H.ρ.nbr (H.ρ.fdart d₀ i) k = H.ρ.nbr d₀ (i + k) := by
  unfold RotationSystem.nbr
  rw [fdart_fdart]

/-- **[HK] item 2.13.** In the setting S2.2A, two `6`-faces `f_i` and `f_(i+2)` (non-consecutive,
with indices mod `5`) are vertex-disjoint. The other non-consecutive pairs are the same pairs in
the other order. -/
theorem item213 (hP : Pent H d₀) (i : ℕ) (hi : H.ρ.faceLen (H.ρ.nbr d₀ i) = 6)
    (hi2 : H.ρ.faceLen (H.ρ.nbr d₀ (i + 2)) = 6) :
    Disjoint (H.ρ.faceVerts (H.ρ.nbr d₀ i)) (H.ρ.faceVerts (H.ρ.nbr d₀ (i + 2))) := by
  have h := item213_base (pent_fdart hP i)
    (by rw [nbr_fdart, Nat.add_zero]; exact hi) (by rw [nbr_fdart]; exact hi2)
  rw [nbr_fdart, nbr_fdart, Nat.add_zero] at h
  exact h

end Item213

end Erdos64.Planar.HK.S2
