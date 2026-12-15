/-
Erdős Problem 64 for cubic planar graphs: item 2.6 of Heckman–Krakovski §2 in the configuration S666
(track H2b1; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, item 2.6): two `g`-faces of lengths `5` to
`7` are disjoint.
-/
module

public import Erdos64.Planar.HK.S2.Item25Rot

/-!
# Item 2.6: two `g`-faces of length `5` to `7` are disjoint

Let `g_0 = gFace H d₀ 0` and `g_1 = gFace H d₀ 1`, of lengths `L0`, `L1` in `5..7`. By item 2.5 (1)
(and its positional form) the labelled vertices of `S` on `g_0` are `W 6, W 3, W 11` at the
positions
`0, 1, 2` of its walk `Dg H d₀ 0`, and those on `g_1` are `W 8, W 4, W 7` at the positions `0, 1, 2`
of `Dg H d₀ 1`. A common vertex gives a common edge `d.edge` with `d` a dart of `g_0` (`d = fdart
(Dg 0) k`) and `d.symm` a dart of `g_1` (`d.symm = fdart (Dg 1) m`). So the positions of the shared
edge are `k, k+1` on `g_0` and `m+1, m` on `g_1` (crosswise), and `3 ≤ k`, `k + 1 < L0`, `3 ≤ m`,
`m + 1 < L1`.

The configuration `(L0, L1, k, m)` has the labels `lA p` (positions of `g_0`) and `lB k m q`
(positions of `g_1`, with the shared positions `m, m+1` carrying the labels `lA (k+1)`, `lA k`).
Its edges are those of `S` and the two cycles; the table `cert26` gives a `U7`-cycle for each of the
36 configurations (`Python`: all 36 have a cycle of length `4`, `8` or `16`), checked by `decide`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The label of the position `p` of `g_0` (`p ≥ 3`: the new labels `p + 9`). -/
def lA (p : ℕ) : ℕ := if p = 0 then 6 else if p = 1 then 3 else if p = 2 then 11 else p + 9

/-- The label of the position `q` of `g_1` in the configuration `(k, m)`: the shared positions
`m, m + 1` carry `k + 10` and `k + 9` (the labels `lA (k+1)` and `lA k`). -/
def lB (k m q : ℕ) : ℕ :=
  if q = 0 then 8 else if q = 1 then 4 else if q = 2 then 7
  else if q = m then k + 10 else if q = m + 1 then k + 9 else q + 20

/-- The edges of the configuration `(L0, L1, k, m)`: those of `S` and the two cycles. -/
def cfg26 (L0 L1 k m : ℕ) : List (ℕ × ℕ) :=
  edgesN ++ (List.range L0).map (fun p => (lA p, lA ((p + 1) % L0))) ++
    (List.range L1).map (fun q => (lB k m q, lB k m ((q + 1) % L1)))

/-- Every label of a witness is a vertex of `S` or a position of one of the two faces. -/
def allU26 (L0 L1 k m : ℕ) (C : List ℕ) : Bool :=
  C.all fun a => decide (a < 12) || (List.range L0).any (fun p => decide (lA p = a)) ||
    (List.range L1).any (fun q => decide (lB k m q = a))

/-- The witnesses `(L0, L1, k, m, C)` of the 36 configurations of item 2.6. -/
def cert26 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (5, 5, 3, 3, [0, 2, 5, 9, 8, 12, 11, 3]),
  (5, 6, 3, 3, [0, 2, 1, 4, 7, 13, 6, 3]),
  (5, 6, 3, 4, [6, 7, 23, 13]),
  (5, 7, 3, 3, [0, 2, 1, 4, 7, 13, 6, 3]),
  (5, 7, 3, 4, [6, 7, 23, 13]),
  (5, 7, 3, 5, [0, 2, 5, 9, 8, 12, 11, 3]),
  (6, 5, 3, 3, [6, 7, 13, 14]),
  (6, 5, 4, 3, [0, 2, 1, 4, 7, 14, 6, 3]),
  (6, 6, 3, 3, [6, 7, 13, 14]),
  (6, 6, 3, 4, [0, 2, 5, 9, 8, 12, 11, 3]),
  (6, 6, 4, 3, [0, 2, 1, 4, 7, 14, 6, 3]),
  (6, 6, 4, 4, [6, 7, 23, 14]),
  (6, 7, 3, 3, [6, 7, 13, 14]),
  (6, 7, 3, 4, [0, 1, 4, 8, 26, 12, 11, 3]),
  (6, 7, 3, 5, [0, 2, 5, 9, 8, 12, 11, 3]),
  (6, 7, 4, 3, [0, 2, 1, 4, 7, 14, 6, 3]),
  (6, 7, 4, 4, [6, 7, 23, 14]),
  (6, 7, 4, 5, [0, 1, 4, 8, 13, 14, 6, 3]),
  (7, 5, 3, 3, [0, 2, 5, 9, 8, 12, 11, 3]),
  (7, 5, 4, 3, [6, 7, 14, 15]),
  (7, 5, 5, 3, [0, 2, 1, 4, 7, 15, 6, 3]),
  (7, 6, 3, 3, [0, 1, 4, 7, 13, 12, 11, 3]),
  (7, 6, 3, 4, [0, 2, 5, 9, 8, 12, 11, 3]),
  (7, 6, 4, 3, [6, 7, 14, 15]),
  (7, 6, 4, 4, [0, 1, 4, 8, 13, 12, 11, 3]),
  (7, 6, 5, 3, [0, 2, 1, 4, 7, 15, 6, 3]),
  (7, 6, 5, 4, [6, 7, 23, 15]),
  (7, 7, 3, 3, [0, 1, 4, 7, 13, 12, 11, 3]),
  (7, 7, 3, 4, [0, 1, 4, 8, 26, 12, 11, 3]),
  (7, 7, 3, 5, [0, 2, 5, 9, 8, 12, 11, 3]),
  (7, 7, 4, 3, [6, 7, 14, 15]),
  (7, 7, 4, 4, [3, 6, 7, 23, 14, 13, 12, 11]),
  (7, 7, 4, 5, [0, 1, 4, 8, 13, 12, 11, 3]),
  (7, 7, 5, 3, [0, 2, 1, 4, 7, 15, 6, 3]),
  (7, 7, 5, 4, [6, 7, 23, 15]),
  (7, 7, 5, 5, [0, 1, 4, 8, 14, 15, 6, 3])
]

set_option maxRecDepth 100000 in
/-- Each row is a cycle of its configuration, of length `4`, `8` or `16`, with allowed labels. -/
theorem cert26_ok : ∀ x ∈ cert26, cycB (cfg26 x.1 x.2.1 x.2.2.1 x.2.2.2.1) x.2.2.2.2 = true ∧
    x.2.2.2.2.length ∈ [4, 8, 16] ∧ allU26 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = true := by
  decide

/-- The coverage check of the configurations of item 2.6. -/
def coverOK26 : Bool :=
  (List.range 8).all fun L0 => (List.range 8).all fun L1 => (List.range 8).all fun k =>
    (List.range 8).all fun m =>
      !(decide (5 ≤ L0) && decide (5 ≤ L1) && decide (3 ≤ k) && decide (k + 1 < L0) &&
        decide (3 ≤ m) && decide (m + 1 < L1)) ||
        cert26.any fun x => x.1 == L0 && x.2.1 == L1 && x.2.2.1 == k && x.2.2.2.1 == m

set_option maxRecDepth 100000 in
theorem coverOK26_true : coverOK26 = true := by
  decide

set_option maxRecDepth 100000 in
/-- Every configuration `(L0, L1, k, m)` of item 2.6 has a row of `cert26`. -/
theorem cert26_cover (L0 L1 k m : ℕ) (h0 : L0 < 8) (h1 : L1 < 8) (hk : k < 8) (hm : m < 8)
    (h5 : 5 ≤ L0) (h5' : 5 ≤ L1) (hk3 : 3 ≤ k) (hkL : k + 1 < L0) (hm3 : 3 ≤ m)
    (hmL : m + 1 < L1) :
    ∃ x ∈ cert26, x.1 = L0 ∧ x.2.1 = L1 ∧ x.2.2.1 = k ∧ x.2.2.2.1 = m := by
  have h := coverOK26_true
  unfold coverOK26 at h
  have hL0 := (List.all_eq_true.1 h) L0 (List.mem_range.2 h0)
  have hL1 := (List.all_eq_true.1 hL0) L1 (List.mem_range.2 h1)
  have hk' := (List.all_eq_true.1 hL1) k (List.mem_range.2 hk)
  have hm' := (List.all_eq_true.1 hk') m (List.mem_range.2 hm)
  have hc : (decide (5 ≤ L0) && decide (5 ≤ L1) && decide (3 ≤ k) && decide (k + 1 < L0) &&
      decide (3 ≤ m) && decide (m + 1 < L1)) = true := by
    simp [h5, h5', hk3, hkL, hm3, hmL]
  rw [hc] at hm'
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm'
  obtain ⟨x, hx, hxa⟩ := hm'
  exact ⟨x, hx, by tauto⟩

/-- The labels of a witness of `allU26` are of the three kinds. -/
theorem allU26_spec {L0 L1 k m : ℕ} {C : List ℕ} (h : allU26 L0 L1 k m C = true) :
    ∀ a ∈ C, a < 12 ∨ (∃ p < L0, lA p = a) ∨ (∃ q < L1, lB k m q = a) := by
  intro a ha
  unfold allU26 at h
  rw [List.all_eq_true] at h
  have h' := h a ha
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h'
  rcases h' with (h1 | ⟨p, hp, hpa⟩) | ⟨q, hq, hqa⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨p, hp, hpa⟩)
  · exact Or.inr (Or.inr ⟨q, hq, hqa⟩)

/-! ### The labelling and the walks of `g_0`, `g_1` -/

theorem lA_ge {p : ℕ} (h : 3 ≤ p) : lA p = p + 9 := by
  unfold lA
  simp only [show p ≠ 0 by omega, show p ≠ 1 by omega, show p ≠ 2 by omega, ↓reduceIte]

theorem lB_low {k m : ℕ} {q : ℕ} (hq : 3 ≤ q) (hqm : q ≠ m) (hqm' : q ≠ m + 1) :
    lB k m q = q + 20 := by
  unfold lB
  simp only [show q ≠ 0 by omega, show q ≠ 1 by omega, show q ≠ 2 by omega, hqm, hqm',
    ↓reduceIte]

/-- The vertex of a label of the configuration of item 2.6. -/
def phi26 (H : HK.HKData G) (d₀ : G.Dart) (l : ℕ) : V :=
  if l < 12 then W H d₀ (fl l) else if l < 20 then H.ρ.fvert (Dg H d₀ 0) (l - 9)
  else H.ρ.fvert (Dg H d₀ 1) (l - 20)

theorem phi26_lt {H : HK.HKData G} {d₀ : G.Dart} {l : ℕ} (h : l < 12) :
    phi26 H d₀ l = W H d₀ (fl l) := by
  unfold phi26
  simp only [h, ↓reduceIte]

theorem phi26_mid {H : HK.HKData G} {d₀ : G.Dart} {l : ℕ} (h1 : 12 ≤ l) (h2 : l < 20) :
    phi26 H d₀ l = H.ρ.fvert (Dg H d₀ 0) (l - 9) := by
  unfold phi26
  simp only [show ¬ l < 12 by omega, h2, ↓reduceIte]

theorem phi26_hi {H : HK.HKData G} {d₀ : G.Dart} {l : ℕ} (h : 20 ≤ l) :
    phi26 H d₀ l = H.ρ.fvert (Dg H d₀ 1) (l - 20) := by
  unfold phi26
  simp only [show ¬ l < 12 by omega, show ¬ l < 20 by omega, ↓reduceIte]

theorem walk0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    H.ρ.fvert (Dg H d₀ 0) 0 = W H d₀ 6 ∧ H.ρ.fvert (Dg H d₀ 0) 1 = W H d₀ 3 ∧
      H.ρ.fvert (Dg H d₀ 0) 2 = W H d₀ 11 := by
  refine ⟨fvert_Dg_zero H d₀ 0, ?_, ?_⟩
  · rw [fvert_Dg_one, fvert_ed_two]
    rfl
  · rw [fvert_Dg_two hS 0 hS.len6₂]
    rfl

theorem walk1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    H.ρ.fvert (Dg H d₀ 1) 0 = W H d₀ 8 ∧ H.ρ.fvert (Dg H d₀ 1) 1 = W H d₀ 4 ∧
      H.ρ.fvert (Dg H d₀ 1) 2 = W H d₀ 7 := by
  have e : ed H d₀ (1 + 2) = ed H d₀ 0 := ed_add_three hS 0
  have hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ (1 + 2))) = 6 := by
    rw [e]
    exact hS.len6₀
  refine ⟨fvert_Dg_zero H d₀ 1, ?_, ?_⟩
  · rw [fvert_Dg_one, fvert_ed_two]
    rfl
  · rw [fvert_Dg_two hS 1 hlen, e]
    rfl

theorem phi26_lA {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {p : ℕ} (hp : p < 11) :
    phi26 H d₀ (lA p) = H.ρ.fvert (Dg H d₀ 0) p := by
  obtain ⟨w0, w1, w2⟩ := walk0 hS
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ 3 ≤ p by omega) with rfl | rfl | rfl | h3
  · rw [show lA 0 = 6 from rfl, phi26_lt (by norm_num)]
    exact w0.symm
  · rw [show lA 1 = 3 from rfl, phi26_lt (by norm_num)]
    exact w1.symm
  · rw [show lA 2 = 11 from rfl, phi26_lt (by norm_num)]
    exact w2.symm
  · rw [lA_ge h3, phi26_mid (by omega) (by omega), Nat.add_sub_cancel]

theorem lB_m {k m : ℕ} (hm3 : 3 ≤ m) : lB k m m = k + 10 := by
  unfold lB
  simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, ↓reduceIte]

theorem lB_m1 {k m : ℕ} (hm3 : 3 ≤ m) : lB k m (m + 1) = k + 9 := by
  unfold lB
  simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, show m + 1 ≠ 2 by omega,
    show m + 1 ≠ m by omega, ↓reduceIte]

theorem phi26_lB {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {k m q : ℕ} (hk3 : 3 ≤ k)
    (hk : k < 7) (hm3 : 3 ≤ m) (hq : q < 11)
    (hsh1 : H.ρ.fvert (Dg H d₀ 1) m = H.ρ.fvert (Dg H d₀ 0) (k + 1))
    (hsh2 : H.ρ.fvert (Dg H d₀ 1) (m + 1) = H.ρ.fvert (Dg H d₀ 0) k) :
    phi26 H d₀ (lB k m q) = H.ρ.fvert (Dg H d₀ 1) q := by
  obtain ⟨v0, v1, v2⟩ := walk1 hS
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = m ∨ q = m + 1 ∨
      (3 ≤ q ∧ q ≠ m ∧ q ≠ m + 1) by omega) with h | h | h | h | h | ⟨h3, hqm, hqm'⟩
  · rw [h, show lB k m 0 = 8 from rfl, phi26_lt (by norm_num)]
    exact v0.symm
  · rw [h, show lB k m 1 = 4 from rfl, phi26_lt (by norm_num)]
    exact v1.symm
  · rw [h, show lB k m 2 = 7 from rfl, phi26_lt (by norm_num)]
    exact v2.symm
  · rw [h, lB_m hm3, phi26_mid (by omega) (by omega)]
    rw [show k + 10 - 9 = k + 1 from by omega]
    exact hsh1.symm
  · rw [h, lB_m1 hm3, phi26_mid (by omega) (by omega)]
    rw [show k + 9 - 9 = k from by omega]
    exact hsh2.symm
  · rw [lB_low h3 hqm hqm', phi26_hi (by omega), show q + 20 - 20 = q from by omega]

theorem phi26_hi' {H : HK.HKData G} {d₀ : G.Dart} {q : ℕ} :
    phi26 H d₀ (q + 20) = H.ρ.fvert (Dg H d₀ 1) q := by
  rw [phi26_hi (by omega), show q + 20 - 20 = q from by omega]

/-- The cyclic consecutive vertices of a face are adjacent. -/
theorem adj_cyc {H : HK.HKData G} (D : G.Dart) {p : ℕ} (hp : p < H.ρ.faceLen (H.ρ.face D)) :
    G.Adj (H.ρ.fvert D p) (H.ρ.fvert D ((p + 1) % H.ρ.faceLen (H.ρ.face D))) := by
  by_cases hpl : p + 1 < H.ρ.faceLen (H.ρ.face D)
  · rw [Nat.mod_eq_of_lt hpl]
    exact H.ρ.adj_fvert_succ D p
  · have hpL : p + 1 = H.ρ.faceLen (H.ρ.face D) := by omega
    have h := H.ρ.adj_fvert_succ D p
    rw [hpL, H.ρ.fvert_faceLen] at h
    rw [hpL, Nat.mod_self]
    exact h

/-- A label `a ≥ 12` of the configuration is a position of `g_0` (at `p ≥ 3`), or a position
`q ≥ 3` of `g_1` other than `m, m + 1`. -/
theorem big_cases {L0 L1 k m a : ℕ} (hk3 : 3 ≤ k) (hkL : k + 1 < L0) (hm3 : 3 ≤ m)
    (ha : 12 ≤ a) (hU : (∃ p < L0, lA p = a) ∨ (∃ q < L1, lB k m q = a)) :
    (∃ p < L0, 3 ≤ p ∧ lA p = a) ∨ (∃ q < L1, 3 ≤ q ∧ q ≠ m ∧ q ≠ m + 1 ∧ q + 20 = a) := by
  rcases hU with ⟨p, hp, hpa⟩ | ⟨q, hq, hqa⟩
  · left
    refine ⟨p, hp, ?_, hpa⟩
    by_contra hcon
    have hp2 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    have hlt : lA p < 12 := by
      rcases hp2 with rfl | rfl | rfl <;> decide
    omega
  · rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = m ∨ q = m + 1 ∨
        (3 ≤ q ∧ q ≠ m ∧ q ≠ m + 1) by omega) with h | h | h | h | h | ⟨h3, hqm, hqm'⟩
    · exfalso
      rw [h, show lB k m 0 = 8 from rfl] at hqa
      omega
    · exfalso
      rw [h, show lB k m 1 = 4 from rfl] at hqa
      omega
    · exfalso
      rw [h, show lB k m 2 = 7 from rfl] at hqa
      omega
    · left
      refine ⟨k + 1, hkL, by omega, ?_⟩
      rw [lA_ge (by omega), ← hqa, h, lB_m hm3]
    · left
      refine ⟨k, by omega, by omega, ?_⟩
      rw [lA_ge (by omega), ← hqa, h, lB_m1 hm3]
    · right
      refine ⟨q, hq, h3, hqm, hqm', ?_⟩
      rw [← hqa, lB_low h3 hqm hqm']

theorem injW0 {H : HK.HKData G} {d₀ : G.Dart} {L0 : ℕ}
    (hLL0 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 0)) = L0) {p q : ℕ} (hp : p < L0) (hq : q < L0)
    (h : H.ρ.fvert (Dg H d₀ 0) p = H.ρ.fvert (Dg H d₀ 0) q) : p = q :=
  H.ρ.fvert_injOn (Dg H d₀ 0) (H.faceCycle _) (by rw [hLL0]; exact hp)
    (by rw [hLL0]; exact hq) h

theorem injW1 {H : HK.HKData G} {d₀ : G.Dart} {L1 : ℕ}
    (hLL1 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 1)) = L1) {p q : ℕ} (hp : p < L1) (hq : q < L1)
    (h : H.ρ.fvert (Dg H d₀ 1) p = H.ρ.fvert (Dg H d₀ 1) q) : p = q :=
  H.ρ.fvert_injOn (Dg H d₀ 1) (H.faceCycle _) (by rw [hLL1]; exact hp)
    (by rw [hLL1]; exact hq) h

/-- A label `a < 12` and a label `b ≥ 12` of the other kinds cannot have the same vertex. -/
theorem small_big26 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hL0 : H.ρ.faceLen (gFace H d₀ 0) ≤ 18) (hL1 : H.ρ.faceLen (gFace H d₀ 1) ≤ 18)
    {L0 L1 k m a b : ℕ} (hLL0 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 0)) = L0)
    (hLL1 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 1)) = L1)
    (hk3 : 3 ≤ k) (hk7 : k < 7) (hkL : k + 1 < L0) (hm3 : 3 ≤ m) (hmL : m + 1 < L1)
    (hL0' : L0 ≤ 7) (hL1' : L1 ≤ 7)
    (_hsh1 : H.ρ.fvert (Dg H d₀ 1) m = H.ρ.fvert (Dg H d₀ 0) (k + 1))
    (_hsh2 : H.ρ.fvert (Dg H d₀ 1) (m + 1) = H.ρ.fvert (Dg H d₀ 0) k)
    (ha : a < 12) (_hb : 12 ≤ b)
    (hbU : (∃ p < L0, 3 ≤ p ∧ lA p = b) ∨
      (∃ q < L1, 3 ≤ q ∧ q ≠ m ∧ q ≠ m + 1 ∧ q + 20 = b))
    (hab : phi26 H d₀ a = phi26 H d₀ b) : False := by
  obtain ⟨w0, w1, w2⟩ := walk0 hS
  obtain ⟨v0, v1, v2⟩ := walk1 hS
  rcases hbU with ⟨p, hp, hp3, hpb⟩ | ⟨q, hq, hq3, hqm, hqm', hqb⟩
  · rw [← hpb, phi26_lA hS (by omega), phi26_lt ha] at hab
    have hmem : W H d₀ (fl a) ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
      rw [hab]
      exact fvert_mem_face_of_eq H (D := Dg H d₀ 0) rfl (by rw [hLL0]; exact hp)
    rcases item25_one hS hL0 (fl a) hmem with h | h | h
    · rw [h, ← w1] at hab
      have := injW0 hLL0 (by omega) hp hab
      omega
    · rw [h, ← w0] at hab
      have := injW0 hLL0 (by omega) hp hab
      omega
    · rw [h, ← w2] at hab
      have := injW0 hLL0 (by omega) hp hab
      omega
  · rw [← hqb, phi26_hi', phi26_lt ha] at hab
    have hmem : W H d₀ (fl a) ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
      rw [hab]
      exact fvert_mem_face_of_eq H (D := Dg H d₀ 1) rfl (by rw [hLL1]; exact hq)
    rcases item25_one_1 hS hL1 (fl a) hmem with h | h | h
    · rw [h, ← v1] at hab
      have := injW1 hLL1 (by omega) hq hab
      omega
    · rw [h, ← v0] at hab
      have := injW1 hLL1 (by omega) hq hab
      omega
    · rw [h, ← v2] at hab
      have := injW1 hLL1 (by omega) hq hab
      omega

/-- The mixed case: the common vertex `fvert D0 p = fvert D1 q` of the two faces is an end of the
shared edge, so `q ∈ {m, m+1}`. -/
theorem mixed26 {H : HK.HKData G} {d₀ : G.Dart} {L0 L1 k m p q : ℕ}
    (hLL0 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 0)) = L0)
    (hLL1 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 1)) = L1)
    (_hkL : k + 1 < L0) (hmL : m + 1 < L1)
    (hsh1 : H.ρ.fvert (Dg H d₀ 1) m = H.ρ.fvert (Dg H d₀ 0) (k + 1))
    (hsh2 : H.ρ.fvert (Dg H d₀ 1) (m + 1) = H.ρ.fvert (Dg H d₀ 0) k)
    (hcom : ∀ x, x ∈ H.ρ.faceVerts (gFace H d₀ 0) → x ∈ H.ρ.faceVerts (gFace H d₀ 1) →
      x = H.ρ.fvert (Dg H d₀ 0) k ∨ x = H.ρ.fvert (Dg H d₀ 0) (k + 1))
    (hp : p < L0) (hq : q < L1) (hqm : q ≠ m) (hqm' : q ≠ m + 1)
    (hab : H.ρ.fvert (Dg H d₀ 0) p = H.ρ.fvert (Dg H d₀ 1) q) : False := by
  have hx0 : H.ρ.fvert (Dg H d₀ 0) p ∈ H.ρ.faceVerts (gFace H d₀ 0) :=
    fvert_mem_face_of_eq H (D := Dg H d₀ 0) rfl (by rw [hLL0]; exact hp)
  have hx1 : H.ρ.fvert (Dg H d₀ 0) p ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
    rw [hab]
    exact fvert_mem_face_of_eq H (D := Dg H d₀ 1) rfl (by rw [hLL1]; exact hq)
  rcases hcom _ hx0 hx1 with h | h
  · have h2 : H.ρ.fvert (Dg H d₀ 1) q = H.ρ.fvert (Dg H d₀ 1) (m + 1) :=
      hab.symm.trans (h.trans hsh2.symm)
    exact hqm' (injW1 hLL1 hq (by omega) h2)
  · have h2 : H.ρ.fvert (Dg H d₀ 1) q = H.ρ.fvert (Dg H d₀ 1) m :=
      hab.symm.trans (h.trans hsh1.symm)
    exact hqm (injW1 hLL1 hq (by omega) h2)

/-- **Injectivity** of the labelling of the configuration of item 2.6 on its labels. -/
theorem inj26 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hL0 : H.ρ.faceLen (gFace H d₀ 0) ≤ 18) (hL1 : H.ρ.faceLen (gFace H d₀ 1) ≤ 18)
    {L0 L1 k m : ℕ} (hLL0 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 0)) = L0)
    (hLL1 : H.ρ.faceLen (H.ρ.face (Dg H d₀ 1)) = L1)
    (hk3 : 3 ≤ k) (hk7 : k < 7) (hkL : k + 1 < L0) (hm3 : 3 ≤ m) (hmL : m + 1 < L1)
    (hL0' : L0 ≤ 7) (hL1' : L1 ≤ 7)
    (hsh1 : H.ρ.fvert (Dg H d₀ 1) m = H.ρ.fvert (Dg H d₀ 0) (k + 1))
    (hsh2 : H.ρ.fvert (Dg H d₀ 1) (m + 1) = H.ρ.fvert (Dg H d₀ 0) k)
    (hcom : ∀ x, x ∈ H.ρ.faceVerts (gFace H d₀ 0) → x ∈ H.ρ.faceVerts (gFace H d₀ 1) →
      x = H.ρ.fvert (Dg H d₀ 0) k ∨ x = H.ρ.fvert (Dg H d₀ 0) (k + 1))
    (a b : ℕ) (ha : a < 12 ∨ (∃ p < L0, lA p = a) ∨ (∃ q < L1, lB k m q = a))
    (hb : b < 12 ∨ (∃ p < L0, lA p = b) ∨ (∃ q < L1, lB k m q = b))
    (hab : phi26 H d₀ a = phi26 H d₀ b) : a = b := by
  by_cases ha12 : a < 12
  · by_cases hb12 : b < 12
    · rw [phi26_lt ha12, phi26_lt hb12] at hab
      exact fl_inj ha12 hb12 (W_injective hS hab)
    · have hbU : (∃ p < L0, lA p = b) ∨ (∃ q < L1, lB k m q = b) := by
        rcases hb with h | h | h
        · exact absurd h hb12
        · exact Or.inl h
        · exact Or.inr h
      exact (small_big26 hS hL0 hL1 hLL0 hLL1 hk3 hk7 hkL hm3 hmL hL0' hL1' hsh1 hsh2 ha12
        (by omega) (big_cases hk3 hkL hm3 (by omega) hbU) hab).elim
  · have haU : (∃ p < L0, lA p = a) ∨ (∃ q < L1, lB k m q = a) := by
      rcases ha with h | h | h
      · exact absurd h ha12
      · exact Or.inl h
      · exact Or.inr h
    have haC := big_cases hk3 hkL hm3 (by omega) haU
    by_cases hb12 : b < 12
    · exact (small_big26 hS hL0 hL1 hLL0 hLL1 hk3 hk7 hkL hm3 hmL hL0' hL1' hsh1 hsh2 hb12
        (by omega) haC hab.symm).elim
    · have hbU : (∃ p < L0, lA p = b) ∨ (∃ q < L1, lB k m q = b) := by
        rcases hb with h | h | h
        · exact absurd h hb12
        · exact Or.inl h
        · exact Or.inr h
      have hbC := big_cases hk3 hkL hm3 (by omega) hbU
      rcases haC with ⟨p, hp, hp3, hpa⟩ | ⟨q, hq, hq3, hqm, hqm', hqa⟩ <;>
        rcases hbC with ⟨p', hp', hp3', hpb⟩ | ⟨q', hq', hq3', hqm2, hqm2', hqb⟩
      · -- both on `g_0`
        rw [← hpa, ← hpb, phi26_lA hS (by omega), phi26_lA hS (by omega)] at hab
        have := injW0 hLL0 hp hp' hab
        rw [← hpa, ← hpb, this]
      · -- `a` on `g_0`, `b` on `g_1`
        rw [← hpa, ← hqb, phi26_lA hS (by omega), phi26_hi'] at hab
        exact (mixed26 hLL0 hLL1 hkL hmL hsh1 hsh2 hcom hp hq' hqm2 hqm2' hab).elim
      · -- `a` on `g_1`, `b` on `g_0`
        rw [← hqa, ← hpb, phi26_hi', phi26_lA hS (by omega)] at hab
        exact (mixed26 hLL0 hLL1 hkL hmL hsh1 hsh2 hcom hp' hq hqm hqm' hab.symm).elim
      · -- both on `g_1`
        rw [← hqa, ← hqb, phi26_hi', phi26_hi'] at hab
        have := injW1 hLL1 hq hq' hab
        rw [← hqa, ← hqb, this]

/-- **Item 2.6 of Heckman–Krakovski** (indices `0` and `1`): the faces `g_0` and `g_1` of lengths
`5` to `7` are disjoint. -/
theorem item26 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hL0 : 5 ≤ H.ρ.faceLen (gFace H d₀ 0) ∧ H.ρ.faceLen (gFace H d₀ 0) ≤ 7)
    (hL1 : 5 ≤ H.ρ.faceLen (gFace H d₀ 1) ∧ H.ρ.faceLen (gFace H d₀ 1) ≤ 7) :
    Disjoint (H.ρ.faceVerts (gFace H d₀ 0)) (H.ρ.faceVerts (gFace H d₀ 1)) := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  have hne : gFace H d₀ 0 ≠ gFace H d₀ 1 := g0_ne_g1 hS
  have hn0 : H.Normal (gFace H d₀ 0) := H.normal_of_faceLen_le (by omega)
  obtain ⟨e, he0, he1, -⟩ := H.ρ.exists_common_edge H.cubic hne hv0 hv1
  obtain ⟨d, hde, hf0, hf1⟩ := H.ρ.exists_dart_of_common_edge hne he0 he1
  obtain ⟨L0, hLL0⟩ : ∃ L, H.ρ.faceLen (H.ρ.face (Dg H d₀ 0)) = L := ⟨_, rfl⟩
  obtain ⟨L1, hLL1⟩ : ∃ L, H.ρ.faceLen (H.ρ.face (Dg H d₀ 1)) = L := ⟨_, rfl⟩
  have hL0e : L0 = H.ρ.faceLen (gFace H d₀ 0) := hLL0.symm
  have hL1e : L1 = H.ρ.faceLen (gFace H d₀ 1) := hLL1.symm
  obtain ⟨k, hkL', hk⟩ := H.ρ.exists_fdart_eq (Dg H d₀ 0) hf0.symm
  obtain ⟨m, hmL', hm⟩ := H.ρ.exists_fdart_eq (Dg H d₀ 1) hf1.symm
  rw [hLL0] at hkL'
  rw [hLL1] at hmL'
  -- the ends of the shared edge
  have hfst0 : H.ρ.fvert (Dg H d₀ 0) k = d.fst := by
    unfold RotationSystem.fvert
    rw [hk]
  have hsnd0 : H.ρ.fvert (Dg H d₀ 0) (k + 1) = d.snd := by
    rw [← H.ρ.snd_fdart, hk]
  have hfst1 : H.ρ.fvert (Dg H d₀ 1) m = d.snd := by
    unfold RotationSystem.fvert
    rw [hm]
    rfl
  have hsnd1 : H.ρ.fvert (Dg H d₀ 1) (m + 1) = d.fst := by
    rw [← H.ρ.snd_fdart, hm]
    rfl
  have hsh1 : H.ρ.fvert (Dg H d₀ 1) m = H.ρ.fvert (Dg H d₀ 0) (k + 1) :=
    hfst1.trans hsnd0.symm
  have hsh2 : H.ρ.fvert (Dg H d₀ 1) (m + 1) = H.ρ.fvert (Dg H d₀ 0) k :=
    hsnd1.trans hfst0.symm
  have hdf0 : d.fst ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
    rw [hf0]
    exact H.ρ.fst_mem_faceVerts d
  have hdf1 : d.fst ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
    rw [hf1]
    exact H.ρ.snd_mem_faceVerts d.symm
  have hds0 : d.snd ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
    rw [hf0]
    exact H.ρ.snd_mem_faceVerts d
  have hds1 : d.snd ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
    rw [hf1]
    exact H.ρ.fst_mem_faceVerts d.symm
  -- the common vertices are the ends of the shared edge
  have hcom : ∀ x, x ∈ H.ρ.faceVerts (gFace H d₀ 0) → x ∈ H.ρ.faceVerts (gFace H d₀ 1) →
      x = H.ρ.fvert (Dg H d₀ 0) k ∨ x = H.ρ.fvert (Dg H d₀ 0) (k + 1) := by
    intro x hx0 hx1
    have hxe := H.common_vertex_mem_edge hne (Or.inl hn0) he0 he1 hx0 hx1
    rw [← hde] at hxe
    rcases (RotationSystem.mem_edge_iff d x).1 hxe with h | h
    · left
      rw [hfst0, h]
    · right
      rw [hsnd0, h]
  -- the positions of the shared edge
  obtain ⟨w0, w1, w2⟩ := walk0 hS
  obtain ⟨v0, v1, v2⟩ := walk1 hS
  have hk3 : 3 ≤ k := by
    by_contra hcon
    have hk2 : k ≤ 2 := by omega
    interval_cases k
    · have hW : W H d₀ 6 ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
        rw [← w0, hfst0]
        exact hdf1
      rcases item25_one_1 hS (by omega) 6 hW with h | h | h <;> exact absurd h (by decide)
    · have hW : W H d₀ 3 ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
        rw [← w1, hfst0]
        exact hdf1
      rcases item25_one_1 hS (by omega) 3 hW with h | h | h <;> exact absurd h (by decide)
    · have hW : W H d₀ 11 ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
        rw [← w2, hfst0]
        exact hdf1
      rcases item25_one_1 hS (by omega) 11 hW with h | h | h <;> exact absurd h (by decide)
  have hkL : k + 1 < L0 := by
    by_contra hcon
    have hkL2 : k + 1 = L0 := by omega
    have h0' : H.ρ.fvert (Dg H d₀ 0) 0 = d.snd := by
      rw [← hsnd0, hkL2, ← hLL0, H.ρ.fvert_faceLen]
    have hW : W H d₀ 6 ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
      rw [← w0, h0']
      exact hds1
    rcases item25_one_1 hS (by omega) 6 hW with h | h | h <;> exact absurd h (by decide)
  have hm3 : 3 ≤ m := by
    by_contra hcon
    have hm2 : m ≤ 2 := by omega
    interval_cases m
    · have hW : W H d₀ 8 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
        rw [← v0, hfst1]
        exact hds0
      rcases item25_one hS (by omega) 8 hW with h | h | h <;> exact absurd h (by decide)
    · have hW : W H d₀ 4 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
        rw [← v1, hfst1]
        exact hds0
      rcases item25_one hS (by omega) 4 hW with h | h | h <;> exact absurd h (by decide)
    · have hW : W H d₀ 7 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
        rw [← v2, hfst1]
        exact hds0
      rcases item25_one hS (by omega) 7 hW with h | h | h <;> exact absurd h (by decide)
  have hmL : m + 1 < L1 := by
    by_contra hcon
    have hmL2 : m + 1 = L1 := by omega
    have h0' : H.ρ.fvert (Dg H d₀ 1) 0 = d.fst := by
      rw [← hsnd1, hmL2, ← hLL1, H.ρ.fvert_faceLen]
    have hW : W H d₀ 8 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
      rw [← v0, h0']
      exact hdf0
    rcases item25_one hS (by omega) 8 hW with h | h | h <;> exact absurd h (by decide)
  -- the certificate of the configuration `(L0, L1, k, m)`
  have hL0le : L0 ≤ 7 := by omega
  have hL1le : L1 ≤ 7 := by omega
  have hk7 : k < 7 := by omega
  obtain ⟨x, hx, hxL0, hxL1, hxk, hxm⟩ :=
    cert26_cover L0 L1 k m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hk3 hkL hm3 hmL
  obtain ⟨hC, hlen, hU⟩ := cert26_ok x hx
  rw [hxL0, hxL1, hxk, hxm] at hC hU
  have hU7 : ∀ n ∈ [4, 8, 16], n ∈ HK.U7 := by decide
  have hE : ∀ e ∈ cfg26 L0 L1 k m, G.Adj (phi26 H d₀ e.1) (phi26 H d₀ e.2) := by
    intro e he
    unfold cfg26 at he
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · rw [phi26_lt (edgesN_lt e he).1, phi26_lt (edgesN_lt e he).2]
        exact edgesN_W hS e he
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
        have hpL : p < L0 := List.mem_range.1 hp
        have hA : (p + 1) % L0 < L0 := Nat.mod_lt _ (by omega)
        have e1 : phi26 H d₀ (lA p) = H.ρ.fvert (Dg H d₀ 0) p := phi26_lA hS (by omega)
        have e2 : phi26 H d₀ (lA ((p + 1) % L0)) = H.ρ.fvert (Dg H d₀ 0) ((p + 1) % L0) :=
          phi26_lA hS (by omega)
        change G.Adj (phi26 H d₀ (lA p)) (phi26 H d₀ (lA ((p + 1) % L0)))
        rw [e1, e2]
        have h := adj_cyc (H := H) (Dg H d₀ 0) (p := p) (by rw [hLL0]; exact hpL)
        rw [hLL0] at h
        exact h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      have hqL : q < L1 := List.mem_range.1 hq
      have e1 : phi26 H d₀ (lB k m q) = H.ρ.fvert (Dg H d₀ 1) q :=
        phi26_lB hS hk3 hk7 hm3 (by omega) hsh1 hsh2
      have e2 : phi26 H d₀ (lB k m ((q + 1) % L1)) = H.ρ.fvert (Dg H d₀ 1) ((q + 1) % L1) :=
        phi26_lB hS hk3 hk7 hm3 (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)) hsh1 hsh2
      change G.Adj (phi26 H d₀ (lB k m q)) (phi26 H d₀ (lB k m ((q + 1) % L1)))
      rw [e1, e2]
      have h := adj_cyc (H := H) (Dg H d₀ 1) (p := q) (by rw [hLL1]; exact hqL)
      rw [hLL1] at h
      exact h
  have hinj : ∀ a ∈ x.2.2.2.2, ∀ b ∈ x.2.2.2.2, phi26 H d₀ a = phi26 H d₀ b → a = b := by
    intro a ha b hb hab
    exact inj26 hS (by omega) (by omega) hLL0 hLL1 hk3 (by omega) hkL hm3 hmL hL0le hL1le
      hsh1 hsh2 hcom a b (allU26_spec hU a ha) (allU26_spec hU b hb) hab
  exact contra_of_cycB H (phi26 H d₀) (cfg26 L0 L1 k m) x.2.2.2.2 hE hinj hC (hU7 _ hlen)

/-- **Item 2.6 for the pair `(1, 2)`**, by rotation: `item26` for the dart `fdart d₀ 1`. -/
theorem item26_12 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (h1 : 5 ≤ H.ρ.faceLen (gFace H d₀ 1) ∧ H.ρ.faceLen (gFace H d₀ 1) ≤ 7)
    (h2 : 5 ≤ H.ρ.faceLen (gFace H d₀ 2) ∧ H.ρ.faceLen (gFace H d₀ 2) ≤ 7) :
    Disjoint (H.ρ.faceVerts (gFace H d₀ 1)) (H.ρ.faceVerts (gFace H d₀ 2)) :=
  item26 (conf_fdart_one hS) h1 h2

/-- **Item 2.6 for the pair `(2, 0)`**, by rotation: `item26` for the dart `fdart d₀ 2`, using the
periodicity `g_3 = g_0`. -/
theorem item26_20 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (h2 : 5 ≤ H.ρ.faceLen (gFace H d₀ 2) ∧ H.ρ.faceLen (gFace H d₀ 2) ≤ 7)
    (h0 : 5 ≤ H.ρ.faceLen (gFace H d₀ 0) ∧ H.ρ.faceLen (gFace H d₀ 0) ≤ 7) :
    Disjoint (H.ρ.faceVerts (gFace H d₀ 2)) (H.ρ.faceVerts (gFace H d₀ 0)) := by
  have hS2 : Conf H (H.ρ.fdart d₀ 2) := conf_fdart_one (conf_fdart_one hS)
  have hg : gFace H (H.ρ.fdart d₀ 2) 1 = gFace H d₀ 0 := gFace_add_three hS 0
  have hd := item26 hS2 h2 (by rw [hg]; exact h0)
  rw [hg] at hd
  exact hd

end Erdos64.Planar.HK.S2
