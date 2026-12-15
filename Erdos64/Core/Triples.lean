/-
Erdős Problem 64, chord-diagram core: a diagram with no claw is a cycle of triangles.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Rot

/-!
# A diagram with no claw

Source: `CORE_2026-11-12.md`, §1.1.

Let a diagram have a chord at each position (a Hamiltonian cubic graph) and no claw. Then each
position is in a triangle. If the diagram has no cycle of length `4`, then the triangles are
disjoint, and the Hamiltonian cycle goes through the three vertices of each triangle one after the
other. After a rotation, the triangles are the triples `3 j, 3 j + 1, 3 j + 2`.

* `Erdos64.ClawFree V σ`: the diagram has no claw.
* `Erdos64.IsTriples V σ`: the triples `3 j, 3 j + 1, 3 j + 2` are triangles.
* `Erdos64.isCyc_of_rot`: a cycle of a rotation of a diagram gives a cycle of the diagram.
* `Erdos64.isTriples_rot_or_four_cycle`: a diagram with no claw has a cycle of length `4`, or one
  of its rotations satisfies `IsTriples`.
-/

@[expose] public section

namespace Erdos64

/-- The diagram has no claw: if `x`, `y`, `z` are three different neighbours of `i`, then two of
them are adjacent. -/
def ClawFree (V : Nat) (σ : Nat → Nat) : Prop :=
  ∀ i x y z, DAdj V σ i x → DAdj V σ i y → DAdj V σ i z → x ≠ y → x ≠ z → y ≠ z →
    DAdj V σ x y ∨ DAdj V σ x z ∨ DAdj V σ y z

/-- The positions `3 j, 3 j + 1, 3 j + 2` are a triangle for each `j`: the chord at `3 j` goes to
`3 j + 2`. -/
def IsTriples (V : Nat) (σ : Nat → Nat) : Prop := ∀ j, 3 * j < V → σ (3 * j) = 3 * j + 2

namespace Triples

open Rot

/-- A pair of positions at distance one on the cycle is an adjacency. -/
theorem dadj_of_rim {V : Nat} {τ : Nat → Nat} {a b : Nat} (ha : a < V) (hb : b < V)
    (h : b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = V) ∨ (b = 0 ∧ a + 1 = V)) :
    DAdj V τ a b := by
  refine ⟨ha, hb, ?_⟩
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- A chord is an adjacency. -/
theorem dadj_of_chord {V : Nat} {τ : Nat → Nat} {a b : Nat} (ha : a < V) (hb : b < V)
    (h : τ a = b) (hne : a ≠ b) : DAdj V τ a b :=
  ⟨ha, hb, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hne⟩)))⟩

/-- An adjacency is a pair at distance one on the cycle, or a chord. -/
theorem rim_or_chord {V : Nat} {τ : Nat → Nat} {a b : Nat} (h : DAdj V τ a b) :
    (b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = V) ∨ (b = 0 ∧ a + 1 = V)) ∨
      (τ a = b ∧ a ≠ b) := by
  obtain ⟨_, _, hr⟩ := h
  rcases hr with h1 | h1 | h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (Or.inl h1))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h1)))
  · exact Or.inr h1

/-- The two ends of an adjacency are positions. -/
theorem dadj_bounds {V : Nat} {τ : Nat → Nat} {a b : Nat} (h : DAdj V τ a b) :
    a < V ∧ b < V := by
  obtain ⟨ha, hb, -⟩ := h
  exact ⟨ha, hb⟩

/-- A chord cannot join two positions that are neighbours on the cycle. -/
theorem no_rim_chord {V : Nat} {τ : Nat → Nat} (hd : IsDiagram V τ) {a b : Nat} (ha : a < V)
    (hb : b < V) (hr : b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = V) ∨ (b = 0 ∧ a + 1 = V))
    (hτ : τ a = b) : False := by
  rcases hr with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hd.simple a ha (hτ.trans h)
  · have e : τ b = a := by
      have e0 := hd.invol a ha
      rw [hτ] at e0
      exact e0
    exact hd.simple b hb (by omega)
  · exact hd.wrap (by rw [h1] at hτ; omega)
  · have e : τ 0 = a := by
      have e0 := hd.invol a ha
      rw [hτ, h1] at e0
      exact e0
    exact hd.wrap (by omega)

/-- The predecessor of `i` on the cycle, in the case `i = 0` and in the case `i ≥ 1`. -/
theorem pred_spec {V i p : Nat} (hi : i < V) (h : addMod V i (V - 1) = p) :
    (i = 0 ∧ p = V - 1) ∨ (1 ≤ i ∧ p + 1 = i) := by
  unfold addMod at h
  split at h <;> omega

/-- The successor of `i` on the cycle, in the case `i + 1 < V` and in the case `i + 1 = V`. -/
theorem succ_spec {V i q : Nat} (hi : i < V) (h : addMod V i 1 = q) :
    (i + 1 < V ∧ q = i + 1) ∨ (i + 1 = V ∧ q = 0) := by
  unfold addMod at h
  split at h <;> omega

/-- Two positions at distance two on the cycle are not adjacent. -/
theorem rim_pq_false {V i p q : Nat} (hV : 5 ≤ V)
    (hp : (i = 0 ∧ p = V - 1) ∨ (1 ≤ i ∧ p + 1 = i))
    (hq : (i + 1 < V ∧ q = i + 1) ∨ (i + 1 = V ∧ q = 0))
    (h : q = p + 1 ∨ p = q + 1 ∨ (p = 0 ∧ q + 1 = V) ∨ (q = 0 ∧ p + 1 = V)) : False := by
  omega

/-- A position `s` next to the predecessor of `i` is `i - 2` (it is not `i`). -/
theorem pred_rim_arith {V i p s : Nat} (hV : 5 ≤ V) (hi : i < V) (hs : s < V) (hsi : s ≠ i)
    (hp : (i = 0 ∧ p = V - 1) ∨ (1 ≤ i ∧ p + 1 = i))
    (h : s = p + 1 ∨ p = s + 1 ∨ (p = 0 ∧ s + 1 = V) ∨ (s = 0 ∧ p + 1 = V)) :
    s = addMod V i (V - 2) := by
  unfold addMod
  split <;> omega

/-- A position `s` next to the successor of `i` is `i + 2` (it is not `i`). -/
theorem succ_rim_arith {V i q s : Nat} (hi : i < V) (hs : s < V) (hsi : s ≠ i)
    (hq : (i + 1 < V ∧ q = i + 1) ∨ (i + 1 = V ∧ q = 0))
    (h : s = q + 1 ∨ q = s + 1 ∨ (q = 0 ∧ s + 1 = V) ∨ (s = 0 ∧ q + 1 = V)) :
    s = addMod V i 2 := by
  unfold addMod
  split <;> omega

/-- Each position has a chord to `i + 2`, or a chord to `i - 2`, or a chord between its two
neighbours on the cycle. -/
theorem type_of_claw {V : Nat} {τ : Nat → Nat} (hV : 5 ≤ V) (hd : IsDiagram V τ)
    (hn : ∀ i, i < V → τ i ≠ i) (hc : ClawFree V τ) {i : Nat} (hi : i < V) :
    τ (addMod V i (V - 1)) = addMod V i 1 ∨ τ i = addMod V i 2 ∨ τ i = addMod V i (V - 2) := by
  obtain ⟨p, hpdef⟩ : ∃ p, addMod V i (V - 1) = p := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, addMod V i 1 = q := ⟨_, rfl⟩
  have hp : (i = 0 ∧ p = V - 1) ∨ (1 ≤ i ∧ p + 1 = i) := pred_spec hi hpdef
  have hq : (i + 1 < V ∧ q = i + 1) ∨ (i + 1 = V ∧ q = 0) := succ_spec hi hqdef
  have hplt : p < V := by
    rw [← hpdef]
    exact addMod_lt hi (Nat.sub_le V 1)
  have hqlt : q < V := by
    rw [← hqdef]
    exact addMod_lt hi (by omega)
  have hsi : τ i ≠ i := hn i hi
  have hsl : τ i < V := hd.lt i hi
  have rim_ip : p = i + 1 ∨ i = p + 1 ∨ (i = 0 ∧ p + 1 = V) ∨ (p = 0 ∧ i + 1 = V) := by
    omega
  have rim_iq : q = i + 1 ∨ i = q + 1 ∨ (i = 0 ∧ q + 1 = V) ∨ (q = 0 ∧ i + 1 = V) := by
    omega
  have hDip : DAdj V τ i p := dadj_of_rim hi hplt rim_ip
  have hDiq : DAdj V τ i q := dadj_of_rim hi hqlt rim_iq
  have hDis : DAdj V τ i (τ i) := dadj_of_chord hi hsl rfl (Ne.symm hsi)
  have hpq : p ≠ q := by omega
  have hps : p ≠ τ i := fun h => no_rim_chord hd hi hplt rim_ip h.symm
  have hqs : q ≠ τ i := fun h => no_rim_chord hd hi hqlt rim_iq h.symm
  rw [hpdef, hqdef]
  rcases hc i p q (τ i) hDip hDiq hDis hpq hps hqs with h | h | h
  · rcases rim_or_chord h with hr | ⟨hτ, _⟩
    · exact (rim_pq_false hV hp hq hr).elim
    · exact Or.inl hτ
  · rcases rim_or_chord h with hr | ⟨hτ, _⟩
    · exact Or.inr (Or.inr (pred_rim_arith hV hi hsl hsi hp hr))
    · exfalso
      have e1 := hd.invol p hplt
      rw [hτ] at e1
      have e2 := hd.invol i hi
      have e3 : p = i := e1.symm.trans e2
      omega
  · rcases rim_or_chord h with hr | ⟨hτ, _⟩
    · exact Or.inr (Or.inl (succ_rim_arith hi hsl hsi hq hr))
    · exfalso
      have e1 := hd.invol q hqlt
      rw [hτ] at e1
      have e2 := hd.invol i hi
      have e3 : q = i := e1.symm.trans e2
      omega

/-- Two diagrams with the same chords at the positions below `V` have the same adjacency. -/
theorem dadj_congr {V : Nat} {τ₁ τ₂ : Nat → Nat} (h : ∀ i, i < V → τ₁ i = τ₂ i) {a b : Nat} :
    DAdj V τ₁ a b ↔ DAdj V τ₂ a b := by
  unfold DAdj
  constructor
  · rintro ⟨ha, hb, hr⟩
    refine ⟨ha, hb, ?_⟩
    rcases hr with h1 | h1 | h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(h a ha).symm.trans h1, h2⟩)))
  · rintro ⟨ha, hb, hr⟩
    refine ⟨ha, hb, ?_⟩
    rcases hr with h1 | h1 | h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(h a ha).trans h1, h2⟩)))

/-- Adding `c` and `V - c` gives `0` modulo `V`. -/
theorem addMod_sub_self {V c : Nat} (hc : c < V) : addMod V c (V - c) = 0 := by
  unfold addMod
  split <;> omega

/-- The adjacency of a rotation, in terms of the adjacency of the diagram. -/
theorem dadj_rot_iff {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ) {a b : Nat}
    (ha : a < V) (hb : b < V) :
    DAdj V (rot V σ c) a b ↔ DAdj V σ (addMod V a c) (addMod V b c) := by
  constructor
  · exact dadj_rot_map hc hd
  · intro h
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0
      rw [addMod_zero_right ha, addMod_zero_right hb] at h
      exact (dadj_congr (fun i hi => rot_zero hd hi)).2 h
    · have hcV : V - c < V := by omega
      have hpt : ∀ i, i < V → σ i = rot V (rot V σ c) (V - c) i := by
        intro i hi
        rw [rot_rot hc hcV hd hi, addMod_sub_self hc, rot_zero hd hi]
      have h2 := (dadj_congr hpt).1 h
      have h3 := dadj_rot_map hcV (rot_isDiagram hc hd) h2
      rwa [addMod_addMod_cancel ha hc, addMod_addMod_cancel hb hc] at h3

/-- A rotation of a diagram with no claw has no claw. -/
theorem claw_rot {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ)
    (hcl : ClawFree V σ) : ClawFree V (rot V σ c) := by
  unfold ClawFree at hcl ⊢
  intro i x y z hix hiy hiz hxy hxz hyz
  obtain ⟨hi, hx⟩ := dadj_bounds hix
  obtain ⟨-, hy⟩ := dadj_bounds hiy
  obtain ⟨-, hz⟩ := dadj_bounds hiz
  rcases hcl (addMod V i c) (addMod V x c) (addMod V y c) (addMod V z c)
      ((dadj_rot_iff hc hd hi hx).1 hix) ((dadj_rot_iff hc hd hi hy).1 hiy)
      ((dadj_rot_iff hc hd hi hz).1 hiz) (fun h => hxy (addMod_inj hx hy hc h))
      (fun h => hxz (addMod_inj hx hz hc h)) (fun h => hyz (addMod_inj hy hz hc h))
    with h | h | h
  · exact Or.inl ((dadj_rot_iff hc hd hx hy).2 h)
  · exact Or.inr (Or.inl ((dadj_rot_iff hc hd hx hz).2 h))
  · exact Or.inr (Or.inr ((dadj_rot_iff hc hd hy hz).2 h))

/-- A rotation of a diagram with a chord at each position has a chord at each position. -/
theorem hn_rot {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ)
    (hn : ∀ i, i < V → σ i ≠ i) : ∀ i, i < V → rot V σ c i ≠ i := by
  intro i hi h
  exact hn (addMod V i c) (addMod_lt hi (Nat.le_of_lt hc)) ((rot_eq_self_iff hc hd hi).1 h)

/-- Some rotation of a diagram with no claw has the chord `0, 2`. -/
theorem exists_start {V : Nat} {σ : Nat → Nat} (hV : 5 ≤ V) (hd : IsDiagram V σ)
    (hn : ∀ i, i < V → σ i ≠ i) (hc : ClawFree V σ) : ∃ c, c < V ∧ rot V σ c 0 = 2 := by
  have hV0 : 0 < V := by omega
  have ht := type_of_claw hV hd hn hc hV0
  rw [addMod_zero_left (show V - 1 < V by omega), addMod_zero_left (show 1 < V by omega),
    addMod_zero_left (show 2 < V by omega), addMod_zero_left (show V - 2 < V by omega)] at ht
  rcases ht with hM | hL | hR
  · refine ⟨V - 1, by omega, ?_⟩
    show addMod V (σ (addMod V 0 (V - 1))) (V - (V - 1)) = 2
    rw [addMod_zero_left (show V - 1 < V by omega), hM, show V - (V - 1) = 1 by omega]
    unfold addMod
    split <;> omega
  · exact ⟨0, hV0, by rw [rot_zero hd hV0]; exact hL⟩
  · refine ⟨V - 2, by omega, ?_⟩
    have hs : σ (V - 2) = 0 := by
      have h1 := hd.invol 0 hV0
      rw [hR] at h1
      exact h1
    show addMod V (σ (addMod V 0 (V - 2))) (V - (V - 2)) = 2
    rw [addMod_zero_left (show V - 2 < V by omega), hs, show V - (V - 2) = 2 by omega,
      addMod_zero_left (show 2 < V by omega)]

/-- If the diagram has no cycle of length `4` and no claw, the chord at each `3 j` goes to
`3 j + 2`, as long as `3 j < V`. -/
theorem triples_of_no_four {V : Nat} {τ : Nat → Nat} (hV : 5 ≤ V) (hd : IsDiagram V τ)
    (hn : ∀ i, i < V → τ i ≠ i) (hc : ClawFree V τ) (h0 : τ 0 = 2)
    (hno : ¬∃ l, IsCyc (DAdj V τ) l ∧ l.length = 4) :
    ∀ j, 3 * j < V → τ (3 * j) = 3 * j + 2 := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have e : 3 * (j + 1) = 3 * j + 3 := by omega
    rw [e] at hj ⊢
    have hp_lt : 3 * j + 3 < V := hj
    have h3j : τ (3 * j) = 3 * j + 2 := ih (by omega)
    have hτ2 : τ (3 * j + 2) = 3 * j := by
      have e2 := hd.invol (3 * j) (by omega)
      rw [h3j] at e2
      exact e2
    rcases type_of_claw hV hd hn hc hp_lt with h1 | h1 | h1
    · -- The chord from `3 j + 2` would go to `3 j + 4` (or to `0`), not to `3 j`.
      have e3 : addMod V (3 * j + 3) (V - 1) = 3 * j + 2 := by
        unfold addMod
        split <;> omega
      rw [e3, hτ2] at h1
      unfold addMod at h1
      split at h1 <;> omega
    · by_cases hA : 3 * j + 3 + 2 < V
      · have e4 : addMod V (3 * j + 3) 2 = 3 * j + 3 + 2 := by
          unfold addMod
          split <;> omega
        rw [e4] at h1
        exact h1
      · have e4 : addMod V (3 * j + 3) 2 = 3 * j + 3 + 2 - V := by
          unfold addMod
          split <;> omega
        rw [e4] at h1
        have e5 : τ (τ (3 * j + 3)) = 3 * j + 3 := hd.invol (3 * j + 3) hp_lt
        rcases (show 3 * j + 3 + 2 - V = 0 ∨ 3 * j + 3 + 2 - V = 1 by omega) with h2 | h2
        · exfalso
          rw [h1, h2] at e5
          omega
        · exfalso
          rw [h1, h2] at e5
          have hτ1 : τ 1 = V - 1 := by omega
          apply hno
          refine ⟨[V - 1, 0, 2, 1], ⟨⟨by simp, ?_, ?_, ?_⟩, rfl⟩⟩
          · simp <;> omega
          · show DAdj V τ (V - 1) 0 ∧ DAdj V τ 0 2 ∧ DAdj V τ 2 1 ∧ True
            exact ⟨dadj_of_rim (by omega) (by omega) (by omega),
              dadj_of_chord (by omega) (by omega) h0 (by omega),
              dadj_of_rim (by omega) (by omega) (by omega), trivial⟩
          · intro a b ha hb
            simp at ha hb
            subst ha hb
            exact dadj_of_chord (by omega) (by omega) hτ1 (by omega)
    · have e3 : addMod V (3 * j + 3) (V - 2) = 3 * j + 1 := by
        unfold addMod
        split <;> omega
      rw [e3] at h1
      have e8 : τ (3 * j + 1) = 3 * j + 3 := by
        have e := hd.invol (3 * j + 3) hp_lt
        rw [h1] at e
        exact e
      exfalso
      apply hno
      refine ⟨[3 * j, 3 * j + 1, 3 * j + 3, 3 * j + 2], ⟨⟨by simp, ?_, ?_, ?_⟩, rfl⟩⟩
      · simp <;> omega
      · show DAdj V τ (3 * j) (3 * j + 1) ∧ DAdj V τ (3 * j + 1) (3 * j + 3) ∧
          DAdj V τ (3 * j + 3) (3 * j + 2) ∧ True
        exact ⟨dadj_of_rim (by omega) (by omega) (by omega),
          dadj_of_chord (by omega) (by omega) e8 (by omega),
          dadj_of_rim (by omega) (by omega) (by omega), trivial⟩
      · intro a b ha hb
        simp at ha hb
        subst ha hb
        exact dadj_of_chord (by omega) (by omega) hτ2 (by omega)

/-- A cycle of a rotation gives a cycle of the diagram, with the same length. -/
theorem isCyc_map_rot {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ) {l : List Nat}
    (h : IsCyc (DAdj V (rot V σ c)) l) : IsCyc (DAdj V σ) (l.map fun i => addMod V i c) := by
  obtain ⟨h3, hnod, hpath, hclose⟩ := h
  have hmem : ∀ x ∈ l, x < V := by
    cases l with
    | nil => simp at h3
    | cons a l' =>
      cases l' with
      | nil => simp at h3
      | cons b l'' => exact lt_of_mem_isPath V _ a (b :: l'') hpath (List.cons_ne_nil b l'')
  have hnd' : (l.map (fun i => addMod V i c)).Nodup := by
    unfold List.Nodup at hnod ⊢
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun ha hb hne heq => hne (addMod_inj (hmem _ ha) (hmem _ hb) hc heq)) hnod
  refine ⟨?_, hnd', ?_, ?_⟩
  · rw [List.length_map]
    exact h3
  · exact isPath_map (r := DAdj V (rot V σ c)) (r' := DAdj V σ) (fun i => addMod V i c)
      (fun a b hab => dadj_rot_map hc hd hab) l hpath
  · intro a b ha hb
    rw [List.head?_map] at ha
    rw [List.getLast?_map] at hb
    have ha' : ∃ a0, l.head? = some a0 ∧ addMod V a0 c = a := by
      cases h1 : l.head? with
      | none =>
        rw [h1] at ha
        simp at ha
      | some a0 =>
        rw [h1] at ha
        exact ⟨a0, rfl, Option.some.inj ha⟩
    have hb' : ∃ b0, l.getLast? = some b0 ∧ addMod V b0 c = b := by
      cases h2 : l.getLast? with
      | none =>
        rw [h2] at hb
        simp at hb
      | some b0 =>
        rw [h2] at hb
        exact ⟨b0, rfl, Option.some.inj hb⟩
    obtain ⟨a0, h1, rfl⟩ := ha'
    obtain ⟨b0, h2, rfl⟩ := hb'
    exact dadj_rot_map hc hd (hclose a0 b0 h1 h2)

end Triples

open Triples

/-- A cycle of a rotation of a diagram gives a cycle of the diagram, with the same length. -/
theorem isCyc_of_rot {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ) {l : List Nat}
    (h : IsCyc (DAdj V (rot V σ c)) l) : IsCyc (DAdj V σ) (l.map fun i => addMod V i c) := by
  exact isCyc_map_rot hc hd h

/-- A diagram with a chord at each position and no claw has a cycle of length `4`, or one of its
rotations is a cycle of triangles. -/
theorem isTriples_rot_or_four_cycle {V : Nat} {σ : Nat → Nat} (hV : 5 ≤ V) (hd : IsDiagram V σ)
    (hn : ∀ i, i < V → σ i ≠ i) (hc : ClawFree V σ) :
    (∃ l, IsCyc (DAdj V σ) l ∧ l.length = 4) ∨ ∃ c, c < V ∧ IsTriples V (rot V σ c) := by
  obtain ⟨c, hcV, h0⟩ := exists_start hV hd hn hc
  by_cases hno : ∃ l, IsCyc (DAdj V (rot V σ c)) l ∧ l.length = 4
  · obtain ⟨l, hl, hlen⟩ := hno
    refine Or.inl ⟨l.map (fun i => addMod V i c), isCyc_of_rot hcV hd hl, ?_⟩
    rw [List.length_map]
    exact hlen
  · exact Or.inr ⟨c, hcV, triples_of_no_four hV (rot_isDiagram hcV hd) (hn_rot hcV hd hn)
      (claw_rot hcV hd hc) h0 hno⟩

end Erdos64
