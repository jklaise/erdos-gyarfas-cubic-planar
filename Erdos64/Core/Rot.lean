/-
Erdős Problem 64, chord-diagram core: rotation of a diagram.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Defs

@[expose] public section

namespace Erdos64

theorem addMod_lt {V i c : Nat} (hi : i < V) (hc : c ≤ V) : addMod V i c < V := by
  unfold addMod
  split <;> omega

theorem addMod_addMod_cancel {V i c : Nat} (hi : i < V) (hc : c < V) :
    addMod V (addMod V i c) (V - c) = i := by
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

namespace Rot

theorem addMod_zero_left {V c : Nat} (hc : c < V) : addMod V 0 c = c := by
  unfold addMod
  split <;> omega

theorem addMod_zero_right {V i : Nat} (hi : i < V) : addMod V i 0 = i := by
  unfold addMod
  split <;> omega

theorem addMod_self_V {V y : Nat} (_hy : y < V) : addMod V y V = y := by
  unfold addMod
  split <;> omega

theorem addMod_pred {V c : Nat} (h1 : 1 ≤ c) (hc : c < V) :
    addMod V (V - 1) c = c - 1 := by
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

/-- Shifting by `V - c` and then by `c` gives back the start. -/
theorem addMod_cancel_sub {V y c : Nat} (_hy : y < V) (hc : c ≤ V) :
    addMod V (addMod V y (V - c)) c = y := by
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

theorem addMod_inj {V i j c : Nat} (hi : i < V) (hj : j < V) (hc : c < V)
    (h : addMod V i c = addMod V j c) : i = j := by
  calc i = addMod V (addMod V i c) (V - c) := (addMod_addMod_cancel hi hc).symm
    _ = addMod V (addMod V j c) (V - c) := by rw [h]
    _ = j := addMod_addMod_cancel hj hc

theorem addMod_assoc {V i c c' : Nat} (hi : i < V) (hc : c < V) (hc' : c' < V) :
    addMod V (addMod V i c') c = addMod V i (addMod V c c') := by
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

theorem addMod_sub_sub {V y c c' : Nat} (hy : y < V) (hc : c < V) (hc' : c' < V) :
    addMod V (addMod V y (V - c)) (V - c') = addMod V y (V - addMod V c c') := by
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

/-- The shift that undoes the rotation: `addMod (rot i) c = σ (addMod i c)`. -/
theorem addMod_rot_back {V c i : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (hi : i < V)
    (hc : c < V) : addMod V (rot V σ c i) c = σ (addMod V i c) := by
  show addMod V (addMod V (σ (addMod V i c)) (V - c)) c = σ (addMod V i c)
  exact addMod_cancel_sub (hd.lt _ (addMod_lt hi (Nat.le_of_lt hc))) (Nat.le_of_lt hc)

/-- The chord `{a, b}` has a side with at most `t` rim edges that contains the position `w`. -/
def Cov (V t a b w : Nat) : Prop :=
  (max a b - min a b ≤ t ∧ min a b ≤ w ∧ w ≤ max a b) ∨
    (V - (max a b - min a b) ≤ t ∧ (w ≤ min a b ∨ max a b ≤ w))

theorem cov_symm {V t a b w : Nat} : Cov V t a b w ↔ Cov V t b a w := by
  unfold Cov
  rw [Nat.min_comm a b, Nat.max_comm a b]

theorem cov_of_lt {V t p q w : Nat} (h : p < q) :
    Cov V t p q w ↔
      (q - p ≤ t ∧ p ≤ w ∧ w ≤ q) ∨ (V - (q - p) ≤ t ∧ (w ≤ p ∨ q ≤ w)) := by
  unfold Cov
  rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]

theorem cov_rot {V t a b w c : Nat} (ha : a < V) (hb : b < V) (hw : w < V) (hc : c < V) :
    Cov V t (addMod V a c) (addMod V b c) (addMod V w c) ↔ Cov V t a b w := by
  unfold Cov addMod
  repeat' (first | split | split at *)
  all_goals omega

/-- The characterization of `shortCov` by the chords, symmetric in the two ends. -/
theorem shortCov_iff {V t : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (w : Nat) :
    shortCov V σ t w = true ↔ ∃ p, p < V ∧ σ p ≠ p ∧ Cov V t p (σ p) w := by
  have h1 : shortCov V σ t w = true ↔ ∃ p, p < V ∧ p < σ p ∧ Cov V t p (σ p) w := by
    unfold shortCov
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, hlt, h⟩
      exact ⟨p, hp, hlt, (cov_of_lt hlt).2 h⟩
    · rintro ⟨p, hp, hlt, h⟩
      exact ⟨p, hp, hlt, (cov_of_lt hlt).1 h⟩
  rw [h1]
  constructor
  · rintro ⟨p, hp, hlt, h⟩
    exact ⟨p, hp, by omega, h⟩
  · rintro ⟨p, hp, hne, h⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨σ p, hd.lt p hp, ?_, ?_⟩
      · rw [hd.invol p hp]
        exact hlt
      · rw [hd.invol p hp]
        exact cov_symm.1 h
    · exact ⟨p, hp, hgt, h⟩

theorem isLongLen_iff_of_disj {V m t d d' : Nat} (h : d = d' ∨ d + d' = V) :
    IsLongLen V m t d ↔ IsLongLen V m t d' := by
  unfold IsLongLen
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, by omega⟩

theorem long_dist_iff {V m t s q k : Nat} (hs : s < V) (hq : q < V) (hk : k ≤ V) :
    IsLongLen V m t (addMod V s k - addMod V q k + (addMod V q k - addMod V s k)) ↔
      IsLongLen V m t (s - q + (q - s)) := by
  apply isLongLen_iff_of_disj
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

theorem long_rot_iff {V m t c i : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ)
    (hi : i < V) :
    IsLongLen V m t (rot V σ c i - i + (i - rot V σ c i)) ↔
      IsLongLen V m t (σ (addMod V i c) - addMod V i c + (addMod V i c - σ (addMod V i c))) := by
  have hs : σ (addMod V i c) < V := hd.lt _ (addMod_lt hi (Nat.le_of_lt hc))
  have hq : addMod V i c < V := addMod_lt hi (Nat.le_of_lt hc)
  have hi' : addMod V (addMod V i c) (V - c) = i := addMod_addMod_cancel hi hc
  have e : rot V σ c i - i + (i - rot V σ c i) =
      addMod V (σ (addMod V i c)) (V - c) - addMod V (addMod V i c) (V - c) +
        (addMod V (addMod V i c) (V - c) - addMod V (σ (addMod V i c)) (V - c)) := by
    rw [hi']
    rfl
  rw [e]
  exact long_dist_iff hs hq (Nat.sub_le V c)

theorem countP_addMod_perm {V c : Nat} (hc : c < V) :
    ((List.range V).map (fun i => addMod V i c)).Perm (List.range V) := by
  have hnd : ((List.range V).map (fun i => addMod V i c)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun ha hb hne heq => hne (addMod_inj (List.mem_range.1 ha) (List.mem_range.1 hb) hc heq))
      List.nodup_range
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
  intro a
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact addMod_lt hx (Nat.le_of_lt hc)
  · intro ha
    exact ⟨addMod V a (V - c), addMod_lt ha (Nat.sub_le V c),
      addMod_cancel_sub ha (Nat.le_of_lt hc)⟩

theorem isPath_map {r r' : Nat → Nat → Prop} (f : Nat → Nat)
    (hf : ∀ a b, r a b → r' (f a) (f b)) :
    ∀ l : List Nat, IsPath r l → IsPath r' (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
      have h' : r a b ∧ IsPath r (b :: l) := h
      show r' (f a) (f b) ∧ IsPath r' (f b :: l.map f)
      exact ⟨hf a b h'.1, isPath_map f hf (b :: l) h'.2⟩

theorem lt_of_mem_isPath (V : Nat) (τ : Nat → Nat) :
    ∀ (a : Nat) (l : List Nat), IsPath (DAdj V τ) (a :: l) → l ≠ [] →
      ∀ x ∈ a :: l, x < V
  | _, [], _, hne => absurd rfl hne
  | a, b :: l, h, _ => by
      have h' : DAdj V τ a b ∧ IsPath (DAdj V τ) (b :: l) := h
      have hab : a < V ∧ b < V := by
        unfold DAdj at h'
        exact ⟨h'.1.1, h'.1.2.1⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hab.1
      rcases List.mem_cons.1 hx' with rfl | hx''
      · exact hab.2
      · have hl : l ≠ [] := by
          rintro rfl
          simp at hx''
        exact lt_of_mem_isPath V τ b l h'.2 hl x (List.mem_cons_of_mem _ hx'')

theorem rim_image {V a b c : Nat} (ha : a < V) (hb : b < V) (hc : c < V)
    (h : b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = V) ∨ (b = 0 ∧ a + 1 = V)) :
    addMod V b c = addMod V a c + 1 ∨ addMod V a c = addMod V b c + 1 ∨
      (addMod V a c = 0 ∧ addMod V b c + 1 = V) ∨
        (addMod V b c = 0 ∧ addMod V a c + 1 = V) := by
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

theorem dadj_rot_map {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ) {a b : Nat}
    (h : DAdj V (rot V σ c) a b) : DAdj V σ (addMod V a c) (addMod V b c) := by
  unfold DAdj at h ⊢
  obtain ⟨ha, hb, hcase⟩ := h
  refine ⟨addMod_lt ha (Nat.le_of_lt hc), addMod_lt hb (Nat.le_of_lt hc), ?_⟩
  by_cases hch : rot V σ c a = b ∧ a ≠ b
  · right
    right
    right
    right
    have e : addMod V b c = σ (addMod V a c) := by
      rw [← hch.1]
      exact addMod_rot_back hd ha hc
    exact ⟨e.symm, fun h' => hch.2 (addMod_inj ha hb hc h')⟩
  · have hrim : b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = V) ∨ (b = 0 ∧ a + 1 = V) := by
      rcases hcase with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
      · exact absurd h1 hch
    rcases rim_image ha hb hc hrim with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))

theorem not_adj_succ {V x : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (hx : x < V)
    (h : σ x = x + 1 ∨ (x + 1 = V ∧ σ x = 0)) : False := by
  rcases h with h | ⟨h1, h2⟩
  · exact hd.simple x hx h
  · have h3 := hd.invol x hx
    rw [h2] at h3
    exact hd.wrap (by omega)

theorem succ_step {V i c s : Nat} (hi : i + 1 < V) (hc : c < V)
    (hs : addMod V (i + 1) c = s) :
    s = addMod V i c + 1 ∨ (addMod V i c + 1 = V ∧ s = 0) := by
  subst hs
  unfold addMod
  repeat' (first | split | split at *)
  all_goals omega

end Rot

open Rot

/-- A rotation of a diagram is a diagram. -/
theorem rot_isDiagram {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ) :
    IsDiagram V (rot V σ c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    show addMod V (σ (addMod V i c)) (V - c) < V
    exact addMod_lt (hd.lt _ (addMod_lt hi (Nat.le_of_lt hc))) (Nat.sub_le V c)
  · intro i hi
    have h1 := addMod_rot_back hd hi hc
    show addMod V (σ (addMod V (rot V σ c i) c)) (V - c) = i
    rw [h1, hd.invol _ (addMod_lt hi (Nat.le_of_lt hc))]
    exact addMod_addMod_cancel hi hc
  · intro i hi h
    have hx : addMod V i c < V := addMod_lt hi (Nat.le_of_lt hc)
    have hsx : σ (addMod V i c) < V := hd.lt _ hx
    have e : i + 1 = addMod V (σ (addMod V i c)) (V - c) := h.symm
    have h1 : addMod V (i + 1) c = σ (addMod V i c) := by
      rw [e]
      exact addMod_cancel_sub hsx (Nat.le_of_lt hc)
    have hlt1 : i + 1 < V := by
      have := addMod_lt hsx (Nat.sub_le V c)
      rw [← e] at this
      exact this
    exact not_adj_succ hd hx (succ_step hlt1 hc h1)
  · intro h
    have h' : addMod V (σ (addMod V 0 c)) (V - c) = V - 1 := h
    rw [addMod_zero_left hc] at h'
    have hsc : σ c < V := hd.lt c hc
    have e1 : addMod V (V - 1) c = σ c := by
      rw [← h']
      exact addMod_cancel_sub hsc (Nat.le_of_lt hc)
    by_cases hc0 : c = 0
    · subst hc0
      apply hd.wrap
      rw [← e1]
      unfold addMod
      split <;> omega
    · have hsc1 : σ c = c - 1 := by
        rw [addMod_pred (by omega) hc] at e1
        omega
      have h2 : σ (c - 1) = c := by
        have := hd.invol c hc
        rw [hsc1] at this
        exact this
      apply hd.simple (c - 1) (by omega)
      rw [h2]
      omega

/-- A position has a chord after the rotation if and only if its position before has a chord. -/
theorem rot_eq_self_iff {V c i : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ)
    (hi : i < V) : rot V σ c i = i ↔ σ (addMod V i c) = addMod V i c := by
  have hx : addMod V i c < V := addMod_lt hi (Nat.le_of_lt hc)
  have hsx : σ (addMod V i c) < V := hd.lt _ hx
  constructor
  · intro h
    have h' : addMod V (σ (addMod V i c)) (V - c) = i := h
    calc σ (addMod V i c) = addMod V (addMod V (σ (addMod V i c)) (V - c)) c :=
          (addMod_cancel_sub hsx (Nat.le_of_lt hc)).symm
      _ = addMod V i c := by rw [h']
  · intro h
    show addMod V (σ (addMod V i c)) (V - c) = i
    rw [h]
    exact addMod_addMod_cancel hi hc

/-- `Cons` uses only the values of `σ` on the positions. -/
theorem Cons.congr {V : Nat} {σ τ : Nat → Nat} (h : Cons V σ)
    (he : ∀ i, i < V → σ i = τ i) : Cons V τ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hy hτ
    exact h.one x y hxy hy ((he x (by omega)).trans hτ)
  · intro w x y z h1 h2 h3 h4 hw hx
    exact h.cross w x y z h1 h2 h3 h4 ((he w (by omega)).trans hw) ((he x (by omega)).trans hx)
  · intro w x y z h1 h2 h3 h4 hw hx
    exact h.nest w x y z h1 h2 h3 h4 ((he w (by omega)).trans hw) ((he x (by omega)).trans hx)
  · intro w x y z h1 h2 h3 h4 hw hz
    exact h.side w x y z h1 h2 h3 h4 ((he w (by omega)).trans hw) ((he y (by omega)).trans hz)
  · intro S hS hP
    have hσ : ∀ p ∈ S, σ p = τ p := fun p hp => he p (by have := hS p hp; omega)
    have hS' : ∀ p, p ∈ S → p < σ p ∧ σ p < V := fun p hp => by
      rw [hσ p hp]
      exact hS p hp
    have hP' : S.Pairwise (fun p p' => σ p < p') :=
      List.Pairwise.imp_of_mem (fun {a b} ha hb hR => by
        rw [hσ a ha]
        exact hR) hP
    have hw : S.map (fun p => σ p - p - 1) = S.map (fun p => τ p - p - 1) :=
      List.map_congr_left (fun p hp => by rw [hσ p hp])
    have hmul := h.multi S hS' hP'
    unfold wsum at hmul ⊢
    rw [hw] at hmul
    exact hmul

/-- A rotation of a rotation is a rotation. -/
theorem rot_rot {V c c' i : Nat} {σ : Nat → Nat} (hc : c < V) (hc' : c' < V)
    (hd : IsDiagram V σ) (hi : i < V) : rot V (rot V σ c) c' i = rot V σ (addMod V c c') i := by
  have hA : addMod V i (addMod V c c') < V :=
    addMod_lt hi (Nat.le_of_lt (addMod_lt hc (Nat.le_of_lt hc')))
  show addMod V (addMod V (σ (addMod V (addMod V i c') c)) (V - c)) (V - c') =
    addMod V (σ (addMod V i (addMod V c c'))) (V - addMod V c c')
  rw [addMod_assoc hi hc hc']
  exact addMod_sub_sub (hd.lt _ hA) hc hc'

/-- The rotation by `0` does not change the diagram. -/
theorem rot_zero {V i : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (hi : i < V) :
    rot V σ 0 i = σ i := by
  show addMod V (σ (addMod V i 0)) (V - 0) = σ i
  rw [addMod_zero_right hi, Nat.sub_zero]
  exact addMod_self_V (hd.lt i hi)

theorem Setting.cons_self {V m t : Nat} {σ : Nat → Nat} (h : Setting V m t σ) : Cons V σ := by
  have hV0 : 0 < V := by
    have := h.ht
    have := h.hV
    omega
  exact Cons.congr (h.cons 0 hV0) (fun i hi => rot_zero h.diag hi)

/-- The assumptions of the proof of Theorem H hold for each rotation. -/
theorem Setting.rot {V m t c : Nat} {σ : Nat → Nat} (h : Setting V m t σ) (hc : c < V) :
    Setting V m t (rot V σ c) := by
  refine ⟨h.hV, h.hm, h.ht, h.hmt, rot_isDiagram hc h.diag, ?_⟩
  intro c' hc'
  have hcc : addMod V c c' < V := addMod_lt hc (Nat.le_of_lt hc')
  exact Cons.congr (h.cons _ hcc) (fun i hi => (rot_rot hc hc' h.diag hi).symm)

/-- A count on the positions does not change with a rotation. -/
theorem countP_addMod {V c : Nat} (p : Nat → Bool) (hc : c < V) :
    (List.range V).countP (fun i => p (addMod V i c)) = (List.range V).countP p := by
  have h2 : (List.range V).countP (fun i => p (addMod V i c)) =
      ((List.range V).map (fun i => addMod V i c)).countP p := by
    rw [List.countP_map]
    rfl
  rw [h2, (countP_addMod_perm hc).countP_eq p]

/-- A `U`-cycle of a rotation gives a `U`-cycle of the diagram. -/
theorem hasUCycle_rot {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ)
    (h : HasUCycle V (rot V σ c)) : HasUCycle V σ := by
  obtain ⟨l, ⟨h3, hnod, hpath, hclose⟩, hU⟩ := h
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
  refine ⟨l.map (fun i => addMod V i c), ⟨?_, hnd', ?_, ?_⟩, ?_⟩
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
  · rw [List.length_map]
    exact hU

/-- `isLongEnd` is invariant under a rotation. -/
theorem isLongEnd_rot {V c m t i : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ)
    (hi : i < V) : isLongEnd V (rot V σ c) m t i = isLongEnd V σ m t (addMod V i c) := by
  unfold isLongEnd
  rw [decide_eq_decide]
  exact and_congr (not_congr (rot_eq_self_iff hc hd hi)) (long_rot_iff hc hd hi)

/-- `shortCov` is invariant under a rotation, up to the shift of the position. -/
theorem shortCov_rot {V c t i : Nat} {σ : Nat → Nat} (hc : c < V) (hd : IsDiagram V σ)
    (hi : i < V) : shortCov V (rot V σ c) t i = shortCov V σ t (addMod V i c) := by
  rw [Bool.eq_iff_iff, shortCov_iff (rot_isDiagram hc hd), shortCov_iff hd]
  constructor
  · rintro ⟨p, hp, hne, hcov⟩
    have hb : rot V σ c p < V := (rot_isDiagram hc hd).lt p hp
    refine ⟨addMod V p c, addMod_lt hp (Nat.le_of_lt hc), ?_, ?_⟩
    · intro h
      exact hne ((rot_eq_self_iff hc hd hp).2 h)
    · have h1 := (cov_rot hp hb hi hc).2 hcov
      rw [addMod_rot_back hd hp hc] at h1
      exact h1
  · rintro ⟨q, hq, hne, hcov⟩
    have hp : addMod V q (V - c) < V := addMod_lt hq (Nat.sub_le V c)
    have hpc : addMod V (addMod V q (V - c)) c = q := addMod_cancel_sub hq (Nat.le_of_lt hc)
    have hb : rot V σ c (addMod V q (V - c)) < V := (rot_isDiagram hc hd).lt _ hp
    refine ⟨addMod V q (V - c), hp, ?_, ?_⟩
    · intro h
      apply hne
      have h2 := (rot_eq_self_iff hc hd hp).1 h
      rwa [hpc] at h2
    · refine (cov_rot hp hb hi hc).1 ?_
      rw [addMod_rot_back hd hp hc, hpc]
      exact hcov

end Erdos64
