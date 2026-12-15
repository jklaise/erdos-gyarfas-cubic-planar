/-
Erdős Problem 64, chord-diagram core: the cycles of a diagram.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Defs

@[expose] public section

namespace Erdos64

namespace Cycles

/-- A chord between two positions below `V`. -/
theorem dadj_chord {V : Nat} {σ : Nat → Nat} {i j : Nat} (hi : i < V) (hj : j < V)
    (h : σ i = j) (hne : i ≠ j) : DAdj V σ i j :=
  ⟨hi, hj, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hne⟩)))⟩

/-- The rim edge from `i` to `i + 1`. -/
theorem dadj_up {V : Nat} {σ : Nat → Nat} {i : Nat} (h : i + 1 < V) : DAdj V σ i (i + 1) :=
  ⟨by omega, h, Or.inl rfl⟩

/-- The rim edge from `i + 1` to `i`. -/
theorem dadj_down {V : Nat} {σ : Nat → Nat} {i : Nat} (h : i + 1 < V) : DAdj V σ (i + 1) i :=
  ⟨h, by omega, Or.inr (Or.inl rfl)⟩

/-- The rim edge from `V - 1` to `0`. -/
theorem dadj_wrap {V : Nat} {σ : Nat → Nat} (hV : 1 ≤ V) : DAdj V σ (V - 1) 0 :=
  ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))⟩

/-- The chord is symmetric. -/
theorem sigma_back {V : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) {i j : Nat} (hi : i < V)
    (h : σ i = j) : σ j = i := by
  subst h
  exact hd.invol i hi

/-- A list is a path if and only if its first entry is related to the second and its tail is a
path. -/
theorem isPath_cons {r : Nat → Nat → Prop} {a : Nat} {l : List Nat} :
    IsPath r (a :: l) ↔ (∀ b, l.head? = some b → r a b) ∧ IsPath r l := by
  cases l with
  | nil => simp [IsPath]
  | cons c l => simp [IsPath]

/-- Concatenation of two paths, with a link between the last entry of the first and the first
entry of the second. -/
theorem isPath_append {r : Nat → Nat → Prop} (l2 : List Nat) : ∀ l1 : List Nat,
    IsPath r l1 → IsPath r l2 → (∀ a b, l1.getLast? = some a → l2.head? = some b → r a b) →
    IsPath r (l1 ++ l2) := by
  intro l1
  induction l1 with
  | nil =>
    intro _ h2 _
    simpa using h2
  | cons x t ih =>
    intro h1 h2 hl
    cases t with
    | nil =>
      rw [List.cons_append, List.nil_append]
      exact isPath_cons.mpr ⟨fun b hb => hl x b (by simp) hb, h2⟩
    | cons y t' =>
      rw [List.cons_append]
      have h1' := isPath_cons.mp h1
      have hxy : r x y := h1'.1 y (by simp)
      have ih' := ih h1'.2 h2
        (fun a b ha hb => hl a b (by rw [List.getLast?_cons_cons]; exact ha) hb)
      refine isPath_cons.mpr ⟨fun b hb => ?_, ih'⟩
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact hxy

/-- An increasing run of consecutive numbers is a path. -/
theorem isPath_up (r : Nat → Nat → Prop) (n : Nat) : ∀ a : Nat,
    (∀ i, a ≤ i → i + 1 < a + n → r i (i + 1)) → IsPath r (List.range' a n) := by
  induction n with
  | zero =>
    intro a _
    simp [IsPath]
  | succ n ih =>
    intro a h
    rw [List.range'_succ]
    refine isPath_cons.mpr ⟨fun b hb => ?_, ih (a + 1) (fun i hi hi' => h i (by omega) (by omega))⟩
    rw [List.head?_range'] at hb
    split at hb
    · simp at hb
    · have hb' : a + 1 = b := by simpa using hb
      subst hb'
      exact h a (Nat.le_refl a) (by omega)

/-- A decreasing run of consecutive numbers is a path. -/
theorem isPath_down (r : Nat → Nat → Prop) (n : Nat) : ∀ a : Nat,
    (∀ i, a ≤ i → i + 1 < a + n → r (i + 1) i) → IsPath r (List.range' a n).reverse := by
  induction n with
  | zero =>
    intro a _
    simp [IsPath]
  | succ n ih =>
    intro a h
    rw [List.range'_succ, List.reverse_cons]
    refine isPath_append [a] _ (ih (a + 1) (fun i hi hi' => h i (by omega) (by omega)))
      (by simp [IsPath]) ?_
    intro x y hx hy
    have hy' : a = y := by simpa using hy
    rw [List.getLast?_reverse, List.head?_range'] at hx
    split at hx
    · simp at hx
    · have hx' : a + 1 = x := by simpa using hx
      subst hx'
      subst hy'
      exact h a (Nat.le_refl a) (by omega)

/-- A link between two lists: the last entry of the first and the first entry of the second. -/
theorem link_intro {r : Nat → Nat → Prop} {l1 l2 : List Nat} {a b : Nat}
    (h1 : l1.getLast? = some a) (h2 : l2.head? = some b) (hr : r a b) :
    ∀ a' b', l1.getLast? = some a' → l2.head? = some b' → r a' b' := by
  intro a' b' h1' h2'
  rw [h1] at h1'
  rw [h2] at h2'
  cases h1'
  cases h2'
  exact hr

/-- A list with at least three entries, no repetition, a path, and a closing edge is a cycle. -/
theorem isCyc_intro {V : Nat} {σ : Nat → Nat} {l : List Nat} {a b : Nat}
    (hlen : 3 ≤ l.length) (hnd : l.Nodup) (hp : IsPath (DAdj V σ) l)
    (ha : l.head? = some a) (hb : l.getLast? = some b) (hr : DAdj V σ b a) :
    IsCyc (DAdj V σ) l :=
  ⟨hlen, hnd, hp, fun a' b' h1 h2 => by
    rw [ha] at h1
    rw [hb] at h2
    cases h1
    cases h2
    exact hr⟩

/-- The number of a `U`-length is at least `3`. -/
theorem inU_three {l : Nat} (h : InU l) : 3 ≤ l :=
  h.1

/-- The head of a nonempty range. -/
theorem head_range'_of {a n : Nat} (hn : n ≠ 0) : (List.range' a n).head? = some a := by
  simp [List.head?_range', hn]

/-- The last entry of a nonempty range. -/
theorem getLast_range'_of {a n : Nat} (hn : n ≠ 0) :
    (List.range' a n).getLast? = some (a + n - 1) := by
  simp [List.getLast?_range', hn]

/-- The interval `[a, b]` of positions, as a list. -/
def seg (a b : Nat) : List Nat := List.range' a (b - a + 1)

/-- The length of the interval `[a, b]`. -/
theorem seg_length (a b : Nat) : (seg a b).length = b - a + 1 := by
  simp [seg]

/-- Membership in the interval `[a, b]`. -/
theorem mem_seg {a b x : Nat} (hab : a ≤ b) : x ∈ seg a b ↔ a ≤ x ∧ x ≤ b := by
  unfold seg
  rw [List.mem_range'_1]
  omega

/-- Membership in the reversed interval `[a, b]`. -/
theorem mem_rev_seg {a b x : Nat} (hab : a ≤ b) : x ∈ (seg a b).reverse ↔ a ≤ x ∧ x ≤ b := by
  rw [List.mem_reverse, mem_seg hab]

/-- The interval `[a, b]` has no repetition. -/
theorem nodup_seg (a b : Nat) : (seg a b).Nodup := by
  unfold seg
  exact List.nodup_range'

/-- The reversed interval `[a, b]` has no repetition. -/
theorem nodup_rev_seg (a b : Nat) : (seg a b).reverse.Nodup :=
  (List.reverse_perm _).nodup_iff.mpr (nodup_seg a b)

/-- The first entry of the interval `[a, b]` is `a`. -/
theorem head_seg (a b : Nat) : (seg a b).head? = some a := by
  unfold seg
  exact head_range'_of (by omega)

/-- The last entry of the interval `[a, b]` is `b`. -/
theorem getLast_seg {a b : Nat} (hab : a ≤ b) : (seg a b).getLast? = some b := by
  unfold seg
  rw [getLast_range'_of (by omega)]
  congr 1
  omega

/-- The first entry of the reversed interval `[a, b]` is `b`. -/
theorem head_rev_seg {a b : Nat} (hab : a ≤ b) : (seg a b).reverse.head? = some b := by
  rw [List.head?_reverse, getLast_seg hab]

/-- The last entry of the reversed interval `[a, b]` is `a`. -/
theorem getLast_rev_seg (a b : Nat) : (seg a b).reverse.getLast? = some a := by
  rw [List.getLast?_reverse, head_seg a b]

/-- The interval `[a, b]` is a path of the diagram, if `b < V`. -/
theorem path_seg {V : Nat} {σ : Nat → Nat} {a b : Nat} (hb : b < V) :
    IsPath (DAdj V σ) (seg a b) := by
  unfold seg
  exact isPath_up _ _ a (fun i _ hi => dadj_up (by omega))

/-- The reversed interval `[a, b]` is a path of the diagram, if `b < V`. -/
theorem path_rev_seg {V : Nat} {σ : Nat → Nat} {a b : Nat} (hb : b < V) :
    IsPath (DAdj V σ) (seg a b).reverse := by
  unfold seg
  exact isPath_down _ _ a (fun i _ hi => dadj_down (by omega))

/-- The cycle list of the arcs with left ends in `S`, starting at `a`. -/
def chainL (σ : Nat → Nat) (V : Nat) : Nat → List Nat → List Nat
  | a, [] => List.range' a (V - a)
  | a, p :: S => List.range' a (p - a + 1) ++ chainL σ V (σ p) S

/-- Properties of `chainL` by induction on `S`: ends, bounds, no repetition,
  the path property, and the length identity with the total weight `wsum`. -/
theorem chainL_props {V : Nat} {σ : Nat → Nat} : ∀ (S : List Nat) (a : Nat), a < V →
    (∀ p ∈ S, a ≤ p) → (∀ p ∈ S, p < σ p ∧ σ p < V) → S.Pairwise (fun p p' => σ p < p') →
    (chainL σ V a S).head? = some a ∧ (chainL σ V a S).getLast? = some (V - 1) ∧
    (∀ x ∈ chainL σ V a S, a ≤ x ∧ x < V) ∧ (chainL σ V a S).Nodup ∧
    IsPath (DAdj V σ) (chainL σ V a S) ∧ (chainL σ V a S).length + wsum σ S = V - a := by
  intro S
  induction S with
  | nil =>
    intro a ha _ _ _
    have hne : V - a ≠ 0 := by omega
    have hw : wsum σ [] = 0 := by simp [wsum]
    simp only [chainL]
    refine ⟨head_range'_of hne, ?_, ?_, List.nodup_range', ?_, ?_⟩
    · rw [getLast_range'_of hne]
      congr 1
      omega
    · intro x hx
      rw [List.mem_range'_1] at hx
      omega
    · exact isPath_up _ _ a (fun i _ hi => dadj_up (by omega))
    · simp [hw]
  | cons p S ih =>
    intro a ha hap hS hP
    obtain ⟨hpp, hpV⟩ := hS p (by simp)
    have hpa : a ≤ p := hap p (by simp)
    have hP' := List.pairwise_cons.mp hP
    have hS' : ∀ q ∈ S, q < σ q ∧ σ q < V := fun q hq => hS q (by simp [hq])
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      ih (σ p) hpV (fun q hq => Nat.le_of_lt (hP'.1 q hq)) hS' hP'.2
    have hne : p - a + 1 ≠ 0 := by omega
    have hr : (List.range' a (p - a + 1)).head? = some a := head_range'_of hne
    have hl : (List.range' a (p - a + 1)).getLast? = some p := by
      rw [getLast_range'_of hne]
      congr 1
      omega
    have hw : wsum σ (p :: S) = (σ p - p - 1) + wsum σ S := by
      simp [wsum]
    have hlen : (List.range' a (p - a + 1)).length = p - a + 1 := List.length_range'
    simp only [chainL]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.head?_append, hr]
    · simp [List.getLast?_append, h2]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.mem_range'_1] at hx
        omega
      · have := h3 x hx
        omega
    · rw [List.nodup_append]
      refine ⟨List.nodup_range', h4, fun x hx y hy => ?_⟩
      rw [List.mem_range'_1] at hx
      have := h3 y hy
      omega
    · refine isPath_append _ _ (isPath_up _ _ a (fun i _ hi => dadj_up (by omega))) h5 ?_
      exact link_intro hl h1 (dadj_chord (by omega) hpV rfl (by omega))
    · rw [List.length_append, hlen, hw]
      omega

/-- The rim edge from `0` to `V - 1`. -/
theorem dadj_wrap_rev {V : Nat} {σ : Nat → Nat} (hV : 1 ≤ V) : DAdj V σ 0 (V - 1) :=
  ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

/-- A cycle list of length in `U` gives a `U`-cycle. -/
theorem hasU_intro {V : Nat} {σ : Nat → Nat} {l : List Nat} (hc : IsCyc (DAdj V σ) l)
    (hU : InU l.length) : HasUCycle V σ := by
  unfold HasUCycle
  exact ⟨l, hc, hU⟩

end Cycles

open Cycles

/-- A diagram with no `U`-cycle satisfies the arithmetic conditions `Cons`. -/
theorem cons_of_not_hasUCycle {V : Nat} {σ : Nat → Nat} (hV : 3 ≤ V) (hd : IsDiagram V σ)
    (h : ¬ HasUCycle V σ) : Cons V σ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- one chord
    intro x y hxy hyV hσ
    have hyx : σ y = x := sigma_back hd (by omega) hσ
    have hxy' : x ≤ y := Nat.le_of_lt hxy
    refine ⟨fun hU => ?_, fun hU => ?_⟩
    · have hlen : (seg x y).length = y - x + 1 := seg_length x y
      exact h (hasU_intro (isCyc_intro (a := x) (b := y) (by rw [hlen]; exact inU_three hU)
        (nodup_seg x y) (path_seg (σ := σ) (show y < V by omega)) (head_seg x y)
        (getLast_seg hxy') (dadj_chord (by omega) (by omega) hyx (by omega)))
        (by rw [hlen]; exact hU))
    · have hy1 : y ≤ V - 1 := by omega
      have hx0 : 0 ≤ x := Nat.zero_le x
      have hlen : (seg y (V - 1) ++ seg 0 x).length = V - (y - x) + 1 := by
        simp only [List.length_append, seg_length]
        omega
      have hnd : (seg y (V - 1) ++ seg 0 x).Nodup := by
        refine List.nodup_append.mpr ⟨nodup_seg y (V - 1), nodup_seg 0 x, fun p hp q hq => ?_⟩
        rw [mem_seg hy1] at hp
        rw [mem_seg hx0] at hq
        omega
      have hp : IsPath (DAdj V σ) (seg y (V - 1) ++ seg 0 x) :=
        isPath_append (seg 0 x) (seg y (V - 1))
          (path_seg (σ := σ) (show V - 1 < V by omega))
          (path_seg (σ := σ) (show x < V by omega))
          (link_intro (getLast_seg hy1) (head_seg 0 x) (dadj_wrap (by omega)))
      have hl : (seg y (V - 1) ++ seg 0 x).getLast? = some x := by
        simp [List.getLast?_append, getLast_seg hx0]
      have hf : (seg y (V - 1) ++ seg 0 x).head? = some y := by
        simp [List.head?_append, head_seg]
      exact h (hasU_intro (isCyc_intro (a := y) (b := x) (by rw [hlen]; exact inU_three hU)
        hnd hp hf hl (dadj_chord (by omega) (by omega) hσ (by omega)))
        (by rw [hlen]; exact hU))
  · -- two crossing chords
    intro w x y z hwx hxy hyz hzV hwy hxz
    have hwV : w < V := by omega
    have hxV : x < V := by omega
    have hyV : y < V := by omega
    have hw0 : 0 ≤ w := Nat.zero_le w
    have hwx' : w ≤ x := Nat.le_of_lt hwx
    have hxy' : x ≤ y := Nat.le_of_lt hxy
    have hyz' : y ≤ z := Nat.le_of_lt hyz
    have hzV1 : z ≤ V - 1 := by omega
    refine ⟨fun hU => ?_, fun hU => ?_⟩
    · have hlen : (seg w x ++ (seg y z).reverse).length = x - w + (z - y) + 2 := by
        simp only [List.length_append, List.length_reverse, seg_length]
        omega
      have hnd : (seg w x ++ (seg y z).reverse).Nodup := by
        refine List.nodup_append.mpr ⟨nodup_seg w x, nodup_rev_seg y z, fun p hp q hq => ?_⟩
        rw [mem_seg hwx'] at hp
        rw [mem_rev_seg hyz'] at hq
        omega
      have hp : IsPath (DAdj V σ) (seg w x ++ (seg y z).reverse) :=
        isPath_append (seg y z).reverse (seg w x) (path_seg (σ := σ) (show x < V by omega))
          (path_rev_seg (σ := σ) (show z < V by omega))
          (link_intro (getLast_seg hwx') (head_rev_seg hyz')
            (dadj_chord hxV (show z < V by omega) hxz (by omega)))
      have hl : (seg w x ++ (seg y z).reverse).getLast? = some y := by
        simp [List.getLast?_append, List.getLast?_reverse, head_seg]
      have hf : (seg w x ++ (seg y z).reverse).head? = some w := by
        simp [List.head?_append, head_seg]
      exact h (hasU_intro (isCyc_intro (a := w) (b := y) (by rw [hlen]; exact inU_three hU)
        hnd hp hf hl (dadj_chord hyV hwV (sigma_back hd hwV hwy) (by omega)))
        (by rw [hlen]; exact hU))
    · have hlen : (seg x y ++ (seg 0 w).reverse ++ (seg z (V - 1)).reverse).length =
          y - x + (V - (z - w)) + 2 := by
        simp only [List.length_append, List.length_reverse, seg_length]
        omega
      have hnd : (seg x y ++ (seg 0 w).reverse ++ (seg z (V - 1)).reverse).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr
          ⟨nodup_seg x y, nodup_rev_seg 0 w, fun p hp q hq => ?_⟩,
          nodup_rev_seg z (V - 1), fun p hp q hq => ?_⟩
        · rw [mem_seg hxy'] at hp
          rw [mem_rev_seg hw0] at hq
          omega
        · rcases List.mem_append.mp hp with hp | hp
          · rw [mem_seg hxy'] at hp
            rw [mem_rev_seg hzV1] at hq
            omega
          · rw [mem_rev_seg hw0] at hp
            rw [mem_rev_seg hzV1] at hq
            omega
      have hpA : IsPath (DAdj V σ) (seg x y) := path_seg (σ := σ) (show y < V by omega)
      have hpB : IsPath (DAdj V σ) (seg 0 w).reverse :=
        path_rev_seg (σ := σ) (show w < V by omega)
      have hpC : IsPath (DAdj V σ) (seg z (V - 1)).reverse :=
        path_rev_seg (σ := σ) (show V - 1 < V by omega)
      have hAB : IsPath (DAdj V σ) (seg x y ++ (seg 0 w).reverse) :=
        isPath_append (seg 0 w).reverse (seg x y) hpA hpB
          (link_intro (getLast_seg hxy') (head_rev_seg hw0)
            (dadj_chord (show y < V by omega) hwV (sigma_back hd hwV hwy) (by omega)))
      have hlAB : (seg x y ++ (seg 0 w).reverse).getLast? = some 0 := by
        simp [List.getLast?_append, List.getLast?_reverse, head_seg]
      have hABC : IsPath (DAdj V σ) (seg x y ++ (seg 0 w).reverse ++ (seg z (V - 1)).reverse) :=
        isPath_append (seg z (V - 1)).reverse (seg x y ++ (seg 0 w).reverse) hAB hpC
          (link_intro hlAB (head_rev_seg hzV1) (dadj_wrap_rev (by omega)))
      have hl : (seg x y ++ (seg 0 w).reverse ++ (seg z (V - 1)).reverse).getLast? = some z := by
        simp [List.getLast?_append, List.getLast?_reverse, head_seg]
      have hf : (seg x y ++ (seg 0 w).reverse ++ (seg z (V - 1)).reverse).head? = some x := by
        simp [List.head?_append, head_seg]
      exact h (hasU_intro (isCyc_intro (a := x) (b := z) (by rw [hlen]; exact inU_three hU)
        hnd hABC hf hl (dadj_chord (show z < V by omega) hxV (sigma_back hd hxV hxz) (by omega)))
        (by rw [hlen]; exact hU))
  · -- nested chords
    intro w x y z hwx hxy hyz hzV hσw hσx
    have hwV : w < V := by omega
    have hxV : x < V := by omega
    have hzV' : z < V := hzV
    have hwx' : w ≤ x := Nat.le_of_lt hwx
    have hyz' : y ≤ z := Nat.le_of_lt hyz
    refine fun hU => ?_
    have hlen : (seg w x ++ seg y z).length = x - w + (z - y) + 2 := by
      simp only [List.length_append, seg_length]
      omega
    have hnd : (seg w x ++ seg y z).Nodup := by
      refine List.nodup_append.mpr ⟨nodup_seg w x, nodup_seg y z, fun p hp q hq => ?_⟩
      rw [mem_seg hwx'] at hp
      rw [mem_seg hyz'] at hq
      omega
    have hp : IsPath (DAdj V σ) (seg w x ++ seg y z) :=
      isPath_append (seg y z) (seg w x) (path_seg (σ := σ) (show x < V by omega))
        (path_seg (σ := σ) (show z < V by omega))
        (link_intro (getLast_seg hwx') (head_seg y z)
          (dadj_chord hxV (show y < V by omega) hσx (by omega)))
    have hl : (seg w x ++ seg y z).getLast? = some z := by
      simp [List.getLast?_append, getLast_seg hyz']
    have hf : (seg w x ++ seg y z).head? = some w := by
      simp [List.head?_append, head_seg]
    exact h (hasU_intro (isCyc_intro (a := w) (b := z) (by rw [hlen]; exact inU_three hU)
      hnd hp hf hl (dadj_chord hzV' hwV (sigma_back hd hwV hσw) (by omega)))
      (by rw [hlen]; exact hU))
  · -- two disjoint chords side by side
    intro w x y z hwx hxy hyz hzV hσw hσy
    have hwV : w < V := by omega
    have hxV : x < V := by omega
    have hyV : y < V := by omega
    have hw0 : 0 ≤ w := Nat.zero_le w
    have hxy' : x ≤ y := Nat.le_of_lt hxy
    have hzV1 : z ≤ V - 1 := by omega
    refine fun hU => ?_
    have hlen : (seg x y ++ seg z (V - 1) ++ seg 0 w).length = y - x + (V - (z - w)) + 2 := by
      simp only [List.length_append, seg_length]
      omega
    have hnd : (seg x y ++ seg z (V - 1) ++ seg 0 w).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr
        ⟨nodup_seg x y, nodup_seg z (V - 1), fun p hp q hq => ?_⟩, nodup_seg 0 w,
        fun p hp q hq => ?_⟩
      · rw [mem_seg hxy'] at hp
        rw [mem_seg hzV1] at hq
        omega
      · rcases List.mem_append.mp hp with hp | hp
        · rw [mem_seg hxy'] at hp
          rw [mem_seg hw0] at hq
          omega
        · rw [mem_seg hzV1] at hp
          rw [mem_seg hw0] at hq
          omega
    have hAB : IsPath (DAdj V σ) (seg x y ++ seg z (V - 1)) :=
      isPath_append (seg z (V - 1)) (seg x y) (path_seg (σ := σ) (show y < V by omega))
        (path_seg (σ := σ) (show V - 1 < V by omega))
        (link_intro (getLast_seg hxy') (head_seg z (V - 1))
          (dadj_chord hyV (show z < V by omega) hσy (by omega)))
    have hlAB : (seg x y ++ seg z (V - 1)).getLast? = some (V - 1) := by
      simp [List.getLast?_append, getLast_seg hzV1]
    have hABC : IsPath (DAdj V σ) (seg x y ++ seg z (V - 1) ++ seg 0 w) :=
      isPath_append (seg 0 w) (seg x y ++ seg z (V - 1)) hAB
        (path_seg (σ := σ) (show w < V by omega))
        (link_intro hlAB (head_seg 0 w) (dadj_wrap (by omega)))
    have hl : (seg x y ++ seg z (V - 1) ++ seg 0 w).getLast? = some w := by
      simp [List.getLast?_append, getLast_seg hw0]
    have hf : (seg x y ++ seg z (V - 1) ++ seg 0 w).head? = some x := by
      simp [List.head?_append, head_seg]
    exact h (hasU_intro (isCyc_intro (a := x) (b := w) (by rw [hlen]; exact inU_three hU)
      hnd hABC hf hl (dadj_chord hwV hxV hσw (by omega)))
      (by rw [hlen]; exact hU))
  · -- arcs with left ends in S
    intro S hS hP hU
    obtain ⟨h1, h2, _, h4, h5, h6⟩ :=
      chainL_props (V := V) (σ := σ) S 0 (by omega) (fun p _ => Nat.zero_le p) hS hP
    have hlen : (chainL σ V 0 S).length = V - wsum σ S := by
      omega
    exact h (hasU_intro (isCyc_intro (a := 0) (b := V - 1) (by rw [hlen]; exact inU_three hU)
      h4 h5 h1 h2 (dadj_wrap (by omega))) (by rw [hlen]; exact hU))

end Erdos64
