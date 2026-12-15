/-
Erdős Problem 64, chord-diagram core: the product bound for chains and antichains.
This file does not use Mathlib.
-/
module

@[expose] public section

namespace Erdos64.Product

/-- `Ends n R i k`: there is a sequence `f` of `k + 1` terms, all `< n`, such that `R (f s) (f t)`
holds for all `s < t ≤ k`, and whose last term `f k` equals `i`. -/
def Ends (n : Nat) (R : Nat → Nat → Prop) (i k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ t, t ≤ k → f t < n) ∧ (∀ s t, s < t → t ≤ k → R (f s) (f t)) ∧ f k = i

/-- A single point `i < n` ends a sequence of length one. -/
theorem ends_zero (n : Nat) (R : Nat → Nat → Prop) (i : Nat) (hi : i < n) :
    Ends n R i 0 := by
  refine ⟨fun _ => i, fun t ht => ?_, fun s t hst ht => ?_, rfl⟩
  · have ht0 : t = 0 := by omega
    subst ht0
    exact hi
  · exfalso
    omega

/-- Extend a sequence ending at `i` by a point `j` with `R i j`. -/
theorem ends_succ (n : Nat) (R : Nat → Nat → Prop)
    (htr : ∀ p q r, R p q → R q r → R p r) {i j k : Nat}
    (h : Ends n R i k) (hij : R i j) (hj : j < n) : Ends n R j (k + 1) := by
  obtain ⟨f, hf1, hf2, hfk⟩ := h
  refine ⟨fun t => if t ≤ k then f t else j, ?_, ?_, ?_⟩
  · intro t ht
    show (if t ≤ k then f t else j) < n
    by_cases htk : t ≤ k
    · simp only [htk, ↓reduceIte]
      exact hf1 t htk
    · simp only [htk, ↓reduceIte]
      exact hj
  · intro s t hst ht
    show R (if s ≤ k then f s else j) (if t ≤ k then f t else j)
    by_cases htk : t ≤ k
    · have hsk : s ≤ k := Nat.le_of_lt (Nat.lt_of_lt_of_le hst htk)
      simp only [hsk, htk, ↓reduceIte]
      exact hf2 s t hst htk
    · have hsk : s ≤ k := by omega
      simp only [hsk, htk, ↓reduceIte]
      rcases Nat.lt_or_ge s k with hsl | hsge
      · have h1 := hf2 s k hsl (Nat.le_refl k)
        rw [hfk] at h1
        exact htr _ _ _ h1 hij
      · have hsk' : s = k := by omega
        rw [hsk', hfk]
        exact hij
  · show (if k + 1 ≤ k then f (k + 1) else j) = j
    simp only [show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]

/-- A nonempty predicate bounded by `c` has a largest element (induction on `c - j`). -/
theorem exists_max_aux (P : Nat → Prop) (c : Nat) (hb : ∀ k, P k → k < c) :
    ∀ d j, c - j ≤ d → P j → ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  intro d
  induction d with
  | zero =>
    intro j hj hPj
    exact absurd (hb j hPj) (by omega)
  | succ d ih =>
    intro j hj hPj
    by_cases h : ∃ k, P k ∧ j < k
    · obtain ⟨k, hPk, hjk⟩ := h
      have hkc : k < c := hb k hPk
      exact ih k (by omega) hPk
    · refine ⟨j, hPj, fun k hPk => ?_⟩
      rcases Nat.lt_or_ge j k with hjk | hkj
      · exact absurd ⟨k, hPk, hjk⟩ h
      · exact hkj

/-- A predicate that holds at `0` and is bounded by `c` has a largest true value. -/
theorem exists_max (P : Nat → Prop) (c : Nat) (h0 : P 0) (hb : ∀ k, P k → k < c) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m :=
  exists_max_aux P c hb (c - 0) 0 (Nat.le_refl _) h0

/-- Labels: for each point `i < n`, the largest length `α i < c` of a sequence ending at `i`
(stored as the last index). If `R i j`, then `α i < α j`. -/
theorem exists_label (n c : Nat) (R : Nat → Nat → Prop)
    (htr : ∀ p q r, R p q → R q r → R p r) (hB : ∀ k i, Ends n R i k → k < c) :
    ∃ α : Nat → Nat, ∀ i, i < n → Ends n R i (α i) ∧ α i < c ∧
      ∀ j, j < n → R i j → α i < α j := by
  have hex : ∀ i, ∃ m, i < n → (Ends n R i m ∧ m < c ∧ ∀ k, Ends n R i k → k ≤ m) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨m, hm⟩ := exists_max (fun k => Ends n R i k) c (ends_zero n R i hi)
        (fun k hk => hB k i hk)
      exact ⟨m, fun _ => ⟨hm.1, hB m i hm.1, hm.2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨α, hα⟩ : ∃ α : Nat → Nat, ∀ i, i < n →
      (Ends n R i (α i) ∧ α i < c ∧ ∀ k, Ends n R i k → k ≤ α i) :=
    ⟨fun i => Classical.choose (hex i), fun i hi => Classical.choose_spec (hex i) hi⟩
  refine ⟨α, fun i hi => ?_⟩
  obtain ⟨h1, h2, _⟩ := hα i hi
  refine ⟨h1, h2, fun j hj hij => ?_⟩
  have hs : Ends n R j (α i + 1) := ends_succ n R htr h1 hij hj
  have hle : α i + 1 ≤ α j := (hα j hj).2.2 (α i + 1) hs
  omega

/-- Injectivity of the pair `(p, r) ↦ p * b + r` when `r < b`. -/
theorem pair_eq_of (p p' r r' b : Nat) (hr : r < b) (hr' : r' < b)
    (h : p * b + r = p' * b + r') : p = p' ∧ r = r' := by
  rcases Nat.lt_trichotomy p p' with hlt | heq | hgt
  · have h1 : (p + 1) * b ≤ p' * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
    have h2 : (p + 1) * b = p * b + b := Nat.succ_mul p b
    exfalso
    omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · have h1 : (p' + 1) * b ≤ p * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
    have h2 : (p' + 1) * b = p' * b + b := Nat.succ_mul p' b
    exfalso
    omega

end Erdos64.Product

namespace Erdos64

/-- The product bound. Let `n` points have pairwise different `x` values and pairwise different `y`
values. If each sequence of points with `x` and `y` increasing has at most `a` terms, and each
sequence with `x` increasing and `y` decreasing has at most `b` terms, then `n ≤ a * b`. -/
theorem card_le_mul_of_chain_antichain {n a b : Nat} (x y : Nat → Nat)
    (hx : ∀ i j, i < n → j < n → x i = x j → i = j)
    (hy : ∀ i j, i < n → j < n → y i = y j → i = j)
    (hchain : ∀ (k : Nat) (f : Nat → Nat), (∀ i, i < k → f i < n) →
      (∀ i j, i < j → j < k → x (f i) < x (f j) ∧ y (f i) < y (f j)) → k ≤ a)
    (hanti : ∀ (k : Nat) (f : Nat → Nat), (∀ i, i < k → f i < n) →
      (∀ i j, i < j → j < k → x (f i) < x (f j) ∧ y (f j) < y (f i)) → k ≤ b) :
    n ≤ a * b := by
  -- chain relation and antichain relation on points
  have hA : ∀ k i, Product.Ends n (fun p q => x p < x q ∧ y p < y q) i k → k < a := by
    intro k i h
    obtain ⟨f, hf1, hf2, _⟩ := h
    have hk := hchain (k + 1) f (fun t ht => hf1 t (by omega))
      (fun s t hst ht => hf2 s t hst (by omega))
    omega
  have hB : ∀ k i, Product.Ends n (fun p q => x p < x q ∧ y q < y p) i k → k < b := by
    intro k i h
    obtain ⟨f, hf1, hf2, _⟩ := h
    have hk := hanti (k + 1) f (fun t ht => hf1 t (by omega))
      (fun s t hst ht => hf2 s t hst (by omega))
    omega
  have htrA : ∀ p q r, (x p < x q ∧ y p < y q) → (x q < x r ∧ y q < y r) →
      (x p < x r ∧ y p < y r) :=
    fun p q r h1 h2 => ⟨Nat.lt_trans h1.1 h2.1, Nat.lt_trans h1.2 h2.2⟩
  have htrB : ∀ p q r, (x p < x q ∧ y q < y p) → (x q < x r ∧ y r < y q) →
      (x p < x r ∧ y r < y p) :=
    fun p q r h1 h2 => ⟨Nat.lt_trans h1.1 h2.1, Nat.lt_trans h2.2 h1.2⟩
  obtain ⟨α, hα⟩ := Product.exists_label n a (fun p q => x p < x q ∧ y p < y q) htrA hA
  obtain ⟨β, hβ⟩ := Product.exists_label n b (fun p q => x p < x q ∧ y q < y p) htrB hB
  have hαlt : ∀ i, i < n → α i < a := fun i hi => (hα i hi).2.1
  have hβlt : ∀ i, i < n → β i < b := fun i hi => (hβ i hi).2.1
  -- the pair of labels determines the point
  have hinj : ∀ i j, i < n → j < n → α i * b + β i = α j * b + β j → i = j := by
    intro i j hi hj h
    obtain ⟨hAeq, hBeq⟩ := Product.pair_eq_of (α i) (α j) (β i) (β j) b (hβlt i hi)
      (hβlt j hj) h
    by_cases hne : i = j
    · exact hne
    exfalso
    have hxne : x i ≠ x j := fun e => hne (hx i j hi hj e)
    have hyne : y i ≠ y j := fun e => hne (hy i j hi hj e)
    rcases Nat.lt_or_gt_of_ne hxne with hxl | hxg
    · rcases Nat.lt_or_gt_of_ne hyne with hyl | hyg
      · have hlt := (hα i hi).2.2 j hj ⟨hxl, hyl⟩
        omega
      · have hlt := (hβ i hi).2.2 j hj ⟨hxl, hyg⟩
        omega
    · rcases Nat.lt_or_gt_of_ne hyne with hyl | hyg
      · have hlt := (hβ j hj).2.2 i hi ⟨hxg, hyl⟩
        omega
      · have hlt := (hα j hj).2.2 i hi ⟨hxg, hyg⟩
        omega
  -- the labels lie in `[0, a * b)`
  have hlt : ∀ i, i < n → α i * b + β i < a * b := by
    intro i hi
    have h1 : (α i + 1) * b ≤ a * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (hαlt i hi))
    have h2 : (α i + 1) * b = α i * b + b := Nat.succ_mul (α i) b
    have h3 := hβlt i hi
    omega
  -- the labels of `0, …, n - 1` are pairwise distinct
  have hnd : ((List.range n).map (fun i => α i * b + β i)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    intro p q hp hq hpq heq
    exact hpq (hinj p q (List.mem_range.mp hp) (List.mem_range.mp hq) heq)
  -- pigeonhole
  have hsub : (List.range n).map (fun i => α i * b + β i) ⊆ List.range (a * b) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (hlt i (List.mem_range.mp hi))
  have hlen := hnd.length_le_of_subset hsub
  simpa using hlen

end Erdos64
