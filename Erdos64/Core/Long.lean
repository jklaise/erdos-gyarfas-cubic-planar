/-
Erdős Problem 64, chord-diagram core: long chords.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Rot
public import Erdos64.Core.Product

@[expose] public section

namespace Erdos64

namespace Long

/-- The zone `[c, m]` of `U`: a number in `[cZone m, m]` is not a non-`U` number. -/
theorem zone_c_not {m n : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j) (hn : ¬ InU n) :
    ¬ ((2 * m + 2) / 3 ≤ n ∧ n ≤ m) := by
  rintro ⟨h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := hm
  have h8 : 8 ≤ 2 ^ j := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj
    simpa using this
  exact hn (inU_of_cZone_le (j := j) (by omega) h1 h2)

/-- The zone `[m / 3, m / 2]` of `U`. -/
theorem zone_p_not {m n : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j) (hn : ¬ InU n) :
    ¬ (m ≤ 3 * n ∧ 2 * n ≤ m) := by
  rintro ⟨h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := hm
  have h8 : 8 ≤ 2 ^ j := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj
    simpa using this
  exact hn (inU_of_pow_le_of_le_pow (by omega) h1 h2)

/-- A far chord: its short sum `s` is at least `t + 2`, and `2 s ≤ V + 3 W`. The zone facts for
`s + 2` and `V - s + 2` give `m < 2 s + 4` and `m + 2 s < 2 V + 4`. -/
theorem far_arith {V m t W s n1 n2 : Nat} (hV : V = m + t) (hkey : 3 * t + 3 * W + 8 ≤ m)
    (hWt : W ≤ t) (hs : t + 2 ≤ s) (h2s : 2 * s ≤ V + 3 * W) (hn1 : n1 = s + 2)
    (hn2 : n2 + s = V + 2)
    (z2 : ¬ (m ≤ 3 * n1 ∧ 2 * n1 ≤ m))
    (z3 : ¬ ((2 * m + 2) / 3 ≤ n2 ∧ n2 ≤ m)) (z4 : ¬ (m ≤ 3 * n2 ∧ 2 * n2 ≤ m)) :
    m < 2 * s + 4 ∧ m + 2 * s < 2 * V + 4 := by
  omega

/-- A crossing pair with `ℓ ≤ 2 t + 2` and `V - ℓ + 2` outside the zone has `ℓ ≤ t + 1`. -/
theorem cross_le {V m t W ℓ n : Nat} (hV : V = m + t) (hkey : 3 * t + 3 * W + 8 ≤ m)
    (hℓ : ℓ ≤ 2 * t + 2) (hn : n + ℓ = V + 2)
    (z : ¬ ((2 * m + 2) / 3 ≤ n ∧ n ≤ m)) : ℓ ≤ t + 1 := by
  omega

/-- The partner facts of a chord `(q, y)` with `τ q = y` and `τ a0 = b0`, `τ b0 = a0`. -/
theorem partner {a0 b0 q y : Nat} {τ : Nat → Nat} (hτa : τ a0 = b0) (hτb : τ b0 = a0)
    (hi : τ y = q) (hy : τ q = y) :
    (y = a0 → q = b0) ∧ (y = b0 → q = a0) ∧ (q = a0 → y = b0) ∧ (q = b0 → y = a0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, hτa] at hi
    omega
  · rw [h, hτb] at hi
    omega
  · rw [h, hτa] at hy
    omega
  · rw [h, hτb] at hy
    omega

/-- The long bounds of a left end `q` with partner `y`. -/
theorem left_long {V m t q y : Nat} {τ : Nat → Nat} (hl : isLongEnd V τ m t q = true)
    (hqy : q < y) (hy : τ q = y) :
    V ≤ 2 * (y - q) + twoW m t ∧ 2 * (y - q) ≤ V + twoW m t := by
  unfold isLongEnd at hl
  rw [decide_eq_true_eq] at hl
  obtain ⟨-, hlen⟩ := hl
  unfold IsLongLen at hlen
  have e : τ q - q + (q - τ q) = y - q := by
    rw [hy]
    omega
  rw [e] at hlen
  exact ⟨hlen.2.1, hlen.2.2⟩

/-- The long bounds of a left end `q` with partner `y`, without truncated subtraction. -/
theorem long_add {V m t q y : Nat} {τ : Nat → Nat} (hl : isLongEnd V τ m t q = true)
    (hqy : q < y) (hy : τ q = y) :
    V + 2 * q ≤ 2 * y + twoW m t ∧ 2 * y ≤ V + twoW m t + 2 * q := by
  obtain ⟨h1, h2⟩ := left_long hl hqy hy
  omega

/-- A long chord seen from its other end. -/
theorem isLong_partner {V m t p : Nat} {τ : Nat → Nat} (hinv : τ (τ p) = p)
    (hl : isLongEnd V τ m t p = true) : isLongEnd V τ m t (τ p) = true := by
  unfold isLongEnd at hl ⊢
  rw [decide_eq_true_eq] at hl ⊢
  obtain ⟨hne, hlen⟩ := hl
  rw [hinv]
  refine ⟨fun h => hne h.symm, ?_⟩
  have e : p - τ p + (τ p - p) = τ p - p + (p - τ p) := Nat.add_comm _ _
  rw [e]
  exact hlen

/-- A rotation by `c` moves the chord `{a0, a0 + d0}` to a centred chord when `σ p = p + d0`. -/
theorem rot_centre {V a0 d0 p c : Nat} {σ : Nat → Nat} (hbV : a0 + d0 < V) (hp : p < V)
    (hc1 : a0 ≤ p → c = p - a0) (hc2 : p < a0 → c = p + V - a0) (hσ : σ p = p + d0)
    (hq : p + d0 < V) : Erdos64.rot V σ c a0 = a0 + d0 := by
  have hac : addMod V a0 c = p := by
    unfold addMod
    repeat' split <;> omega
  unfold rot
  rw [hac, hσ]
  unfold addMod
  repeat' split <;> omega

/-- Four classes cover a count. -/
theorem countP_le_four {α : Type} (l : List α) (p p1 p2 p3 p4 : α → Bool)
    (h : ∀ x ∈ l, p x = true → p1 x = true ∨ p2 x = true ∨ p3 x = true ∨ p4 x = true) :
    l.countP p ≤ l.countP p1 + l.countP p2 + l.countP p3 + l.countP p4 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    have key : (if p a = true then 1 else 0) ≤ (if p1 a = true then 1 else 0) +
        (if p2 a = true then 1 else 0) + (if p3 a = true then 1 else 0) +
        (if p4 a = true then 1 else 0) := by
      by_cases h0 : p a = true
      · rcases ha h0 with h' | h' | h' | h' <;> simp [h0, h'] <;> omega
      · simp [h0]
    simp only [List.countP_cons]
    omega

/-- A chain bound helper: a strict gap in `InS` form. -/
theorem inS_of_not_inU {A B ℓ : Nat} (hAB : A < B) (hℓ : B - A = ℓ) (hn : ¬ InU (ℓ + 2)) :
    InS (B - A) := by
  have h1 : 1 ≤ ℓ := by omega
  rw [hℓ]
  exact (inS_iff_not_inU h1).2 hn

/-- The product bound for a list of chords, with coordinates `X`, `Y`. -/
theorem prod_bound {D1 D2 : Nat} (L : List Nat) (hL : L.Nodup) (X Y : Nat → Nat) (M : Nat)
    (hM : ∀ p ∈ L, Y p ≤ M)
    (hX : ∀ p ∈ L, ∀ q ∈ L, X p = X q → p = q)
    (hY : ∀ p ∈ L, ∀ q ∈ L, Y p = Y q → p = q)
    (h1 : ∀ p ∈ L, ∀ q ∈ L, X p < X q → Y p < Y q →
      (X q - X p) + (Y q - Y p) ≤ D1 ∧ ¬ InU ((X q - X p) + (Y q - Y p) + 2))
    (h2 : ∀ p ∈ L, ∀ q ∈ L, X p < X q → Y q < Y p →
      (X q - X p) + (Y p - Y q) ≤ D2 ∧ ¬ InU ((X q - X p) + (Y p - Y q) + 2)) :
    L.length ≤ gplus D1 * gplus D2 := by
  have hmem : ∀ i, i < L.length → L.getD i 0 ∈ L := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp
  have hinj : ∀ i j, i < L.length → j < L.length → L.getD i 0 = L.getD j 0 → i = j :=
    fun i j hi hj e => (List.Nodup.getD_inj hi hj hL).1 e
  refine card_le_mul_of_chain_antichain (fun i => X (L.getD i 0)) (fun i => Y (L.getD i 0))
    ?_ ?_ ?_ ?_
  · intro i j hi hj e
    exact hinj i j hi hj (hX _ (hmem i hi) _ (hmem j hj) e)
  · intro i j hi hj e
    exact hinj i j hi hj (hY _ (hmem i hi) _ (hmem j hj) e)
  · intro k f hf hc
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hA : IsAdm (fun i => X (L.getD (f i) 0) + Y (L.getD (f i) 0)) (k' + 1) := by
        intro i j hij hj
        dsimp only
        obtain ⟨hxl, hyl⟩ := hc i j hij hj
        obtain ⟨hD, hn⟩ := h1 _ (hmem (f i) (hf i (by omega))) _
          (hmem (f j) (hf j (by omega))) hxl hyl
        have e : (X (L.getD (f j) 0) + Y (L.getD (f j) 0)) -
            (X (L.getD (f i) 0) + Y (L.getD (f i) 0)) =
            (X (L.getD (f j) 0) - X (L.getD (f i) 0)) +
              (Y (L.getD (f j) 0) - Y (L.getD (f i) 0)) := by
          omega
        exact ⟨by omega, inS_of_not_inU (by omega) e hn⟩
      have hD0 : (fun i => X (L.getD (f i) 0) + Y (L.getD (f i) 0)) k' -
          (fun i => X (L.getD (f i) 0) + Y (L.getD (f i) 0)) 0 ≤ D1 := by
        dsimp only
        rcases Nat.eq_zero_or_pos k' with h0 | hpos
        · subst h0
          omega
        · obtain ⟨hxl, hyl⟩ := hc 0 k' hpos (by omega)
          obtain ⟨hD, -⟩ := h1 _ (hmem (f 0) (hf 0 (by omega))) _
            (hmem (f k') (hf k' (by omega))) hxl hyl
          omega
      exact IsAdm.succ_le_gplus_of_le hA hD0
  · intro k f hf hc
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hA : IsAdm (fun i => X (L.getD (f i) 0) + (M - Y (L.getD (f i) 0))) (k' + 1) := by
        intro i j hij hj
        dsimp only
        obtain ⟨hxl, hyl⟩ := hc i j hij hj
        have hpi := hM _ (hmem (f i) (hf i (by omega)))
        have hpj := hM _ (hmem (f j) (hf j (by omega)))
        obtain ⟨hD, hn⟩ := h2 _ (hmem (f i) (hf i (by omega))) _
          (hmem (f j) (hf j (by omega))) hxl hyl
        have e : (X (L.getD (f j) 0) + (M - Y (L.getD (f j) 0))) -
            (X (L.getD (f i) 0) + (M - Y (L.getD (f i) 0))) =
            (X (L.getD (f j) 0) - X (L.getD (f i) 0)) +
              (Y (L.getD (f i) 0) - Y (L.getD (f j) 0)) := by
          omega
        exact ⟨by omega, inS_of_not_inU (by omega) e hn⟩
      have hD0 : (fun i => X (L.getD (f i) 0) + (M - Y (L.getD (f i) 0))) k' -
          (fun i => X (L.getD (f i) 0) + (M - Y (L.getD (f i) 0))) 0 ≤ D2 := by
        dsimp only
        rcases Nat.eq_zero_or_pos k' with h0 | hpos
        · subst h0
          omega
        · obtain ⟨hxl, hyl⟩ := hc 0 k' hpos (by omega)
          have hp0 := hM _ (hmem (f 0) (hf 0 (by omega)))
          have hpk := hM _ (hmem (f k') (hf k' (by omega)))
          obtain ⟨hD, -⟩ := h2 _ (hmem (f 0) (hf 0 (by omega))) _
            (hmem (f k') (hf k' (by omega))) hxl hyl
          omega
      exact IsAdm.succ_le_gplus_of_le hA hD0

/-- Negation transported along an equation of the lengths. -/
theorem notInU_congr {a b : Nat} (h : a = b) (hn : ¬ InU (b + 2)) : ¬ InU (a + 2) := by
  subst h
  exact hn

/-- Equal partners give equal positions. -/
theorem inj_of_partner {V : Nat} {τ : Nat → Nat} (hinv : ∀ x, x < V → τ (τ x) = x) {r r' : Nat}
    (hr : r < V) (hr' : r' < V) (h : τ r = τ r') : r = r' := by
  calc r = τ (τ r) := (hinv r hr).symm
    _ = τ (τ r') := by rw [h]
    _ = r' := hinv r' hr'

/-- A long end is not a fixed point. -/
theorem isLong_ne {V m t x : Nat} {τ : Nat → Nat} (hl : isLongEnd V τ m t x = true) :
    τ x ≠ x := by
  unfold isLongEnd at hl
  rw [decide_eq_true_eq] at hl
  exact hl.1

/-- The arithmetic side condition `m + t ≤ 2 c - 4` of a long end. -/
theorem isLong_cond {V m t x : Nat} {σ : Nat → Nat} (hl : isLongEnd V σ m t x = true) :
    m + t ≤ 2 * cZone m - 4 := by
  unfold isLongEnd at hl
  rw [decide_eq_true_eq] at hl
  obtain ⟨-, hlen⟩ := hl
  unfold IsLongLen at hlen
  exact hlen.1

/-- A long end gives a chord `{p, q}` with `p < q`, `σ p = q` and the length bounds. -/
theorem exists_chord {V m t x : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (hx : x < V)
    (hl : isLongEnd V σ m t x = true) :
    ∃ p q, p < q ∧ q < V ∧ σ p = q ∧ V ≤ 2 * (q - p) + twoW m t ∧
      2 * (q - p) ≤ V + twoW m t := by
  have hne := isLong_ne hl
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨hlo, hhi⟩ := left_long (isLong_partner (hd.invol x hx) hl) h (hd.invol x hx)
    exact ⟨σ x, x, h, hx, hd.invol x hx, hlo, hhi⟩
  · obtain ⟨hlo, hhi⟩ := left_long hl h rfl
    exact ⟨x, σ x, h, hd.lt x hx, rfl, hlo, hhi⟩

section Centred

/-- The chord `(q, y)` is a far crossing of the centred chord `(a0, b0)`: it crosses it and its
short sum is at least `t + 2`. Additive form: `t + 1 + q + y < a0 + b0` for the left case and
`t + 1 + a0 + b0 < q + y` for the right case. -/
abbrev IsBl (a0 b0 t q y : Nat) : Prop :=
  (q < a0 ∧ a0 < y ∧ y < b0 ∧ t + 1 + q + y < a0 + b0) ∨
    (a0 < q ∧ q < b0 ∧ b0 < y ∧ t + 1 + a0 + b0 < q + y)

/-- The data of the centred frame: a diagram `τ` with the centred chord `(a0, b0)`. -/
structure Geo (V m t a0 b0 d0 : Nat) (τ : Nat → Nat) : Prop where
  hV : V = m + t
  ht : 1 ≤ t
  hkey : 3 * t + 3 * twoW m t + 8 ≤ m
  hWt : twoW m t ≤ t
  hd0a : V ≤ 2 * d0 + twoW m t
  hd0b : 2 * d0 ≤ V + twoW m t
  hb : b0 = a0 + d0
  hfl1 : 2 * a0 + d0 ≤ V
  hfl2 : V ≤ 2 * a0 + d0 + 1
  hbV : b0 < V
  hτa : τ a0 = b0
  hτb : τ b0 = a0
  hinv : ∀ x, x < V → τ (τ x) = x
  hlt : ∀ x, x < V → τ x < V
  hcons : Cons V τ
  hzc : ∀ n, ¬ InU n → ¬ ((2 * m + 2) / 3 ≤ n ∧ n ≤ m)
  hzp : ∀ n, ¬ InU n → ¬ (m ≤ 3 * n ∧ 2 * n ≤ m)

variable {V m t a0 b0 d0 : Nat} {τ : Nat → Nat}

/-! ### Small arithmetic lemmas (each omega call has few hypotheses). -/

theorem ar_lt_of_addV {q1 q2 V : Nat} (h : q1 + V < q2 + V) : q1 < q2 := by omega

theorem ar_nlt_V {q y V : Nat} (h : y < V) : ¬ (q + V < y) := by omega

theorem ar_addV_ne {q y V : Nat} (h : q + V = y) (hy : y < V) : False := by omega

theorem conv1 {s A Q V m : Nat} (hs : s + Q = A) (h1 : m < 2 * s + 4)
    (h2 : m + 2 * s < 2 * V + 4) : m + 2 * Q < 2 * A + 4 ∧ m + 2 * A < 2 * V + 2 * Q + 4 := by
  omega

theorem conv2 {s A Q V m : Nat} (hs : s + A = Q) (h1 : m < 2 * s + 4)
    (h2 : m + 2 * s < 2 * V + 4) : m + 2 * A < 2 * Q + 4 ∧ m + 2 * Q < 2 * V + 2 * A + 4 := by
  omega

theorem ar_s_T1 {t q y a0 b0 : Nat} (hs : t + 1 + q + y < a0 + b0) (hqa : q < a0)
    (hyb : y < b0) : t + 2 ≤ (a0 - q) + (b0 - y) := by omega

theorem ar_sum_T1 {q y a0 b0 : Nat} (hqa : q < a0) (hyb : y < b0) :
    (a0 - q) + (b0 - y) + (q + y) = a0 + b0 := by omega

theorem ar_bound_T1 {V W a0 b0 d0 q y : Nat}
    (hb : b0 = a0 + d0) (hfl1 : 2 * a0 + d0 ≤ V) (hlo : V + 2 * q ≤ 2 * y + W)
    (hqa : q < a0) (hyb : y < b0) : 2 * ((a0 - q) + (b0 - y)) ≤ V + 3 * W := by
  omega

theorem ar_n2_T1 {V q y a0 b0 : Nat} (hqa : q < a0) (hya : a0 < y) (hyb : y < b0)
    (hbV : b0 < V) : (y - a0) + (V - (b0 - q)) + 2 + ((a0 - q) + (b0 - y)) = V + 2 := by
  omega

theorem ar_s_T2 {t a0 b0 q y : Nat} (hs : t + 1 + a0 + b0 < q + y) (hqa : a0 < q)
    (hyb : b0 < y) : t + 2 ≤ (q - a0) + (y - b0) := by omega

theorem ar_sum_T2 {q y a0 b0 : Nat} (hqa : a0 < q) (hyb : b0 < y) :
    (q - a0) + (y - b0) + (a0 + b0) = q + y := by omega

theorem ar_bound_T2 {V W a0 b0 d0 q y : Nat}
    (hb : b0 = a0 + d0) (hfl2 : V ≤ 2 * a0 + d0 + 1) (hlo : V + 2 * q ≤ 2 * y + W)
    (hqa : a0 < q) (hyb : b0 < y) (hyV : y < V) :
    2 * ((q - a0) + (y - b0)) ≤ V + 3 * W := by
  omega

theorem ar_n2_T2 {V q y a0 b0 : Nat} (hqa : a0 < q) (hqb : q < b0) (hyb : b0 < y)
    (hyV : y < V) : (b0 - q) + (V - (y - a0)) + 2 + ((q - a0) + (y - b0)) = V + 2 := by
  omega

theorem ar_ya {V m t W a0 d0 q y : Nat} (hV : V = m + t) (hkey : 3 * t + 3 * W + 8 ≤ m)
    (hd0a : V ≤ 2 * d0 + W) (hfl1 : 2 * a0 + d0 ≤ V)
    (hlo : V + 2 * q ≤ 2 * y + W) : a0 < y := by
  omega

theorem ar_qb {V m t W a0 b0 d0 q y : Nat} (hV : V = m + t) (hkey : 3 * t + 3 * W + 8 ≤ m)
    (hWt : W ≤ t) (hd0a : V ≤ 2 * d0 + W) (hb : b0 = a0 + d0) (hfl2 : V ≤ 2 * a0 + d0 + 1)
    (hlo : V + 2 * q ≤ 2 * y + W) (hyV : y < V) : q < b0 := by
  omega

theorem dm_T1 {a0 b0 t q y : Nat} (hqa : q < a0) (hyb : y < b0)
    (hs : ¬ (t + 1 + q + y < a0 + b0)) :
    q + y ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q + y + (t + 1) ∧
      q + b0 ≤ a0 + y + (t + 1) ∧ a0 + y ≤ q + b0 + (t + 1) := by
  omega

theorem dm_T2 {a0 b0 t q y : Nat} (hqa : a0 < q) (hyb : b0 < y)
    (hs : ¬ (t + 1 + a0 + b0 < q + y)) :
    q + y ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q + y + (t + 1) ∧
      q + b0 ≤ a0 + y + (t + 1) ∧ a0 + y ≤ q + b0 + (t + 1) := by
  omega

theorem dm_T3 {V W t a0 b0 d0 q y : Nat} (hWt : W ≤ t) (hd0b : 2 * d0 ≤ V + W)
    (hb : b0 = a0 + d0) (hlo : V + 2 * q ≤ 2 * y + W) (hqa : a0 < q) (hyb : y < b0) :
    q + y ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q + y + (t + 1) ∧
      q + b0 ≤ a0 + y + (t + 1) ∧ a0 + y ≤ q + b0 + (t + 1) := by
  omega

theorem dm_T4 {V W t a0 b0 d0 q y : Nat} (hWt : W ≤ t) (hd0a : V ≤ 2 * d0 + W)
    (hb : b0 = a0 + d0) (hhi : 2 * y ≤ V + W + 2 * q) (hqa : q < a0) (hyb : b0 < y) :
    q + y ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q + y + (t + 1) ∧
      q + b0 ≤ a0 + y + (t + 1) ∧ a0 + y ≤ q + b0 + (t + 1) := by
  omega

theorem ar_cross_bound {a0 b0 t q1 q2 y1 y2 : Nat} (h1 : q2 + y2 ≤ a0 + b0 + (t + 1))
    (h2 : a0 + b0 ≤ q1 + y1 + (t + 1)) (hq : q1 ≤ q2) (hy : y1 ≤ y2) :
    (q2 - q1) + (y2 - y1) ≤ 2 * t + 2 := by
  omega

theorem ar_zone_cross {V q1 q2 y1 y2 : Nat} (h1 : q1 < q2) (h2 : q2 < y1) (h3 : y1 < y2)
    (h4 : y2 < V) : (y1 - q2 + (V - (y2 - q1)) + 2) + ((q2 - q1) + (y2 - y1)) = V + 2 := by
  omega

theorem ar_nest_gen {V W qo yo qi yi : Nat} (hhi : 2 * yo ≤ V + W + 2 * qo)
    (hlo : V + 2 * qi ≤ 2 * yi + W) (hq : qo ≤ qi) (hy : yi ≤ yo) :
    (qi - qo) + (yo - yi) ≤ W := by
  omega

theorem ar_cross_far_T1 {V m t A q1 q2 y1 y2 : Nat}
    (F1 : m + 2 * A < 2 * V + 2 * (q1 + y1) + 4) (F2 : m + 2 * (q2 + y2) < 2 * A + 4)
    (hV : V = m + t) (hq : q1 ≤ q2) (hy : y1 ≤ y2) (ht : 1 ≤ t) :
    (y2 - y1) + (q2 + V - (q1 + V)) ≤ 2 * t + 2 := by
  omega

theorem ar_cross_B31 {V m t A q1 q2 y1 y2 : Nat} (G1 : m + 2 * A < 2 * (q1 + y1) + 4)
    (G2 : m + 2 * (q2 + y2) < 2 * A + 4) (hV : V = m + t) (ht : 1 ≤ t) (hq : q1 ≤ y2)
    (hy : y1 ≤ q2 + V) : (y2 - q1) + (q2 + V - y1) ≤ 2 * t + 2 := by
  omega

theorem ar_cross_B44 {V m t A q1 q2 y1 y2 : Nat} (F1 : m + 2 * A < 2 * (q1 + y1) + 4)
    (F2 : m + 2 * (q2 + y2) < 2 * V + 2 * A + 4) (hV : V = m + t) (hq : q1 ≤ q2)
    (hy : y1 ≤ y2) (ht : 1 ≤ t) : (q2 - q1) + (y2 - y1) ≤ 2 * t + 2 := by
  omega

theorem ar_zone_B1 {V q1 q2 y1 y2 : Nat} (h1 : q1 < q2) (h2 : q2 < y1) (h3 : y1 < y2)
    (h4 : y2 < V) :
    (y1 - q2 + (V - (y2 - q1)) + 2) + ((y2 - y1) + (q2 + V - (q1 + V))) = V + 2 := by
  omega

theorem ar_zone_B31 {V q1 q2 y1 y2 : Nat} (h1 : q2 < q1) (h2 : q1 < y2) (h3 : y2 < y1)
    (h4 : y1 < V) : (q1 - q2) + (y1 - y2) + 2 + ((y2 - q1) + (q2 + V - y1)) = V + 2 := by
  omega

theorem ar_side_B2 {V W q1 q2 y1 y2 : Nat} (hlo1 : V + 2 * q1 ≤ 2 * y1 + W)
    (hlo2 : V + 2 * q2 ≤ 2 * y2 + W) (h2 : y1 ≤ q2) (h4 : y2 ≤ V) :
    (q2 - y1) + (q1 + V - y2) ≤ W := by
  omega

theorem ar_eq_B1 (q1 q2 y1 y2 V : Nat) :
    (y2 - y1) + (q2 + V - (q1 + V)) = q2 - q1 + (y2 - y1) := by
  omega

theorem ar_eq_nest1 (q1 q2 y1 y2 V : Nat) :
    (y2 - y1) + (q1 + V - (q2 + V)) = (q1 - q2) + (y2 - y1) := by
  omega

theorem ar_eq_B2 (q1 q2 y1 y2 V : Nat) (h1 : q1 ≤ y2) (h2 : y2 ≤ V) :
    (q2 - y1) + (q1 + V - y2) = q2 - y1 + (V - (y2 - q1)) := by
  omega

theorem ar_eq_B3 (q1 q2 y1 y2 V : Nat) (h1 : q2 ≤ y1) (h2 : y1 ≤ V) :
    (y2 - q1) + (q2 + V - y1) = (y2 - q1) + (V - (y1 - q2)) := by
  omega

theorem pa_key {V m t W a0 b0 d0 q1 q2 y1 y2 : Nat} (hV : V = m + t)
    (hkey : 3 * t + 3 * W + 8 ≤ m) (hd0a : V ≤ 2 * d0 + W) (hb : b0 = a0 + d0)
    (hD1 : q1 + y1 ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q1 + y1 + (t + 1) ∧
      q1 + b0 ≤ a0 + y1 + (t + 1) ∧ a0 + y1 ≤ q1 + b0 + (t + 1))
    (hD2 : q2 + y2 ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q2 + y2 + (t + 1) ∧
      q2 + b0 ≤ a0 + y2 + (t + 1) ∧ a0 + y2 ≤ q2 + b0 + (t + 1))
    (hy : y1 ≤ q2) : False := by
  omega

/-! ### Diamond and far lemmas -/

/-- The diamond bound: a chord of cluster A is close to `(a0, b0)`. -/
theorem diamond_of_A (G : Geo V m t a0 b0 d0 τ) {q y : Nat} (hq : q < V) (hy : τ q = y)
    (hlo : V + 2 * q ≤ 2 * y + twoW m t) (hhi : 2 * y ≤ V + twoW m t + 2 * q)
    (hA : ¬ IsBl a0 b0 t q y) :
    q + y ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q + y + (t + 1) ∧
      q + b0 ≤ a0 + y + (t + 1) ∧ a0 + y ≤ q + b0 + (t + 1) := by
  have hyV : y < V := by
    rw [← hy]
    exact G.hlt q hq
  have hi : τ y = q := by
    rw [← hy]
    exact G.hinv q hq
  obtain ⟨-, P2, P3, -⟩ := partner G.hτa G.hτb hi hy
  have hya : a0 < y := ar_ya G.hV G.hkey G.hd0a G.hfl1 hlo
  have hqb : q < b0 := ar_qb G.hV G.hkey G.hWt G.hd0a G.hb G.hfl2 hlo hyV
  rcases Nat.lt_trichotomy q a0 with hqa | hqa | hqa
  · rcases Nat.lt_trichotomy y b0 with hyb | hyb | hyb
    · exact dm_T1 hqa hyb (fun h => hA (Or.inl ⟨hqa, hya, hyb, h⟩))
    · exact absurd (P2 hyb) (Nat.ne_of_lt hqa)
    · exact dm_T4 G.hWt G.hd0a G.hb hhi hqa hyb
  · have hyb := P3 hqa
    rw [hqa, hyb]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
      Nat.le_add_right _ _⟩
  · rcases Nat.lt_trichotomy y b0 with hyb | hyb | hyb
    · exact dm_T3 G.hWt G.hd0b G.hb hlo hqa hyb
    · exact absurd (P2 hyb) (Nat.ne_of_lt hqa).symm
    · exact dm_T2 hqa hyb (fun h => hA (Or.inr ⟨hqa, hqb, hyb, h⟩))

/-- A far chord on the left of the centred chord. -/
theorem far_T1 (G : Geo V m t a0 b0 d0 τ) {q y : Nat} (hq : q < a0) (hy : τ q = y)
    (hy1 : a0 < y) (hy2 : y < b0) (hs : t + 1 + q + y < a0 + b0)
    (hlo : V + 2 * q ≤ 2 * y + twoW m t) :
    m + 2 * (q + y) < 2 * (a0 + b0) + 4 ∧ m + 2 * (a0 + b0) < 2 * V + 2 * (q + y) + 4 := by
  obtain ⟨c1, c2⟩ := G.hcons.cross q a0 y b0 hq hy1 hy2 G.hbV hy G.hτa
  obtain ⟨f1, f2⟩ := far_arith G.hV G.hkey G.hWt (ar_s_T1 hs hq hy2)
    (ar_bound_T1 G.hb G.hfl1 hlo hq hy2) rfl (ar_n2_T1 hq hy1 hy2 G.hbV)
    (G.hzp _ c1) (G.hzc _ c2) (G.hzp _ c2)
  exact conv1 (ar_sum_T1 hq hy2) f1 f2

/-- A far chord on the right of the centred chord. -/
theorem far_T2 (G : Geo V m t a0 b0 d0 τ) {q y : Nat} (hq : a0 < q) (hq2 : q < b0)
    (hy : τ q = y) (hy1 : b0 < y) (hs : t + 1 + a0 + b0 < q + y)
    (hlo : V + 2 * q ≤ 2 * y + twoW m t) :
    m + 2 * (a0 + b0) < 2 * (q + y) + 4 ∧ m + 2 * (q + y) < 2 * V + 2 * (a0 + b0) + 4 := by
  have hyV : y < V := by
    rw [← hy]
    exact G.hlt q (Nat.lt_trans hq2 G.hbV)
  obtain ⟨c1, c2⟩ := G.hcons.cross a0 q b0 y hq hq2 hy1 hyV G.hτa hy
  obtain ⟨f1, f2⟩ := far_arith G.hV G.hkey G.hWt (ar_s_T2 hs hq hy1)
    (ar_bound_T2 G.hb G.hfl2 hlo hq hy1 hyV) rfl (ar_n2_T2 hq hq2 hy1 hyV)
    (G.hzp _ c1) (G.hzc _ c2) (G.hzp _ c2)
  exact conv2 (ar_sum_T2 hq hy1) f1 f2

/-- A left end of a non-far chord, with its partner `y`. -/
abbrev PA1 (V m t a0 b0 : Nat) (τ : Nat → Nat) (q y : Nat) : Prop :=
  q < V ∧ isLongEnd V τ m t q = true ∧ q < y ∧ τ q = y ∧ ¬ IsBl a0 b0 t q y

/-- A left end of a far chord, with its partner `y`. -/
abbrev PB1 (V m t a0 b0 : Nat) (τ : Nat → Nat) (q y : Nat) : Prop :=
  q < V ∧ isLongEnd V τ m t q = true ∧ q < y ∧ τ q = y ∧ IsBl a0 b0 t q y

/-- The pair claims of cluster A. -/
theorem pairA (G : Geo V m t a0 b0 d0 τ) {q1 q2 y1 y2 : Nat} (hq12 : q1 < q2)
    (hq1V : q1 < V) (hq2V : q2 < V) (hτ1 : τ q1 = y1) (hτ2 : τ q2 = y2)
    (hlt2 : q2 < y2)
    (hhi1 : 2 * y1 ≤ V + twoW m t + 2 * q1)
    (hlo2 : V + 2 * q2 ≤ 2 * y2 + twoW m t)
    (hD1 : q1 + y1 ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q1 + y1 + (t + 1) ∧
      q1 + b0 ≤ a0 + y1 + (t + 1) ∧ a0 + y1 ≤ q1 + b0 + (t + 1))
    (hD2 : q2 + y2 ≤ a0 + b0 + (t + 1) ∧ a0 + b0 ≤ q2 + y2 + (t + 1) ∧
      q2 + b0 ≤ a0 + y2 + (t + 1) ∧ a0 + y2 ≤ q2 + b0 + (t + 1)) :
    (y1 < y2 → (q2 - q1) + (y2 - y1) ≤ t + 1 ∧ ¬ InU ((q2 - q1) + (y2 - y1) + 2)) ∧
    (y2 < y1 → (q2 - q1) + (y1 - y2) ≤ twoW m t ∧ ¬ InU ((q2 - q1) + (y1 - y2) + 2)) := by
  have hi1 : τ y1 = q1 := by
    rw [← hτ1]
    exact G.hinv q1 hq1V
  have hi2 : τ y2 = q2 := by
    rw [← hτ2]
    exact G.hinv q2 hq2V
  have hy1V : y1 < V := by
    rw [← hτ1]
    exact G.hlt q1 hq1V
  have hy2V : y2 < V := by
    rw [← hτ2]
    exact G.hlt q2 hq2V
  have key : q2 < y1 := by
    rcases Nat.lt_or_ge q2 y1 with h | h
    · exact h
    · exact (pa_key G.hV G.hkey G.hd0a G.hb hD1 hD2 h).elim
  have hne : y1 ≠ y2 := by
    intro h
    rw [h] at hi1
    exact Nat.ne_of_lt hq12 (hi1.symm.trans hi2)
  rcases Nat.lt_or_gt_of_ne hne with hl12 | hl21
  · refine ⟨fun _ => ?_, fun h => absurd h (Nat.lt_asymm hl12)⟩
    have hc := G.hcons.cross q1 q2 y1 y2 hq12 key hl12 hy2V hτ1 hτ2
    have hℓ2 := ar_cross_bound hD2.1 hD1.2.1 (Nat.le_of_lt hq12) (Nat.le_of_lt hl12)
    have hℓ : (q2 - q1) + (y2 - y1) ≤ t + 1 :=
      cross_le G.hV G.hkey hℓ2 (ar_zone_cross hq12 key hl12 hy2V) (G.hzc _ hc.2)
    exact ⟨hℓ, hc.1⟩
  · refine ⟨fun h => absurd h (Nat.lt_asymm hl21), fun _ => ?_⟩
    have hc := G.hcons.nest q1 q2 y2 y1 hq12 hlt2 hl21 hy1V hτ1 hτ2
    exact ⟨ar_nest_gen hhi1 hlo2 (Nat.le_of_lt hq12) (Nat.le_of_lt hl21), hc⟩

/-- Cluster A: the pair claims for two left ends of non-far chords. -/
theorem pairA_conj (G : Geo V m t a0 b0 d0 τ) {q1 q2 y1 y2 : Nat}
    (h1 : PA1 V m t a0 b0 τ q1 y1) (h2 : PA1 V m t a0 b0 τ q2 y2) (hq12 : q1 < q2) :
    (y1 < y2 → (q2 - q1) + (y2 - y1) ≤ t + 1 ∧ ¬ InU ((q2 - q1) + (y2 - y1) + 2)) ∧
    (y2 < y1 → (q2 - q1) + (y1 - y2) ≤ twoW m t ∧ ¬ InU ((q2 - q1) + (y1 - y2) + 2)) := by
  obtain ⟨hq1V, hl1, hlt1, hτ1, hA1⟩ := h1
  obtain ⟨hq2V, hl2, hlt2, hτ2, hA2⟩ := h2
  obtain ⟨hlo1, hhi1⟩ := long_add hl1 hlt1 hτ1
  obtain ⟨hlo2, hhi2⟩ := long_add hl2 hlt2 hτ2
  have hD1 := diamond_of_A G hq1V hτ1 hlo1 hhi1 hA1
  have hD2 := diamond_of_A G hq2V hτ2 hlo2 hhi2 hA2
  exact pairA G hq12 hq1V hq2V hτ1 hτ2 hlt2 hhi1 hlo2 hD1 hD2

/-- The first coordinate of a far chord `(q, y)`: `y` on the left of `a0`, `q` on the right. -/
def XB (a0 q y : Nat) : Nat := if q < a0 then y else q

/-- The second coordinate of a far chord `(q, y)`: `q + V` on the left of `a0`, `y` on the
right. -/
def YB (V a0 q y : Nat) : Nat := if q < a0 then q + V else y

theorem XB_lt {a0 q y : Nat} (h : q < a0) : XB a0 q y = y := by
  unfold XB
  rw [ite_eq_left h]

theorem XB_nlt {a0 q y : Nat} (h : ¬ q < a0) : XB a0 q y = q := by
  unfold XB
  rw [ite_eq_right h]

theorem YB_lt {V a0 q y : Nat} (h : q < a0) : YB V a0 q y = q + V := by
  unfold YB
  rw [ite_eq_left h]

theorem YB_nlt {V a0 q y : Nat} (h : ¬ q < a0) : YB V a0 q y = y := by
  unfold YB
  rw [ite_eq_right h]

/-- Cluster B: the pair claims for two far chords whose `XB` coordinates are ordered. -/
theorem pairB (G : Geo V m t a0 b0 d0 τ) {q1 q2 y1 y2 : Nat} (hq1V : q1 < V) (hq2V : q2 < V)
    (hτ1 : τ q1 = y1) (hτ2 : τ q2 = y2)
    (hB1 : IsBl a0 b0 t q1 y1) (hB2 : IsBl a0 b0 t q2 y2)
    (hlo1 : V + 2 * q1 ≤ 2 * y1 + twoW m t) (hhi1 : 2 * y1 ≤ V + twoW m t + 2 * q1)
    (hlo2 : V + 2 * q2 ≤ 2 * y2 + twoW m t) (hhi2 : 2 * y2 ≤ V + twoW m t + 2 * q2)
    (hX : XB a0 q1 y1 < XB a0 q2 y2) :
    (YB V a0 q1 y1 < YB V a0 q2 y2 →
        (XB a0 q2 y2 - XB a0 q1 y1) + (YB V a0 q2 y2 - YB V a0 q1 y1) ≤ t + 1 ∧
          ¬ InU ((XB a0 q2 y2 - XB a0 q1 y1) + (YB V a0 q2 y2 - YB V a0 q1 y1) + 2)) ∧
    (YB V a0 q2 y2 < YB V a0 q1 y1 →
        (XB a0 q2 y2 - XB a0 q1 y1) + (YB V a0 q1 y1 - YB V a0 q2 y2) ≤ twoW m t ∧
          ¬ InU ((XB a0 q2 y2 - XB a0 q1 y1) + (YB V a0 q1 y1 - YB V a0 q2 y2) + 2)) := by
  have hy1V : y1 < V := by
    rw [← hτ1]
    exact G.hlt q1 hq1V
  have hy2V : y2 < V := by
    rw [← hτ2]
    exact G.hlt q2 hq2V
  rcases hB1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases hB2 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · -- chord 1 and chord 2 on the left: X = y, Y = q + V
    have f1 := far_T1 G a1 hτ1 a2 a3 a4 hlo1
    have f2 := far_T1 G b1 hτ2 b2 b3 b4 hlo2
    have eX1 : XB a0 q1 y1 = y1 := XB_lt a1
    have eX2 : XB a0 q2 y2 = y2 := XB_lt b1
    have eY1 : YB V a0 q1 y1 = q1 + V := YB_lt a1
    have eY2 : YB V a0 q2 y2 = q2 + V := YB_lt b1
    simp only [eX1, eX2, eY1, eY2] at hX ⊢
    refine ⟨fun hl12 => ?_, fun hl21 => ?_⟩
    · have hq12 := ar_lt_of_addV hl12
      have hq2y1 : q2 < y1 := Nat.lt_trans b1 a2
      have hc := G.hcons.cross q1 q2 y1 y2 hq12 hq2y1 hX hy2V hτ1 hτ2
      have hℓ2 := ar_cross_far_T1 f1.2 f2.1 G.hV (Nat.le_of_lt hq12) (Nat.le_of_lt hX) G.ht
      have hℓ := cross_le G.hV G.hkey hℓ2 (ar_zone_B1 hq12 hq2y1 hX hy2V) (G.hzc _ hc.2)
      exact ⟨hℓ, notInU_congr (ar_eq_B1 q1 q2 y1 y2 V) hc.1⟩
    · have hq21 := ar_lt_of_addV hl21
      have hq1y1 : q1 < y1 := Nat.lt_trans a1 a2
      have hc := G.hcons.nest q2 q1 y1 y2 hq21 hq1y1 hX hy2V hτ2 hτ1
      have hb := ar_nest_gen hhi2 hlo1 (Nat.le_of_lt hq21) (Nat.le_of_lt hX)
      refine ⟨?_, notInU_congr (ar_eq_nest1 q1 q2 y1 y2 V) hc⟩
      rw [ar_eq_nest1 q1 q2 y1 y2 V]
      exact hb
  · -- chord 1 on the left, chord 2 on the right: X = y1 and X = q2
    have eX1 : XB a0 q1 y1 = y1 := XB_lt a1
    have eX2 : XB a0 q2 y2 = q2 := XB_nlt (Nat.lt_asymm b1)
    have eY1 : YB V a0 q1 y1 = q1 + V := YB_lt a1
    have eY2 : YB V a0 q2 y2 = y2 := YB_nlt (Nat.lt_asymm b1)
    simp only [eX1, eX2, eY1, eY2] at hX ⊢
    refine ⟨fun hl => absurd hl (ar_nlt_V hy2V), fun _ => ?_⟩
    have hq1y1 : q1 ≤ y1 := Nat.le_of_lt (Nat.lt_trans a1 a2)
    have hq1y2 : q1 ≤ y2 :=
      Nat.le_trans hq1y1 (Nat.le_trans (Nat.le_of_lt hX) (Nat.le_of_lt (Nat.lt_trans b2 b3)))
    have hc := G.hcons.side q1 y1 q2 y2 (Nat.lt_trans a1 a2) hX (Nat.lt_trans b2 b3) hy2V
      hτ1 hτ2
    refine ⟨ar_side_B2 hlo1 hlo2 (Nat.le_of_lt hX)
      (Nat.le_of_lt hy2V), notInU_congr (ar_eq_B2 q1 q2 y1 y2 V hq1y2 (Nat.le_of_lt hy2V)) hc⟩
  · -- chord 1 on the right, chord 2 on the left: X = q1 and X = y2
    have f1 := far_T2 G a1 a2 hτ1 a3 a4 hlo1
    have f2 := far_T1 G b1 hτ2 b2 b3 b4 hlo2
    have eX1 : XB a0 q1 y1 = q1 := XB_nlt (Nat.lt_asymm a1)
    have eX2 : XB a0 q2 y2 = y2 := XB_lt b1
    have eY1 : YB V a0 q1 y1 = y1 := YB_nlt (Nat.lt_asymm a1)
    have eY2 : YB V a0 q2 y2 = q2 + V := YB_lt b1
    simp only [eX1, eX2, eY1, eY2] at hX ⊢
    refine ⟨fun _ => ?_, fun hl => absurd hl (ar_nlt_V hy1V)⟩
    have hq21 : q2 < q1 := Nat.lt_trans b1 a1
    have hy21 : y2 < y1 := Nat.lt_trans b3 a3
    have hc := G.hcons.cross q2 q1 y2 y1 hq21 hX hy21 hy1V hτ2 hτ1
    have hℓ2 := ar_cross_B31 f1.1 f2.1 G.hV G.ht (Nat.le_of_lt hX)
      (Nat.le_of_lt (Nat.lt_of_lt_of_le hy1V (Nat.le_add_left V q2)))
    have hℓ := cross_le G.hV G.hkey hℓ2 (ar_zone_B31 hq21 hX hy21 hy1V) (G.hzc _ hc.1)
    have hq2y1 : q2 ≤ y1 := Nat.le_of_lt (Nat.lt_trans hq21 (Nat.lt_trans hX hy21))
    exact ⟨hℓ, notInU_congr (ar_eq_B3 q1 q2 y1 y2 V hq2y1 (Nat.le_of_lt hy1V)) hc.2⟩
  · -- both chords on the right: X = q, Y = right end
    have f1 := far_T2 G a1 a2 hτ1 a3 a4 hlo1
    have f2 := far_T2 G b1 b2 hτ2 b3 b4 hlo2
    have eX1 : XB a0 q1 y1 = q1 := XB_nlt (Nat.lt_asymm a1)
    have eX2 : XB a0 q2 y2 = q2 := XB_nlt (Nat.lt_asymm b1)
    have eY1 : YB V a0 q1 y1 = y1 := YB_nlt (Nat.lt_asymm a1)
    have eY2 : YB V a0 q2 y2 = y2 := YB_nlt (Nat.lt_asymm b1)
    simp only [eX1, eX2, eY1, eY2] at hX ⊢
    refine ⟨fun hl12 => ?_, fun hl21 => ?_⟩
    · have hq2y1 : q2 < y1 := Nat.lt_trans b2 a3
      have hc := G.hcons.cross q1 q2 y1 y2 hX hq2y1 hl12 hy2V hτ1 hτ2
      have hℓ2 := ar_cross_B44 f1.1 f2.2 G.hV (Nat.le_of_lt hX) (Nat.le_of_lt hl12) G.ht
      have hℓ := cross_le G.hV G.hkey hℓ2 (ar_zone_cross hX hq2y1 hl12 hy2V) (G.hzc _ hc.2)
      exact ⟨hℓ, hc.1⟩
    · have hq2y2 : q2 < y2 := Nat.lt_trans b2 b3
      have hc := G.hcons.nest q1 q2 y2 y1 hX hq2y2 hl21 hy1V hτ1 hτ2
      exact ⟨ar_nest_gen hhi1 hlo2 (Nat.le_of_lt hX) (Nat.le_of_lt hl21), hc⟩

/-- The first coordinate of a far chord determines the chord (cluster B). -/
theorem XB_inj (hinv : ∀ x, x < V → τ (τ x) = x) {q1 q2 y1 y2 : Nat} (hq1 : q1 < V)
    (hq2 : q2 < V) (hτ1 : τ q1 = y1) (hτ2 : τ q2 = y2)
    (hB1 : IsBl a0 b0 t q1 y1) (hB2 : IsBl a0 b0 t q2 y2)
    (h : XB a0 q1 y1 = XB a0 q2 y2) : q1 = q2 := by
  have i1 : τ y1 = q1 := by
    rw [← hτ1]
    exact hinv q1 hq1
  have i2 : τ y2 = q2 := by
    rw [← hτ2]
    exact hinv q2 hq2
  rcases hB1 with ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3, -⟩ <;>
    rcases hB2 with ⟨b1, b2, b3, -⟩ | ⟨b1, b2, b3, -⟩
  · rw [XB_lt a1, XB_lt b1] at h
    calc q1 = τ (τ q1) := (hinv q1 hq1).symm
      _ = τ (τ q2) := by rw [hτ1, hτ2, h]
      _ = q2 := hinv q2 hq2
  · rw [XB_lt a1, XB_nlt (Nat.lt_asymm b1)] at h
    have e2 : τ q2 = q1 := by
      rw [← h]
      exact i1
    have chain : q1 < y2 := Nat.lt_trans (Nat.lt_trans (Nat.lt_trans a1 b1) b2) b3
    exact absurd (hτ2.symm.trans e2).symm (Nat.ne_of_lt chain)
  · rw [XB_nlt (Nat.lt_asymm a1), XB_lt b1] at h
    have e1 : y1 = q2 := by
      rw [← hτ1, h]
      exact i2
    have chain : q2 < y1 := Nat.lt_trans (Nat.lt_trans (Nat.lt_trans b1 a1) a2) a3
    exact absurd e1.symm (Nat.ne_of_lt chain)
  · rw [XB_nlt (Nat.lt_asymm a1), XB_nlt (Nat.lt_asymm b1)] at h
    exact h

/-- The second coordinate of a far chord determines the chord (cluster B). -/
theorem YB_inj (hinv : ∀ x, x < V → τ (τ x) = x) {q1 q2 y1 y2 : Nat} (hq1 : q1 < V)
    (hq2 : q2 < V) (hτ1 : τ q1 = y1) (hτ2 : τ q2 = y2) (hy1 : y1 < V) (hy2 : y2 < V)
    (hB1 : IsBl a0 b0 t q1 y1) (hB2 : IsBl a0 b0 t q2 y2)
    (h : YB V a0 q1 y1 = YB V a0 q2 y2) : q1 = q2 := by
  rcases hB1 with ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3, -⟩ <;>
    rcases hB2 with ⟨b1, b2, b3, -⟩ | ⟨b1, b2, b3, -⟩
  · rw [YB_lt a1, YB_lt b1] at h
    exact Nat.add_right_cancel h
  · rw [YB_lt a1, YB_nlt (Nat.lt_asymm b1)] at h
    exact (ar_addV_ne h hy2).elim
  · rw [YB_nlt (Nat.lt_asymm a1), YB_lt b1] at h
    exact (ar_addV_ne h.symm hy1).elim
  · rw [YB_nlt (Nat.lt_asymm a1), YB_nlt (Nat.lt_asymm b1)] at h
    calc q1 = τ (τ q1) := (hinv q1 hq1).symm
      _ = τ (τ q2) := by rw [hτ1, hτ2, h]
      _ = q2 := hinv q2 hq2

/-- Cluster A, class AX: left ends of the non-far chords. -/
abbrev PAX (V m t a0 b0 : Nat) (τ : Nat → Nat) (p : Nat) : Prop :=
  isLongEnd V τ m t p = true ∧ p < τ p ∧ ¬ IsBl a0 b0 t p (τ p)

/-- Cluster B, class BX: left ends of the far chords. -/
abbrev PBX (V m t a0 b0 : Nat) (τ : Nat → Nat) (p : Nat) : Prop :=
  isLongEnd V τ m t p = true ∧ p < τ p ∧ IsBl a0 b0 t p (τ p)

/-- Cluster A, class AY: right ends of the non-far chords. -/
abbrev PAY (V m t a0 b0 : Nat) (τ : Nat → Nat) (p : Nat) : Prop :=
  isLongEnd V τ m t p = true ∧ τ p < p ∧ ¬ IsBl a0 b0 t (τ p) p

/-- Cluster B, class BY: right ends of the far chords. -/
abbrev PBY (V m t a0 b0 : Nat) (τ : Nat → Nat) (p : Nat) : Prop :=
  isLongEnd V τ m t p = true ∧ τ p < p ∧ IsBl a0 b0 t (τ p) p

theorem count_AX (G : Geo V m t a0 b0 d0 τ) :
    (List.range V).countP (fun p => decide (PAX V m t a0 b0 τ p)) ≤
      gplus (t + 1) * gplus (twoW m t) := by
  rw [List.countP_eq_length_filter]
  refine prod_bound (D1 := t + 1) (D2 := twoW m t)
    ((List.range V).filter (fun p => decide (PAX V m t a0 b0 τ p)))
    (List.Pairwise.filter _ List.nodup_range) (fun p => p) τ V ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    exact Nat.le_of_lt (G.hlt p hp.1)
  · intro p _ q _ h
    exact h
  · intro p hp q hq h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    calc p = τ (τ p) := (G.hinv p hp.1).symm
      _ = τ (τ q) := by rw [h]
      _ = q := G.hinv q hq.1
  · intro p hp q hq hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpA⟩ := hp.2
    obtain ⟨hql, hqlt, hqA⟩ := hq.2
    exact (pairA_conj G (q1 := p) (q2 := q) (y1 := τ p) (y2 := τ q)
      ⟨hp.1, hpl, hplt, rfl, hpA⟩ ⟨hq.1, hql, hqlt, rfl, hqA⟩ hpq1).1 hpq2
  · intro p hp q hq hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpA⟩ := hp.2
    obtain ⟨hql, hqlt, hqA⟩ := hq.2
    exact (pairA_conj G (q1 := p) (q2 := q) (y1 := τ p) (y2 := τ q)
      ⟨hp.1, hpl, hplt, rfl, hpA⟩ ⟨hq.1, hql, hqlt, rfl, hqA⟩ hpq1).2 hpq2

theorem count_AY (G : Geo V m t a0 b0 d0 τ) :
    (List.range V).countP (fun p => decide (PAY V m t a0 b0 τ p)) ≤
      gplus (t + 1) * gplus (twoW m t) := by
  rw [List.countP_eq_length_filter]
  refine prod_bound (D1 := t + 1) (D2 := twoW m t)
    ((List.range V).filter (fun p => decide (PAY V m t a0 b0 τ p)))
    (List.Pairwise.filter _ List.nodup_range) (fun p => τ p) (fun p => p) V ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    exact Nat.le_of_lt hp.1
  · intro p hp q hq h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    exact inj_of_partner G.hinv hp.1 hq.1 h
  · intro p _ q _ h
    exact h
  · intro p hp q hq hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpA⟩ := hp.2
    obtain ⟨hql, hqlt, hqA⟩ := hq.2
    exact (pairA_conj G (q1 := τ p) (q2 := τ q) (y1 := p) (y2 := q)
      ⟨G.hlt p hp.1, isLong_partner (G.hinv p hp.1) hpl, hplt, G.hinv p hp.1, hpA⟩
      ⟨G.hlt q hq.1, isLong_partner (G.hinv q hq.1) hql, hqlt, G.hinv q hq.1, hqA⟩
      hpq1).1 hpq2
  · intro p hp q hq hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpA⟩ := hp.2
    obtain ⟨hql, hqlt, hqA⟩ := hq.2
    exact (pairA_conj G (q1 := τ p) (q2 := τ q) (y1 := p) (y2 := q)
      ⟨G.hlt p hp.1, isLong_partner (G.hinv p hp.1) hpl, hplt, G.hinv p hp.1, hpA⟩
      ⟨G.hlt q hq.1, isLong_partner (G.hinv q hq.1) hql, hqlt, G.hinv q hq.1, hqA⟩
      hpq1).2 hpq2

theorem count_BX (G : Geo V m t a0 b0 d0 τ) :
    (List.range V).countP (fun p => decide (PBX V m t a0 b0 τ p)) ≤
      gplus (t + 1) * gplus (twoW m t) := by
  rw [List.countP_eq_length_filter]
  refine prod_bound (D1 := t + 1) (D2 := twoW m t)
    ((List.range V).filter (fun p => decide (PBX V m t a0 b0 τ p)))
    (List.Pairwise.filter _ List.nodup_range) (fun p => XB a0 p (τ p))
    (fun p => YB V a0 p (τ p)) (2 * V) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    have := G.hlt p hp.1
    unfold YB
    split <;> omega
  · intro p hp q hq h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpB⟩ := hp.2
    obtain ⟨hql, hqlt, hqB⟩ := hq.2
    exact XB_inj G.hinv hp.1 hq.1 rfl rfl hpB hqB h
  · intro p hp q hq h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpB⟩ := hp.2
    obtain ⟨hql, hqlt, hqB⟩ := hq.2
    exact YB_inj G.hinv hp.1 hq.1 rfl rfl (G.hlt p hp.1) (G.hlt q hq.1) hpB hqB h
  · intro p hp q hq hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpB⟩ := hp.2
    obtain ⟨hql, hqlt, hqB⟩ := hq.2
    obtain ⟨hlo1, hhi1⟩ := long_add hpl hplt rfl
    obtain ⟨hlo2, hhi2⟩ := long_add hql hqlt rfl
    exact (pairB G hp.1 hq.1 rfl rfl hpB hqB hlo1 hhi1 hlo2 hhi2 hpq1).1 hpq2
  · intro p hp q hq hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp hq
    obtain ⟨hpl, hplt, hpB⟩ := hp.2
    obtain ⟨hql, hqlt, hqB⟩ := hq.2
    obtain ⟨hlo1, hhi1⟩ := long_add hpl hplt rfl
    obtain ⟨hlo2, hhi2⟩ := long_add hql hqlt rfl
    exact (pairB G hp.1 hq.1 rfl rfl hpB hqB hlo1 hhi1 hlo2 hhi2 hpq1).2 hpq2

theorem count_BY (G : Geo V m t a0 b0 d0 τ) :
    (List.range V).countP (fun p => decide (PBY V m t a0 b0 τ p)) ≤
      gplus (t + 1) * gplus (twoW m t) := by
  rw [List.countP_eq_length_filter]
  refine prod_bound (D1 := t + 1) (D2 := twoW m t)
    ((List.range V).filter (fun p => decide (PBY V m t a0 b0 τ p)))
    (List.Pairwise.filter _ List.nodup_range) (fun r => XB a0 (τ r) r)
    (fun r => YB V a0 (τ r) r) (2 * V) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
    have := G.hlt r hr.1
    unfold YB
    split <;> omega
  · intro r hr r' hr' h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr hr'
    obtain ⟨hrl, hrlt, hrB⟩ := hr.2
    obtain ⟨hrl', hrlt', hrB'⟩ := hr'.2
    have hc : τ r = τ r' := XB_inj G.hinv (G.hlt r hr.1) (G.hlt r' hr'.1)
      (G.hinv r hr.1) (G.hinv r' hr'.1) hrB hrB' h
    exact inj_of_partner G.hinv hr.1 hr'.1 hc
  · intro r hr r' hr' h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr hr'
    obtain ⟨hrl, hrlt, hrB⟩ := hr.2
    obtain ⟨hrl', hrlt', hrB'⟩ := hr'.2
    have hc : τ r = τ r' := YB_inj G.hinv (G.hlt r hr.1) (G.hlt r' hr'.1)
      (G.hinv r hr.1) (G.hinv r' hr'.1) hr.1 hr'.1 hrB hrB' h
    exact inj_of_partner G.hinv hr.1 hr'.1 hc
  · intro r hr r' hr' hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr hr'
    obtain ⟨hrl, hrlt, hrB⟩ := hr.2
    obtain ⟨hrl', hrlt', hrB'⟩ := hr'.2
    obtain ⟨hlo1, hhi1⟩ := long_add (isLong_partner (G.hinv r hr.1) hrl) hrlt (G.hinv r hr.1)
    obtain ⟨hlo2, hhi2⟩ :=
      long_add (isLong_partner (G.hinv r' hr'.1) hrl') hrlt' (G.hinv r' hr'.1)
    exact (pairB G (G.hlt r hr.1) (G.hlt r' hr'.1) (G.hinv r hr.1) (G.hinv r' hr'.1)
      hrB hrB' hlo1 hhi1 hlo2 hhi2 hpq1).1 hpq2
  · intro r hr r' hr' hpq1 hpq2
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr hr'
    obtain ⟨hrl, hrlt, hrB⟩ := hr.2
    obtain ⟨hrl', hrlt', hrB'⟩ := hr'.2
    obtain ⟨hlo1, hhi1⟩ := long_add (isLong_partner (G.hinv r hr.1) hrl) hrlt (G.hinv r hr.1)
    obtain ⟨hlo2, hhi2⟩ :=
      long_add (isLong_partner (G.hinv r' hr'.1) hrl') hrlt' (G.hinv r' hr'.1)
    exact (pairB G (G.hlt r hr.1) (G.hlt r' hr'.1) (G.hinv r hr.1) (G.hinv r' hr'.1)
      hrB hrB' hlo1 hhi1 hlo2 hhi2 hpq1).2 hpq2

/-- Each long end is in one of the four classes. -/
theorem cover_classes {x : Nat}
    (hl : isLongEnd V τ m t x = true) :
    PAX V m t a0 b0 τ x ∨ PBX V m t a0 b0 τ x ∨ PAY V m t a0 b0 τ x ∨ PBY V m t a0 b0 τ x := by
  have hne := isLong_ne hl
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · by_cases hB : IsBl a0 b0 t (τ x) x
    · exact Or.inr (Or.inr (Or.inr ⟨hl, h, hB⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hl, h, hB⟩))
  · by_cases hB : IsBl a0 b0 t x (τ x)
    · exact Or.inr (Or.inl ⟨hl, h, hB⟩)
    · exact Or.inl ⟨hl, h, hB⟩

/-- The centred count: the long ends of a centred diagram number at most `4 G`. -/
theorem centred (G : Geo V m t a0 b0 d0 τ) :
    (List.range V).countP (fun x => isLongEnd V τ m t x) ≤
      4 * (gplus (t + 1) * gplus (twoW m t)) := by
  have hc := countP_le_four (List.range V) (fun x => isLongEnd V τ m t x)
    (fun p => decide (PAX V m t a0 b0 τ p)) (fun p => decide (PBX V m t a0 b0 τ p))
    (fun p => decide (PAY V m t a0 b0 τ p)) (fun p => decide (PBY V m t a0 b0 τ p)) ?_
  · have h1 := count_AX G
    have h2 := count_BX G
    have h3 := count_AY G
    have h4 := count_BY G
    omega
  · intro x _ hl
    simp only [decide_eq_true_eq]
    exact cover_classes (a0 := a0) (b0 := b0) hl

end Centred

end Long

/-- The number of ends of long chords (source Corollary 3.8, with the product bound). -/
theorem Setting.long_main {V m t : Nat} {σ : Nat → Nat} (h : Setting V m t σ) :
    (List.range V).countP (fun x => isLongEnd V σ m t x) ≤
      4 * (gplus (t + 1) * gplus (twoW m t)) := by
  by_cases h0 : (List.range V).countP (fun x => isLongEnd V σ m t x) = 0
  · omega
  obtain ⟨x0, hx0, hlx0⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h0)
  have hx0V : x0 < V := List.mem_range.1 hx0
  obtain ⟨p, q, hpq, hqV, hσp, hlo, hhi⟩ := Long.exists_chord h.diag hx0V hlx0
  have hcond := Long.isLong_cond hlx0
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = q - p := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = (V - d0) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc1, hc2⟩ : ∃ c, (a0 ≤ p → c = p - a0) ∧ (p < a0 → c = p + V - a0) := by
    by_cases hap : a0 ≤ p
    · exact ⟨p - a0, fun _ => rfl, fun h' => absurd h' (by omega)⟩
    · exact ⟨p + V - a0, fun h' => absurd h' hap, fun _ => rfl⟩
  have hcV : c < V := by
    by_cases hap : a0 ≤ p
    · have := hc1 hap
      omega
    · have := hc2 (by omega)
      omega
  have hτd : IsDiagram V (Erdos64.rot V σ c) := rot_isDiagram hcV h.diag
  have hτa : Erdos64.rot V σ c a0 = a0 + d0 :=
    Long.rot_centre (by omega) (by omega) hc1 hc2 (by omega) (by omega)
  have ha0V : a0 < V := by omega
  have hτb : Erdos64.rot V σ c (a0 + d0) = a0 := by
    have := hτd.invol a0 ha0V
    rw [hτa] at this
    exact this
  have hG : Long.Geo V m t a0 (a0 + d0) d0 (Erdos64.rot V σ c) :=
    { hV := h.hV
      ht := h.ht
      hkey := three_mul_twoW_le h.hmt hcond
      hWt := twoW_le m t
      hd0a := by omega
      hd0b := by omega
      hb := rfl
      hfl1 := by omega
      hfl2 := by omega
      hbV := by omega
      hτa := hτa
      hτb := hτb
      hinv := hτd.invol
      hlt := hτd.lt
      hcons := h.cons c hcV
      hzc := fun n hn => Long.zone_c_not h.hm hn
      hzp := fun n hn => Long.zone_p_not h.hm hn }
  have hmain := Long.centred hG
  have hcount : (List.range V).countP (fun x => isLongEnd V (Erdos64.rot V σ c) m t x) =
      (List.range V).countP (fun x => isLongEnd V σ m t x) := by
    rw [← countP_addMod (fun y => isLongEnd V σ m t y) hcV]
    apply List.countP_congr
    intro x hx
    rw [isLongEnd_rot hcV h.diag (List.mem_range.1 hx)]
  rw [hcount] at hmain
  exact hmain

end Erdos64
