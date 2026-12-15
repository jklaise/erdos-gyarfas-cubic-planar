/-
Erdős Problem 64 for cubic planar graphs: the star rows K553 and K3336 at faces of length 9 (agent R10F,
2026-12-04). Replaces the failed first attempt `R10FTrees9.lean` (the lemma `Finset.exists_ne_of_one_lt_card`
has the name `Finset.exists_mem_ne` in this Mathlib); the rest is unchanged.
-/
module

public import Erdos64.Planar.Top.R10FTList9
public import Erdos64.Planar.Top.R10FTrees11

/-!
# The star rows at length 9 (`treeRows9`)

Let `f` be a face of length `9` and `R ⊆ Π_f` a family with disjoint paths. As at lengths 10 and 11
(`R10FTrees10.lean`, `R10FTrees11.lean`), take `D = c₀.d₀`; the row `j` of `c ∈ R` is the face across the edge
`offOf D c + j` of `f`, at a position at most `7`. A `3`-row of `R` that is not a `3`-row next to the row `z` in the
type of `z` sits at distance at least `2` from `z` (`row_sep` across clusters; positions inside one type), so its
face is not adjacent to the face of `z` (`tri_adj_pos`). Stars around `f` (`item22_one`, `m = 4`):

* K553: two `5`-rows `z₁ ≠ z₂` and a `3`-row next to neither: `9 + 3 + 5 + 5 = 22 = 2·3 + 16` (`star3`; `5`-faces
  are not adjacent, `item23_two`). With `c3 z₁ ≤ a` and `c3 z₂ ≤ b`, `a + b + 1` `3`-rows give such a `3`-row.
* K3336: a `6`-row `z` and three `3`-rows not next to it: `9 + 3·3 + 6 = 24 = 2·4 + 16` (`star4`). With `c3 z ≤ b`,
  `b + 3` `3`-rows give three such `3`-rows.

`treeRows9` states the eight cases that the count check of `R10FEnum9.lean` uses, with the row counts of the keys
of `allowed9` (`rows_data9`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Row counts of the keys at length 9 -/

/-- The number of `3`-rows. -/
def t39 : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 4 => 2 | 5 => 1 | 7 => 2 | 8 => 2 | 11 => 1 | 12 => 1 | 21 => 1
  | _ => 0

/-- The number of `5`-rows with `c3 ≤ 0`. -/
def f509 : ℕ → ℕ
  | 3 => 1 | 12 => 1
  | _ => 0

/-- The number of `5`-rows with `c3 ≤ 1`. -/
def f519 : ℕ → ℕ
  | 2 => 1 | 3 => 1 | 8 => 1 | 12 => 1 | 21 => 1
  | _ => 0

/-- The number of `5`-rows with `c3 ≤ 2`. -/
def f529 : ℕ → ℕ
  | 2 => 1 | 3 => 1 | 4 => 1 | 8 => 1 | 12 => 1 | 21 => 1
  | _ => 0

/-- The number of `6`-rows with `c3 ≤ 0`. -/
def s609 : ℕ → ℕ
  | 22 => 2 | 36 => 2
  | _ => 0

/-- The number of `6`-rows with `c3 ≤ 1`. -/
def s619 : ℕ → ℕ
  | 5 => 2 | 7 => 2 | 8 => 1 | 11 => 1 | 12 => 1 | 22 => 2 | 36 => 2
  | _ => 0

theorem rows_data9 : ∀ k ∈ allowed9, ∀ m : Bool,
    S1315.rowChkP (Tree.tdxKeyT k m) ∧ (rowsOf (Tree.tdxKeyT k m) 3).card = t39 k ∧
    (rowsC (Tree.tdxKeyT k m) 5 0).card = f509 k ∧ (rowsC (Tree.tdxKeyT k m) 5 1).card = f519 k ∧
    (rowsC (Tree.tdxKeyT k m) 5 2).card = f529 k ∧ (rowsC (Tree.tdxKeyT k m) 6 0).card = s609 k ∧
    (rowsC (Tree.tdxKeyT k m) 6 1).card = s619 k := by
  decide +kernel

/-- The row data of a cluster with an allowed key at length 9. -/
theorem key_rows9 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c ∈ allowed9) :
    S1315.rowChkP c.T ∧ (rowsOf c.T 3).card = t39 (keyOf c) ∧
    (rowsC c.T 5 0).card = f509 (keyOf c) ∧ (rowsC c.T 5 1).card = f519 (keyOf c) ∧
    (rowsC c.T 5 2).card = f529 (keyOf c) ∧ (rowsC c.T 6 0).card = s609 (keyOf c) ∧
    (rowsC c.T 6 1).card = s619 (keyOf c) := by
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  have h := rows_data9 (keyOf c) hk m
  rw [← hm] at h
  exact h

/-! ### Positions -/

/-- The data of a row of a member of `R` at length 9 (as `row_facts` at length 10). -/
theorem row_facts9 {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f)
    (hL : H.ρ.faceLen f = 9) (c₀ : Cluster H f) (hD0 : D = c₀.d₀) (c : Cluster H f)
    (hcc : c ≠ c₀ → ∀ x ∈ c.pathVerts, x ∉ c₀.pathVerts) (hchk : S1315.rowChkP c.T) {s j : ℕ}
    (hj : j ∈ rowsOf c.T s) :
    j + 1 < c.T.path.length ∧ offOf D c + j + 2 ≤ 9 ∧ H.ρ.faceLen (H.ρ.nbr D (offOf D c + j)) = s ∧
      H.FaceAdj (H.ρ.nbr D (offOf D c + j)) (H.ρ.face D) := by
  unfold rowsOf at hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  have hj1 : j + 1 < c.T.path.length := by omega
  refine ⟨hj1, ?_, ?_, S12.faceAdj_nbr H D _⟩
  · have h := off_add_le c₀ c hcc
    rw [← hD0] at h
    omega
  · rw [← nbr_off H D hD c j, S1315.nbr_len_row c hchk j hj1]
    exact hj.2

/-! ### The star rows -/

/-- **The star rows at length 9** (K553 for `(a, b)` = 00, 01, 02, 11, 12, 22 and K3336 for `b` = 0, 1). -/
theorem treeRows9 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 9)
    (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :
    (1 ≤ ∑ c ∈ R, f509 (keyOf c) → 2 ≤ ∑ c ∈ R, f509 (keyOf c) → 1 ≤ ∑ c ∈ R, t39 (keyOf c) → False) ∧
    (1 ≤ ∑ c ∈ R, f509 (keyOf c) → 2 ≤ ∑ c ∈ R, f519 (keyOf c) → 2 ≤ ∑ c ∈ R, t39 (keyOf c) → False) ∧
    (1 ≤ ∑ c ∈ R, f509 (keyOf c) → 2 ≤ ∑ c ∈ R, f529 (keyOf c) → 3 ≤ ∑ c ∈ R, t39 (keyOf c) → False) ∧
    (1 ≤ ∑ c ∈ R, f519 (keyOf c) → 2 ≤ ∑ c ∈ R, f519 (keyOf c) → 3 ≤ ∑ c ∈ R, t39 (keyOf c) → False) ∧
    (1 ≤ ∑ c ∈ R, f519 (keyOf c) → 2 ≤ ∑ c ∈ R, f529 (keyOf c) → 4 ≤ ∑ c ∈ R, t39 (keyOf c) → False) ∧
    (1 ≤ ∑ c ∈ R, f529 (keyOf c) → 2 ≤ ∑ c ∈ R, f529 (keyOf c) → 5 ≤ ∑ c ∈ R, t39 (keyOf c) → False) ∧
    (1 ≤ ∑ c ∈ R, s609 (keyOf c) → 3 ≤ ∑ c ∈ R, t39 (keyOf c) → False) ∧
    (1 ≤ ∑ c ∈ R, s619 (keyOf c) → 4 ≤ ∑ c ∈ R, t39 (keyOf c) → False) := by
  classical
  have hrw := fun c : Cluster H (H.ρ.face d₀) => key_rows9 c (keyOf_mem9 H hf c)
  have h3 : ∑ c ∈ R, t39 (keyOf c) = (R.sigma (fun c => rowsOf c.T 3)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.1.symm)
  have h50 : ∑ c ∈ R, f509 (keyOf c) = (R.sigma (fun c => rowsC c.T 5 0)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.1.symm)
  have h51 : ∑ c ∈ R, f519 (keyOf c) = (R.sigma (fun c => rowsC c.T 5 1)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.1.symm)
  have h52 : ∑ c ∈ R, f529 (keyOf c) = (R.sigma (fun c => rowsC c.T 5 2)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.2.1.symm)
  have h60 : ∑ c ∈ R, s609 (keyOf c) = (R.sigma (fun c => rowsC c.T 6 0)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.2.2.1.symm)
  have h61 : ∑ c ∈ R, s619 (keyOf c) = (R.sigma (fun c => rowsC c.T 6 1)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.2.2.2.symm)
  rcases R.eq_empty_or_nonempty with h0 | ⟨c₀, hc₀⟩
  · subst h0
    simp
  set D := c₀.d₀ with hD0
  have hD : H.ρ.face D = H.ρ.face d₀ := c₀.face_d₀
  have hLD : H.ρ.faceLen (H.ρ.face D) = 9 := by rw [hD]; exact hf
  have hne : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have h3D : 3 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  have hfact : ∀ s (x : (_ : Cluster H (H.ρ.face d₀)) × ℕ), x ∈ R.sigma (fun c => rowsOf c.T s) →
      x.2 + 1 < x.1.T.path.length ∧ offOf D x.1 + x.2 + 2 ≤ 9 ∧
        H.ρ.faceLen (H.ρ.nbr D (offOf D x.1 + x.2)) = s ∧
        H.FaceAdj (H.ρ.nbr D (offOf D x.1 + x.2)) (H.ρ.face D) := by
    intro s x hx
    rw [Finset.mem_sigma] at hx
    exact row_facts9 D hD hf c₀ hD0 x.1 (fun h' => hdisj x.1 hx.1 c₀ hc₀ h') (hrw x.1).1 hx.2
  have hsepx : ∀ s s' (x y : (_ : Cluster H (H.ρ.face d₀)) × ℕ), x ∈ R.sigma (fun c => rowsOf c.T s) →
      y ∈ R.sigma (fun c => rowsOf c.T s') → x ≠ y → offOf D x.1 + x.2 ≠ offOf D y.1 + y.2 := by
    intro s s' x y hx hy hxy
    have hx' := hfact s x hx
    have hy' := hfact s' y hy
    rw [Finset.mem_sigma] at hx hy
    by_cases h1 : x.1 = y.1
    · intro hpos
      apply hxy
      have h2 : x.2 = y.2 := by
        rw [h1] at hpos
        omega
      exact Sigma.ext h1 (heq_of_eq h2)
    · have hs := row_sep D hD x.1 y.1 (hdisj x.1 hx.1 y.1 hy.1 h1) hx'.1 hy'.1
      omega
  have hface_ne : ∀ p q, p + 2 ≤ 9 → q + 2 ≤ 9 → p ≠ q → H.ρ.nbr D p ≠ H.ρ.nbr D q := by
    intro p q hp hq hpq
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact nbr_ne_of_lt H D h3D hne h (by omega)
    · exact (nbr_ne_of_lt H D h3D hne h (by omega)).symm
  have hna3 : ∀ p q, p + 2 ≤ 9 → q + 2 ≤ 9 → (p + 2 ≤ q ∨ q + 2 ≤ p) →
      H.ρ.faceLen (H.ρ.nbr D p) = 3 → ¬ H.FaceAdj (H.ρ.nbr D p) (H.ρ.nbr D q) := by
    intro p q hp hq hsep hT hadj
    have := tri_adj_pos H D hne (by omega) (by omega) (by omega) hT h3D hadj
    omega
  have hnf : ∀ p, H.ρ.nbr D p ≠ H.ρ.face D := fun p h => S12.nbr_ne_face' H D p h.symm
  have hlen_ne : ∀ a b : H.ρ.Face, H.ρ.faceLen a ≠ H.ρ.faceLen b → a ≠ b := fun a b h e => h (by rw [e])
  -- a `3`-row that is not next to the row `z` in its type sits at distance at least `2`
  have hfar : ∀ s (z x : (_ : Cluster H (H.ρ.face d₀)) × ℕ), s ≠ 3 →
      z ∈ R.sigma (fun c => rowsOf c.T s) → x ∈ R.sigma (fun c => rowsOf c.T 3) →
      ¬(x.1 = z.1 ∧ (x.2 + 1 = z.2 ∨ z.2 + 1 = x.2)) →
      (offOf D x.1 + x.2 + 2 ≤ offOf D z.1 + z.2 ∨ offOf D z.1 + z.2 + 2 ≤ offOf D x.1 + x.2) := by
    intro s z x hs hz hx hnn
    have hz' := hfact s z hz
    have hx' := hfact 3 x hx
    rw [Finset.mem_sigma] at hz hx
    by_cases h1 : x.1 = z.1
    · have hadj : ¬(x.2 + 1 = z.2 ∨ z.2 + 1 = x.2) := fun h => hnn ⟨h1, h⟩
      have hx3 : x.1.T.rowSizes.getD x.2 0 = 3 := by
        have hm := hx.2
        unfold rowsOf at hm
        exact (Finset.mem_filter.1 hm).2
      have hzs : z.1.T.rowSizes.getD z.2 0 = s := by
        have hm := hz.2
        unfold rowsOf at hm
        exact (Finset.mem_filter.1 hm).2
      have hne2 : x.2 ≠ z.2 := by
        intro h2
        rw [h1, h2] at hx3
        exact hs (hzs.symm.trans hx3)
      rw [h1]
      omega
    · exact row_sep D hD x.1 z.1 (hdisj x.1 hx.1 z.1 hz.1 h1) hx'.1 hz'.1
  -- the `3`-rows next to `z` in its type number at most `c3`
  have hnear : ∀ z : (_ : Cluster H (H.ρ.face d₀)) × ℕ,
      ((R.sigma (fun c => rowsOf c.T 3)).filter
        (fun x => x.1 = z.1 ∧ (x.2 + 1 = z.2 ∨ z.2 + 1 = x.2))).card ≤ c3 z.1.T z.2 := by
    intro z
    unfold c3
    apply Finset.card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      obtain ⟨hxA, h1, h2⟩ := hx
      rw [Finset.mem_sigma] at hxA
      refine ⟨?_, h2⟩
      rw [← h1]
      exact hxA.2
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Sigma.ext (hx.2.1.trans hy.2.1.symm) (heq_of_eq hxy)
  -- K553: two `5`-rows and a `3`-row next to neither: star `9 + 3 + 5 + 5 = 22`
  have kill55 : ∀ z₁ ∈ R.sigma (fun c => rowsOf c.T 5), ∀ z₂ ∈ R.sigma (fun c => rowsOf c.T 5), z₁ ≠ z₂ →
      c3 z₁.1.T z₁.2 + c3 z₂.1.T z₂.2 + 1 ≤ (R.sigma (fun c => rowsOf c.T 3)).card → False := by
    intro z₁ hz₁ z₂ hz₂ hz12 hk
    have hnear2 : ((R.sigma (fun c => rowsOf c.T 3)).filter
        (fun x => (x.1 = z₁.1 ∧ (x.2 + 1 = z₁.2 ∨ z₁.2 + 1 = x.2)) ∨
          (x.1 = z₂.1 ∧ (x.2 + 1 = z₂.2 ∨ z₂.2 + 1 = x.2)))).card ≤ c3 z₁.1.T z₁.2 + c3 z₂.1.T z₂.2 := by
      have hsub : ((R.sigma (fun c => rowsOf c.T 3)).filter
          (fun x => (x.1 = z₁.1 ∧ (x.2 + 1 = z₁.2 ∨ z₁.2 + 1 = x.2)) ∨
            (x.1 = z₂.1 ∧ (x.2 + 1 = z₂.2 ∨ z₂.2 + 1 = x.2)))) ⊆
          ((R.sigma (fun c => rowsOf c.T 3)).filter
            (fun x => x.1 = z₁.1 ∧ (x.2 + 1 = z₁.2 ∨ z₁.2 + 1 = x.2))) ∪
          ((R.sigma (fun c => rowsOf c.T 3)).filter
            (fun x => x.1 = z₂.1 ∧ (x.2 + 1 = z₂.2 ∨ z₂.2 + 1 = x.2))) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hx.2 with h | h
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨hx.1, h⟩
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (hnear z₁) (hnear z₂)))
    obtain ⟨B, hBA, hBk, hBn⟩ := exists_not_of_card _ _ _ hnear2 1 hk
    obtain ⟨x, hxB⟩ := Finset.card_pos.1 (by omega : 0 < B.card)
    have hxA := hBA hxB
    have hxn := hBn x hxB
    have hd1 := hfar 5 z₁ x (by norm_num) hz₁ hxA (fun h => hxn (Or.inl h))
    have hd2 := hfar 5 z₂ x (by norm_num) hz₂ hxA (fun h => hxn (Or.inr h))
    obtain ⟨-, hp1, hl1, ha1⟩ := hfact 5 z₁ hz₁
    obtain ⟨-, hp2, hl2, ha2⟩ := hfact 5 z₂ hz₂
    obtain ⟨-, hpx, hlx, hax⟩ := hfact 3 x hxA
    have hZne := hface_ne _ _ hp1 hp2 (hsepx 5 5 z₁ z₂ hz₁ hz₂ hz12)
    apply star3 H (H.ρ.face D) _ _ _ (hlen_ne _ _ (by rw [hlx, hl1]; norm_num))
      (hlen_ne _ _ (by rw [hlx, hl2]; norm_num)) hZne (hnf _) (hnf _) (hnf _) hax ha1 ha2
      (hna3 _ _ hpx hp1 hd1 hlx) (hna3 _ _ hpx hp2 hd2 hlx) (H.item23_two _ _ hl1 hl2 hZne)
    rw [hLD, hlx, hl1, hl2]
    all_goals norm_num
  -- K3336: a `6`-row and three `3`-rows not next to it: star `9 + 3 + 3 + 3 + 6 = 24`
  have kill6 : ∀ z ∈ R.sigma (fun c => rowsOf c.T 6),
      c3 z.1.T z.2 + 3 ≤ (R.sigma (fun c => rowsOf c.T 3)).card → False := by
    intro z hz hk
    obtain ⟨B, hBA, hBk, hBn⟩ := exists_not_of_card _ _ _ (hnear z) 3 hk
    obtain ⟨x, y, w, hxy, hxw, hyw, hB⟩ := Finset.card_eq_three.1 hBk
    have hxB : x ∈ B := by rw [hB]; simp
    have hyB : y ∈ B := by rw [hB]; simp
    have hwB : w ∈ B := by rw [hB]; simp
    have hxA := hBA hxB
    have hyA := hBA hyB
    have hwA := hBA hwB
    have hdx := hfar 6 z x (by norm_num) hz hxA (hBn x hxB)
    have hdy := hfar 6 z y (by norm_num) hz hyA (hBn y hyB)
    have hdw := hfar 6 z w (by norm_num) hz hwA (hBn w hwB)
    obtain ⟨-, hpz, hlz, haz⟩ := hfact 6 z hz
    obtain ⟨-, hpx, hlx, hax⟩ := hfact 3 x hxA
    obtain ⟨-, hpy, hly, hay⟩ := hfact 3 y hyA
    obtain ⟨-, hpw, hlw, haw⟩ := hfact 3 w hwA
    have hXY := hface_ne _ _ hpx hpy (hsepx 3 3 x y hxA hyA hxy)
    have hXW := hface_ne _ _ hpx hpw (hsepx 3 3 x w hxA hwA hxw)
    have hYW := hface_ne _ _ hpy hpw (hsepx 3 3 y w hyA hwA hyw)
    apply star4 H (H.ρ.face D) _ _ _ _ hXY hXW (hlen_ne _ _ (by rw [hlx, hlz]; norm_num)) hYW
      (hlen_ne _ _ (by rw [hly, hlz]; norm_num)) (hlen_ne _ _ (by rw [hlw, hlz]; norm_num))
      (hnf _) (hnf _) (hnf _) (hnf _) hax hay haw haz
      (H.item23_one _ _ hlx hly hXY) (H.item23_one _ _ hlx hlw hXW) (hna3 _ _ hpx hpz hdx hlx)
      (H.item23_one _ _ hly hlw hYW) (hna3 _ _ hpy hpz hdy hly) (hna3 _ _ hpw hpz hdw hlw)
    rw [hLD, hlx, hly, hlw, hlz]
    all_goals norm_num
  -- the count forms
  have k553 : ∀ a b, 1 ≤ (R.sigma (fun c => rowsC c.T 5 a)).card →
      2 ≤ (R.sigma (fun c => rowsC c.T 5 b)).card →
      a + b + 1 ≤ (R.sigma (fun c => rowsOf c.T 3)).card → False := by
    intro a b ha hb ht
    obtain ⟨z₁, hz₁⟩ := Finset.card_pos.1 (by omega : 0 < (R.sigma (fun c => rowsC c.T 5 a)).card)
    obtain ⟨z₂, hz₂, hne'⟩ :=
      Finset.exists_mem_ne (by omega : 1 < (R.sigma (fun c => rowsC c.T 5 b)).card) z₁
    rw [Finset.mem_sigma] at hz₁ hz₂
    obtain ⟨hm1a, hm1b⟩ := Finset.mem_filter.1 hz₁.2
    obtain ⟨hm2a, hm2b⟩ := Finset.mem_filter.1 hz₂.2
    exact kill55 z₁ (Finset.mem_sigma.2 ⟨hz₁.1, hm1a⟩) z₂ (Finset.mem_sigma.2 ⟨hz₂.1, hm2a⟩)
      (Ne.symm hne') (by omega)
  have k6 : ∀ b, 1 ≤ (R.sigma (fun c => rowsC c.T 6 b)).card →
      b + 3 ≤ (R.sigma (fun c => rowsOf c.T 3)).card → False := by
    intro b hb ht
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (R.sigma (fun c => rowsC c.T 6 b)).card)
    rw [Finset.mem_sigma] at hz
    obtain ⟨hma, hmb⟩ := Finset.mem_filter.1 hz.2
    exact kill6 z (Finset.mem_sigma.2 ⟨hz.1, hma⟩) (by omega)
  rw [h3, h50, h51, h52, h60, h61]
  exact ⟨k553 0 0, k553 0 1, k553 0 2, k553 1 1, k553 1 2, k553 2 2, k6 0, k6 1⟩

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.rows_data9
#print axioms Erdos64.Planar.Top.R10F.treeRows9
