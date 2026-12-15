/-
Erdős Problem 64 for cubic planar graphs: the star rows at faces of length 11 (agent R10F, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FTList11
public import Erdos64.Planar.Top.R10FIP11
public import Erdos64.Planar.Top.R10FTrees10

/-!
# The star rows at length 11 (`treeRows11`)

Let `f` be a face of length `11` and `R ⊆ Π_f` a family with disjoint paths. As at length 10 (`R10FTrees10.lean`),
take `D = c₀.d₀`; the row `j` of `c ∈ R` is the face across the edge `offOf D c + j` of `f`, at a position at most
`9`. A `3`-row of `R` that is not a `3`-row next to the row `z` in the type of `z` sits at distance at least `2` from
`z` (`row_sep` across clusters; positions inside one type), so its face is not adjacent to the face of `z`
(`tri_adj_pos`). The number of `3`-rows next to the row `j` in its type is `c3 T j`. Stars around `f`
(`item22_one`, `m = 4`):

* five `3`-rows: `11 + 5·3 = 26 = 2·5 + 16` (`star_rows3`), so `t ≤ 4`;
* a `6`-row and a `3`-row not next to it: `11 + 3 + 6 = 20 = 2·2 + 16`, so `t ≥ c3 + 1` kills a `6`-row;
* a `5`-row and two `3`-rows not next to it: `11 + 3 + 3 + 5 = 22 = 2·3 + 16`, so `t ≥ c3 + 2` kills a `5`-row.

With the row data of the allowed keys (`rows_data11`: every `6`-row has `c3 ≤ 1`, every `5`-row has `c3 ≤ 2`) this
gives the rows of `ip11_bound`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Rows next to a row -/

/-- The number of `3`-rows next to the row `j` in the type. -/
def c3 (T : ClusterType) (j : ℕ) : ℕ := ((rowsOf T 3).filter (fun i => i + 1 = j ∨ j + 1 = i)).card

/-- The `s`-rows with at most `b` `3`-rows next to them in the type. -/
def rowsC (T : ClusterType) (s b : ℕ) : Finset ℕ := (rowsOf T s).filter (fun j => c3 T j ≤ b)

theorem rows_data11 : ∀ k ∈ allowed11, ∀ m : Bool,
    S1315.rowChkP (Tree.tdxKeyT k m) ∧ (rowsOf (Tree.tdxKeyT k m) 3).card = t311 k ∧
    (rowsC (Tree.tdxKeyT k m) 6 0).card = s6011 k ∧ (rowsOf (Tree.tdxKeyT k m) 6).card = s611 k ∧
    (rowsC (Tree.tdxKeyT k m) 5 0).card = f5011 k ∧ (rowsC (Tree.tdxKeyT k m) 5 1).card = f5111 k ∧
    (rowsOf (Tree.tdxKeyT k m) 5).card = f511 k ∧
    (∀ j ∈ rowsOf (Tree.tdxKeyT k m) 6, c3 (Tree.tdxKeyT k m) j ≤ 1) ∧
    (∀ j ∈ rowsOf (Tree.tdxKeyT k m) 5, c3 (Tree.tdxKeyT k m) j ≤ 2) := by
  decide +kernel

/-- The row data of a cluster with an allowed key at length 11. -/
theorem key_rows11 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c ∈ allowed11) :
    S1315.rowChkP c.T ∧ (rowsOf c.T 3).card = t311 (keyOf c) ∧
    (rowsC c.T 6 0).card = s6011 (keyOf c) ∧ (rowsOf c.T 6).card = s611 (keyOf c) ∧
    (rowsC c.T 5 0).card = f5011 (keyOf c) ∧ (rowsC c.T 5 1).card = f5111 (keyOf c) ∧
    (rowsOf c.T 5).card = f511 (keyOf c) ∧
    (∀ j ∈ rowsOf c.T 6, c3 c.T j ≤ 1) ∧ (∀ j ∈ rowsOf c.T 5, c3 c.T j ≤ 2) := by
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  have h := rows_data11 (keyOf c) hk m
  rw [← hm] at h
  exact h

/-! ### Positions, stars and counting -/

/-- The data of a row of a member of `R` at length 11 (as `row_facts` at length 10). -/
theorem row_facts11 {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f)
    (hL : H.ρ.faceLen f = 11) (c₀ : Cluster H f) (hD0 : D = c₀.d₀) (c : Cluster H f)
    (hcc : c ≠ c₀ → ∀ x ∈ c.pathVerts, x ∉ c₀.pathVerts) (hchk : S1315.rowChkP c.T) {s j : ℕ}
    (hj : j ∈ rowsOf c.T s) :
    j + 1 < c.T.path.length ∧ offOf D c + j + 2 ≤ 11 ∧ H.ρ.faceLen (H.ρ.nbr D (offOf D c + j)) = s ∧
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

/-- **A star of `3`-faces given by positions**: `|f| + 3 k ≠ 2 k + 16` for `k` positions of `3`-faces around `f`. -/
theorem star_rows3 (H : HK.HKData G) (D : G.Dart) (h3 : 3 ≤ H.ρ.faceLen (H.ρ.face D))
    (hne : H.ρ.face D ∉ H.exc) (S : Finset ℕ) (hS : ∀ p ∈ S, p < H.ρ.faceLen (H.ρ.face D))
    (hT : ∀ p ∈ S, H.ρ.faceLen (H.ρ.nbr D p) = 3) :
    H.ρ.faceLen (H.ρ.face D) + 3 * S.card ≠ 2 * S.card + 2 ^ 4 := by
  set k := S.card with hk
  let e : Fin k ↪o ℕ := S.orderEmbOfFin hk.symm
  let g : ℕ → H.ρ.Face := fun i => if hi : i < k then H.ρ.nbr D (e ⟨i, hi⟩) else H.ρ.face D
  have hg : ∀ i (hi : i < k), g i = H.ρ.nbr D (e ⟨i, hi⟩) := fun i hi => dif_pos hi
  have hmem : ∀ i (hi : i < k), e ⟨i, hi⟩ ∈ S := fun i hi => S.orderEmbOfFin_mem hk.symm ⟨i, hi⟩
  have hfne : ∀ p q, p ∈ S → q ∈ S → p ≠ q → H.ρ.nbr D p ≠ H.ρ.nbr D q := by
    intro p q hp hq hpq
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact nbr_ne_of_lt H D h3 hne h (hS q hq)
    · exact (nbr_ne_of_lt H D h3 hne h (hS p hp)).symm
  have hval : ∀ i (hi : i < k) j (hj : j < k), e ⟨i, hi⟩ = e ⟨j, hj⟩ → i = j :=
    fun i hi j hj h => congrArg Fin.val (e.injective h)
  have h := star_tree H 4 (by norm_num) (by norm_num) (H.ρ.face D) k g
    (fun i hi j hj hij => by
      rw [hg i hi, hg j hj] at hij
      by_contra hij'
      exact hfne _ _ (hmem i hi) (hmem j hj) (fun h' => hij' (hval i hi j hj h')) hij)
    (fun i hi => by
      rw [hg i hi]
      exact fun h' => S12.nbr_ne_face' H D _ h'.symm)
    (fun i hi => by
      rw [hg i hi]
      exact S12.faceAdj_nbr H D _)
    (fun i hi j hj hij => by
      rw [hg i hi, hg j hj]
      exact H.item23_one _ _ (hT _ (hmem i hi)) (hT _ (hmem j hj))
        (hfne _ _ (hmem i hi) (hmem j hj) (fun h' => hij (hval i hi j hj h'))))
  have hsum : ∑ i ∈ range k, H.ρ.faceLen (g i) = 3 * k := by
    rw [Finset.sum_congr rfl (fun i hi => (show H.ρ.faceLen (g i) = 3 from by
      rw [hg i (Finset.mem_range.1 hi)]
      exact hT _ (hmem i (Finset.mem_range.1 hi))))]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [hsum] at h
  exact h

/-- If at most `b` elements of `A` satisfy `p` and `b + k ≤ |A|`, then `k` elements of `A` do not satisfy `p`. -/
theorem exists_not_of_card {α : Type*} (A : Finset α) (p : α → Prop) [DecidablePred p] (b : ℕ)
    (hle : (A.filter p).card ≤ b) (k : ℕ) (hk : b + k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ ∀ x ∈ B, ¬ p x := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) p
  have hk' : k ≤ (A.filter (fun a => ¬ p a)).card := by omega
  obtain ⟨B, hB, hBk⟩ := Finset.exists_subset_card_eq hk'
  exact ⟨B, fun x hx => (Finset.mem_filter.1 (hB hx)).1, hBk, fun x hx => (Finset.mem_filter.1 (hB hx)).2⟩

/-! ### The star rows -/

/-- **The star rows at length 11.** -/
theorem treeRows11 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 11)
    (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :
    ∑ c ∈ R, t311 (keyOf c) ≤ 4 ∧
    (1 ≤ ∑ c ∈ R, t311 (keyOf c) → ∑ c ∈ R, s6011 (keyOf c) = 0) ∧
    (2 ≤ ∑ c ∈ R, t311 (keyOf c) → ∑ c ∈ R, s611 (keyOf c) = 0 ∧ ∑ c ∈ R, f5011 (keyOf c) = 0) ∧
    (3 ≤ ∑ c ∈ R, t311 (keyOf c) → ∑ c ∈ R, f5111 (keyOf c) = 0) ∧
    (4 ≤ ∑ c ∈ R, t311 (keyOf c) → ∑ c ∈ R, f511 (keyOf c) = 0) := by
  classical
  have hrw := fun c : Cluster H (H.ρ.face d₀) => key_rows11 c (keyOf_mem11 H hf c)
  have h3 : ∑ c ∈ R, t311 (keyOf c) = (R.sigma (fun c => rowsOf c.T 3)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.1.symm)
  have h60 : ∑ c ∈ R, s6011 (keyOf c) = (R.sigma (fun c => rowsC c.T 6 0)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.1.symm)
  have h6 : ∑ c ∈ R, s611 (keyOf c) = (R.sigma (fun c => rowsOf c.T 6)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.1.symm)
  have h50 : ∑ c ∈ R, f5011 (keyOf c) = (R.sigma (fun c => rowsC c.T 5 0)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.2.1.symm)
  have h51 : ∑ c ∈ R, f5111 (keyOf c) = (R.sigma (fun c => rowsC c.T 5 1)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.2.2.1.symm)
  have h5 : ∑ c ∈ R, f511 (keyOf c) = (R.sigma (fun c => rowsOf c.T 5)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c _ => (hrw c).2.2.2.2.2.2.1.symm)
  rcases R.eq_empty_or_nonempty with h0 | ⟨c₀, hc₀⟩
  · subst h0
    simp
  set D := c₀.d₀ with hD0
  have hD : H.ρ.face D = H.ρ.face d₀ := c₀.face_d₀
  have hLD : H.ρ.faceLen (H.ρ.face D) = 11 := by rw [hD]; exact hf
  have hne : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have h3D : 3 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  have hfact : ∀ s (x : (_ : Cluster H (H.ρ.face d₀)) × ℕ), x ∈ R.sigma (fun c => rowsOf c.T s) →
      x.2 + 1 < x.1.T.path.length ∧ offOf D x.1 + x.2 + 2 ≤ 11 ∧
        H.ρ.faceLen (H.ρ.nbr D (offOf D x.1 + x.2)) = s ∧
        H.FaceAdj (H.ρ.nbr D (offOf D x.1 + x.2)) (H.ρ.face D) := by
    intro s x hx
    rw [Finset.mem_sigma] at hx
    exact row_facts11 D hD hf c₀ hD0 x.1 (fun h' => hdisj x.1 hx.1 c₀ hc₀ h') (hrw x.1).1 hx.2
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
  have hface_ne : ∀ p q, p + 2 ≤ 11 → q + 2 ≤ 11 → p ≠ q → H.ρ.nbr D p ≠ H.ρ.nbr D q := by
    intro p q hp hq hpq
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact nbr_ne_of_lt H D h3D hne h (by omega)
    · exact (nbr_ne_of_lt H D h3D hne h (by omega)).symm
  have hna3 : ∀ p q, p + 2 ≤ 11 → q + 2 ≤ 11 → (p + 2 ≤ q ∨ q + 2 ≤ p) →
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
  -- a `6`-row with `c3 + 1` `3`-rows: star `11 + 3 + 6 = 20`
  have kill6 : ∀ z ∈ R.sigma (fun c => rowsOf c.T 6),
      c3 z.1.T z.2 + 1 ≤ (R.sigma (fun c => rowsOf c.T 3)).card → False := by
    intro z hz hk
    obtain ⟨B, hBA, hBk, hBn⟩ := exists_not_of_card _ _ _ (hnear z) 1 hk
    obtain ⟨x, hxB⟩ := Finset.card_pos.1 (by omega : 0 < B.card)
    have hxA := hBA hxB
    have hdist := hfar 6 z x (by norm_num) hz hxA (hBn x hxB)
    obtain ⟨-, hpz, hlz, haz⟩ := hfact 6 z hz
    obtain ⟨-, hpx, hlx, hax⟩ := hfact 3 x hxA
    apply star2 H (H.ρ.face D) _ _ (hlen_ne _ _ (by rw [hlx, hlz]; norm_num)) (hnf _) (hnf _) hax haz
      (hna3 _ _ hpx hpz hdist hlx)
    rw [hLD, hlx, hlz]
    all_goals norm_num
  -- a `5`-row with `c3 + 2` `3`-rows: star `11 + 3 + 3 + 5 = 22`
  have kill5 : ∀ z ∈ R.sigma (fun c => rowsOf c.T 5),
      c3 z.1.T z.2 + 2 ≤ (R.sigma (fun c => rowsOf c.T 3)).card → False := by
    intro z hz hk
    obtain ⟨B, hBA, hBk, hBn⟩ := exists_not_of_card _ _ _ (hnear z) 2 hk
    obtain ⟨x, y, hxy, hB⟩ := Finset.card_eq_two.1 hBk
    have hxB : x ∈ B := by rw [hB]; simp
    have hyB : y ∈ B := by rw [hB]; simp
    have hxA := hBA hxB
    have hyA := hBA hyB
    have hdx := hfar 5 z x (by norm_num) hz hxA (hBn x hxB)
    have hdy := hfar 5 z y (by norm_num) hz hyA (hBn y hyB)
    obtain ⟨-, hpz, hlz, haz⟩ := hfact 5 z hz
    obtain ⟨-, hpx, hlx, hax⟩ := hfact 3 x hxA
    obtain ⟨-, hpy, hly, hay⟩ := hfact 3 y hyA
    have hTne := hface_ne _ _ hpx hpy (hsepx 3 3 x y hxA hyA hxy)
    apply star3 H (H.ρ.face D) _ _ _ hTne (hlen_ne _ _ (by rw [hlx, hlz]; norm_num))
      (hlen_ne _ _ (by rw [hly, hlz]; norm_num)) (hnf _) (hnf _) (hnf _) hax hay haz
      (H.item23_one _ _ hlx hly hTne) (hna3 _ _ hpx hpz hdx hlx) (hna3 _ _ hpy hpz hdy hly)
    rw [hLD, hlx, hly, hlz]
    all_goals norm_num
  -- five `3`-rows: star `11 + 15 = 26`
  have hK5 : (R.sigma (fun c => rowsOf c.T 3)).card ≤ 4 := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨B, hBA, hBk⟩ :=
      Finset.exists_subset_card_eq (show 5 ≤ (R.sigma (fun c => rowsOf c.T 3)).card by omega)
    have hinj : Set.InjOn (fun x : (_ : Cluster H (H.ρ.face d₀)) × ℕ => offOf D x.1 + x.2) ↑B := by
      intro x hx y hy hxy
      by_contra hne'
      exact hsepx 3 3 x y (hBA (Finset.mem_coe.1 hx)) (hBA (Finset.mem_coe.1 hy)) hne' hxy
    have hcard : (B.image (fun x : (_ : Cluster H (H.ρ.face d₀)) × ℕ => offOf D x.1 + x.2)).card = 5 := by
      rw [Finset.card_image_of_injOn hinj, hBk]
    have h := star_rows3 H D h3D hne (B.image (fun x : (_ : Cluster H (H.ρ.face d₀)) × ℕ => offOf D x.1 + x.2))
      (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        have := (hfact 3 x (hBA hx)).2.1
        show offOf D x.1 + x.2 < H.ρ.faceLen (H.ρ.face D)
        omega)
      (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        exact (hfact 3 x (hBA hx)).2.2.1)
    rw [hcard, hLD] at h
    exact h (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h3]
    exact hK5
  · intro ht
    rw [h3] at ht
    rw [h60]
    by_contra hne0
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
    rw [Finset.mem_sigma] at hz
    have hz6 : z.2 ∈ rowsOf z.1.T 6 := (Finset.mem_filter.1 hz.2).1
    have hc0 : c3 z.1.T z.2 ≤ 0 := (Finset.mem_filter.1 hz.2).2
    exact kill6 z (Finset.mem_sigma.2 ⟨hz.1, hz6⟩) (by omega)
  · intro ht
    rw [h3] at ht
    constructor
    · rw [h6]
      by_contra hne0
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
      have hz' := Finset.mem_sigma.1 hz
      have hc1 := (hrw z.1).2.2.2.2.2.2.2.1 z.2 hz'.2
      exact kill6 z hz (by omega)
    · rw [h50]
      by_contra hne0
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
      rw [Finset.mem_sigma] at hz
      have hz5 : z.2 ∈ rowsOf z.1.T 5 := (Finset.mem_filter.1 hz.2).1
      have hc0 : c3 z.1.T z.2 ≤ 0 := (Finset.mem_filter.1 hz.2).2
      exact kill5 z (Finset.mem_sigma.2 ⟨hz.1, hz5⟩) (by omega)
  · intro ht
    rw [h3] at ht
    rw [h51]
    by_contra hne0
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
    rw [Finset.mem_sigma] at hz
    have hz5 : z.2 ∈ rowsOf z.1.T 5 := (Finset.mem_filter.1 hz.2).1
    have hc1 : c3 z.1.T z.2 ≤ 1 := (Finset.mem_filter.1 hz.2).2
    exact kill5 z (Finset.mem_sigma.2 ⟨hz.1, hz5⟩) (by omega)
  · intro ht
    rw [h3] at ht
    rw [h5]
    by_contra hne0
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
    have hz' := Finset.mem_sigma.1 hz
    have hc2 := (hrw z.1).2.2.2.2.2.2.2.2 z.2 hz'.2
    exact kill5 z hz (by omega)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.rows_data11
#print axioms Erdos64.Planar.Top.R10F.star_rows3
#print axioms Erdos64.Planar.Top.R10F.treeRows11
