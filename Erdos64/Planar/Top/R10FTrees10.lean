/-
Erdős Problem 64 for cubic planar graphs: the tree rows ITEM1, K336 and K3335 at faces of length 10 (agent R10F,
2026-12-03).
-/
module

public import Erdos64.Planar.Top.R10FTList10
public import Erdos64.Planar.Top.R10FStar2
public import Erdos64.Planar.Top.MRowCompat
public import Erdos64.Planar.Top.S1315Spoke

/-!
# The tree rows at length 10 (`TreeRows10`)

Let `f` be a face of length `10` and `R ⊆ Π_f` a family with disjoint paths. Take `D = c₀.d₀` for some `c₀ ∈ R`; then
the row `j` of `c ∈ R` is the face across the edge `offOf D c + j` of `f`, at a position at most `8`
(`off_add_le`), rows of one cluster sit at different positions, and rows of different clusters at positions at
distance at least `2` (`off_disj`). So different rows are different faces (`nbr_ne_of_lt`), and a `3`-row is not
adjacent to a row of another cluster (`tri_adj_pos`). Stars of faces around `f` (`star_tree`, `item22_one`, `m = 4`):

* ITEM1: two `5`-rows: `10 + 5 + 5 = 20 = 2·2 + 16` (`5`-faces are not adjacent, `item23_two`);
* K336: two `3`-rows and a `6`-row of a cluster of key `26` (no `3`-row in it): `10 + 3 + 3 + 6 = 22 = 2·3 + 16`;
  with three `3`-rows and any `6`-row, at most one `3`-row is adjacent to the `6`-face (`item23_three`);
* K3335: three `3`-rows and the `5`-row of an `S5`: `10 + 9 + 5 = 24 = 2·4 + 16`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Rows of a type -/

/-- The rows of length `s` of a type. -/
def rowsOf (T : ClusterType) (s : ℕ) : Finset ℕ :=
  (range (T.path.length - 1)).filter (fun j => T.rowSizes.getD j 0 = s)

/-- The `6`-rows with no `3`-row next to them in the type. -/
def rows60 (T : ClusterType) : Finset ℕ :=
  (rowsOf T 6).filter (fun j => T.rowSizes.getD (j + 1) 0 ≠ 3 ∧ (j = 0 ∨ T.rowSizes.getD (j - 1) 0 ≠ 3))

theorem rows_data10 : ∀ k ∈ allowed10, ∀ m : Bool,
    S1315.rowChkP (Tree.tdxKeyT k m) ∧
    (rowsOf (Tree.tdxKeyT k m) 3).card = t310 k ∧ (rowsOf (Tree.tdxKeyT k m) 5).card = five10 k ∧
    (rowsOf (Tree.tdxKeyT k m) 6).card = s610 k ∧ (rows60 (Tree.tdxKeyT k m)).card = s6010 k ∧
    ((rows60 (Tree.tdxKeyT k m)).Nonempty → rowsOf (Tree.tdxKeyT k m) 3 = ∅) ∧
    (x3n k ≠ 0 → rowsOf (Tree.tdxKeyT k m) 3 = ∅ ∧ 0 ∈ rowsOf (Tree.tdxKeyT k m) 5) := by
  decide +kernel

theorem data37b : t310 37 = t310 1 ∧ five10 37 = five10 1 ∧ s610 37 = s610 1 ∧ s6010 37 = s6010 1 ∧
    x3n 37 = 0 := by
  decide

/-- The row counts of a cluster with an allowed key. -/
theorem v10_rows {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c ∈ allowed10) :
    S1315.rowChkP c.T ∧ t310 (v10 c) = (rowsOf c.T 3).card ∧ five10 (v10 c) = (rowsOf c.T 5).card ∧
      s610 (v10 c) = (rowsOf c.T 6).card ∧ s6010 (v10 c) = (rows60 c.T).card ∧
      ((rows60 c.T).Nonempty → rowsOf c.T 3 = ∅) ∧
      (x3n (v10 c) ≠ 0 → rowsOf c.T 3 = ∅ ∧ 0 ∈ rowsOf c.T 5) := by
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := rows_data10 (keyOf c) hk m
  rw [← hm] at h0 h1 h2 h3 h4 h5 h6
  unfold v10
  split_ifs with h
  · rw [h.1] at h1 h2 h3 h4
    refine ⟨h0, ?_, ?_, ?_, ?_, h5, ?_⟩
    · rw [data37b.1]
      exact h1.symm
    · rw [data37b.2.1]
      exact h2.symm
    · rw [data37b.2.2.1]
      exact h3.symm
    · rw [data37b.2.2.2.1]
      exact h4.symm
    · intro hx
      exact absurd data37b.2.2.2.2 hx
  · exact ⟨h0, h1.symm, h2.symm, h3.symm, h4.symm, h5, h6⟩

/-! ### Positions of rows -/

/-- The row `j` of `c` is the face across the edge `offOf D c + j` of the face of `D`. -/
theorem nbr_off (H : HK.HKData G) (D : G.Dart) {f : H.ρ.Face} (hD : H.ρ.face D = f) (c : Cluster H f)
    (j : ℕ) : H.ρ.nbr c.d₀ j = H.ρ.nbr D (offOf D c + j) := by
  have h := (offOf_spec D hD c).2
  show H.ρ.face (H.ρ.fdart c.d₀ j).symm = H.ρ.face (H.ρ.fdart D (offOf D c + j)).symm
  rw [← h, fdart_fdart_face H]

/-- Rows of different clusters with disjoint paths sit at positions at distance at least `2`. -/
theorem row_sep {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f) (c c' : Cluster H f)
    (hdisj : ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) {j j' : ℕ} (hj : j + 1 < c.T.path.length)
    (hj' : j' + 1 < c'.T.path.length) :
    offOf D c + j + 2 ≤ offOf D c' + j' ∨ offOf D c' + j' + 2 ≤ offOf D c + j := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  by_cases hle : offOf D c + j ≤ offOf D c' + j'
  · exact off_disj D hD c c' hdisj (offOf D c' + j') (by omega) (by omega) (by omega) (by omega)
  · exact off_disj D hD c c' hdisj (offOf D c + j) (by omega) (by omega) (by omega) (by omega)

/-! ### Stars of two, three and four faces -/

theorem star2 (H : HK.HKData G) (f a b : H.ρ.Face) (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f)
    (ha : H.FaceAdj a f) (hb : H.FaceAdj b f) (hnab : ¬ H.FaceAdj a b) :
    H.ρ.faceLen f + H.ρ.faceLen a + H.ρ.faceLen b ≠ 2 * 2 + 2 ^ 4 := by
  have h := star_tree H 4 (by norm_num) (by norm_num) f 2 (fun i => if i = 0 then a else b)
    (by
      intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> simp_all)
    (by
      intro i hi
      interval_cases i <;> simp_all)
    (by
      intro i hi
      interval_cases i <;> simp_all)
    (by
      intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;>
        first
        | exact hnab
        | exact fun h => hnab (H.faceAdj_comm h))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simpa [add_assoc] using h

theorem star3 (H : HK.HKData G) (f a b c : H.ρ.Face) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haf : a ≠ f) (hbf : b ≠ f) (hcf : c ≠ f)
    (ha : H.FaceAdj a f) (hb : H.FaceAdj b f) (hc : H.FaceAdj c f)
    (hnab : ¬ H.FaceAdj a b) (hnac : ¬ H.FaceAdj a c) (hnbc : ¬ H.FaceAdj b c) :
    H.ρ.faceLen f + H.ρ.faceLen a + H.ρ.faceLen b + H.ρ.faceLen c ≠ 2 * 3 + 2 ^ 4 := by
  have h := star_tree H 4 (by norm_num) (by norm_num) f 3
    (fun i => if i = 0 then a else if i = 1 then b else c)
    (by
      intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> simp_all)
    (by
      intro i hi
      interval_cases i <;> simp_all)
    (by
      intro i hi
      interval_cases i <;> simp_all)
    (by
      intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;>
        first
        | exact hnab | exact hnac | exact hnbc
        | exact fun h => hnab (H.faceAdj_comm h)
        | exact fun h => hnac (H.faceAdj_comm h)
        | exact fun h => hnbc (H.faceAdj_comm h))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simpa [add_assoc] using h

theorem star4 (H : HK.HKData G) (f a b c d : H.ρ.Face) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (haf : a ≠ f) (hbf : b ≠ f) (hcf : c ≠ f) (hdf : d ≠ f)
    (ha : H.FaceAdj a f) (hb : H.FaceAdj b f) (hc : H.FaceAdj c f) (hd : H.FaceAdj d f)
    (hnab : ¬ H.FaceAdj a b) (hnac : ¬ H.FaceAdj a c) (hnad : ¬ H.FaceAdj a d)
    (hnbc : ¬ H.FaceAdj b c) (hnbd : ¬ H.FaceAdj b d) (hncd : ¬ H.FaceAdj c d) :
    H.ρ.faceLen f + H.ρ.faceLen a + H.ρ.faceLen b + H.ρ.faceLen c + H.ρ.faceLen d ≠ 2 * 4 + 2 ^ 4 := by
  have h := star_tree H 4 (by norm_num) (by norm_num) f 4
    (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d)
    (by
      intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> simp_all)
    (by
      intro i hi
      interval_cases i <;> simp_all)
    (by
      intro i hi
      interval_cases i <;> simp_all)
    (by
      intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;>
        first
        | exact hnab | exact hnac | exact hnad | exact hnbc | exact hnbd | exact hncd
        | exact fun h => hnab (H.faceAdj_comm h)
        | exact fun h => hnac (H.faceAdj_comm h)
        | exact fun h => hnad (H.faceAdj_comm h)
        | exact fun h => hnbc (H.faceAdj_comm h)
        | exact fun h => hnbd (H.faceAdj_comm h)
        | exact fun h => hncd (H.faceAdj_comm h))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simpa [add_assoc] using h

/-! ### The tree rows -/

section Rows

variable {H : HK.HKData G} {f : H.ρ.Face}

/-- The data of a row of a member of `R`: its position, its length, and its adjacency to `f`. -/
theorem row_facts (D : G.Dart) (hD : H.ρ.face D = f) (hL : H.ρ.faceLen f = 10) (c₀ : Cluster H f)
    (hD0 : D = c₀.d₀) (c : Cluster H f) (hcc : c ≠ c₀ → ∀ x ∈ c.pathVerts, x ∉ c₀.pathVerts)
    (hchk : S1315.rowChkP c.T) {s j : ℕ} (hj : j ∈ rowsOf c.T s) :
    j + 1 < c.T.path.length ∧ offOf D c + j + 2 ≤ 10 ∧ H.ρ.faceLen (H.ρ.nbr D (offOf D c + j)) = s ∧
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

end Rows

/-- **The named input `TreeRows10`**, PROVED. -/
theorem treeRows10_proved (H : HK.HKData G) : TreeRows10 H := by
  intro d₀ hf R hR hdisj
  have hkey : ∀ c ∈ R, keyOf c ∈ allowed10 := fun c _ => keyOf_mem10 H hf c
  have hrw : ∀ c ∈ R, S1315.rowChkP c.T ∧ t310 (v10 c) = (rowsOf c.T 3).card ∧
      five10 (v10 c) = (rowsOf c.T 5).card ∧ s610 (v10 c) = (rowsOf c.T 6).card ∧
      s6010 (v10 c) = (rows60 c.T).card ∧ ((rows60 c.T).Nonempty → rowsOf c.T 3 = ∅) ∧
      (x3n (v10 c) ≠ 0 → rowsOf c.T 3 = ∅ ∧ 0 ∈ rowsOf c.T 5) :=
    fun c hc => v10_rows c (hkey c hc)
  have h3 : ∑ c ∈ R, t310 (v10 c) = (R.sigma (fun c => rowsOf c.T 3)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c hc => (hrw c hc).2.1)
  have h5 : ∑ c ∈ R, five10 (v10 c) = (R.sigma (fun c => rowsOf c.T 5)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c hc => (hrw c hc).2.2.1)
  have h6 : ∑ c ∈ R, s610 (v10 c) = (R.sigma (fun c => rowsOf c.T 6)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c hc => (hrw c hc).2.2.2.1)
  have h60 : ∑ c ∈ R, s6010 (v10 c) = (R.sigma (fun c => rows60 c.T)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c hc => (hrw c hc).2.2.2.2.1)
  rcases R.eq_empty_or_nonempty with h0 | ⟨c₀, hc₀⟩
  · subst h0
    simp
  set D := c₀.d₀ with hD0
  have hD : H.ρ.face D = H.ρ.face d₀ := c₀.face_d₀
  have hLD : H.ρ.faceLen (H.ρ.face D) = 10 := by rw [hD]; exact hf
  have hne : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have h3D : 3 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  have hfact : ∀ s (x : (_ : Cluster H (H.ρ.face d₀)) × ℕ), x ∈ R.sigma (fun c => rowsOf c.T s) →
      x.2 + 1 < x.1.T.path.length ∧ offOf D x.1 + x.2 + 2 ≤ 10 ∧
        H.ρ.faceLen (H.ρ.nbr D (offOf D x.1 + x.2)) = s ∧
        H.FaceAdj (H.ρ.nbr D (offOf D x.1 + x.2)) (H.ρ.face D) := by
    intro s x hx
    rw [Finset.mem_sigma] at hx
    exact row_facts D hD hf c₀ hD0 x.1 (fun h' => hdisj x.1 hx.1 c₀ hc₀ h') (hrw x.1 hx.1).1 hx.2
  have hsepx : ∀ s s' (x y : (_ : Cluster H (H.ρ.face d₀)) × ℕ), x ∈ R.sigma (fun c => rowsOf c.T s) →
      y ∈ R.sigma (fun c => rowsOf c.T s') → x ≠ y →
      offOf D x.1 + x.2 ≠ offOf D y.1 + y.2 ∧
        (x.1 ≠ y.1 → offOf D x.1 + x.2 + 2 ≤ offOf D y.1 + y.2 ∨
          offOf D y.1 + y.2 + 2 ≤ offOf D x.1 + x.2) := by
    intro s s' x y hx hy hxy
    have hx' := hfact s x hx
    have hy' := hfact s' y hy
    rw [Finset.mem_sigma] at hx hy
    by_cases h1 : x.1 = y.1
    · refine ⟨?_, fun h => absurd h1 h⟩
      intro hpos
      apply hxy
      have h2 : x.2 = y.2 := by
        rw [h1] at hpos
        omega
      exact Sigma.ext h1 (heq_of_eq h2)
    · have hs := row_sep D hD x.1 y.1 (hdisj x.1 hx.1 y.1 hy.1 h1) hx'.1 hy'.1
      exact ⟨by omega, fun _ => hs⟩
  have hface_ne : ∀ p q, p + 2 ≤ 10 → q + 2 ≤ 10 → p ≠ q → H.ρ.nbr D p ≠ H.ρ.nbr D q := by
    intro p q hp hq hpq
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact nbr_ne_of_lt H D h3D hne h (by omega)
    · exact (nbr_ne_of_lt H D h3D hne h (by omega)).symm
  have hna3 : ∀ p q, p + 2 ≤ 10 → q + 2 ≤ 10 → (p + 2 ≤ q ∨ q + 2 ≤ p) →
      H.ρ.faceLen (H.ρ.nbr D p) = 3 → ¬ H.FaceAdj (H.ρ.nbr D p) (H.ρ.nbr D q) := by
    intro p q hp hq hsep hT hadj
    have := tri_adj_pos H D hne (by omega) (by omega) (by omega) hT h3D hadj
    omega
  have hnf : ∀ p, H.ρ.nbr D p ≠ H.ρ.face D := fun p h => S12.nbr_ne_face' H D p h.symm
  have hlen_ne : ∀ a b : H.ρ.Face, H.ρ.faceLen a ≠ H.ρ.faceLen b → a ≠ b := fun a b h e => h (by rw [e])
  refine ⟨?_, ?_, ?_⟩
  · -- ITEM1
    rw [h5]
    by_contra hlt
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.1 (show 1 < (R.sigma (fun c => rowsOf c.T 5)).card by omega)
    obtain ⟨-, hpx, hlx, hax⟩ := hfact 5 x hx
    obtain ⟨-, hpy, hly, hay⟩ := hfact 5 y hy
    obtain ⟨hneq, -⟩ := hsepx 5 5 x y hx hy hxy
    have hFne := hface_ne _ _ hpx hpy hneq
    apply star2 H (H.ρ.face D) _ _ hFne (hnf _) (hnf _) hax hay (H.item23_two _ _ hlx hly hFne)
    rw [hLD, hlx, hly]
    all_goals norm_num
  · -- K336
    intro ht
    rw [h3] at ht
    rw [h60]
    by_contra hne60
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne60)
    rw [Finset.mem_sigma] at hz
    have hno3 : rowsOf z.1.T 3 = ∅ := (hrw z.1 hz.1).2.2.2.2.2.1 ⟨z.2, hz.2⟩
    have hz6 : z.2 ∈ rowsOf z.1.T 6 := (Finset.mem_filter.1 hz.2).1
    have hz' : z ∈ R.sigma (fun c => rowsOf c.T 6) := Finset.mem_sigma.2 ⟨hz.1, hz6⟩
    obtain ⟨-, hpz, hlz, haz⟩ := hfact 6 z hz'
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.1 (show 1 < (R.sigma (fun c => rowsOf c.T 3)).card by omega)
    obtain ⟨-, hpx, hlx, hax⟩ := hfact 3 x hx
    obtain ⟨-, hpy, hly, hay⟩ := hfact 3 y hy
    have hx1 : x.1 ≠ z.1 := fun h => by
      have hm := (Finset.mem_sigma.1 hx).2
      rw [h, hno3] at hm
      simp at hm
    have hy1 : y.1 ≠ z.1 := fun h => by
      have hm := (Finset.mem_sigma.1 hy).2
      rw [h, hno3] at hm
      simp at hm
    obtain ⟨-, hsxz⟩ := hsepx 3 6 x z hx hz' (fun h => hx1 (congrArg Sigma.fst h))
    obtain ⟨-, hsyz⟩ := hsepx 3 6 y z hy hz' (fun h => hy1 (congrArg Sigma.fst h))
    obtain ⟨hpxy, -⟩ := hsepx 3 3 x y hx hy hxy
    have hTne := hface_ne _ _ hpx hpy hpxy
    apply star3 H (H.ρ.face D) _ _ _ hTne (hlen_ne _ _ (by rw [hlx, hlz]; norm_num))
      (hlen_ne _ _ (by rw [hly, hlz]; norm_num)) (hnf _) (hnf _) (hnf _) hax hay haz
      (H.item23_one _ _ hlx hly hTne) (hna3 _ _ hpx hpz (hsxz hx1) hlx) (hna3 _ _ hpy hpz (hsyz hy1) hly)
    rw [hLD, hlx, hly, hlz]
    all_goals norm_num
  · -- K3335 and the 6-rows
    intro ht
    rw [h3] at ht
    obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ :=
      Finset.two_lt_card.1 (show 2 < (R.sigma (fun c => rowsOf c.T 3)).card by omega)
    obtain ⟨-, hpx, hlx, hax⟩ := hfact 3 x hx
    obtain ⟨-, hpy, hly, hay⟩ := hfact 3 y hy
    obtain ⟨-, hpw, hlw, haw⟩ := hfact 3 w hw
    obtain ⟨hpxy, -⟩ := hsepx 3 3 x y hx hy hxy
    obtain ⟨hpxw, -⟩ := hsepx 3 3 x w hx hw hxw
    obtain ⟨hpyw, -⟩ := hsepx 3 3 y w hy hw hyw
    have hTxy := hface_ne _ _ hpx hpy hpxy
    have hTxw := hface_ne _ _ hpx hpw hpxw
    have hTyw := hface_ne _ _ hpy hpw hpyw
    constructor
    · rw [h6]
      by_contra hne6
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne6)
      obtain ⟨-, hpz, hlz, haz⟩ := hfact 6 z hz
      have h36 : ∀ a b : H.ρ.Face, H.ρ.faceLen a = 3 → H.ρ.faceLen b = 3 → a ≠ b →
          H.FaceAdj a (H.ρ.nbr D (offOf D z.1 + z.2)) → H.FaceAdj b (H.ρ.nbr D (offOf D z.1 + z.2)) → False :=
        fun a b ha hb hab h1 h2 =>
          hab (H.item23_three _ _ _ hlz ha hb (H.faceAdj_comm h1) (H.faceAdj_comm h2))
      have hxz : H.ρ.nbr D (offOf D x.1 + x.2) ≠ H.ρ.nbr D (offOf D z.1 + z.2) :=
        hlen_ne _ _ (by rw [hlx, hlz]; norm_num)
      have hyz : H.ρ.nbr D (offOf D y.1 + y.2) ≠ H.ρ.nbr D (offOf D z.1 + z.2) :=
        hlen_ne _ _ (by rw [hly, hlz]; norm_num)
      have hwz : H.ρ.nbr D (offOf D w.1 + w.2) ≠ H.ρ.nbr D (offOf D z.1 + z.2) :=
        hlen_ne _ _ (by rw [hlw, hlz]; norm_num)
      by_cases hax6 : H.FaceAdj (H.ρ.nbr D (offOf D x.1 + x.2)) (H.ρ.nbr D (offOf D z.1 + z.2))
      · have hay6 : ¬ H.FaceAdj (H.ρ.nbr D (offOf D y.1 + y.2)) (H.ρ.nbr D (offOf D z.1 + z.2)) :=
          fun h => h36 _ _ hlx hly hTxy hax6 h
        have haw6 : ¬ H.FaceAdj (H.ρ.nbr D (offOf D w.1 + w.2)) (H.ρ.nbr D (offOf D z.1 + z.2)) :=
          fun h => h36 _ _ hlx hlw hTxw hax6 h
        apply star3 H (H.ρ.face D) _ _ _ hTyw hyz hwz (hnf _) (hnf _) (hnf _) hay haw haz
          (H.item23_one _ _ hly hlw hTyw) hay6 haw6
        rw [hLD, hly, hlw, hlz]
        all_goals norm_num
      · by_cases hay6 : H.FaceAdj (H.ρ.nbr D (offOf D y.1 + y.2)) (H.ρ.nbr D (offOf D z.1 + z.2))
        · have haw6 : ¬ H.FaceAdj (H.ρ.nbr D (offOf D w.1 + w.2)) (H.ρ.nbr D (offOf D z.1 + z.2)) :=
            fun h => h36 _ _ hly hlw hTyw hay6 h
          apply star3 H (H.ρ.face D) _ _ _ hTxw hxz hwz (hnf _) (hnf _) (hnf _) hax haw haz
            (H.item23_one _ _ hlx hlw hTxw) hax6 haw6
          rw [hLD, hlx, hlw, hlz]
          all_goals norm_num
        · apply star3 H (H.ρ.face D) _ _ _ hTxy hxz hyz (hnf _) (hnf _) (hnf _) hax hay haz
            (H.item23_one _ _ hlx hly hTxy) hax6 hay6
          rw [hLD, hlx, hly, hlz]
          all_goals norm_num
    · by_contra hx3
      obtain ⟨c5, hc5, hx5⟩ : ∃ c ∈ R, x3n (v10 c) ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hx3 (Finset.sum_eq_zero hall)
      obtain ⟨hno3, h05⟩ := (hrw c5 hc5).2.2.2.2.2.2 hx5
      have hz : (⟨c5, 0⟩ : (_ : Cluster H (H.ρ.face d₀)) × ℕ) ∈ R.sigma (fun c => rowsOf c.T 5) :=
        Finset.mem_sigma.2 ⟨hc5, h05⟩
      obtain ⟨-, hpz, hlz, haz⟩ := hfact 5 _ hz
      have hne1 : ∀ (v : (_ : Cluster H (H.ρ.face d₀)) × ℕ), v ∈ R.sigma (fun c => rowsOf c.T 3) →
          v.1 ≠ c5 := fun v hv h => by
        have hm := (Finset.mem_sigma.1 hv).2
        rw [h, hno3] at hm
        simp at hm
      obtain ⟨-, hsx⟩ := hsepx 3 5 x _ hx hz (fun h => hne1 x hx (congrArg Sigma.fst h))
      obtain ⟨-, hsy⟩ := hsepx 3 5 y _ hy hz (fun h => hne1 y hy (congrArg Sigma.fst h))
      obtain ⟨-, hsw⟩ := hsepx 3 5 w _ hw hz (fun h => hne1 w hw (congrArg Sigma.fst h))
      apply star4 H (H.ρ.face D) _ _ _ _ hTxy hTxw (hlen_ne _ _ (by rw [hlx, hlz]; norm_num)) hTyw
        (hlen_ne _ _ (by rw [hly, hlz]; norm_num)) (hlen_ne _ _ (by rw [hlw, hlz]; norm_num))
        (hnf _) (hnf _) (hnf _) (hnf _) hax hay haw haz
        (H.item23_one _ _ hlx hly hTxy) (H.item23_one _ _ hlx hlw hTxw)
        (hna3 _ _ hpx hpz (hsx (hne1 x hx)) hlx) (H.item23_one _ _ hly hlw hTyw)
        (hna3 _ _ hpy hpz (hsy (hne1 y hy)) hly) (hna3 _ _ hpw hpz (hsw (hne1 w hw)) hlw)
      rw [hLD, hlx, hly, hlw, hlz]
      all_goals norm_num

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.v10_rows
#print axioms Erdos64.Planar.Top.R10F.row_sep
#print axioms Erdos64.Planar.Top.R10F.star4
#print axioms Erdos64.Planar.Top.R10F.row_facts
#print axioms Erdos64.Planar.Top.R10F.treeRows10_proved
