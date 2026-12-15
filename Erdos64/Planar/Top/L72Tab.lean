/-
Erdős Problem 64 for cubic planar graphs: the charge of a cluster at a face of general length from its rows and
its two end faces, and I-72 from a finite check (agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.L72Link

/-!
# A general bound for `chf` plus the R10 block weight

For a cluster `c` of a face `f` with `|f| ≥ 11`, every rule amount in `chf H c` is bounded by a number read from the
lengths of the faces across the edges of `f` at the path: the rows inside, `X0` before and `Xk` after the path.
Lengths are clamped at 11 (`cl`); the rule tables do not change above 11.

* own amounts: `ownVal_le_bd` (`|f| ≥ 9`), bound `ownBd` of the two faces at the vertex;
* 3-rows: `T3_le_bd` (`|f| ≥ 11`), bound `T3Bd` of the faces across the edges before and after the row;
* 5-rows: `d5Bd`: 0 next to a 3-face, `1/3` next to a face of length other than 6 or when OT4-free, else `2/3`;
* links: `lkBd`: 0 at a spoke given as free (`hsf`), else 1 if both faces of the spoke are 6-faces, else 0
  (`lnk_zero_before`, `lnk_zero_after`, `lnk_zero_before0`);
* the R10 block weight: `wv` of the two end faces (`block_le`, given `Exc10`).
`i72_gen`: `chf H c + block weight ≤ tabR rows |P| sf o4 (cl |X0|) (cl |Xk|)`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The bound functions (computable) -/

/-- A face length clamped at `11`. -/
def cl (x : ℕ) : ℕ := min x 11

/-- Bound of the own amount at a vertex whose two faces other than `f` have lengths `a` and `b` (`|f| ≥ 9`). -/
def ownBd (a b : ℕ) : ℚ :=
  if (a = 3 ∧ 9 ≤ b) ∨ (b = 3 ∧ 9 ≤ a) then 1 / 2
  else if (a = 3 ∧ b = 6) ∨ (b = 3 ∧ a = 6) then 2 / 3
  else if (a = 3 ∧ b = 5) ∨ (b = 3 ∧ a = 5) then 1
  else 1 / 3

/-- Bound of the direct amount of a 3-face to `f` (`|f| ≥ 11`) whose two other neighbours have lengths `q`, `r`. -/
def T3Bd (q r : ℕ) : ℚ :=
  if (11 ≤ q ∧ 11 ≤ r) ∨ (q = 10 ∧ r = 10) then 1 / 3
  else if (q = 10 ∧ 11 ≤ r) ∨ (r = 10 ∧ 11 ≤ q) then 2 / 5
  else if (q = 9 ∧ 11 ≤ r) ∨ (r = 9 ∧ 11 ≤ q) then 1 / 2
  else if (q = 5 ∧ 10 ≤ r) ∨ (r = 5 ∧ 10 ≤ q) then 5 / 6
  else if (q = 5 ∧ r = 9) ∨ (q = 9 ∧ r = 5) then 1
  else if (q = 6 ∧ r = 9) ∨ (q = 9 ∧ r = 6) then 5 / 6
  else if (q = 6 ∧ 10 ≤ r) ∨ (r = 6 ∧ 10 ≤ q) then 1 / 2
  else if q = 6 ∧ r = 6 then 4 / 3
  else 0

/-- Bound of the direct amount of a 5-row whose neighbours across its edges at the path have lengths `a`, `b`
(`o`: the row passes the OT4 check). -/
def d5Bd (a b : ℕ) (o : Bool) : ℚ :=
  if a = 3 ∨ b = 3 then 0 else if a ≠ 6 ∨ b ≠ 6 ∨ o = true then 1 / 3 else 2 / 3

/-- Bound of the link at a spoke: `0` at a spoke given as free, else `1` if both faces of the spoke are 6-faces,
else `0`. -/
def lkBd (fr : Bool) (a b : ℕ) : ℚ := if fr = true then 0 else if a = 6 ∧ b = 6 then 1 else 0

/-- The clamped length of the face across the edge `j` of `f` (counted from the first path edge): the row `j`
inside the path, `xk` after it. -/
def eSz (rs : List ℕ) (p xk j : ℕ) : ℕ := if j + 1 < p then cl (rs.getD j 0) else xk

/-- The clamped length of the face across the edge before the path vertex `i`. -/
def bSz (rs : List ℕ) (p x0 xk i : ℕ) : ℕ := if i = 0 then x0 else eSz rs p xk (i - 1)

/-- The bound at the path vertex `i`: own amount and link. -/
def vBd (rs : List ℕ) (p : ℕ) (sf : List Bool) (x0 xk i : ℕ) : ℚ :=
  ownBd (eSz rs p xk i) (bSz rs p x0 xk i) + lkBd (sf.getD i false) (bSz rs p x0 xk i) (eSz rs p xk i)

/-- The bound at the path edge `k`: the direct amount of the row. -/
def eBd (rs : List ℕ) (p : ℕ) (o4 : List Bool) (x0 xk k : ℕ) : ℚ :=
  if rs.getD k 0 = 3 then T3Bd (bSz rs p x0 xk k) (eSz rs p xk (k + 1))
  else if rs.getD k 0 = 5 then d5Bd (bSz rs p x0 xk k) (eSz rs p xk (k + 1)) (o4.getD k false)
  else 0

/-- The bound of `chf` plus the R10 block weight, from the rows, the free spokes `sf`, the OT4 flags `o4` and the
clamped end lengths `x0`, `xk`. -/
def tabR (rs : List ℕ) (p : ℕ) (sf o4 : List Bool) (x0 xk : ℕ) : ℚ :=
  ((List.range p).map (vBd rs p sf x0 xk)).sum + ((List.range (p - 1)).map (eBd rs p o4 x0 xk)).sum +
    wv x0 + wv xk

/-! ### The rule amounts are at most the bounds -/

theorem ownVal_le_bd (n a b : ℕ) (r : Prop) (hn : 9 ≤ n) : ownVal n a b r ≤ ownBd (cl a) (cl b) := by
  unfold ownVal P12 P13 P14 ownBd cl
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The length classes that the rule `T3` distinguishes. -/
theorem cls_cases (q : ℕ) : q = 3 ∨ q = 5 ∨ q = 6 ∨ q = 9 ∨ q = 10 ∨
    (11 ≤ q ∧ 10 ≤ q ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 6 ∧ q ≠ 9 ∧ q ≠ 10 ∧ min q 11 = 11) ∨
    (q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 6 ∧ q ≠ 9 ∧ q ≠ 10 ∧ ¬ 11 ≤ q ∧ ¬ 10 ≤ q ∧ min q 11 = q) := by
  omega

theorem T3_le_bd (p q r : ℕ) (v4 : ℚ) (P5 : Prop) (hp : 11 ≤ p) (hv : v4 ≤ 5 / 6) :
    T3 p q r v4 P5 ≤ T3Bd (cl q) (cl r) := by
  have p10 : p ≠ 10 := by omega
  have p9 : p ≠ 9 := by omega
  have p5 : p ≠ 5 := by omega
  have p6 : p ≠ 6 := by omega
  have p3 : p ≠ 3 := by omega
  have p10' : 10 ≤ p := by omega
  unfold cl
  rcases cls_cases q with rfl | rfl | rfl | rfl | rfl | ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ |
      ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ <;>
    rcases cls_cases r with rfl | rfl | rfl | rfl | rfl | ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ |
      ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ <;>
    simp [T3, T3Bd, arr, hp, p10, p9, p5, p6, p3, p10', *] <;>
    first | linarith | (split_ifs <;> norm_num) | norm_num

theorem dir5_le4 (H : HK.HKData G) (d : G.Dart) (h6 : nz H d 4 ≠ 6) : dir5 H d ≤ 1 / 3 := by
  unfold dir5
  split_ifs with h1 h2
  · norm_num
  · exact absurd h2.2.2.2.2.2 h6
  · norm_num

/-- A 5-face across the edge `k` sends at most `1/3` when the face across the edge `k + 1` is not a 6-face. -/
theorem dir5_le_at_right (H : HK.HKData G) (d : G.Dart) (k : ℕ)
    (h5 : H.ρ.faceLen (H.ρ.nbr d k) = 5) (h6 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) ≠ 6) :
    dir H (H.ρ.fdart d k).symm ≤ 1 / 3 := by
  rw [S12.dir_of_five H (H.ρ.fdart d k).symm h5]
  exact dir5_le4 H _ (by rw [S12.nz_symm_last H d k 4 h5]; exact h6)

open scoped Classical in
/-- The direct amount of a 3-face across the edge `k + 1` of a face of any length. -/
theorem dir3_atN (H : HK.HKData G) (d : G.Dart) (k : ℕ) (h3 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 3) :
    dir H (H.ρ.fdart d (k + 1)).symm = T3 (H.ρ.faceLen (H.ρ.face d)) (H.ρ.faceLen (H.ρ.nbr d k))
      (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1)))
      (if R4bcond H (H.ρ.fdart d (k + 1)).symm then amt4b H (H.ρ.fdart d (k + 1)).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart d (k + 1)).symm) := by
  rw [S12.dir_of_three H (H.ρ.fdart d (k + 1)).symm h3, dir3_eq_T3, S12.nz_symm_zero, S12.nz_symm_one,
    S12.nz_symm_last H d (k + 1) 2 h3]

/-- A 3-row across the edge `k + 1`: its direct amount is at most `T3Bd` of the faces across the edges `k` and
`k + 2` (`|f| ≥ 11`). -/
theorem dir3_le (H : HK.HKData G) (d : G.Dart) (hL : 11 ≤ H.ρ.faceLen (H.ρ.face d)) (k : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 3) :
    dir H (H.ρ.fdart d (k + 1)).symm ≤
      T3Bd (cl (H.ρ.faceLen (H.ρ.nbr d k))) (cl (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1)))) := by
  rw [dir3_atN H d k h3]
  exact T3_le_bd _ _ _ _ _ hL (S12.v4_le H _)

/-- A 5-row across the edge `k + 1`: its direct amount is at most `d5Bd` of the faces across the edges `k` and
`k + 2`, given the OT4 bound. -/
theorem dir5_le_bd (H : HK.HKData G) (d : G.Dart) (k : ℕ) (h5 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 5)
    (o : Bool) (hO : o = true → dir H (H.ρ.fdart d (k + 1)).symm ≤ 1 / 3) :
    dir H (H.ρ.fdart d (k + 1)).symm ≤
      d5Bd (cl (H.ρ.faceLen (H.ρ.nbr d k))) (cl (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1)))) o := by
  unfold d5Bd
  by_cases ha : H.ρ.faceLen (H.ρ.nbr d k) = 3
  · have hca : cl (H.ρ.faceLen (H.ρ.nbr d k)) = 3 := by unfold cl; omega
    rw [if_pos (Or.inl hca)]
    exact le_of_eq (S12.dir5_zero_left H d k h5 ha)
  by_cases hb : H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1)) = 3
  · have hcb : cl (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1))) = 3 := by unfold cl; omega
    rw [if_pos (Or.inr hcb)]
    exact le_of_eq (S12.dir5_zero_right H d (k + 1) h5 hb)
  have hnab : ¬ (cl (H.ρ.faceLen (H.ρ.nbr d k)) = 3 ∨ cl (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1))) = 3) := by
    unfold cl
    omega
  rw [if_neg hnab]
  by_cases h6a : H.ρ.faceLen (H.ρ.nbr d k) ≠ 6
  · have hc : cl (H.ρ.faceLen (H.ρ.nbr d k)) ≠ 6 := by unfold cl; omega
    rw [if_pos (Or.inl hc)]
    exact S12.dir5_le_at H d k h5 h6a
  by_cases h6b : H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1)) ≠ 6
  · have hc : cl (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1))) ≠ 6 := by unfold cl; omega
    rw [if_pos (Or.inr (Or.inl hc))]
    exact dir5_le_at_right H d (k + 1) h5 h6b
  by_cases ho : o = true
  · rw [if_pos (Or.inr (Or.inr ho))]
    exact hO ho
  · have hc : ¬ (cl (H.ρ.faceLen (H.ρ.nbr d k)) ≠ 6 ∨ cl (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1))) ≠ 6 ∨
        o = true) := by
      push_neg at h6a h6b
      unfold cl
      intro h
      rcases h with h | h | h
      · omega
      · omega
      · exact ho h
    rw [if_neg hc, S12.dir_of_five H _ h5]
    exact S1315.dir5_le_two_thirds H _

/-- A row of length other than 3 and 5 sends nothing. -/
theorem dir_other (H : HK.HKData G) (d : G.Dart) (k : ℕ) (h3 : H.ρ.faceLen (H.ρ.nbr d k) ≠ 3)
    (h5 : H.ρ.faceLen (H.ρ.nbr d k) ≠ 5) : dir H (H.ρ.fdart d k).symm ≤ 0 := by
  have h := S1315.dir_le_row H d k rfl h3
  unfold S1315.dirB at h
  rw [if_neg h5] at h
  exact h

theorem wv_cl (x : ℕ) : wv (cl x) = wv x := by
  unfold wv cl
  split_ifs <;> first | rfl | (exfalso; omega)

/-! ### The general bound -/

theorem sum_range_list' (n : ℕ) (g : ℕ → ℚ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i :=
  (S1315.sum_range_list n g).symm

/-- **The general bound.** For a cluster `c` of a face of length `n ≥ 11` with rows of length other than 10,
`chf H c` plus the R10 weight of its block is at most `tabR` of its rows, the free spokes `sf` (where the link is
zero), the OT4 flags `o4` (where the 5-row sends at most `1/3`) and the clamped lengths of the end faces. -/
theorem i72_gen (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (sf o4 : List Bool) (hp : 2 ≤ c.T.path.length)
    (hrow : S1315.rowChkP c.T) (hno10 : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 ≠ 10)
    (hsf : ∀ i < c.T.path.length, sf.getD i false = true → lnk H (H.ρ.spoke c.d₀ i).symm = 0)
    (hO : ∀ k, k + 1 < c.T.path.length → c.T.rowSizes.getD k 0 = 5 → o4.getD k false = true →
      dir H (H.ρ.fdart c.d₀ k).symm ≤ 1 / 3) :
    chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      tabR c.T.rowSizes c.T.path.length sf o4
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hcf : H.ρ.face c.d₀ = H.ρ.face d₀ := c.face_d₀
  have hL0 : 11 ≤ H.ρ.faceLen (H.ρ.face c.d₀) := by rw [hcf]; exact hn
  -- abbreviations
  have hR : ∀ j, j + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ j) = c.T.rowSizes.getD j 0 :=
    fun j hj => S1315.nbr_len_row c hrow j hj
  -- the clamped lengths across the edges after and before each path vertex
  have hE' : ∀ j, j < c.T.path.length → cl (H.ρ.faceLen (H.ρ.nbr c.d₀ j)) =
      eSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) j := by
    intro j hj
    unfold eSz
    by_cases h : j + 1 < c.T.path.length
    · rw [if_pos h, hR j h]
    · rw [if_neg h, show j = c.T.path.length - 1 by omega]
  have hB' : ∀ j, j + 1 < c.T.path.length → cl (H.ρ.faceLen (H.ρ.nbr c.d₀ j)) =
      bSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) (j + 1) := by
    intro j hj
    have h0 : j + 1 ≠ 0 := by omega
    unfold bSz
    rw [if_neg h0, Nat.add_sub_cancel]
    exact hE' j (by omega)
  have hB0 : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) =
      bSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) 0 := by
    unfold bSz
    rw [if_pos rfl]
  -- the vertex bounds
  have hv : ∀ i ∈ range c.T.path.length,
      ownAmt H (H.ρ.fdart c.d₀ i) + lnk H (H.ρ.spoke c.d₀ i).symm ≤
        vBd c.T.rowSizes c.T.path.length sf
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) i := by
    intro i hi
    have hi' : i < c.T.path.length := Finset.mem_range.1 hi
    unfold vBd
    -- the faces after and before the vertex
    obtain ⟨A, B, hA, hB, hown, hlA, hlB⟩ : ∃ A B : ℕ,
        cl A = eSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) i ∧
        cl B = bSz c.T.rowSizes c.T.path.length
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) i ∧
        (∃ r : Prop, ownAmt H (H.ρ.fdart c.d₀ i) = ownVal (H.ρ.faceLen (H.ρ.face d₀)) A B r) ∧
        (A ≠ 6 → lnk H (H.ρ.spoke c.d₀ i).symm = 0) ∧ (B ≠ 6 → lnk H (H.ρ.spoke c.d₀ i).symm = 0) := by
      rcases i with _ | j
      · refine ⟨H.ρ.faceLen (H.ρ.nbr c.d₀ 0), H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)),
          hE' 0 hi', hB0, own_zero c hn1, fun h6 => lnk_zero_after c 0 h6, fun h6 => lnk_zero_before0 c hn1 h6⟩
      · refine ⟨H.ρ.faceLen (H.ρ.nbr c.d₀ (j + 1)), H.ρ.faceLen (H.ρ.nbr c.d₀ j),
          hE' (j + 1) hi', hB' j hi', own_succ c j, fun h6 => lnk_zero_after c (j + 1) h6,
          fun h6 => lnk_zero_before c j h6⟩
    obtain ⟨r, hr⟩ := hown
    have h1 : ownAmt H (H.ρ.fdart c.d₀ i) ≤ ownBd (cl A) (cl B) := by
      rw [hr]
      exact ownVal_le_bd _ _ _ _ (by omega)
    rw [hA, hB] at h1
    have h2 : lnk H (H.ρ.spoke c.d₀ i).symm ≤
        lkBd (sf.getD i false) (cl B) (cl A) := by
      unfold lkBd
      by_cases hf : sf.getD i false = true
      · rw [if_pos hf]
        exact le_of_eq (hsf i hi' hf)
      · rw [if_neg hf]
        by_cases h66 : cl B = 6 ∧ cl A = 6
        · rw [if_pos h66]
          exact S1315.lnk_le_one H _
        · rw [if_neg h66]
          have : A ≠ 6 ∨ B ≠ 6 := by unfold cl at h66; omega
          rcases this with h | h
          · exact le_of_eq (hlA h)
          · exact le_of_eq (hlB h)
    rw [hA, hB] at h2
    linarith
  -- the edge bounds
  have he : ∀ k ∈ range (c.T.path.length - 1),
      dir H (H.ρ.fdart c.d₀ k).symm ≤
        eBd c.T.rowSizes c.T.path.length o4
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) k := by
    intro k hk
    have hk' : k + 1 < c.T.path.length := by have := Finset.mem_range.1 hk; omega
    have hs := hR k hk'
    -- the dart before the edge `k`, and the faces across the edges before and after it
    obtain ⟨D, j0, hD, hDk, hLs, hRs, hLD⟩ : ∃ (D : G.Dart) (j0 : ℕ), H.ρ.face D = H.ρ.face d₀ ∧
        H.ρ.fdart D (j0 + 1) = H.ρ.fdart c.d₀ k ∧
        H.ρ.nbr D (j0 + 1) = H.ρ.nbr c.d₀ k ∧
        H.ρ.nbr D (j0 + 1 + 1) = H.ρ.nbr c.d₀ (k + 1) ∧
        cl (H.ρ.faceLen (H.ρ.nbr D j0)) = bSz c.T.rowSizes c.T.path.length
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) k := by
      rcases k with _ | j
      · refine ⟨H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1), 0, face_pre c, fdart_pre c hn1 0,
          nbr_pre c hn1 0, nbr_pre c hn1 1, ?_⟩
        rw [← hB0]
        rfl
      · refine ⟨c.d₀, j, hcf, rfl, rfl, rfl, ?_⟩
        exact hB' j (by omega)
    have hDL : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by rw [hD]; exact hn
    have hRk : cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (k + 1))) =
        eSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) (k + 1) :=
      hE' (k + 1) hk'
    unfold eBd
    by_cases h3 : c.T.rowSizes.getD k 0 = 3
    · rw [if_pos h3, ← hDk]
      have h3' : H.ρ.faceLen (H.ρ.nbr D (j0 + 1)) = 3 := by rw [hLs, hs]; exact h3
      have := dir3_le H D hDL j0 h3'
      rw [hLD, hRs, hRk] at this
      exact this
    · rw [if_neg h3]
      by_cases h5 : c.T.rowSizes.getD k 0 = 5
      · rw [if_pos h5, ← hDk]
        have h5' : H.ρ.faceLen (H.ρ.nbr D (j0 + 1)) = 5 := by rw [hLs, hs]; exact h5
        have := dir5_le_bd H D j0 h5' (o4.getD k false) (fun ho => by rw [hDk]; exact hO k hk' h5 ho)
        rw [hLD, hRs, hRk] at this
        exact this
      · rw [if_neg h5]
        exact dir_other H c.d₀ k (by rw [hs]; exact h3) (by rw [hs]; exact h5)
  -- the block weight
  have hblk := block_le H hE d₀ c (by omega) hn1 (fun j hj => by rw [hR j hj]; exact hno10 j hj)
  rw [← wv_cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))),
    ← wv_cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))] at hblk
  have h1 := Finset.sum_le_sum hv
  have h2 := Finset.sum_le_sum he
  unfold tabR
  rw [sum_range_list', sum_range_list']
  unfold chf
  linarith

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.ownVal_le_bd
#print axioms Erdos64.Planar.Top.L72.T3_le_bd
#print axioms Erdos64.Planar.Top.L72.dir5_le_bd
#print axioms Erdos64.Planar.Top.L72.i72_gen
