/-
Erdős Problem 64 for cubic planar graphs: the charge of a cluster at a face of general length, with the (3,5,3)
windows and without the R10 block weight (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MWin

/-!
# A general bound for `chf` with the `(3,5,3)` windows

`chf_genW` is `L72.i72_gen` without the R10 block weight (so it needs no `Exc10`), with window flags `wn`: the flag
`wn[s]` marks the rows `s, s + 1, s + 2` of lengths `3, 5, 3`. For such a window
* the own amounts at the path vertices `s + 1`, `s + 2` are at most `2/3` (Rule 14(b), `own_win`);
* the 3-rows `s` and `s + 2` are bounded by `T3W`: `T3Bd` with the value `5/6` (Rule 5(b) off) at the neighbour
  pair `(5, 9)` and the value `1/6` (Rule 4(b)) next to a face of length at least `10` (`dir_T1W`, `dir_T3W`);
* `win_ends_c`: the faces across the edges `s - 1` and `s + 3` are not both 9-faces.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The bound functions (computable) -/

/-- The path vertex `i` is a middle vertex of a window. -/
def midW (wn : List Bool) (i : ℕ) : Bool :=
  (decide (1 ≤ i) && wn.getD (i - 1) false) || (decide (2 ≤ i) && wn.getD (i - 2) false)

/-- The row `k` is a 3-face of a window. -/
def triW (wn : List Bool) (k : ℕ) : Bool :=
  wn.getD k false || (decide (2 ≤ k) && wn.getD (k - 2) false)

/-- `T3Bd` with Rule 5(b) off. -/
def T3W5 (q r : ℕ) : ℚ := if (q = 5 ∧ r = 9) ∨ (q = 9 ∧ r = 5) then 5 / 6 else T3Bd q r

/-- The bound of a window 3-face: Rule 4(b) amount `1/6` next to a face of length at least `10`. -/
def T3W (q r : ℕ) : ℚ := if (q = 5 ∧ 10 ≤ r) ∨ (r = 5 ∧ 10 ≤ q) then 1 / 6 else T3W5 q r

/-- The bound at the path vertex `i`. -/
def vBdW (rs : List ℕ) (p : ℕ) (sf wn : List Bool) (x0 xk i : ℕ) : ℚ :=
  (if midW wn i = true then 2 / 3 else ownBd (eSz rs p xk i) (bSz rs p x0 xk i)) +
    lkBd (sf.getD i false) (bSz rs p x0 xk i) (eSz rs p xk i)

/-- The bound at the path edge `k`. -/
def eBdW (rs : List ℕ) (p : ℕ) (o4 wn : List Bool) (x0 xk k : ℕ) : ℚ :=
  if rs.getD k 0 = 3 then
    (if triW wn k = true then T3W (bSz rs p x0 xk k) (eSz rs p xk (k + 1))
      else T3Bd (bSz rs p x0 xk k) (eSz rs p xk (k + 1)))
  else if rs.getD k 0 = 5 then d5Bd (bSz rs p x0 xk k) (eSz rs p xk (k + 1)) (o4.getD k false)
  else 0

/-- The bound of `chf`. -/
def tabW (rs : List ℕ) (p : ℕ) (sf o4 wn : List Bool) (x0 xk : ℕ) : ℚ :=
  ((List.range p).map (vBdW rs p sf wn x0 xk)).sum + ((List.range (p - 1)).map (eBdW rs p o4 wn x0 xk)).sum

/-! ### The rule values -/

/-- The `(5, 9, ≥ 11)` case of the table `T3` with Rule 5(b) off. -/
theorem T3_59 (p : ℕ) (v4 : ℚ) (P5 : Prop) (hp : 11 ≤ p) (hP : ¬ P5) (q r : ℕ)
    (h : (q = 5 ∧ r = 9) ∨ (q = 9 ∧ r = 5)) : T3 p q r v4 P5 = 5 / 6 := by
  have c1 : ¬ (arr p q r (fun t => 11 ≤ t) (fun t => 11 ≤ t) (fun t => 11 ≤ t) ∨
      arr p q r (fun t => t = 10) (fun t => t = 10) (fun t => 10 ≤ t)) := by
    intro hc
    (simp only [arr] at hc) <;> omega
  have c2 : ¬ arr p q r (fun t => t = 10) (fun t => 11 ≤ t) (fun t => 11 ≤ t) := by
    intro hc
    (simp only [arr] at hc) <;> omega
  have c3 : ¬ arr p q r (fun t => t = 9) (fun t => 11 ≤ t) (fun t => 11 ≤ t) := by
    intro hc
    (simp only [arr] at hc) <;> omega
  have c4 : ¬ arr p q r (fun t => t = 5) (fun t => 10 ≤ t) (fun t => 10 ≤ t) := by
    intro hc
    (simp only [arr] at hc) <;> omega
  have c5 : arr p q r (fun t => t = 5) (fun t => t = 9) (fun t => 11 ≤ t) := by
    rcases h with ⟨h5, h9⟩ | ⟨h9, h5⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h9, hp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, h9, hp⟩))))
  have hp9 : p ≠ 9 := by omega
  unfold T3
  rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5, if_neg hP, if_neg hp9, if_pos hp]

theorem T3_le_W5 (p q r : ℕ) (v4 : ℚ) (P5 : Prop) (hp : 11 ≤ p) (hv : v4 ≤ 5 / 6) (hP : ¬ P5) :
    T3 p q r v4 P5 ≤ T3W5 (cl q) (cl r) := by
  unfold T3W5
  by_cases h : (cl q = 5 ∧ cl r = 9) ∨ (cl q = 9 ∧ cl r = 5)
  · rw [if_pos h]
    have h' : (q = 5 ∧ r = 9) ∨ (q = 9 ∧ r = 5) := by unfold cl at h; omega
    exact le_of_eq (T3_59 p v4 P5 hp hP q r h')
  · rw [if_neg h]
    exact T3_le_bd p q r v4 P5 hp hv

theorem ownVal_53 (n : ℕ) (r : Prop) (hr : r) (h9 : 9 ≤ n) : ownVal n 5 3 r = 2 / 3 := by
  have h12 : ¬ P12 n 5 3 := by unfold P12; omega
  have h13 : ¬ P13 n 5 3 := by unfold P13; omega
  have h14 : P14 n 5 3 := by unfold P14; omega
  unfold ownVal
  rw [if_neg h12, if_neg h13, if_pos h14, if_pos hr, if_pos h9]

theorem ownVal_35 (n : ℕ) (r : Prop) (hr : r) (h9 : 9 ≤ n) : ownVal n 3 5 r = 2 / 3 := by
  have h12 : ¬ P12 n 3 5 := by unfold P12; omega
  have h13 : ¬ P13 n 3 5 := by unfold P13; omega
  have h14 : P14 n 3 5 := by unfold P14; omega
  unfold ownVal
  rw [if_neg h12, if_neg h13, if_pos h14, if_pos hr, if_pos h9]

/-! ### The window 3-faces at a dart -/

theorem dir_T1W (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) :
    dir H (H.ρ.fdart e 1).symm ≤
      T3W (cl (H.ρ.faceLen (H.ρ.nbr e 0))) (cl (H.ρ.faceLen (H.ρ.nbr e 2))) := by
  by_cases h10 : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 0)
  · have hc : (cl (H.ρ.faceLen (H.ρ.nbr e 0)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 0))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_pos hc]
    exact r4b_T1N H e n hL h11 h128 h1 h2 h3 h10
  · have hc : ¬ ((cl (H.ρ.faceLen (H.ρ.nbr e 0)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 0)))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_neg hc]
    exact (le_of_eq (dir3_atN H e 0 h1)).trans
      (T3_le_W5 _ _ _ _ _ (by rw [hL]; exact h11) (S12.v4_le H _) (r5_T1N H e n hL h11 h128 h1 h2 h3))

theorem dir_T3W (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) :
    dir H (H.ρ.fdart e 3).symm ≤
      T3W (cl (H.ρ.faceLen (H.ρ.nbr e 2))) (cl (H.ρ.faceLen (H.ρ.nbr e 4))) := by
  by_cases h10 : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 4)
  · have hc : (cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 4))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 4)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_pos hc]
    exact r4b_T3N H e n hL h11 h128 h1 h2 h3 h10
  · have hc : ¬ ((cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 4))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 4)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2)))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_neg hc]
    exact (le_of_eq (dir3_atN H e 2 h3)).trans
      (T3_le_W5 _ _ _ _ _ (by rw [hL]; exact h11) (S12.v4_le H _) (r5_T3N H e n hL h11 h128 h1 h2 h3))

/-! ### Windows at a cluster -/

/-- The darts of `f` read from the dart `s` positions after the dart before the path. -/
theorem win_dart {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F) (s j : ℕ) :
    H.ρ.fdart (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) s) (j + 1) = H.ρ.fdart c.d₀ (s + j) := by
  rw [S12.fdart_fdart', show j + 1 + s = s + j + 1 by omega, fdart_pre c hn]

theorem win_nbr {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F) (s j : ℕ) :
    H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) s) (j + 1) = H.ρ.nbr c.d₀ (s + j) := by
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) s) (j + 1)).symm =
    H.ρ.face (H.ρ.fdart c.d₀ (s + j)).symm
  rw [win_dart c hn s j]

theorem win_face {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (s : ℕ) :
    H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) s) = F :=
  (H.ρ.face_fdart _ s).trans (face_pre c)

/-- The three window faces at the dart `s` positions after the dart before the path. -/
theorem win_lens {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (hrow : S1315.rowChkP c.T) (s : ℕ) (hs : s + 3 < c.T.path.length) (h1 : c.T.rowSizes.getD s 0 = 3)
    (h2 : c.T.rowSizes.getD (s + 1) 0 = 5) (h3 : c.T.rowSizes.getD (s + 2) 0 = 3) :
    H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) s) 1) = 3 ∧
      H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) s) 2) = 5 ∧
      H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) s) 3) = 3 :=
  ⟨(congrArg H.ρ.faceLen (win_nbr c hn s 0)).trans ((S1315.nbr_len_row c hrow (s + 0) (by omega)).trans h1),
    (congrArg H.ρ.faceLen (win_nbr c hn s 1)).trans ((S1315.nbr_len_row c hrow (s + 1) (by omega)).trans h2),
    (congrArg H.ρ.faceLen (win_nbr c hn s 2)).trans ((S1315.nbr_len_row c hrow (s + 2) (by omega)).trans h3)⟩

/-- **Rule 14(b) at a window of a cluster**: the own amounts at the path vertices `s + 1` and `s + 2`. -/
theorem own_win (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (hrow : S1315.rowChkP c.T)
    (s : ℕ) (hs : s + 3 < c.T.path.length) (h1 : c.T.rowSizes.getD s 0 = 3)
    (h2 : c.T.rowSizes.getD (s + 1) 0 = 5) (h3 : c.T.rowSizes.getD (s + 2) 0 = 3) :
    ownAmt H (H.ρ.fdart c.d₀ (s + 1)) ≤ 2 / 3 ∧ ownAmt H (H.ρ.fdart c.d₀ (s + 2)) ≤ 2 / 3 := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  obtain ⟨e1, e2, e3⟩ := win_lens c hn1 hrow s hs h1 h2 h3
  have hfe : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s)) =
      H.ρ.faceLen (H.ρ.face d₀) := by rw [win_face c s]
  have hr2 := r14b_v2N H _ _ hfe (by omega) h128 e1 e2 e3
  have hr3 := r14b_v3N H _ _ hfe (by omega) h128 e1 e2 e3
  constructor
  · have h : ownAmt H (H.ρ.fdart c.d₀ (s + 1)) =
        ownVal (H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s)))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 2))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 1))
          (R14b H (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 2)) := by
      rw [← win_dart c hn1 s 1]
      exact S12.ownAmt_succ H _ 1
    rw [h, hfe, e2, e1]
    exact le_of_eq (ownVal_53 _ _ hr2 (by omega))
  · have h : ownAmt H (H.ρ.fdart c.d₀ (s + 2)) =
        ownVal (H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s)))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 3))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 2))
          (R14b H (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 3)) := by
      rw [← win_dart c hn1 s 2]
      exact S12.ownAmt_succ H _ 2
    rw [h, hfe, e3, e2]
    exact le_of_eq (ownVal_35 _ _ hr3 (by omega))

/-- **The faces before and after a window of a cluster are not both 9-faces.** -/
theorem win_ends_c (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (hrow : S1315.rowChkP c.T)
    (s : ℕ) (hs : s + 3 < c.T.path.length) (h1 : c.T.rowSizes.getD s 0 = 3)
    (h2 : c.T.rowSizes.getD (s + 1) 0 = 5) (h3 : c.T.rowSizes.getD (s + 2) 0 = 3) :
    ¬ (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) = 9 ∧
      H.ρ.faceLen (H.ρ.nbr c.d₀ (s + 3)) = 9) := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  obtain ⟨e1, e2, e3⟩ := win_lens c hn1 hrow s hs h1 h2 h3
  have hfe : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s)) =
      H.ρ.faceLen (H.ρ.face d₀) := by rw [win_face c s]
  have h := win_ends9 H _ _ hfe (by omega) h128 e1 e2 e3
  have h4 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 4 =
      H.ρ.nbr c.d₀ (s + 3) := win_nbr c hn1 s 3
  rw [h4] at h
  exact h

/-! ### The general bound -/

/-- **The general bound with windows.** For a cluster `c` of a face of length `n` with `11 ≤ n ≤ 128`, `chf H c`
is at most `tabW` of its rows, the free spokes `sf`, the OT4 flags `o4`, the window flags `wn` and the clamped
lengths of the end faces. -/
theorem chf_genW (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (sf o4 wn : List Bool)
    (hp : 2 ≤ c.T.path.length) (hrow : S1315.rowChkP c.T)
    (hsf : ∀ i < c.T.path.length, sf.getD i false = true → lnk H (H.ρ.spoke c.d₀ i).symm = 0)
    (hO : ∀ k, k + 1 < c.T.path.length → c.T.rowSizes.getD k 0 = 5 → o4.getD k false = true →
      dir H (H.ρ.fdart c.d₀ k).symm ≤ 1 / 3)
    (hwn : ∀ s, wn.getD s false = true → s + 3 < c.T.path.length ∧ c.T.rowSizes.getD s 0 = 3 ∧
      c.T.rowSizes.getD (s + 1) 0 = 5 ∧ c.T.rowSizes.getD (s + 2) 0 = 3) :
    chf H c ≤ tabW c.T.rowSizes c.T.path.length sf o4 wn
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hcf : H.ρ.face c.d₀ = H.ρ.face d₀ := c.face_d₀
  have hR : ∀ j, j + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ j) = c.T.rowSizes.getD j 0 :=
    fun j hj => S1315.nbr_len_row c hrow j hj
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
  -- the face before the path edge `k`, read from the dart before the path
  have hBP : ∀ k, k < c.T.path.length →
      cl (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) k)) =
        bSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) k := by
    intro k hk
    rcases k with _ | j
    · exact hB0
    · rw [nbr_pre c hn1 j]
      exact hB' j (by omega)
  -- the vertex bounds
  have hv : ∀ i ∈ range c.T.path.length,
      ownAmt H (H.ρ.fdart c.d₀ i) + lnk H (H.ρ.spoke c.d₀ i).symm ≤
        vBdW c.T.rowSizes c.T.path.length sf wn
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
          (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) i := by
    intro i hi
    have hi' : i < c.T.path.length := Finset.mem_range.1 hi
    unfold vBdW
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
    have h1 : ownAmt H (H.ρ.fdart c.d₀ i) ≤ (if midW wn i = true then 2 / 3 else ownBd (cl A) (cl B)) := by
      by_cases hm : midW wn i = true
      · rw [if_pos hm]
        unfold midW at hm
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
        rcases hm with ⟨h1i, hw⟩ | ⟨h2i, hw⟩
        · obtain ⟨hs, w1, w2, w3⟩ := hwn (i - 1) hw
          have h := (own_win H d₀ hn h128 c hrow (i - 1) hs w1 w2 w3).1
          rwa [show i - 1 + 1 = i by omega] at h
        · obtain ⟨hs, w1, w2, w3⟩ := hwn (i - 2) hw
          have h := (own_win H d₀ hn h128 c hrow (i - 2) hs w1 w2 w3).2
          rwa [show i - 2 + 2 = i by omega] at h
      · rw [if_neg hm, hr]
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
        eBdW c.T.rowSizes c.T.path.length o4 wn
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
    unfold eBdW
    by_cases h3 : c.T.rowSizes.getD k 0 = 3
    · rw [if_pos h3]
      by_cases ht : triW wn k = true
      · rw [if_pos ht]
        unfold triW at ht
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
        rcases ht with hw | ⟨h2k, hw⟩
        · -- the first 3-face of the window `s = k`
          obtain ⟨hs3, w1, w2, w3⟩ := hwn k hw
          obtain ⟨e1, e2, e3⟩ := win_lens c hn1 hrow k hs3 w1 w2 w3
          have hfe : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) k)) =
              H.ρ.faceLen (H.ρ.face d₀) := by rw [win_face c k]
          have hd := dir_T1W H _ _ hfe hn h128 e1 e2 e3
          have hd1 : H.ρ.fdart (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) k) 1 =
              H.ρ.fdart c.d₀ k := win_dart c hn1 k 0
          have hn0 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) k) 0 =
              H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) k := rfl
          have hn2 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) k) 2 =
              H.ρ.nbr c.d₀ (k + 1) := win_nbr c hn1 k 1
          rw [hd1, hn0, hn2, hBP k (by omega), hRk] at hd
          exact hd
        · -- the second 3-face of the window `s = k - 2`
          obtain ⟨hs3, w1, w2, w3⟩ := hwn (k - 2) hw
          obtain ⟨e1, e2, e3⟩ := win_lens c hn1 hrow (k - 2) hs3 w1 w2 w3
          have hfe : H.ρ.faceLen
              (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (k - 2))) =
              H.ρ.faceLen (H.ρ.face d₀) := by rw [win_face c (k - 2)]
          have hd := dir_T3W H _ _ hfe hn h128 e1 e2 e3
          have hd3 : H.ρ.fdart (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (k - 2)) 3 =
              H.ρ.fdart c.d₀ k := by
            have h := win_dart c hn1 (k - 2) 2
            rw [show k - 2 + 2 = k by omega] at h
            exact h
          have hn2 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (k - 2)) 2 =
              H.ρ.nbr c.d₀ (k - 1) := by
            have h := win_nbr c hn1 (k - 2) 1
            rw [show k - 2 + 1 = k - 1 by omega] at h
            exact h
          have hn4 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (k - 2)) 4 =
              H.ρ.nbr c.d₀ (k + 1) := by
            have h := win_nbr c hn1 (k - 2) 3
            rw [show k - 2 + 3 = k + 1 by omega] at h
            exact h
          rw [hd3, hn2, hn4, hE' (k - 1) (by omega), hRk] at hd
          have hbk : bSz c.T.rowSizes c.T.path.length
              (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
              (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) k =
              eSz c.T.rowSizes c.T.path.length (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) (k - 1) := by
            have hk0 : k ≠ 0 := by omega
            unfold bSz
            rw [if_neg hk0]
          rw [hbk]
          exact hd
      · rw [if_neg ht, ← hDk]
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
  have h1 := Finset.sum_le_sum hv
  have h2 := Finset.sum_le_sum he
  unfold tabW
  rw [sum_range_list', sum_range_list']
  unfold chf
  linarith

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.T3_le_W5
#print axioms Erdos64.Planar.Top.T54M.dir_T1W
#print axioms Erdos64.Planar.Top.T54M.dir_T3W
#print axioms Erdos64.Planar.Top.T54M.own_win
#print axioms Erdos64.Planar.Top.T54M.win_ends_c
#print axioms Erdos64.Planar.Top.T54M.chf_genW
