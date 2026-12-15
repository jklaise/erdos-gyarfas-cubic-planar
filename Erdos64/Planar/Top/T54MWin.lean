/-
Erdős Problem 64 for cubic planar graphs: the (3,5,3) window at a face of general length (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.L72Drive

/-!
# The `(3,5,3)` window at a face of general length

Let `e` be a dart of a face `f` with `11 ≤ |f| ≤ 128` such that the faces across the edges `1, 2, 3` of `e` have the
lengths `3, 5, 3` (`T1`, `F`, `T2`). The first four lemmas are copies of the length-12 lemmas of `S12T54.lean`
(`r14b_v2`, `r14b_v3`, `r5_T1`, `r5_T3`) at a general length; the others are new.

* `r14b_v2N`, `r14b_v3N`: Rule 14(b) holds at the vertices `2` and `3` of `e`.
* `r5_T1N`, `r5_T3N`: the Rule 5(b) condition fails for `T1` and for `T2`.
* `r4b_T1N`, `r4b_T3N`: if the other neighbour of `T1` (the face across the edge `0`) has length at least `10`,
  then `T1` sends `1/6` to `f` (Rule 4(b): the 3-face `T2` is adjacent to `F`, meets `f` and misses that face); the
  same for `T2` and the face across the edge `4`.
* `win_ends9`: the faces across the edges `0` and `4` both contain the top vertex of `F` (the walks around the apex
  of `T1` and of `T2`) and are distinct (Lemma 1.3), so they are adjacent and not both 9-faces ([HK] 2.3(5)).
* `T3_eq_v4`: the Rule 4(b) case of the table `T3`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Rule 14(b) and Rule 5(b) (copies of the length-12 lemmas) -/

theorem r14b_v2N (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h5 : 5 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : R14b H (H.ρ.fvert e 2) := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (S12.sep_core H e e rfl (by rw [hL]; exact h128) 1 3 h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  refine ⟨⟨H.ρ.nbr e 2, h2, S12.fvert_mem_nbr H e 2, H.ρ.nbr e 1, H.ρ.nbr e 3, hne13, h1, h3,
    S12.faceAdj_spoke H e 1, H.faceAdj_comm (S12.faceAdj_spoke H e 2), S12.pn3 H e h1 h2 h3⟩, ?_⟩
  intro y hy
  rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart e 2) (⟨(H.ρ.fvert e 2, y), hy⟩ : G.Dart) rfl
    with h | h | h
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = H.ρ.fvert e 3 := (congrArg (fun d : G.Dart => d.snd) h).trans (H.ρ.snd_fdart e 2)
    rw [hy']
    exact S12.fvert_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have hy' : y = (H.ρ.spoke e 2).snd := congrArg (fun d : G.Dart => d.snd) h
    rw [hy']
    exact S12.spoke_succ_snd_mem_nbr H e 1
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have h' : (⟨(H.ρ.fvert e 2, y), hy⟩ : G.Dart) = (H.ρ.fdart e 1).symm :=
      h.trans (S12.rot_rot_fdart_succ H e 1)
    have hy' : y = H.ρ.fvert e 1 := congrArg (fun d : G.Dart => d.snd) h'
    rw [hy']
    exact S12.fvert_mem_nbr H e 1

theorem r14b_v3N (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h5 : 5 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : R14b H (H.ρ.fvert e 3) := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (S12.sep_core H e e rfl (by rw [hL]; exact h128) 1 3 h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  refine ⟨⟨H.ρ.nbr e 2, h2, S12.fvert_succ_mem_nbr H e 2, H.ρ.nbr e 1, H.ρ.nbr e 3, hne13, h1, h3,
    S12.faceAdj_spoke H e 1, H.faceAdj_comm (S12.faceAdj_spoke H e 2), S12.pn3 H e h1 h2 h3⟩, ?_⟩
  intro y hy
  rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart e 3) (⟨(H.ρ.fvert e 3, y), hy⟩ : G.Dart) rfl
    with h | h | h
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = H.ρ.fvert e 4 := (congrArg (fun d : G.Dart => d.snd) h).trans (H.ρ.snd_fdart e 3)
    rw [hy']
    exact S12.fvert_succ_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = (H.ρ.spoke e 3).snd := congrArg (fun d : G.Dart => d.snd) h
    rw [hy']
    exact S12.spoke_snd_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have h' : (⟨(H.ρ.fvert e 3, y), hy⟩ : G.Dart) = (H.ρ.fdart e 2).symm :=
      h.trans (S12.rot_rot_fdart_succ H e 2)
    have hy' : y = H.ρ.fvert e 2 := congrArg (fun d : G.Dart => d.snd) h'
    rw [hy']
    exact S12.fvert_succ_mem_nbr H e 1

theorem r5_T1N (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : ¬ R5bcond H (H.ρ.fdart e 1).symm := by
  rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, ⟨-, hadjP⟩, ⟨-, hadjX⟩⟩
  have n0 : nz H (H.ρ.fdart e 1).symm 0 = n := (S12.nz_symm_zero H e 1).trans hL
  have n2 : nz H (H.ρ.fdart e 1).symm 2 = 5 := (S12.nz_symm_last H e 1 2 h1).trans h2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 1).symm 2 = H.ρ.nbr e 2 := S12.nbr_symm_last H e 1 2 h1
  have nb1 : H.ρ.nbr (H.ρ.fdart e 1).symm 1 = H.ρ.nbr e 0 := S12.nbr_symm_one H e 0
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  interval_cases q
  · omega
  · interval_cases p
    · omega
    · omega
    · rw [nb2] at hadjP
      rw [nb1] at hadjX
      rcases S12.pn3 H e h1 h2 h3 g hg3 hadjP with rfl | rfl
      · exact hgT rfl
      · exact (S12.sep_core H e e rfl (by rw [hL]; exact h128) 0 3 h3
          ⟨fne 3 0 (by omega) (by omega) (by norm_num), fne 3 1 (by omega) (by omega) (by norm_num)⟩
          ⟨fne 4 0 (by omega) (by omega) (by norm_num), fne 4 1 (by omega) (by omega) (by norm_num)⟩).2 hadjX
  · omega

theorem r5_T3N (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : ¬ R5bcond H (H.ρ.fdart e 3).symm := by
  rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, ⟨-, hadjP⟩, ⟨-, hadjX⟩⟩
  have n0 : nz H (H.ρ.fdart e 3).symm 0 = n := (S12.nz_symm_zero H e 3).trans hL
  have n1 : nz H (H.ρ.fdart e 3).symm 1 = 5 := (S12.nz_symm_one H e 2).trans h2
  have nb1 : H.ρ.nbr (H.ρ.fdart e 3).symm 1 = H.ρ.nbr e 2 := S12.nbr_symm_one H e 2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 3).symm 2 = H.ρ.nbr e 4 := S12.nbr_symm_last H e 3 2 h3
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  interval_cases q
  · omega
  · omega
  · interval_cases p
    · omega
    · rw [nb1] at hadjP
      rw [nb2] at hadjX
      rcases S12.pn3 H e h1 h2 h3 g hg3 hadjP with rfl | rfl
      · exact (S12.sep_core H e e rfl (by rw [hL]; exact h128) 4 1 h1
          ⟨fne 1 4 (by omega) (by omega) (by norm_num), fne 1 5 (by omega) (by omega) (by norm_num)⟩
          ⟨fne 2 4 (by omega) (by omega) (by norm_num), fne 2 5 (by omega) (by omega) (by norm_num)⟩).2 hadjX
      · exact hgT rfl
    · omega

/-! ### Rule 4(b) at the window -/

/-- The Rule 4(b) case of the table `T3`: a 5-neighbour and another neighbour of length at least `10`, receiver of
length at least `11`. -/
theorem T3_eq_v4 (p q r : ℕ) (v4 : ℚ) (P5 : Prop) (hp : 11 ≤ p)
    (h : (q = 5 ∧ 10 ≤ r) ∨ (r = 5 ∧ 10 ≤ q)) : T3 p q r v4 P5 = v4 := by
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
  have c4 : arr p q r (fun t => t = 5) (fun t => 10 ≤ t) (fun t => 10 ≤ t) := by
    rcases h with ⟨h5, h10⟩ | ⟨h5, h10⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h5, show 10 ≤ p by omega, h10⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, show 10 ≤ p by omega, h10⟩))))
  unfold T3
  rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4, if_pos (show 10 ≤ p by omega)]

/-- **Rule 4(b) at the first window 3-face.** If the face across the edge `0` has length at least `10`, the
3-face `T1` sends `1/6`. -/
theorem r4b_T1N (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) (hY : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 0)) :
    dir H (H.ρ.fdart e 1).symm ≤ 1 / 6 := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hsep := S12.sep_core H e e rfl (by rw [hL]; exact h128) 0 3 h3
    ⟨fne 3 0 (by omega) (by omega) (by norm_num), fne 3 1 (by omega) (by omega) (by norm_num)⟩
    ⟨fne 4 0 (by omega) (by omega) (by norm_num), fne 4 1 (by omega) (by omega) (by norm_num)⟩
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (S12.sep_core H e e rfl (by rw [hL]; exact h128) 1 3 h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  have n0 : nz H (H.ρ.fdart e 1).symm 0 = n := (S12.nz_symm_zero H e 1).trans hL
  have n1 : nz H (H.ρ.fdart e 1).symm 1 = H.ρ.faceLen (H.ρ.nbr e 0) := S12.nz_symm_one H e 0
  have n2 : nz H (H.ρ.fdart e 1).symm 2 = 5 := (S12.nz_symm_last H e 1 2 h1).trans h2
  have nb0 : H.ρ.nbr (H.ρ.fdart e 1).symm 0 = H.ρ.face e := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 1).symm 0).symm = _
    rw [H.ρ.fdart_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]
  have nb1 : H.ρ.nbr (H.ρ.fdart e 1).symm 1 = H.ρ.nbr e 0 := S12.nbr_symm_one H e 0
  have nb2 : H.ρ.nbr (H.ρ.fdart e 1).symm 2 = H.ρ.nbr e 2 := S12.nbr_symm_last H e 1 2 h1
  have hfd : H.ρ.face (H.ρ.fdart e 1).symm = H.ρ.nbr e 1 := rfl
  have hadj23 : Adjc H (H.ρ.nbr e 2) (H.ρ.nbr e 3) := by
    refine ⟨fun h => ?_, H.faceAdj_comm (S12.faceAdj_spoke H e 2)⟩
    have h' := congrArg H.ρ.faceLen h
    rw [h2, h3] at h'
    norm_num at h'
  have hR4 : R4bcond H (H.ρ.fdart e 1).symm :=
    ⟨2, by norm_num, n2, H.ρ.nbr e 3, h3, fun h => hne13 (h.trans hfd).symm, by rw [nb2]; exact hadj23⟩
  have hdis1 : dis4 H (H.ρ.fdart e 1).symm 1 := by
    refine ⟨H.ρ.nbr e 3, h3, fun h => hne13 (h.trans hfd).symm, ⟨2, by norm_num, n2, by rw [nb2]; exact hadj23⟩, ?_⟩
    rw [nb1, Finset.disjoint_left]
    intro u hu0 hu3
    obtain ⟨e', he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic hsep.1 hu0 hu3
    exact hsep.2 ⟨e', he1, he2⟩
  have hndis0 : ¬ dis4 H (H.ρ.fdart e 1).symm 0 := by
    rintro ⟨g, hg3, hgd, ⟨p, hp, hp5, hadj⟩, hdisj⟩
    have hp2 : p = 2 := by
      interval_cases p
      · rw [n0] at hp5; omega
      · rw [n1] at hp5; omega
      · rfl
    subst hp2
    rw [nb2] at hadj
    rcases S12.pn3 H e h1 h2 h3 g hg3 hadj.2 with rfl | rfl
    · exact hgd rfl
    · rw [nb0] at hdisj
      exact Finset.disjoint_left.1 hdisj (H.ρ.fvert_mem_faceVerts_ex e 3) (S12.fvert_mem_nbr H e 3)
  have hk : nz H (H.ρ.fdart e 1).symm 1 ≠ 5 := by rw [n1]; omega
  have hamt : amt4b H (H.ρ.fdart e 1).symm = 1 / 6 := by
    unfold amt4b
    simp only [hk, ↓reduceIte, hndis0, hdis1, false_and, not_false_eq_true, and_self, true_and]
  rw [S12.dir_of_three H (H.ρ.fdart e 1).symm h1, dir3_eq_T3, if_pos hR4, hamt, n0, n1, n2]
  exact le_of_eq (T3_eq_v4 _ _ _ _ _ h11 (Or.inr ⟨rfl, hY⟩))

/-- **Rule 4(b) at the second window 3-face.** If the face across the edge `4` has length at least `10`, the
3-face `T2` sends `1/6`. -/
theorem r4b_T3N (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) (hY : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 4)) :
    dir H (H.ρ.fdart e 3).symm ≤ 1 / 6 := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hsep := S12.sep_core H e e rfl (by rw [hL]; exact h128) 4 1 h1
    ⟨fne 1 4 (by omega) (by omega) (by norm_num), fne 1 5 (by omega) (by omega) (by norm_num)⟩
    ⟨fne 2 4 (by omega) (by omega) (by norm_num), fne 2 5 (by omega) (by omega) (by norm_num)⟩
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (S12.sep_core H e e rfl (by rw [hL]; exact h128) 1 3 h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  have n0 : nz H (H.ρ.fdart e 3).symm 0 = n := (S12.nz_symm_zero H e 3).trans hL
  have n1 : nz H (H.ρ.fdart e 3).symm 1 = 5 := (S12.nz_symm_one H e 2).trans h2
  have n2 : nz H (H.ρ.fdart e 3).symm 2 = H.ρ.faceLen (H.ρ.nbr e 4) := S12.nz_symm_last H e 3 2 h3
  have nb0 : H.ρ.nbr (H.ρ.fdart e 3).symm 0 = H.ρ.face e := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 3).symm 0).symm = _
    rw [H.ρ.fdart_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]
  have nb1 : H.ρ.nbr (H.ρ.fdart e 3).symm 1 = H.ρ.nbr e 2 := S12.nbr_symm_one H e 2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 3).symm 2 = H.ρ.nbr e 4 := S12.nbr_symm_last H e 3 2 h3
  have hfd : H.ρ.face (H.ρ.fdart e 3).symm = H.ρ.nbr e 3 := rfl
  have hadj21 : Adjc H (H.ρ.nbr e 2) (H.ρ.nbr e 1) := by
    refine ⟨fun h => ?_, S12.faceAdj_spoke H e 1⟩
    have h' := congrArg H.ρ.faceLen h
    rw [h2, h1] at h'
    norm_num at h'
  have hR4 : R4bcond H (H.ρ.fdart e 3).symm :=
    ⟨1, by norm_num, n1, H.ρ.nbr e 1, h1, fun h => hne13 (h.trans hfd), by rw [nb1]; exact hadj21⟩
  have hdis2 : dis4 H (H.ρ.fdart e 3).symm 2 := by
    refine ⟨H.ρ.nbr e 1, h1, fun h => hne13 (h.trans hfd), ⟨1, by norm_num, n1, by rw [nb1]; exact hadj21⟩, ?_⟩
    rw [nb2, Finset.disjoint_left]
    intro u hu4 hu1
    obtain ⟨e', he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic hsep.1 hu4 hu1
    exact hsep.2 ⟨e', he1, he2⟩
  have hndis0 : ¬ dis4 H (H.ρ.fdart e 3).symm 0 := by
    rintro ⟨g, hg3, hgd, ⟨p, hp, hp5, hadj⟩, hdisj⟩
    have hp1 : p = 1 := by
      interval_cases p
      · rw [n0] at hp5; omega
      · rfl
      · rw [n2] at hp5; omega
    subst hp1
    rw [nb1] at hadj
    rcases S12.pn3 H e h1 h2 h3 g hg3 hadj.2 with rfl | rfl
    · rw [nb0] at hdisj
      exact Finset.disjoint_left.1 hdisj (H.ρ.fvert_mem_faceVerts_ex e 1) (S12.fvert_mem_nbr H e 1)
    · exact hgd rfl
  have hamt : amt4b H (H.ρ.fdart e 3).symm = 1 / 6 := by
    unfold amt4b
    simp only [n1, ↓reduceIte, hndis0, hdis2, false_and, not_false_eq_true, and_self, true_and]
  rw [S12.dir_of_three H (H.ρ.fdart e 3).symm h3, dir3_eq_T3, if_pos hR4, hamt, n0, n1, n2]
  exact le_of_eq (T3_eq_v4 _ _ _ _ _ h11 (Or.inl ⟨rfl, hY⟩))

/-! ### The faces before and after the window -/

/-- **The faces across the edges `0` and `4` are not both 9-faces.** Both contain the top vertex `t` of `F`:
around the apex `a` of `T1` the darts are `a → t` (on `F`), `a → v1` (on the face across the edge `0`) and
`a → v2` (on `T1`), so the face across `a → t` is the face across the edge `0`; the same at the apex of `T2`. The
two faces are distinct (Lemma 1.3 at the edge `0`), hence adjacent. -/
theorem win_ends9 (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h6 : 6 ≤ n) (h128 : n ≤ 128)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) :
    ¬ (H.ρ.faceLen (H.ρ.nbr e 0) = 9 ∧ H.ρ.faceLen (H.ρ.nbr e 4) = 9) := by
  rintro ⟨h90, h94⟩
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  -- the apex of `T1`
  have hx1 : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.rot (H.ρ.spoke e 2).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 1) :=
      H.ρ.fdart_succ _ 1
    rw [h, S12.fdart_symm_one, H.ρ.facePerm_apply]
  have hx3 : (H.ρ.spoke e 2).symm = H.ρ.rot (H.ρ.spoke e 1).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 1).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 1).symm 1) :=
      H.ρ.fdart_succ _ 1
    rw [S12.fdart_symm_last H e 1 2 h1, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
    exact h
  have hr1 : H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 2) = (H.ρ.spoke e 1).symm := by
    rw [hx1, hx3, H.ρ.rot_rot_rot H.cubic]
  have hX0 : H.ρ.nbr (H.ρ.fdart e 2).symm 2 = H.ρ.nbr e 0 := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm = _
    rw [← H.ρ.face_rot, hr1]
    exact H.ρ.face_spoke_succ_symm e H.cubic 0
  have ht0 : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 0) := by
    rw [← hX0]
    exact S12.fvert_succ_mem_nbr H _ 2
  -- the apex of `T2`
  have hz2 : (H.ρ.spoke e 4).symm = H.ρ.rot (H.ρ.spoke e 3).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 3).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 3).symm 1) :=
      H.ρ.fdart_succ _ 1
    rw [S12.fdart_symm_last H e 3 2 h3, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
    exact h
  have hz1 : (H.ρ.spoke e 3).symm = H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 2).symm 4 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 3) :=
      H.ρ.fdart_succ _ 3
    rw [S12.fdart_symm_last H e 2 4 h2, H.ρ.facePerm_apply] at h
    exact h
  have hz3 : H.ρ.rot (H.ρ.spoke e 4).symm = (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := by
    rw [hz2, hz1, H.ρ.rot_rot_rot H.cubic]
  have hf4 : H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm = H.ρ.nbr e 4 := by
    rw [← hz3, ← H.ρ.facePerm_apply, H.ρ.face_facePerm, H.ρ.face_spoke]
  have ht4 : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 4) := by
    have h := H.ρ.snd_mem_faceVerts (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm
    rw [hf4] at h
    exact h
  -- the two faces are distinct
  have hne : H.ρ.nbr e 0 ≠ H.ρ.nbr e 4 := by
    intro h
    have hu : H.ρ.fvert e 4 ∈ H.ρ.faceVerts (H.ρ.nbr e 0) := by
      rw [h]
      exact S12.fvert_mem_nbr H e 4
    have hn' : H.ρ.face (H.ρ.fdart e 0) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart e 0).symm ∉ H.exc := by
      left
      rw [H.ρ.face_fdart]
      exact H.normal_of_faceLen_le (by rw [hL]; exact h128)
    have hx : H.ρ.fvert e 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart e 0)) := by
      rw [H.ρ.face_fdart]
      exact H.ρ.fvert_mem_faceVerts_ex e 4
    rcases H.common_vertex_two_faces (H.ρ.fdart e 0) hn' hx hu with h' | h'
    · exact fne 4 0 (by omega) (by omega) (by norm_num) h'
    · exact fne 4 1 (by omega) (by omega) (by norm_num) (h'.trans (H.ρ.snd_fdart e 0))
  obtain ⟨e', he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic hne ht0 ht4
  exact H.item23_five _ _ h90 h94 hne ⟨e', he1, he2⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.r14b_v2N
#print axioms Erdos64.Planar.Top.T54M.r14b_v3N
#print axioms Erdos64.Planar.Top.T54M.r5_T1N
#print axioms Erdos64.Planar.Top.T54M.r5_T3N
#print axioms Erdos64.Planar.Top.T54M.T3_eq_v4
#print axioms Erdos64.Planar.Top.T54M.r4b_T1N
#print axioms Erdos64.Planar.Top.T54M.r4b_T3N
#print axioms Erdos64.Planar.Top.T54M.win_ends9
