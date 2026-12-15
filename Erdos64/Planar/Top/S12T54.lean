/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 bounds for the keys 1-4 at faces of length 12 (agent S12,
2026-12-02).
-/
module

public import Erdos64.Planar.Top.S12Local

/-!
# Charge bounds for the keys 1-4 at faces of length 12 (`ChfTableAt H 12 allowed12 u12`)

`u12 = (3/2, 7/2, 1, 4)` for the keys 1-4. The values 3/2 and 1 of the keys 1 and 3 are the Table 5.4 values
(`t54max`); the values 7/2 and 4 of the keys 2 and 4 are weaker than `t54max` (8/3) and still close the LP of
the bridge at 12 (`S12Face12.lean`).

The charge of a cluster at a face of length 12 has no link terms (`lnk_zero12`). The window of a cluster is
read from the dart `e = fdart c.d₀ 11` (one position before the path): `nbr e 0` is the face before the path,
`nbr e (k + 1)` the face across the path edge `k`.
* Key 1 `(3)`: the faces before and after are not 6-faces (`nbr_ne_six`) and not 5-faces (NL-P: a `(5,3)` or
  `(3,5)` cluster would contain the cluster of `Π_f`); then each own amount is at most `1/2` and the 3-face
  sends at most `1/2`.
* Key 3 `(5)`: the faces before and after are not 3-faces (NL-P) and the face before is not a 6-face; then each
  own amount is `1/3` and the 5-face sends at most `1/3`.
* Key 2 `(3,5)`, `(5,3)`: the 5-face sends nothing (it has a 3-neighbour); at the 3-face end own amount plus
  direct amount is at most `3/2`; the two other own amounts are at most 1.
* Key 4 `(3,5,3)`: the only 3-faces adjacent to the 5-face are the two 3-faces of the cluster (`pn3`), so Rule
  14(b) holds at the two middle vertices (own amounts `2/3`) and the Rule 5(b) condition fails for both 3-faces;
  then each end contributes at most `4/3`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S12

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The per-key bounds at length 12 (index = key). -/
def u12 (k : ℕ) : ℚ := [0, 3 / 2, 7 / 2, 1, 4].getD k 0

theorem ownAmt_le_one (H : HK.HKData G) (d : G.Dart) : ownAmt H d ≤ 1 := by
  unfold ownAmt
  exact ownVal_le_one _ _ _ _

/-! ### The charge of a short cluster at a face of length 12 -/

theorem chf_p2 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 12)
    (hp : c.T.path.length = 2) :
    chf H c = ownAmt H (H.ρ.fdart c.d₀ 0) + ownAmt H (H.ρ.fdart c.d₀ 1) +
      dir H (H.ρ.fdart c.d₀ 0).symm := by
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = 12 := by rw [c.face_d₀]; exact hF
  unfold chf
  rw [hp]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    lnk_zero12 H c.d₀ hL, add_zero] <;> ring

theorem chf_p3 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 12)
    (hp : c.T.path.length = 3) :
    chf H c = ownAmt H (H.ρ.fdart c.d₀ 0) + ownAmt H (H.ρ.fdart c.d₀ 1) +
      ownAmt H (H.ρ.fdart c.d₀ 2) + dir H (H.ρ.fdart c.d₀ 0).symm + dir H (H.ρ.fdart c.d₀ 1).symm := by
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = 12 := by rw [c.face_d₀]; exact hF
  unfold chf
  rw [hp]
  simp only [show (3 : ℕ) - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    lnk_zero12 H c.d₀ hL, add_zero] <;> ring

theorem chf_p4 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 12)
    (hp : c.T.path.length = 4) :
    chf H c = ownAmt H (H.ρ.fdart c.d₀ 0) + ownAmt H (H.ρ.fdart c.d₀ 1) +
      ownAmt H (H.ρ.fdart c.d₀ 2) + ownAmt H (H.ρ.fdart c.d₀ 3) + dir H (H.ρ.fdart c.d₀ 0).symm +
      dir H (H.ρ.fdart c.d₀ 1).symm + dir H (H.ρ.fdart c.d₀ 2).symm := by
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = 12 := by rw [c.face_d₀]; exact hF
  unfold chf
  rw [hp]
  simp only [show (4 : ℕ) - 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    lnk_zero12 H c.d₀ hL, add_zero] <;> ring

/-- The own amount at the path vertex `k`, read from the dart `e` one position before the path. -/
theorem own_core (H : HK.HKData G) (e d : G.Dart) (he : ∀ k, H.ρ.fdart e (k + 1) = H.ρ.fdart d k)
    (hLe : H.ρ.faceLen (H.ρ.face e) = 12) (k : ℕ) :
    ownAmt H (H.ρ.fdart d k) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e (k + 1)))
      (H.ρ.faceLen (H.ρ.nbr e k)) (R14b H (H.ρ.fvert e (k + 1))) := by
  rw [← he k, ownAmt_succ, hLe]

/-! ### Rule 14(b) and Rule 5(b) in the `(3,5,3)` window -/

theorem r14b_v2 (H : HK.HKData G) (e : G.Dart) (hL : H.ρ.faceLen (H.ρ.face e) = 12)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : R14b H (H.ρ.fvert e 2) := by
  have fne : ∀ a b : ℕ, a < 12 → b < 12 → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e 12 hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (sep_core H e e rfl (by rw [hL]; norm_num) 1 3 h3
      ⟨fne 3 1 (by norm_num) (by norm_num) (by norm_num), fne 3 2 (by norm_num) (by norm_num) (by norm_num)⟩
      ⟨fne 4 1 (by norm_num) (by norm_num) (by norm_num),
        fne 4 2 (by norm_num) (by norm_num) (by norm_num)⟩).1
  refine ⟨⟨H.ρ.nbr e 2, h2, fvert_mem_nbr H e 2, H.ρ.nbr e 1, H.ρ.nbr e 3, hne13, h1, h3,
    faceAdj_spoke H e 1, H.faceAdj_comm (faceAdj_spoke H e 2), pn3 H e h1 h2 h3⟩, ?_⟩
  intro y hy
  rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart e 2) (⟨(H.ρ.fvert e 2, y), hy⟩ : G.Dart) rfl
    with h | h | h
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = H.ρ.fvert e 3 := (congrArg (fun d : G.Dart => d.snd) h).trans (H.ρ.snd_fdart e 2)
    rw [hy']
    exact fvert_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have hy' : y = (H.ρ.spoke e 2).snd := congrArg (fun d : G.Dart => d.snd) h
    rw [hy']
    exact spoke_succ_snd_mem_nbr H e 1
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have h' : (⟨(H.ρ.fvert e 2, y), hy⟩ : G.Dart) = (H.ρ.fdart e 1).symm :=
      h.trans (rot_rot_fdart_succ H e 1)
    have hy' : y = H.ρ.fvert e 1 := congrArg (fun d : G.Dart => d.snd) h'
    rw [hy']
    exact fvert_mem_nbr H e 1

theorem r14b_v3 (H : HK.HKData G) (e : G.Dart) (hL : H.ρ.faceLen (H.ρ.face e) = 12)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : R14b H (H.ρ.fvert e 3) := by
  have fne : ∀ a b : ℕ, a < 12 → b < 12 → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e 12 hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (sep_core H e e rfl (by rw [hL]; norm_num) 1 3 h3
      ⟨fne 3 1 (by norm_num) (by norm_num) (by norm_num), fne 3 2 (by norm_num) (by norm_num) (by norm_num)⟩
      ⟨fne 4 1 (by norm_num) (by norm_num) (by norm_num),
        fne 4 2 (by norm_num) (by norm_num) (by norm_num)⟩).1
  refine ⟨⟨H.ρ.nbr e 2, h2, fvert_succ_mem_nbr H e 2, H.ρ.nbr e 1, H.ρ.nbr e 3, hne13, h1, h3,
    faceAdj_spoke H e 1, H.faceAdj_comm (faceAdj_spoke H e 2), pn3 H e h1 h2 h3⟩, ?_⟩
  intro y hy
  rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart e 3) (⟨(H.ρ.fvert e 3, y), hy⟩ : G.Dart) rfl
    with h | h | h
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = H.ρ.fvert e 4 := (congrArg (fun d : G.Dart => d.snd) h).trans (H.ρ.snd_fdart e 3)
    rw [hy']
    exact fvert_succ_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = (H.ρ.spoke e 3).snd := congrArg (fun d : G.Dart => d.snd) h
    rw [hy']
    exact spoke_snd_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have h' : (⟨(H.ρ.fvert e 3, y), hy⟩ : G.Dart) = (H.ρ.fdart e 2).symm :=
      h.trans (rot_rot_fdart_succ H e 2)
    have hy' : y = H.ρ.fvert e 2 := congrArg (fun d : G.Dart => d.snd) h'
    rw [hy']
    exact fvert_succ_mem_nbr H e 1

theorem r5_T1 (H : HK.HKData G) (e : G.Dart) (hL : H.ρ.faceLen (H.ρ.face e) = 12)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : ¬ R5bcond H (H.ρ.fdart e 1).symm := by
  rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, ⟨-, hadjP⟩, ⟨-, hadjX⟩⟩
  have n0 : nz H (H.ρ.fdart e 1).symm 0 = 12 := (nz_symm_zero H e 1).trans hL
  have n2 : nz H (H.ρ.fdart e 1).symm 2 = 5 := (nz_symm_last H e 1 2 h1).trans h2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 1).symm 2 = H.ρ.nbr e 2 := nbr_symm_last H e 1 2 h1
  have nb1 : H.ρ.nbr (H.ρ.fdart e 1).symm 1 = H.ρ.nbr e 0 := nbr_symm_one H e 0
  have fne : ∀ a b : ℕ, a < 12 → b < 12 → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e 12 hL ha hb hab
  interval_cases q
  · omega
  · interval_cases p
    · omega
    · omega
    · rw [nb2] at hadjP
      rw [nb1] at hadjX
      rcases pn3 H e h1 h2 h3 g hg3 hadjP with rfl | rfl
      · exact hgT rfl
      · exact (sep_core H e e rfl (by rw [hL]; norm_num) 0 3 h3
          ⟨fne 3 0 (by norm_num) (by norm_num) (by norm_num),
            fne 3 1 (by norm_num) (by norm_num) (by norm_num)⟩
          ⟨fne 4 0 (by norm_num) (by norm_num) (by norm_num),
            fne 4 1 (by norm_num) (by norm_num) (by norm_num)⟩).2 hadjX
  · omega

theorem r5_T3 (H : HK.HKData G) (e : G.Dart) (hL : H.ρ.faceLen (H.ρ.face e) = 12)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : ¬ R5bcond H (H.ρ.fdart e 3).symm := by
  rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, ⟨-, hadjP⟩, ⟨-, hadjX⟩⟩
  have n0 : nz H (H.ρ.fdart e 3).symm 0 = 12 := (nz_symm_zero H e 3).trans hL
  have n1 : nz H (H.ρ.fdart e 3).symm 1 = 5 := (nz_symm_one H e 2).trans h2
  have nb1 : H.ρ.nbr (H.ρ.fdart e 3).symm 1 = H.ρ.nbr e 2 := nbr_symm_one H e 2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 3).symm 2 = H.ρ.nbr e 4 := nbr_symm_last H e 3 2 h3
  have fne : ∀ a b : ℕ, a < 12 → b < 12 → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e 12 hL ha hb hab
  interval_cases q
  · omega
  · omega
  · interval_cases p
    · omega
    · rw [nb1] at hadjP
      rw [nb2] at hadjX
      rcases pn3 H e h1 h2 h3 g hg3 hadjP with rfl | rfl
      · exact (sep_core H e e rfl (by rw [hL]; norm_num) 4 1 h1
          ⟨fne 1 4 (by norm_num) (by norm_num) (by norm_num),
            fne 1 5 (by norm_num) (by norm_num) (by norm_num)⟩
          ⟨fne 2 4 (by norm_num) (by norm_num) (by norm_num),
            fne 2 5 (by norm_num) (by norm_num) (by norm_num)⟩).2 hadjX
      · exact hgT rfl
    · omega

/-! ### The four keys -/

theorem key1_core (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 12)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 1 m) (e : G.Dart) (he : ∀ k, H.ρ.fdart e (k + 1) = H.ρ.fdart c.d₀ k)
    (hfe : H.ρ.face e = H.ρ.face d₀) : chf H c ≤ 3 / 2 := by
  obtain ⟨hp, h3, hfs⟩ := rows_k1 c m hT
  have hLe : H.ρ.faceLen (H.ρ.face e) = 12 := by rw [hfe]; exact hf
  have hn0 : H.ρ.nbr e 1 = H.ρ.nbr c.d₀ 0 := by
    show H.ρ.face (H.ρ.fdart e (0 + 1)).symm = _
    rw [he 0]
    rfl
  have hn1 : H.ρ.nbr e 2 = H.ρ.nbr c.d₀ 1 := by
    show H.ρ.face (H.ρ.fdart e (1 + 1)).symm = _
    rw [he 1]
    rfl
  have he0 : H.ρ.fdart e 1 = H.ρ.fdart c.d₀ 0 := he 0
  have hT1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3 := by rw [hn0]; exact h3
  have hx6 : H.ρ.faceLen (H.ρ.nbr e 0) ≠ 6 := nbr_ne_six H e hLe 0
  have hy6 : H.ρ.faceLen (H.ρ.nbr e 2) ≠ 6 := nbr_ne_six H e hLe 2
  have hx5 : H.ρ.faceLen (H.ρ.nbr e 0) ≠ 5 := by
    intro h5
    obtain ⟨c', h1, h2⟩ := exists_cluster_five_three H e h5 hT1
    exact nlp_false c hc (H.ρ.nbr e 1) (H.ρ.nbr e 0) (fun h => by rw [h] at hT1; omega)
      (fun g hg => (hfs g hg).trans hn0.symm) e hfe ⟨c', h2, h1⟩
  have hy5 : H.ρ.faceLen (H.ρ.nbr e 2) ≠ 5 := by
    intro h5
    have h5' : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 5 := by rw [← hn1]; exact h5
    obtain ⟨c', -, hcF⟩ := exists_cluster_three_five H c.d₀ h3 h5'
    exact nlp_false c hc (H.ρ.nbr c.d₀ 0) (H.ρ.nbr c.d₀ 1) (fun h => by rw [h] at h3; omega) hfs c.d₀
      c.face_d₀ ⟨c', by rw [hcF]; exact Finset.mem_insert_self _ _,
        by rw [hcF]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have o0 : ownAmt H (H.ρ.fdart c.d₀ 0) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 1))
      (H.ρ.faceLen (H.ρ.nbr e 0)) (R14b H (H.ρ.fvert e 1)) := own_core H e c.d₀ he hLe 0
  have o1 : ownAmt H (H.ρ.fdart c.d₀ 1) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 2))
      (H.ρ.faceLen (H.ρ.nbr e 1)) (R14b H (H.ρ.fvert e 2)) := own_core H e c.d₀ he hLe 1
  have d0 : dir H (H.ρ.fdart c.d₀ 0).symm = T3 12 (H.ρ.faceLen (H.ρ.nbr e 0))
      (H.ρ.faceLen (H.ρ.nbr e 2))
      (if R4bcond H (H.ρ.fdart e 1).symm then amt4b H (H.ρ.fdart e 1).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart e 1).symm) := by
    rw [← he0]
    exact dir3_at H e hLe 0 hT1
  have b1 : ownAmt H (H.ρ.fdart c.d₀ 0) ≤ 1 / 2 := by
    rw [o0, hT1]
    exact own3_le_half _ _ hx5 hx6
  have b2 : ownAmt H (H.ρ.fdart c.d₀ 1) ≤ 1 / 2 := by
    rw [o1, hT1]
    exact ownx3_le_half _ _ hy5 hy6
  have b3 : dir H (H.ρ.fdart c.d₀ 0).symm ≤ 1 / 2 := by
    rw [d0]
    exact T3_le_half _ _ _ _ hx5 hx6 hy5 hy6
  rw [chf_p2 c hf hp]
  linarith

theorem key3_core (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 12)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 3 m) (e : G.Dart) (he : ∀ k, H.ρ.fdart e (k + 1) = H.ρ.fdart c.d₀ k)
    (hfe : H.ρ.face e = H.ρ.face d₀) : chf H c ≤ 1 := by
  obtain ⟨hp, h5, hfs⟩ := rows_k3 c m hT
  have hLe : H.ρ.faceLen (H.ρ.face e) = 12 := by rw [hfe]; exact hf
  have hn0 : H.ρ.nbr e 1 = H.ρ.nbr c.d₀ 0 := by
    show H.ρ.face (H.ρ.fdart e (0 + 1)).symm = _
    rw [he 0]
    rfl
  have hn1 : H.ρ.nbr e 2 = H.ρ.nbr c.d₀ 1 := by
    show H.ρ.face (H.ρ.fdart e (1 + 1)).symm = _
    rw [he 1]
    rfl
  have he0 : H.ρ.fdart e 1 = H.ρ.fdart c.d₀ 0 := he 0
  have hP1 : H.ρ.faceLen (H.ρ.nbr e 1) = 5 := by rw [hn0]; exact h5
  have hx6 : H.ρ.faceLen (H.ρ.nbr e 0) ≠ 6 := nbr_ne_six H e hLe 0
  have hx3 : H.ρ.faceLen (H.ρ.nbr e 0) ≠ 3 := by
    intro h3
    obtain ⟨c', -, hcF⟩ := exists_cluster_three_five H e h3 hP1
    exact nlp_false c hc (H.ρ.nbr e 1) (H.ρ.nbr e 0) (fun h => by rw [h] at hP1; omega)
      (fun g hg => (hfs g hg).trans hn0.symm) e hfe
      ⟨c', by rw [hcF]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by rw [hcF]; exact Finset.mem_insert_self _ _⟩
  have hy3 : H.ρ.faceLen (H.ρ.nbr e 2) ≠ 3 := by
    intro h3
    have h3' : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 3 := by rw [← hn1]; exact h3
    obtain ⟨c', h1, h2⟩ := exists_cluster_five_three H c.d₀ h5 h3'
    exact nlp_false c hc (H.ρ.nbr c.d₀ 0) (H.ρ.nbr c.d₀ 1) (fun h => by rw [h] at h5; omega) hfs c.d₀
      c.face_d₀ ⟨c', h1, h2⟩
  have o0 : ownAmt H (H.ρ.fdart c.d₀ 0) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 1))
      (H.ρ.faceLen (H.ρ.nbr e 0)) (R14b H (H.ρ.fvert e 1)) := own_core H e c.d₀ he hLe 0
  have o1 : ownAmt H (H.ρ.fdart c.d₀ 1) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 2))
      (H.ρ.faceLen (H.ρ.nbr e 1)) (R14b H (H.ρ.fvert e 2)) := own_core H e c.d₀ he hLe 1
  have b1 : ownAmt H (H.ρ.fdart c.d₀ 0) = 1 / 3 := by
    rw [o0, hP1, own5x, if_neg hx3]
  have b2 : ownAmt H (H.ρ.fdart c.d₀ 1) = 1 / 3 := by
    rw [o1, hP1, ownx5, if_neg hy3]
  have b3 : dir H (H.ρ.fdart c.d₀ 0).symm ≤ 1 / 3 := by
    rw [← he0]
    exact dir5_le_at H e 0 hP1 hx6
  rw [chf_p2 c hf hp]
  linarith

theorem key2f_core (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 12)
    (c : Cluster H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 2 false) (e : G.Dart)
    (he : ∀ k, H.ρ.fdart e (k + 1) = H.ρ.fdart c.d₀ k) (hfe : H.ρ.face e = H.ρ.face d₀) :
    chf H c ≤ 7 / 2 := by
  obtain ⟨hp, h3, h5⟩ := rows_k2f c hT
  have hLe : H.ρ.faceLen (H.ρ.face e) = 12 := by rw [hfe]; exact hf
  have hn0 : H.ρ.nbr e 1 = H.ρ.nbr c.d₀ 0 := by
    show H.ρ.face (H.ρ.fdart e (0 + 1)).symm = _
    rw [he 0]
    rfl
  have hn1 : H.ρ.nbr e 2 = H.ρ.nbr c.d₀ 1 := by
    show H.ρ.face (H.ρ.fdart e (1 + 1)).symm = _
    rw [he 1]
    rfl
  have he0 : H.ρ.fdart e 1 = H.ρ.fdart c.d₀ 0 := he 0
  have he1 : H.ρ.fdart e 2 = H.ρ.fdart c.d₀ 1 := he 1
  have hT1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3 := by rw [hn0]; exact h3
  have hP2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5 := by rw [hn1]; exact h5
  have o0 : ownAmt H (H.ρ.fdart c.d₀ 0) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 1))
      (H.ρ.faceLen (H.ρ.nbr e 0)) (R14b H (H.ρ.fvert e 1)) := own_core H e c.d₀ he hLe 0
  have d0 : dir H (H.ρ.fdart c.d₀ 0).symm = T3 12 (H.ρ.faceLen (H.ρ.nbr e 0))
      (H.ρ.faceLen (H.ρ.nbr e 2))
      (if R4bcond H (H.ρ.fdart e 1).symm then amt4b H (H.ρ.fdart e 1).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart e 1).symm) := by
    rw [← he0]
    exact dir3_at H e hLe 0 hT1
  have d1 : dir H (H.ρ.fdart c.d₀ 1).symm = 0 := by
    rw [← he1]
    exact dir5_zero_left H e 1 hP2 hT1
  have bA : ownAmt H (H.ρ.fdart c.d₀ 0) + dir H (H.ρ.fdart c.d₀ 0).symm ≤ 3 / 2 := by
    rw [o0, d0, hT1, hP2]
    exact end_le _ _ _ _ (v4_le H _)
  have b1 := ownAmt_le_one H (H.ρ.fdart c.d₀ 1)
  have b2 := ownAmt_le_one H (H.ρ.fdart c.d₀ 2)
  rw [chf_p3 c hf hp]
  linarith

theorem key2t_core (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 12)
    (c : Cluster H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 2 true) (e : G.Dart)
    (he : ∀ k, H.ρ.fdart e (k + 1) = H.ρ.fdart c.d₀ k) (hfe : H.ρ.face e = H.ρ.face d₀) :
    chf H c ≤ 7 / 2 := by
  obtain ⟨hp, h5, h3⟩ := rows_k2t c hT
  have hLe : H.ρ.faceLen (H.ρ.face e) = 12 := by rw [hfe]; exact hf
  have hn0 : H.ρ.nbr e 1 = H.ρ.nbr c.d₀ 0 := by
    show H.ρ.face (H.ρ.fdart e (0 + 1)).symm = _
    rw [he 0]
    rfl
  have hn1 : H.ρ.nbr e 2 = H.ρ.nbr c.d₀ 1 := by
    show H.ρ.face (H.ρ.fdart e (1 + 1)).symm = _
    rw [he 1]
    rfl
  have he0 : H.ρ.fdart e 1 = H.ρ.fdart c.d₀ 0 := he 0
  have he1 : H.ρ.fdart e 2 = H.ρ.fdart c.d₀ 1 := he 1
  have hP1 : H.ρ.faceLen (H.ρ.nbr e 1) = 5 := by rw [hn0]; exact h5
  have hT2 : H.ρ.faceLen (H.ρ.nbr e 2) = 3 := by rw [hn1]; exact h3
  have o2 : ownAmt H (H.ρ.fdart c.d₀ 2) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 3))
      (H.ρ.faceLen (H.ρ.nbr e 2)) (R14b H (H.ρ.fvert e 3)) := own_core H e c.d₀ he hLe 2
  have d0 : dir H (H.ρ.fdart c.d₀ 0).symm = 0 := by
    rw [← he0]
    exact dir5_zero_right H e 1 hP1 hT2
  have d1 : dir H (H.ρ.fdart c.d₀ 1).symm = T3 12 (H.ρ.faceLen (H.ρ.nbr e 1))
      (H.ρ.faceLen (H.ρ.nbr e 3))
      (if R4bcond H (H.ρ.fdart e 2).symm then amt4b H (H.ρ.fdart e 2).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart e 2).symm) := by
    rw [← he1]
    exact dir3_at H e hLe 1 hT2
  have bB : ownAmt H (H.ρ.fdart c.d₀ 2) + dir H (H.ρ.fdart c.d₀ 1).symm ≤ 3 / 2 := by
    rw [o2, d1, hT2, hP1]
    exact endm_le _ _ _ _ (v4_le H _)
  have b0 := ownAmt_le_one H (H.ρ.fdart c.d₀ 0)
  have b1 := ownAmt_le_one H (H.ρ.fdart c.d₀ 1)
  rw [chf_p3 c hf hp]
  linarith

theorem key4_core (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 12)
    (c : Cluster H (H.ρ.face d₀)) (m : Bool) (hT : c.T = Tree.tdxKeyT 4 m) (e : G.Dart)
    (he : ∀ k, H.ρ.fdart e (k + 1) = H.ρ.fdart c.d₀ k) (hfe : H.ρ.face e = H.ρ.face d₀) :
    chf H c ≤ 4 := by
  obtain ⟨hp, h3a, h5, h3b⟩ := rows_k4 c m hT
  have hLe : H.ρ.faceLen (H.ρ.face e) = 12 := by rw [hfe]; exact hf
  have hn0 : H.ρ.nbr e 1 = H.ρ.nbr c.d₀ 0 := by
    show H.ρ.face (H.ρ.fdart e (0 + 1)).symm = _
    rw [he 0]
    rfl
  have hn1 : H.ρ.nbr e 2 = H.ρ.nbr c.d₀ 1 := by
    show H.ρ.face (H.ρ.fdart e (1 + 1)).symm = _
    rw [he 1]
    rfl
  have hn2 : H.ρ.nbr e 3 = H.ρ.nbr c.d₀ 2 := by
    show H.ρ.face (H.ρ.fdart e (2 + 1)).symm = _
    rw [he 2]
    rfl
  have he0 : H.ρ.fdart e 1 = H.ρ.fdart c.d₀ 0 := he 0
  have he1 : H.ρ.fdart e 2 = H.ρ.fdart c.d₀ 1 := he 1
  have he2 : H.ρ.fdart e 3 = H.ρ.fdart c.d₀ 2 := he 2
  have hT1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3 := by rw [hn0]; exact h3a
  have hP2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5 := by rw [hn1]; exact h5
  have hT3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3 := by rw [hn2]; exact h3b
  have o0 : ownAmt H (H.ρ.fdart c.d₀ 0) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 1))
      (H.ρ.faceLen (H.ρ.nbr e 0)) (R14b H (H.ρ.fvert e 1)) := own_core H e c.d₀ he hLe 0
  have o1 : ownAmt H (H.ρ.fdart c.d₀ 1) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 2))
      (H.ρ.faceLen (H.ρ.nbr e 1)) (R14b H (H.ρ.fvert e 2)) := own_core H e c.d₀ he hLe 1
  have o2 : ownAmt H (H.ρ.fdart c.d₀ 2) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 3))
      (H.ρ.faceLen (H.ρ.nbr e 2)) (R14b H (H.ρ.fvert e 3)) := own_core H e c.d₀ he hLe 2
  have o3 : ownAmt H (H.ρ.fdart c.d₀ 3) = ownVal 12 (H.ρ.faceLen (H.ρ.nbr e 4))
      (H.ρ.faceLen (H.ρ.nbr e 3)) (R14b H (H.ρ.fvert e 4)) := own_core H e c.d₀ he hLe 3
  have d0 : dir H (H.ρ.fdart c.d₀ 0).symm = T3 12 (H.ρ.faceLen (H.ρ.nbr e 0))
      (H.ρ.faceLen (H.ρ.nbr e 2))
      (if R4bcond H (H.ρ.fdart e 1).symm then amt4b H (H.ρ.fdart e 1).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart e 1).symm) := by
    rw [← he0]
    exact dir3_at H e hLe 0 hT1
  have d1 : dir H (H.ρ.fdart c.d₀ 1).symm = 0 := by
    rw [← he1]
    exact dir5_zero_left H e 1 hP2 hT1
  have d2 : dir H (H.ρ.fdart c.d₀ 2).symm = T3 12 (H.ρ.faceLen (H.ρ.nbr e 2))
      (H.ρ.faceLen (H.ρ.nbr e 4))
      (if R4bcond H (H.ρ.fdart e 3).symm then amt4b H (H.ρ.fdart e 3).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart e 3).symm) := by
    rw [← he2]
    exact dir3_at H e hLe 2 hT3
  have bA : ownAmt H (H.ρ.fdart c.d₀ 0) + dir H (H.ρ.fdart c.d₀ 0).symm ≤ 4 / 3 := by
    rw [o0, d0, hT1, hP2]
    exact end_le' _ _ _ _ (v4_le H _) (r5_T1 H e hLe hT1 hP2 hT3)
  have bB : ownAmt H (H.ρ.fdart c.d₀ 3) + dir H (H.ρ.fdart c.d₀ 2).symm ≤ 4 / 3 := by
    rw [o3, d2, hT3, hP2]
    exact endm_le' _ _ _ _ (v4_le H _) (r5_T3 H e hLe hT1 hP2 hT3)
  have b1 : ownAmt H (H.ρ.fdart c.d₀ 1) = 2 / 3 := by
    rw [o1, hP2, hT1]
    exact own53_true _ (r14b_v2 H e hLe hT1 hP2 hT3)
  have b2 : ownAmt H (H.ρ.fdart c.d₀ 2) = 2 / 3 := by
    rw [o2, hT3, hP2]
    exact own35_true _ (r14b_v3 H e hLe hT1 hP2 hT3)
  rw [chf_p4 c hf hp]
  linarith

/-! ### The table -/

theorem rebase_facts (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 12)
    (c : Cluster H (H.ρ.face d₀)) :
    (∀ k, H.ρ.fdart (H.ρ.fdart c.d₀ 11) (k + 1) = H.ρ.fdart c.d₀ k) ∧
      H.ρ.face (H.ρ.fdart c.d₀ 11) = H.ρ.face d₀ := by
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = 12 := by rw [c.face_d₀]; exact hf
  exact ⟨fdart_rebase H c.d₀ hL, (H.ρ.face_fdart c.d₀ 11).trans c.face_d₀⟩

/-- **Table 5.4 for the keys 1-4 at faces of length 12**, with the bounds `u12`, with no conditions. -/
theorem s12_chfTable (H : HK.HKData G) : ChfTableAt H 12 allowed12 u12 := by
  intro d₀ hf c hc k m hk hT
  obtain ⟨he, hfe⟩ := rebase_facts H d₀ hf c
  simp only [allowed12, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact (key1_core H d₀ hf c hc m hT _ he hfe).trans (le_of_eq rfl)
  · cases m
    · exact (key2f_core H d₀ hf c hT _ he hfe).trans (le_of_eq rfl)
    · exact (key2t_core H d₀ hf c hT _ he hfe).trans (le_of_eq rfl)
  · exact (key3_core H d₀ hf c hc m hT _ he hfe).trans (le_of_eq rfl)
  · exact (key4_core H d₀ hf c m hT _ he hfe).trans (le_of_eq rfl)

end Erdos64.Planar.Top.S12

end

#print axioms Erdos64.Planar.Top.S12.key1_core
#print axioms Erdos64.Planar.Top.S12.key2f_core
#print axioms Erdos64.Planar.Top.S12.key2t_core
#print axioms Erdos64.Planar.Top.S12.key3_core
#print axioms Erdos64.Planar.Top.S12.key4_core
#print axioms Erdos64.Planar.Top.S12.s12_chfTable
