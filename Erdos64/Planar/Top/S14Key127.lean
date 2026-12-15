/-
Erdős Problem 64 for cubic planar graphs: keys 1 and 27 at length 14 with the window W1 (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14W1

/-!
# Keys 1 and 27 at length 14

* `w1_start`, `w1_end`: the face across the `f`-edge next to the 3-end of an end 3-row of `c ∈ Π_f` is not a 6-face,
  when no type 6-face passes through that end vertex: the 6-face and the 3-row form a cluster of type `(6,3)` or
  `(3,6)` (`exists_cluster_six_three`, `exists_cluster_three_six`), whose 3-face is a row of `c`; `attr_via` puts
  the 6-face into `F(c)`.
* `key1_14`: key 1 has `chf ≤ 3/2` (as `key1_13`: no 5-face by the vertex sum `14 + 3 + 5 = 22`, no 6-face by W1).
* `key27_14f`, `key27_14t`: key 27 has `chf ≤ 4` in both orientations.
* `s14_chf127`: `ChfTableAt H 14 [1, 27] u14` from the pairs at 14.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Transport of a cluster along an equality of faces. -/
theorem cluster_transport {H : HK.HKData G} {f g : H.ρ.Face} (e : f = g) (c : Cluster H f) :
    ∃ c' : Cluster H g, c'.faceSet = c.faceSet := by
  subst e
  exact ⟨c, rfl⟩

/-- No type face of length `s` passes through the vertex `t`. -/
def noLenB (T : ClusterType) (s : ℕ) (t : Fin T.n) : Bool :=
  (List.finRange T.faces.length).all fun m => !(decide (t ∈ T.faces.get m)) || decide ((T.faces.get m).length ≠ s)

theorem noLenB_spec {T : ClusterType} {s : ℕ} {t : Fin T.n} (h : noLenB T s t = true) (m : Fin T.faces.length)
    (ht : t ∈ T.faces.get m) : (T.faces.get m).length ≠ s := by
  unfold noLenB at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  rcases h m (List.mem_finRange m) with h | h
  · exact absurd ht h
  · exact h

/-- The vertex sum at 14: a 3-face and a 5-face do not meet at a vertex of a face of length 14. -/
theorem vtx14 (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 14) (j : ℕ) :
    14 + H.ρ.faceLen (H.ρ.nbr d (j + 1)) + H.ρ.faceLen (H.ρ.nbr d j) ≠ 22 := by
  have hv := H.item22_two 4 (by norm_num) (by norm_num) (H.ρ.fdart d (j + 1))
  rw [H.ρ.face_fdart, S12.rot_rot_fdart_succ H d j, H.ρ.face_rot, hL] at hv
  exact hv

/-- A face `X` in `F(c)` through the path vertex `t` with no type face of length `|X|` through `t`: false. -/
theorem in_faceSet_absurd {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (X : H.ρ.Face)
    (hX : X ∈ c.faceSet) (t : Fin c.T.n) (ht : c.φ t ∈ H.ρ.faceVerts X)
    (hno : noLenB c.T (H.ρ.faceLen X) t = true) : False := by
  obtain ⟨m, hm⟩ := (c.mem_faceSet_iff _).1 hX
  have hmem : t ∈ c.T.faces.get m := by
    rw [c.mem_face_iff m, hm]
    exact ht
  have hlen : (c.T.faces.get m).length = H.ρ.faceLen X := by
    rw [← c.dart_len m, hm]
  exact noLenB_spec hno m hmem hlen

/-- **W1 at the start of the path.** -/
theorem w1_start (H : HK.HKData G) (S : Set (ℕ × ℕ)) (hS : ∀ p ∈ S, TdxPairAt H 14 p.1 p.2)
    {f : H.ρ.Face} (hL : H.ρ.faceLen f = 14) (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool)
    (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 2 ≤ c.T.path.length) (h3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3)
    (hno6 : noLenB c.T 6 (c.T.path.get ⟨0, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 6 := by
  intro h6
  have e0 : H.ρ.face (H.ρ.fdart c.d₀ 13) = f := (H.ρ.face_fdart c.d₀ 13).trans c.face_d₀
  have hn0 : H.ρ.nbr (H.ρ.fdart c.d₀ 13) 0 = H.ρ.nbr c.d₀ 13 := rfl
  have hn1 : H.ρ.nbr (H.ρ.fdart c.d₀ 13) 1 = H.ρ.nbr c.d₀ 0 := nbr_pre14 c hL 0
  obtain ⟨c1, hX1, hT1⟩ := exists_cluster_six_three H (H.ρ.fdart c.d₀ 13) (by rw [hn0]; exact h6)
    (by rw [hn1]; exact h3)
  obtain ⟨c2, hfs⟩ := cluster_transport e0 c1
  rw [hn0] at hX1
  rw [hn1] at hT1
  have hsub := attr_via H 14 (by norm_num) S hS hL c hc kc mc hT hcov c2 (H.ρ.fdart c.d₀ 0)
    ((H.ρ.face_fdart c.d₀ 0).trans c.face_d₀) (by rw [hfs]; exact hT1) (Or.inl h3)
    (Or.inl (S12.fvert_mem_pathVerts c 0 (by omega)))
  have hX : H.ρ.nbr c.d₀ 13 ∈ c.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : c.φ (c.T.path.get ⟨0, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ 13) := by
    rw [c.path_eq ⟨0, by omega⟩]
    have e : H.ρ.fvert c.d₀ 0 = (H.ρ.fdart c.d₀ 13).snd := by
      rw [H.ρ.snd_fdart]
      exact (fvert_eq_iff_mod H c.d₀ _ (13 + 1)).2 (by rw [c.face_d₀, hL])
    rw [e]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart c.d₀ 13).symm
  exact in_faceSet_absurd c _ hX _ hin (by rw [h6]; exact hno6)

/-- **W1 at the end of the path.** -/
theorem w1_end (H : HK.HKData G) (S : Set (ℕ × ℕ)) (hS : ∀ p ∈ S, TdxPairAt H 14 p.1 p.2)
    {f : H.ρ.Face} (hL : H.ρ.faceLen f = 14) (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool)
    (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 2 ≤ c.T.path.length) (h3 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 2)) = 3)
    (hno6 : noLenB c.T 6 (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 6 := by
  intro h6
  set D := H.ρ.fdart c.d₀ (c.T.path.length - 2) with hD
  have e0 : H.ρ.face D = f := (H.ρ.face_fdart c.d₀ _).trans c.face_d₀
  have hn0 : H.ρ.nbr D 0 = H.ρ.nbr c.d₀ (c.T.path.length - 2) := rfl
  have hn1 : H.ρ.nbr D 1 = H.ρ.nbr c.d₀ (c.T.path.length - 1) := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (c.T.path.length - 2)) 1).symm =
      H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
    rw [S12.fdart_fdart', show 1 + (c.T.path.length - 2) = c.T.path.length - 1 by omega]
  obtain ⟨c1, hT1, hX1⟩ := exists_cluster_three_six H D (by rw [hn0]; exact h3) (by rw [hn1]; exact h6)
  obtain ⟨c2, hfs⟩ := cluster_transport e0 c1
  rw [hn0] at hT1
  rw [hn1] at hX1
  have hsub := attr_via H 14 (by norm_num) S hS hL c hc kc mc hT hcov c2 D e0 (by rw [hfs]; exact hT1)
    (Or.inl h3) (Or.inl (S12.fvert_mem_pathVerts c _ (by omega)))
  have hX : H.ρ.nbr c.d₀ (c.T.path.length - 1) ∈ c.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : c.φ (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) ∈
      H.ρ.faceVerts (H.ρ.nbr c.d₀ (c.T.path.length - 1)) := by
    rw [c.path_eq ⟨c.T.path.length - 1, by omega⟩]
    exact H.ρ.snd_mem_faceVerts (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
  exact in_faceSet_absurd c _ hX _ hin (by rw [h6]; exact hno6)

/-! ### Values at 14 -/

theorem own3_le_half14 (x : ℕ) (r : Prop) (h5 : x ≠ 5) (h6 : x ≠ 6) : ownVal 14 3 x r ≤ 1 / 2 := by
  unfold ownVal P12 P13 P14
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem ownx3_le_half14 (x : ℕ) (r : Prop) (h5 : x ≠ 5) (h6 : x ≠ 6) : ownVal 14 x 3 r ≤ 1 / 2 := by
  unfold ownVal P12 P13 P14
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem T3_le_half14 (q r : ℕ) (v4 : ℚ) (P5 : Prop) (hq5 : q ≠ 5) (hq6 : q ≠ 6) (hr5 : r ≠ 5)
    (hr6 : r ≠ 6) : T3 14 q r v4 P5 ≤ 1 / 2 := by
  have n5 : ∀ A B : ℕ → Prop, ¬ arr 14 q r (fun t => t = 5) A B := by
    intro A B h
    rcases S12.arr_eq_mem 14 q r 5 A B h with h | h | h <;> omega
  have n6 : ∀ A B : ℕ → Prop, ¬ arr 14 q r (fun t => t = 6) A B := by
    intro A B h
    rcases S12.arr_eq_mem 14 q r 6 A B h with h | h | h <;> omega
  unfold T3
  simp only [n5, n6, if_false]
  split_ifs <;> norm_num

theorem T3_14_6x (x : ℕ) (v4 : ℚ) (P5 : Prop) (h5 : x ≠ 5) (h6 : x ≠ 6) (hv : v4 ≤ 5 / 6) :
    T3 14 6 x v4 P5 ≤ 5 / 6 := by
  have n66 : ¬ arr 14 6 x (fun t => t = 6) (fun t => t = 6) (fun t => 10 ≤ t) := by simp [arr, h6]
  have n59 : ¬ arr 14 6 x (fun t => t = 5) (fun t => t = 9) (fun t => 11 ≤ t) := by simp [arr, h5]
  unfold T3
  simp only [n66, n59, if_false]
  split_ifs <;> first | linarith | norm_num

theorem T3_14_x6 (x : ℕ) (v4 : ℚ) (P5 : Prop) (h5 : x ≠ 5) (h6 : x ≠ 6) (hv : v4 ≤ 5 / 6) :
    T3 14 x 6 v4 P5 ≤ 5 / 6 := by
  have n66 : ¬ arr 14 x 6 (fun t => t = 6) (fun t => t = 6) (fun t => 10 ≤ t) := by simp [arr, h6]
  have n59 : ¬ arr 14 x 6 (fun t => t = 5) (fun t => t = 9) (fun t => 11 ≤ t) := by simp [arr, h5]
  unfold T3
  simp only [n66, n59, if_false]
  split_ifs <;> first | linarith | norm_num

theorem v4_le (H : HK.HKData G) (d : G.Dart) [Decidable (R4bcond H d)] :
    (if R4bcond H d then amt4b H d else 1 / 2) ≤ (5 / 6 : ℚ) := by
  split_ifs
  · exact S12.amt4b_le H _
  · norm_num

/-! ### Key 1 -/

/-- **Key 1 at length 14**: `chf ≤ 3/2` when the links are `0` and no 6-face is next to the 3-face. -/
theorem key1_14 {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hF : H.ρ.faceLen F = 14) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 1 m) (hl : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm = 0)
    (hx6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 13) ≠ 6) (hy6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) ≠ 6) :
    chf H c ≤ 3 / 2 := by
  obtain ⟨hp, h3, -⟩ := S12.rows_k1 c m hT
  have hLe := faceLen_pre14 c hF
  have hT1 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) (0 + 1)) = 3 := by rw [nbr_pre14 c hF 0]; exact h3
  have hv0 := vtx14 H _ hLe 0
  have hv1 := vtx14 H _ hLe 1
  have hT1' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) 1) = 3 := hT1
  have hx5 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) 0) ≠ 5 := by omega
  have hy5 : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) (1 + 1)) ≠ 5 := by omega
  have hx6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) 0) ≠ 6 := hx6
  have hy6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ 13) (1 + 1)) ≠ 6 := by
    rw [nbr_pre14 c hF 1]
    exact hy6
  have o0 : ownAmt H (H.ρ.fdart c.d₀ 0) ≤ 1 / 2 := by
    rw [← fdart_pre14 c hF 0, S12.ownAmt_succ, hLe, hT1]
    exact own3_le_half14 _ _ hx5 hx6'
  have o1 : ownAmt H (H.ρ.fdart c.d₀ 1) ≤ 1 / 2 := by
    rw [← fdart_pre14 c hF 1, S12.ownAmt_succ, hLe, hT1']
    exact ownx3_le_half14 _ _ hy5 hy6'
  have d0 : dir H (H.ρ.fdart c.d₀ 0).symm ≤ 1 / 2 := by
    rw [← fdart_pre14 c hF 0, dir3_at14 H _ hLe 0 hT1]
    exact T3_le_half14 _ _ _ _ hx5 hx6' hy5 hy6'
  have l0 := hl 0 (by omega)
  have l1 := hl 1 (by omega)
  have hchf : chf H c = (ownAmt H (H.ρ.fdart c.d₀ 0) + lnk H (H.ρ.spoke c.d₀ 0).symm) +
      (ownAmt H (H.ρ.fdart c.d₀ 1) + lnk H (H.ρ.spoke c.d₀ 1).symm) + dir H (H.ρ.fdart c.d₀ 0).symm := by
    unfold chf
    rw [hp]
    (simp only [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]) <;> ring
  rw [hchf, l0, l1]
  linarith

/-! ### Key 27 -/

/-- The charge of a cluster from pointwise bounds of its own and direct amounts. -/
theorem chf_le_obdb (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (ob db : ℕ → ℚ)
    (hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤ ob i)
    (hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet)
    (hdir : ∀ k, k + 1 < c.T.path.length → dir H (H.ρ.fdart c.d₀ k).symm ≤ db k) :
    chf H c ≤ ((List.range c.T.path.length).map fun i => ob i + S1315.lnkB c.T i).sum +
      ((List.range (c.T.path.length - 1)).map db).sum := by
  have h1 : ∑ i ∈ range c.T.path.length,
      (ownAmt H (H.ρ.fdart c.d₀ i) + lnk H (H.ρ.spoke c.d₀ i).symm) ≤
      ∑ i ∈ range c.T.path.length, (ob i + S1315.lnkB c.T i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have ho := hown i hi'
    have hl : lnk H (H.ρ.spoke c.d₀ i).symm ≤ S1315.lnkB c.T i := by
      unfold S1315.lnkB
      split_ifs with hf
      · exact le_of_eq (S1315.lnk_zero_of_free H c i hi' (hA i hi') (S1315.spokeFreeB_spec hf))
      · exact S1315.lnk_le_one H _
    linarith
  have h2 : ∑ i ∈ range (c.T.path.length - 1), dir H (H.ρ.fdart c.d₀ i).symm ≤
      ∑ k ∈ range (c.T.path.length - 1), db k := by
    apply Finset.sum_le_sum
    intro k hk
    exact hdir k (by have := Finset.mem_range.1 hk; omega)
  rw [← S1315.sum_range_list, ← S1315.sum_range_list]
  unfold chf
  linarith

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.w1_start
#print axioms Erdos64.Planar.Top.S14.w1_end
#print axioms Erdos64.Planar.Top.S14.T3_14_6x
#print axioms Erdos64.Planar.Top.S14.key1_14
#print axioms Erdos64.Planar.Top.S14.chf_le_obdb
