/-
Erdős Problem 64 for cubic planar graphs: rows R5, R35 (Option B: Free3 without key 1) and R1 cases II and III at
length 17 (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17X15Tb
public import Erdos64.Planar.Top.R10FStar

/-!
# Rows R5, R35 and R1 (all cases) at length 17 (Step 19)

Positions `j < 17` of `f = face D`; `U3`, `U5`, `U9`: the positions with a 3-, 5-, 9-face across them.
* `star_pos`: `R10F.star_tree` for a list of positions with pairwise non-adjacent faces.
* `five_le4` (all 5-faces next to `f`: at most 4), `three_le8` (3-faces next to `f` are never consecutive: at most 8),
  `free3_le2` (with four 5-faces, at most two 3-faces whose flanks are not 5-faces), `no3_of_nine3` (three 9-faces
  next to `f`: no 3-face next to `f`), `nine2_sides` (two 9-faces: every 3-face is on one of the four sides, and has a
  9-flank).
* Per-member weights (from the type): `free3Idx` (interior 3-rows with no 5-neighbour), `b3Idx` (interior 3-rows with no
  9-neighbour), `s59Idx` (5-rows next to a 9-row), `wB` (classes S3b, S3c, S35b and `b3Idx`).
* `rows17_geo`: `Free3 + 6 N5 ≤ 26` and R1 (case I with MX1, case II, case III) for every `FamOK` family.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Stars of positions -/

theorem sum_range_getD (F : ℕ → ℕ) : ∀ l : List ℕ, ∑ i ∈ range l.length, F (l.getD i 0) = (l.map F).sum
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_getD F t]
    omega

theorem getD_inj_nodup : ∀ (l : List ℕ), l.Nodup → ∀ i < l.length, ∀ j < l.length,
    l.getD i 0 = l.getD j 0 → i = j
  | [], _, i, hi, _, _, _ => absurd hi (by simp)
  | a :: t, hnd, i, hi, j, hj, h => by
    have hnd' := List.nodup_cons.1 hnd
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [List.getD_cons_zero, List.getD_cons_succ] at h
        exact absurd (by rw [h]; exact getD_mem' t 0 (by omega)) hnd'.1
    | succ i =>
      cases j with
      | zero =>
        rw [List.getD_cons_zero, List.getD_cons_succ] at h
        exact absurd (by rw [← h]; exact getD_mem' t 0 (by omega)) hnd'.1
      | succ j =>
        rw [List.getD_cons_succ, List.getD_cons_succ] at h
        have := getD_inj_nodup t hnd'.2 i (by omega) j (by omega) h
        omega

theorem nbr_ne17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {i j : ℕ} (hi : i < 17)
    (hj : j < 17) (hij : i ≠ j) : H.ρ.nbr D i ≠ H.ρ.nbr D j := by
  have hne : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact R10F.nbr_ne_of_lt H D (by omega) hne h (by omega)
  · exact (R10F.nbr_ne_of_lt H D (by omega) hne h (by omega)).symm

/-- **A star of positions.** -/
theorem star_pos (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (l : List ℕ)
    (hnd : l.Nodup) (hlt : ∀ j ∈ l, j < 17)
    (hna : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ¬ H.FaceAdj (H.ρ.nbr D i) (H.ρ.nbr D j))
    (hsum : 17 + (l.map fun j => H.ρ.faceLen (H.ρ.nbr D j)).sum = 2 * l.length + 2 ^ 5) : False := by
  have hmem : ∀ i < l.length, l.getD i 0 ∈ l := fun i hi => getD_mem' l 0 hi
  have h := R10F.star_tree H 5 (by norm_num) (by norm_num) (H.ρ.face D) l.length
    (fun i => H.ρ.nbr D (l.getD i 0))
    (fun i hi j hj h => getD_inj_nodup l hnd i hi j hj (by
      by_contra hne
      exact nbr_ne17 H D hf (hlt _ (hmem i hi)) (hlt _ (hmem j hj)) hne h))
    (fun i _ => (S12.nbr_ne_face' H D _).symm)
    (fun i _ => S12.faceAdj_nbr H D _)
    (fun i hi j hj hij => hna _ (hmem i hi) _ (hmem j hj) (fun h => hij (getD_inj_nodup l hnd i hi j hj h)))
  apply h
  rw [hf, sum_range_getD (fun j => H.ρ.faceLen (H.ρ.nbr D j)) l]
  exact hsum

theorem adj_succ (H : HK.HKData G) (D : G.Dart) (j : ℕ) : H.FaceAdj (H.ρ.nbr D j) (H.ρ.nbr D (j + 1)) := by
  refine ⟨(H.ρ.spoke D (j + 1)).edge, ?_, ?_⟩
  · rw [← H.ρ.face_spoke_succ_symm D H.cubic j]
    exact H.ρ.edge_mem_faceEdges_symm _
  · rw [← H.ρ.face_spoke D (j + 1)]
    exact H.ρ.edge_mem_faceEdges _

/-- K3 at 17 in position form. -/
theorem k3_17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {j p : ℕ} (hj : j < 17)
    (hp : p < 17) (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3) (hp3 : H.ρ.faceLen (H.ρ.nbr D p) ≠ 3)
    (hadj : H.FaceAdj (H.ρ.nbr D p) (H.ρ.nbr D j)) : p = (j + 16) % 17 ∨ p = (j + 1) % 17 := by
  rcases k3_adj H D 17 hf j h3 _ hadj with h | h | h | h
  · exact absurd (by rw [h]; exact h3) hp3
  · exact absurd h.symm (S12.nbr_ne_face' H D p)
  · left
    rw [← nbr_mod17 H D hf (j + 17 - 1), show (j + 17 - 1) % 17 = (j + 16) % 17 by omega] at h
    by_contra hne
    exact nbr_ne17 H D hf hp (Nat.mod_lt _ (by norm_num)) hne h
  · right
    rw [← nbr_mod17 H D hf (j + 1)] at h
    by_contra hne
    exact nbr_ne17 H D hf hp (Nat.mod_lt _ (by norm_num)) hne h

/-! ### Facts about the positions -/

/-- **R5 (all 5-faces next to `f`).** -/
theorem five_le4 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) :
    ((range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 5).card ≤ 4 := by
  by_contra hc
  push_neg at hc
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hc)
  have hmem : ∀ j ∈ t.sort, j < 17 ∧ H.ρ.faceLen (H.ρ.nbr D j) = 5 := by
    intro j hj
    have := ht ((Finset.mem_sort _).1 hj)
    simpa using this
  refine star_pos H D hf t.sort (Finset.sort_nodup ..) (fun j hj => (hmem j hj).1) (fun i hi j hj hij => ?_) ?_
  · exact H.not_faceAdj_of_sum 3 (by norm_num) (by norm_num) _ _
      (nbr_ne17 H D hf (hmem i hi).1 (hmem j hj).1 hij) (by rw [(hmem i hi).2, (hmem j hj).2]; norm_num)
  · rw [List.map_congr_left (fun j hj => (hmem j hj).2), List.map_const', List.sum_replicate, Finset.length_sort,
      htc] <;> norm_num

/-- 3-faces next to `f` are never consecutive, so there are at most 8. -/
theorem three_le8 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) :
    ((range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 3).card ≤ 8 := by
  set U3 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 3 with hU3
  have hnext : ∀ j ∈ U3, (j + 1) % 17 ∉ U3 := by
    intro j hj hj'
    simp only [hU3, Finset.mem_filter, Finset.mem_range] at hj hj'
    have hadj := adj_succ H D j
    rw [← nbr_mod17 H D hf (j + 1)] at hadj
    exact H.not_faceAdj_of_sum 2 (by norm_num) (by norm_num) _ _
      (nbr_ne17 H D hf hj.1 hj'.1 (by omega)) (by rw [hj.2, hj'.2]; norm_num) hadj
  have hinj : Set.InjOn (fun j => (j + 1) % 17) ↑U3 := by
    intro a ha b hb h
    simp only [hU3, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    simp only at h
    omega
  have hdisj : Disjoint U3 (U3.image fun j => (j + 1) % 17) := by
    rw [Finset.disjoint_right]
    intro x hx hx3
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact hnext j hj hx3
  have hsub : U3 ∪ (U3.image fun j => (j + 1) % 17) ⊆ range 17 := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_filter.1 h).1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Finset.card_range] at this
  omega

/-- 9-faces next to `f` are pairwise non-adjacent. -/
theorem nadj9 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {a b : ℕ} (ha : a < 17)
    (hb : b < 17) (hab : a ≠ b) (h9a : H.ρ.faceLen (H.ρ.nbr D a) = 9) (h9b : H.ρ.faceLen (H.ρ.nbr D b) = 9) :
    ¬ H.FaceAdj (H.ρ.nbr D a) (H.ρ.nbr D b) :=
  H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _ (nbr_ne17 H D hf ha hb hab) (by rw [h9a, h9b]; norm_num)

/-- A 3-face next to `f` with two 9-faces next to `f` that are not adjacent to it: a star of 38. -/
theorem star_993 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {a b j : ℕ} (ha : a < 17)
    (hb : b < 17) (hj : j < 17) (hab : a ≠ b) (h9a : H.ρ.faceLen (H.ρ.nbr D a) = 9)
    (h9b : H.ρ.faceLen (H.ρ.nbr D b) = 9) (h3 : H.ρ.faceLen (H.ρ.nbr D j) = 3)
    (hna : ¬ H.FaceAdj (H.ρ.nbr D a) (H.ρ.nbr D j)) (hnb : ¬ H.FaceAdj (H.ρ.nbr D b) (H.ρ.nbr D j)) : False := by
  have hja : j ≠ a := fun h => by rw [h, h9a] at h3; omega
  have hjb : j ≠ b := fun h => by rw [h, h9b] at h3; omega
  refine star_pos H D hf [a, b, j] (by simp [hab, hja.symm, hjb.symm]) (by simp [ha, hb, hj]) ?_ ?_
  · intro x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact nadj9 H D hf ha hb hab h9a h9b
      | exact nadj9 H D hf hb ha (Ne.symm hab) h9b h9a
      | exact hna
      | exact hnb
      | exact fun h => hna (H.faceAdj_comm h)
      | exact fun h => hnb (H.faceAdj_comm h)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    rw [h9a, h9b, h3] <;> norm_num

/-- **Case III**: with three 9-faces next to `f`, no 3-face is next to `f`. -/
theorem no3_of_nine3 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (h9 : 3 ≤ ((range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 9).card) :
    ∀ j < 17, H.ρ.faceLen (H.ρ.nbr D j) ≠ 3 := by
  intro j hj h3
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq h9
  have hl : t.sort.length = 3 := by rw [Finset.length_sort, htc]
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.1 hl
  have hnd := Finset.sort_nodup (s := t) (r := fun a b => a ≤ b)
  rw [habc] at hnd
  have hmem : ∀ x ∈ [a, b, c], x < 17 ∧ H.ρ.faceLen (H.ρ.nbr D x) = 9 := by
    intro x hx
    rw [← habc] at hx
    have := ht ((Finset.mem_sort _).1 hx)
    simpa using this
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hab, hac⟩, hbc⟩ := hnd
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hc := hmem c (by simp)
  -- two of the three 9-faces cannot both be adjacent to the 3-face (they would be its two flanks)
  have two : ∀ x y, x < 17 → y < 17 → x ≠ y → H.ρ.faceLen (H.ρ.nbr D x) = 9 → H.ρ.faceLen (H.ρ.nbr D y) = 9 →
      H.FaceAdj (H.ρ.nbr D x) (H.ρ.nbr D j) → H.FaceAdj (H.ρ.nbr D y) (H.ρ.nbr D j) → False := by
    intro x y hx hy hxy h9x h9y hax hay
    have hfx := k3_17 H D hf hj hx h3 (by rw [h9x]; norm_num) hax
    have hfy := k3_17 H D hf hj hy h3 (by rw [h9y]; norm_num) hay
    have hfl := flanks_adj H D 17 hf j h3
    rw [← nbr_mod17 H D hf (j + 17 - 1), ← nbr_mod17 H D hf (j + 1),
      show (j + 17 - 1) % 17 = (j + 16) % 17 by omega] at hfl
    rcases hfx with rfl | rfl <;> rcases hfy with rfl | rfl
    · exact hxy rfl
    · exact nadj9 H D hf hx hy hxy h9x h9y hfl
    · exact nadj9 H D hf hx hy hxy h9x h9y (H.faceAdj_comm hfl)
    · exact hxy rfl
  by_cases hA : H.FaceAdj (H.ρ.nbr D a) (H.ρ.nbr D j)
  · by_cases hB : H.FaceAdj (H.ρ.nbr D b) (H.ρ.nbr D j)
    · exact two a b ha.1 hb.1 hab ha.2 hb.2 hA hB
    · by_cases hC : H.FaceAdj (H.ρ.nbr D c) (H.ρ.nbr D j)
      · exact two a c ha.1 hc.1 hac ha.2 hc.2 hA hC
      · exact star_993 H D hf hb.1 hc.1 hj hbc hb.2 hc.2 h3 hB hC
  · by_cases hB : H.FaceAdj (H.ρ.nbr D b) (H.ρ.nbr D j)
    · by_cases hC : H.FaceAdj (H.ρ.nbr D c) (H.ρ.nbr D j)
      · exact two b c hb.1 hc.1 hbc hb.2 hc.2 hB hC
      · exact star_993 H D hf ha.1 hc.1 hj hac ha.2 hc.2 h3 hA hC
    · exact star_993 H D hf ha.1 hb.1 hj hab ha.2 hb.2 h3 hA hB

/-- **Case II**: with exactly two 9-faces next to `f`, every 3-face next to `f` sits on a side of one of them and has a
9-flank. -/
theorem nine2_sides (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {g1 g2 : ℕ}
    (hU : ((range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 9) = {g1, g2}) (h12 : g1 ≠ g2) :
    ∀ j < 17, H.ρ.faceLen (H.ρ.nbr D j) = 3 →
      (j = (g1 + 1) % 17 ∨ j = (g1 + 16) % 17 ∨ j = (g2 + 1) % 17 ∨ j = (g2 + 16) % 17) ∧
      (H.ρ.faceLen (H.ρ.nbr D ((j + 16) % 17)) = 9 ∨ H.ρ.faceLen (H.ρ.nbr D ((j + 1) % 17)) = 9) := by
  have hg : ∀ g, g = g1 ∨ g = g2 → g < 17 ∧ H.ρ.faceLen (H.ρ.nbr D g) = 9 := by
    intro g hg
    have : g ∈ ({g1, g2} : Finset ℕ) := by rcases hg with rfl | rfl <;> simp
    rw [← hU] at this
    simpa using this
  have h1 := hg g1 (Or.inl rfl)
  have h2 := hg g2 (Or.inr rfl)
  intro j hj h3
  by_cases hA : H.FaceAdj (H.ρ.nbr D g1) (H.ρ.nbr D j)
  · have hp := k3_17 H D hf hj h1.1 h3 (by rw [h1.2]; norm_num) hA
    refine ⟨by omega, ?_⟩
    rcases hp with hp | hp
    · left
      rw [← hp]
      exact h1.2
    · right
      rw [← hp]
      exact h1.2
  · by_cases hB : H.FaceAdj (H.ρ.nbr D g2) (H.ρ.nbr D j)
    · have hp := k3_17 H D hf hj h2.1 h3 (by rw [h2.2]; norm_num) hB
      refine ⟨by omega, ?_⟩
      rcases hp with hp | hp
      · left
        rw [← hp]
        exact h2.2
      · right
        rw [← hp]
        exact h2.2
    · exact (star_993 H D hf h1.1 h2.1 hj h12 h1.2 h2.2 h3 hA hB).elim

/-- **R35 core**: with four 5-faces next to `f`, at most two 3-faces next to `f` have no 5-flank. -/
theorem free3_le2 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (h5 : ((range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 5).card = 4) :
    ((range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 3 ∧
      H.ρ.faceLen (H.ρ.nbr D ((j + 16) % 17)) ≠ 5 ∧ H.ρ.faceLen (H.ρ.nbr D ((j + 1) % 17)) ≠ 5).card ≤ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from hc)
  set U5 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 5 with hU5
  have h3m : ∀ j ∈ t.sort, j < 17 ∧ H.ρ.faceLen (H.ρ.nbr D j) = 3 ∧
      H.ρ.faceLen (H.ρ.nbr D ((j + 16) % 17)) ≠ 5 ∧ H.ρ.faceLen (H.ρ.nbr D ((j + 1) % 17)) ≠ 5 := by
    intro j hj
    have := ht ((Finset.mem_sort _).1 hj)
    simpa using this
  have h5m : ∀ j ∈ U5.sort, j < 17 ∧ H.ρ.faceLen (H.ρ.nbr D j) = 5 := by
    intro j hj
    have := (Finset.mem_sort _).1 hj
    simpa [hU5] using this
  have hlt : ∀ j ∈ t.sort ++ U5.sort, j < 17 := by
    intro j hj
    rcases List.mem_append.1 hj with h | h
    · exact (h3m j h).1
    · exact (h5m j h).1
  have hnd : (t.sort ++ U5.sort).Nodup := by
    refine List.nodup_append.2 ⟨Finset.sort_nodup .., Finset.sort_nodup .., ?_⟩
    intro a ha b hb hab
    rw [hab] at ha
    have := (h3m b ha).2.1
    rw [(h5m b hb).2] at this
    omega
  -- a 3-face without 5-flanks is not adjacent to a 5-face next to `f`
  have h35 : ∀ i ∈ t.sort, ∀ j ∈ U5.sort, ¬ H.FaceAdj (H.ρ.nbr D j) (H.ρ.nbr D i) := by
    intro i hi j hj hadj
    obtain ⟨hi17, hi3, hf1, hf2⟩ := h3m i hi
    obtain ⟨hj17, hj5⟩ := h5m j hj
    rcases k3_17 H D hf hi17 hj17 hi3 (by rw [hj5]; norm_num) hadj with rfl | rfl
    · exact hf1 hj5
    · exact hf2 hj5
  refine star_pos H D hf _ hnd hlt (fun i hi j hj hij => ?_) ?_
  · rcases List.mem_append.1 hi with hi' | hi' <;> rcases List.mem_append.1 hj with hj' | hj'
    · exact H.not_faceAdj_of_sum 2 (by norm_num) (by norm_num) _ _
        (nbr_ne17 H D hf (h3m i hi').1 (h3m j hj').1 hij) (by rw [(h3m i hi').2.1, (h3m j hj').2.1]; norm_num)
    · exact fun h => h35 i hi' j hj' (H.faceAdj_comm h)
    · exact h35 j hj' i hi'
    · exact H.not_faceAdj_of_sum 3 (by norm_num) (by norm_num) _ _
        (nbr_ne17 H D hf (h5m i hi').1 (h5m j hj').1 hij) (by rw [(h5m i hi').2, (h5m j hj').2]; norm_num)
  · rw [List.map_append, List.sum_append, List.length_append,
      List.map_congr_left (fun j hj => (h3m j hj).2.1), List.map_congr_left (fun j hj => (h5m j hj).2),
      List.map_const', List.map_const', List.sum_replicate, List.sum_replicate, Finset.length_sort,
      Finset.length_sort, htc, h5] <;> norm_num

/-! ### Per-member weights -/

/-- Interior 3-rows with no 5-neighbour (Free3 without key 1). -/
def free3Idx (T : ClusterType) : Finset ℕ :=
  (range (T.path.length - 1)).filter fun k => T.rowSizes.getD k 0 = 3 ∧ 1 ≤ k ∧ k + 2 < T.path.length ∧
    T.rowSizes.getD (k - 1) 0 ≠ 5 ∧ T.rowSizes.getD (k + 1) 0 ≠ 5

/-- Interior 3-rows with no 9-neighbour. -/
def b3Idx (T : ClusterType) : Finset ℕ :=
  (range (T.path.length - 1)).filter fun k => T.rowSizes.getD k 0 = 3 ∧ 1 ≤ k ∧ k + 2 < T.path.length ∧
    T.rowSizes.getD (k - 1) 0 ≠ 9 ∧ T.rowSizes.getD (k + 1) 0 ≠ 9

/-- 5-rows next to a 9-row. -/
def s59Idx (T : ClusterType) : Finset ℕ :=
  (range (T.path.length - 1)).filter fun k => T.rowSizes.getD k 0 = 5 ∧
    (T.rowSizes.getD (k + 1) 0 = 9 ∨ (1 ≤ k ∧ T.rowSizes.getD (k - 1) 0 = 9))

/-- The classes S3b, S3c, S35b and the interior B3 rows. -/
noncomputable def wB {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  (if R10F.Arr17K.classOf c = 1 ∨ R10F.Arr17K.classOf c = 2 ∨ R10F.Arr17K.classOf c = 4 then 1 else 0) +
    (b3Idx c.T).card

/-- A member of class S3b, S3c or S35b: its 3-face has no 9-flank. -/
theorem bface (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (c : Cluster H (H.ρ.face D))
    (hB : R10F.Arr17K.classOf c = 1 ∨ R10F.Arr17K.classOf c = 2 ∨ R10F.Arr17K.classOf c = 4) :
    ∃ k, k + 1 < c.T.path.length ∧ c.T.rowSizes.getD k 0 = 3 ∧
      H.ρ.faceLen (H.ρ.nbr D ((offP H D c + k + 16) % 17)) ≠ 9 ∧
      H.ρ.faceLen (H.ρ.nbr D ((offP H D c + k + 1) % 17)) ≠ 9 := by
  obtain ⟨hk1, hk36, -⟩ := keyOf_spec c
  have hfl : ∀ j, H.ρ.faceLen (H.ρ.nbr c.d₀ j) = H.ρ.faceLen (H.ρ.nbr D ((offP H D c + j) % 17)) :=
    fun j => by rw [nbr_c17 H D hf c j]
  by_cases h1 : keyOf c = 1
  · obtain ⟨hp, hr⟩ := key1_T c h1
    have hn : ¬ (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face D) - 1)) = 9 ∨
        H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 9) := by
      intro hc
      have h := cls_k1 c h1
      rw [if_pos hc] at h
      omega
    push_neg at hn
    refine ⟨0, by rw [hp]; norm_num, by rw [hr]; rfl, ?_, ?_⟩
    · rw [Nat.add_zero, ← show (offP H D c + (17 - 1)) % 17 = (offP H D c + 16) % 17 by omega, ← hfl, ← hf]
      exact hn.1
    · rw [Nat.add_zero, ← hfl]
      exact hn.2
  · have h2 : keyOf c = 2 := by
      by_contra h2
      rw [cls_other c h1 h2] at hB
      have := code_ne03 (keyOf c) (by omega)
      have hc : ∀ k < 37, R10F.Arr17K.codeOfKey k ≠ 1 ∧ R10F.Arr17K.codeOfKey k ≠ 2 ∧
          R10F.Arr17K.codeOfKey k ≠ 4 := by decide
      obtain ⟨n1, n2, n4⟩ := hc (keyOf c) (by omega)
      rcases hB with h | h | h
      · exact n1 h
      · exact n2 h
      · exact n4 h
    have hc4 : R10F.Arr17K.classOf c = 4 := by
      rcases hB with h | h | h
      · rw [cls_k2 c h2] at h
        split_ifs at h <;> omega
      · rw [cls_k2 c h2] at h
        split_ifs at h <;> omega
      · exact h
    have hn : H.ρ.faceLen (H.ρ.nbr c.d₀ (if mirOf c then 2 else H.ρ.faceLen (H.ρ.face D) - 1)) ≠ 9 := by
      intro hc
      have h := cls_k2 c h2
      rw [if_pos hc] at h
      omega
    cases hm : mirOf c
    · obtain ⟨-, hp, hr⟩ := key2f_T c h2 hm
      rw [hm, if_neg (by decide)] at hn
      refine ⟨0, by rw [hp]; norm_num, by rw [hr]; rfl, ?_, ?_⟩
      · rw [Nat.add_zero, ← show (offP H D c + (17 - 1)) % 17 = (offP H D c + 16) % 17 by omega, ← hfl, ← hf]
        exact hn
      · rw [Nat.add_zero, len_pos17 H D hf c 1 (by rw [hp]; norm_num), hr]
        decide
    · obtain ⟨-, hp, hr⟩ := key2t_T c h2 hm
      rw [hm, if_pos rfl] at hn
      refine ⟨1, by rw [hp]; norm_num, by rw [hr]; rfl, ?_, ?_⟩
      · rw [show (offP H D c + 1 + 16) % 17 = (offP H D c + 0) % 17 by omega, len_pos17 H D hf c 0
          (by rw [hp]; norm_num), hr]
        decide
      · rw [show offP H D c + 1 + 1 = offP H D c + 2 from rfl, ← hfl]
        exact hn

/-! ### The rows for a family -/

/-- **The rows at 17**: R35 (with R5; Free3 without key 1) and R1 in its three cases. -/
theorem rows17_geo (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (R : Finset (Cluster H (H.ρ.face D))) (hR : R10F.Arr17K.FamOK H D R) :
    ∑ c ∈ R, (free3Idx c.T).card + 6 * ∑ c ∈ R, (rowIdx c.T 5).card ≤ 26 ∧
    ((∑ c ∈ R, (rowIdx c.T 9).card ≤ 1 ∧ ∑ c ∈ R, (wA c + (insIdx c.T).card) ≤ 2 ∧
        ∑ c ∈ R, (wA c + wS c) ≤ 2) ∨
      (∑ c ∈ R, (rowIdx c.T 9).card ≤ 2 ∧ ∑ c ∈ R, ((rowIdx c.T 3).card + (s59Idx c.T).card) ≤ 4 ∧
        ∑ c ∈ R, wB c = 0) ∨
      ∑ c ∈ R, (rowIdx c.T 3).card = 0) := by
  have hoffd : ∀ c : Cluster H (H.ρ.face D), c.d₀ = H.ρ.fdart D (offP H D c) := fun c => (offP_spec H D c).2
  have hP8 : ∀ c : Cluster H (H.ρ.face D), c.T.path.length ≤ 8 := fun c => pathLen_le_eight c
  have hne : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ k < c.T.path.length, ∀ k' < c'.T.path.length,
      (offP H D c + k) % 17 ≠ (offP H D c' + k') % 17 := by
    intro c hc c' hc' hcc k hk k' hk'
    have := pos_ne H D R hR.2 hc hc' hcc (hoffd c) (hoffd c') hk hk'
    rwa [hf] at this
  have hinj : ∀ c : Cluster H (H.ρ.face D), ∀ k < c.T.path.length, ∀ k' < c.T.path.length,
      (offP H D c + k) % 17 = (offP H D c + k') % 17 → k = k' := by
    intro c k hk k' hk' h
    by_contra hkk
    have := hP8 c
    exact pos_ne_self (L := 17) (a := offP H D c) (by norm_num) (by omega) (by omega) hkk h
  -- a general bound: weights given by chain index sets with positions in `U`
  have gen : ∀ (I : Cluster H (H.ρ.face D) → Finset ℕ) (U : Finset ℕ),
      (∀ c, I c ⊆ range (c.T.path.length - 1)) →
      (∀ c ∈ R, ∀ k ∈ I c, (offP H D c + k) % 17 ∈ U) → ∑ c ∈ R, (I c).card ≤ U.card := by
    intro I U hI hU
    refine sum_le_card_disj R (fun c => (I c).image fun k => (offP H D c + k) % 17) U _ ?_ ?_ ?_
    · intro c _
      refine (Finset.card_image_of_injOn fun k hk k' hk' h => ?_).ge
      have h1 := Finset.mem_range.1 (hI c (Finset.mem_coe.1 hk))
      have h2 := Finset.mem_range.1 (hI c (Finset.mem_coe.1 hk'))
      exact hinj c k (by omega) k' (by omega) h
    · intro c hc x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact hU c hc k hk
    · intro c hc c' hc' hcc
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k', hk', hkk⟩ := Finset.mem_image.1 hx'
      have h1 := Finset.mem_range.1 (hI c hk)
      have h2 := Finset.mem_range.1 (hI c' hk')
      exact hne c hc c' hc' hcc k (by omega) k' (by omega) hkk.symm
  have sub_row : ∀ (s : ℕ) (c : Cluster H (H.ρ.face D)), rowIdx c.T s ⊆ range (c.T.path.length - 1) :=
    fun s c => Finset.filter_subset _ _
  set U9 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 9 with hU9
  set U5 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 5 with hU5
  set U3 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 3 with hU3
  have inU : ∀ s (U : Finset ℕ), U = (range 17).filter (fun j => H.ρ.faceLen (H.ρ.nbr D j) = s) →
      ∀ c ∈ R, ∀ k ∈ rowIdx c.T s, (offP H D c + k) % 17 ∈ U := by
    intro s U hU c _ k hk
    simp only [rowIdx, Finset.mem_filter, Finset.mem_range] at hk
    rw [hU, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by norm_num), by rw [len_pos17 H D hf c k (by omega)]; exact hk.2⟩
  have hN5 : ∑ c ∈ R, (rowIdx c.T 5).card ≤ U5.card := gen _ U5 (sub_row 5) (inU 5 U5 hU5)
  have hN9 : ∑ c ∈ R, (rowIdx c.T 9).card ≤ U9.card := gen _ U9 (sub_row 9) (inU 9 U9 hU9)
  have hN3 : ∑ c ∈ R, (rowIdx c.T 3).card ≤ U3.card := gen _ U3 (sub_row 3) (inU 3 U3 hU3)
  -- Free3
  set UF := (range 17).filter (fun j => H.ρ.faceLen (H.ρ.nbr D j) = 3 ∧
    H.ρ.faceLen (H.ρ.nbr D ((j + 16) % 17)) ≠ 5 ∧ H.ρ.faceLen (H.ρ.nbr D ((j + 1) % 17)) ≠ 5) with hUF
  have hF : ∑ c ∈ R, (free3Idx c.T).card ≤ UF.card := by
    refine gen _ UF (fun c => Finset.filter_subset _ _) fun c _ k hk => ?_
    simp only [free3Idx, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk, h3, h1, h2, hm, hp⟩ := hk
    rw [hUF, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by norm_num), by rw [len_pos17 H D hf c k (by omega)]; exact h3, ?_, ?_⟩
    · rw [show ((offP H D c + k) % 17 + 16) % 17 = (offP H D c + (k - 1)) % 17 by omega,
        len_pos17 H D hf c (k - 1) (by omega)]
      exact hm
    · rw [Nat.mod_add_mod, Nat.add_assoc, len_pos17 H D hf c (k + 1) (by omega)]
      exact hp
  have hUF3 : UF.card ≤ U3.card := Finset.card_le_card fun j hj => by
    simp only [hUF, hU3, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, hj.2.1⟩
  have h5 := five_le4 H D hf
  rw [← hU5] at h5
  have h3 := three_le8 H D hf
  rw [← hU3] at h3
  have pR35 : ∑ c ∈ R, (free3Idx c.T).card + 6 * ∑ c ∈ R, (rowIdx c.T 5).card ≤ 26 := by
    by_cases h54 : U5.card = 4
    · have := free3_le2 H D hf h54
      rw [← hUF] at this
      omega
    · omega
  refine ⟨pR35, ?_⟩
  -- R1 by the number of 9-faces next to `f`
  by_cases hc1 : U9.card ≤ 1
  · left
    refine r1_caseI_proved H D hf R hR fun i hi j hj h9i h9j => ?_
    have hi' : i ∈ U9 := by rw [hU9, Finset.mem_filter, Finset.mem_range]; exact ⟨hi, h9i⟩
    have hj' : j ∈ U9 := by rw [hU9, Finset.mem_filter, Finset.mem_range]; exact ⟨hj, h9j⟩
    exact Finset.card_le_one.1 hc1 i hi' j hj'
  · by_cases hc2 : U9.card = 2
    · right; left
      obtain ⟨g1, g2, h12, hg⟩ := Finset.card_eq_two.1 hc2
      have hside := nine2_sides H D hf (hU9.symm.trans hg) h12
      have hg9 : ∀ g ∈ U9, g = g1 ∨ g = g2 := by
        intro g hgm
        rw [hg] at hgm
        simpa using hgm
      refine ⟨by omega, ?_, ?_⟩
      · -- 3-rows and 5-rows next to a 9-row sit on the four sides
        set Sd : Finset ℕ := {(g1 + 1) % 17, (g1 + 16) % 17, (g2 + 1) % 17, (g2 + 16) % 17} with hSd
        have hSd4 : Sd.card ≤ 4 := Finset.card_le_four
        have hSdU : ∀ c ∈ R, ∀ k ∈ rowIdx c.T 3 ∪ s59Idx c.T, (offP H D c + k) % 17 ∈ Sd := by
          intro c _ k hk
          rcases Finset.mem_union.1 hk with hk | hk
          · simp only [rowIdx, Finset.mem_filter, Finset.mem_range] at hk
            have h3c := len_pos17 H D hf c k (by omega)
            rw [hk.2] at h3c
            have := (hside _ (Nat.mod_lt _ (by norm_num)) h3c).1
            simp only [hSd, Finset.mem_insert, Finset.mem_singleton]
            omega
          · simp only [s59Idx, Finset.mem_filter, Finset.mem_range] at hk
            obtain ⟨hk, -, h9⟩ := hk
            have hrl := rows_len c
            rcases h9 with h9 | ⟨hk1, h9⟩
            · have hk1 : k + 1 < c.T.rowSizes.length := by
                by_contra hcon
                rw [getD_ge _ _ (by omega)] at h9
                omega
              have h9' := len_pos17 H D hf c (k + 1) (by omega)
              rw [h9] at h9'
              have hm : (offP H D c + (k + 1)) % 17 ∈ U9 := by
                rw [hU9, Finset.mem_filter, Finset.mem_range]
                exact ⟨Nat.mod_lt _ (by norm_num), h9'⟩
              have := hg9 _ hm
              simp only [hSd, Finset.mem_insert, Finset.mem_singleton]
              omega
            · have h9' := len_pos17 H D hf c (k - 1) (by omega)
              rw [h9] at h9'
              have hm : (offP H D c + (k - 1)) % 17 ∈ U9 := by
                rw [hU9, Finset.mem_filter, Finset.mem_range]
                exact ⟨Nat.mod_lt _ (by norm_num), h9'⟩
              have := hg9 _ hm
              simp only [hSd, Finset.mem_insert, Finset.mem_singleton]
              omega
        have := gen (fun c => rowIdx c.T 3 ∪ s59Idx c.T) Sd
          (fun c => Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hSdU
        calc ∑ c ∈ R, ((rowIdx c.T 3).card + (s59Idx c.T).card)
              = ∑ c ∈ R, (rowIdx c.T 3 ∪ s59Idx c.T).card := by
                refine Finset.sum_congr rfl fun c _ => (Finset.card_union_of_disjoint ?_).symm
                rw [Finset.disjoint_left]
                intro k hk hk'
                simp only [rowIdx, s59Idx, Finset.mem_filter] at hk hk'
                omega
            _ ≤ Sd.card := this
            _ ≤ 4 := hSd4
      · -- no B3 3-face: every 3-face has a 9-flank
        refine Finset.sum_eq_zero fun c _ => ?_
        have hnoB : ∀ k, k + 1 < c.T.path.length → c.T.rowSizes.getD k 0 = 3 →
            H.ρ.faceLen (H.ρ.nbr D ((offP H D c + k + 16) % 17)) ≠ 9 →
            H.ρ.faceLen (H.ρ.nbr D ((offP H D c + k + 1) % 17)) ≠ 9 → False := by
          intro k hk h3k hn1 hn2
          have h3c := len_pos17 H D hf c k hk
          rw [h3k] at h3c
          rcases (hside _ (Nat.mod_lt _ (by norm_num)) h3c).2 with h | h
          · rw [Nat.mod_add_mod] at h
            exact hn1 h
          · rw [Nat.mod_add_mod] at h
            exact hn2 h
        unfold wB
        have hb : b3Idx c.T = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          simp only [b3Idx, Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hk, h3k, hk1, hk2, hm, hp⟩ := hk
          refine hnoB k (by omega) h3k ?_ ?_
          · rw [show (offP H D c + k + 16) % 17 = (offP H D c + (k - 1)) % 17 by omega,
              len_pos17 H D hf c (k - 1) (by omega)]
            exact hm
          · rw [Nat.add_assoc, len_pos17 H D hf c (k + 1) (by omega)]
            exact hp
        rw [hb, Finset.card_empty, Nat.add_zero]
        split_ifs with hB
        · obtain ⟨k, hk, h3k, hn1, hn2⟩ := bface H D hf c hB
          exact (hnoB k hk h3k hn1 hn2).elim
        · rfl
    · right; right
      have h93 : 3 ≤ U9.card := by omega
      have hno := no3_of_nine3 H D hf h93
      have hU30 : U3.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        simp only [hU3, Finset.mem_filter, Finset.mem_range] at hj
        exact hno j hj.1 hj.2
      omega

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.star_pos
#print axioms Erdos64.Planar.Top.T54M.five_le4
#print axioms Erdos64.Planar.Top.T54M.three_le8
#print axioms Erdos64.Planar.Top.T54M.free3_le2
#print axioms Erdos64.Planar.Top.T54M.no3_of_nine3
#print axioms Erdos64.Planar.Top.T54M.nine2_sides
#print axioms Erdos64.Planar.Top.T54M.bface
#print axioms Erdos64.Planar.Top.T54M.rows17_geo
