/-
Erdős Problem 64 for cubic planar graphs: soundness of the RUN kill of the size-17 certificates from two facts about
the checker data (agent T54M, 2026-12-10; second version: T54M20RunK failed in round dx).
-/
module

public import Erdos64.Planar.Top.T54M20Runc
public import Erdos64.Planar.Top.R10FCert17b

/-!
# RUN from the word facts S1 and S2

The checker is the production checker `R10F.Arr17C` (`R10FCert17b`).
* `WordOK H D r0 w` (S1): at every `known` position `q` of the word `w`, `q < 17` and the f-neighbour at `r0 + q`
  has the length `getW w q`.
* `SlotOK H D r0 sl w` (S2): two positions of the same slot that are not `adjQ` carry non-adjacent f-neighbours.
* `cna_nadj`: `cnaQ` gives non-adjacent f-neighbours (a chain 3-face by `k3_adj`, the pair rule, S2).
* `runKill_sound_S`: with S1 and S2, a RUN kill is false (L7 `run_cycle17_end`, then `noU7`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **S1**: the word gives the lengths of the f-neighbours at its known positions. -/
def WordOK (H : HK.HKData G) (D : G.Dart) (r0 w : ℕ) : Prop :=
  ∀ q, R10F.Arr17C.known w q = true → q < 17 ∧ H.ρ.faceLen (H.ρ.nbr D (r0 + q)) = getW w q

/-- **S2**: two positions of the same slot that are not `adjQ` carry non-adjacent f-neighbours. -/
def SlotOK (H : HK.HKData G) (D : G.Dart) (r0 : ℕ) (sl : List R10F.Arr17C.Slot) (w : ℕ) : Prop :=
  ∀ q1 q2, q1 < 17 → q2 < 17 → q1 ≠ q2 → R10F.Arr17C.slotOf sl q1 ≠ 0 →
    R10F.Arr17C.slotOf sl q1 = R10F.Arr17C.slotOf sl q2 → R10F.Arr17C.adjQ sl w q1 q2 = false →
    ¬ H.FaceAdj (H.ρ.nbr D (r0 + q1)) (H.ρ.nbr D (r0 + q2))

theorem nbr_pos17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {a b : ℕ}
    (h : H.ρ.nbr D a = H.ρ.nbr D b) : a % 17 = b % 17 := by
  by_contra hne
  rw [← nbr_mod17 H D hf a, ← nbr_mod17 H D hf b] at h
  exact nbr_ne17 H D hf (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hne h

theorem adjQ_far {sl : List R10F.Arr17C.Slot} {w q1 q2 : ℕ} (h : R10F.Arr17C.adjQ sl w q1 q2 = false) :
    (q2 + 17 - q1) % 17 ≠ 1 ∧ (q2 + 17 - q1) % 17 ≠ 16 := by
  unfold R10F.Arr17C.adjQ at h
  constructor <;> intro hd <;> simp [hd] at h

theorem is3_getW {sl : List R10F.Arr17C.Slot} {w q : ℕ} (h : R10F.Arr17C.is3 sl w q = true) : getW w q = 3 := by
  unfold R10F.Arr17C.is3 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem known_of_3 {w q : ℕ} (h : getW w q = 3) : R10F.Arr17C.known w q = true := by
  unfold R10F.Arr17C.known
  rw [h]
  decide

theorem getW_le (w q : ℕ) : getW w q ≤ 15 := Nat.and_le_right

/-- **`cnaQ` gives non-adjacent f-neighbours.** -/
theorem cna_nadj (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (r0 : ℕ)
    (sl : List R10F.Arr17C.Slot) (w : ℕ) (hW : WordOK H D r0 w) (hS : SlotOK H D r0 sl w)
    (q1 q2 : ℕ) (h1 : q1 < 17) (h2 : q2 < 17) (hc : R10F.Arr17C.cnaQ sl w q1 q2 = true) :
    ¬ H.FaceAdj (H.ρ.nbr D (r0 + q1)) (H.ρ.nbr D (r0 + q2)) := by
  unfold R10F.Arr17C.cnaQ at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨hne, hadj⟩, hcase⟩ := hc
  have hfar := adjQ_far hadj
  have hfacene : H.ρ.nbr D (r0 + q1) ≠ H.ρ.nbr D (r0 + q2) := fun h => hne (by
    have := nbr_pos17 H D hf h
    omega)
  -- a chain 3-face at `p` is adjacent to the f-neighbour at `q` only if `q` is next to `p`
  have k3 : ∀ p q, p < 17 → q < 17 → p ≠ q → R10F.Arr17C.is3 sl w p = true → (q + 17 - p) % 17 ≠ 1 →
      (q + 17 - p) % 17 ≠ 16 → ¬ H.FaceAdj (H.ρ.nbr D (r0 + q)) (H.ρ.nbr D (r0 + p)) := by
    intro p q hp hq hpq h3 hd1 hd16 hadj'
    have h3' := (hW p (known_of_3 (is3_getW h3))).2
    rw [is3_getW h3] at h3'
    rcases k3_adj H D 17 hf (r0 + p) h3' _ hadj' with h | h | h | h
    · have := nbr_pos17 H D hf h
      omega
    · exact S12.nbr_ne_face' H D (r0 + q) h.symm
    · have := nbr_pos17 H D hf h
      omega
    · have := nbr_pos17 H D hf h
      omega
  rcases hcase with ((h3 | h3) | hk) | hsl
  · exact fun h => k3 q1 q2 h1 h2 hne h3 hfar.1 hfar.2 (H.faceAdj_comm h)
  · exact k3 q2 q1 h2 h1 (Ne.symm hne) h3 (by omega) (by omega)
  · obtain ⟨⟨k1, k2⟩, hu⟩ := hk
    have e1 := (hW q1 k1).2
    have e2 := (hW q2 k2).2
    have l1 := H.three_le_faceLen (H.ρ.nbr D (r0 + q1))
    have l2 := H.three_le_faceLen (H.ρ.nbr D (r0 + q2))
    simp only [inU7, Bool.or_eq_true, beq_iff_eq] at hu
    rcases hu with ((((hu | hu) | hu) | hu) | hu) | hu
    · exact H.not_faceAdj_of_sum 2 (by norm_num) (by norm_num) _ _ hfacene
        (by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; omega)
    · exact H.not_faceAdj_of_sum 3 (by norm_num) (by norm_num) _ _ hfacene
        (by rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; omega)
    · exact H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _ hfacene
        (by rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; omega)
    · exact H.not_faceAdj_of_sum 5 (by norm_num) (by norm_num) _ _ hfacene
        (by rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; omega)
    · exact H.not_faceAdj_of_sum 6 (by norm_num) (by norm_num) _ _ hfacene
        (by rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; omega)
    · exact H.not_faceAdj_of_sum 7 (by norm_num) (by norm_num) _ _ hfacene
        (by rw [show (2 : ℕ) ^ 7 = 128 by norm_num]; omega)
  · obtain ⟨hs0, hseq⟩ := hsl
    exact hS q1 q2 h1 h2 hne hs0 hseq hadj

theorem filter_len_cnt3 (p : ℕ → Bool) : ∀ n, ((List.range n).filter p).length = cnt3 p n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, filter_len_cnt3 p n]
    simp only [cnt3]
    cases h : p n <;> simp [h]

theorem foldl_sumF (H : HK.HKData G) (D : G.Dart) (r0 i w : ℕ) : ∀ n,
    (∀ k < n, H.ρ.faceLen (H.ρ.nbr D (r0 + i + k)) = getW w ((i + k) % 17)) →
    ((List.range n).map fun k => (i + k) % 17).foldl (fun s q => s + getW w q) 0 = sumF H D (r0 + i) n
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.foldl_append,
      foldl_sumF H D r0 i w n (fun k hk => h k (by omega))]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    show sumF H D (r0 + i) n + getW w ((i + n) % 17) =
      sumF H D (r0 + i) n + H.ρ.faceLen (H.ρ.nbr D (r0 + i + n))
    rw [h n (by omega)]

theorem getD_pos (i r k : ℕ) (hk : k < r) :
    ((List.range r).map fun k => (i + k) % 17).getD k 0 = (i + k) % 17 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- **RUN from S1 and S2**: a RUN kill is false. -/
theorem runKill_sound_S (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (r0 : ℕ)
    (sl : List R10F.Arr17C.Slot) (w : ℕ) (hW : WordOK H D r0 w) (hS : SlotOK H D r0 sl w) (i r : ℕ)
    (hk : R10F.Arr17C.runKill sl w i r = true) : False := by
  unfold R10F.Arr17C.runKill at hk
  split at hk
  case h_2 => exact absurd hk (by decide)
  case h_1 b hb =>
  unfold R10F.Arr17C.runBnd at hb
  simp only at hb
  split_ifs at hb with hA hB
  have hbv := Option.some.inj hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hA hB
  obtain ⟨⟨hr2, hr15⟩, hkn⟩ := hA
  rw [List.all_eq_true] at hkn hB
  have hknown : ∀ k < r, R10F.Arr17C.known w ((i + k) % 17) = true := fun k hk =>
    hkn _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  have htr : ∀ k, H.ρ.nbr D (r0 + (i + k) % 17) = H.ρ.nbr D (r0 + i + k) := by
    intro k
    rw [← nbr_mod17 H D hf (r0 + (i + k) % 17), ← nbr_mod17 H D hf (r0 + i + k)]
    congr 1
    omega
  have hlen : ∀ k < r, H.ρ.faceLen (H.ρ.nbr D (r0 + i + k)) = getW w ((i + k) % 17) := by
    intro k hk
    rw [← htr k]
    exact (hW _ (hknown k hk)).2
  have hpairs : ∀ a b, a < r → b < r → a + 2 ≤ b →
      (b = a + 2 ∧ R10F.Arr17C.is3 sl w ((i + (a + 1)) % 17) = true) ∨
        R10F.Arr17C.cnaQ sl w ((i + a) % 17) ((i + b) % 17) = true := by
    intro a b ha hb hab
    have h := hB a (List.mem_range.2 ha)
    rw [List.all_eq_true] at h
    have h' := h b (List.mem_range.2 hb)
    rw [if_pos hab] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨hb2, h3⟩ | hc
    · refine Or.inl ⟨hb2, ?_⟩
      rw [getD_pos i r (a + 1) (by omega)] at h3
      exact h3
    · right
      rw [getD_pos i r a ha, getD_pos i r b hb] at hc
      exact hc
  set t3 : ℕ → Bool := fun k => decide (1 ≤ k) && decide (k + 1 < r) &&
    R10F.Arr17C.is3 sl w ((i + k) % 17) with ht3def
  have ht3 : ∀ k, t3 k = true → 1 ≤ k ∧ k + 1 < r ∧ H.ρ.faceLen (H.ρ.nbr D (r0 + i + k)) = 3 := by
    intro k hk
    simp only [ht3def, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    refine ⟨hk1, hk2, ?_⟩
    rw [hlen k (by omega)]
    exact is3_getW hk3
  have hnorm : ∀ k < r, H.ρ.nbr D (r0 + i + k) ∉ H.exc := by
    intro k hk
    refine H.normal_of_faceLen_le ?_
    rw [hlen k hk]
    have := getW_le w ((i + k) % 17)
    omega
  have hna : ∀ a b, a + 2 ≤ b → b < r → (b = a + 2 ∧ t3 (a + 1) = true) ∨
      ¬ H.FaceAdj (H.ρ.nbr D (r0 + i + a)) (H.ρ.nbr D (r0 + i + b)) := by
    intro a b hab hb
    rcases hpairs a b (by omega) hb hab with ⟨hb2, h3⟩ | hc
    · refine Or.inl ⟨hb2, ?_⟩
      simp only [ht3def, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, h3⟩
    · right
      have := cna_nadj H D hf r0 sl w hW hS _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hc
      rw [htr a, htr b] at this
      exact this
  obtain ⟨l, hl, hll, -, -⟩ := run_cycle17_end H D hf (r0 + i) r (by omega) (by omega) t3 ht3 hnorm hna
  have hfold := foldl_sumF H D r0 i w r hlen
  have hinner : ((List.range r).filter fun k => decide (1 ≤ k) && decide (k + 1 < r) &&
      R10F.Arr17C.is3 sl w (((List.range r).map fun k => (i + k) % 17).getD k 0)).length = cnt3 t3 r := by
    rw [← filter_len_cnt3 t3 r]
    congr 1
    refine List.filter_congr fun k hk => ?_
    rw [getD_pos i r k (List.mem_range.1 hk)]
  have hbl : b = l.length := by
    rw [← hbv, hfold, hinner]
    omega
  have hU : l.length ∈ HK.U7 := by
    rw [← hbl]
    simp only [inU7, Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with ((((hk | hk) | hk) | hk) | hk) | hk <;> rw [hk] <;> decide
  exact H.noU7 l hl hU

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.cna_nadj
#print axioms Erdos64.Planar.Top.T54M.runKill_sound_S
