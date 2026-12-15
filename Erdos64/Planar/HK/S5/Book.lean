/-
Erdős Problem 64 for cubic planar graphs: the bookkeeping of [HK] Lemma 5.3, in positions.
-/
module

public import Erdos64.Planar.HK.S5.Tables

/-!
# Bookkeeping in positions ([HK] Lemma 5.3, identity (★))

Let `d₀` be a dart and `n = faceLen (face d₀)`. The darts `fdart d₀ j` for `j < n` walk around the
face. Position `j` has two parts.

* The vertex part `vpart j = ownAmt (fdart d₀ j) + lnk (spoke d₀ j).symm`: what the vertex
  `fvert d₀ j` sends to the face, its own amount and the link it forwards.
* The edge part `epart j = dir (fdart d₀ j).symm`: what the face across the `j`-th edge sends
  directly to the face.

For `9 ≤ n` the outgoing legs of the face vanish by the gates of `Tables.lean`. So the modified
charge of the face is `4 - n + ∑ (vpart j + epart j)` (`chStar_face_eq`).

A block `(s, len)` covers the vertex positions `s, …, s + len - 1` and the inner edge positions
`s, …, s + len - 2`, read modulo `n` (`blockV`, `blockE`). The block lemma `block_bound` is pure
arithmetic. Blocks with disjoint vertex positions, a block for every charged edge, and at most
`1/3` on every vertex outside the blocks give the bound with the block sums (`chStar_le_blocks`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

/-! ### Blocks of positions (no graph) -/

/-- The vertex positions of a block: `s, …, s + len - 1`, modulo `n`. -/
def blockV (s len n : ℕ) : Finset ℕ := (range len).image fun t => (s + t) % n

/-- The inner edge positions of a block: `s, …, s + len - 2`, modulo `n`. -/
def blockE (s len n : ℕ) : Finset ℕ := (range (len - 1)).image fun t => (s + t) % n

theorem mem_blockV {s len n v : ℕ} : v ∈ blockV s len n ↔ ∃ t < len, (s + t) % n = v := by
  simp [blockV]

theorem mem_blockE {s len n e : ℕ} : e ∈ blockE s len n ↔ ∃ t < len - 1, (s + t) % n = e := by
  simp [blockE]

theorem blockV_subset_range {s len n : ℕ} (hn : 0 < n) : blockV s len n ⊆ range n := by
  intro v hv
  obtain ⟨t, -, rfl⟩ := mem_blockV.1 hv
  exact mem_range.2 (Nat.mod_lt _ hn)

theorem blockE_subset_blockV (s len n : ℕ) : blockE s len n ⊆ blockV s len n := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_blockE.1 he
  exact mem_blockV.2 ⟨t, by omega, rfl⟩

/-- Distinct positions `t < len ≤ n` give distinct residues `(s + t) % n`. -/
theorem blockV_injOn {s len n : ℕ} (hlen : len ≤ n) :
    Set.InjOn (fun t => (s + t) % n) (range len : Set ℕ) := by
  intro t ht t' ht' h
  have ht1 : t < len := mem_range.1 (Finset.mem_coe.1 ht)
  have ht2 : t' < len := mem_range.1 (Finset.mem_coe.1 ht')
  have h' : s + t ≡ s + t' [MOD n] := h
  have hmod : t ≡ t' [MOD n] := Nat.ModEq.add_left_cancel' s h'
  unfold Nat.ModEq at hmod
  rwa [Nat.mod_eq_of_lt (by omega : t < n), Nat.mod_eq_of_lt (by omega : t' < n)] at hmod

theorem card_blockV {s len n : ℕ} (hlen : len ≤ n) : (blockV s len n).card = len := by
  unfold blockV
  rw [card_image_of_injOn (blockV_injOn (s := s) hlen), card_range]

/-- Blocks with disjoint vertex positions in `range n` have at most `n` vertex positions in
total. -/
theorem blockV_sum_card_le {ι : Type*} (R : Finset ι) (n : ℕ) (Bv : ι → Finset ℕ)
    (hBv : ∀ i ∈ R, Bv i ⊆ range n) (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (Bv i) (Bv j)) :
    ∑ i ∈ R, (Bv i).card ≤ n := by
  have hpd : (R : Set ι).PairwiseDisjoint Bv := fun i hi j hj hij => hdisj i hi j hj hij
  have hU : R.biUnion Bv ⊆ range n := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact hBv i hi hvi
  rw [← card_biUnion hpd]
  simpa using card_le_card hU

/-- The arithmetic core of [HK] (★). The vertex positions outside the blocks carry at most `1/3`,
and every charged edge lies in a block. The block sums and the leftover positions give the bound. -/
theorem block_bound {ι : Type*} (R : Finset ι) (n : ℕ) (vpart epart : ℕ → ℚ)
    (Bv Be : ι → Finset ℕ)
    (hBv : ∀ i ∈ R, Bv i ⊆ range n) (hBe : ∀ i ∈ R, Be i ⊆ Bv i)
    (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (Bv i) (Bv j))
    (hcover : ∀ e ∈ range n, epart e ≠ 0 → ∃ i ∈ R, e ∈ Be i)
    (hvs : ∀ v ∈ range n, (∀ i ∈ R, v ∉ Bv i) → vpart v ≤ 1 / 3) :
    ∑ j ∈ range n, vpart j + ∑ j ∈ range n, epart j ≤
      ∑ i ∈ R, (∑ v ∈ Bv i, vpart v + ∑ e ∈ Be i, epart e) +
        ((n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ)) / 3 := by
  have hpd : (R : Set ι).PairwiseDisjoint Bv := fun i hi j hj hij => hdisj i hi j hj hij
  have hpdE : (R : Set ι).PairwiseDisjoint Be := fun i hi j hj hij =>
    (hdisj i hi j hj hij).mono (hBe i hi) (hBe j hj)
  have hUn : R.biUnion Bv ⊆ range n := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact hBv i hi hvi
  have hEn : R.biUnion Be ⊆ R.biUnion Bv := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact mem_biUnion.2 ⟨i, hi, hBe i hi hvi⟩
  have hEr : R.biUnion Be ⊆ range n := hEn.trans hUn
  -- The vertex part: split off the positions covered by blocks.
  have hUcard : (R.biUnion Bv).card = ∑ i ∈ R, (Bv i).card := card_biUnion hpd
  have hUle : (R.biUnion Bv).card ≤ n := by
    simpa using card_le_card hUn
  have hcompl : (((range n \ R.biUnion Bv).card : ℕ) : ℚ) =
      (n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ) := by
    rw [card_sdiff_of_subset hUn, card_range, Nat.cast_sub hUle, hUcard, Nat.cast_sum]
  have hsplitV : ∑ j ∈ range n, vpart j =
      ∑ j ∈ range n \ R.biUnion Bv, vpart j + ∑ j ∈ R.biUnion Bv, vpart j :=
    (sum_sdiff (f := vpart) hUn).symm
  have hUsum : ∑ j ∈ R.biUnion Bv, vpart j = ∑ i ∈ R, ∑ v ∈ Bv i, vpart v :=
    sum_biUnion hpd
  have hcomp : ∑ j ∈ range n \ R.biUnion Bv, vpart j ≤
      ((n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ)) / 3 := by
    have h1 : ∑ j ∈ range n \ R.biUnion Bv, vpart j ≤
        ∑ j ∈ range n \ R.biUnion Bv, (1 / 3 : ℚ) := by
      apply sum_le_sum
      intro v hv
      rw [mem_sdiff] at hv
      exact hvs v hv.1 (fun i hi hvi => hv.2 (mem_biUnion.2 ⟨i, hi, hvi⟩))
    rw [sum_const, nsmul_eq_mul, hcompl] at h1
    linarith
  -- The edge part: only the inner edges of the blocks carry charge.
  have hEsum : ∑ j ∈ range n, epart j = ∑ e ∈ R.biUnion Be, epart e := by
    symm
    apply sum_subset hEr
    intro x hx hxE
    by_contra hne
    obtain ⟨i, hi, hxi⟩ := hcover x hx hne
    exact hxE (mem_biUnion.2 ⟨i, hi, hxi⟩)
  have hEsum' : ∑ e ∈ R.biUnion Be, epart e = ∑ i ∈ R, ∑ e ∈ Be i, epart e :=
    sum_biUnion hpdE
  have key : ∑ j ∈ range n, vpart j + ∑ j ∈ range n, epart j =
      ∑ j ∈ range n \ R.biUnion Bv, vpart j +
        (∑ i ∈ R, ∑ v ∈ Bv i, vpart v + ∑ i ∈ R, ∑ e ∈ Be i, epart e) := by
    rw [hsplitV, hEsum, hEsum', hUsum]
    ring
  rw [key, sum_add_distrib]
  linarith

/-! ### The parts of the positions of a face -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertex part of position `j`: what the vertex `fvert d₀ j` sends to the face of `d₀`, its
own amount and the link it forwards. -/
noncomputable def vpart (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : ℚ :=
  ownAmt H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j).symm

/-- The edge part of position `j`: what the face across the `j`-th edge sends directly to the face
of `d₀`. -/
noncomputable def epart (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : ℚ :=
  dir H (H.ρ.fdart d₀ j).symm

/-- For a face of length at least `9` the outgoing legs vanish, so the modified charge of the face
is `4 - n` plus the sum of the vertex and edge parts. This is the form (★) of [HK] Lemma 5.3. -/
theorem chStar_face_eq (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀)) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) =
      4 - (H.ρ.faceLen (H.ρ.face d₀) : ℚ) +
        ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), (vpart H d₀ j + epart H d₀ j) := by
  have hout : ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
      (dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hrr : H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j)) = H.ρ.fdart d₀ j := by
      unfold RotationSystem.spoke
      exact H.ρ.rot_rot_rot H.cubic _
    have hf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = H.ρ.faceLen (H.ρ.face d₀) := by
      rw [H.ρ.face_fdart]
    have h1 : dir H (H.ρ.fdart d₀ j) = 0 :=
      dir_sender H _ (by rw [hf]; omega) (by rw [hf]; omega)
    have h2 : lnk H (H.ρ.spoke d₀ j) = 0 :=
      lnk_sender H _ (by rw [hrr, hf]; omega) (by rw [hrr, hf]; omega)
    rw [h1, h2, add_zero]
  rw [chStar_face, hout, sub_zero]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold vpart epart
  ring

/-- The block form of [HK] (★). Blocks `(Bv i, Be i)` with disjoint vertex sets, a block for every
charged edge, and at most `1/3` on every vertex outside the blocks give the bound. -/
theorem chStar_le_blocks {ι : Type*} (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀)) (R : Finset ι) (Bv Be : ι → Finset ℕ)
    (hBv : ∀ i ∈ R, Bv i ⊆ range (H.ρ.faceLen (H.ρ.face d₀)))
    (hBe : ∀ i ∈ R, Be i ⊆ Bv i)
    (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (Bv i) (Bv j))
    (hcover : ∀ e ∈ range (H.ρ.faceLen (H.ρ.face d₀)), epart H d₀ e ≠ 0 →
      ∃ i ∈ R, e ∈ Be i)
    (hvs : ∀ v ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
      (∀ i ∈ R, v ∉ Bv i) → vpart H d₀ v ≤ 1 / 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤
      4 - (H.ρ.faceLen (H.ρ.face d₀) : ℚ) +
        ∑ i ∈ R, (∑ v ∈ Bv i, vpart H d₀ v + ∑ e ∈ Be i, epart H d₀ e) +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ)) / 3 := by
  have key : ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), (vpart H d₀ j + epart H d₀ j) =
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), vpart H d₀ j +
        ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), epart H d₀ j :=
    sum_add_distrib
  have hb := block_bound R (H.ρ.faceLen (H.ρ.face d₀)) (vpart H d₀) (epart H d₀) Bv Be hBv hBe
    hdisj hcover hvs
  rw [chStar_face_eq H d₀ hn, key]
  linarith

/-- The block form of [HK] (★) with blocks given by a start position and a number of path vertices.
The block of `i` covers the vertex positions `start i, …, start i + len i - 1` and the inner edge
positions before them, modulo the face length. -/
theorem chStar_le_starts {ι : Type*} (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀)) (R : Finset ι) (start len : ι → ℕ)
    (hlen : ∀ i ∈ R, len i ≤ H.ρ.faceLen (H.ρ.face d₀))
    (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      Disjoint (blockV (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀)))
        (blockV (start j) (len j) (H.ρ.faceLen (H.ρ.face d₀))))
    (hcover : ∀ e ∈ range (H.ρ.faceLen (H.ρ.face d₀)), epart H d₀ e ≠ 0 →
      ∃ i ∈ R, e ∈ blockE (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀)))
    (hvs : ∀ v ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
      (∀ i ∈ R, v ∉ blockV (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀))) →
        vpart H d₀ v ≤ 1 / 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤
      4 - (H.ρ.faceLen (H.ρ.face d₀) : ℚ) +
        ∑ i ∈ R, (∑ v ∈ blockV (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀)), vpart H d₀ v +
          ∑ e ∈ blockE (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀)), epart H d₀ e) +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ i ∈ R, (len i : ℚ)) / 3 := by
  have hn0 : 0 < H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hb := chStar_le_blocks H d₀ hn R
    (fun i => blockV (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀)))
    (fun i => blockE (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀)))
    (fun i _ => blockV_subset_range hn0) (fun i _ => blockE_subset_blockV _ _ _) hdisj hcover hvs
  have hsum : ∑ i ∈ R, ((blockV (start i) (len i) (H.ρ.faceLen (H.ρ.face d₀))).card : ℚ) =
      ∑ i ∈ R, (len i : ℚ) :=
    Finset.sum_congr rfl (fun i hi => by rw [card_blockV (hlen i hi)])
  rw [hsum] at hb
  exact hb

end Erdos64.Planar.HK.S5

end
