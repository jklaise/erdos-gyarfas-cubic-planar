/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for faces of length `5` ([HK] Section 5).
-/
module

public import Erdos64.Planar.HK.S5.Tables
public import Erdos64.Planar.HK.S5.Star
public import Erdos64.Planar.HK.S2.Setup5
public import Erdos64.Planar.HK.S2.Geom214
public import Erdos64.Planar.HK.S2.Geom215

/-!
# Local lemmas for the `5`-faces

Positional facts about the faces of the darts `fdart d₀ j`, the non-negativity of the tables, the
own amounts of the vertices of a `5`-face, and the neighbours of a face (every face adjacent to a
face `f` is one of the neighbours `nbr d₀ k`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

theorem fdart_fdart' (H : HK.HKData G) (d : G.Dart) (j k : ℕ) :
    H.ρ.fdart (H.ρ.fdart d j) k = H.ρ.fdart d (j + k) := by
  unfold RotationSystem.fdart
  rw [← Function.iterate_add_apply, add_comm]

theorem nbr_fdart (H : HK.HKData G) (d : G.Dart) (j k : ℕ) :
    H.ρ.nbr (H.ρ.fdart d j) k = H.ρ.nbr d (j + k) := by
  unfold RotationSystem.nbr
  rw [fdart_fdart']

theorem nz_fdart (H : HK.HKData G) (d : G.Dart) (j k : ℕ) :
    nz H (H.ρ.fdart d j) k = nz H d (j + k) := by
  unfold nz
  rw [nbr_fdart]

theorem nz_period (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 5) (k : ℕ) :
    nz H d (k + 5) = nz H d k := by
  unfold nz RotationSystem.nbr
  rw [show k + 5 = k + H.ρ.faceLen (H.ρ.face d) by rw [h], H.ρ.fdart_add_faceLen]

theorem nz_add_mul (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 5) (r q : ℕ) :
    nz H d (r + 5 * q) = nz H d r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 5 * (q + 1) = (r + 5 * q) + 5 by ring, nz_period H d h, ih]

/-- The lengths of the neighbours of a `5`-face are periodic with period `5`. -/
theorem nz_mod (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 5) (k : ℕ) :
    nz H d k = nz H d (k % 5) := by
  have := nz_add_mul H d h (k % 5) (k / 5)
  rw [Nat.mod_add_div] at this
  exact this

theorem spoke_period (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 5) (j : ℕ) :
    H.ρ.spoke d (j + 5) = H.ρ.spoke d j := by
  have := H.ρ.fdart_add_faceLen d j
  rw [h] at this
  unfold RotationSystem.spoke
  rw [this]

theorem rot_rot_spoke (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.rot (H.ρ.spoke d j)) = H.ρ.fdart d j := by
  unfold RotationSystem.spoke
  exact H.ρ.rot_rot_rot H.cubic _

/-- The face of `d.symm` as a neighbour: the neighbour across the `4`-th edge of the vertex
`fdart d j`, the face on the other side of the spoke at `j`. -/
theorem face_spoke_five (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 5)
    (j : ℕ) : H.ρ.face (H.ρ.spoke d j).symm = H.ρ.nbr d (j + 4) := by
  rw [← spoke_period H d h j]
  exact H.ρ.face_spoke_succ_symm d H.cubic (j + 4)

theorem ownAmt_fdart_five (H : HK.HKData G) (d₀ : G.Dart) (h : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (j : ℕ) : ownAmt H (H.ρ.fdart d₀ j) =
      ownVal 5 (nz H d₀ j) (nz H d₀ (j + 4)) (R14b H (H.ρ.fdart d₀ j).fst) := by
  unfold ownAmt
  have e0 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = 5 := by
    rw [H.ρ.face_fdart, h]
  have e1 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ j))) = nz H d₀ j := by
    unfold nz
    rw [H.ρ.face_rot]
    rfl
  have e2 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j)))) = nz H d₀ (j + 4) := by
    unfold nz
    have hf : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j))) = H.ρ.nbr d₀ (j + 4) := by
      rw [H.ρ.face_rot]
      exact face_spoke_five H d₀ h j
    rw [hf]
  rw [e0, e1, e2]

/-- A vertex of a `5`-face with no neighbour of length `3` sends `1/3` to the `5`-face. -/
theorem ownVal_five_no3 (b c : ℕ) (hb : b ≠ 3) (hc : c ≠ 3) (r : Prop) :
    ownVal 5 b c r = 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 5 b c := by unfold P12; omega
  have h13 : ¬ P13 5 b c := by unfold P13; omega
  have h14 : ¬ P14 5 b c := by unfold P14; omega
  rw [if_neg h12, if_neg h13, if_neg h14]

theorem amt4b_nonneg (H : HK.HKData G) (d : G.Dart) : 0 ≤ amt4b H d := by
  unfold amt4b
  dsimp only
  split_ifs <;> norm_num

theorem dir3_nonneg (H : HK.HKData G) (d : G.Dart) : 0 ≤ dir3 H d := by
  unfold dir3
  split_ifs <;> first | exact amt4b_nonneg H d | norm_num

theorem dir5_nonneg (H : HK.HKData G) (d : G.Dart) : 0 ≤ dir5 H d := by
  unfold dir5
  split_ifs <;> norm_num

theorem dir_nonneg (H : HK.HKData G) (d : G.Dart) : 0 ≤ dir H d := by
  unfold dir
  split_ifs
  · exact dir3_nonneg H d
  · exact dir5_nonneg H d
  · norm_num

theorem lnk_nonneg (H : HK.HKData G) (d : G.Dart) : 0 ≤ lnk H d := by
  unfold lnk
  split_ifs <;> norm_num

/-- Two distinct positions of a finite sum of non-negative terms. -/
theorem sum_ge_two {f : ℕ → ℚ} (hf : ∀ j, 0 ≤ f j) {a b : ℕ} (ha : a < 5) (hb : b < 5)
    (hab : a ≠ b) : f a + f b ≤ ∑ j ∈ range 5, f j := by
  have hsub : ({a, b} : Finset ℕ) ⊆ range 5 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [ha, hb]
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
  rwa [Finset.sum_pair hab] at this

theorem nz_fdart_zero (H : HK.HKData G) (d : G.Dart) (a : ℕ) :
    nz H (H.ρ.fdart d a) 0 = nz H d a := by
  rw [nz_fdart, Nat.add_zero]

theorem dir_fdart_five (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (j : ℕ) : dir H (H.ρ.fdart d₀ j) = dir5 H (H.ρ.fdart d₀ j) := by
  unfold dir
  rw [H.ρ.face_fdart, h5, if_neg (by norm_num), if_pos rfl]

/-- Rule 9 at a `5`-face: two neighbours of length `≥ 7` at the positions `a ≠ b` (in `[0,5)`)
give the amount `1/3` across the edge at `a`. -/
theorem dir_R9 (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (hno3 : ∀ k, nz H d₀ k ≠ 3) (a b : ℕ) (ha : a < 5) (hb : b < 5) (hab : a ≠ b)
    (hsa : 7 ≤ nz H d₀ a) (hsb : 7 ≤ nz H d₀ b) :
    dir H (H.ρ.fdart d₀ a) = 1 / 3 := by
  rw [dir_fdart_five H d₀ h5 a]
  have key : ∀ k, nz H (H.ρ.fdart d₀ a) k = nz H d₀ ((a + k) % 5) := fun k => by
    rw [nz_fdart, nz_mod H d₀ h5 (a + k)]
  have hq : (a + (b + 5 - a) % 5) % 5 = b := by omega
  have hq5 : (b + 5 - a) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hq0 : 0 < (b + 5 - a) % 5 := by omega
  have c1 : ∀ k < 5, nz H (H.ρ.fdart d₀ a) k ≠ 3 := fun k _ => by
    rw [key]
    exact hno3 _
  have hz : nz H (H.ρ.fdart d₀ a) 0 = nz H d₀ a := nz_fdart_zero H d₀ a
  have c2 : ∃ p q, p < q ∧ q < 5 ∧ 7 ≤ nz H (H.ρ.fdart d₀ a) p ∧
      7 ≤ nz H (H.ρ.fdart d₀ a) q :=
    ⟨0, (b + 5 - a) % 5, hq0, hq5, by rw [hz]; exact hsa, by rw [key, hq]; exact hsb⟩
  have c3 : 7 ≤ nz H (H.ρ.fdart d₀ a) 0 := by
    rw [hz]
    exact hsa
  unfold dir5
  rw [if_pos ⟨c1, c2, c3⟩]

/-- Rule 10 at a `5`-face whose only neighbour of length `≥ 7` is at the position `a`. -/
theorem dir_R10 (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (hno3 : ∀ k, nz H d₀ k ≠ 3) (hge6 : ∀ k, 6 ≤ nz H d₀ k) (a : ℕ) (ha : a < 5)
    (hone : ∀ p, p < 5 → p ≠ a → nz H d₀ p < 7) (hsa : 10 ≤ nz H d₀ a) :
    dir H (H.ρ.fdart d₀ a) = 2 / 3 := by
  rw [dir_fdart_five H d₀ h5 a]
  have key : ∀ k, nz H (H.ρ.fdart d₀ a) k = nz H d₀ ((a + k) % 5) := fun k => by
    rw [nz_fdart, nz_mod H d₀ h5 (a + k)]
  have hz : nz H (H.ρ.fdart d₀ a) 0 = nz H d₀ a := nz_fdart_zero H d₀ a
  have hR9 : ¬ ((∀ k < 5, nz H (H.ρ.fdart d₀ a) k ≠ 3) ∧
      (∃ p q, p < q ∧ q < 5 ∧ 7 ≤ nz H (H.ρ.fdart d₀ a) p ∧ 7 ≤ nz H (H.ρ.fdart d₀ a) q) ∧
      7 ≤ nz H (H.ρ.fdart d₀ a) 0) := by
    rintro ⟨-, ⟨p, q, hpq, hq5, hp, hq⟩, -⟩
    rw [key] at hp hq
    by_cases hpa : (a + p) % 5 = a
    · have hqa : (a + q) % 5 ≠ a := by omega
      have := hone ((a + q) % 5) (Nat.mod_lt _ (by norm_num)) hqa
      omega
    · have := hone ((a + p) % 5) (Nat.mod_lt _ (by norm_num)) hpa
      omega
  have hk : ∀ k, 1 ≤ k → k ≤ 4 → nz H (H.ρ.fdart d₀ a) k = 6 := fun k h1 h4 => by
    rw [key]
    have hne : (a + k) % 5 ≠ a := by omega
    have h1' := hone ((a + k) % 5) (Nat.mod_lt _ (by norm_num)) hne
    have h2' := hge6 ((a + k) % 5)
    omega
  have hR10 : (∀ k < 5, nz H (H.ρ.fdart d₀ a) k ≠ 3) ∧ 10 ≤ nz H (H.ρ.fdart d₀ a) 0 ∧
      nz H (H.ρ.fdart d₀ a) 1 = 6 ∧ nz H (H.ρ.fdart d₀ a) 2 = 6 ∧
      nz H (H.ρ.fdart d₀ a) 3 = 6 ∧ nz H (H.ρ.fdart d₀ a) 4 = 6 :=
    ⟨fun k _ => by rw [key]; exact hno3 _, by rw [hz]; exact hsa,
      hk 1 le_rfl (by norm_num), hk 2 (by norm_num) (by norm_num),
      hk 3 (by norm_num) (by norm_num), hk 4 (by norm_num) le_rfl⟩
  unfold dir5
  rw [if_neg hR9, if_pos hR10]

/-- The receiver of the link through the spoke at `D`'s vertex `0` is the face of `item215`. -/
theorem recv_identity (H : HK.HKData G) (D : G.Dart) :
    H.ρ.face ((H.ρ.fdart (Erdos64.Planar.HK.S2.Setup5.ed H D 0) 2).symm) =
      H.ρ.face (H.ρ.rot (H.ρ.rot ((H.ρ.spoke D 0).symm))) := by
  have h2 : H.ρ.fdart (Erdos64.Planar.HK.S2.Setup5.ed H D 0) 2 = H.ρ.rot ((H.ρ.rot D).symm) := by
    unfold Erdos64.Planar.HK.S2.Setup5.ed
    simp only [fdart_two', fdart_one', H.ρ.fdart_zero, RotationSystem.facePerm_apply,
      Dart.symm_symm]
  have h3 : H.ρ.spoke D 0 = H.ρ.rot D := by
    unfold RotationSystem.spoke
    rw [H.ρ.fdart_zero]
  rw [h2, h3, ← H.ρ.face_rot]

/-- A face adjacent to `face d₀` and distinct from it is one of the neighbours of `d₀`. -/
theorem adj_nbr (H : HK.HKData G) (d₀ : G.Dart) (g : H.ρ.Face)
    (hadj : H.FaceAdj (H.ρ.face d₀) g) (hne : H.ρ.face d₀ ≠ g) :
    ∃ k, k < H.ρ.faceLen (H.ρ.face d₀) ∧ g = H.ρ.nbr d₀ k := by
  obtain ⟨e, he1, he2⟩ := hadj
  obtain ⟨k, hk, hke⟩ := (H.ρ.mem_faceEdges_iff_exists d₀ e).1 he1
  refine ⟨k, hk, ?_⟩
  rw [← hke] at he2
  rcases (H.ρ.mem_faceEdges_iff (H.ρ.fdart d₀ k) g).1 he2 with h | h
  · exact absurd (by rw [h, H.ρ.face_fdart]) hne
  · exact h

/-- Rule 11 at the spoke of a `5`-face whose neighbours all have length `6`, when the receiver of the
link has length at least `10`: the link carries `1/6`. -/
theorem lnk_R11 (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5) (j : ℕ)
    (hall : ∀ k, k ≤ 4 → nz H (H.ρ.fdart d₀ j) k = 6)
    (hrecv : 10 ≤ H.ρ.faceLen (H.ρ.face ((H.ρ.fdart (Erdos64.Planar.HK.S2.Setup5.ed H (H.ρ.fdart d₀ j) 0)
      2).symm))) :
    lnk H (H.ρ.spoke d₀ j) = 1 / 6 := by
  have hrr : H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j)) = H.ρ.fdart d₀ j := rot_rot_spoke H d₀ j
  have hsize5 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j)))) = 5 := by
    rw [hrr, H.ρ.face_fdart, h5]
  have hspk : H.ρ.spoke (H.ρ.fdart d₀ j) 0 = H.ρ.spoke d₀ j := by
    unfold RotationSystem.spoke
    rw [H.ρ.fdart_zero]
  have hid := recv_identity H (H.ρ.fdart d₀ j)
  rw [hspk] at hid
  have hrecv' : 10 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm)))) := by
    rw [← hid]
    exact hrecv
  have hsemi : Semi H (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j))))
      (H.ρ.face (H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm)))) := by
    refine ⟨?_, ?_⟩
    · intro h
      have h' := congrArg (fun F => H.ρ.faceLen F) h
      rw [hsize5] at h'
      omega
    · intro hadj
      rw [hrr] at hadj
      have hne : H.ρ.face (H.ρ.fdart d₀ j) ≠ H.ρ.face (H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm))) := by
        intro h
        have h' := congrArg (fun F => H.ρ.faceLen F) h
        rw [H.ρ.face_fdart, h5] at h'
        omega
      obtain ⟨k, hk5, hkeq⟩ := adj_nbr H (H.ρ.fdart d₀ j) _ hadj hne
      rw [H.ρ.face_fdart, h5] at hk5
      rw [hkeq] at hrecv'
      have h6 : nz H (H.ρ.fdart d₀ j) k = 6 := hall k (by omega)
      unfold nz at h6
      omega
  unfold lnk
  rw [if_pos hsemi, if_neg (by rw [hsize5]; norm_num), if_neg (by rw [hsize5]; norm_num),
    if_pos ⟨hsize5, by rw [hrr]; intro k hk; exact hall k (by omega), hrecv'⟩]
  norm_num

/-- [HK] Lemma 5.2 for a `5`-face with no neighbour of length `3` (case 1 of the blueprint §3.6):
the modified charge of the face is at most `0`. -/
theorem chStar_five_case1 (H : HK.HKData G) (d₀ : G.Dart)
    (hP : Erdos64.Planar.HK.S2.Setup5.Pent H d₀) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have h5 : H.ρ.faceLen (H.ρ.face d₀) = 5 := hP.len5
  have hno3 : ∀ k, nz H d₀ k ≠ 3 := fun k => hP.no3 k
  have hge6 : ∀ k, 6 ≤ nz H d₀ k := fun k => Erdos64.Planar.HK.S2.Setup5.six_le_nbr hP k
  have hterm : ∀ j ∈ range 5, ownAmt H (H.ρ.fdart d₀ j) + dir H (H.ρ.fdart d₀ j).symm +
      lnk H (H.ρ.spoke d₀ j).symm = 1 / 3 := by
    intro j _
    have hd : dir H (H.ρ.fdart d₀ j).symm = 0 := by
      apply dir_recv
      rw [Dart.symm_symm, H.ρ.face_fdart, h5]
      norm_num
    have hl : lnk H (H.ρ.spoke d₀ j).symm = 0 := by
      apply lnk_recv
      rw [Dart.symm_symm, rot_rot_spoke, H.ρ.face_fdart, h5]
      norm_num
    rw [ownAmt_fdart_five H d₀ h5 j, hd, hl, add_zero, add_zero]
    exact ownVal_five_no3 _ _ (hno3 j) (hno3 (j + 4)) _
  have hsum : ∑ j ∈ range 5, (ownAmt H (H.ρ.fdart d₀ j) + dir H (H.ρ.fdart d₀ j).symm +
      lnk H (H.ρ.spoke d₀ j).symm) = 5 / 3 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
    norm_num
  have hf : ∀ j, 0 ≤ dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j) := fun j =>
    add_nonneg (dir_nonneg H _) (lnk_nonneg H _)
  have hS : 2 / 3 ≤ ∑ j ∈ range 5, (dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j)) := by
    by_cases h2 : ∃ a b, a < 5 ∧ b < 5 ∧ a ≠ b ∧ 7 ≤ nz H d₀ a ∧ 7 ≤ nz H d₀ b
    · -- two neighbours of length at least 7: Rule 9 at both positions
      obtain ⟨a, b, ha, hb, hab, hsa, hsb⟩ := h2
      have h1a := dir_R9 H d₀ h5 hno3 a b ha hb hab hsa hsb
      have h1b := dir_R9 H d₀ h5 hno3 b a hb ha hab.symm hsb hsa
      have hfa : (1 : ℚ) / 3 ≤ dir H (H.ρ.fdart d₀ a) + lnk H (H.ρ.spoke d₀ a) := by
        have := lnk_nonneg H (H.ρ.spoke d₀ a)
        rw [h1a]
        linarith
      have hfb : (1 : ℚ) / 3 ≤ dir H (H.ρ.fdart d₀ b) + lnk H (H.ρ.spoke d₀ b) := by
        have := lnk_nonneg H (H.ρ.spoke d₀ b)
        rw [h1b]
        linarith
      have hp := sum_ge_two (f := fun j => dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j))
        hf ha hb hab
      linarith
    · by_cases h1 : ∃ a, a < 5 ∧ 7 ≤ nz H d₀ a
      · -- exactly one neighbour of length at least 7 (Rule 10, with Lemma 2.14)
        obtain ⟨a, ha, hsa⟩ := h1
        have hone : ∀ p, p < 5 → p ≠ a → nz H d₀ p < 7 := fun p hp hpa => by
          by_contra hc
          push_neg at hc
          exact h2 ⟨a, p, ha, hp, fun h => hpa h.symm, hsa, hc⟩
        have hL : ∀ k, 1 ≤ k → k ≤ 4 →
            H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart d₀ a) k) = 6 := fun k hk1 hk4 => by
          show nz H (H.ρ.fdart d₀ a) k = 6
          rw [nz_fdart, nz_mod H d₀ h5 (a + k)]
          have hne : (a + k) % 5 ≠ a := by omega
          have h1' := hone ((a + k) % 5) (Nat.mod_lt _ (by norm_num)) hne
          have h2' := hge6 ((a + k) % 5)
          omega
        have h10' := Erdos64.Planar.HK.S2.Geom214.item214
          (Erdos64.Planar.HK.S2.Setup5.pent_fdart hP a) hL
        have h10 : 10 ≤ nz H d₀ a := by
          have h' : nz H (H.ρ.fdart d₀ a) 0 = 6 ∨ 10 ≤ nz H (H.ρ.fdart d₀ a) 0 := h10'
          rw [nz_fdart_zero] at h'
          omega
        have hR10 := dir_R10 H d₀ h5 hno3 hge6 a ha hone h10
        have hfa : (2 : ℚ) / 3 ≤ dir H (H.ρ.fdart d₀ a) + lnk H (H.ρ.spoke d₀ a) := by
          have := lnk_nonneg H (H.ρ.spoke d₀ a)
          rw [hR10]
          linarith
        have hle := Finset.single_le_sum (f := fun j => dir H (H.ρ.fdart d₀ j) +
          lnk H (H.ρ.spoke d₀ j)) (fun j _ => hf j) (Finset.mem_range.2 ha)
        linarith
      · -- no neighbour of length at least 7: all six, Rule 11 on every spoke
        push_neg at h1
        have hall0 : ∀ p, p < 5 → nz H d₀ p = 6 := fun p hp => by
          have := h1 p hp
          have := hge6 p
          omega
        have hl : ∀ j ∈ range 5, lnk H (H.ρ.spoke d₀ j) = 1 / 6 := by
          intro j hj
          apply lnk_R11 H d₀ h5 j
          · intro k _
            rw [nz_fdart, nz_mod H d₀ h5 (j + k)]
            exact hall0 _ (Nat.mod_lt _ (by norm_num))
          · apply Erdos64.Planar.HK.S2.Geom215.item215
              (Erdos64.Planar.HK.S2.Setup5.pent_fdart hP j)
            intro k _
            show nz H (H.ρ.fdart d₀ j) k = 6
            rw [nz_fdart, nz_mod H d₀ h5 (j + k)]
            exact hall0 _ (Nat.mod_lt _ (by norm_num))
        have hSL : ∑ j ∈ range 5, lnk H (H.ρ.spoke d₀ j) = 5 / 6 := by
          rw [Finset.sum_congr rfl hl, Finset.sum_const, Finset.card_range]
          norm_num
        have hle : ∑ j ∈ range 5, lnk H (H.ρ.spoke d₀ j) ≤
            ∑ j ∈ range 5, (dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j)) :=
          Finset.sum_le_sum (fun j _ => by linarith [dir_nonneg H (H.ρ.fdart d₀ j)])
        linarith
  rw [chStar_face, h5, hsum]
  norm_num
  linarith [hS]

end Erdos64.Planar.HK.S5

end
