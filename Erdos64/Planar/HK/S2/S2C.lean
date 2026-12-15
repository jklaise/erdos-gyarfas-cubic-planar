/-
Erdős Problem 64 for cubic planar graphs: the labelled configuration of [HK] S2.2C for the graph S′
(the 18 vertices x 1..5, y 1..5, p^j_k for j = 1..4, as used by 2.14). Track H2b3; blueprint
`BLUEPRINT_HK_S2_2026-11-29.md`, S2.2C. The graph S (20 labels, used by 2.15) is not done here.
-/
module

public import Erdos64.Planar.HK.S2.Item213
public import Erdos64.Planar.HK.S2.Item214
public import Erdos64.Planar.HK.S2.Item215

/-!
# Labels of S′ (S2.2C, for 2.14)

Indices are 0-based: the face `f` is index `0`, and the neighbour `nbr d₀ k` (`k < 5`) is index `k + 1`.
A label `c` has the vertex `W c` at its occurrence `occ c = (m, p)` (face index `m`, position `p`).
Labels: `x i ↦ i`, `y i ↦ 5 + i`, `p^j_k ↦ 10 + 2 j + k`. The walk of `nbr d₀ k` is
`x (k+1), x k, y k, p^k_0, p^k_1, y (k+1)` at positions `0, …, 5`.

Results: `W_injective_Sp` (the labels `< 20`, other than `10, 11`, have distinct vertices) and
`edgesSp_adj` (every edge of `Tables.edgesSp` is an edge of `G` between the vertices `W`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2.S2C

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S2 Erdos64.Planar.HK.S2.Setup5

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Defs

variable (H : HK.HKData G) (d₀ : G.Dart)

/-- The vertex at position `p` of the face of index `m` (`0` is `f`, `k + 1` is `nbr d₀ k`). -/
def Vt : ℕ → ℕ → V
  | 0, p => H.ρ.fvert d₀ p
  | k + 1, p => H.ρ.fvert (ed H d₀ k) p

/-- The vertices of the face of index `m`. -/
noncomputable def FV : ℕ → Finset V
  | 0 => H.ρ.faceVerts (H.ρ.face d₀)
  | k + 1 => H.ρ.faceVerts (H.ρ.nbr d₀ k)

/-- The label at position `p` of the face of index `m`. -/
def lab : ℕ → ℕ → ℕ
  | 0, p => p
  | k + 1, p =>
    if p = 0 then (k + 1) % 5 else if p = 1 then k % 5 else if p = 2 then 5 + k % 5
    else if p = 3 then 10 + 2 * k else if p = 4 then 11 + 2 * k else 5 + (k + 1) % 5

/-- The occurrence `(m, p)` of a label. -/
def occ (c : ℕ) : ℕ × ℕ :=
  if c < 5 then (0, c) else if c = 5 then (5, 5) else if c < 10 then (c - 4, 2)
  else ((c - 10) / 2 + 1, 3 + (c - 10) % 2)

/-- The length of the face of index `m`. -/
def lenOf : ℕ → ℕ
  | 0 => 5
  | _ + 1 => 6

/-- The labelled vertex `W c`: the vertex at the occurrence of `c`. -/
def W (c : ℕ) : V := Vt H d₀ (occ c).1 (occ c).2

end Defs

/-! ### Decidable facts about the labels -/

theorem occ_lab : ∀ c < 20, lab (occ c).1 (occ c).2 = c := by decide

theorem occ_valid : ∀ c < 20, (occ c).2 < lenOf (occ c).1 := by decide

theorem occ_face : ∀ c < 20, c ≠ 10 → c ≠ 11 →
    (occ c).1 = 0 ∨ (2 ≤ (occ c).1 ∧ (occ c).1 ≤ 5) := by decide

theorem occ_small {c : ℕ} (hc : c < 5) : occ c = (0, c) := by simp [occ, hc]

theorem occ_five : occ 5 = (5, 5) := by decide

theorem occ_y {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : occ (5 + k) = (k + 1, 2) := by
  unfold occ
  rw [if_neg (show ¬ (5 + k < 5) by omega), if_neg (show ¬ (5 + k = 5) by omega),
    if_pos (show 5 + k < 10 by omega)]
  refine Prod.ext ?_ rfl
  show 5 + k - 4 = k + 1
  omega

theorem occ_pos {k : ℕ} (hk : k ≤ 4) : occ (10 + 2 * k) = (k + 1, 3) := by
  unfold occ
  rw [if_neg (show ¬ (10 + 2 * k < 5) by omega), if_neg (show ¬ (10 + 2 * k = 5) by omega),
    if_neg (show ¬ (10 + 2 * k < 10) by omega)]
  refine Prod.ext ?_ ?_
  · show (10 + 2 * k - 10) / 2 + 1 = k + 1
    omega
  · show 3 + (10 + 2 * k - 10) % 2 = 3
    omega

theorem occ_pos' {k : ℕ} (hk : k ≤ 4) : occ (11 + 2 * k) = (k + 1, 4) := by
  unfold occ
  rw [if_neg (show ¬ (11 + 2 * k < 5) by omega), if_neg (show ¬ (11 + 2 * k = 5) by omega),
    if_neg (show ¬ (11 + 2 * k < 10) by omega)]
  refine Prod.ext ?_ ?_
  · show (11 + 2 * k - 10) / 2 + 1 = k + 1
    omega
  · show 3 + (11 + 2 * k - 10) % 2 = 4
    omega

/-! ### Mod 5 for the faces and the spokes -/

theorem nbr_add_five {H : HK.HKData G} {d₀ : G.Dart} (hP : Pent H d₀) (k : ℕ) :
    H.ρ.nbr d₀ (k + 5) = H.ρ.nbr d₀ k := by
  unfold RotationSystem.nbr
  rw [fdart_add_five hP k]

theorem nbr_mod {H : HK.HKData G} {d₀ : G.Dart} (hP : Pent H d₀) (m : ℕ) :
    H.ρ.nbr d₀ m = H.ρ.nbr d₀ (m % 5) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 5 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have e : H.ρ.nbr d₀ m = H.ρ.nbr d₀ (m - 5) := by
        have h5 := nbr_add_five hP (m - 5)
        rwa [show m - 5 + 5 = m by omega] at h5
      rw [e, ih (m - 5) (by omega)]
      congr 1
      omega

theorem yv_mod {H : HK.HKData G} {d₀ : G.Dart} (hP : Pent H d₀) (m : ℕ) :
    yv H d₀ m = yv H d₀ (m % 5) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 5 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have e : yv H d₀ m = yv H d₀ (m - 5) := by
        have h5 := yv_add_five hP (m - 5)
        rwa [show m - 5 + 5 = m by omega] at h5
      rw [e, ih (m - 5) (by omega)]
      congr 1
      omega

section Lemmas

variable {H : HK.HKData G} {d₀ : G.Dart}

/-! ### Consistency: every position is the labelled vertex -/

theorem Vt_eq_W (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m p : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ m ≤ 5)) (hp : p < lenOf m) :
    Vt H d₀ m p = W H d₀ (lab m p) := by
  rcases hm with rfl | ⟨hm2, hm5⟩
  · have hp5 : p < 5 := by simpa [lenOf] using hp
    have hl : lab 0 p = p := rfl
    rw [hl, W, occ_small hp5] <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hk4 : k ≤ 4 := by omega
    have hlen := hL k hk1 hk4
    have hp6 : p < 6 := by simpa [lenOf] using hp
    interval_cases p
    · have h1 : lab (k + 1) 0 = (k + 1) % 5 := by simp [lab]
      rw [h1, W, occ_small (Nat.mod_lt (k + 1) (by norm_num))]
      show H.ρ.fvert (ed H d₀ k) 0 = H.ρ.fvert d₀ ((k + 1) % 5)
      rw [fvert_ed_zero, fvert_mod hP (k + 1)]
    · have h1 : lab (k + 1) 1 = k := by simp [lab] <;> omega
      rw [h1, W, occ_small (show k < 5 by omega)]
      show H.ρ.fvert (ed H d₀ k) 1 = H.ρ.fvert d₀ k
      exact fvert_ed_one k
    · have h1 : lab (k + 1) 2 = 5 + k := by simp [lab] <;> omega
      rw [h1, W, occ_y hk1 hk4] <;> rfl
    · have h1 : lab (k + 1) 3 = 10 + 2 * k := by simp [lab]
      rw [h1, W, occ_pos hk4] <;> rfl
    · have h1 : lab (k + 1) 4 = 11 + 2 * k := by simp [lab]
      rw [h1, W, occ_pos' hk4] <;> rfl
    · rcases (show k = 4 ∨ k < 4 by omega) with rfl | hk4'
      · have h1 : lab (4 + 1) 5 = 5 := by simp [lab]
        rw [h1, W, occ_five] <;> rfl
      · have h1 : lab (k + 1) 5 = 5 + (k + 1) := by simp [lab] <;> omega
        rw [h1, W, occ_y (show 1 ≤ k + 1 by omega) (show k + 1 ≤ 4 by omega)]
        show H.ρ.fvert (ed H d₀ k) 5 = H.ρ.fvert (ed H d₀ (k + 1)) 2
        rw [fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ k)) = 5 + 1 from hlen),
          fvert_ed_two]

/-- The vertices of a face are the labelled vertices of the positions. -/
theorem Vt_mem (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m p : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ m ≤ 5)) (hp : p < lenOf m) :
    Vt H d₀ m p ∈ FV H d₀ m := by
  rcases hm with rfl | ⟨hm2, hm5⟩
  · have hp5 : p < 5 := by simpa [lenOf] using hp
    exact mem_F hP hp5
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ k)) = 6 := hL k (by omega) (by omega)
    have hp6 : p < H.ρ.faceLen (H.ρ.face (ed H d₀ k)) := by
      rw [hlen]
      simpa [lenOf] using hp
    exact (H.ρ.mem_faceVerts_iff_exists (ed H d₀ k) _).2 ⟨p, hp6, rfl⟩

/-- Two positions of one face with equal vertices are equal. -/
theorem same_face (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m p q : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ m ≤ 5)) (hp : p < lenOf m) (hq : q < lenOf m)
    (e : Vt H d₀ m p = Vt H d₀ m q) : p = q := by
  rcases hm with rfl | ⟨hm2, hm5⟩
  · have hp5 : p < 5 := by simpa [lenOf] using hp
    have hq5 : q < 5 := by simpa [lenOf] using hq
    exact fvert_inj hP hp5 hq5 e
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ k)) = 6 := hL k (by omega) (by omega)
    have hp6 : p < H.ρ.faceLen (H.ρ.face (ed H d₀ k)) := by
      rw [hlen]
      simpa [lenOf] using hp
    have hq6 : q < H.ρ.faceLen (H.ρ.face (ed H d₀ k)) := by
      rw [hlen]
      simpa [lenOf] using hq
    exact H.ρ.fvert_injOn (ed H d₀ k) (H.faceCycle _) hp6 hq6 e

/-! ### Pair lemmas: a common vertex of two faces of `f` and its neighbours -/

theorem pair_F_nbr (hP : Pent H d₀) {k : ℕ} (hk : k < 5) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face d₀)) (hw' : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ k)) :
    ∃ p q, p < lenOf 0 ∧ q < lenOf (k + 1) ∧ lab 0 p = lab (k + 1) q ∧
      Vt H d₀ 0 p = w ∧ Vt H d₀ (k + 1) q = w := by
  rcases inter_F_nbr hP k hw hw' with e | e
  · refine ⟨k, 1, by simp [lenOf]; omega, by simp [lenOf], ?_, e.symm, ?_⟩
    · have h1 : lab (k + 1) 1 = k := by simp [lab] <;> omega
      rw [h1] <;> rfl
    · show H.ρ.fvert (ed H d₀ k) 1 = w
      rw [fvert_ed_one]
      exact e.symm
  · refine ⟨(k + 1) % 5, 0, Nat.mod_lt _ (by norm_num), by simp [lenOf], ?_, ?_, ?_⟩
    · have h1 : lab (k + 1) 0 = (k + 1) % 5 := by simp [lab]
      rw [h1] <;> rfl
    · show H.ρ.fvert d₀ ((k + 1) % 5) = w
      rw [← fvert_mod hP (k + 1)]
      exact e.symm
    · show H.ρ.fvert (ed H d₀ k) 0 = w
      rw [fvert_ed_zero]
      exact e.symm

theorem pair_nbr (hP : Pent H d₀) {i : ℕ} (hi : i < 5) (hA : H.ρ.faceLen (H.ρ.nbr d₀ i) = 6)
    (hB : H.ρ.faceLen (H.ρ.nbr d₀ ((i + 1) % 5)) = 6) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ i))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ ((i + 1) % 5))) :
    ∃ p q, p < lenOf (i + 1) ∧ q < lenOf ((i + 1) % 5 + 1) ∧
      lab (i + 1) p = lab ((i + 1) % 5 + 1) q ∧ Vt H d₀ (i + 1) p = w ∧
      Vt H d₀ ((i + 1) % 5 + 1) q = w := by
  have hw'' : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ (i + 1)) := by
    rw [nbr_mod hP (i + 1)]
    exact hw'
  rcases inter_nbr_succ i (Or.inl (normal_nbr hA)) hw hw'' with e | e
  · refine ⟨0, 1, by simp [lenOf], by simp [lenOf], ?_, ?_, ?_⟩
    · have h1 : lab (i + 1) 0 = (i + 1) % 5 := by simp [lab]
      have h2 : lab ((i + 1) % 5 + 1) 1 = (i + 1) % 5 := by simp [lab] <;> omega
      rw [h1, h2]
    · show H.ρ.fvert (ed H d₀ i) 0 = w
      rw [fvert_ed_zero]
      exact e.symm
    · show H.ρ.fvert (ed H d₀ ((i + 1) % 5)) 1 = w
      rw [fvert_ed_one, ← fvert_mod hP (i + 1)]
      exact e.symm
  · refine ⟨5, 2, by simp [lenOf], by simp [lenOf], ?_, ?_, ?_⟩
    · have h1 : lab (i + 1) 5 = 5 + (i + 1) % 5 := by simp [lab]
      have h2 : lab ((i + 1) % 5 + 1) 2 = 5 + (i + 1) % 5 := by simp [lab] <;> omega
      rw [h1, h2]
    · show H.ρ.fvert (ed H d₀ i) 5 = w
      rw [fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ i)) = 5 + 1 from hA)]
      exact e.symm
    · show H.ρ.fvert (ed H d₀ ((i + 1) % 5)) 2 = w
      rw [fvert_ed_two, ← yv_mod hP (i + 1)]
      exact e.symm

/-- Two non-consecutive neighbours of `f` are disjoint (2.13). -/
theorem disj_nbr (hP : Pent H d₀) {i j : ℕ} (hi : i < 5) (hij : j = (i + 2) % 5)
    (hA : H.ρ.faceLen (H.ρ.nbr d₀ i) = 6) (hB : H.ρ.faceLen (H.ρ.nbr d₀ j) = 6) :
    Disjoint (H.ρ.faceVerts (H.ρ.nbr d₀ i)) (H.ρ.faceVerts (H.ρ.nbr d₀ j)) := by
  have h := item213 hP i hA (by rw [nbr_mod hP (i + 2), ← hij]; exact hB)
  rwa [nbr_mod hP (i + 2), ← hij] at h

end Lemmas

section Adjacency

variable {H : HK.HKData G} {d₀ : G.Dart}

theorem W_small {i : ℕ} (hi : i < 5) : W H d₀ i = H.ρ.fvert d₀ i := by
  rw [W, occ_small hi] <;> rfl

theorem W_y (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {i : ℕ} (hi : i < 5) : W H d₀ (5 + i) = yv H d₀ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [show (5 : ℕ) + 0 = 5 from rfl, W, occ_five]
    show H.ρ.fvert (ed H d₀ 4) 5 = yv H d₀ 0
    rw [fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ 4)) = 5 + 1 from
      hL 4 (by norm_num) (by norm_num))]
    exact yv_add_five hP 0
  · rw [W, occ_y hi0 (by omega)]
    exact fvert_ed_two i

theorem W_p0 {j : ℕ} (hj : j ≤ 4) : W H d₀ (10 + 2 * j) = H.ρ.fvert (ed H d₀ j) 3 := by
  rw [W, occ_pos hj] <;> rfl

theorem W_p1 {j : ℕ} (hj : j ≤ 4) : W H d₀ (11 + 2 * j) = H.ρ.fvert (ed H d₀ j) 4 := by
  rw [W, occ_pos' hj] <;> rfl

theorem adj_F (hP : Pent H d₀) {i : ℕ} (hi : i < 5) :
    G.Adj (W H d₀ i) (W H d₀ ((i + 1) % 5)) := by
  rw [W_small hi, W_small (i := (i + 1) % 5) (Nat.mod_lt (i + 1) (by norm_num)),
    ← fvert_mod hP (i + 1)]
  exact H.ρ.adj_fvert_succ d₀ i

theorem adj_S (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {i : ℕ} (hi : i < 5) : G.Adj (W H d₀ i) (W H d₀ (5 + i)) := by
  rw [W_small hi, W_y hP hL hi]
  exact adj_spoke i

theorem adj_p0 (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    G.Adj (W H d₀ (5 + j)) (W H d₀ (10 + 2 * j)) := by
  rw [W_y hP hL (show j < 5 by omega), W_p0 hj4]
  have h := H.ρ.adj_fvert_succ (ed H d₀ j) 2
  rw [fvert_ed_two] at h
  exact h

theorem adj_p1 {j : ℕ} (hj4 : j ≤ 4) :
    G.Adj (W H d₀ (10 + 2 * j)) (W H d₀ (11 + 2 * j)) := by
  rw [W_p0 hj4, W_p1 hj4]
  exact H.ρ.adj_fvert_succ (ed H d₀ j) 3

theorem adj_p2 (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    G.Adj (W H d₀ (11 + 2 * j)) (W H d₀ (5 + (j + 1) % 5)) := by
  rw [W_p1 hj4, W_y hP hL (i := (j + 1) % 5) (Nat.mod_lt (j + 1) (by norm_num))]
  have e5 : H.ρ.fvert (ed H d₀ j) 5 = yv H d₀ (j + 1) :=
    fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ j)) = 5 + 1 from hL j hj1 hj4)
  rw [← yv_mod hP (j + 1), ← e5]
  exact H.ρ.adj_fvert_succ (ed H d₀ j) 4

end Adjacency

section Injective

variable {H : HK.HKData G} {d₀ : G.Dart}

/-- Two faces of `f` and its neighbours `1..4` (and `f`) share a label at a position of each, for
every common vertex (2.13, 2.2A(d), 2.2B(f)). -/
theorem pair_Sp (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m m' : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ m ≤ 5)) (hm' : m' = 0 ∨ (2 ≤ m' ∧ m' ≤ 5))
    (hne : m ≠ m') {w : V} (hw : w ∈ FV H d₀ m) (hw' : w ∈ FV H d₀ m') :
    ∃ p q, p < lenOf m ∧ q < lenOf m' ∧ lab m p = lab m' q ∧
      Vt H d₀ m p = w ∧ Vt H d₀ m' q = w := by
  rcases hm with rfl | ⟨hm2, hm5⟩ <;> rcases hm' with rfl | ⟨hm2', hm5'⟩
  · exact absurd rfl hne
  · obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
    obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := pair_F_nbr hP (k := k) (by omega) hw hw'
    exact ⟨p, q, h1, h2, h3, h4, h5⟩
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := pair_F_nbr hP (k := i) (by omega) hw' hw
    exact ⟨q, p, h2, h1, h3.symm, h5, h4⟩
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m' = j + 1 := ⟨m' - 1, by omega⟩
    have hA : H.ρ.faceLen (H.ρ.nbr d₀ i) = 6 := hL i (by omega) (by omega)
    have hB : H.ρ.faceLen (H.ρ.nbr d₀ j) = 6 := hL j (by omega) (by omega)
    by_cases hc : j = (i + 1) % 5
    · subst hc
      exact pair_nbr hP (i := i) (by omega) hA (hL _ (by omega) (by omega)) hw hw'
    · by_cases hc' : i = (j + 1) % 5
      · subst hc'
        obtain ⟨p, q, h1, h2, h3, h4, h5⟩ :=
          pair_nbr hP (i := j) (by omega) hB (hL _ (by omega) (by omega)) hw' hw
        exact ⟨q, p, h2, h1, h3.symm, h5, h4⟩
      · exfalso
        rcases (show j = (i + 2) % 5 ∨ i = (j + 2) % 5 by omega) with h1 | h1
        · exact Finset.disjoint_left.1 (disj_nbr hP (by omega) h1 hA hB) hw hw'
        · exact Finset.disjoint_left.1 (disj_nbr hP (by omega) h1 hB hA) hw' hw

theorem same_inj (hP : Pent H d₀) (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {a b : ℕ} (ha : a < 20) (ha10 : a ≠ 10) (ha11 : a ≠ 11)
    (hb : b < 20) (hb10 : b ≠ 10) (hb11 : b ≠ 11) (h : W H d₀ a = W H d₀ b) : a = b := by
  have hfa := occ_face a ha ha10 ha11
  have hfb := occ_face b hb hb10 hb11
  have hva := occ_valid a ha
  have hvb := occ_valid b hb
  have hla := occ_lab a ha
  have hlb := occ_lab b hb
  unfold W at h
  by_cases hmm : (occ a).1 = (occ b).1
  · have hva' : (occ a).2 < lenOf (occ b).1 := by
      rw [← hmm]
      exact hva
    rw [hmm] at h
    have hp := same_face hP hL hfb hva' hvb h
    calc a = lab (occ a).1 (occ a).2 := hla.symm
      _ = lab (occ b).1 (occ b).2 := by rw [hmm, hp]
      _ = b := hlb
  · have hw : Vt H d₀ (occ a).1 (occ a).2 ∈ FV H d₀ (occ a).1 := Vt_mem hP hL hfa hva
    have hw' : Vt H d₀ (occ a).1 (occ a).2 ∈ FV H d₀ (occ b).1 := by
      rw [h]
      exact Vt_mem hP hL hfb hvb
    obtain ⟨r, s, hr, hs, hlab, hr', hs'⟩ := pair_Sp hP hL hfa hfb hmm hw hw'
    have e1 := same_face hP hL hfa hr hva hr'
    have e2 := same_face hP hL hfb hs hvb (hs'.trans h)
    calc a = lab (occ a).1 (occ a).2 := hla.symm
      _ = lab (occ a).1 r := by rw [e1]
      _ = lab (occ b).1 s := hlab
      _ = lab (occ b).1 (occ b).2 := by rw [e2]
      _ = b := hlb

/-- **S2.2C (S′).** The labelled vertices `W c`, for the labels `c < 20` other than `10, 11`, are
pairwise distinct. -/
theorem W_injective_Sp (hP : Pent H d₀)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {a b : ℕ} (ha : a < 20) (ha10 : a ≠ 10) (ha11 : a ≠ 11)
    (hb : b < 20) (hb10 : b ≠ 10) (hb11 : b ≠ 11) (h : W H d₀ a = W H d₀ b) : a = b :=
  same_inj hP hL ha ha10 ha11 hb hb10 hb11 h

/-- Every edge of `S′` is an edge of `G` between the labelled vertices. -/
theorem edgesSp_adj (hP : Pent H d₀)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) :
    ∀ e ∈ Tables.edgesSp, G.Adj (W H d₀ e.1) (W H d₀ e.2) := by
  intro e he
  simp only [Tables.edgesSp, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adj_F hP (i := 0) (by norm_num)
  · exact adj_F hP (i := 1) (by norm_num)
  · exact adj_F hP (i := 2) (by norm_num)
  · exact adj_F hP (i := 3) (by norm_num)
  · exact adj_F hP (i := 4) (by norm_num)
  · exact adj_S hP hL (i := 0) (by norm_num)
  · exact adj_S hP hL (i := 1) (by norm_num)
  · exact adj_S hP hL (i := 2) (by norm_num)
  · exact adj_S hP hL (i := 3) (by norm_num)
  · exact adj_S hP hL (i := 4) (by norm_num)
  · exact adj_p0 hP hL (j := 1) (by norm_num) (by norm_num)
  · exact adj_p1 (j := 1) (by norm_num)
  · exact adj_p2 hP hL (j := 1) (by norm_num) (by norm_num)
  · exact adj_p0 hP hL (j := 2) (by norm_num) (by norm_num)
  · exact adj_p1 (j := 2) (by norm_num)
  · exact adj_p2 hP hL (j := 2) (by norm_num) (by norm_num)
  · exact adj_p0 hP hL (j := 3) (by norm_num) (by norm_num)
  · exact adj_p1 (j := 3) (by norm_num)
  · exact adj_p2 hP hL (j := 3) (by norm_num) (by norm_num)
  · exact adj_p0 hP hL (j := 4) (by norm_num) (by norm_num)
  · exact adj_p1 (j := 4) (by norm_num)
  · exact adj_p2 hP hL (j := 4) (by norm_num) (by norm_num)

end Injective


/-! ### The graph S (20 labels, all five neighbours of length 6; used by 2.15) -/

section SVersion

variable {H : HK.HKData G} {d₀ : G.Dart}

theorem occ_face_all : ∀ c < 20, (occ c).1 = 0 ∨ (1 ≤ (occ c).1 ∧ (occ c).1 ≤ 5) := by decide

theorem W_yS (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {i : ℕ} (hi : i < 5) : W H d₀ (5 + i) = yv H d₀ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [show (5 : ℕ) + 0 = 5 from rfl, W, occ_five]
    show H.ρ.fvert (ed H d₀ 4) 5 = yv H d₀ 0
    rw [fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ 4)) = 5 + 1 from hL 4 (by norm_num))]
    exact yv_add_five hP 0
  · rw [W, occ_y hi0 (by omega)]
    exact fvert_ed_two i

theorem adj_SS (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {i : ℕ} (hi : i < 5) : G.Adj (W H d₀ i) (W H d₀ (5 + i)) := by
  rw [W_small hi, W_yS hP hL hi]
  exact adj_spoke i

theorem adj_p0S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {j : ℕ} (hj : j ≤ 4) : G.Adj (W H d₀ (5 + j)) (W H d₀ (10 + 2 * j)) := by
  rw [W_yS hP hL (show j < 5 by omega), W_p0 hj]
  have h := H.ρ.adj_fvert_succ (ed H d₀ j) 2
  rw [fvert_ed_two] at h
  exact h

theorem adj_p2S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {j : ℕ} (hj : j ≤ 4) : G.Adj (W H d₀ (11 + 2 * j)) (W H d₀ (5 + (j + 1) % 5)) := by
  rw [W_p1 hj, W_yS hP hL (i := (j + 1) % 5) (Nat.mod_lt (j + 1) (by norm_num))]
  have e5 : H.ρ.fvert (ed H d₀ j) 5 = yv H d₀ (j + 1) :=
    fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ j)) = 5 + 1 from hL j hj)
  rw [← yv_mod hP (j + 1), ← e5]
  exact H.ρ.adj_fvert_succ (ed H d₀ j) 4

theorem Vt_eq_W_S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m p : ℕ} (hm : m = 0 ∨ (1 ≤ m ∧ m ≤ 5)) (hp : p < lenOf m) :
    Vt H d₀ m p = W H d₀ (lab m p) := by
  rcases hm with rfl | ⟨hm1, hm5⟩
  · have hp5 : p < 5 := by simpa [lenOf] using hp
    have hl : lab 0 p = p := rfl
    rw [hl, W, occ_small hp5] <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk4 : k ≤ 4 := by omega
    have hlen := hL k hk4
    have hp6 : p < 6 := by simpa [lenOf] using hp
    interval_cases p
    · have h1 : lab (k + 1) 0 = (k + 1) % 5 := by simp [lab]
      rw [h1, W, occ_small (Nat.mod_lt (k + 1) (by norm_num))]
      show H.ρ.fvert (ed H d₀ k) 0 = H.ρ.fvert d₀ ((k + 1) % 5)
      rw [fvert_ed_zero, fvert_mod hP (k + 1)]
    · have h1 : lab (k + 1) 1 = k := by simp [lab] <;> omega
      rw [h1, W, occ_small (show k < 5 by omega)]
      show H.ρ.fvert (ed H d₀ k) 1 = H.ρ.fvert d₀ k
      exact fvert_ed_one k
    · have h1 : lab (k + 1) 2 = 5 + k := by simp [lab] <;> omega
      rw [h1]
      rcases (show k = 0 ∨ 1 ≤ k by omega) with rfl | hk1
      · rw [show (5 : ℕ) + 0 = 5 from rfl, W, occ_five]
        show H.ρ.fvert (ed H d₀ 0) 2 = H.ρ.fvert (ed H d₀ 4) 5
        rw [fvert_ed_two, fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ 4)) = 5 + 1 from
          hL 4 (by norm_num))]
        exact (yv_add_five hP 0).symm
      · rw [W, occ_y hk1 hk4] <;> rfl
    · have h1 : lab (k + 1) 3 = 10 + 2 * k := by simp [lab]
      rw [h1, W, occ_pos hk4] <;> rfl
    · have h1 : lab (k + 1) 4 = 11 + 2 * k := by simp [lab]
      rw [h1, W, occ_pos' hk4] <;> rfl
    · rcases (show k = 4 ∨ k < 4 by omega) with rfl | hk4'
      · have h1 : lab (4 + 1) 5 = 5 := by simp [lab]
        rw [h1, W, occ_five] <;> rfl
      · have h1 : lab (k + 1) 5 = 5 + (k + 1) := by simp [lab] <;> omega
        rw [h1, W, occ_y (show 1 ≤ k + 1 by omega) (show k + 1 ≤ 4 by omega)]
        show H.ρ.fvert (ed H d₀ k) 5 = H.ρ.fvert (ed H d₀ (k + 1)) 2
        rw [fvert_ed_last (show H.ρ.faceLen (H.ρ.face (ed H d₀ k)) = 5 + 1 from hlen),
          fvert_ed_two]

theorem Vt_mem_S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m p : ℕ} (hm : m = 0 ∨ (1 ≤ m ∧ m ≤ 5)) (hp : p < lenOf m) :
    Vt H d₀ m p ∈ FV H d₀ m := by
  rcases hm with rfl | ⟨hm1, hm5⟩
  · have hp5 : p < 5 := by simpa [lenOf] using hp
    exact mem_F hP hp5
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ k)) = 6 := hL k (by omega)
    have hp6 : p < H.ρ.faceLen (H.ρ.face (ed H d₀ k)) := by
      rw [hlen]
      simpa [lenOf] using hp
    exact (H.ρ.mem_faceVerts_iff_exists (ed H d₀ k) _).2 ⟨p, hp6, rfl⟩

theorem same_face_S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m p q : ℕ} (hm : m = 0 ∨ (1 ≤ m ∧ m ≤ 5)) (hp : p < lenOf m) (hq : q < lenOf m)
    (e : Vt H d₀ m p = Vt H d₀ m q) : p = q := by
  rcases hm with rfl | ⟨hm1, hm5⟩
  · have hp5 : p < 5 := by simpa [lenOf] using hp
    have hq5 : q < 5 := by simpa [lenOf] using hq
    exact fvert_inj hP hp5 hq5 e
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ k)) = 6 := hL k (by omega)
    have hp6 : p < H.ρ.faceLen (H.ρ.face (ed H d₀ k)) := by
      rw [hlen]
      simpa [lenOf] using hp
    have hq6 : q < H.ρ.faceLen (H.ρ.face (ed H d₀ k)) := by
      rw [hlen]
      simpa [lenOf] using hq
    exact H.ρ.fvert_injOn (ed H d₀ k) (H.faceCycle _) hp6 hq6 e

theorem pair_S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {m m' : ℕ} (hm : m = 0 ∨ (1 ≤ m ∧ m ≤ 5)) (hm' : m' = 0 ∨ (1 ≤ m' ∧ m' ≤ 5))
    (hne : m ≠ m') {w : V} (hw : w ∈ FV H d₀ m) (hw' : w ∈ FV H d₀ m') :
    ∃ p q, p < lenOf m ∧ q < lenOf m' ∧ lab m p = lab m' q ∧
      Vt H d₀ m p = w ∧ Vt H d₀ m' q = w := by
  rcases hm with rfl | ⟨hm1, hm5⟩ <;> rcases hm' with rfl | ⟨hm1', hm5'⟩
  · exact absurd rfl hne
  · obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
    obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := pair_F_nbr hP (k := k) (by omega) hw hw'
    exact ⟨p, q, h1, h2, h3, h4, h5⟩
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := pair_F_nbr hP (k := i) (by omega) hw' hw
    exact ⟨q, p, h2, h1, h3.symm, h5, h4⟩
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m' = j + 1 := ⟨m' - 1, by omega⟩
    have hA : H.ρ.faceLen (H.ρ.nbr d₀ i) = 6 := hL i (by omega)
    have hB : H.ρ.faceLen (H.ρ.nbr d₀ j) = 6 := hL j (by omega)
    by_cases hc : j = (i + 1) % 5
    · subst hc
      exact pair_nbr hP (i := i) (by omega) hA (hL _ (by omega)) hw hw'
    · by_cases hc' : i = (j + 1) % 5
      · subst hc'
        obtain ⟨p, q, h1, h2, h3, h4, h5⟩ :=
          pair_nbr hP (i := j) (by omega) hB (hL _ (by omega)) hw' hw
        exact ⟨q, p, h2, h1, h3.symm, h5, h4⟩
      · exfalso
        rcases (show j = (i + 2) % 5 ∨ i = (j + 2) % 5 by omega) with h1 | h1
        · exact Finset.disjoint_left.1 (disj_nbr hP (by omega) h1 hA hB) hw hw'
        · exact Finset.disjoint_left.1 (disj_nbr hP (by omega) h1 hB hA) hw' hw

theorem same_inj_S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {a b : ℕ} (ha : a < 20) (hb : b < 20) (h : W H d₀ a = W H d₀ b) : a = b := by
  have hfa := occ_face_all a ha
  have hfb := occ_face_all b hb
  have hva := occ_valid a ha
  have hvb := occ_valid b hb
  have hla := occ_lab a ha
  have hlb := occ_lab b hb
  unfold W at h
  by_cases hmm : (occ a).1 = (occ b).1
  · have hva' : (occ a).2 < lenOf (occ b).1 := by
      rw [← hmm]
      exact hva
    rw [hmm] at h
    have hp := same_face_S hP hL hfb hva' hvb h
    calc a = lab (occ a).1 (occ a).2 := hla.symm
      _ = lab (occ b).1 (occ b).2 := by rw [hmm, hp]
      _ = b := hlb
  · have hw : Vt H d₀ (occ a).1 (occ a).2 ∈ FV H d₀ (occ a).1 := Vt_mem_S hP hL hfa hva
    have hw' : Vt H d₀ (occ a).1 (occ a).2 ∈ FV H d₀ (occ b).1 := by
      rw [h]
      exact Vt_mem_S hP hL hfb hvb
    obtain ⟨r, s, hr, hs, hlab, hr', hs'⟩ := pair_S hP hL hfa hfb hmm hw hw'
    have e1 := same_face_S hP hL hfa hr hva hr'
    have e2 := same_face_S hP hL hfb hs hvb (hs'.trans h)
    calc a = lab (occ a).1 (occ a).2 := hla.symm
      _ = lab (occ a).1 r := by rw [e1]
      _ = lab (occ b).1 s := hlab
      _ = lab (occ b).1 (occ b).2 := by rw [e2]
      _ = b := hlb

/-- **S2.2C (S).** The labelled vertices `W c`, `c < 20`, are pairwise distinct. -/
theorem W_injective_S (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {a b : ℕ} (ha : a < 20) (hb : b < 20) (h : W H d₀ a = W H d₀ b) : a = b :=
  same_inj_S hP hL ha hb h

/-- Every edge of `S` (2.15) is an edge of `G` between the labelled vertices. -/
theorem edgesS_adj (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) :
    ∀ e ∈ Tables215.edgesS, G.Adj (W H d₀ e.1) (W H d₀ e.2) := by
  intro e he
  simp only [Tables215.edgesS, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adj_F hP (i := 0) (by norm_num)
  · exact adj_F hP (i := 1) (by norm_num)
  · exact adj_F hP (i := 2) (by norm_num)
  · exact adj_F hP (i := 3) (by norm_num)
  · exact adj_F hP (i := 4) (by norm_num)
  · exact adj_SS hP hL (i := 0) (by norm_num)
  · exact adj_SS hP hL (i := 1) (by norm_num)
  · exact adj_SS hP hL (i := 2) (by norm_num)
  · exact adj_SS hP hL (i := 3) (by norm_num)
  · exact adj_SS hP hL (i := 4) (by norm_num)
  · exact adj_p0S hP hL (j := 0) (by norm_num)
  · exact adj_p1 (j := 0) (by norm_num)
  · exact adj_p2S hP hL (j := 0) (by norm_num)
  · exact adj_p0S hP hL (j := 1) (by norm_num)
  · exact adj_p1 (j := 1) (by norm_num)
  · exact adj_p2S hP hL (j := 1) (by norm_num)
  · exact adj_p0S hP hL (j := 2) (by norm_num)
  · exact adj_p1 (j := 2) (by norm_num)
  · exact adj_p2S hP hL (j := 2) (by norm_num)
  · exact adj_p0S hP hL (j := 3) (by norm_num)
  · exact adj_p1 (j := 3) (by norm_num)
  · exact adj_p2S hP hL (j := 3) (by norm_num)
  · exact adj_p0S hP hL (j := 4) (by norm_num)
  · exact adj_p1 (j := 4) (by norm_num)
  · exact adj_p2S hP hL (j := 4) (by norm_num)

end SVersion


end Erdos64.Planar.HK.S2.S2C
