/-
Erdős Problem 64 for cubic planar graphs: row R1, case I (at most one 9-face next to `f`), with MX1, at length 17
(agent T54M, 2026-12-10; second version of T54M17R1I, whose compile failed in round dc).
-/
module

public import Erdos64.Planar.Top.T54M17Pos
public import Erdos64.Planar.Top.T54M17IPNat

/-!
# Row R1, case I, with MX1 (Step 18, part 2)

`r1_caseI`: let `f = face D` have length 17, `R` a family of `brg_family` (`FamOK`), and at most one position `j < 17`
with a 9-face across it. Then (with `wA c = 1` for the classes S3a, S35a and `wS c = 1` for S35a):
* `∑ (chain 9-faces) ≤ 1`;
* `∑ (wA + inside sides of chain 9-faces) ≤ 2` (the A-faces and those sides sit next to the only 9-face);
* `∑ (wA + wS) ≤ 2` (MX1: the other side of the 9-flank of an S35a 3-face is not a 3-face; plain orientation
  `k2f_x15`, mirror orientation the hypothesis `hmxt`, filled by `k2t_x15`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### General counting and positions -/

theorem sum_le_card_disj {ι : Type*} (R : Finset ι) (S : ι → Finset ℕ) (U : Finset ℕ) (w : ι → ℕ)
    (hw : ∀ c ∈ R, w c ≤ (S c).card) (hsub : ∀ c ∈ R, S c ⊆ U)
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → Disjoint (S c) (S c')) : ∑ c ∈ R, w c ≤ U.card := by
  calc ∑ c ∈ R, w c ≤ ∑ c ∈ R, (S c).card := Finset.sum_le_sum hw
    _ = (R.biUnion S).card := (Finset.card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.2 hsub)

theorem nbr_modL (H : HK.HKData G) (D : G.Dart) (j : ℕ) :
    H.ρ.nbr D (j % H.ρ.faceLen (H.ρ.face D)) = H.ρ.nbr D j := by
  have key : ∀ n r, H.ρ.nbr D (r + H.ρ.faceLen (H.ρ.face D) * n) = H.ρ.nbr D r := by
    intro n r
    induction n with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, nbr_add_len, ih]
  conv_rhs => rw [← Nat.mod_add_div j (H.ρ.faceLen (H.ρ.face D))]
  rw [key]

theorem nbr_mod17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (j : ℕ) :
    H.ρ.nbr D (j % 17) = H.ρ.nbr D j := by
  have h := nbr_modL H D j
  rw [hf] at h
  exact h

/-- The offset of a cluster of `face D`. -/
noncomputable def offP (H : HK.HKData G) (D : G.Dart) (c : Cluster H (H.ρ.face D)) : ℕ := (exists_off H D c).choose

theorem offP_spec (H : HK.HKData G) (D : G.Dart) (c : Cluster H (H.ρ.face D)) :
    offP H D c < H.ρ.faceLen (H.ρ.face D) ∧ c.d₀ = H.ρ.fdart D (offP H D c) :=
  (exists_off H D c).choose_spec

theorem len_pos17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (c : Cluster H (H.ρ.face D)) (k : ℕ) (hk : k + 1 < c.T.path.length) :
    H.ρ.faceLen (H.ρ.nbr D ((offP H D c + k) % 17)) = c.T.rowSizes.getD k 0 := by
  rw [nbr_mod17 H D hf]
  exact row_lenP H D c (offP_spec H D c).2 k hk

theorem nbr_c17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (c : Cluster H (H.ρ.face D)) (j : ℕ) : H.ρ.nbr c.d₀ j = H.ρ.nbr D ((offP H D c + j) % 17) := by
  rw [nbr_mod17 H D hf, nbr_offP H D c (offP_spec H D c).2]

/-! ### Type facts -/

theorem rows_len {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    c.T.rowSizes.length + 1 = c.T.path.length := by
  obtain ⟨h1, h36, m, hT⟩ := keyOf_spec c
  rw [hT]
  have : ∀ k < 37, ∀ m : Bool, (Tree.tdxKeyT k m).rowSizes.length + 1 = (Tree.tdxKeyT k m).path.length := by
    decide +kernel
  exact this _ (by omega) m

theorem code_ne03 : ∀ k < 37, R10F.Arr17K.codeOfKey k ≠ 0 ∧ R10F.Arr17K.codeOfKey k ≠ 3 := by decide

theorem key1_T {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h1 : keyOf c = 1) :
    c.T.path.length = 2 ∧ c.T.rowSizes = [3] := by
  rw [mirOf_spec c, h1]
  generalize mirOf c = m
  cases m <;> decide +kernel

theorem key2f_T {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h2 : keyOf c = 2) (hm : mirOf c = false) :
    c.T = Tree.tdxKeyT 2 false ∧ c.T.path.length = 3 ∧ c.T.rowSizes = [3, 5] := by
  have hT : c.T = Tree.tdxKeyT 2 false := by rw [mirOf_spec c, h2, hm]
  refine ⟨hT, ?_⟩
  rw [hT]
  decide +kernel

theorem key2t_T {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h2 : keyOf c = 2) (hm : mirOf c = true) :
    c.T = Tree.tdxKeyT 2 true ∧ c.T.path.length = 3 ∧ c.T.rowSizes = [5, 3] := by
  have hT : c.T = Tree.tdxKeyT 2 true := by rw [mirOf_spec c, h2, hm]
  refine ⟨hT, ?_⟩
  rw [hT]
  decide +kernel

/-! ### Per-member weights -/

/-- The chain positions of a type with the row size `s`. -/
def rowIdx (T : ClusterType) (s : ℕ) : Finset ℕ :=
  (range (T.path.length - 1)).filter fun k => T.rowSizes.getD k 0 = s

/-- The inside sides of chain 9-faces: chain positions next to a chain 9-face, not 9 themselves. -/
def insIdx (T : ClusterType) : Finset ℕ :=
  (range (T.path.length - 1)).filter fun k => T.rowSizes.getD k 0 ≠ 9 ∧
    (T.rowSizes.getD (k + 1) 0 = 9 ∨ (1 ≤ k ∧ T.rowSizes.getD (k - 1) 0 = 9))

/-- The classes S3a and S35a (a 3-face with a 9-flank). -/
noncomputable def wA {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if R10F.Arr17K.classOf c = 0 ∨ R10F.Arr17K.classOf c = 3 then 1 else 0

/-- The class S35a. -/
noncomputable def wS {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if R10F.Arr17K.classOf c = 3 then 1 else 0

/-- The chain index of the 3-face of a key-1 or key-2 cluster. -/
noncomputable def tIdx {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if keyOf c = 2 ∧ mirOf c = true then 1 else 0

theorem wS_le_wA {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : wS c ≤ wA c := by
  unfold wS wA
  split_ifs <;> omega

/-- An A-member: key 1 or 2, its 3-face at `tIdx`, and a 9-face at a flank of that 3-face. -/
theorem aface (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (c : Cluster H (H.ρ.face D))
    (hA : wA c = 1) :
    tIdx c + 1 < c.T.path.length ∧ c.T.rowSizes.getD (tIdx c) 0 = 3 ∧ insIdx c.T = ∅ ∧
      (H.ρ.faceLen (H.ρ.nbr D ((offP H D c + tIdx c + 16) % 17)) = 9 ∨
        H.ρ.faceLen (H.ρ.nbr D ((offP H D c + tIdx c + 1) % 17)) = 9) := by
  have hcl : R10F.Arr17K.classOf c = 0 ∨ R10F.Arr17K.classOf c = 3 := by
    unfold wA at hA
    by_contra hn
    rw [if_neg hn] at hA
    omega
  obtain ⟨hk1, hk36, -⟩ := keyOf_spec c
  have hfl : ∀ j, H.ρ.faceLen (H.ρ.nbr c.d₀ j) = H.ρ.faceLen (H.ρ.nbr D ((offP H D c + j) % 17)) :=
    fun j => by rw [nbr_c17 H D hf c j]
  by_cases h1 : keyOf c = 1
  · obtain ⟨hp, hr⟩ := key1_T c h1
    have ht : tIdx c = 0 := by
      unfold tIdx
      rw [if_neg (by omega)]
    have hc0 : R10F.Arr17K.classOf c = 0 := by
      rcases hcl with h | h
      · exact h
      · rw [cls_k1 c h1] at h
        split_ifs at h <;> omega
    have hcond : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face D) - 1)) = 9 ∨
        H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 9 := by
      by_contra hn
      have h := cls_k1 c h1
      rw [if_neg hn] at h
      split_ifs at h <;> omega
    refine ⟨by rw [ht, hp]; norm_num, by rw [ht, hr]; rfl, ?_, ?_⟩
    · unfold insIdx
      rw [hp, hr]
      decide
    · rcases hcond with h | h
      · left
        rw [hfl, hf] at h
        have e : (offP H D c + (17 - 1)) % 17 = (offP H D c + tIdx c + 16) % 17 := by rw [ht] <;> omega
        rw [e] at h
        exact h
      · right
        rw [hfl] at h
        have e : (offP H D c + 1) % 17 = (offP H D c + tIdx c + 1) % 17 := by rw [ht]
        rw [e] at h
        exact h
  · have h2 : keyOf c = 2 := by
      rcases hcl with h | h
      · exfalso
        by_cases h2 : keyOf c = 2
        · rw [cls_k2 c h2] at h
          split_ifs at h <;> omega
        · rw [cls_other c h1 h2] at h
          exact (code_ne03 _ (by omega)).1 h
      · by_contra h2
        rw [cls_other c h1 h2] at h
        exact (code_ne03 _ (by omega)).2 h
    have hc3 : R10F.Arr17K.classOf c = 3 := by
      rcases hcl with h | h
      · rw [cls_k2 c h2] at h
        split_ifs at h <;> omega
      · exact h
    have hcond : H.ρ.faceLen (H.ρ.nbr c.d₀ (if mirOf c then 2 else H.ρ.faceLen (H.ρ.face D) - 1)) = 9 := by
      by_contra hn
      have h := cls_k2 c h2
      rw [if_neg hn] at h
      omega
    cases hm : mirOf c
    · obtain ⟨-, hp, hr⟩ := key2f_T c h2 hm
      have ht : tIdx c = 0 := by
        unfold tIdx
        rw [if_neg (fun h => by rw [hm] at h; exact Bool.false_ne_true h.2)]
      rw [hm, if_neg (by decide)] at hcond
      refine ⟨by rw [ht, hp]; norm_num, by rw [ht, hr]; rfl, ?_, ?_⟩
      · unfold insIdx
        rw [hp, hr]
        decide
      · left
        rw [hfl, hf] at hcond
        have e : (offP H D c + (17 - 1)) % 17 = (offP H D c + tIdx c + 16) % 17 := by rw [ht] <;> omega
        rw [e] at hcond
        exact hcond
    · obtain ⟨-, hp, hr⟩ := key2t_T c h2 hm
      have ht : tIdx c = 1 := by
        unfold tIdx
        rw [if_pos ⟨h2, hm⟩]
      rw [hm, if_pos rfl] at hcond
      refine ⟨by rw [ht, hp]; norm_num, by rw [ht, hr]; rfl, ?_, ?_⟩
      · unfold insIdx
        rw [hp, hr]
        decide
      · right
        rw [hfl] at hcond
        have e : (offP H D c + 2) % 17 = (offP H D c + tIdx c + 1) % 17 := by rw [ht]
        rw [e] at hcond
        exact hcond

/-- An S35a member: MX1 at both orientations. The other side of its 9-flank is not a 3-face. -/
theorem sface (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (c : Cluster H (H.ρ.face D))
    (hc : c ∈ PiF H (H.ρ.face D)) (hS : wS c = 1)
    (hmxt : c.T = Tree.tdxKeyT 2 true → H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 9 → H.ρ.faceLen (H.ρ.nbr c.d₀ 3) = 3 → False) :
    (H.ρ.faceLen (H.ρ.nbr D ((offP H D c + tIdx c + 16) % 17)) = 9 ∧
      H.ρ.faceLen (H.ρ.nbr D ((offP H D c + tIdx c + 15) % 17)) ≠ 3) ∨
    (H.ρ.faceLen (H.ρ.nbr D ((offP H D c + tIdx c + 1) % 17)) = 9 ∧
      H.ρ.faceLen (H.ρ.nbr D ((offP H D c + tIdx c + 2) % 17)) ≠ 3) := by
  have hc3 : R10F.Arr17K.classOf c = 3 := by
    unfold wS at hS
    by_contra hn
    rw [if_neg hn] at hS
    omega
  obtain ⟨hk1, hk36, -⟩ := keyOf_spec c
  have h2 : keyOf c = 2 := by
    by_contra h2
    by_cases h1 : keyOf c = 1
    · rw [cls_k1 c h1] at hc3
      split_ifs at hc3 <;> omega
    · rw [cls_other c h1 h2] at hc3
      exact (code_ne03 _ (by omega)).2 hc3
  have hfl : ∀ j, H.ρ.faceLen (H.ρ.nbr c.d₀ j) = H.ρ.faceLen (H.ρ.nbr D ((offP H D c + j) % 17)) :=
    fun j => by rw [nbr_c17 H D hf c j]
  have hcond : H.ρ.faceLen (H.ρ.nbr c.d₀ (if mirOf c then 2 else H.ρ.faceLen (H.ρ.face D) - 1)) = 9 := by
    by_contra hn
    have h := cls_k2 c h2
    rw [if_neg hn] at h
    omega
  cases hm : mirOf c
  · obtain ⟨hT, -, -⟩ := key2f_T c h2 hm
    have ht : tIdx c = 0 := by
      unfold tIdx
      rw [if_neg (fun h => by rw [hm] at h; exact Bool.false_ne_true h.2)]
    rw [hm, if_neg (by decide)] at hcond
    have h9 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face D) - 1)) = 9 := hcond
    left
    refine ⟨?_, fun h3 => k2f_x15 H c hc (by omega) hT h9 ?_⟩
    · rw [hfl, hf] at hcond
      have e : (offP H D c + (17 - 1)) % 17 = (offP H D c + tIdx c + 16) % 17 := by rw [ht] <;> omega
      rw [e] at hcond
      exact hcond
    · rw [hfl, hf]
      have e : (offP H D c + (17 - 2)) % 17 = (offP H D c + tIdx c + 15) % 17 := by rw [ht] <;> omega
      rw [e]
      exact h3
  · obtain ⟨hT, -, -⟩ := key2t_T c h2 hm
    have ht : tIdx c = 1 := by
      unfold tIdx
      rw [if_pos ⟨h2, hm⟩]
    rw [hm, if_pos rfl] at hcond
    right
    refine ⟨?_, fun h3 => hmxt hT hcond ?_⟩
    · rw [hfl] at hcond
      have e : (offP H D c + 2) % 17 = (offP H D c + tIdx c + 1) % 17 := by rw [ht]
      rw [e] at hcond
      exact hcond
    · rw [hfl]
      have e : (offP H D c + 3) % 17 = (offP H D c + tIdx c + 2) % 17 := by rw [ht]
      rw [e]
      exact h3

/-! ### Case I -/

/-- The 9-positions of the chain of a member. -/
noncomputable def s9 (H : HK.HKData G) (D : G.Dart) (c : Cluster H (H.ρ.face D)) : Finset ℕ :=
  (rowIdx c.T 9).image fun k => (offP H D c + k) % 17

/-- The A-face position and the inside sides of chain 9-faces of a member. -/
noncomputable def sAI (H : HK.HKData G) (D : G.Dart) (c : Cluster H (H.ρ.face D)) : Finset ℕ :=
  (if wA c = 1 then {(offP H D c + tIdx c) % 17} else ∅) ∪ (insIdx c.T).image fun k => (offP H D c + k) % 17

/-- **Row R1, case I, with MX1, at length 17.** -/
theorem r1_caseI (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (R : Finset (Cluster H (H.ρ.face D))) (hR : R10F.Arr17K.FamOK H D R)
    (h9 : ∀ i < 17, ∀ j < 17, H.ρ.faceLen (H.ρ.nbr D i) = 9 → H.ρ.faceLen (H.ρ.nbr D j) = 9 → i = j)
    (hmxt : ∀ c ∈ R, c.T = Tree.tdxKeyT 2 true → H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 9 →
      H.ρ.faceLen (H.ρ.nbr c.d₀ 3) = 3 → False) :
    ∑ c ∈ R, (rowIdx c.T 9).card ≤ 1 ∧ ∑ c ∈ R, (wA c + (insIdx c.T).card) ≤ 2 ∧
      ∑ c ∈ R, (wA c + wS c) ≤ 2 := by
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
  -- the 9-positions
  set U9 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D j) = 9 with hU9def
  have hU9 : U9.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [hU9def, Finset.mem_filter, Finset.mem_range] at ha hb
    exact h9 a ha.1 b hb.1 ha.2 hb.2
  -- (a) chain 9-faces
  have pa : ∑ c ∈ R, (rowIdx c.T 9).card ≤ 1 := by
    refine le_trans (sum_le_card_disj R (s9 H D) U9 _ ?_ ?_ ?_) hU9
    · intro c _
      unfold s9
      refine (Finset.card_image_of_injOn fun k hk k' hk' h => ?_).ge
      simp only [rowIdx, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
      exact hinj c k (by omega) k' (by omega) h
    · intro c _ x hx
      unfold s9 at hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      simp only [rowIdx, Finset.mem_filter, Finset.mem_range] at hk
      simp only [hU9def, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by norm_num), by rw [len_pos17 H D hf c k (by omega)]; exact hk.2⟩
    · intro c hc c' hc' hcc
      rw [Finset.disjoint_left]
      intro x hx hx'
      unfold s9 at hx hx'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k', hk', hkk⟩ := Finset.mem_image.1 hx'
      simp only [rowIdx, Finset.mem_filter, Finset.mem_range] at hk hk'
      exact hne c hc c' hc' hcc k (by omega) k' (by omega) hkk.symm
  -- the positions next to a 9-face
  set U2 := (range 17).filter fun j => H.ρ.faceLen (H.ρ.nbr D ((j + 1) % 17)) = 9 ∨
    H.ρ.faceLen (H.ρ.nbr D ((j + 16) % 17)) = 9 with hU2def
  have hU2 : U2.card ≤ 2 := by
    have hsub : U2 ⊆ (U9.image fun g => (g + 16) % 17) ∪ (U9.image fun g => (g + 1) % 17) := by
      intro j hj
      simp only [hU2def, Finset.mem_filter, Finset.mem_range] at hj
      rcases hj.2 with h | h
      · apply Finset.mem_union_left
        refine Finset.mem_image.2 ⟨(j + 1) % 17, ?_, by omega⟩
        simp only [hU9def, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ (by norm_num), h⟩
      · apply Finset.mem_union_right
        refine Finset.mem_image.2 ⟨(j + 16) % 17, ?_, by omega⟩
        simp only [hU9def, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ (by norm_num), h⟩
    calc U2.card ≤ ((U9.image fun g => (g + 16) % 17) ∪ (U9.image fun g => (g + 1) % 17)).card :=
          Finset.card_le_card hsub
      _ ≤ (U9.image fun g => (g + 16) % 17).card + (U9.image fun g => (g + 1) % 17).card :=
          Finset.card_union_le _ _
      _ ≤ U9.card + U9.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 := by omega
  -- the A-face position of a member lies next to a 9-face
  have hAin : ∀ c : Cluster H (H.ρ.face D), wA c = 1 → (offP H D c + tIdx c) % 17 ∈ U2 := by
    intro c hA
    obtain ⟨-, -, -, h⟩ := aface H D hf c hA
    simp only [hU2def, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
    rcases h with h | h
    · right
      rw [Nat.mod_add_mod]
      exact h
    · left
      rw [Nat.mod_add_mod]
      exact h
  -- (b) A-faces and inside sides of chain 9-faces
  have pb : ∑ c ∈ R, (wA c + (insIdx c.T).card) ≤ 2 := by
    refine le_trans (sum_le_card_disj R (sAI H D) U2 _ ?_ ?_ ?_) hU2
    · intro c _
      unfold sAI
      by_cases hA : wA c = 1
      · obtain ⟨-, -, hI, -⟩ := aface H D hf c hA
        rw [hA, hI, Finset.card_empty, if_pos rfl, Finset.image_empty, Finset.union_empty, Finset.card_singleton]
      · have hA0 : wA c = 0 := by
          unfold wA at hA ⊢
          split_ifs at hA ⊢ <;> omega
        rw [hA0, if_neg (by omega), Finset.empty_union, Nat.zero_add]
        refine (Finset.card_image_of_injOn fun k hk k' hk' h => ?_).ge
        simp only [insIdx, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
        exact hinj c k (by omega) k' (by omega) h
    · intro c _ x hx
      unfold sAI at hx
      rcases Finset.mem_union.1 hx with hx | hx
      · by_cases hA : wA c = 1
        · rw [if_pos hA, Finset.mem_singleton] at hx
          rw [hx]
          exact hAin c hA
        · rw [if_neg hA] at hx
          exact absurd hx (Finset.notMem_empty _)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        simp only [insIdx, Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hk, -, hk9⟩ := hk
        have hrl := rows_len c
        simp only [hU2def, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
        rcases hk9 with h | ⟨h1, h⟩
        · left
          have hk1 : k + 1 < c.T.rowSizes.length := by
            by_contra hcon
            rw [getD_ge _ _ (by omega)] at h
            omega
          rw [Nat.mod_add_mod, Nat.add_assoc, len_pos17 H D hf c (k + 1) (by omega)]
          exact h
        · right
          have e : ((offP H D c + k) % 17 + 16) % 17 = (offP H D c + (k - 1)) % 17 := by omega
          rw [e, len_pos17 H D hf c (k - 1) (by omega)]
          exact h
    · intro c hc c' hc' hcc
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hpos : ∀ d : Cluster H (H.ρ.face D), x ∈ sAI H D d →
          ∃ k < d.T.path.length, x = (offP H D d + k) % 17 := by
        intro d hd
        unfold sAI at hd
        rcases Finset.mem_union.1 hd with hd | hd
        · by_cases hA : wA d = 1
          · rw [if_pos hA, Finset.mem_singleton] at hd
            exact ⟨tIdx d, by have := (aface H D hf d hA).1; omega, hd⟩
          · rw [if_neg hA] at hd
            exact absurd hd (Finset.notMem_empty _)
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hd
          simp only [insIdx, Finset.mem_filter, Finset.mem_range] at hk
          exact ⟨k, by omega, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hpos c hx
      obtain ⟨k', hk', hkk⟩ := hpos c' hx'
      exact hne c hc c' hc' hcc k hk k' hk' hkk
  -- (c) MX1: with an S35a member, no other A-member
  have pc : ∑ c ∈ R, (wA c + wS c) ≤ 2 := by
    rw [Finset.sum_add_distrib]
    have hSA : ∑ c ∈ R, wS c ≤ ∑ c ∈ R, wA c := Finset.sum_le_sum fun c _ => wS_le_wA c
    have hA2 : ∑ c ∈ R, wA c ≤ 2 :=
      le_trans (Finset.sum_le_sum fun c _ => Nat.le_add_right (wA c) (insIdx c.T).card) pb
    by_cases hS : ∃ c0 ∈ R, wS c0 = 1
    · obtain ⟨c0, hc0, hS0⟩ := hS
      have hA0 : wA c0 = 1 := by
        have := wS_le_wA c0
        unfold wS at hS0
        unfold wA at this ⊢
        split_ifs at hS0 this ⊢ <;> omega
      have hoth : ∀ c ∈ R, c ≠ c0 → wA c = 0 := by
        intro c hc hcc
        by_contra hA
        have hA1 : wA c = 1 := by
          unfold wA at hA ⊢
          split_ifs at hA ⊢ <;> omega
        obtain ⟨ht1, ht3, -, -⟩ := aface H D hf c hA1
        obtain ⟨ht01, -, -, -⟩ := aface H D hf c0 hA0
        have hmx := sface H D hf c0 (hR.1 c0 hc0) hS0 (hmxt c0 hc0)
        have hU := hAin c hA1
        simp only [hU2def, Finset.mem_filter, Finset.mem_range] at hU
        have h3c : H.ρ.faceLen (H.ρ.nbr D ((offP H D c + tIdx c) % 17)) = 3 := by
          rw [len_pos17 H D hf c _ ht1, ht3]
        have hneq : (offP H D c + tIdx c) % 17 ≠ (offP H D c0 + tIdx c0) % 17 :=
          hne c hc c0 hc0 hcc _ (by omega) _ (by omega)
        rcases hmx with ⟨h9a, h3a⟩ | ⟨h9a, h3a⟩
        · rcases hU.2 with h | h
          · have := h9 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h h9a
            apply h3a
            have e : (offP H D c0 + tIdx c0 + 15) % 17 = (offP H D c + tIdx c) % 17 := by omega
            rw [e]
            exact h3c
          · have := h9 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h h9a
            exact hneq (by omega)
        · rcases hU.2 with h | h
          · have := h9 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h h9a
            exact hneq (by omega)
          · have := h9 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h h9a
            apply h3a
            have e : (offP H D c0 + tIdx c0 + 2) % 17 = (offP H D c + tIdx c) % 17 := by omega
            rw [e]
            exact h3c
      have hsumA : ∑ c ∈ R, wA c = 1 := by
        rw [Finset.sum_eq_single c0 (fun c hc hcc => hoth c hc hcc) (fun h => absurd hc0 h), hA0]
      omega
    · push_neg at hS
      have hS0 : ∑ c ∈ R, wS c = 0 := Finset.sum_eq_zero fun c hc => by
        have := hS c hc
        unfold wS at this ⊢
        split_ifs at this ⊢ <;> omega
      omega
  exact ⟨pa, pb, pc⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.sum_le_card_disj
#print axioms Erdos64.Planar.Top.T54M.aface
#print axioms Erdos64.Planar.Top.T54M.sface
#print axioms Erdos64.Planar.Top.T54M.r1_caseI
