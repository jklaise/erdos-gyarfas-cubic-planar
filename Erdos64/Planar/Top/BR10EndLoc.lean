/-
Erdős Problem 64 for cubic planar graphs: the local part of the R10 end tables `R10EndAt` (agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Top3
public import Erdos64.Planar.Top.L72Key32

/-!
# The local part of `R10EndAt`

An R10 end of a cluster `c` of `Π_f` is an end edge of its path across which a 10-face `X` sends (`r10 ≠ 0`). Then
the face across that edge is `X`, and the sender dart (the end edge read from `X`) is admissible (`R10Adm`).
Two local facts remove ends:

* At `|f|` in 33..36 a sender dart with a 5-face next to `f` along `X` is not admissible. Before the path that
  neighbour is `nbr d 9 = nbr c.d₀ 0` (the first row; `nbr_pre_nine`). After the path it is
  `nbr d 1 = nbr c.d₀ (|P| - 2)` (the last row; `nbr_post_one`). So a 5-row end has no R10 at these sizes
  (`rInd_pre_five`, `rInd_post_five`). Keys 16, 31, 32 have the rows `[5, 3, 9, 3, 5]` in both orientations,
  so `nR c = 0` (`nR_zero_559`).
* Key 32: neither end face is a 10-face (L72's `k32f_ends`, `k32t_ends`: vertex sums `3 + 9 + 10 = 6 + 16`), so
  `nR c = 0` at every size (`nR_zero_k32`).

The non-local tables `br10vmNL<n>` are the tables `br10vm<n>` with these keys reset to `2` (33, 34, 35: keys 16,
31, 32; 36: key 16; 69: key 32). At the other nine sizes (37, 38, 39, 65..68, 70, 71) the local part is empty and
the non-local part is `br10vm<n>` itself. `r10End<n>_of_NL : R10EndAt H n br10vmNL<n> → R10EndAt H n br10vm<n>`;
`br10_mid3` and `br10_boundMidR10_3` take the non-local tables.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Rotation identities at the two ends of the path -/

/-- On a 10-face the neighbour `9` of a dart `d` is the face across the rotation of `d`. -/
theorem nbr_nine_of_len10 (H : HK.HKData G) (d : G.Dart) (h10 : H.ρ.faceLen (H.ρ.face d) = 10) :
    H.ρ.nbr d 9 = H.ρ.face (H.ρ.rot d).symm := by
  have e1 : H.ρ.fdart d (9 + 1) = d := by
    have h := H.ρ.fdart_faceLen d
    rw [h10] at h
    exact h
  rw [H.ρ.fdart_succ, H.ρ.facePerm_apply] at e1
  have e2 := congrArg (fun x => H.ρ.rot (H.ρ.rot x)) e1
  simp only [H.ρ.rot_rot_rot H.cubic] at e2
  unfold RotationSystem.nbr
  rw [e2, H.ρ.face_rot]

/-- The rotation of the reversed dart before the path is the first path dart. -/
theorem rot_pre (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F) :
    H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm = c.d₀ := by
  have h := L72.fdart_pre c hn 0
  rw [H.ρ.fdart_succ] at h
  simp only [H.ρ.fdart_zero] at h
  rw [H.ρ.facePerm_apply] at h
  exact h

/-- **Before the path**: if the face across the edge before the path is a 10-face, the neighbour `9` of the
sender dart is the first row of the cluster. -/
theorem nbr_pre_nine (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (h10 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm) = 10) :
    H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm 9 = H.ρ.nbr c.d₀ 0 := by
  rw [nbr_nine_of_len10 H _ h10, rot_pre H c hn]
  rfl

/-- **After the path**: the neighbour `1` of the sender dart across the edge after the path is the last row of
the cluster. -/
theorem nbr_post_one (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hp : 2 ≤ c.T.path.length) :
    H.ρ.nbr (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm 1 = H.ρ.nbr c.d₀ (c.T.path.length - 2) := by
  have e1 : H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (c.T.path.length - 1))) =
      (H.ρ.fdart c.d₀ (c.T.path.length - 2)).symm := by
    have h0 := S12.rot_rot_fdart_succ H c.d₀ (c.T.path.length - 2)
    rw [show c.T.path.length - 2 + 1 = c.T.path.length - 1 by omega] at h0
    exact h0
  have e2 : H.ρ.fdart (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm 1 =
      H.ρ.rot (H.ρ.fdart c.d₀ (c.T.path.length - 1)) :=
    S12.fdart_symm_one H c.d₀ (c.T.path.length - 1)
  unfold RotationSystem.nbr
  rw [e2, ← e1, H.ρ.face_rot]

/-! ### 5-row ends at `|f|` in 33..36 -/

/-- The receiver side of a sender dart: `nz d 0` is the length of the face of the reversed dart. -/
theorem nz_zero_end (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (j : ℕ) :
    nz H (H.ρ.fdart c.d₀ j).symm 0 = H.ρ.faceLen F := by
  rw [nz_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]

/-- **A 5-row end before the path has no R10 at `|f|` in 33..36** (`R10Adm`). -/
theorem rInd_pre_five (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (h33 : 33 ≤ H.ρ.faceLen F)
    (h36 : H.ρ.faceLen F ≤ 36) (h5 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 5) :
    rInd H (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm = 0 := by
  unfold rInd
  by_cases h0 : r10 H (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm = 0
  · rw [if_pos h0]
  · exfalso
    obtain ⟨h10, hA⟩ := r10_ne_zero H h0
    unfold R10Adm at hA
    have hz0 := nz_zero_end H c (H.ρ.faceLen F - 1)
    have hz9 : nz H (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm 9 = 5 := by
      unfold nz
      rw [nbr_pre_nine H c (by omega) h10, h5]
    exact hA.2 ⟨by omega, Or.inr hz9⟩

/-- **A 5-row end after the path has no R10 at `|f|` in 33..36** (`R10Adm`). -/
theorem rInd_post_five (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hp : 2 ≤ c.T.path.length)
    (h33 : 33 ≤ H.ρ.faceLen F) (h36 : H.ρ.faceLen F ≤ 36)
    (h5 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 2)) = 5) :
    rInd H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm = 0 := by
  unfold rInd
  by_cases h0 : r10 H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm = 0
  · rw [if_pos h0]
  · exfalso
    obtain ⟨-, hA⟩ := r10_ne_zero H h0
    unfold R10Adm at hA
    have hz0 := nz_zero_end H c (c.T.path.length - 1)
    have hz1 : nz H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm 1 = 5 := by
      unfold nz
      rw [nbr_post_one H c hp, h5]
    exact hA.2 ⟨by omega, Or.inl hz1⟩

/-- **Both end rows are 5-faces at `|f|` in 33..36: no R10 end.** -/
theorem nR_zero_of_rows (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (h33 : 33 ≤ H.ρ.faceLen F)
    (h36 : H.ρ.faceLen F ≤ 36) (hp : 2 ≤ c.T.path.length) (hchk : S1315.rowChkP c.T)
    (h0 : c.T.rowSizes.getD 0 0 = 5) (hl : c.T.rowSizes.getD (c.T.path.length - 2) 0 = 5) : nR c = 0 := by
  have e0 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 5 := by
    rw [S1315.nbr_len_row c hchk 0 (by omega), h0]
  have el : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 2)) = 5 := by
    rw [S1315.nbr_len_row c hchk _ (by omega), hl]
  have hb := rInd_pre_five H c h33 h36 e0
  have ha := rInd_post_five H c hp h33 h36 el
  unfold nR
  omega

/-- The rows `[5, 3, 9, 3, 5]` of keys 16, 31, 32 (both orientations). -/
theorem rows559 (k : ℕ) (hk : k = 16 ∨ k = 31 ∨ k = 32) (m : Bool) :
    (Tree.tdxKeyT k m).path.length = 6 ∧ (Tree.tdxKeyT k m).rowSizes.getD 0 0 = 5 ∧
      (Tree.tdxKeyT k m).rowSizes.getD 4 0 = 5 := by
  rcases hk with rfl | rfl | rfl <;> cases m <;> decide +kernel

/-- **Keys 16, 31, 32 have no R10 end at `|f|` in 33..36** (both end rows are 5-faces). -/
theorem nR_zero_559 (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (h33 : 33 ≤ H.ρ.faceLen F)
    (h36 : H.ρ.faceLen F ≤ 36) (hk : keyOf c = 16 ∨ keyOf c = 31 ∨ keyOf c = 32) : nR c = 0 := by
  obtain ⟨h1, h36', m, hT⟩ := keyOf_spec c
  obtain ⟨hp, h0, h4⟩ := rows559 (keyOf c) hk m
  have hchk : S1315.rowChkP c.T := by
    rw [hT]
    exact (no10_type (keyOf c) m h1 h36').1
  have hp' : c.T.path.length = 6 := by rw [hT, hp]
  refine nR_zero_of_rows H c h33 h36 (by omega) hchk (by rw [hT]; exact h0) ?_
  rw [hp', hT]
  exact h4

/-! ### Key 32 at every size -/

/-- **Key 32 has no R10 end** (L72: neither end face is a 10-face). -/
theorem nR_zero_k32 (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (hk : keyOf c = 32) : nR c = 0 := by
  obtain ⟨-, -, m, hT⟩ := keyOf_spec c
  rw [hk] at hT
  have hE : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen F - 1)) ≠ 10 ∧
      H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 10 := by
    cases m
    · exact k32f_ends H c hn hT
    · exact k32t_ends H c hn hT
  have hb : rInd H (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm = 0 := by
    have := rInd_le_one H (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm
    by_contra h
    exact hE.1 (len10_of_rInd H c _ (by omega))
  have ha : rInd H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm = 0 := by
    have := rInd_le_one H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
    by_contra h
    exact hE.2 (len10_of_rInd H c _ (by omega))
  unfold nR
  omega

/-! ### Local part + non-local part of the end tables -/

/-- **The local part of an end table**: if the keys of `loc` have no R10 end at `n`, the table `vm` follows from
a table `vmNL` that agrees with `vm` off `loc`. -/
theorem r10End_of_loc (H : HK.HKData G) (n : ℕ) (vm vmNL : ℕ → ℕ) (loc : ℕ → Prop)
    (hloc : ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c ∈ PiF H (H.ρ.face d₀), loc (keyOf c) →
      nR c = 0)
    (heq : ∀ k < 37, vmNL k = vm k ∨ loc k) (h : R10EndAt H n vmNL) : R10EndAt H n vm := by
  intro d₀ hd c hc
  obtain ⟨-, hk36, -⟩ := keyOf_spec c
  rcases heq (keyOf c) (by omega) with he | hl
  · rw [← he]
    exact h d₀ hd c hc
  · rw [hloc d₀ hd c hc hl]
    exact Nat.zero_le _

/-- The local keys 16, 31, 32 at `n` in 33..36. -/
theorem loc559 (H : HK.HKData G) (n : ℕ) (h33 : 33 ≤ n) (h36 : n ≤ 36) :
    ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c ∈ PiF H (H.ρ.face d₀),
      (keyOf c = 16 ∨ keyOf c = 31 ∨ keyOf c = 32) → nR c = 0 :=
  fun _ hd c _ hk => nR_zero_559 H c (by omega) (by omega) hk

/-- Non-local table at 33: `br10vm33` without keys 16, 31, 32 (non-local keys 2, 4, 5, 8, 10, 21, 24). -/
def br10vmNL33 (k : ℕ) : ℕ := [2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD k 2

/-- Non-local table at 34: `br10vm34` without keys 16, 31, 32 (non-local keys 2, 4, 5, 8, 10, 11, 21, 22). -/
def br10vmNL34 (k : ℕ) : ℕ := [2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD k 2

/-- Non-local table at 35: `br10vm35` without keys 16, 31, 32 (non-local keys 2, 4, 5, 8, 10, 21). -/
def br10vmNL35 (k : ℕ) : ℕ := [2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD k 2

/-- Non-local table at 36: `br10vm36` without key 16 (non-local keys 2, 4, 8, 21). -/
def br10vmNL36 (k : ℕ) : ℕ := [2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD k 2

/-- Non-local table at 69: `br10vm69` without key 32 (non-local keys 2 (one end), 21). -/
def br10vmNL69 (k : ℕ) : ℕ := [2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD k 2

theorem vmNL33_eq : ∀ k < 37, br10vmNL33 k = br10vm33 k ∨ (k = 16 ∨ k = 31 ∨ k = 32) := by decide +kernel
theorem vmNL34_eq : ∀ k < 37, br10vmNL34 k = br10vm34 k ∨ (k = 16 ∨ k = 31 ∨ k = 32) := by decide +kernel
theorem vmNL35_eq : ∀ k < 37, br10vmNL35 k = br10vm35 k ∨ (k = 16 ∨ k = 31 ∨ k = 32) := by decide +kernel
theorem vmNL36_eq : ∀ k < 37, br10vmNL36 k = br10vm36 k ∨ k = 16 := by decide +kernel
theorem vmNL69_eq : ∀ k < 37, br10vmNL69 k = br10vm69 k ∨ k = 32 := by decide +kernel

theorem r10End33_of_NL (H : HK.HKData G) (h : R10EndAt H 33 br10vmNL33) : R10EndAt H 33 br10vm33 :=
  r10End_of_loc H 33 br10vm33 br10vmNL33 (fun k => k = 16 ∨ k = 31 ∨ k = 32)
    (loc559 H 33 le_rfl (by norm_num)) vmNL33_eq h

theorem r10End34_of_NL (H : HK.HKData G) (h : R10EndAt H 34 br10vmNL34) : R10EndAt H 34 br10vm34 :=
  r10End_of_loc H 34 br10vm34 br10vmNL34 (fun k => k = 16 ∨ k = 31 ∨ k = 32)
    (loc559 H 34 (by norm_num) (by norm_num)) vmNL34_eq h

theorem r10End35_of_NL (H : HK.HKData G) (h : R10EndAt H 35 br10vmNL35) : R10EndAt H 35 br10vm35 :=
  r10End_of_loc H 35 br10vm35 br10vmNL35 (fun k => k = 16 ∨ k = 31 ∨ k = 32)
    (loc559 H 35 (by norm_num) (by norm_num)) vmNL35_eq h

theorem r10End36_of_NL (H : HK.HKData G) (h : R10EndAt H 36 br10vmNL36) : R10EndAt H 36 br10vm36 :=
  r10End_of_loc H 36 br10vm36 br10vmNL36 (fun k => k = 16)
    (fun d₀ hd c hc hk => loc559 H 36 (by norm_num) le_rfl d₀ hd c hc (Or.inl hk)) vmNL36_eq h

theorem r10End69_of_NL (H : HK.HKData G) (h : R10EndAt H 69 br10vmNL69) : R10EndAt H 69 br10vm69 :=
  r10End_of_loc H 69 br10vm69 br10vmNL69 (fun k => k = 32)
    (fun _ hd c _ hk => nR_zero_k32 H c (by omega) hk) vmNL69_eq h

/-! ### The bridge with the non-local tables -/

/-- **The sizes 25..71 of `BoundMidR10` under R10** (`br10_mid2` with the local part of the end tables PROVED:
the inputs at 33..36 and 69 are the non-local tables). -/
theorem br10_mid3 (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → MRowAtW H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hEnd33 : R10EndAt H 33 br10vmNL33) (hEnd34 : R10EndAt H 34 br10vmNL34)
    (hEnd35 : R10EndAt H 35 br10vmNL35) (hEnd36 : R10EndAt H 36 br10vmNL36)
    (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39)
    (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67)
    (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vmNL69) (hEnd70 : R10EndAt H 70 br10vm70)
    (hEnd71 : R10EndAt H 71 br10vm71)
    (h16 : ChfTableAt H 33 [16] (fun _ => 16 / 3)) (h21 : ChfTableAt H 33 [21] (fun _ => 8 / 3)) :
    ∀ n, 25 ≤ n → n ≤ 71 → BoundMidR10At H n :=
  br10_mid2 H hE h27 hR3 hMW hF hBA hBP (r10End33_of_NL H hEnd33) (r10End34_of_NL H hEnd34)
    (r10End35_of_NL H hEnd35) (r10End36_of_NL H hEnd36) hEnd37 hEnd38 hEnd39 hEnd65 hEnd66 hEnd67 hEnd68
    (r10End69_of_NL H hEnd69) hEnd70 hEnd71 h16 h21

/-- **`BoundMidR10 H`** from the named inputs of `br10_mid3`. -/
theorem br10_boundMidR10_3 (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → MRowAtW H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hEnd33 : R10EndAt H 33 br10vmNL33) (hEnd34 : R10EndAt H 34 br10vmNL34)
    (hEnd35 : R10EndAt H 35 br10vmNL35) (hEnd36 : R10EndAt H 36 br10vmNL36)
    (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39)
    (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67)
    (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vmNL69) (hEnd70 : R10EndAt H 70 br10vm70)
    (hEnd71 : R10EndAt H 71 br10vm71)
    (h16 : ChfTableAt H 33 [16] (fun _ => 16 / 3)) (h21 : ChfTableAt H 33 [21] (fun _ => 8 / 3)) :
    BoundMidR10 H :=
  boundMidR10_of_at H (br10_mid3 H hE h27 hR3 hMW hF hBA hBP hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39
    hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71 h16 h21)

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.nbr_pre_nine
#print axioms Erdos64.Planar.Top.BR10.nbr_post_one
#print axioms Erdos64.Planar.Top.BR10.rInd_pre_five
#print axioms Erdos64.Planar.Top.BR10.rInd_post_five
#print axioms Erdos64.Planar.Top.BR10.nR_zero_559
#print axioms Erdos64.Planar.Top.BR10.nR_zero_k32
#print axioms Erdos64.Planar.Top.BR10.r10End33_of_NL
#print axioms Erdos64.Planar.Top.BR10.r10End69_of_NL
#print axioms Erdos64.Planar.Top.BR10.br10_mid3
#print axioms Erdos64.Planar.Top.BR10.br10_boundMidR10_3
