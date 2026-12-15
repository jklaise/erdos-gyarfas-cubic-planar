/-
Erdős Problem 64 for cubic planar graphs: keys 4, 13 and 14 at a face of every length at least 11, and I-72 for
them (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54MDriveYU
public import Erdos64.Planar.Top.T54MK04

/-!
# Keys 4, 13 and 14 at every length

With the driver `chf_driveYU` (no bound on `|f|`) and the pairs of `cnsSetB` (`pairsB`, every length):
* `t54m_key4U`: `chf ≤ 8/3` for key 4, as `t54m_key4` (the end classes without a 9-face, `k04f_x0` etc.);
* `t54m_key13U`: `chf ≤ 11/3` (`= uW 13`) for key 13; `t54m_key14U`: `chf ≤ 29/6` (`= uW 14`) for key 14. With the
  link cap `1`, no Rule-4(b)/5(b) flags and every end class allowed, `tabY` is `tabW`, so the finite check `FinY` is
  the check `FinW` of `t54m_k13`, `t54m_k14`;
* `l72_i72_k4U`, `l72_i72_k13U`, `l72_i72_k14U`: `CnsI72Key H 4, 13, 14` given `Exc10 H`. The rows `3, 5, 3`;
  `9, 3, 5, 3`; `3, 9, 3, 5, 3` (and the mirrors) have no 10-face, so the block weight is at most `1/6 + 1/6`
  (`block_le`): `8/3 + 1/3 = 3 ≤ 17/18 · 4`, `11/3 + 1/3 = 4 ≤ 17/18 · 5`, `29/6 + 1/3 = 31/6 ≤ 17/18 · 6`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem t54u_nil_getD (s : ℕ) : ([] : List Bool).getD s false = false := by
  rcases s with _ | s <;> rfl

/-! ### The key bounds -/

/-- **Key 4 at the value of Table 5.4, every length**: `chf ≤ 8/3` at `11 ≤ |f|` (both orientations). -/
theorem t54m_key4U (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 4 m) : chf H c ≤ 8 / 3 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 4 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · refine chf_driveYU H d₀ hn _ hS c hc 4 false hT hcov [3, 5, 3] [true, true, true, true] [true, true, true]
      [true, false, false] [false, true, true, true, false] [false, true, true, true, false] (fun _ => 1)
      [false, false, false] [false, false, false] (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) (8 / 3)
      hlc ?_ ?_ ?_ t54mdat_4f (by decide +kernel)
    · intro j _ _ h5
      rw [k04_hw0] at h5
      exact absurd h5 (by decide)
    · intro j _ _ h4
      rw [k04_hw0] at h4
      exact absurd h4 (by decide)
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) (k04f_x0 H c hc hn hT),
        cl_ne _ _ (by norm_num) (k04f_xk H c hc hn hT)⟩
  · refine chf_driveYU H d₀ hn _ hS c hc 4 true hT hcov [3, 5, 3] [true, true, true, true] [true, true, true]
      [true, false, false] [false, true, true, true, false] [false, true, true, true, false] (fun _ => 1)
      [false, false, false] [false, false, false] (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) (8 / 3)
      hlc ?_ ?_ ?_ t54mdat_4t (by decide +kernel)
    · intro j _ _ h5
      rw [k04_hw0] at h5
      exact absurd h5 (by decide)
    · intro j _ _ h4
      rw [k04_hw0] at h4
      exact absurd h4 (by decide)
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) (k04t_x0 H c hc hn hT),
        cl_ne _ _ (by norm_num) (k04t_xk H c hc hn hT)⟩

/-- **Key 13 at the value of Table 5.4 (`uW 13`), every length**: `chf ≤ 11/3` at `11 ≤ |f|`. -/
theorem t54m_key13U (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 13 m) : chf H c ≤ 11 / 3 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 13 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · exact chf_driveYU H d₀ hn _ hS c hc 13 false hT hcov _ _ _ _ _ _ (fun _ => 1) [] []
      (fun _ _ => true) (11 / 3) hlc
      (fun j _ _ h5 => absurd ((t54u_nil_getD j).symm.trans h5) (by decide))
      (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide))
      rfl t54mdat_13f (by decide +kernel)
  · exact chf_driveYU H d₀ hn _ hS c hc 13 true hT hcov _ _ _ _ _ _ (fun _ => 1) [] []
      (fun _ _ => true) (11 / 3) hlc
      (fun j _ _ h5 => absurd ((t54u_nil_getD j).symm.trans h5) (by decide))
      (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide))
      rfl t54mdat_13t (by decide +kernel)

/-- **Key 14 at the value of Table 5.4 (`uW 14`), every length**: `chf ≤ 29/6` at `11 ≤ |f|`. -/
theorem t54m_key14U (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 14 m) : chf H c ≤ 29 / 6 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 14 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · exact chf_driveYU H d₀ hn _ hS c hc 14 false hT hcov _ _ _ _ _ _ (fun _ => 1) [] []
      (fun _ _ => true) (29 / 6) hlc
      (fun j _ _ h5 => absurd ((t54u_nil_getD j).symm.trans h5) (by decide))
      (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide))
      rfl t54mdat_14f (by decide +kernel)
  · exact chf_driveYU H d₀ hn _ hS c hc 14 true hT hcov _ _ _ _ _ _ (fun _ => 1) [] []
      (fun _ _ => true) (29 / 6) hlc
      (fun j _ _ h5 => absurd ((t54u_nil_getD j).symm.trans h5) (by decide))
      (fun j _ _ h4 => absurd ((t54u_nil_getD j).symm.trans h4) (by decide))
      rfl t54mdat_14t (by decide +kernel)

/-! ### I-72 for the keys 4, 13 and 14 -/

/-- **I-72 for key 4** (`CnsI72Key H 4`, the L72 named input), given `Exc10 H`. -/
theorem l72_i72_k4U (H : HK.HKData G) (hE : Exc10 H) : CnsI72Key H 4 := by
  intro d₀ hn c hc m hT
  have hle := t54m_key4U H d₀ (by omega) c hc m hT
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hp : c.T.path.length = 4 := by cases m <;> (rw [hT]; decide)
  have hrow : S1315.rowChkP c.T := by
    cases m
    · rw [hT]; exact t54mdat_4f.1.2.2.2.1
    · rw [hT]; exact t54mdat_4t.1.2.2.2.1
  have hrs : ∀ k < 3, c.T.rowSizes.getD k 0 ≠ 10 := by cases m <;> (rw [hT]; decide)
  have hin : ∀ k, k + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ k) ≠ 10 := by
    intro k hk
    rw [S1315.nbr_len_row c hrow k hk]
    exact hrs k (by omega)
  have hb := block_le H hE d₀ c (by omega) hn1 hin
  have h0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)))
  have hk0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))
  unfold CnsI72
  rw [hp]
  rw [hp] at hb hk0
  push_cast
  linarith

/-- **I-72 for key 13** (`CnsI72Key H 13`, the L72 named input), given `Exc10 H`. -/
theorem l72_i72_k13U (H : HK.HKData G) (hE : Exc10 H) : CnsI72Key H 13 := by
  intro d₀ hn c hc m hT
  have hle := t54m_key13U H d₀ (by omega) c hc m hT
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hp : c.T.path.length = 5 := by cases m <;> (rw [hT]; decide)
  have hrow : S1315.rowChkP c.T := by
    cases m
    · rw [hT]; exact t54mdat_13f.1.2.2.2.1
    · rw [hT]; exact t54mdat_13t.1.2.2.2.1
  have hrs : ∀ k < 4, c.T.rowSizes.getD k 0 ≠ 10 := by cases m <;> (rw [hT]; decide)
  have hin : ∀ k, k + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ k) ≠ 10 := by
    intro k hk
    rw [S1315.nbr_len_row c hrow k hk]
    exact hrs k (by omega)
  have hb := block_le H hE d₀ c (by omega) hn1 hin
  have h0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)))
  have hk0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))
  unfold CnsI72
  rw [hp]
  rw [hp] at hb hk0
  push_cast
  linarith

/-- **I-72 for key 14** (`CnsI72Key H 14`, the L72 named input), given `Exc10 H`. -/
theorem l72_i72_k14U (H : HK.HKData G) (hE : Exc10 H) : CnsI72Key H 14 := by
  intro d₀ hn c hc m hT
  have hle := t54m_key14U H d₀ (by omega) c hc m hT
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hp : c.T.path.length = 6 := by cases m <;> (rw [hT]; decide)
  have hrow : S1315.rowChkP c.T := by
    cases m
    · rw [hT]; exact t54mdat_14f.1.2.2.2.1
    · rw [hT]; exact t54mdat_14t.1.2.2.2.1
  have hrs : ∀ k < 5, c.T.rowSizes.getD k 0 ≠ 10 := by cases m <;> (rw [hT]; decide)
  have hin : ∀ k, k + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ k) ≠ 10 := by
    intro k hk
    rw [S1315.nbr_len_row c hrow k hk]
    exact hrs k (by omega)
  have hb := block_le H hE d₀ c (by omega) hn1 hin
  have h0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)))
  have hk0 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))
  unfold CnsI72
  rw [hp]
  rw [hp] at hb hk0
  push_cast
  linarith

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54u_nil_getD
#print axioms Erdos64.Planar.Top.T54M.t54m_key4U
#print axioms Erdos64.Planar.Top.T54M.t54m_key13U
#print axioms Erdos64.Planar.Top.T54M.t54m_key14U
#print axioms Erdos64.Planar.Top.T54M.l72_i72_k4U
#print axioms Erdos64.Planar.Top.T54M.l72_i72_k13U
#print axioms Erdos64.Planar.Top.T54M.l72_i72_k14U
