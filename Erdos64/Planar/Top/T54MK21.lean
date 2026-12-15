/-
Erdős Problem 64 for cubic planar graphs: key 21 at 8/3 (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MX21
public import Erdos64.Planar.Top.T54MX21T
public import Erdos64.Planar.Top.T54MDriveY

/-!
# Key 21 at the value of Table 5.4

The driver gives `17/6` for key 21 only when the face beyond its 3-row end is a 9-face (`X0` for `hk21`, `Xk` for the
mirror); `k21f_x0` and `k21t_xk` exclude this class (the extensions `hk21 ⊂ hk28`). On the other classes the driver
gives `8/3`: `chf ≤ 8/3` at every length `≥ 11` (`t54m_key21`, both orientations).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem k21_hw0 : ∀ s, ([false, false] : List Bool).getD s false = false := by
  intro s
  rcases s with _ | _ | s <;> rfl

/-- **Key 21 at the value of Table 5.4**: `chf ≤ 8/3` at every length `≥ 11` (both orientations). -/
theorem t54m_key21 (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 21 m) : chf H c ≤ 8 / 3 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 21 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · refine chf_driveY H d₀ hn _ hS c hc 21 false hT hcov [3, 5] [false, false, false] [true, true]
      [false, false] [false, true, true, true, false] [true, false, true, true, false] (fun _ => 1)
      [false, false] [false, false] (fun a _ => decide (a ≠ 9)) (8 / 3)
      (fun ⟨s, hs⟩ => absurd hs (by rw [k21_hw0]; decide)) hlc ?_ ?_ ?_ t54mdat_21f (by decide +kernel)
    · intro j _ _ h5
      rw [k21_hw0] at h5
      exact absurd h5 (by decide)
    · intro j _ _ h4
      rw [k21_hw0] at h4
      exact absurd h4 (by decide)
    · exact decide_eq_true (cl_ne _ _ (by norm_num) (k21f_x0 H c hc hn hT))
  · refine chf_driveY H d₀ hn _ hS c hc 21 true hT hcov [5, 3] [false, false, false] [true, true]
      [false, false] [true, false, true, true, false] [false, true, true, true, false] (fun _ => 1)
      [false, false] [false, false] (fun _ b => decide (b ≠ 9)) (8 / 3)
      (fun ⟨s, hs⟩ => absurd hs (by rw [k21_hw0]; decide)) hlc ?_ ?_ ?_ t54mdat_21t (by decide +kernel)
    · intro j _ _ h5
      rw [k21_hw0] at h5
      exact absurd h5 (by decide)
    · intro j _ _ h4
      rw [k21_hw0] at h4
      exact absurd h4 (by decide)
    · exact decide_eq_true (cl_ne _ _ (by norm_num) (k21t_xk H c hc hn hT))

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_key21
