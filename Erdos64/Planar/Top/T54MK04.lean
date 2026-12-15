/-
Erdős Problem 64 for cubic planar graphs: key 4 at 8/3 (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MX04
public import Erdos64.Planar.Top.T54MX04T
public import Erdos64.Planar.Top.T54MDriveY

/-!
# Key 4 at the value of Table 5.4

`hk04` is mirror-symmetric (`0↔3, 1↔2, 4↔5`, 6 fixed, path order kept), so a cluster of `Π_f` of one orientation
gives one of the other orientation with the same start dart and faces (`rel_iso`). With the extensions
`hk04 ⊂ hk13` (`k04f_x0`) and `hk04.mirror ⊂ hk13.mirror` (`k04t_xk`), neither end face is a 9-face, in both
orientations. On the other classes the driver with the `(3,5,3)` window gives `8/3`. The window lemmas need
`|f| ≤ 128` (without the window the driver gives only `14/3`, COMPUTED), so `t54m_key4` holds at `11 ≤ |f| ≤ 128`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Key 4, plain: the face after the path is not a 9-face (through the mirror relabelling and `k04t_xk`). -/
theorem k04f_xk (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 4 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9 := by
  obtain ⟨c', hT', hd, hc'⟩ := rel_iso H c hc (Tree.tdxKeyT 4 true) (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [3, 2, 1, 0, 5, 4, 6] [2, 1, 0] [1, 3, 1]
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
  have h := k04t_xk H c' hc' h11 hT'
  have hp : c'.T.path.length = c.T.path.length := by rw [hT', hT]; decide
  rw [hp, hd] at h
  exact h

/-- Key 4, mirror: the face before the path is not a 9-face (through the relabelling and `k04f_x0`). -/
theorem k04t_x0 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 4 true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 9 := by
  obtain ⟨c', hT', hd, hc'⟩ := rel_iso H c hc (Tree.tdxKeyT 4 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [3, 2, 1, 0, 5, 4, 6] [2, 1, 0] [2, 2, 2]
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
  have h := k04f_x0 H c' hc' h11 hT'
  rw [hd] at h
  exact h

theorem k04_hw0 : ∀ s, ([false, false, false] : List Bool).getD s false = false := by
  intro s
  rcases s with _ | _ | _ | s <;> rfl

/-- **Key 4 at the value of Table 5.4**: `chf ≤ 8/3` at `11 ≤ |f| ≤ 128` (both orientations). -/
theorem t54m_key4 (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 4 m) : chf H c ≤ 8 / 3 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 4 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  cases m
  · refine chf_driveY H d₀ hn _ hS c hc 4 false hT hcov [3, 5, 3] [true, true, true, true] [true, true, true]
      [true, false, false] [false, true, true, true, false] [false, true, true, true, false] (fun _ => 1)
      [false, false, false] [false, false, false] (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) (8 / 3)
      (fun _ => h128) hlc ?_ ?_ ?_ t54mdat_4f (by decide +kernel)
    · intro j _ _ h5
      rw [k04_hw0] at h5
      exact absurd h5 (by decide)
    · intro j _ _ h4
      rw [k04_hw0] at h4
      exact absurd h4 (by decide)
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) (k04f_x0 H c hc hn hT),
        cl_ne _ _ (by norm_num) (k04f_xk H c hc hn hT)⟩
  · refine chf_driveY H d₀ hn _ hS c hc 4 true hT hcov [3, 5, 3] [true, true, true, true] [true, true, true]
      [true, false, false] [false, true, true, true, false] [false, true, true, true, false] (fun _ => 1)
      [false, false, false] [false, false, false] (fun a b => decide (a ≠ 9 ∧ b ≠ 9)) (8 / 3)
      (fun _ => h128) hlc ?_ ?_ ?_ t54mdat_4t (by decide +kernel)
    · intro j _ _ h5
      rw [k04_hw0] at h5
      exact absurd h5 (by decide)
    · intro j _ _ h4
      rw [k04_hw0] at h4
      exact absurd h4 (by decide)
    · exact decide_eq_true ⟨cl_ne _ _ (by norm_num) (k04t_x0 H c hc hn hT),
        cl_ne _ _ (by norm_num) (k04t_xk H c hc hn hT)⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k04f_xk
#print axioms Erdos64.Planar.Top.T54M.k04t_x0
#print axioms Erdos64.Planar.Top.T54M.t54m_key4
