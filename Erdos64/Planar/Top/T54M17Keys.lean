/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 values for the size-17 pilot: key 4 (S353) at 17, the key-1
class S3c, and key 8 with one end that is not a 9-face (agent T54M, 2026-12-09).
-/
module

public import Erdos64.Planar.Top.T54M18K

/-!
# Table 5.4 values for the size-17 pilot

* `t54m17_key4`: key 4 (S353) at a face of length `17`: `chf ≤ 8/3` (the cap-free `t54m_key4U`, every length
  `≥ 11`).
* `S3cCls`, `t54m_key1C`: key 1 whose two end faces are both `10`-faces or both have length `≥ 11` (CA's class
  S3c): `chf ≤ 4/3` at every length `≥ 11` (driver Y with the class predicate on `cl = min (·) 11`; COMPUTED s37:
  `4/3` at the end classes `(10, 10)` and `(≥ 11, ≥ 11)`).
* `t54m_key8E`, `t54m_key8Et`: key 8 whose end next to the `3`-row beside the `5`-row is not a `9`-face (plain: the
  face before the path; mirror: the face after the path): `chf ≤ 4` at every length `≥ 11` (driver Y with the
  Rule-4(b)/5(b)-off flags of `t54m_key8N` and a predicate on that end only; COMPUTED s37: `13/3` only when that end
  is a `9`-face).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 4 (S353) at length 17**: `chf ≤ 8/3`. -/
theorem t54m17_key4 (H : HK.HKData G) (d₀ : G.Dart) (h17 : H.ρ.faceLen (H.ρ.face d₀) = 17)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 4 m) : chf H c ≤ 8 / 3 :=
  t54m_key4U H d₀ (by omega) c hc m hT

/-- CA's flank class S3c of a key-1 cluster: both end faces are `10`-faces, or both have length at least `11`. -/
def S3cCls (a b : ℕ) : Prop := (a = 10 ∧ b = 10) ∨ (11 ≤ a ∧ 11 ≤ b)

/-- **Key 1 in the class S3c**: `chf ≤ 4/3` at every length `≥ 11`. -/
theorem t54m_key1C (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool) (hT : c.T = Tree.tdxKeyT 1 m)
    (hcls : S3cCls (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)))
      (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) : chf H c ≤ 4 / 3 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 1 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  unfold S3cCls at hcls
  cases m
  · refine chf_driveYU H d₀ hn _ hS c hc 1 false hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [] []
      (fun a b => decide ((a = 10 ∧ b = 10) ∨ (a = 11 ∧ b = 11))) (4 / 3) hlc ?_ ?_ ?_ t54mdat_1f
      (by decide +kernel)
    · intro j _ _ h5
      exact absurd ((t54u_nil_getD j).symm.trans h5) (by decide)
    · intro j _ _ h4 _
      exact absurd ((t54u_nil_getD j).symm.trans h4) (by decide)
    · exact decide_eq_true (by unfold cl; omega)
  · refine chf_driveYU H d₀ hn _ hS c hc 1 true hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [] []
      (fun a b => decide ((a = 10 ∧ b = 10) ∨ (a = 11 ∧ b = 11))) (4 / 3) hlc ?_ ?_ ?_ t54mdat_1t
      (by decide +kernel)
    · intro j _ _ h5
      exact absurd ((t54u_nil_getD j).symm.trans h5) (by decide)
    · intro j _ _ h4 _
      exact absurd ((t54u_nil_getD j).symm.trans h4) (by decide)
    · exact decide_eq_true (by unfold cl; omega)

/-- **Key 8, plain, the face before the path is not a 9-face**: `chf ≤ 4` at every length `≥ 11`. -/
theorem t54m_key8E (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 8 false)
    (h0 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9) : chf H c ≤ 4 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 8 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  refine chf_driveYU H d₀ hn _ hS c hc 8 false hT hcov [3, 5, 6, 3] [true, true, true, true, true]
    [true, true, true, true] [false, false, false, false] [false, true, true, true, false]
    [false, true, true, true, false] (fun _ => 1) [true, false, false, false] [true, false, false, false]
    (fun a _ => decide (a ≠ 9)) 4 hlc ?_ ?_ ?_ t54mdat_8f (by decide +kernel)
  · intro j hj h3 h5
    have hj1 : j = 0 := by
      rcases j with _ | _ | _ | _ | j <;> simp at h5 ⊢
    subst hj1
    exact k8f_r5 H c hn hT
  · intro j hj h3 h4 _
    have hj1 : j = 0 := by
      rcases j with _ | _ | _ | _ | j <;> simp at h4 ⊢
    subst hj1
    exact k8f_r4off H d₀ hn c hc hT
  · exact decide_eq_true (cl_ne _ _ (by norm_num) h0)

/-- **Key 8, mirror, the face after the path is not a 9-face**: `chf ≤ 4` at every length `≥ 11`. -/
theorem t54m_key8Et (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hT : c.T = Tree.tdxKeyT 8 true)
    (hk : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9) : chf H c ≤ 4 := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 8 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  refine chf_driveYU H d₀ hn _ hS c hc 8 true hT hcov [3, 6, 5, 3] [true, true, true, true, true]
    [true, true, true, true] [false, false, false, false] [false, true, true, true, false]
    [false, true, true, true, false] (fun _ => 1) [false, false, false, true] [false, false, false, true]
    (fun _ b => decide (b ≠ 9)) 4 hlc ?_ ?_ ?_ t54mdat_8t (by decide +kernel)
  · intro j hj h3 h5
    have hj1 : j = 3 := by
      rcases j with _ | _ | _ | _ | j <;> simp at h5 ⊢
    subst hj1
    exact k8t_r5 H c hn hT
  · intro j hj h3 h4 _
    have hj1 : j = 3 := by
      rcases j with _ | _ | _ | _ | j <;> simp at h4 ⊢
    subst hj1
    exact k8t_r4off H d₀ hn c hc hT
  · exact decide_eq_true (cl_ne _ _ (by norm_num) hk)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m17_key4
#print axioms Erdos64.Planar.Top.T54M.t54m_key1C
#print axioms Erdos64.Planar.Top.T54M.t54m_key8E
#print axioms Erdos64.Planar.Top.T54M.t54m_key8Et
