/-
Erdős Problem 64 for cubic planar graphs: [HK] item 2.12 (the vertices `y i` are distinct) in the
setting S2.2A (track H2b3; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, item 2.12).
-/
module

public import Erdos64.Planar.HK.S2.Setup5

/-!
# Item 2.12: the vertices `y i` are distinct

In the setting `Pent H d₀` (`Setup5.lean`), the vertices `y 0, …, y 4` are pairwise distinct.

Proof (blueprint 2.12). Consecutive: the face `f₀` of the edge `x₀ x₁` has the walk
`x₁, x₀, y₀, …, y₁` (positions `0, 1, 2, …, m`), with `m + 1 = |f₀|`. If `y₀ = y₁` the positions
`2` and `m` have the same vertex, so `m = 2`, i.e. `|f₀| = 3`, which is excluded.
Distance two: `y₀ = y₂` gives the `4`-cycle `x₀ x₁ x₂ y₀`, excluded by `noU7`.
The other pairs follow by rotation.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open Erdos64.Planar.HK.S2.Setup5

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Item

variable {H : HK.HKData G} {d₀ : G.Dart}

/-- Base case of 2.12, consecutive: `y 0 ≠ y 1`. -/
theorem yv_ne_one (hP : Pent H d₀) : yv H d₀ 0 ≠ yv H d₀ 1 := by
  intro h
  have h3 : 3 ≤ H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) := H.three_le_faceLen _
  have h3' : H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) ≠ 3 := hP.no3 0
  obtain ⟨m, hm⟩ : ∃ m, H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = m + 1 :=
    ⟨H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) - 1, by omega⟩
  have hm2 : m ≠ 2 := by omega
  have hq : H.ρ.fvert (ed H d₀ 0) m = yv H d₀ 1 := fvert_ed_last hm
  have hp : H.ρ.fvert (ed H d₀ 0) 2 = yv H d₀ 0 := fvert_ed_two 0
  have hlt : m < H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) := by omega
  have hlt2 : 2 < H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) := by omega
  have hEq := H.ρ.fvert_injOn (ed H d₀ 0) (H.faceCycle _) hlt2 hlt (hp.trans (h.trans hq.symm))
  exact hm2 hEq.symm

/-- Base case of 2.12, distance two: `y 0 ≠ y 2`, by the `4`-cycle `x 0, x 1, x 2, y 0`. -/
theorem yv_ne_two (hP : Pent H d₀) : yv H d₀ 0 ≠ yv H d₀ 2 := by
  intro h
  have hA : G.Adj (H.ρ.fvert d₀ 2) (yv H d₀ 0) := by
    rw [h]
    exact adj_spoke 2
  have hn : [H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2, yv H d₀ 0].Nodup := by
    have h01 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 := fun e => by
      have := fvert_inj hP (i := 0) (j := 1) (by norm_num) (by norm_num) e
      omega
    have h02 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 := fun e => by
      have := fvert_inj hP (i := 0) (j := 2) (by norm_num) (by norm_num) e
      omega
    have h12 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 2 := fun e => by
      have := fvert_inj hP (i := 1) (j := 2) (by norm_num) (by norm_num) e
      omega
    have hy0 : yv H d₀ 0 ≠ H.ρ.fvert d₀ 0 := y_ne_x0
    have hy1 : yv H d₀ 0 ≠ H.ρ.fvert d₀ 1 := y_ne_x1
    have hy2 : yv H d₀ 0 ≠ H.ρ.fvert d₀ 2 := y_ne_x2 hP
    simp [h01, h02, h12, hy0.symm, hy1.symm, hy2.symm]
  exact noU7_four H adj_01 adj_12 hA (adj_spoke 0).symm hn

/-- The consecutive case for every base index, by rotation. -/
theorem yv_ne_next (hP : Pent H d₀) (j : ℕ) : yv H d₀ j ≠ yv H d₀ (j + 1) := by
  have h := yv_ne_one (pent_fdart hP j)
  rwa [yv_fdart, yv_fdart, Nat.add_zero] at h

/-- The distance-two case for every base index, by rotation. -/
theorem yv_ne_two_gen (hP : Pent H d₀) (j : ℕ) : yv H d₀ j ≠ yv H d₀ (j + 2) := by
  have h := yv_ne_two (pent_fdart hP j)
  rwa [yv_fdart, yv_fdart, Nat.add_zero] at h

/-- **[HK] item 2.12.** In the setting S2.2A, the vertices `y i` (`i < 5`) are pairwise distinct. -/
theorem item212 (hP : Pent H d₀) : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
    yv H d₀ i ≠ yv H d₀ j := by
  have A : ∀ k, yv H d₀ k ≠ yv H d₀ (k + 1) := fun k => yv_ne_next hP k
  have B : ∀ k, yv H d₀ k ≠ yv H d₀ (k + 2) := fun k => yv_ne_two_gen hP k
  have P5 : ∀ k, yv H d₀ (k + 5) = yv H d₀ k := fun k => yv_add_five hP k
  have c01 : yv H d₀ 0 ≠ yv H d₀ 1 := A 0
  have c02 : yv H d₀ 0 ≠ yv H d₀ 2 := B 0
  have c03 : yv H d₀ 0 ≠ yv H d₀ 3 := fun e => (B 3) (by
    rw [show (3 : ℕ) + 2 = 0 + 5 from rfl, P5]
    exact e.symm)
  have c04 : yv H d₀ 0 ≠ yv H d₀ 4 := fun e => (A 4) (by
    rw [show (4 : ℕ) + 1 = 0 + 5 from rfl, P5]
    exact e.symm)
  have c12 : yv H d₀ 1 ≠ yv H d₀ 2 := A 1
  have c13 : yv H d₀ 1 ≠ yv H d₀ 3 := B 1
  have c14 : yv H d₀ 1 ≠ yv H d₀ 4 := fun e => (B 4) (by
    rw [show (4 : ℕ) + 2 = 1 + 5 from rfl, P5]
    exact e.symm)
  have c23 : yv H d₀ 2 ≠ yv H d₀ 3 := A 2
  have c24 : yv H d₀ 2 ≠ yv H d₀ 4 := B 2
  have c34 : yv H d₀ 3 ≠ yv H d₀ 4 := A 3
  intro i j hi hj hne
  interval_cases i <;> interval_cases j <;> first
    | exact absurd rfl hne
    | exact c01 | exact Ne.symm c01
    | exact c02 | exact Ne.symm c02
    | exact c03 | exact Ne.symm c03
    | exact c04 | exact Ne.symm c04
    | exact c12 | exact Ne.symm c12
    | exact c13 | exact Ne.symm c13
    | exact c14 | exact Ne.symm c14
    | exact c23 | exact Ne.symm c23
    | exact c24 | exact Ne.symm c24
    | exact c34 | exact Ne.symm c34

end Item

end Erdos64.Planar.HK.S2
