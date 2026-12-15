/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 of key 1 with R10 ends (`Key1R10At`) at every face length at
least 11 (agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Glue
public import Erdos64.Planar.Top.T54MDriveY

/-!
# `Key1R10At H n` for every `n ≥ 11`

A key-1 cluster (one 3-face on `f`, path of 2 vertices) with an R10 end has a 10-face as the face across that end
edge (`r10_ne_zero`). T54M's driver with an end-class predicate (`chf_driveY`, `T54MDriveY.lean`; no Rule 4(b) or
5(b) flags, link cap 1) gives `chf ≤ 7/5` on the end classes with at least one end face of length 10, and
`chf ≤ 4/3` when both end faces have length 10 (`decide +kernel` on the type data of key 1, `t54mdat_1f`,
`t54mdat_1t`). Hence `br10_key1R10 : Key1R10At H n` for every `n ≥ 11`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The end classes with at least one end face of length 10. -/
def cls10One (a b : ℕ) : Bool := a == 10 || b == 10

/-- The end classes with both end faces of length 10. -/
def cls10Two (a b : ℕ) : Bool := a == 10 && b == 10

theorem k1_finOne : FinY [3] [true, true] [true] [false] [false, true, true, false, false]
    [false, true, true, false, false] (fun _ => 1) [false] [false] cls10One (7 / 5) := by
  decide +kernel

theorem k1_finTwo : FinY [3] [true, true] [true] [false] [false, true, true, false, false]
    [false, true, true, false, false] (fun _ => 1) [false] [false] cls10Two (4 / 3) := by
  decide +kernel

/-- **The key-1 driver with an end-class predicate** (both orientations have the same data). -/
theorem k1_drive (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool) (hT : c.T = Tree.tdxKeyT 1 m)
    (cls : ℕ → ℕ → Bool) (u : ℚ)
    (hcls : cls (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
      (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) = true)
    (hf : FinY [3] [true, true] [true] [false] [false, true, true, false, false]
      [false, true, true, false, false] (fun _ => 1) [false] [false] cls u) :
    chf H c ≤ u := by
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov := hcovB (H := H) (f := H.ρ.face d₀) 1 (by norm_num) (by norm_num) (by norm_num)
  have hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ (fun _ => (1 : ℚ)) i :=
    fun i _ => S1315.lnk_le_one H _
  have hw : ¬ ∃ s, ([false] : List Bool).getD s false = true := by
    rintro ⟨s, hs⟩
    rcases s with _ | s <;> simp at hs
  have hr : ∀ j, ([false] : List Bool).getD j false ≠ true := by
    intro j
    rcases j with _ | j <;> simp
  cases m
  · exact chf_driveY H d₀ hn _ hS c hc 1 false hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [false] [false] cls u
      (fun h => absurd h hw) hlc (fun j _ _ h => absurd h (hr j)) (fun j _ _ h _ => absurd h (hr j)) hcls
      t54mdat_1f hf
  · exact chf_driveY H d₀ hn _ hS c hc 1 true hT hcov [3] [true, true] [true] [false]
      [false, true, true, false, false] [false, true, true, false, false] (fun _ => 1) [false] [false] cls u
      (fun h => absurd h hw) hlc (fun j _ _ h => absurd h (hr j)) (fun j _ _ h _ => absurd h (hr j)) hcls
      t54mdat_1t hf

/-- An R10 end is an end face of length 10. -/
theorem len10_of_rInd (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (j : ℕ)
    (h : rInd H (H.ρ.fdart c.d₀ j).symm = 1) : H.ρ.faceLen (H.ρ.nbr c.d₀ j) = 10 := by
  unfold rInd at h
  by_cases h0 : r10 H (H.ρ.fdart c.d₀ j).symm = 0
  · rw [if_pos h0] at h
    omega
  · exact (r10_ne_zero H h0).1

/-- **`Key1R10At H n` at every face length `n ≥ 11`** (PROVED): a key-1 cluster of `Π_f` with one R10 end has
`chf ≤ 7/5`, with two `chf ≤ 4/3`. -/
theorem br10_key1R10 (H : HK.HKData G) (n : ℕ) (h11 : 11 ≤ n) : Key1R10At H n := by
  intro d₀ hd c hc hk h1
  obtain ⟨-, -, m, hT⟩ := keyOf_spec c
  rw [hk] at hT
  have hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀) := by rw [hd]; exact h11
  have hb1 := rInd_le_one H (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm
  have ha1 := rInd_le_one H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
  have hnR : nR c = rInd H (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm +
      rInd H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm := rfl
  by_cases h2 : nR c = 1
  · rw [if_pos h2]
    have hcls : cls10One (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) = true := by
      rcases (by omega : rInd H (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm = 1 ∨
          rInd H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm = 1) with h | h
      · rw [len10_of_rInd H c _ h]
        simp [cls10One, cl]
      · rw [len10_of_rInd H c _ h]
        simp [cls10One, cl]
    exact k1_drive H d₀ hn c hc m hT cls10One (7 / 5) hcls k1_finOne
  · rw [if_neg h2]
    have hb := len10_of_rInd H c _ (show rInd H (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm = 1 by
      omega)
    have ha := len10_of_rInd H c _ (show rInd H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm = 1 by omega)
    have hcls : cls10Two (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))))
        (cl (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))) = true := by
      rw [hb, ha]
      decide
    exact k1_drive H d₀ hn c hc m hT cls10Two (4 / 3) hcls k1_finTwo

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.k1_finOne
#print axioms Erdos64.Planar.Top.BR10.k1_finTwo
#print axioms Erdos64.Planar.Top.BR10.k1_drive
#print axioms Erdos64.Planar.Top.BR10.len10_of_rInd
#print axioms Erdos64.Planar.Top.BR10.br10_key1R10
