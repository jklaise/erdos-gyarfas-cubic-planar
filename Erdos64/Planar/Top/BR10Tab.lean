/-
Erdős Problem 64 for cubic planar graphs: the flat Table 5.4 for the R10 bridge at faces of length 11..128
(agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Glue
public import Erdos64.Planar.Top.T54MTab
public import Erdos64.Planar.Top.T54MKey2B
public import Erdos64.Planar.Top.T54MK15
public import Erdos64.Planar.Top.T54MK31
public import Erdos64.Planar.Top.T54MLink

/-!
# The flat table `uR`

`uR` is T54M's driver table `uW` with the PROVED caps of keys 2 (`t54m_key2`, 8/3), 15 (`t54m_key15X`, 25/6),
16 (`t54m_key16X`, 11/2), 25 (`t54m_key25`, 7/6), 31 (`t54m_key31X`, 11/2) and 36 (`t54m_key36`, 5/3).
`br10_chf`: every cluster of `Π_f` at a face of length `11..128` has `chf ≤ uR (key)`, given the pairs of `cnsSetA`
at that length (`t54m_chf`). `br10_table`: the same as `ChfR10At H n (fun k _ => uR k)` (flat in the R10 ends).
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The flat table (index = key): `uW` with the PROVED caps of keys 2, 15, 16, 25, 31, 36. -/
def uR (k : ℕ) : ℚ := [0, 3 / 2, 8 / 3, 1, 10 / 3, 10 / 3, 4, 11 / 3, 9 / 2, 5, 35 / 6, 2, 8 / 3, 11 / 3, 29 / 6,
  25 / 6, 11 / 2, 20 / 3, 13 / 3, 8 / 3, 23 / 6, 17 / 6, 2, 8 / 3, 9 / 2, 7 / 6, 2, 11 / 3, 19 / 6, 13 / 3, 23 / 6,
  11 / 2, 17 / 3, 19 / 6, 13 / 3, 20 / 3, 5 / 3].getD k 0

theorem uR_eq_uW_aux : ∀ k < 37, (k = 2 ∨ k = 15 ∨ k = 16 ∨ k = 25 ∨ k = 31 ∨ k = 36) ∨ uR k = uW k := by
  decide +kernel

theorem uR_eq_uW (k : ℕ) (hk : k < 37) (h2 : k ≠ 2) (h15 : k ≠ 15) (h16 : k ≠ 16) (h25 : k ≠ 25)
    (h31 : k ≠ 31) (h36 : k ≠ 36) : uR k = uW k := by
  rcases uR_eq_uW_aux k hk with h | h
  · rcases h with h | h | h | h | h | h <;> contradiction
  · exact h

theorem uR_2 : uR 2 = 8 / 3 := by decide +kernel
theorem uR_15 : uR 15 = 25 / 6 := by decide +kernel
theorem uR_16 : uR 16 = 11 / 2 := by decide +kernel
theorem uR_25 : uR 25 = 7 / 6 := by decide +kernel
theorem uR_31 : uR 31 = 11 / 2 := by decide +kernel
theorem uR_36 : uR 36 = 5 / 3 := by decide +kernel

/-- **Table 5.4 with the flat values `uR`** (one cluster), given the pairs of `cnsSetA` at the length of `f`. -/
theorem br10_chf (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128)
    (hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H (H.ρ.faceLen (H.ρ.face d₀)) p.1 p.2)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) : chf H c ≤ uR (keyOf c) := by
  obtain ⟨h1, h36, m, hT⟩ := keyOf_spec c
  by_cases k2 : keyOf c = 2
  · rw [k2] at hT ⊢
    rw [uR_2]
    exact t54m_key2 H (H.ρ.faceLen (H.ρ.face d₀)) rfl hn h128 c hc m hT
  by_cases k15 : keyOf c = 15
  · rw [k15] at hT ⊢
    rw [uR_15]
    exact t54m_key15X H d₀ hn c hc m hT
  by_cases k16 : keyOf c = 16
  · rw [k16] at hT ⊢
    rw [uR_16]
    exact t54m_key16X H d₀ hn c hc m hT
  by_cases k25 : keyOf c = 25
  · rw [k25] at hT ⊢
    rw [uR_25]
    exact t54m_key25 H d₀ hn h128 c hc m hT
  by_cases k31 : keyOf c = 31
  · rw [k31] at hT ⊢
    rw [uR_31]
    exact t54m_key31X H d₀ hn c hc m hT
  by_cases k36 : keyOf c = 36
  · rw [k36] at hT ⊢
    rw [uR_36]
    exact t54m_key36 H d₀ hn h128 c hc m hT
  rw [uR_eq_uW (keyOf c) (by omega) k2 k15 k16 k25 k31 k36]
  exact t54m_chf H d₀ hn h128 hS c hc (keyOf c) m (keyOf_mem_allKeys c) hT

/-- **The flat table at one face length `11 ≤ n ≤ 128`** (`ChfR10At` with `u k v = uR k`), given the pairs of
`cnsSetA` at `n`. -/
theorem br10_table (H : HK.HKData G) (n : ℕ) (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H n p.1 p.2) : ChfR10At H n (fun k _ => uR k) := by
  intro d₀ hd c hc
  have hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀) := by rw [hd]; exact h11
  have h128' : H.ρ.faceLen (H.ρ.face d₀) ≤ 128 := by rw [hd]; exact h128
  have hS' : ∀ p ∈ Tree.cnsSetA, TdxPairAt H (H.ρ.faceLen (H.ρ.face d₀)) p.1 p.2 := by rw [hd]; exact hS
  exact br10_chf H d₀ hn h128' hS' c hc

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.uR_eq_uW
#print axioms Erdos64.Planar.Top.BR10.br10_chf
#print axioms Erdos64.Planar.Top.BR10.br10_table
