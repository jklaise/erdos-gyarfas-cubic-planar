/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 at faces of length 11 to 128 for all 36 keys (weaker values
`uW`), and the table at length 20 with the named input for key 2 (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MKeysA
public import Erdos64.Planar.Top.T54MKeysB
public import Erdos64.Planar.Top.T54MKeysC
public import Erdos64.Planar.Top.Brg2024

/-!
# The per-key table `uW` at a face of length `11..128`

* `t54m_chf`, `t54m_table`: every cluster of `Π_f` of key `k` has `chf ≤ uW k`, given the pairs of `cnsSetA` at
  the length of `f` (PROVED: the driver `chf_driveW` for the 72 oriented types).
* `T54MKey2At20` (named input, OPEN): every cluster of `Π_f` of key `2` at a face of length `20` has
  `chf ≤ 8/3` (the Table 5.4 value). The driver gives `17/6`; the IP at `20` needs `8/3` (COMPUTED, `T54M`
  memo). Attempt: the only configuration above `8/3` has a 3-face on the top edge of the 5-face next to the end face
  `X0 = 9` (Rule 5(b)); then the cluster is contained in a cluster of type `hk21` and is not in `Π_f`.
* `u20`, `t54m_table20`: the table at `20` with key `2` at `8/3`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Table 5.4 per key with the values `uW`** (one cluster). -/
theorem t54m_chf (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128)
    (hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H (H.ρ.faceLen (H.ρ.face d₀)) p.1 p.2)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (k : ℕ) (m : Bool) (hk : k ∈ allKeys)
    (hT : c.T = Tree.tdxKeyT k m) : chf H c ≤ uW k := by
  obtain ⟨h1, h36⟩ := allKeys_range k hk
  interval_cases k
  · exact t54m_k1 H d₀ hn h128 hS c hc m hT
  · exact t54m_k2 H d₀ hn h128 hS c hc m hT
  · exact t54m_k3 H d₀ hn h128 hS c hc m hT
  · exact t54m_k4 H d₀ hn h128 hS c hc m hT
  · exact t54m_k5 H d₀ hn h128 hS c hc m hT
  · exact t54m_k6 H d₀ hn h128 hS c hc m hT
  · exact t54m_k7 H d₀ hn h128 hS c hc m hT
  · exact t54m_k8 H d₀ hn h128 hS c hc m hT
  · exact t54m_k9 H d₀ hn h128 hS c hc m hT
  · exact t54m_k10 H d₀ hn h128 hS c hc m hT
  · exact t54m_k11 H d₀ hn h128 hS c hc m hT
  · exact t54m_k12 H d₀ hn h128 hS c hc m hT
  · exact t54m_k13 H d₀ hn h128 hS c hc m hT
  · exact t54m_k14 H d₀ hn h128 hS c hc m hT
  · exact t54m_k15 H d₀ hn h128 hS c hc m hT
  · exact t54m_k16 H d₀ hn h128 hS c hc m hT
  · exact t54m_k17 H d₀ hn h128 hS c hc m hT
  · exact t54m_k18 H d₀ hn h128 hS c hc m hT
  · exact t54m_k19 H d₀ hn h128 hS c hc m hT
  · exact t54m_k20 H d₀ hn h128 hS c hc m hT
  · exact t54m_k21 H d₀ hn h128 hS c hc m hT
  · exact t54m_k22 H d₀ hn h128 hS c hc m hT
  · exact t54m_k23 H d₀ hn h128 hS c hc m hT
  · exact t54m_k24 H d₀ hn h128 hS c hc m hT
  · exact t54m_k25 H d₀ hn h128 hS c hc m hT
  · exact t54m_k26 H d₀ hn h128 hS c hc m hT
  · exact t54m_k27 H d₀ hn h128 hS c hc m hT
  · exact t54m_k28 H d₀ hn h128 hS c hc m hT
  · exact t54m_k29 H d₀ hn h128 hS c hc m hT
  · exact t54m_k30 H d₀ hn h128 hS c hc m hT
  · exact t54m_k31 H d₀ hn h128 hS c hc m hT
  · exact t54m_k32 H d₀ hn h128 hS c hc m hT
  · exact t54m_k33 H d₀ hn h128 hS c hc m hT
  · exact t54m_k34 H d₀ hn h128 hS c hc m hT
  · exact t54m_k35 H d₀ hn h128 hS c hc m hT
  · exact t54m_k36 H d₀ hn h128 hS c hc m hT

/-- **Table 5.4 at one face length `11 ≤ n ≤ 128` with the values `uW`**, given the pairs of `cnsSetA` at `n`. -/
theorem t54m_table (H : HK.HKData G) (n : ℕ) (h11 : 11 ≤ n) (h128 : n ≤ 128)
    (hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H n p.1 p.2) : ChfTableAt H n allKeys uW := by
  intro d₀ hd c hc k m hk hT
  have hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀) := by rw [hd]; exact h11
  have h128' : H.ρ.faceLen (H.ρ.face d₀) ≤ 128 := by rw [hd]; exact h128
  have hS' : ∀ p ∈ Tree.cnsSetA, TdxPairAt H (H.ρ.faceLen (H.ρ.face d₀)) p.1 p.2 := by rw [hd]; exact hS
  exact t54m_chf H d₀ hn h128' hS' c hc k m hk hT

/-- **Named input (OPEN): Table 5.4 for key 2 at faces of length 20.** Every cluster of `Π_f` of key `2` (both
orientations) at a face `f` of length `20` has `chf H c ≤ 8/3`. -/
def T54MKey2At20 (H : HK.HKData G) : Prop := ChfTableAt H 20 [2] (fun _ => 8 / 3)

/-- The table at length `20`: `uW` with key `2` at `8/3`. -/
def u20 (k : ℕ) : ℚ := if k = 2 then 8 / 3 else uW k

/-- **Table 5.4 at length 20** from the pairs at `20` and the named input for key `2`. -/
theorem t54m_table20 (H : HK.HKData G) (hS : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 20 p.1 p.2)
    (hK2 : T54MKey2At20 H) : ChfTableAt H 20 allKeys u20 := by
  intro d₀ hd c hc k m hk hT
  unfold u20
  by_cases h2 : k = 2
  · rw [if_pos h2]
    subst h2
    exact hK2 d₀ hd c hc 2 m (List.mem_singleton.2 rfl) hT
  · rw [if_neg h2]
    exact t54m_table H 20 (by norm_num) (by norm_num) hS d₀ hd c hc k m hk hT

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_chf
#print axioms Erdos64.Planar.Top.T54M.t54m_table
#print axioms Erdos64.Planar.Top.T54M.t54m_table20
