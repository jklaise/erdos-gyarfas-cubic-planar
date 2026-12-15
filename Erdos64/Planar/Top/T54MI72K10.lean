/-
Erdős Problem 64 for cubic planar graphs: I-72 for key 10 (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MK10F
public import Erdos64.Planar.Top.T54MK31

/-!
# I-72 for key 10

Key 10 has `chf ≤ 16/3` (`t54m_key10`, both orientations, every length `≥ 11`) and rows `6, 3, 6, 5, 3` (no inner
10-face), so the block weight is at most `1/6 + 1/6` given `Exc10 H` (`block_le`): `16/3 + 1/3 = 17/3 = 17/18 · 6`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **I-72 for key 10** (`CnsI72Key H 10`, the L72 named input), given `Exc10 H`. -/
theorem l72_i72_k10X (H : HK.HKData G) (hE : Exc10 H) : CnsI72Key H 10 := by
  intro d₀ hn c hc m hT
  have hle := t54m_key10 H d₀ (by omega) c hc m hT
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hp : c.T.path.length = 6 := by cases m <;> (rw [hT]; decide)
  have hrow : S1315.rowChkP c.T := by
    cases m
    · rw [hT]; exact t54mdat_10f.1.2.2.2.1
    · rw [hT]; exact t54mdat_10t.1.2.2.2.1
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

#print axioms Erdos64.Planar.Top.T54M.l72_i72_k10X
