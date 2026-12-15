/-
Erdős Problem 64 for cubic planar graphs: I-72 for key 21 (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MC21
public import Erdos64.Planar.Top.T54MC21T
public import Erdos64.Planar.Top.T54MK21

/-!
# I-72 for key 21

Key 21 has `chf ≤ 8/3` (`t54m_key21`) and rows `3, 5` (no inner 10-face). The faces before and after the path are
not both 10-faces (`k21f_not1010`, `k21t_not1010`: a 16-cycle), so the block weight is at most `1/6` given `Exc10`:
`8/3 + 1/6 = 17/6 = 17/18 · 3`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **I-72 for key 21** (`CnsI72Key H 21`, the L72 named input), given `Exc10 H`. -/
theorem l72_i72_k21X (H : HK.HKData G) (hE : Exc10 H) : CnsI72Key H 21 := by
  intro d₀ hn c hc m hT
  have hle := t54m_key21 H d₀ (by omega) c hc m hT
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hp : c.T.path.length = 3 := by cases m <;> (rw [hT]; decide)
  have hrow : S1315.rowChkP c.T := by
    cases m
    · rw [hT]; exact t54mdat_21f.1.2.2.2.1
    · rw [hT]; exact t54mdat_21t.1.2.2.2.1
  have hrs : ∀ k < 2, c.T.rowSizes.getD k 0 ≠ 10 := by cases m <;> (rw [hT]; decide)
  have hin : ∀ k, k + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ k) ≠ 10 := by
    intro k hk
    rw [S1315.nbr_len_row c hrow k hk]
    exact hrs k (by omega)
  have hb := block_le H hE d₀ c (by omega) hn1 hin
  have hboth : ¬ (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = 10 ∧
      H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) = 10) := by
    rintro ⟨h1, h2⟩
    cases m
    · exact k21f_not1010 H c (by omega) hT h1 h2
    · exact k21t_not1010 H c (by omega) hT h1 h2
  have hw : wv (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) +
      wv (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) ≤ 1 / 6 := by
    by_cases h1 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = 10
    · rw [wv_zero _ (fun h => hboth ⟨h1, h⟩)]
      have := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)))
      linarith
    · rw [wv_zero _ h1]
      have := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))
      linarith
  unfold CnsI72
  rw [hp]
  rw [hp] at hb hw
  push_cast
  linarith

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.l72_i72_k21X
