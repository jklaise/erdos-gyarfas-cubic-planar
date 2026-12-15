/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 at length 10 (`ChfTable10`, the named input of
`R10F.exc10_of'`) (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M10Keys
public import Erdos64.Planar.Top.R10FTList10

/-!
# `ChfTable10 H`

Every cluster of `Π_f` at a face of length 10 has a key of `allowed10` (`R10F.tList10_proved`). For each such key the
bound of `T54M10Keys.lean` is the value `u10 (v10 c)`: key 1 `4/3` with a flank of length 10 (`v10 = 1`) and `6/5`
without (`v10 = 37`); keys 2, 3, 4, 5, 8, 11, 12, 21, 26: `7/3, 1, 8/3, 10/3, 4, 2, 8/3, 8/3, 2`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Table 5.4 at length 10** (`R10F.ChfTable10 H`). -/
theorem chfTable10_proved (H : HK.HKData G) : R10F.ChfTable10 H := by
  intro d₀ hn c hc
  have hk := R10F.tList10_proved H (H.ρ.face d₀) hn c
  obtain ⟨-, -, m, hT⟩ := keyOf_spec c
  have hne1 : ∀ j, j ≠ 1 → keyOf c = j → R10F.v10 c = j := by
    intro j hj h
    unfold R10F.v10
    rw [if_neg (fun h' => hj (h.symm.trans h'.1)), h]
  simp only [R10F.allowed10, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h
  · -- key 1
    rw [h] at hT
    by_cases hF : R10F.Flank10 c
    · have hv : R10F.v10 c = 1 := by
        unfold R10F.v10
        rw [if_neg (fun h' => h'.2 hF), h]
      rw [hv, show R10F.u10 1 = 4 / 3 from rfl]
      exact t54m10_key1 H d₀ hn c hc m hT
    · have hv : R10F.v10 c = 37 := by
        unfold R10F.v10
        rw [if_pos ⟨h, hF⟩]
      rw [hv, show R10F.u10 37 = 6 / 5 from rfl]
      exact t54m10_key1n H d₀ hn c hc m hT (fun e => hF (Or.inr e)) (fun e => hF (Or.inl e))
  · rw [h] at hT
    rw [hne1 2 (by norm_num) h, show R10F.u10 2 = 7 / 3 from rfl]
    exact t54m10_key2 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 3 (by norm_num) h, show R10F.u10 3 = 1 from rfl]
    exact t54m10_key3 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 4 (by norm_num) h, show R10F.u10 4 = 8 / 3 from rfl]
    exact t54m10_key4 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 5 (by norm_num) h, show R10F.u10 5 = 10 / 3 from rfl]
    exact t54m10_key5 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 8 (by norm_num) h, show R10F.u10 8 = 4 from rfl]
    exact t54m10_key8 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 11 (by norm_num) h, show R10F.u10 11 = 2 from rfl]
    exact t54m10_key11 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 12 (by norm_num) h, show R10F.u10 12 = 8 / 3 from rfl]
    exact t54m10_key12 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 21 (by norm_num) h, show R10F.u10 21 = 8 / 3 from rfl]
    exact t54m10_key21 H d₀ hn c hc m hT
  · rw [h] at hT
    rw [hne1 26 (by norm_num) h, show R10F.u10 26 = 2 from rfl]
    exact t54m10_key26 H d₀ hn c hc m hT

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.chfTable10_proved
