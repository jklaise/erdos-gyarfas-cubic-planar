/-
Erdős Problem 64 for cubic planar graphs: small facts about the model builder `lmOf` for other agents (agent R3P,
2026-12-11). New file: the builder files are frozen while the production modules compile against them.
-/
module

public import Erdos64.Planar.L9.LmBuildMain

/-!
# Facts about `lmOf`

* `lmOf_K`: the cycle length of every built model is 17.
* `relP_lt`, `fcpOf_le`: a relative f-position is below 17, an f-position entry is at most 17.
* `lmOf_fcp_mem_le`, `lmOf_fcp_le`: every f-position entry of a built model is at most its `K`
  (for the L11 bridge: the entries `p + 1` of positioned faces satisfy `p < K`).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open Erdos64.Planar.Top.R10F.Arr17K (Arr)

theorem lmOf_K (a : Arr) (W : List ℕ) (g : Guide) : (lmOf a W g).K = 17 := rfl

theorem relP_lt (W : List ℕ) (p : ℕ) : relP W p < 17 := Nat.mod_lt _ (by norm_num)

theorem fcpOf_le (a : Arr) (W : List ℕ) (d : FD) : fcpOf a W d ≤ 17 := by
  unfold fcpOf
  cases fdPos a d with
  | none => exact Nat.zero_le _
  | some p => exact Nat.succ_le_of_lt (relP_lt W p)

/-- **Every f-position entry of a built model is at most `K`.** -/
theorem lmOf_fcp_mem_le (a : Arr) (W : List ℕ) (g : Guide) : ∀ q ∈ (lmOf a W g).fcp, q ≤ (lmOf a W g).K := by
  intro q hq
  rw [lmOf_fcp] at hq
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hq
  exact fcpOf_le a W d

/-- **Every f-position entry of a built model is at most `K`** (`getD` form). -/
theorem lmOf_fcp_le (a : Arr) (W : List ℕ) (g : Guide) (i : ℕ) : (lmOf a W g).fcp.getD i 0 ≤ (lmOf a W g).K := by
  rcases Nat.lt_or_ge i (lmOf a W g).fcp.length with h | h
  · rw [getD_eq_getElem' _ _ h]
    exact lmOf_fcp_mem_le a W g _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]
    exact Nat.zero_le _

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lmOf_fcp_le
#print axioms Erdos64.Planar.L9.lmOf_fcp_mem_le
