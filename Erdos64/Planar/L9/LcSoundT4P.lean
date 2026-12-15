/-
Erdős Problem 64 for cubic planar graphs: LcSound, the t6 leaf property and the fixed target `LcSoundT4`
(agent R3P, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.LcSound4
public import Erdos64.Planar.L9.LcT6e5

/-!
# The t6 leaves and `LcSoundT4`

* `t6Leaf`: `T6Leaf H`: rule r = 1 (`t6_path_false`); for the closed rules the setup (`closed_setup`) and the rules
  r = 3 (`t6_r3_false`), r = 4 with an f-label (`t6_r4_false`), r = 5 (`t6_r5_false`); other `r` fail by definition.
* `lcSoundT4`: **`LcSoundT4 H`** for every `H`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

/-- **The t6 leaf property.** -/
theorem t6Leaf {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : HK.HKData G) : T6Leaf H := by
  intro m Rl pre k s hwf hwx hwb hwc hp h hX hk r vs d h4
  by_cases hr1 : r = 1
  · subst hr1
    exact t6_path_false Rl.toLmRealS.toLmReal hwf hwb hwc h hX hk vs d
  rw [Bool.eq_false_iff]
  intro ht
  unfold t6Ok at ht
  rw [if_neg (by simpa using hr1)] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨⟨⟨⟨hn3, hnd⟩, hone⟩, hlink⟩, hcl⟩ := ht
  obtain ⟨dU, hS⟩ := closed_setup Rl.toLmRealS.toLmReal hwf hwb hwc h hX hk hn3 (nodupN_nodup hnd) hone hlink
  by_cases r3 : r = 3
  · subst r3
    rw [t6_r3_false Rl.toLmRealS hwf hwb hwc h hS d] at hcl
    cases hcl
  by_cases r4 : r = 4
  · subst r4
    obtain ⟨x, hx, hxf⟩ := List.any_eq_true.1 (h4 rfl)
    obtain ⟨q, hq, hqx⟩ := List.any_eq_true.1 hxf
    rw [beq_iff_eq] at hqx
    have hxq : (x, q.2) ∈ m.fpos := by rw [← hqx]; exact hq
    have hmem : fnd s x ∈ vs.map (fnd s) := List.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨t0, ht0, he⟩ := List.mem_iff_getElem.1 hmem
    have hg : (vs.map (fnd s)).getD t0 0 = fnd s x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht0, Option.getD_some, he]
    have hf0 : pg 7 s.fl ((vs.map (fnd s)).getD t0 0) ≠ 0 := by
      rw [hg]
      exact hX.flC x q.2 hxq
    rw [t6_r4_false Rl hwf hwx hwb h hX hS d ht0 hf0] at hcl
    cases hcl
  by_cases r5 : r = 5
  · subst r5
    rw [t6_r5_false Rl.toLmRealS.toLmReal hwb h hX hk hS d] at hcl
    cases hcl
  unfold t6Closed at hcl
  dsimp only at hcl
  rw [if_neg (by simpa using r3), if_neg (by simpa using r4), if_neg (by simpa using r5)] at hcl
  cases hcl

/-- **The fixed target**: every accepted certificate with the r = 4 condition refutes every realisation. -/
theorem lcSoundT4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : HK.HKData G) : LcSoundT4 H :=
  lcSoundT4_of (t6Leaf H)

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lcSoundT4
