/-
Erdős Problem 64 for cubic planar graphs: LcSound, the assembly (agent R3P, 2026-12-11): `LcSoundT4` from the t6
leaf property `T6Leaf`; every other part is proved.
-/
module

public import Erdos64.Planar.L9.LcPrune
public import Erdos64.Planar.L9.LcStepX
public import Erdos64.Planar.L9.LcTree4

/-!
# The assembly

* `T6Leaf H`: at a complete node with the node invariants, no t6 leaf holds (r = 4 only when the leaf names an
  f-label).
* `lcSoundT4_of`: `T6Leaf H → LcSoundT4 H`, by the tree induction `lcRefuted_false4` with the invariant
  `TInv ∧ ∃ pre, lmPrep m = some pre ∧ XInv m pre s`: root (`tinv_root`, `xinv_root`), node step (`stepA_X`), leaves
  (`t7_false`, `t3_false`, `T6Leaf`), prune (`prune_false`).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

/-- **The t6 leaf property** (the remaining part of `LcSoundT4`). -/
def T6Leaf {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : HK.HKData G) : Prop :=
  ∀ (m : LModel) (Rl : LmRealT H m) (pre : Prep) (k : ℕ) (s : PS), lmWF m = true → lmWX m = true →
    lmWB m = true → lmWC m = true → lmPrep m = some pre → TInv Rl.toLmRealS.toLmReal k s → XInv m pre s →
    m.order.length ≤ k → ∀ r vs d, (r = 4 → (vs.any fun x => m.fpos.any fun p => p.1 == x) = true) →
      t6Ok m s r vs d = false

/-- **`LcSoundT4` from the t6 leaf property.** -/
theorem lcSoundT4_of {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : HK.HKData G} (ht6 : T6Leaf H) : LcSoundT4 H := by
  intro m Rl c hwf hwx hwb hwc hfc hf4 h
  refine lcRefuted_false4 (m := m) (c := c)
    (fun k s => TInv Rl.toLmRealS.toLmReal k s ∧ ∃ pre, lmPrep m = some pre ∧ XInv m pre s) ?_ ?_ ?_ ?_ hf4 h
  · intro pre hp
    exact ⟨tinv_root Rl.toLmRealS.toLmReal hwx hwb hp, pre, hp, xinv_root Rl.toLmRealS.toLmReal hwx hwb hp⟩
  · intro pre hp k s hI hk
    obtain ⟨ht, pre', hp', hx⟩ := hI
    have e : pre' = pre := Option.some.inj (hp'.symm.trans hp)
    rw [e] at hx
    obtain ⟨o, ho, hf, ht', hx'⟩ := stepA_X Rl.toLmRealS.toLmReal hwf hwx hwb hwc hfc hp ht hx hk
    exact ⟨o, ho, hf, ht', pre, hp, hx'⟩
  · intro k s hI hk
    obtain ⟨ht, pre, hp, hx⟩ := hI
    exact ⟨t7_false Rl.toLmRealS.toLmReal hwf hwb hwc ht hk, t3_false Rl.toLmRealS.toLmReal hwf hwb hwc ht hk,
      fun r vs d h4 => ht6 m Rl pre k s hwf hwx hwb hwc hp ht hx hk r vs d h4⟩
  · intro pre hp k s hI
    obtain ⟨ht, pre', hp', hx⟩ := hI
    have e : pre' = pre := Option.some.inj (hp'.symm.trans hp)
    rw [e] at hx
    exact prune_false Rl.toLmRealS.toLmReal hwf hwx hwb hwc hp ht hx

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lcSoundT4_of
