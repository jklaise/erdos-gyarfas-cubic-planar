/-
Erdős Problem 64 for cubic planar graphs: LcSound, property (A) with the extra node facts (agent R3P, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.LcFail3
public import Erdos64.Planar.L9.LcInvX2

/-!
# Property (A) for the node invariant and the extra facts

`stepA_X`: at a node `k < m.order.length` with `TInv` and `XInv`, some option is offered, none of its failure witnesses
holds, and both invariants hold at the next node.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **Property (A) with the extra facts.** -/
theorem stepA_X (Rl : LmReal H m) (hwf : lmWF m = true) (hwx : lmWX m = true) (hwb : lmWB m = true)
    (hwc : lmWC m = true) (hfc : ∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2)))
    {pre : Prep} (hp : lmPrep m = some pre) {k : ℕ} {s : PS} (h : TInv Rl k s) (hX : XInv m pre s)
    (hk : k < m.order.length) :
    ∃ o ∈ optsOf m pre s k, (∀ code d, chkOneLC m pre k s o (LC.fm code d) = false) ∧
      TInv Rl (k + 1) (nextPS m s k o) ∧ XInv m pre (nextPS m s k o) := by
  obtain ⟨hpij, hpj⟩ := order_bounds hp (m.order[k]) (List.getElem_mem hk)
  by_cases hadj : H.FaceAdj (H.ρ.face (Rl.Df (m.order[k]).1)) (H.ρ.face (Rl.Df (m.order[k]).2))
  · obtain ⟨o, ho, hf, ht, hab⟩ := stepA_adj Rl hwf hwx hwb hwc hp h hk hpij hpj hadj
    refine ⟨o, ho, hf, ht, ?_⟩
    rcases o with _ | ab
    · exact xinv_setNon hX _
    · obtain ⟨l0, l1, l2, l3, e0, -⟩ := hab ab rfl
      have hs1 : SInv Rl (chordPre m s (m.order.getD k (0, 0)) ab) := sinv_chordPre Rl h.sinv _ _
      have hx1 := xinv_chordPre hX (m.order.getD k (0, 0)) ab
      have hx2 := xinv_umerge hwb hs1 hx1 l0 l1
      have hs2 := sinv_umerge Rl hs1 l0 l1 e0
      exact xinv_umerge hwb hs2 hx2 l2 l3
  · exact ⟨none, none_mem_opts hk hfc hadj, none_fail_false hwb h hk (by omega) hpj (by omega) hadj,
      tinv_setNon hwx h hk hpij hpj hadj, xinv_setNon hX _⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.stepA_X
