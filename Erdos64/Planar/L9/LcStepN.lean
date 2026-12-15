/-
Erdős Problem 64 for cubic planar graphs: LcSound, the node step for a non-adjacent pair (agent R3P, 2026-12-11):
the no-chord option is offered, its failure witness is rejected, and the invariant holds at the next node.
-/
module

public import Erdos64.Planar.L9.LcInvT

/-!
# The no-chord step

* `order_getD`: the pair at node `k`.
* `none_mem_opts`: a pair that is not a forced chord offers the no-chord option.
* `none_fail_false`: the failure witness `fm 0` of the no-chord option is false for a non-adjacent pair.
* `stepA_none`: property (A) of the tree induction for a non-adjacent pair.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem order_getD {k : ℕ} (hk : k < m.order.length) : m.order.getD k (0, 0) = m.order[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem none_mem_opts {Rl : LmReal H m} {pre : Prep} {s : PS} {k : ℕ} (hk : k < m.order.length)
    (hfc : ∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2)))
    (hna : ¬ H.FaceAdj (H.ρ.face (Rl.Df (m.order[k]).1)) (H.ρ.face (Rl.Df (m.order[k]).2))) :
    none ∈ optsOf m pre s k := by
  unfold optsOf
  dsimp only
  rw [order_getD hk]
  have hnf : m.forcedCh.contains m.order[k] = false := by
    rcases hc : m.forcedCh.contains m.order[k] with _ | _
    · rfl
    · exact absurd (hfc _ (List.contains_iff_mem.1 hc)) hna
  rw [hnf]
  simp

theorem none_fail_false (hwb : lmWB m = true) {Rl : LmReal H m} {pre : Prep} {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hk : k < m.order.length) (hpi : (m.order[k]).1 < m.faces.length) (hpj : (m.order[k]).2 < m.faces.length)
    (hne : (m.order[k]).1 ≠ (m.order[k]).2)
    (hna : ¬ H.FaceAdj (H.ρ.face (Rl.Df (m.order[k]).1)) (H.ρ.face (Rl.Df (m.order[k]).2))) :
    ∀ code d, chkOneLC m pre k s none (LC.fm code d) = false := by
  intro code d
  rw [← Bool.not_eq_true]
  intro hc
  simp only [chkOneLC, order_getD hk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hc
  have h1' : d.getD 0 0 ∈ m.faces.getD (m.order[k]).1 [] := List.contains_iff_mem.1 h1
  have h2' : d.getD 1 0 ∈ m.faces.getD (m.order[k]).2 [] := List.contains_iff_mem.1 h2
  have hpsi := h.sinv.cls _ (lab_lt hwb h1') _ (lab_lt hwb h2') h3
  exact hna (adj_of_common Rl hpi hpj hne h1' h2' hpsi)

/-- **Property (A) for a non-adjacent pair.** -/
theorem stepA_none (hwx : lmWX m = true) (hwb : lmWB m = true) {Rl : LmReal H m} {pre : Prep}
    (hfc : ∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2)))
    {k : ℕ} {s : PS} (h : TInv Rl k s) (hk : k < m.order.length) (hpij : (m.order[k]).1 < (m.order[k]).2)
    (hpj : (m.order[k]).2 < m.faces.length)
    (hna : ¬ H.FaceAdj (H.ρ.face (Rl.Df (m.order[k]).1)) (H.ρ.face (Rl.Df (m.order[k]).2))) :
    ∃ o ∈ optsOf m pre s k, (∀ code d, chkOneLC m pre k s o (LC.fm code d) = false) ∧
      TInv Rl (k + 1) (nextPS m s k o) :=
  ⟨none, none_mem_opts hk hfc hna,
    none_fail_false hwb h hk (by omega) hpj (by omega) hna, tinv_setNon hwx h hk hpij hpj hna⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.stepA_none
