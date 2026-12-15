/-
Erdős Problem 64 for cubic planar graphs: LcSound, the node invariant `TInv` (agent R3P, 2026-12-11): the class
invariant, the `ch` invariant, the relation fields, and the decided pairs; kept by true identifications and by the
no-chord step of a non-adjacent pair.
-/
module

public import Erdos64.Planar.L9.LcGraph
public import Erdos64.Planar.L9.LcInv
public import Erdos64.Planar.L9.LcCh
public import Erdos64.Planar.L9.LcTree
public import Erdos64.Planar.L9.LcBase

/-!
# The node invariant

`TInv Rl k s`, at node `k` with state `s`:
* `sinv`, `chinv`: part 1 and the L11 invariant;
* `relN`: a no-chord bit names two non-adjacent faces;
* `relE`: an edge slot `(i, j)` names two labels such that every label of face `i` on face `j` is in one of their
  classes;
* `dec`: for a pair of faces that is not waiting at or after node `k`, labels with one image are in one class.

`fnd_umerge_eq`: identifications keep equal classes equal; `tinv_umerge`: a true identification keeps `TInv`;
`tinv_setNon`: the no-chord step of a non-adjacent pair keeps it at the next node.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **The node invariant.** -/
structure TInv (Rl : LmReal H m) (k : ℕ) (s : PS) : Prop where
  sinv : SInv Rl s
  chinv : ChInv Rl s
  relN : ∀ i j, i < m.faces.length → j < m.faces.length → s.relN.testBit (i * 16 + j) = true →
    ¬ H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))
  relE : ∀ i j, i < m.faces.length → j < m.faces.length → pg 14 s.relE (i * 16 + j) ≠ 0 →
    pg 14 s.relE (i * 16 + j) % 128 - 1 < m.nl ∧ pg 14 s.relE (i * 16 + j) / 128 - 1 < m.nl ∧
    ∀ r ∈ m.faces.getD i [], Rl.psi r ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) →
      fnd s r = fnd s (pg 14 s.relE (i * 16 + j) % 128 - 1) ∨
        fnd s r = fnd s (pg 14 s.relE (i * 16 + j) / 128 - 1)
  dec : ∀ i j, i < j → j < m.faces.length → (i, j) ∉ m.order.drop k →
    ∀ x ∈ m.faces.getD i [], ∀ y ∈ m.faces.getD j [], Rl.psi x = Rl.psi y → fnd s x = fnd s y

/-- Identifications keep equal classes equal. -/
theorem fnd_umerge_eq {s : PS} (hu : UFInv s.par m.nl) (hN : m.nl ≤ 128) {a b x y : ℕ} (ha : a < m.nl)
    (hb : b < m.nl) (hx : x < m.nl) (hy : y < m.nl) (h : fnd s x = fnd s y) :
    fnd (umerge s a b) x = fnd (umerge s a b) y := by
  obtain ⟨-, hf⟩ := fnd_umerge hu hN ha hb
  rw [hf x hx, hf y hy, h]

theorem umerge_relN (s : PS) (a b : ℕ) : (umerge s a b).relN = s.relN := by
  unfold umerge
  dsimp only
  split <;> rfl

theorem umerge_relE (s : PS) (a b : ℕ) : (umerge s a b).relE = s.relE := by
  unfold umerge
  dsimp only
  split <;> rfl

/-- **A true identification keeps the node invariant.** -/
theorem tinv_umerge (hwb : lmWB m = true) {Rl : LmReal H m} {k : ℕ} {s : PS} (h : TInv Rl k s) {a b : ℕ}
    (ha : a < m.nl) (hb : b < m.nl) (hpsi : Rl.psi a = Rl.psi b) : TInv Rl k (umerge s a b) := by
  have hN : m.nl ≤ 128 := by have := h.sinv.nl; omega
  have keep : ∀ x y, x < m.nl → y < m.nl → fnd s x = fnd s y → fnd (umerge s a b) x = fnd (umerge s a b) y :=
    fun x y hx hy hxy => fnd_umerge_eq h.sinv.uf hN ha hb hx hy hxy
  refine ⟨sinv_umerge Rl h.sinv ha hb hpsi, chInv_umerge Rl h.chinv a b, ?_, ?_, ?_⟩
  · intro i j hi hj hbit
    rw [umerge_relN] at hbit
    exact h.relN i j hi hj hbit
  · intro i j hi hj hne
    rw [umerge_relE] at hne ⊢
    obtain ⟨h0, h1, h2⟩ := h.relE i j hi hj hne
    refine ⟨h0, h1, fun r hr hrj => ?_⟩
    rcases h2 r hr hrj with e | e
    · exact Or.inl (keep _ _ (lab_lt hwb hr) h0 e)
    · exact Or.inr (keep _ _ (lab_lt hwb hr) h1 e)
  · intro i j hij hj hd x hx y hy hxy
    exact keep x y (lab_lt hwb hx) (lab_lt hwb hy) (h.dec i j hij hj hd x hx y hy hxy)

theorem setNon_par (s : PS) (p : ℕ × ℕ) : (setNon s p).par = s.par := rfl
theorem setNon_relE (s : PS) (p : ℕ × ℕ) : (setNon s p).relE = s.relE := rfl
theorem fnd_setNon (s : PS) (p : ℕ × ℕ) (x : ℕ) : fnd (setNon s p) x = fnd s x := rfl

theorem testBit_or_shl {x a b : ℕ} (h : (x ||| (1 <<< a)).testBit b = true) : x.testBit b = true ∨ a = b := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl h
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    exact Or.inr (of_decide_eq_true h)

theorem not_mem_drop_succ {l : List (ℕ × ℕ)} {k : ℕ} (hk : k < l.length) {q : ℕ × ℕ}
    (h : q ∉ l.drop (k + 1)) (hq : q ≠ l[k]) : q ∉ l.drop k := by
  rw [List.drop_eq_getElem_cons hk]
  simp only [List.mem_cons, not_or]
  exact ⟨hq, h⟩

/-- **The no-chord step of a non-adjacent pair keeps the invariant at the next node.** -/
theorem tinv_setNon (hwx : lmWX m = true) {Rl : LmReal H m} {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hk : k < m.order.length) (hpij : (m.order[k]).1 < (m.order[k]).2) (hpj : (m.order[k]).2 < m.faces.length)
    (hna : ¬ H.FaceAdj (H.ρ.face (Rl.Df (m.order[k]).1)) (H.ρ.face (Rl.Df (m.order[k]).2))) :
    TInv Rl (k + 1) (setNon s (m.order.getD k (0, 0))) := by
  have hnf : m.faces.length ≤ 16 := (lmWX_parts hwx).1
  have hget : m.order.getD k (0, 0) = m.order[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [hget]
  refine ⟨sinv_setNon Rl h.sinv _, h.chinv, ?_, h.relE, ?_⟩
  · intro i j hi hj hbit
    rcases testBit_or_shl hbit with hb | he
    · exact h.relN i j hi hj hb
    · have hi' : i = (m.order[k]).1 := by omega
      have hj' : j = (m.order[k]).2 := by omega
      rw [hi', hj']
      exact hna
  · intro i j hij hj hd x hx y hy hxy
    by_cases hq : (i, j) = m.order[k]
    · exfalso
      have hi : i < m.faces.length := by omega
      apply hna
      rw [← hq]
      exact adj_of_common Rl hi hj (by omega) hx hy hxy
    · exact h.dec i j hij hj (not_mem_drop_succ hk hd hq) x hx y hy hxy

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.tinv_umerge
#print axioms Erdos64.Planar.L9.tinv_setNon
