/-
Erdős Problem 64 for cubic planar graphs: the r = 4 condition on certificates and the target `LcSoundT4` (agent R3P,
2026-12-11).

The checker's closed-cycle rule r = 4 (`LcCert.t6Closed`) also accepts a cycle with no f-vertex, and that case is not
a contradiction. `lcF4` asks every r = 4 leaf to name an f-label of the model, which makes the f-vertex list of the
cycle non-empty. `LcSoundT4` is `LcSoundT` with this condition.
-/
module

public import Erdos64.Planar.L9.LmRealT

/-!
# The r = 4 condition

* `lcF4 m c`: every leaf `.t6 4 vs _` of `c` has an element of `vs` that is an f-label of `m`.
* `lcF4_node`, `lcF4L_nil`, `lcF4L_cons`, `lcF4L_append`, `lcF4L_append_true`, `lcF4L_one_true`, `lcF4_node_true`:
  the assembly of `lcF4` from blocks (as in the production modules: `LC.node CH`, `CH = K ++ [LC.node CH'] ++ ...`).
* `LcSoundT4 H`: the target.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

mutual
/-- **The r = 4 condition** on a certificate tree. -/
def lcF4 (m : LModel) : LC → Bool
  | .node ch => lcF4L m ch
  | .t6 r vs _ => r != 4 || vs.any (fun x => m.fpos.any (fun p => p.1 == x))
  | .fm _ _ => true
  | .t7 _ _ => true
  | .t3 _ _ _ => true
  | .pr => true

/-- The r = 4 condition on a list of kids. -/
def lcF4L (m : LModel) : List LC → Bool
  | [] => true
  | c :: cs => lcF4 m c && lcF4L m cs
end

theorem lcF4_node (m : LModel) (ch : List LC) : lcF4 m (LC.node ch) = lcF4L m ch := by
  rw [lcF4]

theorem lcF4L_nil (m : LModel) : lcF4L m [] = true := by
  rw [lcF4L]

theorem lcF4L_cons (m : LModel) (c : LC) (cs : List LC) : lcF4L m (c :: cs) = (lcF4 m c && lcF4L m cs) := by
  rw [lcF4L]

theorem lcF4L_append (m : LModel) : ∀ (l1 l2 : List LC), lcF4L m (l1 ++ l2) = (lcF4L m l1 && lcF4L m l2)
  | [], l2 => by rw [List.nil_append, lcF4L_nil, Bool.true_and]
  | c :: l1, l2 => by rw [List.cons_append, lcF4L_cons, lcF4L_cons, lcF4L_append m l1 l2, Bool.and_assoc]

theorem lcF4L_append_true {m : LModel} {l1 l2 : List LC} (h1 : lcF4L m l1 = true) (h2 : lcF4L m l2 = true) :
    lcF4L m (l1 ++ l2) = true := by
  rw [lcF4L_append, h1, h2, Bool.true_and]

theorem lcF4L_one_true {m : LModel} {c : LC} (h : lcF4 m c = true) : lcF4L m [c] = true := by
  rw [lcF4L_cons, lcF4L_nil, h, Bool.true_and]

theorem lcF4_node_true {m : LModel} {ch : List LC} (h : lcF4L m ch = true) : lcF4 m (LC.node ch) = true := by
  rw [lcF4_node, h]

/-- **The fixed target** (replaces `LcSoundT`; coordinator 12-11 06:2x). -/
def LcSoundT4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : HK.HKData G) : Prop :=
  ∀ (m : LModel) (Rl : LmRealT H m) (c : LC), lmWF m = true → lmWX m = true → lmWB m = true → lmWC m = true →
    (∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2))) → lcF4 m c = true →
      lcRefuted m c = true → False

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lcF4L_append
#print axioms Erdos64.Planar.L9.lcF4_node_true
