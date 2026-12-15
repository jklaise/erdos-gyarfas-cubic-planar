/-
Erdős Problem 64 for cubic planar graphs: production base of the L9 certificates (agent R3P, 2026-12-10): the shared
`DecidableEq LModel`, the base model `preOf`, and the split of a certificate at branch nodes (each part of the kids of
a node is checked in its own module; the parts are joined here).
-/
module

public import Erdos64.Planar.L9.LcCert
public import Erdos64.Planar.L9.LmModel

/-!
# Certificate production: shared base and split at branch nodes

* `deriving instance DecidableEq for LModel` (once, for every replay module: `lmOf a W g = M` by `decide +kernel`).
* `preOf m`: the base model; `lcRefuted_of`: `lcRefuted` from the tree check at the root.
* `chkOneLC`, `chkKidsLC_cons`, `chkKidsLC_nil`, `chkKidsLC_append_true`, `chkKidsLC_one_true`, `chkLC_node_true`:
  the check of the kids of a node is the conjunction of the checks of consecutive parts.
-/

@[expose] public section

namespace Erdos64.Planar.L9

deriving instance DecidableEq for LModel

instance : Inhabited Prep := ⟨⟨⟨[], [], [], [], []⟩, [], [], []⟩⟩

/-- The base model of `m` (`default` if it fails). -/
def preOf (m : LModel) : Prep := (lmPrep m).getD default

theorem lcRefuted_of (m : LModel) (c : LC) (hp : (lmPrep m).isSome = true)
    (h : chkLC m (preOf m) 0 (toPS (preOf m).st) c = true) : lcRefuted m c = true := by
  unfold preOf at h
  unfold lcRefuted
  rcases hpre : lmPrep m with _ | pre
  · rw [hpre] at hp
    cases hp
  · rw [hpre] at h
    exact h

/-- The check of one kid against its option (as in `chkKidsLC`). -/
def chkOneLC (m : LModel) (pre : Prep) (k : Nat) (s : PS) :
    Option ((Nat × Nat) × (Nat × Nat)) → LC → Bool
  | none, .fm code d =>
    code == 0 && (faceAt m (m.order.getD k (0, 0)).1).contains (d.getD 0 0) &&
      (faceAt m (m.order.getD k (0, 0)).2).contains (d.getD 1 0) && fnd s (d.getD 0 0) == fnd s (d.getD 1 0)
  | none, c => chkLC m pre (k + 1) (setNon s (m.order.getD k (0, 0))) c
  | some ab, .fm code d => chordFail m (chordPre m s (m.order.getD k (0, 0)) ab) (m.order.getD k (0, 0)) ab code d
  | some ab, c => chkLC m pre (k + 1) (chordPost (chordPre m s (m.order.getD k (0, 0)) ab) ab) c

theorem chkKidsLC_nil (m : LModel) (pre : Prep) (k : Nat) (s : PS) : chkKidsLC m pre k s [] [] = true := by
  simp [chkKidsLC]

theorem chkKidsLC_cons (m : LModel) (pre : Prep) (k : Nat) (s : PS) (o : Option ((Nat × Nat) × (Nat × Nat)))
    (os : List (Option ((Nat × Nat) × (Nat × Nat)))) (c : LC) (cs : List LC) :
    chkKidsLC m pre k s (o :: os) (c :: cs) = (chkOneLC m pre k s o c && chkKidsLC m pre k s os cs) := by
  cases o <;> cases c <;> simp [chkKidsLC, chkOneLC]

theorem chkKidsLC_append_true {m : LModel} {pre : Prep} {k : Nat} {s : PS} :
    ∀ {os1 : List (Option ((Nat × Nat) × (Nat × Nat)))} {cs1 : List LC}
      {os2 : List (Option ((Nat × Nat) × (Nat × Nat)))} {cs2 : List LC},
      os1.length = cs1.length → chkKidsLC m pre k s os1 cs1 = true → chkKidsLC m pre k s os2 cs2 = true →
      chkKidsLC m pre k s (os1 ++ os2) (cs1 ++ cs2) = true
  | [], [], _, _, _, _, h2 => h2
  | o :: os1, c :: cs1, os2, cs2, hl, h1, h2 => by
    rw [chkKidsLC_cons, Bool.and_eq_true] at h1
    rw [List.cons_append, List.cons_append, chkKidsLC_cons, Bool.and_eq_true]
    exact ⟨h1.1, chkKidsLC_append_true (by simpa using hl) h1.2 h2⟩
  | [], _ :: _, _, _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], _, _, hl, _, _ => absurd hl (by simp)

/-- One kid (a split kid, checked by its own node fact). -/
theorem chkKidsLC_one_true {m : LModel} {pre : Prep} {k : Nat} {s : PS} {o : Option ((Nat × Nat) × (Nat × Nat))}
    {c : LC} (h : chkOneLC m pre k s o c = true) : chkKidsLC m pre k s [o] [c] = true := by
  rw [chkKidsLC_cons, chkKidsLC_nil, Bool.and_true]
  exact h

/-- The kid of the no-chord option is a subtree. -/
theorem chkOneLC_none_node {m : LModel} {pre : Prep} {k : Nat} {s : PS} {ch : List LC}
    (h : chkLC m pre (k + 1) (setNon s (m.order.getD k (0, 0))) (.node ch) = true) :
    chkOneLC m pre k s none (.node ch) = true := h

/-- The kid of a chord option is a subtree. -/
theorem chkOneLC_some_node {m : LModel} {pre : Prep} {k : Nat} {s : PS} {ab : (Nat × Nat) × (Nat × Nat)}
    {ch : List LC} (h : chkLC m pre (k + 1) (chordPost (chordPre m s (m.order.getD k (0, 0)) ab) ab) (.node ch) = true) :
    chkOneLC m pre k s (some ab) (.node ch) = true := h

/-- **A node from its kids.** -/
theorem chkLC_node_true {m : LModel} {pre : Prep} {k : Nat} {s : PS} {os : List (Option ((Nat × Nat) × (Nat × Nat)))}
    {ch : List LC} (hk : k < m.order.length) (hopts : optsOf m pre s k = os) (h : chkKidsLC m pre k s os ch = true) :
    chkLC m pre k s (.node ch) = true := by
  rw [chkLC, Bool.and_eq_true, decide_eq_true_eq, hopts]
  exact ⟨hk, h⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lcRefuted_of
#print axioms Erdos64.Planar.L9.chkKidsLC_cons
#print axioms Erdos64.Planar.L9.chkKidsLC_append_true
#print axioms Erdos64.Planar.L9.chkLC_node_true
