/-
Erdős Problem 64 for cubic planar graphs: the shortened cover of the contact core, one class at a time (Track CTC).
-/
module

public import Erdos64.Planar.HK.S3.CtcCore

/-!
# The shortened cover by classes

`ctcCoverS k1 k2 Dmax runs` (`CtcCore.lean`) is one Boolean over all orientations and classes. A final module that
checks it with one `decide +kernel` evaluates every query of every class in one declaration, so the kernel memory of
that declaration grows with the whole pair. Here the cover is written as `List.all` over an explicit class list:

* `ctcSCls k1 k2`: the classes `(o, false, a)` (placement `a < m1`) and `(o, true, r)` (wrap `r < m2`), `o < 4`;
* `ctcSC k1 k2 Dmax runs c`: the Boolean of one class (exempt, or a widening `δ` with a run for every step `t`);
* `ctcCoverS_eq_cls`: `ctcCoverS k1 k2 Dmax runs = (ctcSCls k1 k2).all (ctcSC k1 k2 Dmax runs)`.

A final module proves one `decide +kernel` fact per class (`ctcSCd` at the widening the generator found, or `ctcSEx`
for an exempt class), or one fact per step (`ctcSQ`) for a large class, and assembles them with `ctcSC_of_d`,
`ctcSC_of_ex`, `ctcSCd_of_steps`, `ctcSRuns_of_steps`, `ctc_all_cons` and `ctcCoverS_of_cls`. The assembly does not
evaluate the run list: each declaration evaluates only its own queries and the trees of its own runs.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- The shortened length of the class `(w, x)` at the widening `δ` and the step `t` (`w = false`: the placement
class `a = x`; `w = true`: the wrap class `r = x`). -/
def ctcSK (k1 k2 : ℕ) (w : Bool) (x δ t : ℕ) : ℕ :=
  bif w then tdxE2 (tdxM k1) (tdxM k2) x + δ + 3 + x + t else tdxE1 (tdxM k1) (tdxM k2) x + δ + 3 + t

/-- The shortened placement of the class `(w, x)` at the widening `δ` and the step `t`. -/
def ctcSA (k1 k2 : ℕ) (w : Bool) (x δ t : ℕ) : ℕ :=
  bif w then tdxE2 (tdxM k1) (tdxM k2) x + δ + 3 + t else x

/-- One step of a class: a run with `cOK` at the shortened length and placement of the step `t`. -/
def ctcSQ (k1 k2 : ℕ) (runs : List CRun) (o : ℕ) (w : Bool) (x δ t : ℕ) : Bool :=
  ctcHasRunS runs o (ctcSK k1 k2 w x δ t) (ctcSA k1 k2 w x δ t)

/-- All steps `t ≤ 4 c` of a class at the widening `δ`. -/
def ctcSRuns (k1 k2 : ℕ) (runs : List CRun) (o : ℕ) (w : Bool) (x δ : ℕ) : Bool :=
  (List.range (4 * (ctcC k1 + ctcC k2) + 1)).all fun t => ctcSQ k1 k2 runs o w x δ t

/-- The exempt classes: a rigid placement class, or the wrap `r = 0`. -/
def ctcSEx (k1 k2 o : ℕ) (w : Bool) (x : ℕ) : Bool :=
  bif w then decide (x = 0) else ctcRigClass k1 k2 o x

/-- One class `c = (o, w, x)` of the shortened cover. -/
def ctcSC (k1 k2 Dmax : ℕ) (runs : List CRun) (c : ℕ × Bool × ℕ) : Bool :=
  ctcSEx k1 k2 c.1 c.2.1 c.2.2 ||
    (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ => ctcSRuns k1 k2 runs c.1 c.2.1 c.2.2 δ

/-- The classes of the shortened cover, in the order of `ctcCoverS`. -/
def ctcSCls (k1 k2 : ℕ) : List (ℕ × Bool × ℕ) :=
  (List.range 4).flatMap fun o =>
    (List.range (tdxM k1)).map (fun a => (o, false, a)) ++ (List.range (tdxM k2)).map (fun r => (o, true, r))

/-- **The shortened cover is the conjunction of its classes.** -/
theorem ctcCoverS_eq_cls (k1 k2 Dmax : ℕ) (runs : List CRun) :
    ctcCoverS k1 k2 Dmax runs = (ctcSCls k1 k2).all (ctcSC k1 k2 Dmax runs) := by
  unfold ctcCoverS ctcSCls
  rw [List.all_flatMap]
  refine congrArg (List.all (List.range 4)) (funext fun o => ?_)
  rw [List.all_append, List.all_map, List.all_map]
  first
  | rfl
  | simp only [Function.comp_def, ctcSC, ctcSEx, ctcSRuns, ctcSQ, ctcSK, ctcSA, cond_true, cond_false]

/-- The fact a final module proves for a class that is not exempt: the widening `δ` is in range and every step has
its run. -/
def ctcSCd (k1 k2 Dmax : ℕ) (runs : List CRun) (o : ℕ) (w : Bool) (x δ : ℕ) : Bool :=
  decide (δ < Dmax - (tdxM k1 + tdxM k2)) && ctcSRuns k1 k2 runs o w x δ

/-- A class from its fact at one widening. -/
theorem ctcSC_of_d {k1 k2 Dmax : ℕ} {runs : List CRun} {o : ℕ} {w : Bool} {x δ : ℕ}
    (h : ctcSCd k1 k2 Dmax runs o w x δ = true) : ctcSC k1 k2 Dmax runs (o, w, x) = true := by
  unfold ctcSCd at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold ctcSC
  rw [Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨δ, List.mem_range.2 h.1, h.2⟩

/-- An exempt class. -/
theorem ctcSC_of_ex {k1 k2 Dmax : ℕ} {runs : List CRun} {o : ℕ} {w : Bool} {x : ℕ}
    (h : ctcSEx k1 k2 o w x = true) : ctcSC k1 k2 Dmax runs (o, w, x) = true := by
  unfold ctcSC
  rw [Bool.or_eq_true]
  exact Or.inl h

/-- The steps of a class from one fact per step (`ts` is the explicit list `0, …, 4 c`). -/
theorem ctcSRuns_of_steps {k1 k2 : ℕ} {runs : List CRun} {o : ℕ} {w : Bool} {x δ : ℕ} (ts : List ℕ)
    (hts : List.range (4 * (ctcC k1 + ctcC k2) + 1) = ts) (h : ts.all (ctcSQ k1 k2 runs o w x δ) = true) :
    ctcSRuns k1 k2 runs o w x δ = true := by
  unfold ctcSRuns
  rw [hts]
  exact h

/-- Sanity check of the class list on one pair (keys 3 and 25: `m1 = 2`, `m2 = 3`). -/
example : ctcSCls 3 25 = [(0, false, 0), (0, false, 1), (0, true, 0), (0, true, 1), (0, true, 2),
    (1, false, 0), (1, false, 1), (1, true, 0), (1, true, 1), (1, true, 2),
    (2, false, 0), (2, false, 1), (2, true, 0), (2, true, 1), (2, true, 2),
    (3, false, 0), (3, false, 1), (3, true, 0), (3, true, 1), (3, true, 2)] := by decide +kernel

/-- The fact of a class from the range of its widening and its steps. -/
theorem ctcSCd_of_steps {k1 k2 Dmax : ℕ} {runs : List CRun} {o : ℕ} {w : Bool} {x δ : ℕ}
    (hδ : δ < Dmax - (tdxM k1 + tdxM k2)) (h : ctcSRuns k1 k2 runs o w x δ = true) :
    ctcSCd k1 k2 Dmax runs o w x δ = true := by
  unfold ctcSCd
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hδ, h⟩

/-- `List.all` over a cons list from the facts of its head and its tail. -/
theorem ctc_all_cons {α : Type*} {p : α → Bool} {a : α} {l : List α} (ha : p a = true)
    (hl : l.all p = true) : (a :: l).all p = true := by
  simp only [List.all_cons, ha, hl, Bool.and_self]

/-- `List.all` over the empty list. -/
theorem ctc_all_nil {α : Type*} {p : α → Bool} : ([] : List α).all p = true := rfl

/-- **The shortened cover from an explicit class list** and one fact per class. -/
theorem ctcCoverS_of_cls {k1 k2 Dmax : ℕ} {runs : List CRun} (cls : List (ℕ × Bool × ℕ))
    (hcls : ctcSCls k1 k2 = cls) (h : cls.all (ctcSC k1 k2 Dmax runs) = true) :
    ctcCoverS k1 k2 Dmax runs = true := by
  rw [ctcCoverS_eq_cls, hcls]
  exact h

#print axioms ctcCoverS_eq_cls
#print axioms ctcSC_of_d
#print axioms ctcSC_of_ex
#print axioms ctcSRuns_of_steps
#print axioms ctcSCd_of_steps
#print axioms ctc_all_cons
#print axioms ctcCoverS_of_cls

end Erdos64.Planar.HK.S3.Tree
