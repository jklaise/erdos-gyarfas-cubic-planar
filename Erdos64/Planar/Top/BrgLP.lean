/-
Erdős Problem 64 for cubic planar graphs: the certificate check of the face-size integer programs
(agent BRG, 2026-12-01). Pure arithmetic; no graph.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Certificates for the integer programs of the face bound

Let `R` be a finite family and `v : ι → ℕ` a map that gives every member of `R` an IP variable
(for the face bound: the key of a cluster, `Top/BrgBridge.lean`). With the counts
`x X = #{c ∈ R | v c = X}`, a linear form `∑ X, a X * x X` is the sum `∑ c ∈ R, a (v c)`. So the
rows of an integer program are stated as sums over `R`, and no count is needed.

* `Row`: coefficients `a` and a right-hand side `b`; `Row.Holds r R v`: `∑ c ∈ R, a (v c) ≤ b`.
* `dualOK`: the LP dual check (nonnegative weights; the combination of the rows dominates the
  objective `g` at every variable of `vars`; the combined right-hand side is at most `target`).
* `Cert`: an LP dual vector (one weight per row, in order), or a branch on an integer form
  `∑ a X x X ≤ k` versus `≥ k + 1` with a certificate for each side (branch and bound).
* `Cert.ok`: the Boolean check of a certificate (evaluated by `decide +kernel` on the data).
* `Cert.sound`: if the check passes, every row holds on `R` and every member of `R` has a variable
  of `vars`, then `∑ c ∈ R, g (v c) ≤ target`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open Finset

/-- A row of an integer program: a coefficient for every variable, and a right-hand side. -/
structure Row where
  /-- The coefficient of the variable `j`. -/
  a : ℕ → ℚ
  /-- The right-hand side. -/
  b : ℚ

/-- The row holds on the family `R` with the variable map `v`: `∑ c ∈ R, a (v c) ≤ b`. -/
def Row.Holds {ι : Type*} (r : Row) (R : Finset ι) (v : ι → ℕ) : Prop :=
  ∑ c ∈ R, r.a (v c) ≤ r.b

/-- The combination `∑ i, y i * a i j` of a list of pairs (dual weight, row), at the variable `j`. -/
def comb : List (ℚ × Row) → ℕ → ℚ
  | [], _ => 0
  | p :: t, j => p.1 * p.2.a j + comb t j

/-- The combination `∑ i, y i * b i` of the right-hand sides. -/
def combRhs : List (ℚ × Row) → ℚ
  | [] => 0
  | p :: t => p.1 * p.2.b + combRhs t

/-- The combination of rows that hold, with nonnegative weights, holds. -/
theorem sum_comb_le {ι : Type*} (R : Finset ι) (v : ι → ℕ) :
    ∀ L : List (ℚ × Row), (∀ p ∈ L, 0 ≤ p.1 ∧ p.2.Holds R v) →
      ∑ c ∈ R, comb L (v c) ≤ combRhs L
  | [], _ => by simp [comb, combRhs]
  | p :: t, h => by
    have hp := h p (by simp)
    have hh : ∑ c ∈ R, p.2.a (v c) ≤ p.2.b := hp.2
    have ht := sum_comb_le R v t (fun q hq => h q (by simp [hq]))
    have hs : ∑ c ∈ R, comb (p :: t) (v c) =
        p.1 * ∑ c ∈ R, p.2.a (v c) + ∑ c ∈ R, comb t (v c) := by
      simp only [comb]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : p.1 * ∑ c ∈ R, p.2.a (v c) ≤ p.1 * p.2.b := mul_le_mul_of_nonneg_left hh hp.1
    have hr : combRhs (p :: t) = p.1 * p.2.b + combRhs t := rfl
    rw [hs, hr]
    linarith

/-- The LP dual check for the claim `∑ c ∈ R, g (v c) ≤ target`. -/
def dualOK (vars : List ℕ) (g : ℕ → ℚ) (target : ℚ) (L : List (ℚ × Row)) : Bool :=
  L.all (fun p => decide (0 ≤ p.1)) && vars.all (fun j => decide (g j ≤ comb L j)) &&
    decide (combRhs L ≤ target)

/-- **LP duality, the easy direction.** -/
theorem dualOK_sound {ι : Type*} (R : Finset ι) (v : ι → ℕ) (vars : List ℕ) (g : ℕ → ℚ)
    (target : ℚ) (L : List (ℚ × Row)) (hok : dualOK vars g target L = true)
    (hrows : ∀ p ∈ L, p.2.Holds R v) (hv : ∀ c ∈ R, v c ∈ vars) :
    ∑ c ∈ R, g (v c) ≤ target := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hy, hg⟩, ht⟩ := hok
  have h1 : ∑ c ∈ R, g (v c) ≤ ∑ c ∈ R, comb L (v c) :=
    Finset.sum_le_sum (fun c hc => hg (v c) (hv c hc))
  have h2 := sum_comb_le R v L (fun p hp => ⟨hy p hp, hrows p hp⟩)
  linarith

/-- A certificate: an LP dual vector (one weight per row, in the order of the rows), or a branch
on the integer form `∑ a X x X` (at most `k`, or at least `k + 1`) with a certificate for each
side. -/
inductive Cert where
  | dual (y : List ℚ)
  | split (a : ℕ → ℤ) (k : ℤ) (lo hi : Cert)

/-- The row of the branch `∑ a X x X ≤ k`. -/
def loRow (a : ℕ → ℤ) (k : ℤ) : Row := ⟨fun j => (a j : ℚ), (k : ℚ)⟩

/-- The row of the branch `∑ a X x X ≥ k + 1`, written `-∑ a X x X ≤ -(k + 1)`. -/
def hiRow (a : ℕ → ℤ) (k : ℤ) : Row := ⟨fun j => -(a j : ℚ), -((k : ℚ) + 1)⟩

/-- The check of a certificate for the claim `∑ c ∈ R, g (v c) ≤ target`, given rows. -/
def Cert.ok (vars : List ℕ) (g : ℕ → ℚ) (target : ℚ) : Cert → List Row → Bool
  | .dual y, rows => decide (y.length = rows.length) && dualOK vars g target (y.zip rows)
  | .split a k lo hi, rows =>
      Cert.ok vars g target lo (rows ++ [loRow a k]) &&
        Cert.ok vars g target hi (rows ++ [hiRow a k])

/-- **Soundness of the certificate check** (branch and bound with LP dual leaves). -/
theorem Cert.sound {ι : Type*} (R : Finset ι) (v : ι → ℕ) (vars : List ℕ) (g : ℕ → ℚ)
    (target : ℚ) (hv : ∀ c ∈ R, v c ∈ vars) :
    ∀ (C : Cert) (rows : List Row), C.ok vars g target rows = true →
      (∀ r ∈ rows, r.Holds R v) → ∑ c ∈ R, g (v c) ≤ target
  | .dual y, rows, hok, hrows => by
    simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine dualOK_sound R v vars g target (y.zip rows) hok.2 ?_ hv
    rintro ⟨w, r⟩ hp
    exact hrows r (List.of_mem_zip hp).2
  | .split a k lo hi, rows, hok, hrows => by
    simp only [Cert.ok, Bool.and_eq_true] at hok
    by_cases hs : (∑ c ∈ R, a (v c)) ≤ k
    · refine Cert.sound R v vars g target hv lo (rows ++ [loRow a k]) hok.1 ?_
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hrows r h
      · rw [List.mem_singleton] at h
        subst h
        have hq : ((∑ c ∈ R, a (v c) : ℤ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hs
        push_cast at hq
        exact hq
    · refine Cert.sound R v vars g target hv hi (rows ++ [hiRow a k]) hok.2 ?_
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hrows r h
      · rw [List.mem_singleton] at h
        subst h
        have hs' : k + 1 ≤ ∑ c ∈ R, a (v c) := by omega
        have hq : ((k + 1 : ℤ) : ℚ) ≤ ((∑ c ∈ R, a (v c) : ℤ) : ℚ) := by exact_mod_cast hs'
        push_cast at hq
        show ∑ c ∈ R, -((a (v c) : ℤ) : ℚ) ≤ -((k : ℚ) + 1)
        rw [Finset.sum_neg_distrib]
        linarith

/-! ### A smoke test of the kernel check on rational data -/

/-- One row `2 x ≤ 15` and the claim `x / 3 ≤ 6`: the dual weight `1/3` certifies it. -/
theorem smoke_dual : (Cert.dual [1 / 3]).ok [0] (fun _ => 2 / 3) 6 [⟨fun _ => 2, 15⟩] = true := by
  decide +kernel

/-- A branch on `x ≤ 1` against the row `x ≤ 1` and the claim `x ≤ 1`: the side `x ≤ 1` has the dual
`(0, 1)`; the side `x ≥ 2` is infeasible, and the dual `(2, 1)` gives `x ≤ 0`. -/
theorem smoke_split :
    (Cert.split (fun _ => 1) 1 (.dual [0, 1]) (.dual [2, 1])).ok [0] (fun _ => 1) 1
      [⟨fun _ => 1, 1⟩] = true := by
  decide +kernel

end Erdos64.Planar.Top.Brg

end

#print axioms Erdos64.Planar.Top.Brg.sum_comb_le
#print axioms Erdos64.Planar.Top.Brg.dualOK_sound
#print axioms Erdos64.Planar.Top.Brg.Cert.sound
#print axioms Erdos64.Planar.Top.Brg.smoke_dual
#print axioms Erdos64.Planar.Top.Brg.smoke_split
