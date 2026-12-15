/-
Erdős Problem 64 for cubic planar graphs: the necklace graph `N_k` of a graph `R` and an edge
`s t` of `R` (Track N). This file: the graph, its adjacency, its regularity, and its darts.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-!
# The necklace graph: adjacency, regularity, darts

Let `R` be a simple graph on `W` and `s t : W`, and let `k : ℕ`. The necklace `necklace R s t k`
has the vertex set `W × ZMod k`: the vertex `(x, i)` is the vertex `x` in sheet `i`. Two vertices
`(x, i)` and `(y, j)` are adjacent iff `R.Adj x y` and `j = i + twist s t k x y`, where
`twist s t k x y` is `1` for `(x, y) = (s, t)`, `-1` for `(x, y) = (t, s)` and `0` otherwise.
So the sheet edges are the edges of `R` other than `s t` (inside one sheet), and the connectors
are the edges `(s, i) (t, i + 1)`.

Every vertex `(x, i)` has the neighbours `(y, i + twist x y)` for the neighbours `y` of `x` in `R`,
so the necklace is regular of the same degree as `R` (`isRegularOfDegree_necklace`). The darts of
the necklace are in bijection with the pairs (dart of `R`, sheet) (`dartEquiv`).
-/

@[expose] public section

namespace Erdos64.Planar.Necklace

open SimpleGraph Finset

variable {W : Type*} [DecidableEq W]

/-- The twist of the ordered pair `(x, y)`: `1` if `(x, y) = (s, t)`, `-1` if `(x, y) = (t, s)`,
and `0` otherwise. -/
def twist (s t : W) (k : ℕ) (x y : W) : ZMod k :=
  if x = s ∧ y = t then 1 else if x = t ∧ y = s then -1 else 0

/-- The twist is antisymmetric on the edges of `R`. -/
theorem twist_antisymm {R : SimpleGraph W} {s t : W} {k : ℕ} {x y : W} (h : R.Adj x y) :
    twist s t k y x = -twist s t k x y := by
  have hxy : x ≠ y := R.ne_of_adj h
  unfold twist
  by_cases h1 : x = s ∧ y = t
  · have h2 : ¬(y = s ∧ x = t) := fun h2 => hxy (h2.2.trans h1.2.symm)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨h1.2, h1.1⟩]
  · by_cases h2 : x = t ∧ y = s
    · have h3 : ¬(y = t ∧ x = s) := fun h3 => hxy (h2.1.trans h3.1.symm)
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩, neg_neg]
    · have h3 : ¬(y = s ∧ x = t) := fun h3 => h2 ⟨h3.2, h3.1⟩
      have h4 : ¬(y = t ∧ x = s) := fun h4 => h1 ⟨h4.2, h4.1⟩
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, neg_zero]

/-- The necklace graph `necklace R s t k` on `W × ZMod k`: `(x, i)` and `(y, j)` are adjacent iff
`R.Adj x y` and `j = i + twist s t k x y`. -/
def necklace (R : SimpleGraph W) (s t : W) (k : ℕ) : SimpleGraph (W × ZMod k) where
  Adj p q := R.Adj p.1 q.1 ∧ q.2 = p.2 + twist s t k p.1 q.1
  symm := ⟨fun p q h => ⟨h.1.symm, by rw [twist_antisymm h.1, h.2]; abel⟩⟩
  loopless := ⟨fun p h => R.irrefl h.1⟩

/-- The adjacency of the necklace. -/
theorem adj_necklace {R : SimpleGraph W} {s t : W} {k : ℕ} {p q : W × ZMod k} :
    (necklace R s t k).Adj p q ↔ R.Adj p.1 q.1 ∧ q.2 = p.2 + twist s t k p.1 q.1 :=
  Iff.rfl

instance necklace_decidableRel (R : SimpleGraph W) [DecidableRel R.Adj] (s t : W) (k : ℕ) :
    DecidableRel (necklace R s t k).Adj := fun p q =>
  inferInstanceAs (Decidable (R.Adj p.1 q.1 ∧ q.2 = p.2 + twist s t k p.1 q.1))

section Regular

variable {R : SimpleGraph W} {s t : W} {k : ℕ}

/-- The neighbours of `(x, i)` in the necklace: `(y, i + twist x y)` for the neighbours `y` of `x`
in `R`. -/
theorem neighborFinset_necklace [Fintype W] [DecidableRel R.Adj] [NeZero k] (p : W × ZMod k) :
    (necklace R s t k).neighborFinset p =
      (R.neighborFinset p.1).image (fun y => (y, p.2 + twist s t k p.1 y)) := by
  ext ⟨y, j⟩
  simp only [mem_neighborFinset, mem_image, adj_necklace, Prod.mk.injEq]
  constructor
  · rintro ⟨hR, hj⟩
    exact ⟨y, hR, rfl, hj.symm⟩
  · rintro ⟨z, hz, rfl, rfl⟩
    exact ⟨hz, rfl⟩

/-- The degree of `(x, i)` in the necklace is the degree of `x` in `R`. -/
theorem degree_necklace [Fintype W] [DecidableRel R.Adj] [NeZero k] (p : W × ZMod k) :
    (necklace R s t k).degree p = R.degree p.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_necklace,
    card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]

/-- The necklace of a regular graph is regular of the same degree. -/
theorem isRegularOfDegree_necklace [Fintype W] [DecidableRel R.Adj] [NeZero k] {d : ℕ}
    (hR : R.IsRegularOfDegree d) : (necklace R s t k).IsRegularOfDegree d :=
  fun p => by rw [degree_necklace]; exact hR _

end Regular

section Darts

variable {R : SimpleGraph W} {k : ℕ} (s t : W)

/-- The dart of the necklace over the dart `δ` of `R`, in sheet `i`: it goes from `(δ.fst, i)` to
`(δ.snd, i + twist δ)`. -/
def dartOf (δ : R.Dart) (i : ZMod k) : (necklace R s t k).Dart where
  toProd := ((δ.fst, i), (δ.snd, i + twist s t k δ.fst δ.snd))
  adj := ⟨δ.adj, rfl⟩

/-- The dart of `R` and the sheet of a dart of the necklace. -/
def dartDec (d : (necklace R s t k).Dart) : R.Dart × ZMod k :=
  (⟨(d.fst.1, d.snd.1), (adj_necklace.1 d.adj).1⟩, d.fst.2)

theorem dartDec_dartOf (δ : R.Dart) (i : ZMod k) : dartDec s t (dartOf s t δ i) = (δ, i) :=
  rfl

theorem dartOf_dartDec (d : (necklace R s t k).Dart) :
    dartOf s t (dartDec s t d).1 (dartDec s t d).2 = d := by
  obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, h⟩ := d
  have hj : j = i + twist s t k x y := (adj_necklace.1 h).2
  subst hj
  rfl

/-- The darts of the necklace are the pairs (dart of `R`, sheet). -/
def dartEquiv (R : SimpleGraph W) (s t : W) (k : ℕ) :
    R.Dart × ZMod k ≃ (necklace R s t k).Dart where
  toFun p := dartOf s t p.1 p.2
  invFun := dartDec s t
  left_inv := fun _ => rfl
  right_inv d := dartOf_dartDec s t d

theorem dartEquiv_apply (R : SimpleGraph W) (s t : W) (k : ℕ) (p : R.Dart × ZMod k) :
    dartEquiv R s t k p = dartOf s t p.1 p.2 :=
  rfl

/-- The tail of `dartOf δ i` is `(δ.fst, i)`. -/
theorem fst_dartOf (δ : R.Dart) (i : ZMod k) : (dartOf s t δ i).fst = (δ.fst, i) :=
  rfl

/-- The head of `dartOf δ i` is `(δ.snd, i + twist δ)`. -/
theorem snd_dartOf (δ : R.Dart) (i : ZMod k) :
    (dartOf s t δ i).snd = (δ.snd, i + twist s t k δ.fst δ.snd) :=
  rfl

/-- The reverse of `dartOf δ i` is `dartOf δ.symm (i + twist δ)`. -/
theorem symm_dartOf (δ : R.Dart) (i : ZMod k) :
    (dartOf s t δ i).symm = dartOf s t δ.symm (i + twist s t k δ.fst δ.snd) := by
  have h : twist s t k δ.snd δ.fst = -twist s t k δ.fst δ.snd := twist_antisymm δ.adj
  apply Dart.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change i = i + twist s t k δ.fst δ.snd + twist s t k δ.snd δ.fst
  rw [h]
  abel

end Darts

end Erdos64.Planar.Necklace
