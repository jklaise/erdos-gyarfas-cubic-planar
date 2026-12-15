/-
Erdős 64 for cubic planar graphs: controls for the statement (Track S).

The definitions under test are `Erdos64.Planar.IsConnectedPlanar` and `Erdos64.Planar.IsPlanar`
(file `Erdos64/Planar/Defs.lean`). This file does not import `ChallengePlanar.lean`, whose two
theorems are unproved by design. The last section states the two theorems of `ChallengePlanar.lean`
as propositions and proves that the connected statement implies the statement for all graphs.
-/
module

public import Erdos64.Planar.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Erdos64.Planar.Controls

open SimpleGraph

/-! ### Orbits of a permutation -/

section Orbits

variable {α : Type*}

/-- If `hn` says that the points `(f ^ i) x`, `i < n`, are distinct for every point `x`, then `n`
times the number of orbits of `f` is at most the number of points. -/
theorem natCard_quot_mul_le [Finite α] (f : Equiv.Perm α) (n : ℕ)
    (hn : ∀ x : α, ∀ i j : ℕ, i < n → j < n → i ≠ j → (f ^ i) x ≠ (f ^ j) x) :
    n * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) ≤ Nat.card α := by
  let Φ : Quotient (Equiv.Perm.SameCycle.setoid f) × Fin n → α :=
    fun p => (f ^ (p.2 : ℕ)) p.1.out
  have hΦ : Function.Injective Φ := by
    rintro ⟨c, i⟩ ⟨c', j⟩ h
    have h' : (f ^ (i : ℕ)) c.out = (f ^ (j : ℕ)) c'.out := h
    have h1 : Equiv.Perm.SameCycle f c.out ((f ^ (i : ℕ)) c.out) :=
      Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl f _)
    rw [h'] at h1
    have hsc : Equiv.Perm.SameCycle f c.out c'.out := Equiv.Perm.sameCycle_pow_right.1 h1
    have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid f) c.out =
        Quotient.mk (Equiv.Perm.SameCycle.setoid f) c'.out := Quotient.sound hsc
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    subst hq
    have hij : (i : ℕ) = j := by
      by_contra hne
      exact hn c.out i j i.isLt j.isLt hne h'
    exact Prod.ext rfl (Fin.ext hij)
  have hle := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, Nat.mul_comm] at hle
  exact hle

/-- If `lab` is constant on the orbits of `f` and takes all `m` values, then `f` has at least `m`
orbits. -/
theorem le_natCard_quot_of_label [Finite α] (f : Equiv.Perm α) {m : ℕ} (lab : α → Fin m)
    (hinv : ∀ x, lab (f x) = lab x) (hsurj : Function.Surjective lab) :
    m ≤ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
  have hpow : ∀ (x : α) (i : ℕ), lab ((f ^ i) x) = lab x := by
    intro x i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
  let L : Quotient (Equiv.Perm.SameCycle.setoid f) → Fin m :=
    Quotient.lift lab (fun a b hab => by
      obtain ⟨i, hi⟩ := (show Equiv.Perm.SameCycle f a b from hab).exists_nat_pow_eq
      rw [← hi, hpow])
  have hL : Function.Surjective L := fun k => by
    obtain ⟨x, hx⟩ := hsurj k
    exact ⟨⟦x⟧, hx⟩
  have hle := Nat.card_le_card_of_surjective L hL
  rw [Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hle
  exact hle

/-- If no point is fixed by `f ^ k` for `0 < k < n`, the points `(f ^ i) x`, `i < n`, are
distinct. -/
theorem pow_ne_pow_of_ne_fixed (f : Equiv.Perm α) (n : ℕ) (x : α)
    (hk : ∀ k : ℕ, 0 < k → k < n → (f ^ k) x ≠ x) :
    ∀ i j : ℕ, i < n → j < n → i ≠ j → (f ^ i) x ≠ (f ^ j) x := by
  have key : ∀ i j : ℕ, i < j → j < n → (f ^ i) x ≠ (f ^ j) x := by
    intro i j hij hjn heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h2 : (f ^ (i + d + 1)) x = (f ^ i) ((f ^ (d + 1)) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      rfl
    rw [h2] at heq
    have h3 : x = (f ^ (d + 1)) x := Equiv.injective (f ^ i) heq
    exact hk (d + 1) (Nat.succ_pos d) (by omega) h3.symm
  intro i j hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j h hj
  · exact fun e => key j i h hi e.symm

end Orbits

/-! ### Faces of a rotation system -/

section Faces

variable {V : Type*} {G : SimpleGraph V}

/-- A rotation fixes no dart whose tail has another dart. -/
theorem rot_ne_self_of_sibling (ρ : RotationSystem G) {x y : G.Dart} (hxy : y.fst = x.fst)
    (hne : y ≠ x) : ρ.rot x ≠ x := by
  intro h
  obtain ⟨i, hi⟩ := ρ.sameCycle_of_fst_eq x y hxy.symm
  apply hne
  rw [← hi]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h i

theorem fst_facePerm (ρ : RotationSystem G) (x : G.Dart) : (ρ.facePerm x).fst = x.snd :=
  ρ.fst_rot x.symm

theorem facePerm_ne_self (ρ : RotationSystem G) (x : G.Dart) : ρ.facePerm x ≠ x := by
  intro h
  have h1 := fst_facePerm ρ x
  rw [h] at h1
  exact x.fst_ne_snd h1

/-- Under the sibling hypothesis, a face step never returns along the same edge. -/
theorem snd_facePerm_ne_fst (ρ : RotationSystem G)
    (hsib : ∀ z : G.Dart, ∃ y : G.Dart, y.fst = z.fst ∧ y ≠ z) (x : G.Dart) :
    (ρ.facePerm x).snd ≠ x.fst := by
  intro h
  obtain ⟨y, hy1, hy2⟩ := hsib x.symm
  apply rot_ne_self_of_sibling ρ hy1 hy2
  apply Dart.ext
  exact Prod.ext (ρ.fst_rot x.symm) h

theorem facePerm_facePerm_ne_self (ρ : RotationSystem G)
    (hsib : ∀ z : G.Dart, ∃ y : G.Dart, y.fst = z.fst ∧ y ≠ z) (x : G.Dart) :
    ρ.facePerm (ρ.facePerm x) ≠ x := by
  intro h
  have h1 := fst_facePerm ρ (ρ.facePerm x)
  rw [h] at h1
  exact snd_facePerm_ne_fst ρ hsib x h1.symm

/-- In a graph without triangles, a face has no three steps that return to the start. -/
theorem facePerm_three_ne_self (ρ : RotationSystem G)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False) (x : G.Dart) :
    ρ.facePerm (ρ.facePerm (ρ.facePerm x)) ≠ x := by
  intro h
  have h3 := fst_facePerm ρ (ρ.facePerm (ρ.facePerm x))
  rw [h] at h3
  have hB : G.Adj (ρ.facePerm x).fst (ρ.facePerm x).snd := (ρ.facePerm x).adj
  have hC : G.Adj (ρ.facePerm (ρ.facePerm x)).fst (ρ.facePerm (ρ.facePerm x)).snd :=
    (ρ.facePerm (ρ.facePerm x)).adj
  rw [fst_facePerm ρ x] at hB
  rw [fst_facePerm ρ (ρ.facePerm x), ← h3] at hC
  exact htri x.fst x.snd (ρ.facePerm x).snd x.adj hB hC

/-- Every face of a rotation system with no sibling-free dart has at least `3` darts, so the
number of faces is at most a third of the number of darts. -/
theorem three_mul_numFaces_le [Fintype V] [DecidableRel G.Adj] (ρ : RotationSystem G)
    (hsib : ∀ z : G.Dart, ∃ y : G.Dart, y.fst = z.fst ∧ y ≠ z) :
    3 * ρ.numFaces ≤ Nat.card G.Dart := by
  unfold RotationSystem.numFaces
  refine natCard_quot_mul_le ρ.facePerm 3 ?_
  intro x i j hi hj hne
  refine pow_ne_pow_of_ne_fixed ρ.facePerm 3 x ?_ i j hi hj hne
  intro k hk0 hk3
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · rw [pow_one]; exact facePerm_ne_self ρ x
  · rw [sq, Equiv.Perm.mul_apply]; exact facePerm_facePerm_ne_self ρ hsib x

/-- In a triangle-free graph with siblings, every face has at least `4` darts. -/
theorem four_mul_numFaces_le [Fintype V] [DecidableRel G.Adj] (ρ : RotationSystem G)
    (hsib : ∀ z : G.Dart, ∃ y : G.Dart, y.fst = z.fst ∧ y ≠ z)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    4 * ρ.numFaces ≤ Nat.card G.Dart := by
  unfold RotationSystem.numFaces
  refine natCard_quot_mul_le ρ.facePerm 4 ?_
  intro x i j hi hj hne
  refine pow_ne_pow_of_ne_fixed ρ.facePerm 4 x ?_ i j hi hj hne
  intro k hk0 hk4
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · rw [pow_one]; exact facePerm_ne_self ρ x
  · rw [sq, Equiv.Perm.mul_apply]; exact facePerm_facePerm_ne_self ρ hsib x
  · rw [pow_succ, Equiv.Perm.mul_apply, sq, Equiv.Perm.mul_apply]
    exact facePerm_three_ne_self ρ htri x

/-- In a graph without quadrilaterals, a face has no four steps that return to the start. -/
theorem facePerm_four_ne_self (ρ : RotationSystem G)
    (hsib : ∀ z : G.Dart, ∃ y : G.Dart, y.fst = z.fst ∧ y ≠ z)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False)
    (x : G.Dart) : ρ.facePerm (ρ.facePerm (ρ.facePerm (ρ.facePerm x))) ≠ x := by
  intro h
  have h4 := fst_facePerm ρ (ρ.facePerm (ρ.facePerm (ρ.facePerm x)))
  rw [h] at h4
  have hA : G.Adj x.fst x.snd := x.adj
  have hB : G.Adj (ρ.facePerm x).fst (ρ.facePerm x).snd := (ρ.facePerm x).adj
  have hC : G.Adj (ρ.facePerm (ρ.facePerm x)).fst (ρ.facePerm (ρ.facePerm x)).snd :=
    (ρ.facePerm (ρ.facePerm x)).adj
  have hD : G.Adj (ρ.facePerm (ρ.facePerm (ρ.facePerm x))).fst
      (ρ.facePerm (ρ.facePerm (ρ.facePerm x))).snd :=
    (ρ.facePerm (ρ.facePerm (ρ.facePerm x))).adj
  rw [fst_facePerm ρ x] at hB
  rw [fst_facePerm ρ (ρ.facePerm x)] at hC
  rw [fst_facePerm ρ (ρ.facePerm (ρ.facePerm x)), ← h4] at hD
  have hac : x.fst ≠ (ρ.facePerm x).snd := (snd_facePerm_ne_fst ρ hsib x).symm
  have hbd : x.snd ≠ (ρ.facePerm (ρ.facePerm x)).snd := by
    have h5 := snd_facePerm_ne_fst ρ hsib (ρ.facePerm x)
    rw [fst_facePerm ρ x] at h5
    exact h5.symm
  exact hc4 x.fst x.snd (ρ.facePerm x).snd (ρ.facePerm (ρ.facePerm x)).snd hA hB hC hD hac hbd

/-- In a graph with siblings, without triangles and quadrilaterals, every face has at least `5`
darts. -/
theorem five_mul_numFaces_le [Fintype V] [DecidableRel G.Adj] (ρ : RotationSystem G)
    (hsib : ∀ z : G.Dart, ∃ y : G.Dart, y.fst = z.fst ∧ y ≠ z)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hc4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False) :
    5 * ρ.numFaces ≤ Nat.card G.Dart := by
  unfold RotationSystem.numFaces
  refine natCard_quot_mul_le ρ.facePerm 5 ?_
  intro x i j hi hj hne
  refine pow_ne_pow_of_ne_fixed ρ.facePerm 5 x ?_ i j hi hj hne
  intro k hk0 hk5
  obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · rw [pow_one]; exact facePerm_ne_self ρ x
  · rw [sq, Equiv.Perm.mul_apply]; exact facePerm_facePerm_ne_self ρ hsib x
  · rw [pow_succ, Equiv.Perm.mul_apply, sq, Equiv.Perm.mul_apply]
    exact facePerm_three_ne_self ρ htri x
  · rw [pow_succ, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply, sq,
      Equiv.Perm.mul_apply]
    exact facePerm_four_ne_self ρ hsib hc4 x

/-- Without triangles or quadrilaterals assumed, a face has at least `2` darts: a face step never
fixes a dart. -/
theorem two_mul_numFaces_le [Fintype V] [DecidableRel G.Adj] (ρ : RotationSystem G) :
    2 * ρ.numFaces ≤ Nat.card G.Dart := by
  unfold RotationSystem.numFaces
  refine natCard_quot_mul_le ρ.facePerm 2 ?_
  intro x i j hi hj hne
  refine pow_ne_pow_of_ne_fixed ρ.facePerm 2 x ?_ i j hi hj hne
  intro k hk0 hk2
  obtain rfl : k = 1 := by omega
  rw [pow_one]
  exact facePerm_ne_self ρ x

/-- A dart has a sibling: another dart with the same tail. -/
theorem sibling_of_forall {V : Type*} {G : SimpleGraph V}
    (h : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ w ≠ v) :
    ∀ z : G.Dart, ∃ y : G.Dart, y.fst = z.fst ∧ y ≠ z := by
  intro z
  obtain ⟨w, hw, hne⟩ := h z.fst z.snd z.adj
  exact ⟨⟨(z.fst, w), hw⟩, rfl, fun heq => hne (congrArg (fun d : G.Dart => d.snd) heq)⟩

/-- A labelling of the darts by `Fin m`, constant on faces and onto, given as a table on pairs. -/
theorem surj_of_decide {V : Type*} {G : SimpleGraph V} {m : ℕ} (lab : V → V → Fin m)
    (h : ∀ k : Fin m, ∃ u v : V, G.Adj u v ∧ lab u v = k) :
    Function.Surjective (fun d : G.Dart => lab d.fst d.snd) := by
  intro k
  obtain ⟨u, v, hadj, hk⟩ := h k
  exact ⟨⟨(u, v), hadj⟩, hk⟩

/-- The number of darts is twice the number of edges. -/
theorem natCard_dart_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card G.Dart = 2 * Nat.card G.edgeSet := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
    G.edgeFinset_card]

/-- Handshake for a regular graph: twice the number of edges is the number of vertices times
the degree. -/
theorem two_mul_natCard_edgeSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) : 2 * Nat.card G.edgeSet = Nat.card V * d := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  simp only [h.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rw [G.edgeFinset_card] at h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h1.symm

end Faces

/-! ### Rotation systems from successor tables -/

section Rotations

variable {V : Type*} {G : SimpleGraph V}

/-- The permutation of darts given by successor tables: `nxt v w` is the neighbour of `v` that
follows the neighbour `w`. The hypothesis `h2` says that the neighbours of `v` form one cycle of
length three under `nxt v`. -/
def rotPerm (nxt : V → V → V) (h1 : ∀ v w, G.Adj v w → G.Adj v (nxt v w))
    (h2 : ∀ v w, G.Adj v w → nxt v (nxt v (nxt v w)) = w) : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, nxt d.fst d.snd), h1 _ _ d.adj⟩
  invFun d := ⟨(d.fst, nxt d.fst (nxt d.fst d.snd)), h1 _ _ (h1 _ _ d.adj)⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (h2 _ _ d.adj))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (h2 _ _ d.adj))

theorem rotPerm_fst (nxt : V → V → V) (h1 : ∀ v w, G.Adj v w → G.Adj v (nxt v w))
    (h2 : ∀ v w, G.Adj v w → nxt v (nxt v (nxt v w)) = w) (d : G.Dart) :
    (rotPerm nxt h1 h2 d).fst = d.fst :=
  rfl

theorem rotPerm_snd (nxt : V → V → V) (h1 : ∀ v w, G.Adj v w → G.Adj v (nxt v w))
    (h2 : ∀ v w, G.Adj v w → nxt v (nxt v (nxt v w)) = w) (d : G.Dart) :
    (rotPerm nxt h1 h2 d).snd = nxt d.fst d.snd :=
  rfl

theorem rotPerm_pow (nxt : V → V → V) (h1 : ∀ v w, G.Adj v w → G.Adj v (nxt v w))
    (h2 : ∀ v w, G.Adj v w → nxt v (nxt v (nxt v w)) = w) (n : ℕ) (d : G.Dart) :
    ((rotPerm nxt h1 h2 ^ n) d).fst = d.fst ∧
      ((rotPerm nxt h1 h2 ^ n) d).snd = (nxt d.fst)^[n] d.snd := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    obtain ⟨hf, hs⟩ := ih d
    rw [pow_succ', Equiv.Perm.mul_apply]
    constructor
    · rw [rotPerm_fst]; exact hf
    · rw [rotPerm_snd, hf, hs, Function.iterate_succ_apply']

/-- The rotation system with successor tables `nxt`: the darts with a given tail form one cycle
under `rotPerm`, by `h3`. -/
def mkRot (nxt : V → V → V) (h1 : ∀ v w, G.Adj v w → G.Adj v (nxt v w))
    (h2 : ∀ v w, G.Adj v w → nxt v (nxt v (nxt v w)) = w)
    (h3 : ∀ v w w', G.Adj v w → G.Adj v w' → w ≠ w' →
      nxt v w = w' ∨ nxt v (nxt v w) = w') : RotationSystem G where
  rot := rotPerm nxt h1 h2
  fst_rot _ := rfl
  sameCycle_of_fst_eq d d' hdd := by
    by_cases hw : d.snd = d'.snd
    · refine ⟨0, ?_⟩
      rw [zpow_zero, Equiv.Perm.one_apply]
      exact Dart.ext _ _ (Prod.ext hdd hw)
    · have hadj : G.Adj d.fst d'.snd := by rw [hdd]; exact d'.adj
      rcases h3 d.fst d.snd d'.snd d.adj hadj hw with h | h
      · refine ⟨1, ?_⟩
        rw [zpow_one]
        exact Dart.ext _ _ (Prod.ext hdd h)
      · refine ⟨((2 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast]
        obtain ⟨hf, hs⟩ := rotPerm_pow nxt h1 h2 2 d
        exact Dart.ext _ _ (Prod.ext (hf.trans hdd) (hs.trans h))

end Rotations

/-! ### Graph checks -/

/-- Two vertices of `Fin 8` differ in exactly one bit. -/
abbrev bitAdj (u v : Fin 8) : Prop :=
  u.val ^^^ v.val = 1 ∨ u.val ^^^ v.val = 2 ∨ u.val ^^^ v.val = 4

/-- The cube `Q₃`: vertices `0, …, 7`, adjacent when they differ in exactly one bit. -/
abbrev cube : SimpleGraph (Fin 8) := SimpleGraph.fromRel bitAdj

instance cubeAdjDecidable : DecidableRel cube.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (bitAdj u v ∨ bitAdj v u)))

/-- Successor table of the planar rotation system of `Q₃`. -/
def cubeNxt : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 2, 4, 0, 1, 0, 0, 0],
    ![5, 0, 0, 0, 0, 3, 0, 0],
    ![3, 0, 0, 6, 0, 0, 0, 0],
    ![0, 7, 1, 0, 0, 0, 0, 2],
    ![6, 0, 0, 0, 0, 0, 5, 0],
    ![0, 4, 0, 0, 7, 0, 0, 1],
    ![0, 0, 7, 0, 2, 0, 0, 4],
    ![0, 0, 0, 5, 0, 6, 3, 0]]

/-- The face labelling of the darts of `Q₃` (six faces). -/
def cubeLab : Fin 8 → Fin 8 → Fin 6 :=
  ![![0, 0, 1, 0, 2, 0, 0, 0],
    ![1, 0, 0, 3, 0, 0, 0, 0],
    ![2, 0, 0, 1, 0, 0, 4, 0],
    ![0, 1, 4, 0, 0, 0, 0, 3],
    ![0, 0, 0, 0, 0, 5, 2, 0],
    ![0, 3, 0, 0, 0, 0, 0, 5],
    ![0, 0, 2, 0, 5, 0, 0, 4],
    ![0, 0, 0, 4, 0, 3, 5, 0]]

theorem cube_adj_nxt : ∀ v w : Fin 8, cube.Adj v w → cube.Adj v (cubeNxt v w) := by decide

theorem cube_nxt3 : ∀ v w : Fin 8, cube.Adj v w → cubeNxt v (cubeNxt v (cubeNxt v w)) = w := by
  decide

theorem cube_nxt_cyc : ∀ v w w' : Fin 8, cube.Adj v w → cube.Adj v w' → w ≠ w' →
    cubeNxt v w = w' ∨ cubeNxt v (cubeNxt v w) = w' := by decide

/-- The planar rotation system of `Q₃`. -/
def cubeRot : RotationSystem cube := mkRot cubeNxt cube_adj_nxt cube_nxt3 cube_nxt_cyc

theorem cube_lab_inv : ∀ u v : Fin 8, cube.Adj u v → cubeLab v (cubeNxt v u) = cubeLab u v := by
  decide

theorem cube_lab_surj : ∀ k : Fin 6, ∃ u v : Fin 8, cube.Adj u v ∧ cubeLab u v = k := by
  decide

theorem cube_sib : ∀ z : cube.Dart, ∃ y : cube.Dart, y.fst = z.fst ∧ y ≠ z :=
  sibling_of_forall (by decide)

theorem cube_tri : ∀ a b c : Fin 8, cube.Adj a b → cube.Adj b c → cube.Adj c a → False := by
  decide

theorem cube_reg : cube.IsRegularOfDegree 3 := by
  unfold SimpleGraph.IsRegularOfDegree
  decide

theorem cube_edges : Nat.card cube.edgeSet = 12 := by
  have h := two_mul_natCard_edgeSet cube cube_reg
  have hV : Nat.card (Fin 8) = 8 := by simp
  rw [hV] at h
  omega

theorem cube_numFaces : cubeRot.numFaces = 6 := by
  have hup := four_mul_numFaces_le cubeRot cube_sib cube_tri
  rw [natCard_dart_eq cube, cube_edges] at hup
  have hlo : 6 ≤ cubeRot.numFaces :=
    le_natCard_quot_of_label cubeRot.facePerm (fun d => cubeLab d.fst d.snd)
      (fun x => cube_lab_inv x.fst x.snd x.adj) (surj_of_decide cubeLab cube_lab_surj)
  omega

theorem cube_connected : cube.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  have a01 : cube.Adj 0 1 := by decide
  have a02 : cube.Adj 0 2 := by decide
  have a04 : cube.Adj 0 4 := by decide
  have a13 : cube.Adj 1 3 := by decide
  have a15 : cube.Adj 1 5 := by decide
  have a26 : cube.Adj 2 6 := by decide
  have a37 : cube.Adj 3 7 := by decide
  fin_cases w
  · exact Reachable.refl _
  · exact a01.reachable
  · exact a02.reachable
  · exact a01.reachable.trans a13.reachable
  · exact a04.reachable
  · exact a01.reachable.trans a15.reachable
  · exact a02.reachable.trans a26.reachable
  · exact (a01.reachable.trans a13.reachable).trans a37.reachable

/-- `Q₃` is a connected planar graph (control: the cube has a planar rotation system with six
faces, and `8 + 6 = 12 + 2`). -/
theorem cube_isConnectedPlanar : IsConnectedPlanar cube := by
  unfold IsConnectedPlanar
  refine ⟨cube_connected, Or.inr ⟨cubeRot, ?_⟩⟩
  have hV : Nat.card (Fin 8) = 8 := by simp
  rw [cube_numFaces, cube_edges, hV]

/-- `Q₃` satisfies the hypotheses of `cubic_planar_connected` (non-vacuity). -/
theorem cube_hypotheses : cube.IsRegularOfDegree 3 ∧ IsConnectedPlanar cube :=
  ⟨cube_reg, cube_isConnectedPlanar⟩

/-- The planar rotation system of `K₄` (the tetrahedron). -/
def k4Nxt : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 0, 0, 2], ![1, 3, 0, 0], ![2, 0, 1, 0]]

/-- The face labelling of the darts of `K₄` (four triangles). -/
def k4Lab : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 1, 2], ![1, 0, 3, 0], ![2, 1, 0, 3], ![0, 3, 2, 0]]

theorem k4_adj_nxt : ∀ v w : Fin 4, (completeGraph (Fin 4)).Adj v w →
    (completeGraph (Fin 4)).Adj v (k4Nxt v w) := by decide

theorem k4_nxt3 : ∀ v w : Fin 4, (completeGraph (Fin 4)).Adj v w →
    k4Nxt v (k4Nxt v (k4Nxt v w)) = w := by decide

theorem k4_nxt_cyc : ∀ v w w' : Fin 4, (completeGraph (Fin 4)).Adj v w →
    (completeGraph (Fin 4)).Adj v w' → w ≠ w' →
      k4Nxt v w = w' ∨ k4Nxt v (k4Nxt v w) = w' := by decide

/-- The planar rotation system of `K₄`. -/
def k4Rot : RotationSystem (completeGraph (Fin 4)) :=
  mkRot k4Nxt k4_adj_nxt k4_nxt3 k4_nxt_cyc

theorem k4_lab_inv : ∀ u v : Fin 4, (completeGraph (Fin 4)).Adj u v →
    k4Lab v (k4Nxt v u) = k4Lab u v := by decide

theorem k4_lab_surj : ∀ k : Fin 4, ∃ u v : Fin 4,
    (completeGraph (Fin 4)).Adj u v ∧ k4Lab u v = k := by decide

theorem k4_sib : ∀ z : (completeGraph (Fin 4)).Dart,
    ∃ y : (completeGraph (Fin 4)).Dart, y.fst = z.fst ∧ y ≠ z :=
  sibling_of_forall (by decide)

theorem k4_reg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
  unfold SimpleGraph.IsRegularOfDegree
  decide

theorem k4_edges : Nat.card (completeGraph (Fin 4)).edgeSet = 6 := by
  have h := two_mul_natCard_edgeSet (completeGraph (Fin 4)) k4_reg
  have hV : Nat.card (Fin 4) = 4 := by simp
  rw [hV] at h
  omega

theorem k4_numFaces : k4Rot.numFaces = 4 := by
  have hup := three_mul_numFaces_le k4Rot k4_sib
  rw [natCard_dart_eq (completeGraph (Fin 4)), k4_edges] at hup
  have hlo : 4 ≤ k4Rot.numFaces :=
    le_natCard_quot_of_label k4Rot.facePerm (fun d => k4Lab d.fst d.snd)
      (fun x => k4_lab_inv x.fst x.snd x.adj) (surj_of_decide k4Lab k4_lab_surj)
  omega

theorem k4_connected : (completeGraph (Fin 4)).Connected := connected_top

/-- `K₄` is a connected planar graph (control: a planar rotation system with four faces,
`4 + 4 = 6 + 2`). -/
theorem k4_isConnectedPlanar : IsConnectedPlanar (completeGraph (Fin 4)) := by
  unfold IsConnectedPlanar
  refine ⟨k4_connected, Or.inr ⟨k4Rot, ?_⟩⟩
  have hV : Nat.card (Fin 4) = 4 := by simp
  rw [k4_numFaces, k4_edges, hV]

/-- Adjacency of `K₃,₃`. -/
instance k33AdjDecidable : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
  fun v w => inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

theorem k33_sib : ∀ z : (completeBipartiteGraph (Fin 3) (Fin 3)).Dart,
    ∃ y : (completeBipartiteGraph (Fin 3) (Fin 3)).Dart, y.fst = z.fst ∧ y ≠ z :=
  sibling_of_forall (by decide)

theorem k33_tri : ∀ a b c : Fin 3 ⊕ Fin 3,
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b →
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj b c →
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj c a → False := by decide

theorem k33_reg : (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
  unfold SimpleGraph.IsRegularOfDegree
  decide

/-- `K₃,₃` is not a connected planar graph: every rotation system has at most four faces
(every face has at least four darts, and there are `18` darts), but Euler's formula with
`6` vertices and `9` edges needs five faces. -/
theorem k33_not_isConnectedPlanar :
    ¬ IsConnectedPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  intro h
  unfold IsConnectedPlanar at h
  obtain ⟨-, hE | ⟨ρ, hρ⟩⟩ := h
  · have hmem : s(Sum.inl 0, Sum.inr 0) ∈ (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet := by
      rw [SimpleGraph.mem_edgeSet]
      decide
    rw [hE] at hmem
    simp at hmem
  · have hb := four_mul_numFaces_le ρ k33_sib k33_tri
    have hE := two_mul_natCard_edgeSet (completeBipartiteGraph (Fin 3) (Fin 3)) k33_reg
    have hd := natCard_dart_eq (completeBipartiteGraph (Fin 3) (Fin 3))
    have hV : Nat.card (Fin 3 ⊕ Fin 3) = 6 := by simp
    rw [hV] at hρ hE
    omega

/-- The complete graph `K₅` is not planar (control for the face bound with four neighbours). -/
theorem k5_sib : ∀ z : (completeGraph (Fin 5)).Dart,
    ∃ y : (completeGraph (Fin 5)).Dart, y.fst = z.fst ∧ y ≠ z :=
  sibling_of_forall (by decide)

theorem k5_reg : (completeGraph (Fin 5)).IsRegularOfDegree 4 := by
  unfold SimpleGraph.IsRegularOfDegree
  decide

theorem k5_not_isConnectedPlanar : ¬ IsConnectedPlanar (completeGraph (Fin 5)) := by
  intro h
  unfold IsConnectedPlanar at h
  obtain ⟨-, hE | ⟨ρ, hρ⟩⟩ := h
  · have hmem : s((0 : Fin 5), 1) ∈ (completeGraph (Fin 5)).edgeSet := by
      rw [SimpleGraph.mem_edgeSet]
      decide
    rw [hE] at hmem
    simp at hmem
  · have hb := three_mul_numFaces_le ρ k5_sib
    have hE := two_mul_natCard_edgeSet (completeGraph (Fin 5)) k5_reg
    have hd := natCard_dart_eq (completeGraph (Fin 5))
    have hV : Nat.card (Fin 5) = 5 := by simp
    rw [hV] at hρ hE
    omega

/-- The complete graph `K₂`: two vertices of degree one (a pendant edge). Control: it is connected
planar, with one face, and `2 + 1 = 1 + 2`. -/
abbrev k2Nxt : Fin 2 → Fin 2 → Fin 2 := fun _ w => w

theorem k2_adj_nxt : ∀ v w : Fin 2, (completeGraph (Fin 2)).Adj v w →
    (completeGraph (Fin 2)).Adj v (k2Nxt v w) := fun _ _ h => h

theorem k2_nxt3 : ∀ v w : Fin 2, (completeGraph (Fin 2)).Adj v w →
    k2Nxt v (k2Nxt v (k2Nxt v w)) = w := fun _ _ _ => rfl

theorem k2_cyc : ∀ v w w' : Fin 2, (completeGraph (Fin 2)).Adj v w →
    (completeGraph (Fin 2)).Adj v w' → w ≠ w' →
      k2Nxt v w = w' ∨ k2Nxt v (k2Nxt v w) = w' := by decide

/-- The rotation system of `K₂`: each vertex has one dart, so the rotation is the identity. -/
def k2Rot : RotationSystem (completeGraph (Fin 2)) :=
  mkRot k2Nxt k2_adj_nxt k2_nxt3 k2_cyc

theorem k2_reg : (completeGraph (Fin 2)).IsRegularOfDegree 1 := by
  unfold SimpleGraph.IsRegularOfDegree
  decide

theorem k2_edges : Nat.card (completeGraph (Fin 2)).edgeSet = 1 := by
  have h := two_mul_natCard_edgeSet (completeGraph (Fin 2)) k2_reg
  have hV : Nat.card (Fin 2) = 2 := by simp
  rw [hV] at h
  omega

theorem k2_numFaces : k2Rot.numFaces = 1 := by
  have hup := two_mul_numFaces_le k2Rot
  have hlo : 1 ≤ k2Rot.numFaces :=
    le_natCard_quot_of_label k2Rot.facePerm (fun _ => (0 : Fin 1))
      (fun _ => rfl) (fun _ => ⟨⟨(0, 1), by decide⟩, Subsingleton.elim _ _⟩)
  have hd := natCard_dart_eq (completeGraph (Fin 2))
  rw [k2_edges] at hd
  omega

/-- `K₂` is a connected planar graph (control for degree-one vertices). -/
theorem k2_isConnectedPlanar : IsConnectedPlanar (completeGraph (Fin 2)) := by
  unfold IsConnectedPlanar
  refine ⟨connected_top, Or.inr ⟨k2Rot, ?_⟩⟩
  have hV : Nat.card (Fin 2) = 2 := by simp
  rw [k2_numFaces, k2_edges, hV]

/-- The Petersen graph: outer cycle `0–1–2–3–4`, spokes `i–(i+5)`, and the inner pentagram
`5–7–9–6–8–5`. -/
def petEdges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]

/-- The relation whose symmetric closure is the edge set of the Petersen graph. -/
abbrev petRel (u v : Fin 10) : Prop := (u.val, v.val) ∈ petEdges

/-- The Petersen graph: cubic, of girth five, not planar. -/
abbrev petersen : SimpleGraph (Fin 10) := SimpleGraph.fromRel petRel

instance petersenAdjDecidable : DecidableRel petersen.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (petRel u v ∨ petRel v u)))

theorem pet_sib_pairs : ∀ u v : Fin 10, petersen.Adj u v →
    ∃ w : Fin 10, petersen.Adj u w ∧ w ≠ v := by decide

theorem pet_sib : ∀ z : petersen.Dart, ∃ y : petersen.Dart, y.fst = z.fst ∧ y ≠ z :=
  sibling_of_forall pet_sib_pairs

theorem pet_tri : ∀ a b c : Fin 10, petersen.Adj a b → petersen.Adj b c → petersen.Adj c a →
    False := by decide

theorem pet_c4 : ∀ a b c d : Fin 10, petersen.Adj a b → petersen.Adj b c →
    petersen.Adj c d → petersen.Adj d a → a ≠ c → b ≠ d → False := by decide

theorem pet_reg : petersen.IsRegularOfDegree 3 := by
  unfold SimpleGraph.IsRegularOfDegree
  decide

/-- The Petersen graph is not a connected planar graph: it has no rotation system with six faces,
since every face has at least five darts and there are `30` darts, while Euler's formula with
`10` vertices and `15` edges needs seven faces. -/
theorem petersen_not_isConnectedPlanar : ¬ IsConnectedPlanar petersen := by
  intro h
  unfold IsConnectedPlanar at h
  obtain ⟨-, hE | ⟨ρ, hρ⟩⟩ := h
  · have hmem : s((0 : Fin 10), 1) ∈ petersen.edgeSet := by
      rw [SimpleGraph.mem_edgeSet]
      decide
    rw [hE] at hmem
    simp at hmem
  · have hb := five_mul_numFaces_le ρ pet_sib pet_tri pet_c4
    have he := two_mul_natCard_edgeSet petersen pet_reg
    have hd := natCard_dart_eq petersen
    have hV : Nat.card (Fin 10) = 10 := by simp
    rw [hV] at hρ he
    omega

/-- The empty graph is planar in the sense of `IsPlanar`: it has no components. This is why
`cubic_planar` needs `[Nonempty V]`. -/
theorem empty_isPlanar : IsPlanar (⊥ : SimpleGraph Empty) := by
  unfold IsPlanar
  intro C
  obtain ⟨x, -⟩ := C.nonempty_supp
  exact x.elim

/-- The empty graph is not connected (`Connected` contains `Nonempty V`), so it is not connected
planar. -/
theorem empty_not_isConnectedPlanar : ¬ IsConnectedPlanar (⊥ : SimpleGraph Empty) :=
  fun h => by
    obtain ⟨x⟩ := h.1.nonempty
    exact x.elim

/-- Without `[Nonempty V]`, the statement of `cubic_planar` is false: the empty graph is cubic and
planar in the sense of `IsPlanar`, and it has no vertex. -/
theorem planar_statement_needs_nonempty :
    ¬ (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → IsPlanar G →
        ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) := by
  intro h
  obtain ⟨-, v, -⟩ := h Empty ⊥ IsRegularOfDegree.of_isEmpty empty_isPlanar
  exact v.elim

/-- A single vertex is connected planar (control for the disjunct `G.edgeSet = ∅`). -/
theorem fin_one_isConnectedPlanar : IsConnectedPlanar (⊥ : SimpleGraph (Fin 1)) := by
  unfold IsConnectedPlanar
  refine ⟨?_, Or.inl edgeSet_bot⟩
  rw [connected_iff_exists_forall_reachable]
  exact ⟨0, fun w => by obtain rfl := Subsingleton.elim w 0; exact Reachable.refl _⟩

/-! ### The connected statement implies the statement for all graphs -/

/-- The statement of `cubic_planar_connected` in `ChallengePlanar.lean`, as a proposition. -/
def ConnectedStatement : Prop :=
  ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.IsRegularOfDegree 3 → IsConnectedPlanar H →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The statement of `cubic_planar` in `ChallengePlanar.lean`, as a proposition. -/
def PlanarStatement : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsPlanar G →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The connected statement implies the statement of `cubic_planar`: a nonempty cubic planar
graph has a component, which is a connected cubic planar graph, and a cycle in that component is
a cycle of the graph. -/
theorem connected_implies_planar : ConnectedStatement.{u} → PlanarStatement.{u} := by
  intro hconn V G _ _ _ hreg hplanar
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  let C : G.ConnectedComponent := G.connectedComponentMk v0
  have hCp : IsConnectedPlanar (G.induce C.supp) := hplanar C
  have hdeg : (G.induce C.supp).IsRegularOfDegree 3 := by
    unfold SimpleGraph.IsRegularOfDegree
    intro w
    have key : (G.induce C.supp).degree w = G.degree w.1 := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      let e : (G.induce C.supp).neighborSet w ≃ G.neighborSet w.1 :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y =>
            ⟨⟨y.1, C.mem_supp_of_adj_mem_supp w.2 ((mem_neighborSet G w.1 y.1).1 y.2)⟩,
            y.2⟩
          left_inv := fun x => rfl
          right_inv := fun y => rfl }
      exact Fintype.card_congr e
    rw [key]
    exact hreg w.1
  obtain ⟨k, v, c, hk, hc, hlen⟩ := hconn C.supp (G.induce C.supp) hdeg hCp
  refine ⟨k, v.1, c.map (Embedding.induce (G := G) C.supp).toHom, hk, ?_, ?_⟩
  · exact (Walk.isCycle_map_iff_of_injective (f := (Embedding.induce (G := G) C.supp).toHom)
      (Embedding.induce (G := G) C.supp).injective).2 hc
  · exact (Walk.length_map _ _).trans hlen

end Erdos64.Planar.Controls
