/-
Erdős Problem 64 for cubic planar graphs: the 264 key pairs that `tdxFamPairs` does not cover, as an
explicit list (agent CNS).
-/
module

public import Erdos64.Planar.HK.S3.CnsBridge

/-!
# The unproved key pairs

`cnsUnprovedPairs` lists the 264 sorted key pairs `1 ≤ k1 ≤ k2 ≤ 36` outside `tdxFamPairs`: the 260
pairs with a contact key (`21` to `27`, `36`) and the row pairs `(11, 11)`, `(17, 18)`, `(17, 19)`,
`(17, 20)`. Checked by `decide +kernel` (each check split so that one kernel run stays small):

* `cns_unproved_length`: 264 pairs; `cns_unproved_nodup`: no repeated pair (linear code check);
* `cns_unproved_disjoint`: no pair of the list is in `tdxFamPairs`;
* `cns_pairs_complete`: every sorted pair with keys from `1` to `36` is in `tdxFamPairs` or in the list.

`cns_unprovedOK_of_list` and `cns_unprovedOK27_of_list`: the named inputs of routes A and B, stated
on the explicit list, give `CnsUnprovedOK` and `CnsUnprovedOK27`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The unproved pairs, part 1 (88 pairs). -/
def cnsUnprovedA : List (ℕ × ℕ) := [
  (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 36), (2, 21), (2, 22),
  (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 36), (3, 21), (3, 22), (3, 23), (3, 24),
  (3, 25), (3, 26), (3, 27), (3, 36), (4, 21), (4, 22), (4, 23), (4, 24), (4, 25), (4, 26),
  (4, 27), (4, 36), (5, 21), (5, 22), (5, 23), (5, 24), (5, 25), (5, 26), (5, 27), (5, 36),
  (6, 21), (6, 22), (6, 23), (6, 24), (6, 25), (6, 26), (6, 27), (6, 36), (7, 21), (7, 22),
  (7, 23), (7, 24), (7, 25), (7, 26), (7, 27), (7, 36), (8, 21), (8, 22), (8, 23), (8, 24),
  (8, 25), (8, 26), (8, 27), (8, 36), (9, 21), (9, 22), (9, 23), (9, 24), (9, 25), (9, 26),
  (9, 27), (9, 36), (10, 21), (10, 22), (10, 23), (10, 24), (10, 25), (10, 26), (10, 27), (10, 36),
  (11, 11), (11, 21), (11, 22), (11, 23), (11, 24), (11, 25), (11, 26), (11, 27)
  ]

/-- The unproved pairs, part 2 (88 pairs). -/
def cnsUnprovedB : List (ℕ × ℕ) := [
  (11, 36), (12, 21), (12, 22), (12, 23), (12, 24), (12, 25), (12, 26), (12, 27), (12, 36),
  (13, 21), (13, 22), (13, 23), (13, 24), (13, 25), (13, 26), (13, 27), (13, 36), (14, 21),
  (14, 22), (14, 23), (14, 24), (14, 25), (14, 26), (14, 27), (14, 36), (15, 21), (15, 22),
  (15, 23), (15, 24), (15, 25), (15, 26), (15, 27), (15, 36), (16, 21), (16, 22), (16, 23),
  (16, 24), (16, 25), (16, 26), (16, 27), (16, 36), (17, 18), (17, 19), (17, 20), (17, 21),
  (17, 22), (17, 23), (17, 24), (17, 25), (17, 26), (17, 27), (17, 36), (18, 21), (18, 22),
  (18, 23), (18, 24), (18, 25), (18, 26), (18, 27), (18, 36), (19, 21), (19, 22), (19, 23),
  (19, 24), (19, 25), (19, 26), (19, 27), (19, 36), (20, 21), (20, 22), (20, 23), (20, 24),
  (20, 25), (20, 26), (20, 27), (20, 36), (21, 21), (21, 22), (21, 23), (21, 24), (21, 25),
  (21, 26), (21, 27), (21, 28), (21, 29), (21, 30), (21, 31), (21, 32)
  ]

/-- The unproved pairs, part 3 (88 pairs). -/
def cnsUnprovedC : List (ℕ × ℕ) := [
  (21, 33), (21, 34), (21, 35), (21, 36), (22, 22), (22, 23), (22, 24), (22, 25), (22, 26),
  (22, 27), (22, 28), (22, 29), (22, 30), (22, 31), (22, 32), (22, 33), (22, 34), (22, 35),
  (22, 36), (23, 23), (23, 24), (23, 25), (23, 26), (23, 27), (23, 28), (23, 29), (23, 30),
  (23, 31), (23, 32), (23, 33), (23, 34), (23, 35), (23, 36), (24, 24), (24, 25), (24, 26),
  (24, 27), (24, 28), (24, 29), (24, 30), (24, 31), (24, 32), (24, 33), (24, 34), (24, 35),
  (24, 36), (25, 25), (25, 26), (25, 27), (25, 28), (25, 29), (25, 30), (25, 31), (25, 32),
  (25, 33), (25, 34), (25, 35), (25, 36), (26, 26), (26, 27), (26, 28), (26, 29), (26, 30),
  (26, 31), (26, 32), (26, 33), (26, 34), (26, 35), (26, 36), (27, 27), (27, 28), (27, 29),
  (27, 30), (27, 31), (27, 32), (27, 33), (27, 34), (27, 35), (27, 36), (28, 36), (29, 36),
  (30, 36), (31, 36), (32, 36), (33, 36), (34, 36), (35, 36), (36, 36)
  ]

/-- The 264 sorted key pairs that are not in `tdxFamPairs`. -/
def cnsUnprovedPairs : List (ℕ × ℕ) := cnsUnprovedA ++ (cnsUnprovedB ++ cnsUnprovedC)

theorem cns_unproved_length : cnsUnprovedPairs.length = 264 := by decide +kernel

theorem cns_unprovedCodes_chain : (cnsUnprovedPairs.map cnsCode).IsChain (· < ·) := by
  decide +kernel

theorem cns_unproved_nodup : cnsUnprovedPairs.Nodup :=
  List.Nodup.of_map cnsCode (List.sortedLT_iff_isChain.2 cns_unprovedCodes_chain).nodup

theorem cns_unprovedA_disj : ∀ p ∈ cnsUnprovedA, p ∉ tdxFamPairs := by decide +kernel

theorem cns_unprovedB_disj : ∀ p ∈ cnsUnprovedB, p ∉ tdxFamPairs := by decide +kernel

theorem cns_unprovedC_disj : ∀ p ∈ cnsUnprovedC, p ∉ tdxFamPairs := by decide +kernel

/-- No listed pair is proved. -/
theorem cns_unproved_disjoint : ∀ p ∈ cnsUnprovedPairs, p ∉ tdxFamPairs := by
  have h : ∀ p ∈ cnsUnprovedA ++ (cnsUnprovedB ++ cnsUnprovedC), p ∉ tdxFamPairs := by
    simp only [List.forall_mem_append]
    exact ⟨cns_unprovedA_disj, cns_unprovedB_disj, cns_unprovedC_disj⟩
  exact h

/-- The sorted pairs `(k1, k2)` with `a ≤ k1 < a + n` and `k1 ≤ k2 ≤ 36`. -/
def cnsRows (a n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range (36 - (a + i) + 1)).map fun j => (a + i, a + i + j)

theorem cns_rows_mem {k1 k2 : ℕ} (h1 : 1 ≤ k1) (h12 : k1 ≤ k2) (h2 : k2 ≤ 36) :
    (k1, k2) ∈ cnsRows 1 36 := by
  simp only [cnsRows, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨k1 - 1, by omega, k2 - k1, by omega, by omega, by omega⟩

theorem cns_rows_split : cnsRows 1 36 = cnsRows 1 7 ++ (cnsRows 8 5 ++ (cnsRows 13 4 ++
    (cnsRows 17 5 ++ (cnsRows 22 4 ++ cnsRows 26 11)))) := by decide +kernel

theorem cns_cover_1 : ∀ p ∈ cnsRows 1 7, p ∈ tdxFamPairs ∨ p ∈ cnsUnprovedPairs := by
  decide +kernel

theorem cns_cover_2 : ∀ p ∈ cnsRows 8 5, p ∈ tdxFamPairs ∨ p ∈ cnsUnprovedPairs := by
  decide +kernel

theorem cns_cover_3 : ∀ p ∈ cnsRows 13 4, p ∈ tdxFamPairs ∨ p ∈ cnsUnprovedPairs := by
  decide +kernel

theorem cns_cover_4 : ∀ p ∈ cnsRows 17 5, p ∈ tdxFamPairs ∨ p ∈ cnsUnprovedPairs := by
  decide +kernel

theorem cns_cover_5 : ∀ p ∈ cnsRows 22 4, p ∈ tdxFamPairs ∨ p ∈ cnsUnprovedPairs := by
  decide +kernel

theorem cns_cover_6 : ∀ p ∈ cnsRows 26 11, p ∈ tdxFamPairs ∨ p ∈ cnsUnprovedPairs := by
  decide +kernel

/-- Every sorted key pair from `1` to `36` is proved (`tdxFamPairs`) or listed (`cnsUnprovedPairs`). -/
theorem cns_pairs_complete {k1 k2 : ℕ} (h1 : 1 ≤ k1) (h12 : k1 ≤ k2) (h2 : k2 ≤ 36) :
    (k1, k2) ∈ tdxFamPairs ∨ (k1, k2) ∈ cnsUnprovedPairs := by
  have hall : ∀ p ∈ cnsRows 1 36, p ∈ tdxFamPairs ∨ p ∈ cnsUnprovedPairs := by
    rw [cns_rows_split]
    simp only [List.forall_mem_append]
    exact ⟨cns_cover_1, cns_cover_2, cns_cover_3, cns_cover_4, cns_cover_5, cns_cover_6⟩
  exact hall _ (cns_rows_mem h1 h12 h2)

/-- Route A on the explicit list. -/
theorem cns_unprovedOK_of_list (H : HK.HKData G) (Lmin : ℕ)
    (h : ∀ p ∈ cnsUnprovedPairs, TdxPairOK H Lmin p.1 p.2) : CnsUnprovedOK H Lmin := by
  intro k1 k2 h1 h12 h2 hm
  rcases cns_pairs_complete h1 h12 h2 with hc | hc
  · exact absurd hc hm
  · exact h _ hc

/-- Route B on the explicit list (without `(27, 27)`). -/
theorem cns_unprovedOK27_of_list (H : HK.HKData G) (Lmin : ℕ)
    (h : ∀ p ∈ cnsUnprovedPairs, p ≠ (27, 27) → TdxPairOK H Lmin p.1 p.2) :
    CnsUnprovedOK27 H Lmin := by
  intro k1 k2 h1 h12 h2 hm hne
  rcases cns_pairs_complete h1 h12 h2 with hc | hc
  · exact absurd hc hm
  · exact h _ hc hne

#print axioms cns_unproved_length
#print axioms cns_unproved_nodup
#print axioms cns_unproved_disjoint
#print axioms cns_pairs_complete
#print axioms cns_unprovedOK_of_list
#print axioms cns_unprovedOK27_of_list

end Erdos64.Planar.HK.S3.Tree
