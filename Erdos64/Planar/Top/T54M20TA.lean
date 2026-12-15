/-
Erdős Problem 64 for cubic planar graphs: the type tables that S2 (same-slot non-adjacency) needs, for the size-17
RUN and FAM kills (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.R10FCert17b
public import Erdos64.Planar.HK.S3.TdxBridge

/-!
# Type tables for S2 (TA)

For every class code below 23 (`taKey` = the key table of `T54M17Split.keyOfVar` below 23) and both orientations
(`m = mirOf`):
* `ta2_check`: let the faces `r1 ≠ r2` of the type hold the reversed path edges `k1` and `k2` (`k1 + 2 ≤ k2`). If they
  share an edge of the type, then the pair of chain indices (flipped for `m = true`, as `fnOf`) is in
  `Arr17C.typeAdj`, or `k2 = k1 + 2` and the row `k1 + 1` has size 3.
* `taChain_check`: the row sizes of the type are the chain of the class (reversed for `m = true`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open Erdos64.Planar.HK.S3 Erdos64.Planar.Top.R10F.Arr17K

/-- The key of a class code below 23. -/
def taKey (c : ℕ) : ℕ :=
  ([1, 1, 1, 2, 2, 3, 21, 4, 5, 6, 8, 10, 11, 16, 26, 12, 7, 15, 31, 32, 9, 24, 25] : List ℕ).getD c 0

/-- The labels of the face `r` of a type. -/
def taFace (T : ClusterType) (r : ℕ) : List ℕ := (T.faces.getD r []).map Fin.val

/-- The label of the path vertex `k` of a type. -/
def taPath (T : ClusterType) (k : ℕ) : ℕ := (T.path.map Fin.val).getD k 0

/-- The cyclic label list `A` holds the directed edge `(a, b)`. -/
def holdsD (A : List ℕ) (a b : ℕ) : Bool :=
  (List.range A.length).any fun i => A.getD i 0 == a && A.getD ((i + 1) % A.length) 0 == b

/-- Two cyclic label lists share an undirected edge. -/
def taShare (A B : List ℕ) : Bool :=
  (List.range A.length).any fun i => (List.range B.length).any fun j =>
    (A.getD i 0 == B.getD j 0 && A.getD ((i + 1) % A.length) 0 == B.getD ((j + 1) % B.length) 0) ||
    (A.getD i 0 == B.getD ((j + 1) % B.length) 0 && A.getD ((i + 1) % A.length) 0 == B.getD j 0)

/-- TA at one class code and orientation. -/
def taOK2 (c : ℕ) (m : Bool) : Bool :=
  let T := Tree.tdxKeyT (taKey c) m
  let L := T.path.length - 1
  let nF := T.faces.length
  (List.range nF).all fun r1 => (List.range nF).all fun r2 => (List.range L).all fun k1 =>
    (List.range L).all fun k2 =>
      !(decide (k1 + 2 ≤ k2) && decide (r1 ≠ r2) &&
          holdsD (taFace T r1) (taPath T (k1 + 1)) (taPath T k1) &&
          holdsD (taFace T r2) (taPath T (k2 + 1)) (taPath T k2) &&
          taShare (taFace T r1) (taFace T r2)) ||
        ((R10F.Arr17C.typeAdj c).any fun e =>
          let x := if m then L - 1 - k1 else k1
          let y := if m then L - 1 - k2 else k2
          (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x)) ||
        (k2 == k1 + 2 && T.rowSizes.getD (k1 + 1) 0 == 3)

/-- **TA** for all class codes below 23 and both orientations. -/
theorem ta2_check : (List.range 23).all (fun c => taOK2 c false && taOK2 c true) = true := by
  decide +kernel

/-- **The chain check**: the row sizes of the type of a class code are its chain (reversed for the mirror), and the
path has one vertex more than the chain. -/
theorem taChain_check : (List.range 23).all (fun c =>
    (Tree.tdxKeyT (taKey c) false).rowSizes == chainOf c &&
    (Tree.tdxKeyT (taKey c) true).rowSizes == (chainOf c).reverse &&
    (Tree.tdxKeyT (taKey c) false).path.length == (chainOf c).length + 1 &&
    (Tree.tdxKeyT (taKey c) true).path.length == (chainOf c).length + 1) = true := by
  decide +kernel

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.ta2_check
#print axioms Erdos64.Planar.Top.T54M.taChain_check
