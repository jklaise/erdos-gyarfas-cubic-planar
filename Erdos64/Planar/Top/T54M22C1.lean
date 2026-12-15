/-
Erdős Problem 64 for cubic planar graphs: check 1 for the FAM objects of class code 6 at the values 3 and 4 (agent
T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M21TOb

/-!
# Check 1 (code 6, values 3 and 4)

`c1OK c m v`: the route table of the key of `c` has an entry for `(m, v)` whose route passes `routeOK`, has length
`|P| + v`, and whose labels lie on row faces or have two type-neighbours on row faces (`twoRowNbrs`). For such a label
every face of G at its vertex contains a row-face vertex (a face at a cubic vertex holds two of its three edges).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open Erdos64.Planar.HK.S3 Erdos64.Planar.Top.R10F.Arr17K

/-- The labels `x`, `y` are adjacent in the type (consecutive on some face). -/
def tAdjL (T : ClusterType) (x y : ℕ) : Bool :=
  (List.range T.faces.length).any fun r => (List.range (taFace T r).length).any fun i =>
    ((taFace T r).getD i 0 == x && (taFace T r).getD ((i + 1) % (taFace T r).length) 0 == y) ||
    ((taFace T r).getD i 0 == y && (taFace T r).getD ((i + 1) % (taFace T r).length) 0 == x)

/-- The label `x` has two type-neighbours on row faces. -/
def twoRowNbrs (T : ClusterType) (x : ℕ) : Bool :=
  decide (2 ≤ ((List.range T.n).filter fun y => tAdjL T x y && onRowB T y).length)

/-- Check 1 at a class code, orientation and value. -/
def c1OK (c : ℕ) (m : Bool) (v : ℕ) : Bool :=
  (HK.S4.rtabK (taKey c)).any fun e =>
    e.1 == (m, v) &&
      (Tree.tdxKeyT (taKey c) m).routeOK (ClusterType.toFin (Tree.tdxKeyT (taKey c) m) e.2) &&
      (ClusterType.toFin (Tree.tdxKeyT (taKey c) m) e.2).length == (Tree.tdxKeyT (taKey c) m).path.length + v &&
      e.2.all (fun x => onRowB (Tree.tdxKeyT (taKey c) m) x || twoRowNbrs (Tree.tdxKeyT (taKey c) m) x)

theorem c1_6_3 : c1OK 6 false 3 = true ∧ c1OK 6 true 3 = true := by
  decide +kernel

theorem c1_6_4 : c1OK 6 false 4 = true ∧ c1OK 6 true 4 = true := by
  decide +kernel

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.c1_6_3
#print axioms Erdos64.Planar.Top.T54M.c1_6_4
