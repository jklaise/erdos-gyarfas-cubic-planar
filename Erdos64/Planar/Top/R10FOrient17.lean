/-
Erdős Problem 64 for cubic planar graphs: the orientation convention of the size-17 arrangement model (agent R10F,
2026-12-10). The arrangement model (`R10FArrGen3`, `R10FArrReal`, `R10FCert17`) writes the chain sizes of a cluster in
"type order" (S17B's `csizes` from `types_frozen`) forward along `f` for orientation `true`, and assumes that this is
the orientation `mirOf c = false`, that is `c.T = Tree.tdxKeyT k false`. A cluster's path runs forward along `f` from
`c.d₀` (`Cluster.path_eq`), and `rows[i]` is the face of the path edge `i` (`ClusterType.rows`). So the convention
holds iff the row-face sizes of `tdxKeyT k false` in path order are the model's chain sizes, and those of
`tdxKeyT k true` are the reverse. `orient_check` decides this for every key of the model at 17 (and the other keys of
the class table).
-/
module

public import Erdos64.Planar.Top.R10FArrGen3
public import Erdos64.Planar.HK.S3.TdxBridge

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17K

open Erdos64.Planar.HK.S3

/-- The class code of a key in the model's class table (`99`: not in the table). -/
def codeOfKeyO : ℕ → ℕ
  | 1 => 0
  | 2 => 3
  | 3 => 5
  | 21 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | 8 => 10
  | 10 => 11
  | 11 => 12
  | 16 => 13
  | 26 => 14
  | 12 => 15
  | 7 => 16
  | 15 => 17
  | 31 => 18
  | 32 => 19
  | 9 => 20
  | 24 => 21
  | 25 => 22
  | _ => 99

/-- The row-face sizes of an oriented type in path order. -/
def rowFaceSizes (T : ClusterType) : List ℕ := T.rows.map fun r => (T.faces.getD r []).length

/-- **The orientation convention** for the 20 keys of the class table: `tdxKeyT k false` has the model's chain sizes
forward along its path, `tdxKeyT k true` has them reversed, and both agree with the name-based `rowSizes`. -/
theorem orient_check :
    ([1, 2, 3, 21, 4, 5, 6, 8, 10, 11, 16, 26, 12, 7, 15, 31, 32, 9, 24, 25].all fun k =>
      rowFaceSizes (Tree.tdxKeyT k false) == chainOf (codeOfKeyO k) &&
      rowFaceSizes (Tree.tdxKeyT k true) == (chainOf (codeOfKeyO k)).reverse &&
      (Tree.tdxKeyT k false).rowSizes == chainOf (codeOfKeyO k)) = true := by
  decide +kernel

end Erdos64.Planar.Top.R10F.Arr17K

end

#print axioms Erdos64.Planar.Top.R10F.Arr17K.orient_check
