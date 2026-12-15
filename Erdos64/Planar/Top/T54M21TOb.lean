/-
Erdős Problem 64 for cubic planar graphs: the table check TO for the FAM kill of the size-17 certificates (agent
T54M, 2026-12-10; second version: T54M21TO keeps the 3 failing codes as errors).
-/
module

public import Erdos64.Planar.Top.T54M20TA
public import Erdos64.Planar.HK.S4.MrowKeyTab

/-!
# TO: routes on row faces for the FAM values

For a class code `c` and a value `v` in `Arr17C.omegaOf c`, `toOK c m v` asks for an entry of the route table
`HK.S4.rtabK` of the key of `c` with the orientation `m` and the value `v`, whose route passes `routeOK`, has length
`|P| + v`, and has all its labels on row faces (faces of the type that hold a reversed path edge). One theorem per
class code with values, both orientations: PROVED for the codes 0-4, 7-11, 13. COMPUTED witnesses (round eg,
diagnostic T54M21TOd): code 5 (key 3) and code 12 (key 11) have no route table (`rtabK` empty); for code 6
(key 21) every table route of the values 3 and 4 has a label off the row faces.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open Erdos64.Planar.HK.S3 Erdos64.Planar.Top.R10F.Arr17K

/-- The label `x` lies on a row face of the type (a face that holds a reversed path edge). -/
def onRowB (T : ClusterType) (x : ℕ) : Bool :=
  (List.range T.faces.length).any fun r => (List.range (T.path.length - 1)).any fun k =>
    holdsD (taFace T r) (taPath T (k + 1)) (taPath T k) && (taFace T r).contains x

/-- TO at one class code, orientation and value. -/
def toOK (c : ℕ) (m : Bool) (v : ℕ) : Bool :=
  (HK.S4.rtabK (taKey c)).any fun e =>
    e.1 == (m, v) &&
      (Tree.tdxKeyT (taKey c) m).routeOK (ClusterType.toFin (Tree.tdxKeyT (taKey c) m) e.2) &&
      (ClusterType.toFin (Tree.tdxKeyT (taKey c) m) e.2).length == (Tree.tdxKeyT (taKey c) m).path.length + v &&
      e.2.all (onRowB (Tree.tdxKeyT (taKey c) m))

theorem to_c0 : (R10F.Arr17C.omegaOf 0).all (fun v => toOK 0 false v && toOK 0 true v) = true := by decide +kernel
theorem to_c1 : (R10F.Arr17C.omegaOf 1).all (fun v => toOK 1 false v && toOK 1 true v) = true := by decide +kernel
theorem to_c2 : (R10F.Arr17C.omegaOf 2).all (fun v => toOK 2 false v && toOK 2 true v) = true := by decide +kernel
theorem to_c3 : (R10F.Arr17C.omegaOf 3).all (fun v => toOK 3 false v && toOK 3 true v) = true := by decide +kernel
theorem to_c4 : (R10F.Arr17C.omegaOf 4).all (fun v => toOK 4 false v && toOK 4 true v) = true := by decide +kernel
theorem to_c7 : (R10F.Arr17C.omegaOf 7).all (fun v => toOK 7 false v && toOK 7 true v) = true := by decide +kernel
theorem to_c8 : (R10F.Arr17C.omegaOf 8).all (fun v => toOK 8 false v && toOK 8 true v) = true := by decide +kernel
theorem to_c9 : (R10F.Arr17C.omegaOf 9).all (fun v => toOK 9 false v && toOK 9 true v) = true := by decide +kernel
theorem to_c10 : (R10F.Arr17C.omegaOf 10).all (fun v => toOK 10 false v && toOK 10 true v) = true := by
  decide +kernel
theorem to_c11 : (R10F.Arr17C.omegaOf 11).all (fun v => toOK 11 false v && toOK 11 true v) = true := by
  decide +kernel
theorem to_c13 : (R10F.Arr17C.omegaOf 13).all (fun v => toOK 13 false v && toOK 13 true v) = true := by
  decide +kernel

/-- The class codes from 14 on have no FAM values. -/
theorem to_empty : ∀ c < 23, 14 ≤ c → R10F.Arr17C.omegaOf c = [] := by decide

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.to_c0
#print axioms Erdos64.Planar.Top.T54M.to_c13
