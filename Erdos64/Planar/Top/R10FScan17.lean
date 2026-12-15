/-
Erdős Problem 64 for cubic planar graphs: the record restrictions of the size-17 certificates as one Boolean scan
(agent R10F, 2026-12-10). The kill obligations are proved only for the records that occur (coordinator decisions of
steps 27 and 27b): MAX records `22 s p` with (class of slot `s`, `p`) in `allowed15` (runs 108-109), and FAM records
`21 n (k a b v)*n` whose cluster objects (`k` not 0 or 1) have (class of slot `a`, `v`) in `allowedFam3` (T54M's count,
its `FamSoundN`). `scanRecs` reads a code list with the record lengths of `chkLoop` and checks both; the assembly
runs it over every code list of the certificates (chunked with the data).
-/
module

public import Erdos64.Planar.Top.R10FExtract17
public import Erdos64.Planar.Top.R10FC17c.N049

/-!
# Record restrictions

* `allowedFam3 = [(3, 3), (6, 3), (6, 4)]`.
* `famObjsOK order allowed obs`: every cluster object of the FAM record has an allowed (class, value) pair.
* `scanRecs order amax afam fuel code`: every MAX record and every FAM record of `code` is allowed.
* Tests: `scanRecs_N001_1`, and `scanRecs_N049_8` (a chunk with a cluster object of class 6, value 4).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open Erdos64.Planar.Top.R10F.Arr17K

/-- The (class, value) pairs of the cluster objects of the FAM records (T54M's count). -/
def allowedFam3 : List (ℕ × ℕ) := [(3, 3), (6, 3), (6, 4)]

/-- Every cluster object (kind not 0 or 1) of a FAM record has an allowed (class of the slot, value) pair. -/
def famObjsOK (order : List ℕ) (allowed : List (ℕ × ℕ)) (obs : List ℕ) : Bool :=
  (chunks4 obs).all fun o => o.1 == 0 || o.1 == 1 || allowed.contains (order.getD o.2.1 99, o.2.2.2)

/-- Every MAX record and every FAM record of the code (read with the record lengths of `chkLoop`) is allowed. -/
def scanRecs (order : List ℕ) (amax afam : List (ℕ × ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, r :: rest =>
    if r = 22 then
      (match rest with
       | s :: pid :: rest' => amax.contains (order.getD s 99, pid) && scanRecs order amax afam fuel rest'
       | _ => true)
    else if r = 20 then scanRecs order amax afam fuel (rest.drop 2)
    else if r = 21 then
      (match rest with
       | n :: rest' => famObjsOK order afam (rest'.take (4 * n)) && scanRecs order amax afam fuel (rest'.drop (4 * n))
       | [] => true)
    else if r = 23 then scanRecs order amax afam fuel (rest.drop 1)
    else scanRecs order amax afam fuel rest

theorem scanRecs_N001_1 :
    scanRecs [0, 0, 1, 1, 1, 1, 21] allowed15 allowedFam3 cn001_1.length cn001_1 = true := by
  decide +kernel

theorem scanRecs_N049_8 :
    scanRecs [10, 1, 1, 3, 5, 6] allowed15 allowedFam3 cn049_8.length cn049_8 = true := by
  decide +kernel

/-- Control: with no allowed FAM pair the scan of the same chunk fails (the cluster object is read). -/
theorem scanRecs_N049_8_strict :
    scanRecs [10, 1, 1, 3, 5, 6] allowed15 [] cn049_8.length cn049_8 = false := by
  decide +kernel

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.scanRecs_N001_1
#print axioms Erdos64.Planar.Top.R10F.Arr17C.scanRecs_N049_8
