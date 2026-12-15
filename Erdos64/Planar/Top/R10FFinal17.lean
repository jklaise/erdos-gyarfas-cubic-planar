/-
Erdős Problem 64 for cubic planar graphs: the narrowed engine input at 17 from the size-17 certificates (agent R10F,
2026-12-11, item 4 step 5). One named input: `PhObl17 H`, the placeholder obligation of the 3,433 certificate code
lists with `23` leaves (owner R3P / RP27).
-/
module

public import Erdos64.Planar.Top.R10FPts17
public import Erdos64.Planar.Top.R10FWalkS17
public import Erdos64.Planar.Top.R10FMir17D2
public import Erdos64.Planar.Top.ARRCMain2
public import Erdos64.Planar.Top.R10FGlue17

/-!
# `Arr17ClosedR` from the certificates

`arr17ClosedR_proved (H) (hPh : PhObl17 H) : R10FGlue.Arr17ClosedR H`. Proof: a point `p` of `T54M.pts120` is a
permutation of its re-headed point `q` (`pts120r_perm`; the certificates fix the first class); ARRC's `arr17_exists`
gives an arrangement valid for `q` and realised by the family; it is live; its class list is a permutation of `q` with
the head of `q` first (`cls_perm`); `mirrorNormAt_proved` gives a normalised live partner with the same class list;
`allPtsR` (the order and point levels, with `walkSound_proved`) excludes it.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The narrowed engine input at 17**, from the size-17 certificates and the placeholder obligation `PhObl17`. -/
theorem arr17ClosedR_proved (H : HK.HKData G) (hPh : PhObl17 H) : R10FGlue.Arr17ClosedR H := by
  intro D hD R hF hRst hReps hGap p hp hcv
  obtain ⟨q, hq, hqp⟩ := pts120r_perm p hp
  obtain ⟨hqne, hq23, hqsym⟩ := pts120r_facts q hq
  obtain ⟨-, hpcls⟩ := ARRC.pts120_ok p hp
  have hcq : ClassVec R q := fun k => (hcv k).trans (hqp.count_eq k).symm
  obtain ⟨a, hv, hre⟩ := ARRC.arr17_exists H D hD R hF hcq hGap hqne (fun x hx => hpcls x (hqp.subset hx))
  have hL : Live H D R a := ⟨ctx17_of H D R hD hF hRst.1 hRst.2 hReps hGap, ⟨q, hv⟩, hre⟩
  obtain ⟨hperm, hhead⟩ := cls_perm hv hre hcq hq23
  have hsym : ∀ s < a.cls.length, palin (a.cls.getD s 99) = true → a.cls.getD s 99 ∈ symCls :=
    fun s hs hpal => hqsym _ (hperm.subset (getD_mem_cls a.cls s hs)) hpal
  obtain ⟨R', a', hL', hN', hcls, -⟩ := mirrorNormAt_proved H D R a hL hsym
  exact allPtsR (walkSound_proved H) hPh q hq D R' a' hL' hN' (by rw [hcls]; exact hperm)
    (by rw [hcls]; exact hhead)

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.arr17ClosedR_proved
