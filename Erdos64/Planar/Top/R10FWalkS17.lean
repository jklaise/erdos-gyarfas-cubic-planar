/-
Erdős Problem 64 for cubic planar graphs: the kill obligations of the size-17 tree walk (agent R10F, 2026-12-11, item 4
steps 1-2). `MaxSound15` from the 15 MAX pair theorems (6 of R10F, 9 of MAX9); `WalkSound` from T54M's RUN and FAM
theorems.
-/
module

public import Erdos64.Planar.Top.R10FWalk17D
public import Erdos64.Planar.Top.R10FMax17P
public import Erdos64.Planar.Top.R10FMax6p2
public import Erdos64.Planar.Top.R10FMax0p25
public import Erdos64.Planar.Top.R10FMax0p26
public import Erdos64.Planar.Top.R10FMax0p33
public import Erdos64.Planar.Top.MX9Max7
public import Erdos64.Planar.Top.MX9Max12
public import Erdos64.Planar.Top.MX9Max5
public import Erdos64.Planar.Top.MX9Max34
public import Erdos64.Planar.Top.MX9Max0p34
public import Erdos64.Planar.Top.T54M21RunS2c
public import Erdos64.Planar.Top.T54M22FamN6

/-!
# The kill obligations

* `maxSound15_proved : MaxSound15 H` (the 15 pairs of `allowed15`).
* `walkSound_proved : WalkSound H` (`T54M.runSoundAt_proved`, `T54M.famSoundN_proved`, `maxSound15_proved`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX on the 15 pairs of `allowed15`.** -/
theorem maxSound15_proved (H : HK.HKData G) : MaxSound15 H := by
  intro D R a s pid hL hN hmem hk
  simp only [allowed15, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hmem
  obtain ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ |
    ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ := hmem
  · exact max_c3p6 hL hc hk
  · exact max_c6p0 hL hc hk
  · exact max_c6p2 hL hc hk
  · exact max_c0p26 hL hN hc hk
  · exact max_c0p25 hL hN hc hk
  · exact max_c0p33 hL hN hc hk
  · exact max_c7p0 hL hN hc hk
  · exact max_c12p4 hL hc hk
  · exact max_c5p6 hL hN hc hk
  · exact max_c5p5 hL hN hc hk
  · exact max_c7p1 hL hN hc hk
  · exact max_c3p1 hL hc hk
  · exact max_c0p34 hL hN hc hk
  · exact max_c4p1 hL hc hk
  · exact max_c12p0 hL hc hk

/-- **The kill obligations of the tree walk.** -/
theorem walkSound_proved (H : HK.HKData G) : WalkSound H :=
  ⟨T54M.runSoundAt_proved H, T54M.famSoundN_proved H, maxSound15_proved H⟩

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.maxSound15_proved
#print axioms Erdos64.Planar.Top.R10F.Arr17C.walkSound_proved
