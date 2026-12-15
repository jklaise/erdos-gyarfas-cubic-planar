/-
Erdős Problem 64 for cubic planar graphs: the MAX records (class 7, patterns 0 and 1) of the size-17 certificates
(agent MAX9, 2026-12-11). Class 7 (S353, key 4) has palindromic chain sizes `[3,5,3]`, so only the forward
orientation occurs in a normalised arrangement. Pattern 0 `[(-1, 9)]` (437 records, run 109): a 9-face before the
path, against T54M's `k04f_x0` (`hk04 ⊂ hk13`). Pattern 1 `[(3, 9)]` (106 records): a 9-face after the path, against
T54M's `k04f_xk` (`hk04 ⊂ hk13.mirror` through the mirror relabelling of the symmetric type `hk04`).
-/
module

public import Erdos64.Planar.Top.R10FSlot17
public import Erdos64.Planar.Top.T54MK04

/-!
# MAX pairs (7, 0) and (7, 1)

* `Max9.key_class7`: a cluster of class 7 has key 4.
* `max_c7p0`, `max_c7p1`: no live normalised arrangement fires the MAX record `22 s 0` or `22 s 1` at a slot `s` of
  class 7.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem code7 : ∀ k < 37, codeOfKey k ≠ 7 ∨ k = 4 := by
  decide +kernel

/-- A cluster of class 7 has key 4. -/
theorem key_class7 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 7) : keyOf c = 4 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at hx
  by_cases k1 : keyOf c = 1
  · rw [if_pos k1] at hx
    split_ifs at hx <;> omega
  · rw [if_neg k1] at hx
    by_cases k2 : keyOf c = 2
    · rw [if_pos k2] at hx
      split_ifs at hx <;> omega
    · rw [if_neg k2] at hx
      rcases code7 (keyOf c) (by omega) with h | h
      · exact absurd hx h
      · exact h

end Erdos64.Planar.Top.R10F.Max9

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17S

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX pair (7, 0): class 7 (S353, key 4), pattern `[(-1, 9)]`**, forward orientation (normalised
arrangements). -/
theorem max_c7p0 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) (hN : Normal a) {s : ℕ} (hc7 : a.cls.getD s 99 = 7)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 0 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc7 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hori : a.ori.getD s true = true := hN s hs (by rw [hc7]; decide)
  have hk : keyOf c = 4 := Max9.key_class7 c (hclass.trans hc7)
  have hm : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 7 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 7) % 17) = 9 :=
    maxKill_pat h hslot (7, 9) (by
      show (7, 9) ∈ (maxPats (a.cls.getD s 99)).getD 0 []
      rw [hc7]
      decide)
  rw [hori, if_pos (show true = true from rfl)] at hm
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  have hj := hword ((spos a.cls a.gl s + 7 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
  rw [hm] at hj
  have hT : c.T = Tree.tdxKeyT 4 false := by rw [mirOf_spec c, hk, hmir, hori, Bool.not_true]
  apply T54M.k04f_x0 H c hc h11 hT
  rw [h17, hd0, nbr_fdart]
  rw [nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 7 + 9) % 17)
    (by rw [h17]; omega)]
  exact hj

/-- **MAX pair (7, 1): class 7 (S353, key 4), pattern `[(3, 9)]`**, forward orientation (normalised
arrangements). -/
theorem max_c7p1 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) (hN : Normal a) {s : ℕ} (hc7 : a.cls.getD s 99 = 7)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 1 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc7 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hori : a.ori.getD s true = true := hN s hs (by rw [hc7]; decide)
  have hk : keyOf c = 4 := Max9.key_class7 c (hclass.trans hc7)
  have hm : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 11 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 11) % 17) = 9 :=
    maxKill_pat h hslot (11, 9) (by
      show (11, 9) ∈ (maxPats (a.cls.getD s 99)).getD 1 []
      rw [hc7]
      decide)
  rw [hori, if_pos (show true = true from rfl)] at hm
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  have hj := hword ((spos a.cls a.gl s + 11 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
  rw [hm] at hj
  have hT : c.T = Tree.tdxKeyT 4 false := by rw [mirOf_spec c, hk, hmir, hori, Bool.not_true]
  have hpl : c.T.path.length = 4 := by rw [hT]; decide
  apply T54M.k04f_xk H c hc h11 hT
  rw [hpl, hd0, nbr_fdart]
  rw [nbr_congr H D (a := 4 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 11 + 9) % 17)
    (by rw [h17]; omega)]
  exact hj

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Max9.key_class7
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c7p0
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c7p1
