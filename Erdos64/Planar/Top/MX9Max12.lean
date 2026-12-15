/-
Erdős Problem 64 for cubic planar graphs: the MAX records (class 12, patterns 4 and 0) of the size-17 certificates
(agent MAX9, 2026-12-11). Class 12 (S36, key 11) has the chain `[3,6]`, not palindromic, so both orientations occur.
Pattern 4 `[(-1, 9)]` (186 records, run 109): a 9-face before the path (forward: `k11f_x0`, `hk11 ⊂ hk19`; backward,
mirrored position after the path: `k11t_xk`, `hk11.mirror ⊂ hk19.mirror`). Pattern 0 `[(-1, 6)]` (27 records): the
same with a 6-face (`k11f_x0s`, `hk11 ⊂ hk05`; `k11t_xks`, `hk11.mirror ⊂ hk05.mirror`).
-/
module

public import Erdos64.Planar.Top.R10FSlot17
public import Erdos64.Planar.Top.MX9K11F
public import Erdos64.Planar.Top.MX9K11T

/-!
# MAX pairs (12, 4) and (12, 0)

* `Max9.key_class12`: a cluster of class 12 has key 11.
* `max_c12p4`, `max_c12p0`: no live arrangement fires the MAX record `22 s 4` or `22 s 0` at a slot `s` of class 12,
  in either orientation.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem code12 : ∀ k < 37, codeOfKey k ≠ 12 ∨ k = 11 := by
  decide +kernel

/-- A cluster of class 12 has key 11. -/
theorem key_class12 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 12) : keyOf c = 11 := by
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
      rcases code12 (keyOf c) (by omega) with h | h
      · exact absurd hx h
      · exact h

end Erdos64.Planar.Top.R10F.Max9

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17S

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX pair (12, 4): class 12 (S36, key 11), pattern `[(-1, 9)]`**, both orientations. -/
theorem max_c12p4 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc12 : a.cls.getD s 99 = 12)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 4 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc12 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hk : keyOf c = 11 := Max9.key_class12 c (hclass.trans hc12)
  have hm : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 7 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 7) % 17) = 9 :=
    maxKill_pat h hslot (7, 9) (by
      show (7, 9) ∈ (maxPats (a.cls.getD s 99)).getD 4 []
      rw [hc12]
      decide)
  have hL2 : (chainOf (a.cls.getD s 99)).length = 2 := by rw [hc12]; rfl
  rw [hL2] at hm
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  cases ho : a.ori.getD s true with
  | true =>
    rw [ho, if_pos (show true = true from rfl)] at hm
    have hj := hword ((spos a.cls a.gl s + 7 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 11 false := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_true]
    apply Max9.k11f_x0 H c hc h11 hT
    rw [h17, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 7 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj
  | false =>
    rw [ho, if_neg (show ¬(false = true) by decide)] at hm
    have hj := hword ((spos a.cls a.gl s + 2 + 24 - 7) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 11 true := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_false]
    have hpl : c.T.path.length = 3 := by rw [hT]; decide
    apply Max9.k11t_xk H c hc h11 hT
    rw [hpl, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 3 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 2 + 24 - 7) % 17)
      (by rw [h17]; omega)]
    exact hj

/-- **MAX pair (12, 0): class 12 (S36, key 11), pattern `[(-1, 6)]`**, both orientations. -/
theorem max_c12p0 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc12 : a.cls.getD s 99 = 12)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 0 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc12 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hk : keyOf c = 11 := Max9.key_class12 c (hclass.trans hc12)
  have hm : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 7 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 7) % 17) = 6 :=
    maxKill_pat h hslot (7, 6) (by
      show (7, 6) ∈ (maxPats (a.cls.getD s 99)).getD 0 []
      rw [hc12]
      decide)
  have hL2 : (chainOf (a.cls.getD s 99)).length = 2 := by rw [hc12]; rfl
  rw [hL2] at hm
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  cases ho : a.ori.getD s true with
  | true =>
    rw [ho, if_pos (show true = true from rfl)] at hm
    have hj := hword ((spos a.cls a.gl s + 7 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 11 false := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_true]
    apply Max9.k11f_x0s H c hc h11 hT
    rw [h17, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 7 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj
  | false =>
    rw [ho, if_neg (show ¬(false = true) by decide)] at hm
    have hj := hword ((spos a.cls a.gl s + 2 + 24 - 7) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 11 true := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_false]
    have hpl : c.T.path.length = 3 := by rw [hT]; decide
    apply Max9.k11t_xks H c hc h11 hT
    rw [hpl, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 3 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 2 + 24 - 7) % 17)
      (by rw [h17]; omega)]
    exact hj

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Max9.key_class12
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c12p4
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c12p0
