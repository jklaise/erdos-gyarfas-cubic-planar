/-
Erdős Problem 64 for cubic planar graphs: the MAX record (class 6, pattern `[(2, 9)]`) of the size-17 certificates
(agent R10F, 2026-12-10). 8,235 records (run 109). Both orientations: forward by `r10f_k21f_xk` (no 9-face after the
path of `hk21`, extension into `hk33.mirror`), backward by `r10f_k21t_x0` (no 9-face before the path of `hk21.mirror`,
extension into `hk33`).
-/
module

public import Erdos64.Planar.Top.R10FMax17P
public import Erdos64.Planar.Top.R10FMax6p2F
public import Erdos64.Planar.Top.R10FMax6p2B2

/-!
# MAX pair (6, 2)

`max_c6p2`: no live arrangement fires the MAX record `22 s 2` at a slot `s` of class 6 (S35C, key 21), in either
orientation.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX pair (6, 2): class 6 (S35C, key 21), pattern `[(2, 9)]`**, both orientations. -/
theorem max_c6p2 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc6 : a.cls.getD s 99 = 6)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 2 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc6 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hk : keyOf c = 21 := key_class6 c (hclass.trans hc6)
  have hm : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 10 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 10) % 17) = 9 :=
    maxKill_pat h hslot (10, 9) (by
      show (10, 9) ∈ (maxPats (a.cls.getD s 99)).getD 2 []
      rw [hc6]
      decide)
  have hL2 : (chainOf (a.cls.getD s 99)).length = 2 := by rw [hc6]; rfl
  rw [hL2] at hm
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  cases ho : a.ori.getD s true with
  | true =>
    rw [ho, if_pos (show true = true from rfl)] at hm
    have hj := hword ((spos a.cls a.gl s + 10 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 21 false := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_true]
    have hpl : c.T.path.length = 3 := by rw [hT]; decide
    apply Max17.r10f_k21f_xk H c hc h11 hT
    rw [hpl, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 3 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 10 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj
  | false =>
    rw [ho, if_neg (show ¬(false = true) by decide)] at hm
    have hj := hword ((spos a.cls a.gl s + 2 + 24 - 10) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 21 true := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_false]
    apply Max17.r10f_k21t_x0 H c hc h11 hT
    rw [h17, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 2 + 24 - 10) % 17)
      (by rw [h17]; omega)]
    exact hj

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c6p2
