/-
Erdős Problem 64 for cubic planar graphs: MAX pilot of the size-17 certificates (agent R10F, 2026-12-10). The two most
used MAX records of the certificates (run 108: 24,782 of the 39,266 MAX records) are sound for every live arrangement,
in both orientations: class 6 (S35C, key 21) with the pattern `[(-1, 9)]`, and class 3 (S35a, key 2) with the pattern
`[(-2, 3), (-1, 9)]`. The geometric content is T54M's (extensions `hk21 ⊂ hk28` and `hk02 ⊂ hk15`, both orientations:
`k21f_x0`, `k21t_xk`, `k2f_x15`, `k2t_x15`); this file links them to `maxKill` through the slots and WordAt.
-/
module

public import Erdos64.Planar.Top.R10FWordB2
public import Erdos64.Planar.Top.T54MX21
public import Erdos64.Planar.Top.T54MX21T
public import Erdos64.Planar.Top.T54M19Ext
public import Erdos64.Planar.Top.T54M17X15Tb

/-!
# MAX pilot

* `MaxSoundN H`: the MAX obligation for normalised arrangements (coordinator decision of step 26).
* `slotGet_slots`: the slot `s` of a template is `⟨cls[s], ori[s], spos s, |chain|⟩`.
* `maxKill_spec`: a firing MAX record gives the digits of its pattern.
* `live_slot`: the slot cluster of a live arrangement (in `Π_f`, class, orientation, position) and WordAt.
* `max_c6p0`, `max_c3p6`: the two pilot patterns, both orientations.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The MAX obligation for normalised arrangements** (palindromic slots forward). -/
def MaxSoundN (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (s pid : ℕ), Live H D R a → Normal a →
    maxKill (slots a.cls a.ori a.gl 0) a.word s pid = true → False

theorem nbr_congr (H : HK.HKData G) (D : G.Dart) {a b : ℕ}
    (h : a % H.ρ.faceLen (H.ρ.face D) = b % H.ρ.faceLen (H.ρ.face D)) : H.ρ.nbr D a = H.ρ.nbr D b := by
  unfold RotationSystem.nbr
  rw [← fdart_mod_face H D a, h, fdart_mod_face H D b]

/-- The slot `s` of a template. -/
theorem slotGet_slots : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p s : ℕ), s < cs.length →
    s < os.length → s < gs.length → slotGet (slots cs os gs p) s =
      ⟨cs.getD s 99, os.getD s true, p + spos cs gs s, (chainOf (cs.getD s 99)).length⟩
  | c :: cs, o :: os, g :: gs, p, 0, _, _, _ => by
    show (⟨c, o, p, (chainOf c).length⟩ : Slot) = ⟨c, o, p + spos (c :: cs) (g :: gs) 0, (chainOf c).length⟩
    rw [spos_zero, Nat.add_zero]
  | c :: cs, o :: os, g :: gs, p, s + 1, h1, h2, h3 => by
    show slotGet (slots cs os gs (p + (chainOf c).length + g)) s = _
    rw [slotGet_slots cs os gs _ s (by simp at h1; omega) (by simp at h2; omega) (by simp at h3; omega), spos_succ]
    congr 1 <;> first | rfl | omega
  | [], _, _, _, _, h1, _, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, h2, _ => absurd h2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [], _, _, _, _, h3 => absurd h3 (Nat.not_lt_zero _)

/-- A firing MAX record gives the digits of its pattern. -/
theorem maxKill_spec {sl : List Slot} {w s pid : ℕ} (h : maxKill sl w s pid = true) :
    ∀ e ∈ (maxPats (slotGet sl s).c).getD pid [],
      getW w (if (slotGet sl s).o then ((slotGet sl s).p + e.1 + 9) % 17
        else ((slotGet sl s).p + (slotGet sl s).L + 24 - e.1) % 17) = e.2 := by
  unfold maxKill at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2

/-- A firing MAX record of a slot with known data gives the digits of its pattern. -/
theorem maxKill_pat {sl : List Slot} {w s pid : ℕ} (h : maxKill sl w s pid = true) {c : ℕ} {o : Bool} {p L : ℕ}
    (hsl : slotGet sl s = ⟨c, o, p, L⟩) :
    ∀ e ∈ (maxPats c).getD pid [], getW w (if o then (p + e.1 + 9) % 17 else (p + L + 24 - e.1) % 17) = e.2 := by
  have h' := maxKill_spec h
  rw [hsl] at h'
  exact h'

/-- **The slot cluster of a live arrangement**: a cluster of `Π_f` with the class and the orientation of the slot, at
the position of the slot; the slot data; and WordAt. -/
theorem live_slot {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hs : s < a.cls.length) :
    ∃ (r : ℕ) (c : Cluster H (H.ρ.face D)), c ∈ PiF H (H.ρ.face D) ∧ H.ρ.faceLen (H.ρ.face D) = 17 ∧
      classOf c = a.cls.getD s 99 ∧ mirOf c = !(a.ori.getD s true) ∧
      c.d₀ = H.ρ.fdart D (r + spos a.cls a.gl s) ∧
      slotGet (slots a.cls a.ori a.gl 0) s =
        ⟨a.cls.getD s 99, a.ori.getD s true, spos a.cls a.gl s, (chainOf (a.cls.getD s 99)).length⟩ ∧
      ∀ j < 17, getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r + j)) = getW a.word j := by
  obtain ⟨⟨h17, ⟨hF1, -⟩, -, -, -, -⟩, ⟨p, hv⟩, r, c, hR⟩ := hL
  obtain ⟨hlen1, hlen2, -, -⟩ := validArr_spec hv
  obtain ⟨hmem, -, -, hcls, -⟩ := id hR
  obtain ⟨hclass, hmir, hd0⟩ := hcls s hs
  refine ⟨r, c s, hF1 _ (hmem s hs), h17, hclass, hmir, hd0, ?_,
    fun j hj hne => (wordAt hv hR j hj).1 hne⟩
  rw [slotGet_slots a.cls a.ori a.gl 0 s hs (by omega) (by omega), Nat.zero_add]

theorem code6 : ∀ k < 37, codeOfKey k ≠ 6 ∨ k = 21 := by
  decide +kernel

theorem code3 : ∀ k < 37, codeOfKey k ≠ 3 := by
  decide +kernel

theorem key_class6 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 6) : keyOf c = 21 := by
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
      rcases code6 (keyOf c) (by omega) with h | h
      · exact absurd hx h
      · exact h

theorem key_class3 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hx : classOf c = 3) : keyOf c = 2 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at hx
  by_cases k1 : keyOf c = 1
  · rw [if_pos k1] at hx
    split_ifs at hx <;> omega
  · rw [if_neg k1] at hx
    by_cases k2 : keyOf c = 2
    · exact k2
    · rw [if_neg k2] at hx
      exact absurd hx (code3 (keyOf c) (by omega))

theorem slot_lt {a : Arr} {s x : ℕ} (hx : a.cls.getD s 99 = x) (hx99 : x ≠ 99) : s < a.cls.length := by
  by_contra hs
  have h0 : a.cls[s]? = none := List.getElem?_eq_none (by omega)
  rw [List.getD_eq_getElem?_getD, h0] at hx
  exact hx99 hx.symm

/-- **MAX pilot 1: class 6 (S35C, key 21), pattern `[(-1, 9)]`** (9,608 records), both orientations. -/
theorem max_c6p0 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc6 : a.cls.getD s 99 = 6)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 0 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc6 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hk : keyOf c = 21 := key_class6 c (hclass.trans hc6)
  have hm : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 7 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 7) % 17) = 9 :=
    maxKill_pat h hslot (7, 9) (by
      show (7, 9) ∈ (maxPats (a.cls.getD s 99)).getD 0 []
      rw [hc6]
      decide)
  have hL2 : (chainOf (a.cls.getD s 99)).length = 2 := by rw [hc6]; rfl
  rw [hL2] at hm
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  cases ho : a.ori.getD s true with
  | true =>
    rw [ho, if_pos (show true = true from rfl)] at hm
    have hj := hword ((spos a.cls a.gl s + 7 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 21 false := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_true]
    apply T54M.k21f_x0 H c hc h11 hT
    rw [h17, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 7 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj
  | false =>
    rw [ho, if_neg (show ¬(false = true) by decide)] at hm
    have hj := hword ((spos a.cls a.gl s + 2 + 24 - 7) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm]; norm_num)
    rw [hm] at hj
    have hT : c.T = Tree.tdxKeyT 21 true := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_false]
    have hpl : c.T.path.length = 3 := by rw [hT]; decide
    apply T54M.k21t_xk H c hc h11 hT
    rw [hpl, hd0, nbr_fdart]
    rw [nbr_congr H D (a := 3 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 2 + 24 - 7) % 17)
      (by rw [h17]; omega)]
    exact hj

/-- **MAX pilot 2: class 3 (S35a, key 2), pattern `[(-2, 3), (-1, 9)]`** (15,174 records), both orientations. -/
theorem max_c3p6 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) {s : ℕ} (hc3 : a.cls.getD s 99 = 3)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 6 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc3 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hk : keyOf c = 2 := key_class3 c (hclass.trans hc3)
  have hmem : ∀ e, e = (6, 3) ∨ e = (7, 9) → e ∈ (maxPats (a.cls.getD s 99)).getD 6 [] := by
    intro e he
    rw [hc3]
    rcases he with rfl | rfl <;> decide
  have hm3 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 6 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 6) % 17) = 3 :=
    maxKill_pat h hslot (6, 3) (hmem _ (Or.inl rfl))
  have hm9 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 7 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 7) % 17) = 9 :=
    maxKill_pat h hslot (7, 9) (hmem _ (Or.inr rfl))
  have hL2 : (chainOf (a.cls.getD s 99)).length = 2 := by rw [hc3]; rfl
  rw [hL2] at hm3 hm9
  have h11 : 11 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  cases ho : a.ori.getD s true with
  | true =>
    rw [ho, if_pos (show true = true from rfl)] at hm3 hm9
    have hj3 := hword ((spos a.cls a.gl s + 6 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm3]; norm_num)
    have hj9 := hword ((spos a.cls a.gl s + 7 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm9]; norm_num)
    rw [hm3] at hj3
    rw [hm9] at hj9
    have hT : c.T = Tree.tdxKeyT 2 false := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_true]
    refine T54M.k2f_x15 H c hc h11 hT ?_ ?_
    · rw [h17, hd0, nbr_fdart]
      rw [nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 7 + 9) % 17)
        (by rw [h17]; omega)]
      exact hj9
    · rw [h17, hd0, nbr_fdart]
      rw [nbr_congr H D (a := 17 - 2 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 6 + 9) % 17)
        (by rw [h17]; omega)]
      exact hj3
  | false =>
    rw [ho, if_neg (show ¬(false = true) by decide)] at hm3 hm9
    have hj3 := hword ((spos a.cls a.gl s + 2 + 24 - 6) % 17) (Nat.mod_lt _ (by norm_num))
      (by rw [hm3]; norm_num)
    have hj9 := hword ((spos a.cls a.gl s + 2 + 24 - 7) % 17) (Nat.mod_lt _ (by norm_num))
      (by rw [hm9]; norm_num)
    rw [hm3] at hj3
    rw [hm9] at hj9
    have hT : c.T = Tree.tdxKeyT 2 true := by rw [mirOf_spec c, hk, hmir, ho, Bool.not_false]
    refine T54M.k2t_x15 H c hc h11 hT ?_ ?_
    · rw [hd0, nbr_fdart]
      rw [nbr_congr H D (a := 2 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 2 + 24 - 7) % 17)
        (by rw [h17]; omega)]
      exact hj9
    · rw [hd0, nbr_fdart]
      rw [nbr_congr H D (a := 3 + (r + spos a.cls a.gl s)) (b := r + (spos a.cls a.gl s + 2 + 24 - 6) % 17)
        (by rw [h17]; omega)]
      exact hj3

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.slotGet_slots
#print axioms Erdos64.Planar.Top.R10F.Arr17C.maxKill_pat
#print axioms Erdos64.Planar.Top.R10F.Arr17C.live_slot
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c6p0
#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c3p6
