/-
Erdős Problem 64 for cubic planar graphs: slot lemmas of the size-17 arrangement model, light form (agent R10F,
2026-12-10). The slot lemmas of `R10FMax17P` without the T54M geometry imports, for the RUN and FAM kill lemmas
(namespace `Arr17S`, so that a file can import this file and `R10FMax17P` together). Also the check that the 120
points of `T54M.pts120` have no class 18 and no palindromic class outside `symCls` (the side condition of
`MirrorNormAt`).
-/
module

public import Erdos64.Planar.Top.R10FWordB2
public import Erdos64.Planar.Top.T54M17Pts
public import Erdos64.Planar.HK.S5.BookCluster

/-!
# Slots (light)

* `nbr_congr`: the face across the position `a` of `f` depends only on `a mod |f|`.
* `slotGet_slots`: the slot `s` of a template is `⟨cls[s], ori[s], spos s, |chain|⟩`.
* `maxKill_spec`, `maxKill_pat`: a firing MAX record gives the digits of its pattern.
* `slot_lt`: a slot index with a class code other than 99 is below the number of slots.
* `live_slot`: the slot cluster of a live arrangement: in `Π_f`, with the class, the orientation and the position of
  the slot; the slot data; and WordAt.
* `pts120_sym`, `pts120_no18`: the side condition of `MirrorNormAt` holds for every point of `T54M.pts120`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17S

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The face across the position `a` of `f` depends only on `a mod |f|`. -/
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
    congr 1
    omega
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

/-- A slot index with a class code other than 99 is below the number of slots. -/
theorem slot_lt {a : Arr} {s x : ℕ} (hx : a.cls.getD s 99 = x) (hx99 : x ≠ 99) : s < a.cls.length := by
  by_contra hs
  have h0 : a.cls[s]? = none := List.getElem?_eq_none (by omega)
  rw [List.getD_eq_getElem?_getD, h0] at hx
  exact hx99 hx.symm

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

/-- **The side condition of `MirrorNormAt` for the 120 points**: every class with palindromic chain sizes in a point
of `T54M.pts120` is in `symCls`. -/
theorem pts120_sym : ∀ p ∈ T54M.pts120, ∀ c ∈ p, palin c = false ∨ c ∈ symCls := by
  decide +kernel

/-- No point of `T54M.pts120` has class 18 (S539335C, no mirror automorphism). -/
theorem pts120_no18 : ∀ p ∈ T54M.pts120, 18 ∉ p := by
  decide +kernel

end Erdos64.Planar.Top.R10F.Arr17S

end

#print axioms Erdos64.Planar.Top.R10F.Arr17S.nbr_congr
#print axioms Erdos64.Planar.Top.R10F.Arr17S.slotGet_slots
#print axioms Erdos64.Planar.Top.R10F.Arr17S.maxKill_pat
#print axioms Erdos64.Planar.Top.R10F.Arr17S.live_slot
#print axioms Erdos64.Planar.Top.R10F.Arr17S.pts120_sym
#print axioms Erdos64.Planar.Top.R10F.Arr17S.pts120_no18
