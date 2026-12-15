/-
Erdős Problem 64 for cubic planar graphs: the transfer of charge of [HK] Section 5.
-/
module

public import Erdos64.Planar.HK.S5.Charge
public import Erdos64.Planar.HK.S2.Base
public import Erdos64.Planar.HK.Vertex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The transfer of charge

Every transfer is written on darts. A dart `d` (tail `d.fst`, head `d.snd`) carries three legs:

* the vertex leg: the vertex `d.fst` sends `ownAmt d` to the face `face d` (Rules 12–15);
* the direct leg: the face `face d` sends `dir d` to the face `face d.symm` (the neighbour across
  the edge of `d`; Rules 1–11);
* the link leg (Remark 1): the face `face (rot (rot d))` sends `lnk d` to the vertex `d.fst`, which
  forwards it to `d.snd`, which forwards it to the face `face (rot (rot d.symm))`.

The vertices are the only elements with an own rule (12–15), and the link legs cancel at every
vertex. So the vertex identity `chStar (inl v) = 0` and the sum identity `∑ chStar = 8` hold for
**any** direct and link amounts `dir` and `lnk`; the concrete tables of Rules 1–11 enter only in
Lemma 5.2 (`Small.lean`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Rule 12–14 patterns on the three sizes `a, b, c` at a vertex. -/
def P12 (a b c : ℕ) : Prop :=
  (a = 3 ∧ 9 ≤ b ∧ 9 ≤ c) ∨ (b = 3 ∧ 9 ≤ c ∧ 9 ≤ a) ∨ (c = 3 ∧ 9 ≤ a ∧ 9 ≤ b)

/-- Rule 13 pattern: the sizes `{3, 6, ≥ 9}` at a vertex. -/
def P13 (a b c : ℕ) : Prop :=
  (a = 3 ∧ ((b = 6 ∧ 9 ≤ c) ∨ (c = 6 ∧ 9 ≤ b))) ∨
    (b = 3 ∧ ((c = 6 ∧ 9 ≤ a) ∨ (a = 6 ∧ 9 ≤ c))) ∨
    (c = 3 ∧ ((a = 6 ∧ 9 ≤ b) ∨ (b = 6 ∧ 9 ≤ a)))

/-- Rule 14 pattern: the sizes `{3, 5, ≥ 9}` at a vertex. -/
def P14 (a b c : ℕ) : Prop :=
  (a = 3 ∧ ((b = 5 ∧ 9 ≤ c) ∨ (c = 5 ∧ 9 ≤ b))) ∨
    (b = 3 ∧ ((c = 5 ∧ 9 ≤ a) ∨ (a = 5 ∧ 9 ≤ c))) ∨
    (c = 3 ∧ ((a = 5 ∧ 9 ≤ b) ∨ (b = 5 ∧ 9 ≤ a)))

theorem P12_rot (a b c : ℕ) : P12 a b c ↔ P12 b c a := by
  unfold P12; tauto

theorem P13_rot (a b c : ℕ) : P13 a b c ↔ P13 b c a := by
  unfold P13; tauto

theorem P14_rot (a b c : ℕ) : P14 a b c ↔ P14 b c a := by
  unfold P14; tauto

/-- Rule 14(b) at a vertex `v`: the `5`-face at `v` is adjacent to exactly two `3`-faces, and every
neighbour of `v` is incident to a `3`-face. -/
def R14b (H : HK.HKData G) (v : V) : Prop :=
  (∃ F : H.ρ.Face, H.ρ.faceLen F = 5 ∧ v ∈ H.ρ.faceVerts F ∧
    ∃ g₁ g₂ : H.ρ.Face, g₁ ≠ g₂ ∧ H.ρ.faceLen g₁ = 3 ∧ H.ρ.faceLen g₂ = 3 ∧
      H.FaceAdj F g₁ ∧ H.FaceAdj F g₂ ∧
      ∀ g : H.ρ.Face, H.ρ.faceLen g = 3 → H.FaceAdj F g → g = g₁ ∨ g = g₂) ∧
  ∀ y : V, G.Adj v y → ∃ F : H.ρ.Face, H.ρ.faceLen F = 3 ∧ y ∈ H.ρ.faceVerts F

/-- The amount a vertex sends to a face at it, given the sizes `a, b, c` of the three faces at the
vertex (the face receiving is the one of size `a`) and the Rule 14(b) condition `r`
(Rules 12–15 of [HK]). -/
noncomputable def ownVal (a b c : ℕ) (r : Prop) : ℚ :=
  if P12 a b c then (if 9 ≤ a then 1 / 2 else 0)
  else if P13 a b c then (if a = 6 then 1 / 3 else if 9 ≤ a then 2 / 3 else 0)
  else if P14 a b c then
    (if r then (if 9 ≤ a then 2 / 3 else if a = 5 then 1 / 3 else 0)
      else (if 9 ≤ a then 1 else 0))
  else 1 / 3

/-- The own amount of a dart: the vertex `d.fst` sends it to `face d`. -/
noncomputable def ownAmt (H : HK.HKData G) (d : G.Dart) : ℚ :=
  ownVal (H.ρ.faceLen (H.ρ.face d)) (H.ρ.faceLen (H.ρ.face (H.ρ.rot d)))
    (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d)))) (R14b H d.fst)

/-- The transfer: the sum of the three legs of every dart. -/
noncomputable def send (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (x y : V ⊕ H.ρ.Face) : ℚ :=
  ∑ d : G.Dart,
    ((if x = Sum.inl d.fst ∧ y = Sum.inr (H.ρ.face d) then ownAmt H d else 0) +
      (if x = Sum.inr (H.ρ.face d) ∧ y = Sum.inr (H.ρ.face d.symm) then dir d else 0) +
      (if x = Sum.inr (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ∧ y = Sum.inl d.fst then lnk d else 0) +
      (if x = Sum.inl d.fst ∧ y = Sum.inl d.snd then lnk d else 0) +
      (if x = Sum.inl d.snd ∧ y = Sum.inr (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) then lnk d
        else 0))

/-- The modified charge `ch* x = ch x - ∑ y send x y + ∑ y send y x`. -/
noncomputable def chStar (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (x : V ⊕ H.ρ.Face) : ℚ :=
  ch H x - ∑ y, send H dir lnk x y + ∑ y, send H dir lnk y x

/-- Transfers conserve the total charge: `∑ ch* = ∑ ch = 8`. -/
theorem sum_chStar (H : HK.HKData G) (dir lnk : G.Dart → ℚ) :
    ∑ x, chStar H dir lnk x = 8 := by
  have hsw : ∑ x, ∑ y, send H dir lnk y x = ∑ x, ∑ y, send H dir lnk x y :=
    Finset.sum_comm
  unfold chStar
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsw, sum_ch H]
  ring

/-- The three vertex amounts at a vertex with face sizes `a, b, c` add up to `1` ([HK] Rules 12–15:
each vertex sends exactly `1`). -/
theorem ownVal_three (a b c : ℕ) (r : Prop) :
    ownVal a b c r + ownVal b c a r + ownVal c a b r = 1 := by
  unfold ownVal
  by_cases h12 : P12 a b c
  · have h12b := (P12_rot a b c).1 h12
    have h12c := (P12_rot b c a).1 h12b
    simp only [h12, h12b, h12c, ↓reduceIte]
    unfold P12 at h12
    split_ifs <;> first | omega | norm_num
  · have h12b : ¬ P12 b c a := fun h => h12 ((P12_rot a b c).2 h)
    have h12c : ¬ P12 c a b := fun h => h12b ((P12_rot b c a).2 h)
    by_cases h13 : P13 a b c
    · have h13b := (P13_rot a b c).1 h13
      have h13c := (P13_rot b c a).1 h13b
      simp only [h12, h12b, h12c, h13, h13b, h13c, ↓reduceIte]
      unfold P13 at h13
      split_ifs <;> first | omega | norm_num
    · have h13b : ¬ P13 b c a := fun h => h13 ((P13_rot a b c).2 h)
      have h13c : ¬ P13 c a b := fun h => h13b ((P13_rot b c a).2 h)
      by_cases h14 : P14 a b c
      · have h14b := (P14_rot a b c).1 h14
        have h14c := (P14_rot b c a).1 h14b
        simp only [h12, h12b, h12c, h13, h13b, h13c, h14, h14b, h14c, ↓reduceIte]
        unfold P14 at h14
        split_ifs <;> first | omega | norm_num
      · have h14b : ¬ P14 b c a := fun h => h14 ((P14_rot a b c).2 h)
        have h14c : ¬ P14 c a b := fun h => h14b ((P14_rot b c a).2 h)
        simp only [h12, h12b, h12c, h13, h13b, h13c, h14, h14b, h14c, ↓reduceIte]
        norm_num

/-- Every vertex lies on a dart (the graph is cubic). -/
theorem exists_dart_at (H : HK.HKData G) (v : V) : ∃ e : G.Dart, e.fst = v := by
  have hpos : 0 < G.degree v := by
    rw [H.cubic v]
    norm_num
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 hpos
  exact ⟨⟨(v, w), hw⟩, rfl⟩

/-- The own amounts of the three darts at a vertex add up to `1`. -/
theorem own_sum (H : HK.HKData G) (v : V) :
    ∑ d ∈ univ.filter (fun d : G.Dart => d.fst = v), ownAmt H d = 1 := by
  obtain ⟨e, he⟩ := exists_dart_at H v
  have hset : univ.filter (fun d : G.Dart => d.fst = v) =
      {e, H.ρ.rot e, H.ρ.rot (H.ρ.rot e)} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hd
      exact H.ρ.eq_or_eq_rot_or_eq_rot_rot H.cubic e d (hd.trans he.symm)
    · rintro (h | h | h) <;> subst h <;> simp [RotationSystem.fst_rot, he]
  have hn1 : e ∉ ({H.ρ.rot e, H.ρ.rot (H.ρ.rot e)} : Finset G.Dart) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(H.ρ.rot_ne_self H.cubic e).symm, (H.ρ.rot_rot_ne_self H.cubic e).symm⟩
  have hn2 : H.ρ.rot e ∉ ({H.ρ.rot (H.ρ.rot e)} : Finset G.Dart) := by
    simp only [mem_singleton]
    exact H.ρ.rot_ne_rot_rot H.cubic e
  have h1 : ownAmt H (H.ρ.rot e) = ownVal (H.ρ.faceLen (H.ρ.face (H.ρ.rot e)))
      (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot e)))) (H.ρ.faceLen (H.ρ.face e))
      (R14b H e.fst) := by
    unfold ownAmt
    rw [H.ρ.rot_rot_rot H.cubic e, H.ρ.fst_rot]
  have h2 : ownAmt H (H.ρ.rot (H.ρ.rot e)) = ownVal (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot e))))
      (H.ρ.faceLen (H.ρ.face e)) (H.ρ.faceLen (H.ρ.face (H.ρ.rot e))) (R14b H e.fst) := by
    unfold ownAmt
    simp only [H.ρ.rot_rot_rot H.cubic e, H.ρ.fst_rot]
  rw [hset, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, h1, h2]
  have h3 := ownVal_three (H.ρ.faceLen (H.ρ.face e)) (H.ρ.faceLen (H.ρ.face (H.ρ.rot e)))
    (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot e)))) (R14b H e.fst)
  have h0 : ownAmt H e = ownVal (H.ρ.faceLen (H.ρ.face e))
      (H.ρ.faceLen (H.ρ.face (H.ρ.rot e))) (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot e))))
      (R14b H e.fst) := rfl
  rw [h0]
  linarith

/-- `∑ y, (if p ∧ y = b then c else 0) = if p then c else 0`. -/
theorem sum_ite_and_right {α : Type*} [Fintype α] [DecidableEq α] (p : Prop) [Decidable p] (b : α)
    (c : ℚ) :
    ∑ y : α, (if p ∧ y = b then c else 0) = if p then c else 0 := by
  by_cases hp : p <;> simp [hp]

/-- `∑ y, (if y = a ∧ q then c else 0) = if q then c else 0`. -/
theorem sum_ite_and_left {α : Type*} [Fintype α] [DecidableEq α] (q : Prop) [Decidable q] (a : α)
    (c : ℚ) :
    ∑ y : α, (if y = a ∧ q then c else 0) = if q then c else 0 := by
  by_cases hq : q <;> simp [hq]

/-- The sum of the transfers out of a vertex. -/
theorem sum_send_inl (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (v : V) :
    ∑ y, send H dir lnk (Sum.inl v) y =
      ∑ d : G.Dart, ((if v = d.fst then ownAmt H d + lnk d else 0) +
        (if v = d.snd then lnk d else 0)) := by
  unfold send
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [Finset.sum_add_distrib, sum_ite_and_right, sum_ite_and_left, Sum.inl.injEq,
    reduceCtorEq, ↓reduceIte, add_zero, zero_add, false_and, and_false]
  split_ifs <;> ring

/-- The sum of the transfers into a vertex. -/
theorem sum_send_to_inl (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (v : V) :
    ∑ y, send H dir lnk y (Sum.inl v) =
      ∑ d : G.Dart, ((if v = d.fst then lnk d else 0) + (if v = d.snd then lnk d else 0)) := by
  unfold send
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [Finset.sum_add_distrib, sum_ite_and_right, sum_ite_and_left, Sum.inl.injEq,
    reduceCtorEq, ↓reduceIte, add_zero, zero_add, false_and, and_false]

/-- [HK] 5.1v: every vertex ends with modified charge `0`: it sends exactly `1` by its own rule,
and every charge that enters it is forwarded (the link legs cancel). -/
theorem chStar_inl (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (v : V) :
    chStar H dir lnk (Sum.inl v) = 0 := by
  unfold chStar
  rw [sum_send_inl, sum_send_to_inl]
  simp only [ch]
  have hown := own_sum H v
  rw [Finset.sum_filter] at hown
  have key : ∑ d : G.Dart, ((if v = d.fst then ownAmt H d + lnk d else 0) +
        (if v = d.snd then lnk d else 0)) -
      ∑ d : G.Dart, ((if v = d.fst then lnk d else 0) + (if v = d.snd then lnk d else 0)) =
      ∑ d : G.Dart, (if d.fst = v then ownAmt H d else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h : v = d.fst
    · rw [if_pos h, if_pos h.symm]
      split_ifs <;> ring
    · rw [if_neg h, if_neg (show ¬ (d.fst = v) from fun h' => h h'.symm)]
      split_ifs <;> ring
  linarith

end Erdos64.Planar.HK.S5

end
