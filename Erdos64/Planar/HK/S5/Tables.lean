/-
Erdős Problem 64 for cubic planar graphs: the concrete direct and link amounts of [HK] Rules 1–11.
-/
module

public import Erdos64.Planar.HK.S5.Small

/-!
# The tables of Rules 1–11

Every rule is read from a dart `d`, so that the amounts are given positionally: `nz H d k` is the
length of the neighbour across the `k`-th edge of the face of `d` (`nbr d k`, so `nz H d 0` is the
length of the receiver `face d.symm`). The direct amount `dir H d` is the amount that the face
`face d` sends across the edge of `d` to `face d.symm` (Rules 1–7, 9, 10). The link amount
`lnk H d` is the amount of a link through `d` (Remark 1): the sender is `face (rot (rot d))`, the
link vertex is `d.fst`, and the receiver is `face (rot (rot d.symm))`.

**Per-route reading (Rules 8 and 11, as in the Table 5.4 engine).** A face of type (6,6,6) or
(6,6,6,6,6) sends `1` (resp. `1/6`) through *each link route* to a semi-adjacent face of length
at least `9` (resp. `10`): each link route carries its own amount, and two routes to the same
face each carry it. For the faces of [HK] the routes to one face are distinct (not proved here for
Rule 11), so this is the rule as stated.

Gates: a non-zero direct amount needs a sender of length `3` or `5` and a receiver of length at
least `7`; a non-zero link needs a sender of length `3` or `5` and a receiver of length at least `7`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The length of the neighbour across the `k`-th edge of the face of `d`, read from `d`. -/
noncomputable def nz (H : HK.HKData G) (d : G.Dart) (k : ℕ) : ℕ := H.ρ.faceLen (H.ρ.nbr d k)

/-- `arr x y z p q r`: the three values `x, y, z` carry the predicates `p, q, r` in some order. -/
def arr (x y z : ℕ) (p q r : ℕ → Prop) : Prop :=
  (p x ∧ q y ∧ r z) ∨ (p x ∧ q z ∧ r y) ∨ (p y ∧ q x ∧ r z) ∨
    (p y ∧ q z ∧ r x) ∨ (p z ∧ q x ∧ r y) ∨ (p z ∧ q y ∧ r x)

/-- Adjacency of two distinct faces (sharing an edge). -/
def Adjc (H : HK.HKData G) (f g : H.ρ.Face) : Prop := f ≠ g ∧ H.FaceAdj f g

/-- Semi-adjacency of a link: distinct faces that do not share an edge. -/
def Semi (H : HK.HKData G) (f g : H.ρ.Face) : Prop := f ≠ g ∧ ¬ H.FaceAdj f g

/-- The Rule 4(b) test: some `3`-face `g ≠ f` adjacent to the `5`-neighbour `f1` of `f` is
vertex-disjoint from the neighbour `h` of `f`. -/
def dis4 (H : HK.HKData G) (d : G.Dart) (x : ℕ) : Prop :=
  ∃ g : H.ρ.Face, H.ρ.faceLen g = 3 ∧ g ≠ H.ρ.face d ∧
    (∃ p, p < 3 ∧ nz H d p = 5 ∧ Adjc H (H.ρ.nbr d p) g) ∧
    Disjoint (H.ρ.faceVerts (H.ρ.nbr d x)) (H.ρ.faceVerts g)

/-- The Rule 4(b) condition: the `5`-neighbour of `f` is adjacent to a `3`-face `g ≠ f`. -/
def R4bcond (H : HK.HKData G) (d : G.Dart) : Prop :=
  ∃ p, p < 3 ∧ nz H d p = 5 ∧ ∃ g : H.ρ.Face, H.ρ.faceLen g = 3 ∧ g ≠ H.ρ.face d ∧
    Adjc H (H.ρ.nbr d p) g

/-- The Rule 4(b) amounts: the receiver `k`-th neighbour (`k` the other neighbour of length at
least `10`) gets `5/6` if it is disjoint from the `3`-face of the rule and the other is not; the
receiver gets `1/6` in the converse case, and `1/2` in the two remaining cases (never reached when
Lemma R4b holds: exactly one of `f2, f3` is disjoint from `g`). -/
noncomputable def amt4b (H : HK.HKData G) (d : G.Dart) : ℚ :=
  let k := if nz H d 1 = 5 then 2 else 1
  if dis4 H d 0 ∧ ¬ dis4 H d k then 5 / 6
  else if dis4 H d k ∧ ¬ dis4 H d 0 then 1 / 6 else 1 / 2

/-- The Rule 5(b) condition: a `3`-face `g ≠ f` is adjacent to both the `5`-neighbour and the
`9`-neighbour of `f`. -/
def R5bcond (H : HK.HKData G) (d : G.Dart) : Prop :=
  ∃ p q, p < 3 ∧ q < 3 ∧ nz H d p = 5 ∧ nz H d q = 9 ∧
    ∃ g : H.ρ.Face, H.ρ.faceLen g = 3 ∧ g ≠ H.ρ.face d ∧
      Adjc H (H.ρ.nbr d p) g ∧ Adjc H (H.ρ.nbr d q) g

/-- The direct amount of a `3`-face (Rules 1–7 and 8: the `(6,6,6)` case sends only by links),
read from `d`: the receiver across `d` is `nz H d 0`. -/
noncomputable def dir3 (H : HK.HKData G) (d : G.Dart) : ℚ :=
  if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => 11 ≤ t) (fun t => 11 ≤ t) (fun t => 11 ≤ t) ∨
      arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 10) (fun t => t = 10)
        (fun t => 10 ≤ t) then 1 / 3
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 10) (fun t => 11 ≤ t)
      (fun t => 11 ≤ t) then
    (if nz H d 0 = 10 then 1 / 5 else if 11 ≤ nz H d 0 then 2 / 5 else 0)
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 9) (fun t => 11 ≤ t)
      (fun t => 11 ≤ t) then
    (if 11 ≤ nz H d 0 then 1 / 2 else 0)
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 5) (fun t => 10 ≤ t)
      (fun t => 10 ≤ t) then
    (if 10 ≤ nz H d 0 then (if R4bcond H d then amt4b H d else 1 / 2) else 0)
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 5) (fun t => t = 9)
      (fun t => 11 ≤ t) then
    (if R5bcond H d then (if nz H d 0 = 9 then 0 else if 11 ≤ nz H d 0 then 1 else 0)
      else (if nz H d 0 = 9 then 1 / 6 else if 11 ≤ nz H d 0 then 5 / 6 else 0))
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 6) (fun t => t = 9)
      (fun t => 11 ≤ t) then
    (if nz H d 0 = 9 then 1 / 6 else if 11 ≤ nz H d 0 then 5 / 6 else 0)
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 6) (fun t => 10 ≤ t)
      (fun t => 10 ≤ t) then
    (if 10 ≤ nz H d 0 then 1 / 2 else 0)
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 6) (fun t => t = 6)
      (fun t => 10 ≤ t) then
    (if 10 ≤ nz H d 0 then 4 / 3 else 0)
  else if arr (nz H d 0) (nz H d 1) (nz H d 2) (fun t => t = 6) (fun t => t = 6)
      (fun t => t = 9) then
    (if nz H d 0 = 9 then 2 / 3 else 0)
  else 0

/-- The direct amount of a `5`-face (Rules 9 and 10), read from `d`. -/
noncomputable def dir5 (H : HK.HKData G) (d : G.Dart) : ℚ :=
  if (∀ k < 5, nz H d k ≠ 3) ∧ (∃ a b, a < b ∧ b < 5 ∧ 7 ≤ nz H d a ∧ 7 ≤ nz H d b) ∧
      7 ≤ nz H d 0 then 1 / 3
  else if (∀ k < 5, nz H d k ≠ 3) ∧ 10 ≤ nz H d 0 ∧ nz H d 1 = 6 ∧ nz H d 2 = 6 ∧
      nz H d 3 = 6 ∧ nz H d 4 = 6 then 2 / 3
  else 0

/-- The direct amount of a dart: the face `face d` sends it across the edge of `d`. -/
noncomputable def dir (H : HK.HKData G) (d : G.Dart) : ℚ :=
  if H.ρ.faceLen (H.ρ.face d) = 3 then dir3 H d
  else if H.ρ.faceLen (H.ρ.face d) = 5 then dir5 H d else 0

/-- The link amount of a dart `d` (Remark 1). Let `e = rot (rot d)`, a dart of the sender
`face e`, whose tail is `d.fst`. The sender is a `3`-face with neighbour lengths `6, 9, 6` at
`e` (Rule 7(b)), sending `2/3` through the route to a receiver of length at least `7`; or a
`3`-face with neighbour lengths `6, 6, 6` (Rule 8), sending `1` *per route* to a receiver of length
at least `9`; or a `5`-face with neighbour lengths `6, 6, 6, 6, 6` (Rule 11), sending `1/6` *per
route* to a receiver of length at least `10`. The receiver is `face (rot (rot d.symm))` and must
be semi-adjacent to the sender. -/
noncomputable def lnk (H : HK.HKData G) (d : G.Dart) : ℚ :=
  if Semi H (H.ρ.face (H.ρ.rot (H.ρ.rot d))) (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) then
    (if H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 3 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 0 = 6 ∧
        nz H (H.ρ.rot (H.ρ.rot d)) 1 = 9 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 2 = 6 ∧
        7 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) then 2 / 3 else 0) +
    (if H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 3 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 0 = 6 ∧
        nz H (H.ρ.rot (H.ρ.rot d)) 1 = 6 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 2 = 6 ∧
        9 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) then 1 else 0) +
    (if H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 5 ∧
        (∀ k < 5, nz H (H.ρ.rot (H.ρ.rot d)) k = 6) ∧
        10 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) then 1 / 6 else 0)
  else 0

theorem nz_zero (H : HK.HKData G) (d : G.Dart) : nz H d 0 = H.ρ.faceLen (H.ρ.face d.symm) := by
  unfold nz RotationSystem.nbr
  rw [H.ρ.fdart_zero]

theorem dir3_zero (H : HK.HKData G) (d : G.Dart) (h : nz H d 0 < 7) : dir3 H d = 0 := by
  unfold dir3
  split_ifs <;> first | rfl | (simp only [arr] at *; omega) | norm_num

theorem dir5_zero (H : HK.HKData G) (d : G.Dart) (h : nz H d 0 < 7) : dir5 H d = 0 := by
  unfold dir5
  split_ifs with h1 h2
  · exact absurd h1.2.2 (by omega)
  · exact absurd h2.2.1 (by omega)
  · rfl

/-- Gate: a direct amount into a face of length below `7` is zero. -/
theorem dir_recv (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d.symm) < 7) :
    dir H d = 0 := by
  have h0 : nz H d 0 < 7 := by rw [nz_zero]; exact h
  unfold dir
  split_ifs
  · exact dir3_zero H d h0
  · exact dir5_zero H d h0
  · rfl

/-- Gate: a direct amount out of a face of length other than `3, 5` is zero. -/
theorem dir_sender (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) ≠ 3)
    (h5 : H.ρ.faceLen (H.ρ.face d) ≠ 5) : dir H d = 0 := by
  unfold dir
  rw [if_neg h3, if_neg h5]

/-- Gate: a link into a face of length below `7` is zero. -/
theorem lnk_recv (H : HK.HKData G) (d : G.Dart)
    (h : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) < 7) : lnk H d = 0 := by
  have h7 : ¬ 7 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) := by omega
  have h9 : ¬ 9 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) := by omega
  have h10 : ¬ 10 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) := by omega
  unfold lnk
  split_ifs <;> simp_all

/-- Gate: a link out of a face of length other than `3, 5` is zero. -/
theorem lnk_sender (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 3)
    (h5 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 5) : lnk H d = 0 := by
  unfold lnk
  split_ifs <;> simp_all

/-- The gates of the tables give Lemma 5.2 for `|f| = 6` with no hypothesis on the tables. -/
theorem chStar_six_tables (H : HK.HKData G) (d₀ : G.Dart)
    (h6 : H.ρ.faceLen (H.ρ.face d₀) = 6) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) = 0 :=
  chStar_six H (dir H) (lnk H) (fun d h3 h5 => dir_sender H d h3 h5)
    (fun d h => dir_recv H d h) (fun d h3 h5 => lnk_sender H d h3 h5)
    (fun d h => lnk_recv H d h) d₀ h6

end Erdos64.Planar.HK.S5

end
