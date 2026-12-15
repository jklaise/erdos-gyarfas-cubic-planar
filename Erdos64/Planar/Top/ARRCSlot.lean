/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 5: the cluster constraints of one slot (R-d flank classes, R-e forced arcs, R-f common ends)
for the 16 classes of the 120 points.
-/
module

public import Erdos64.Planar.Top.ARRCCons2
public import Erdos64.Planar.Top.ARRCGeo1

/-!
# The cluster constraints of one slot

A slot is a cluster `c` of `Π_f` (`|f| = 17`) of class `x ∈ cls120` with orientation `o` (`mirOf c = !o`) at the
start `p`; the flank positions are `B = (p + 16) % 17` (the face `nbr c.d₀ 16`) and `A = (p + |chain|) % 17` (the face
`nbr c.d₀ |chain|`); their digits are the gap classes of these faces and are gap values. `slot_ok`: every cluster
constraint of the slot holds.

* Classes and keys: `key_cases`, `key1_of`, `key2_of`, `key21_of`, `key4_of`; `classOf_key1`, `classOf_key2`.
* Chain faces: `row_cls`. The faces next to a chain 3-face: `pairT_L`, `arcL8_face`, `arcR8_face` (R-c).
* Finite tables: `fl1_abstract`, `fl2_abstract` (R-d), `arcL_cases`, `arcR_cases`, `ce_cases`.
* Keys 21 and 4: `k21_arcR`, `k21_ce`, `k04_ce` (from `ARRCGeo1`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open SimpleGraph Finset HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The classes of the 120 points. -/
def cls120 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21]

/-! ### Finite facts -/

theorem code_ge5 : ∀ k < 37, 5 ≤ codeOfKey k := by decide +kernel

theorem code6 : ∀ k < 37, codeOfKey k = 6 → k = 21 := by decide +kernel

theorem code7 : ∀ k < 37, codeOfKey k = 7 → k = 4 := by decide +kernel

theorem fk_cases : ∀ x ∈ cls120, 1 ≤ flankKind x → flankKind x ≤ 3 → x ≤ 2 := by decide +kernel

theorem fk2_cases : ∀ x ∈ cls120, flankKind x = 4 ∨ flankKind x = 5 → x = 3 ∨ x = 4 := by decide +kernel

theorem arcL_cases : ∀ x ∈ cls120, ∀ s ∈ arcL x, s = 9 ∨ (s = 8 ∧ 2 ≤ (chainOf x).length ∧
    (chainOf x).getD 0 0 = 3 ∧ (chainOf x).getD 1 0 = 5) := by decide +kernel

theorem arcR_cases : ∀ x ∈ cls120, ∀ s ∈ arcR x, s = 9 ∨ (x = 6 ∧ s = 8) ∨ (s = 8 ∧ 2 ≤ (chainOf x).length ∧
    (chainOf x).getD ((chainOf x).length - 1) 0 = 3 ∧ (chainOf x).getD ((chainOf x).length - 2) 0 = 5) := by
  decide +kernel

theorem ce_cases : ∀ x ∈ cls120, ceOf x ≠ 0 →
    (x ≤ 2 ∧ ceOf x = 3) ∨ (x = 6 ∧ ceOf x = 3) ∨ (x = 7 ∧ ceOf x = 5) := by decide +kernel

/-- The values `2 ^ m` for `2 ≤ m ≤ 7`. -/
theorem pow_vals {n k : ℕ} (h : ∀ m, 2 ≤ m → m ≤ 7 → n ≠ k + 2 ^ m) :
    n ≠ k + 4 ∧ n ≠ k + 8 ∧ n ≠ k + 16 ∧ n ≠ k + 32 ∧ n ≠ k + 64 ∧ n ≠ k + 128 :=
  ⟨by simpa using h 2 (by norm_num) (by norm_num), by simpa using h 3 (by norm_num) (by norm_num),
    by simpa using h 4 (by norm_num) (by norm_num), by simpa using h 5 (by norm_num) (by norm_num),
    by simpa using h 6 (by norm_num) (by norm_num), by simpa using h 7 (by norm_num) (by norm_num)⟩

theorem gapClass_big {n : ℕ} (h : 11 ≤ n) : gapClass n = 0 := by
  unfold gapClass
  rw [if_neg (by omega), if_pos h]

/-- The face lengths whose gap class is a gap value. -/
theorem gap_dom {n : ℕ} (hv : isGapVal (gapClass n) = true) : n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n := by
  unfold gapClass at hv
  split_ifs at hv with h1 h2
  · omega
  · omega
  · exact absurd hv (by decide)

theorem nbr17_eq {H : HK.HKData G} {d : G.Dart} (hfc : H.ρ.faceLen (H.ρ.face d) = 17) {a b : ℕ}
    (h : a % 17 = b % 17) : H.ρ.nbr d a = H.ρ.nbr d b :=
  Arr17S.nbr_congr H d (by rw [hfc]; exact h)

/-! ### Classes and keys -/

theorem key_cases {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    (keyOf c = 1 ∧ classOf c ≤ 2) ∨ (keyOf c = 2 ∧ (classOf c = 3 ∨ classOf c = 4)) ∨
    (keyOf c ≠ 1 ∧ keyOf c ≠ 2 ∧ classOf c = codeOfKey (keyOf c)) := by
  by_cases k1 : keyOf c = 1
  · left
    refine ⟨k1, ?_⟩
    simp only [classOf]
    rw [if_pos k1]
    split_ifs <;> omega
  · by_cases k2 : keyOf c = 2
    · right; left
      refine ⟨k2, ?_⟩
      simp only [classOf]
      rw [if_neg k1, if_pos k2]
      split_ifs <;> simp
    · right; right
      refine ⟨k1, k2, ?_⟩
      simp only [classOf]
      rw [if_neg k1, if_neg k2]

theorem key1_of {H : HK.HKData G} {f : H.ρ.Face} {c : Cluster H f} {x : ℕ} (hx : classOf c = x)
    (hx2 : x ≤ 2) : keyOf c = 1 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  rcases key_cases c with ⟨k1, -⟩ | ⟨-, h34⟩ | ⟨-, -, hcode⟩
  · exact k1
  · omega
  · have := code_ge5 (keyOf c) (by omega)
    omega

theorem key2_of {H : HK.HKData G} {f : H.ρ.Face} {c : Cluster H f} {x : ℕ} (hx : classOf c = x)
    (hx34 : x = 3 ∨ x = 4) : keyOf c = 2 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  rcases key_cases c with ⟨-, h2⟩ | ⟨k2, -⟩ | ⟨-, -, hcode⟩
  · omega
  · exact k2
  · have := code_ge5 (keyOf c) (by omega)
    omega

theorem key21_of {H : HK.HKData G} {f : H.ρ.Face} {c : Cluster H f} (hx : classOf c = 6) : keyOf c = 21 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  rcases key_cases c with ⟨-, h2⟩ | ⟨-, h34⟩ | ⟨-, -, hcode⟩
  · omega
  · omega
  · exact code6 (keyOf c) (by omega) (by rw [← hcode, hx])

theorem key4_of {H : HK.HKData G} {f : H.ρ.Face} {c : Cluster H f} (hx : classOf c = 7) : keyOf c = 4 := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  rcases key_cases c with ⟨-, h2⟩ | ⟨-, h34⟩ | ⟨-, -, hcode⟩
  · omega
  · omega
  · exact code7 (keyOf c) (by omega) (by rw [← hcode, hx])

/-- The class of a key-1 cluster at a face of length 17, by its flanks. -/
theorem classOf_key1 {H : HK.HKData G} {f : H.ρ.Face} {c : Cluster H f} (hk : keyOf c = 1)
    (hf : H.ρ.faceLen f = 17) :
    classOf c = if H.ρ.faceLen (H.ρ.nbr c.d₀ 16) = 9 ∨ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 9 then 0
      else if H.ρ.faceLen (H.ρ.nbr c.d₀ 16) = 10 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 10 then 2
      else if H.ρ.faceLen (H.ρ.nbr c.d₀ 16) = 10 ∨ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 10 then 1 else 2 := by
  simp only [classOf]
  rw [if_pos hk, hf]
  all_goals rfl

/-- The class of a key-2 cluster at a face of length 17, by the far flank of its 3-face. -/
theorem classOf_key2 {H : HK.HKData G} {f : H.ρ.Face} {c : Cluster H f} (hk : keyOf c = 2)
    (hf : H.ρ.faceLen f = 17) :
    classOf c = if H.ρ.faceLen (H.ρ.nbr c.d₀ (if mirOf c then 2 else 16)) = 9 then 3 else 4 := by
  simp only [classOf]
  rw [if_neg (by omega : ¬ keyOf c = 1), if_pos hk, hf]
  all_goals rfl

/-! ### Chain faces and the faces next to a chain 3-face -/

/-- **The chain faces of a cluster of class `x`**: the face across the path edge `i` has the chain size of the
class at `i` (forward) or at `|chain| - 1 - i` (mirror). -/
theorem row_cls {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {x : ℕ} (hx : classOf c = x)
    (hne : chainOf x ≠ []) (i : ℕ) (hi : i < (chainOf x).length) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ i) =
      (chainOf x).getD (if mirOf c then (chainOf x).length - 1 - i else i) 0 := by
  obtain ⟨hk, hch⟩ := Arr17C.class_key c hx hne
  have hT := mirOf_spec c
  have hP : c.T.path.length = (chainOf x).length + 1 := by
    rw [hT, hch]
    exact Arr17C.pathLen17 _ hk _
  rw [Arr17C.nbr_len_row17 c hk i (by rw [hP]; omega), hT, hch]
  exact Arr17C.rowOri17 _ hk _ i (by rw [← hch]; exact hi)

/-- **R-a with the 3-face at the type start**: the flank at the `P[0]` end of a class whose chain starts with a
3-face. -/
theorem pairT_L (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f) {x : ℕ}
    (hx : classOf c = x) {o : Bool} (ho : mirOf c = !o) (h1 : 1 ≤ (chainOf x).length)
    (h0 : (chainOf x).getD 0 0 = 3) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then 16 else (chainOf x).length)) + 3 ≠ 2 + 2 ^ m := by
  have hne : chainOf x ≠ [] := fun h => by rw [h] at h1; simp at h1
  have hfc : H.ρ.faceLen (H.ρ.face c.d₀) = 17 := by rw [c.face_d₀]; exact hf
  have hrow := row_cls c hx hne
  cases o
  · have hm : mirOf c = true := by simpa using ho
    show H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length) + 3 ≠ 2 + 2 ^ m
    have hT : H.ρ.faceLen (H.ρ.nbr c.d₀ ((chainOf x).length - 1)) = 3 := by
      rw [hrow ((chainOf x).length - 1) (by omega), hm, if_pos rfl,
        show (chainOf x).length - 1 - ((chainOf x).length - 1) = 0 by omega]
      exact h0
    have h := pair_succ17 H c.d₀ hfc ((chainOf x).length - 1) m hm2 hm7
    rw [hT, show (chainOf x).length - 1 + 1 = (chainOf x).length by omega] at h
    omega
  · have hm : mirOf c = false := by simpa using ho
    show H.ρ.faceLen (H.ρ.nbr c.d₀ 16) + 3 ≠ 2 + 2 ^ m
    have hT : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
      rw [hrow 0 (by omega), hm, if_neg (by decide)]
      exact h0
    have h := pair_succ17 H c.d₀ hfc 16 m hm2 hm7
    rw [nbr17_eq hfc (show (16 + 1) % 17 = 0 % 17 by norm_num), hT] at h
    exact h

/-- **R-e at the `P[0]` end by R-c**: for a class whose chain starts with a 3-face and a 5-face. -/
theorem arcL8_face (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f) {x : ℕ}
    (hx : classOf c = x) {o : Bool} (ho : mirOf c = !o) (h2 : 2 ≤ (chainOf x).length)
    (h0 : (chainOf x).getD 0 0 = 3) (h1 : (chainOf x).getD 1 0 = 5) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then 16 else (chainOf x).length)) + 8 ≠ 6 + 2 ^ m := by
  have hne : chainOf x ≠ [] := fun h => by rw [h] at h2; simp at h2
  have hfc : H.ρ.faceLen (H.ρ.face c.d₀) = 17 := by rw [c.face_d₀]; exact hf
  have hrow := row_cls c hx hne
  cases o
  · have hm : mirOf c = true := by simpa using ho
    show H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length) + 8 ≠ 6 + 2 ^ m
    have hT : H.ρ.faceLen (H.ρ.nbr c.d₀ ((chainOf x).length - 1)) = 3 := by
      rw [hrow ((chainOf x).length - 1) (by omega), hm, if_pos rfl,
        show (chainOf x).length - 1 - ((chainOf x).length - 1) = 0 by omega]
      exact h0
    have hF : H.ρ.faceLen (H.ρ.nbr c.d₀ ((chainOf x).length - 2)) = 5 := by
      rw [hrow ((chainOf x).length - 2) (by omega), hm, if_pos rfl,
        show (chainOf x).length - 1 - ((chainOf x).length - 2) = 1 by omega]
      exact h1
    have h := rc_tri17 H c.d₀ hfc ((chainOf x).length - 1) hT m hm2 hm7
    rw [nbr17_eq hfc (show ((chainOf x).length - 1 + 16) % 17 = ((chainOf x).length - 2) % 17 by omega), hF,
      show (chainOf x).length - 1 + 1 = (chainOf x).length by omega] at h
    omega
  · have hm : mirOf c = false := by simpa using ho
    show H.ρ.faceLen (H.ρ.nbr c.d₀ 16) + 8 ≠ 6 + 2 ^ m
    have hT : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
      rw [hrow 0 (by omega), hm, if_neg (by decide)]
      exact h0
    have hF : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 5 := by
      rw [hrow 1 (by omega), hm, if_neg (by decide)]
      exact h1
    have h := rc_tri17 H c.d₀ hfc 0 hT m hm2 hm7
    rw [Nat.zero_add, Nat.zero_add, hF] at h
    omega

/-- **R-e at the `P[-1]` end by R-c**: for a class whose chain ends with a 5-face and a 3-face. -/
theorem arcR8_face (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f) {x : ℕ}
    (hx : classOf c = x) {o : Bool} (ho : mirOf c = !o) (h2 : 2 ≤ (chainOf x).length)
    (h0 : (chainOf x).getD ((chainOf x).length - 1) 0 = 3) (h1 : (chainOf x).getD ((chainOf x).length - 2) 0 = 5)
    (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then (chainOf x).length else 16)) + 8 ≠ 6 + 2 ^ m := by
  have hne : chainOf x ≠ [] := fun h => by rw [h] at h2; simp at h2
  have hfc : H.ρ.faceLen (H.ρ.face c.d₀) = 17 := by rw [c.face_d₀]; exact hf
  have hrow := row_cls c hx hne
  cases o
  · have hm : mirOf c = true := by simpa using ho
    show H.ρ.faceLen (H.ρ.nbr c.d₀ 16) + 8 ≠ 6 + 2 ^ m
    have hT : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
      rw [hrow 0 (by omega), hm, if_pos rfl, Nat.sub_zero]
      exact h0
    have hF : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 5 := by
      rw [hrow 1 (by omega), hm, if_pos rfl, show (chainOf x).length - 1 - 1 = (chainOf x).length - 2 by omega]
      exact h1
    have h := rc_tri17 H c.d₀ hfc 0 hT m hm2 hm7
    rw [Nat.zero_add, Nat.zero_add, hF] at h
    omega
  · have hm : mirOf c = false := by simpa using ho
    show H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length) + 8 ≠ 6 + 2 ^ m
    have hT : H.ρ.faceLen (H.ρ.nbr c.d₀ ((chainOf x).length - 1)) = 3 := by
      rw [hrow ((chainOf x).length - 1) (by omega), hm, if_neg (by decide)]
      exact h0
    have hF : H.ρ.faceLen (H.ρ.nbr c.d₀ ((chainOf x).length - 2)) = 5 := by
      rw [hrow ((chainOf x).length - 2) (by omega), hm, if_neg (by decide)]
      exact h1
    have h := rc_tri17 H c.d₀ hfc ((chainOf x).length - 1) hT m hm2 hm7
    rw [nbr17_eq hfc (show ((chainOf x).length - 1 + 16) % 17 = ((chainOf x).length - 2) % 17 by omega), hF,
      show (chainOf x).length - 1 + 1 = (chainOf x).length by omega] at h
    omega

/-! ### Keys 21 and 4 -/

/-- **R-e, arc R of class 6** (G1, both orientations). -/
theorem k21_arcR (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f)
    (hx : classOf c = 6) {o : Bool} (ho : mirOf c = !o) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then (chainOf 6).length else 16)) + 8 ≠ 6 + 2 ^ m := by
  have hk := key21_of hx
  have hT := mirOf_spec c
  rw [hk] at hT
  cases o
  · have hm : mirOf c = true := by simpa using ho
    rw [hm] at hT
    have h := (k21t_geo H c hT).1 m hm2 hm7
    rw [hf] at h
    exact h
  · have hm : mirOf c = false := by simpa using ho
    rw [hm] at hT
    exact (k21f_geo H c hT).1 m hm2 hm7

/-- **R-f of class 6** (G2): the flanks share an edge and the apex rule with the 3-face at the common end. -/
theorem k21_ce (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f)
    (hx : classOf c = 6) :
    H.FaceAdj (H.ρ.nbr c.d₀ 16) (H.ρ.nbr c.d₀ 2) ∧
    ∀ m, 2 ≤ m → m ≤ 7 →
      H.ρ.faceLen (H.ρ.nbr c.d₀ 16) + H.ρ.faceLen (H.ρ.nbr c.d₀ 2) + 3 ≠ 6 + 2 ^ m := by
  have hk := key21_of hx
  have hT := mirOf_spec c
  rw [hk] at hT
  cases hm : mirOf c
  · rw [hm] at hT
    have h := (k21f_geo H c hT).2
    rw [hf] at h
    exact h
  · rw [hm] at hT
    have h := (k21t_geo H c hT).2
    rw [hf] at h
    exact h

/-- **R-f of class 7** (G3): the flanks share an edge and the apex rule with the 5-face at the common end. -/
theorem k04_ce (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f)
    (hc : c ∈ PiF H f) (hx : classOf c = 7) :
    H.FaceAdj (H.ρ.nbr c.d₀ 16) (H.ρ.nbr c.d₀ 3) ∧
    ∀ m, 2 ≤ m → m ≤ 7 →
      H.ρ.faceLen (H.ρ.nbr c.d₀ 16) + H.ρ.faceLen (H.ρ.nbr c.d₀ 3) + 5 ≠ 6 + 2 ^ m := by
  have hk := key4_of hx
  have hT := mirOf_spec c
  rw [hk] at hT
  cases hm : mirOf c
  · rw [hm] at hT
    have h := k04f_geo H c hT
    rw [hf] at h
    exact h
  · rw [hm] at hT
    have h := k04t_geo H c hc hT
    rw [hf] at h
    exact h

/-! ### Flank tables (R-d) -/

/-- The `fl1` test. -/
def fl1Chk (k db da : ℕ) : Bool :=
  if k == 1 then (db == 9 && da == 0) || (db == 0 && da == 9)
  else if k == 2 then (db == 10 && da == 0) || (db == 0 && da == 10)
  else (db == 10 && da == 10) || (db == 0 && da == 0)

theorem fl1_ok_eq (b a k w : ℕ) : (ACon.fl1 b a k).ok w = fl1Chk k (getW w b) (getW w a) := rfl

/-- The `fl2` test. -/
def fl2Chk (k d : ℕ) : Bool := if k == 4 then d == 9 else (d == 10 || d == 0)

theorem fl2_ok_eq (e k w : ℕ) : (ACon.fl2 e k).ok w = fl2Chk k (getW w e) := rfl

/-- **R-d for key 1** on the flank lengths: the class of `classOf` and the flank digits pass `fl1`. -/
theorem fl1_abstract (Eb Ea : ℕ) (hb : Eb = 9 ∨ Eb = 10 ∨ 11 ≤ Eb) (ha : Ea = 9 ∨ Ea = 10 ∨ 11 ≤ Ea)
    (hp : ∀ m, 2 ≤ m → m ≤ 7 → Eb + Ea ≠ 2 + 2 ^ m) (ht : ∀ m, 2 ≤ m → m ≤ 7 → Eb + Ea + 3 ≠ 6 + 2 ^ m) :
    fl1Chk (flankKind (if Eb = 9 ∨ Ea = 9 then 0 else if Eb = 10 ∧ Ea = 10 then 2
      else if Eb = 10 ∨ Ea = 10 then 1 else 2)) (gapClass Eb) (gapClass Ea) = true := by
  have hp' := pow_vals hp
  have ht' := pow_vals ht
  rcases hb with rfl | rfl | hb <;> rcases ha with rfl | rfl | ha
  · exfalso
    omega
  · exfalso
    omega
  · rw [gapClass_big ha, if_pos (by simp)]
    decide
  · exfalso
    omega
  · decide
  · rw [gapClass_big ha, if_neg (by omega), if_neg (by omega), if_pos (by simp)]
    decide
  · rw [gapClass_big hb, if_pos (by simp)]
    decide
  · rw [gapClass_big hb, if_neg (by omega), if_neg (by omega), if_pos (by simp)]
    decide
  · rw [gapClass_big hb, gapClass_big ha, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    decide

/-- **R-d for key 2** on the far flank of the 3-face. -/
theorem fl2_abstract (E : ℕ) (h : E = 9 ∨ E = 10 ∨ 11 ≤ E) :
    fl2Chk (flankKind (if E = 9 then 3 else 4)) (gapClass E) = true := by
  rcases h with rfl | rfl | h
  · decide
  · decide
  · rw [gapClass_big h, if_neg (by omega)]
    decide

/-! ### The constraints of one slot -/

theorem flank_rep0 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {w B A L : ℕ} {o : Bool}
    (hB : getW w B = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16))) (hBv : isGapVal (getW w B) = true)
    (hA : getW w A = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ L))) (hAv : isGapVal (getW w A) = true) :
    getW w (if o then B else A) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then 16 else L))) ∧
      isGapVal (getW w (if o then B else A)) = true := by
  cases o
  · exact ⟨hA, hAv⟩
  · exact ⟨hB, hBv⟩

theorem flank_repL {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {w B A L : ℕ} {o : Bool}
    (hB : getW w B = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16))) (hBv : isGapVal (getW w B) = true)
    (hA : getW w A = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ L))) (hAv : isGapVal (getW w A) = true) :
    getW w (if o then A else B) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then L else 16))) ∧
      isGapVal (getW w (if o then A else B)) = true := by
  cases o
  · exact ⟨hB, hBv⟩
  · exact ⟨hA, hAv⟩

/-- **R-d, key 1** (classes 0, 1, 2). -/
theorem slot_fl1 (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f)
    (hc : c ∈ PiF H f) {x : ℕ} (hx : classOf c = x) (hx2 : x ≤ 2) {p w : ℕ}
    (hB : getW w ((p + 16) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16)))
    (hBv : isGapVal (getW w ((p + 16) % 17)) = true)
    (hA : getW w ((p + (chainOf x).length) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length)))
    (hAv : isGapVal (getW w ((p + (chainOf x).length) % 17)) = true) :
    (ACon.fl1 ((p + 16) % 17) ((p + (chainOf x).length) % 17) (flankKind x)).ok w = true := by
  have hk := key1_of hx hx2
  have hL : (chainOf x).length = 1 := by interval_cases x <;> rfl
  rw [hL] at hA hAv ⊢
  rw [fl1_ok_eq]
  have hfc : H.ρ.faceLen (H.ρ.face c.d₀) = 17 := by rw [c.face_d₀]; exact hf
  have hT := key1_three c hk
  obtain ⟨n6a, n6b⟩ := k1_no6 H c hc hk
  rw [hf] at n6b
  have n6b' : H.ρ.faceLen (H.ρ.nbr c.d₀ 16) ≠ 6 := n6b
  have pb : ∀ m, 2 ≤ m → m ≤ 7 → H.ρ.faceLen (H.ρ.nbr c.d₀ 16) + 3 ≠ 2 + 2 ^ m := by
    intro m hm2 hm7
    have h := pair_succ17 H c.d₀ hfc 16 m hm2 hm7
    rw [nbr17_eq hfc (show (16 + 1) % 17 = 0 % 17 by norm_num), hT] at h
    exact h
  have pa : ∀ m, 2 ≤ m → m ≤ 7 → 3 + H.ρ.faceLen (H.ρ.nbr c.d₀ 1) ≠ 2 + 2 ^ m := by
    intro m hm2 hm7
    have h := pair_succ17 H c.d₀ hfc 0 m hm2 hm7
    rw [Nat.zero_add, hT] at h
    exact h
  have rp := rc_pair17 H c.d₀ hfc 0 hT
  have rt := rc_tri17 H c.d₀ hfc 0 hT
  simp only [Nat.zero_add] at rp rt
  have hdomB : H.ρ.faceLen (H.ρ.nbr c.d₀ 16) = 9 ∨ H.ρ.faceLen (H.ρ.nbr c.d₀ 16) = 10 ∨
      11 ≤ H.ρ.faceLen (H.ρ.nbr c.d₀ 16) := by
    have hv := hBv
    rw [hB] at hv
    have h1 := pow_vals pb
    rcases gap_dom hv with h | h | h | h | h
    · exact absurd h n6b'
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hdomA : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 9 ∨ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 10 ∨
      11 ≤ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) := by
    have hv := hAv
    rw [hA] at hv
    have h1 := pow_vals pa
    rcases gap_dom hv with h | h | h | h | h
    · exact absurd h n6a
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [hB, hA, show flankKind x = flankKind (classOf c) by rw [hx], classOf_key1 hk hf]
  generalize H.ρ.faceLen (H.ρ.nbr c.d₀ 16) = Eb at hdomB rp rt ⊢
  generalize H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = Ea at hdomA rp rt ⊢
  exact fl1_abstract Eb Ea hdomB hdomA rp rt

/-- **R-d, key 2** (classes 3, 4). -/
theorem slot_fl2 (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f) {x : ℕ}
    (hx : classOf c = x) (hx34 : x = 3 ∨ x = 4) {o : Bool} (ho : mirOf c = !o) {p w : ℕ}
    (hB : getW w ((p + 16) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16)))
    (hBv : isGapVal (getW w ((p + 16) % 17)) = true)
    (hA : getW w ((p + (chainOf x).length) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length)))
    (hAv : isGapVal (getW w ((p + (chainOf x).length) % 17)) = true) :
    (ACon.fl2 (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17) (flankKind x)).ok w = true := by
  have hk := key2_of hx hx34
  have hL : (chainOf x).length = 2 := by rcases hx34 with rfl | rfl <;> rfl
  have hch0 : (chainOf x).getD 0 0 = 3 := by rcases hx34 with rfl | rfl <;> rfl
  have hch1 : (chainOf x).getD 1 0 = 5 := by rcases hx34 with rfl | rfl <;> rfl
  obtain ⟨hd0, hd0v⟩ := flank_rep0 c (o := o) hB hBv hA hAv
  have harc := arcL8_face H hf c hx ho (by omega) hch0 hch1
  have hpt := pairT_L H hf c hx ho (by omega) hch0
  have hcls := classOf_key2 hk hf
  have hE : (if mirOf c then 2 else 16) = (if o then 16 else (chainOf x).length) := by
    rw [ho, hL]
    cases o <;> rfl
  rw [hE] at hcls
  have hdom : H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then 16 else (chainOf x).length)) = 9 ∨
      H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then 16 else (chainOf x).length)) = 10 ∨
      11 ≤ H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then 16 else (chainOf x).length)) := by
    have hv := hd0v
    rw [hd0] at hv
    have h1 := pow_vals harc
    have h2 := pow_vals hpt
    rcases gap_dom hv with h | h | h | h | h <;> omega
  rw [fl2_ok_eq, hd0, show flankKind x = flankKind (classOf c) by rw [hx], hcls]
  generalize H.ρ.faceLen (H.ρ.nbr c.d₀ (if o then 16 else (chainOf x).length)) = E at hdom ⊢
  exact fl2_abstract E hdom

/-- **R-e, arcs at the `P[0]` end.** -/
theorem slot_arcL (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f) {x : ℕ}
    (hx : classOf c = x) (hx120 : x ∈ cls120) {o : Bool} (ho : mirOf c = !o) {p w : ℕ}
    (hB : getW w ((p + 16) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16)))
    (hBv : isGapVal (getW w ((p + 16) % 17)) = true)
    (hA : getW w ((p + (chainOf x).length) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length)))
    (hAv : isGapVal (getW w ((p + (chainOf x).length) % 17)) = true) {s : ℕ} (hs : s ∈ arcL x) :
    (ACon.arc (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17) s).ok w = true := by
  obtain ⟨hd0, hd0v⟩ := flank_rep0 c (o := o) hB hBv hA hAv
  rcases arcL_cases x hx120 s hs with rfl | ⟨rfl, h2, h0, h1⟩
  · exact ok_arc9 hd0v
  · exact ok_arc (Arr17C.gap_word hd0.symm hd0v).1 (arcL8_face H hf c hx ho h2 h0 h1)

/-- **R-e, arcs at the `P[-1]` end.** -/
theorem slot_arcR (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f) {x : ℕ}
    (hx : classOf c = x) (hx120 : x ∈ cls120) {o : Bool} (ho : mirOf c = !o) {p w : ℕ}
    (hB : getW w ((p + 16) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16)))
    (hBv : isGapVal (getW w ((p + 16) % 17)) = true)
    (hA : getW w ((p + (chainOf x).length) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length)))
    (hAv : isGapVal (getW w ((p + (chainOf x).length) % 17)) = true) {s : ℕ} (hs : s ∈ arcR x) :
    (ACon.arc (if o then (p + (chainOf x).length) % 17 else (p + 16) % 17) s).ok w = true := by
  obtain ⟨hdL, hdLv⟩ := flank_repL c (o := o) hB hBv hA hAv
  rcases arcR_cases x hx120 s hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, h2, h0, h1⟩
  · exact ok_arc9 hdLv
  · exact ok_arc (Arr17C.gap_word hdL.symm hdLv).1 (k21_arcR H hf c hx ho)
  · exact ok_arc (Arr17C.gap_word hdL.symm hdLv).1 (arcR8_face H hf c hx ho h2 h0 h1)

/-- **R-f** (classes 0, 1, 2, 6, 7): the pair and apex tests of the two flanks. -/
theorem slot_ce (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f)
    (hc : c ∈ PiF H f) {x : ℕ} (hx : classOf c = x) (hx120 : x ∈ cls120) {o : Bool} {p w : ℕ}
    (hB : getW w ((p + 16) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16)))
    (hBv : isGapVal (getW w ((p + 16) % 17)) = true)
    (hA : getW w ((p + (chainOf x).length) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length)))
    (hAv : isGapVal (getW w ((p + (chainOf x).length) % 17)) = true) (hce : ceOf x ≠ 0) :
    (ACon.pair (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17)
        (if o then (p + (chainOf x).length) % 17 else (p + 16) % 17)).ok w = true ∧
      (ACon.tri (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17)
        (if o then (p + (chainOf x).length) % 17 else (p + 16) % 17) (ceOf x)).ok w = true := by
  have hfc : H.ρ.faceLen (H.ρ.face c.d₀) = 17 := by rw [c.face_d₀]; exact hf
  have rB := (Arr17C.gap_word hB.symm hBv).1
  have rA := (Arr17C.gap_word hA.symm hAv).1
  have facts : (∀ m, 2 ≤ m → m ≤ 7 → H.ρ.faceLen (H.ρ.nbr c.d₀ 16) +
        H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length) ≠ 2 + 2 ^ m) ∧
      (∀ m, 2 ≤ m → m ≤ 7 → H.ρ.faceLen (H.ρ.nbr c.d₀ 16) +
        H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length) + ceOf x ≠ 6 + 2 ^ m) := by
    rcases ce_cases x hx120 hce with ⟨hx2, hc3⟩ | ⟨rfl, hc3⟩ | ⟨rfl, hc5⟩
    · have hk := key1_of hx hx2
      have hL : (chainOf x).length = 1 := by interval_cases x <;> rfl
      have hT := key1_three c hk
      have rp := rc_pair17 H c.d₀ hfc 0 hT
      have rt := rc_tri17 H c.d₀ hfc 0 hT
      simp only [Nat.zero_add] at rp rt
      rw [hL, hc3]
      exact ⟨rp, rt⟩
    · obtain ⟨hadj, htri⟩ := k21_ce H hf c hx
      have hL : (chainOf 6).length = 2 := rfl
      rw [hL, hc3]
      exact ⟨fun m hm2 hm7 hsum => H.not_faceAdj_of_sum m hm2 hm7 _ _
        (nbr_ne_mod17 H c.d₀ hfc (by decide)) hsum hadj, htri⟩
    · obtain ⟨hadj, htri⟩ := k04_ce H hf c hc hx
      have hL : (chainOf 7).length = 3 := rfl
      rw [hL, hc5]
      exact ⟨fun m hm2 hm7 hsum => H.not_faceAdj_of_sum m hm2 hm7 _ _
        (nbr_ne_mod17 H c.d₀ hfc (by decide)) hsum hadj, htri⟩
  obtain ⟨P, T⟩ := facts
  cases o
  · show (ACon.pair ((p + (chainOf x).length) % 17) ((p + 16) % 17)).ok w = true ∧
      (ACon.tri ((p + (chainOf x).length) % 17) ((p + 16) % 17) (ceOf x)).ok w = true
    exact ⟨ok_pair rA rB (fun m hm2 hm7 h => P m hm2 hm7 (by omega)),
      ok_tri rA rB (fun m hm2 hm7 h => T m hm2 hm7 (by omega))⟩
  · show (ACon.pair ((p + 16) % 17) ((p + (chainOf x).length) % 17)).ok w = true ∧
      (ACon.tri ((p + 16) % 17) ((p + (chainOf x).length) % 17) (ceOf x)).ok w = true
    exact ⟨ok_pair rB rA P, ok_tri rB rA T⟩

/-- **The cluster constraints of one slot hold** (R-d, R-e, R-f), for a cluster of `Π_f` of a class of the 120
points, whose flank digits are the gap classes of its flank faces and are gap values. -/
theorem slot_ok (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 17) (c : Cluster H f)
    (hc : c ∈ PiF H f) {x : ℕ} (hx : classOf c = x) (hx120 : x ∈ cls120) {o : Bool} (ho : mirOf c = !o)
    {p w : ℕ}
    (hB : getW w ((p + 16) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ 16)))
    (hBv : isGapVal (getW w ((p + 16) % 17)) = true)
    (hA : getW w ((p + (chainOf x).length) % 17) = gapClass (H.ρ.faceLen (H.ρ.nbr c.d₀ (chainOf x).length)))
    (hAv : isGapVal (getW w ((p + (chainOf x).length) % 17)) = true) :
    (clusterCons x o p).all (fun con => con.ok w) = true := by
  rw [List.all_eq_true]
  intro con hcon
  rcases mem_clusterCons hcon with ⟨hk1, hk3, rfl⟩ | ⟨hk45, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
      ⟨hce, rfl | rfl⟩
  · exact slot_fl1 H hf c hc hx (fk_cases x hx120 hk1 hk3) hB hBv hA hAv
  · exact slot_fl2 H hf c hx (fk2_cases x hx120 hk45) ho hB hBv hA hAv
  · exact slot_arcL H hf c hx hx120 ho hB hBv hA hAv hs
  · exact slot_arcR H hf c hx hx120 ho hB hBv hA hAv hs
  · exact (slot_ce H hf c hc hx hx120 hB hBv hA hAv hce).1
  · exact (slot_ce H hf c hc hx hx120 hB hBv hA hAv hce).2

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.key_cases
#print axioms Erdos64.Planar.Top.ARRC.classOf_key1
#print axioms Erdos64.Planar.Top.ARRC.classOf_key2
#print axioms Erdos64.Planar.Top.ARRC.row_cls
#print axioms Erdos64.Planar.Top.ARRC.pairT_L
#print axioms Erdos64.Planar.Top.ARRC.arcL8_face
#print axioms Erdos64.Planar.Top.ARRC.arcR8_face
#print axioms Erdos64.Planar.Top.ARRC.k21_arcR
#print axioms Erdos64.Planar.Top.ARRC.k21_ce
#print axioms Erdos64.Planar.Top.ARRC.k04_ce
#print axioms Erdos64.Planar.Top.ARRC.fl1_abstract
#print axioms Erdos64.Planar.Top.ARRC.fl2_abstract
#print axioms Erdos64.Planar.Top.ARRC.slot_fl1
#print axioms Erdos64.Planar.Top.ARRC.slot_fl2
#print axioms Erdos64.Planar.Top.ARRC.slot_arcL
#print axioms Erdos64.Planar.Top.ARRC.slot_arcR
#print axioms Erdos64.Planar.Top.ARRC.slot_ce
#print axioms Erdos64.Planar.Top.ARRC.slot_ok
