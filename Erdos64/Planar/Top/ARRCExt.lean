/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 6b: the positions of the clusters of a family along `f` (offsets from the start of one member,
the sorted list of starts, the member at a start) and their separation (path-disjointness gives gaps of at least 1).
-/
module

public import Erdos64.Planar.Top.ARRCList
public import Erdos64.Planar.Top.ARRCSlot

/-!
# Positions of a family along a face of length 17

For a family `R` at the face of `D` (`|f| = 17`) and an offset `r`:
* `offR H D x`: a position `< 17` with `x.d₀ = fdart D (offR x)`; `relR H D r x = (offR x + 17 - r) % 17`;
  `relR_dart`: `x.d₀ = fdart D (r + relR x)`; `relR_inj`: different members have different positions.
* `startsR H D R r`: the positions of the members, in increasing order; `mem_startsR`, `startsR_sorted`,
  `startsR_nodup`, `startsR_head` (it starts with 0 when 0 is a position).
* `clAt H D R r c0 k`: the member at the position `k`; `clAt_mem`, `clAt_rel`.
* `lnR`: the chain length of the member at a position; `sep_pair`, `sep_last`, `startsR_sepOK`: every chain ends
  before the next start and before 17.
* `cls_mem`: with `ClassVec R p`, the class of every member is in `p`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open SimpleGraph Finset HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Offsets -/

theorem fdart17_eq (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {a b : ℕ}
    (h : a % 17 = b % 17) : H.ρ.fdart D a = H.ρ.fdart D b := by
  rw [← HK.S5.fdart_mod_face H D a, ← HK.S5.fdart_mod_face H D b, hf, h]

/-- A position of the start dart of a cluster of the face of `D`. -/
noncomputable def offR (H : HK.HKData G) (D : G.Dart) (x : Cluster H (H.ρ.face D)) : ℕ :=
  Classical.choose (T54M.exists_off H D x)

theorem offR_spec (H : HK.HKData G) (D : G.Dart) (x : Cluster H (H.ρ.face D)) :
    offR H D x < H.ρ.faceLen (H.ρ.face D) ∧ x.d₀ = H.ρ.fdart D (offR H D x) :=
  Classical.choose_spec (T54M.exists_off H D x)

/-- The position of a cluster from the offset `r`. -/
noncomputable def relR (H : HK.HKData G) (D : G.Dart) (r : ℕ) (x : Cluster H (H.ρ.face D)) : ℕ :=
  (offR H D x + 17 - r) % 17

theorem relR_lt (H : HK.HKData G) (D : G.Dart) (r : ℕ) (x : Cluster H (H.ρ.face D)) : relR H D r x < 17 :=
  Nat.mod_lt _ (by norm_num)

theorem relR_dart (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) {r : ℕ} (hr : r < 17)
    (x : Cluster H (H.ρ.face D)) : x.d₀ = H.ρ.fdart D (r + relR H D r x) := by
  obtain ⟨hlt, hd⟩ := offR_spec H D x
  rw [hd]
  apply fdart17_eq H D hf
  rw [hf] at hlt
  unfold relR
  omega

theorem relR_self (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (x : Cluster H (H.ρ.face D)) : relR H D (offR H D x) x = 0 := by
  have h := (offR_spec H D x).1
  rw [hf] at h
  unfold relR
  omega

/-- Different members of a path-disjoint family have different positions. -/
theorem relR_inj (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    {R : Finset (Cluster H (H.ρ.face D))}
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) {r : ℕ} (hr : r < 17)
    {x y : Cluster H (H.ρ.face D)} (hx : x ∈ R) (hy : y ∈ R) (h : relR H D r x = relR H D r y) : x = y := by
  by_contra hne
  have h0x : 0 < x.T.path.length := by have := mrow_two_le_path x; omega
  have h0y : 0 < y.T.path.length := by have := mrow_two_le_path y; omega
  exact T54M.pos_ne H D R hdisj hx hy hne (relR_dart H D hf hr x) (relR_dart H D hf hr y) h0x h0y (by rw [h])

/-! ### The starts -/

/-- The positions of the members, in increasing order. -/
noncomputable def startsR (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (r : ℕ) :
    List ℕ :=
  (List.range 17).filter (fun k => @decide (∃ x ∈ R, relR H D r x = k) (Classical.propDecidable _))

theorem mem_startsR {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {r k : ℕ} :
    k ∈ startsR H D R r ↔ k < 17 ∧ ∃ x ∈ R, relR H D r x = k := by
  unfold startsR
  simp only [List.mem_filter, List.mem_range, decide_eq_true_iff]

theorem startsR_sorted (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (r : ℕ) :
    (startsR H D R r).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem startsR_nodup (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (r : ℕ) :
    (startsR H D R r).Nodup :=
  (startsR_sorted H D R r).imp (fun h => Nat.ne_of_lt h)

theorem startsR_head (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (r : ℕ)
    (h0 : 0 ∈ startsR H D R r) : ∃ t, startsR H D R r = 0 :: t := by
  have hsorted := startsR_sorted H D R r
  cases hs : startsR H D R r with
  | nil =>
    rw [hs] at h0
    simp at h0
  | cons a t =>
    rw [hs] at hsorted h0
    rcases List.mem_cons.1 h0 with h | h
    · subst h
      exact ⟨t, rfl⟩
    · have := List.rel_of_pairwise_cons hsorted h
      omega

/-! ### The member at a start -/

/-- The member at the position `k` (`c0` if none). -/
noncomputable def clAt (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (r : ℕ)
    (c0 : Cluster H (H.ρ.face D)) (k : ℕ) : Cluster H (H.ρ.face D) :=
  if h : ∃ x ∈ R, relR H D r x = k then Classical.choose h else c0

theorem clAt_spec {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {r : ℕ}
    {c0 : Cluster H (H.ρ.face D)} {k : ℕ} (h : ∃ x ∈ R, relR H D r x = k) :
    clAt H D R r c0 k ∈ R ∧ relR H D r (clAt H D R r c0 k) = k := by
  unfold clAt
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem clAt_mem {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {r : ℕ}
    {c0 : Cluster H (H.ρ.face D)} {k : ℕ} (hk : k ∈ startsR H D R r) :
    clAt H D R r c0 k ∈ R ∧ relR H D r (clAt H D R r c0 k) = k :=
  clAt_spec (mem_startsR.1 hk).2

theorem clAt_rel (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    {R : Finset (Cluster H (H.ρ.face D))}
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) {r : ℕ} (hr : r < 17)
    (c0 : Cluster H (H.ρ.face D)) {x : Cluster H (H.ρ.face D)} (hx : x ∈ R) :
    clAt H D R r c0 (relR H D r x) = x := by
  obtain ⟨h1, h2⟩ := clAt_spec (c0 := c0) ⟨x, hx, rfl⟩
  exact relR_inj H D hf hdisj hr h1 hx h2

/-! ### Classes and chain lengths -/

theorem cls120_chain : ∀ x ∈ cls120, chainOf x ≠ [] := by decide +kernel

/-- With `ClassVec R p`, the class of every member is in `p`. -/
theorem cls_mem {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {p : List ℕ}
    (hC : ClassVec R p) {c : Cluster H (H.ρ.face D)} (hc : c ∈ R) : classOf c ∈ p := by
  have h := hC (classOf c)
  have hpos : 0 < (R.filter (fun c' => classOf c' = classOf c)).card :=
    Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, rfl⟩⟩
  rw [h] at hpos
  exact List.count_pos_iff.1 hpos

theorem pathLen_cls {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {x : ℕ} (hx : classOf c = x)
    (hne : chainOf x ≠ []) : c.T.path.length = (chainOf x).length + 1 := by
  obtain ⟨hk, hch⟩ := Arr17C.class_key c hx hne
  rw [mirOf_spec c, hch]
  exact Arr17C.pathLen17 _ hk _

/-- The chain length of the member at a position. -/
noncomputable def lnR (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (r : ℕ)
    (c0 : Cluster H (H.ρ.face D)) (k : ℕ) : ℕ :=
  (chainOf (classOf (clAt H D R r c0 k))).length

/-! ### Separation -/

/-- **Two starts are separated**: the chain of the earlier member ends before the later start (the start vertex of
the later member is not a vertex of the earlier path). -/
theorem sep_pair (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    {R : Finset (Cluster H (H.ρ.face D))}
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) {r : ℕ} (hr : r < 17)
    (c0 : Cluster H (H.ρ.face D)) (hcls : ∀ x ∈ R, chainOf (classOf x) ≠ []) {a b : ℕ}
    (ha : a ∈ startsR H D R r) (hb : b ∈ startsR H D R r) (hab : a < b) : a + lnR H D R r c0 a < b := by
  by_contra hcon
  obtain ⟨hma, hra⟩ := clAt_mem (c0 := c0) ha
  obtain ⟨hmb, hrb⟩ := clAt_mem (c0 := c0) hb
  have hne : clAt H D R r c0 a ≠ clAt H D R r c0 b := fun h => by
    rw [h] at hra
    omega
  have hpa := pathLen_cls (clAt H D R r c0 a) rfl (hcls _ hma)
  have h0b : 0 < (clAt H D R r c0 b).T.path.length := by
    have := mrow_two_le_path (clAt H D R r c0 b)
    omega
  have hsep := T54M.pos_ne H D R hdisj hma hmb hne (relR_dart H D hf hr _) (relR_dart H D hf hr _)
    (i := b - a) (i' := 0) (by unfold lnR at hcon; rw [hpa]; omega) h0b
  apply hsep
  rw [hra, hrb, hf]
  omega

/-- **The last chain ends before 17** (the vertex at 17 is the start vertex of the member at 0). -/
theorem sep_last (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    {R : Finset (Cluster H (H.ρ.face D))}
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) {r : ℕ} (hr : r < 17)
    (c0 : Cluster H (H.ρ.face D)) (hcls : ∀ x ∈ R, chainOf (classOf x) ≠ []) (h0 : 0 ∈ startsR H D R r)
    {a : ℕ} (ha : a ∈ startsR H D R r) : a + lnR H D R r c0 a < 17 := by
  by_contra hcon
  obtain ⟨hma, hra⟩ := clAt_mem (c0 := c0) ha
  obtain ⟨hm0, hr0⟩ := clAt_mem (c0 := c0) h0
  have hpa := pathLen_cls (clAt H D R r c0 a) rfl (hcls _ hma)
  have h8 := T54M.pathLen_le_eight (clAt H D R r c0 a)
  unfold lnR at hcon
  have hL7 : (chainOf (classOf (clAt H D R r c0 a))).length ≤ 7 := by omega
  have ha0 : a ≠ 0 := by
    intro h
    omega
  have hne : clAt H D R r c0 a ≠ clAt H D R r c0 0 := fun h => by
    rw [h] at hra
    omega
  have h00 : 0 < (clAt H D R r c0 0).T.path.length := by
    have := mrow_two_le_path (clAt H D R r c0 0)
    omega
  have hsep := T54M.pos_ne H D R hdisj hma hm0 hne (relR_dart H D hf hr _) (relR_dart H D hf hr _)
    (i := 17 - a) (i' := 0) (by rw [hpa]; omega) h00
  apply hsep
  rw [hra, hr0, hf]
  have := (mem_startsR.1 ha).1
  omega

theorem sepOK_of {ln : ℕ → ℕ} : ∀ (l : List ℕ), l.Pairwise (fun a b => a + ln a < b) →
    (∀ a ∈ l, a + ln a < 17) → SepOK ln l
  | s :: s' :: ss, hp, hl => by
    show s + ln s < s' ∧ SepOK ln (s' :: ss)
    exact ⟨List.rel_of_pairwise_cons hp (by simp),
      sepOK_of (s' :: ss) hp.of_cons (fun a ha => hl a (List.mem_cons_of_mem _ ha))⟩
  | [s], _, hl => hl s (by simp)
  | [], _, _ => trivial

/-- **The starts are separated** (`SepOK`). -/
theorem startsR_sepOK (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    {R : Finset (Cluster H (H.ρ.face D))}
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) {r : ℕ} (hr : r < 17)
    (c0 : Cluster H (H.ρ.face D)) (hcls : ∀ x ∈ R, chainOf (classOf x) ≠ []) (h0 : 0 ∈ startsR H D R r) :
    SepOK (lnR H D R r c0) (startsR H D R r) :=
  sepOK_of _ ((startsR_sorted H D R r).imp_of_mem
      (fun ha hb hab => sep_pair H D hf hdisj hr c0 hcls ha hb hab))
    (fun a ha => sep_last H D hf hdisj hr c0 hcls h0 ha)

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.relR_dart
#print axioms Erdos64.Planar.Top.ARRC.relR_self
#print axioms Erdos64.Planar.Top.ARRC.relR_inj
#print axioms Erdos64.Planar.Top.ARRC.mem_startsR
#print axioms Erdos64.Planar.Top.ARRC.startsR_nodup
#print axioms Erdos64.Planar.Top.ARRC.startsR_head
#print axioms Erdos64.Planar.Top.ARRC.clAt_mem
#print axioms Erdos64.Planar.Top.ARRC.clAt_rel
#print axioms Erdos64.Planar.Top.ARRC.cls_mem
#print axioms Erdos64.Planar.Top.ARRC.pathLen_cls
#print axioms Erdos64.Planar.Top.ARRC.sep_pair
#print axioms Erdos64.Planar.Top.ARRC.sep_last
#print axioms Erdos64.Planar.Top.ARRC.startsR_sepOK
