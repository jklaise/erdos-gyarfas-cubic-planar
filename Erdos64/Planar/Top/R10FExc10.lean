/-
Erdős Problem 64 for cubic planar graphs: `Exc10` from the size-10 integer program (agent R10F, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.R10FIP10
public import Erdos64.Planar.Top.L72Pair
public import Erdos64.Planar.Top.M2Use
public import Erdos64.Planar.Top.M3Use

/-!
# `Exc10` from the size-10 integer program

A face `f` of length `10` gets the family of `brg_family` (REPS, PAIRS at `10` from `L72.pairsB` and `(27, 27)`, M-2,
M-3, all PROVED). BOOK (`chStar_le_clusters`) gives `chStar ≤ -6 + ∑ chf + (10 - ∑ |P|)/3`. With the variable map
`v10` (the key; `37` for a single `3`-face with no flank of length `10`) and the per-variable bounds `u10`, the program
of `R10FIP10.lean` (`ip10_bound`) gives `∑ (u - |P|/3) ≤ 3`, so `chStar ≤ 1/3` and `r10Exc ≤ 1/3`.

Named inputs (each a `Prop` at length `10`):
* `TList10`: every cluster of a `10`-face has a key of `allowed10` (the T-list; value-6 routes, to be generated);
* `ChfTable10`: Table 5.4 at length 10 (`chf c ≤ u10 (v10 c)`);
* `MRowAt H 10`: the M-row at 10 (from the R3 pairs at 10, `mrowAt_of_r3`);
* `FPair10`: no `S636` together with an `S36` or an `S365` (R3 pairs `(5, 11)`, `(5, 12)` at 10 and routes `3 + 3`,
  `1 + 5`);
* `TreeRows10`: the rows ITEM1, K336, K3335 (star trees of `item22_one`);
* `S3CRow10`: the row S3C (the disc lemma: a `10`-face next to `f` between two `3`-faces closes a `16`-cycle);
* `TdxPairAt H 10 27 27` (vacuous at 10: key `27` is excluded by the T-list).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The keys that the T-list allows at length `10`. -/
def allowed10 : List ℕ := [1, 2, 3, 4, 5, 8, 11, 12, 21, 26]

/-- A cluster has a flank of length `10`: the face across the edge of `f` after its path or before it. -/
def Flank10 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : Prop :=
  H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) = 10 ∨
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 10

open scoped Classical in
/-- The variable of a cluster: its key, or `37` for a single `3`-face with no flank of length `10`. -/
noncomputable def v10 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if keyOf c = 1 ∧ ¬ Flank10 c then 37 else keyOf c

/-! ### Named inputs at length 10 -/

/-- **Named input: the T-list at length 10.** -/
def TList10 (H : HK.HKData G) : Prop :=
  ∀ f : H.ρ.Face, H.ρ.faceLen f = 10 → ∀ c : Cluster H f, keyOf c ∈ allowed10

/-- **Named input: Table 5.4 at length 10.** -/
def ChfTable10 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 10 → ∀ c ∈ PiF H (H.ρ.face d₀), chf H c ≤ u10 (v10 c)

/-- **Named input: the two `=F` pair kills at length 10.** -/
def FPair10 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 10 → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) →
    ∀ c ∈ R, keyOf c = 5 → ∀ c' ∈ R, keyOf c' ≠ 11 ∧ keyOf c' ≠ 12

/-- **Named input: the tree rows ITEM1, K336, K3335 at length 10.** -/
def TreeRows10 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 10 → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) →
    ∑ c ∈ R, five10 (v10 c) ≤ 1 ∧
      (2 ≤ ∑ c ∈ R, t310 (v10 c) → ∑ c ∈ R, s6010 (v10 c) = 0) ∧
      (3 ≤ ∑ c ∈ R, t310 (v10 c) → ∑ c ∈ R, s610 (v10 c) = 0 ∧ ∑ c ∈ R, x3n (v10 c) = 0)

/-- **Named input: the row S3C at length 10.** -/
def S3CRow10 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 10 → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) →
    s3cR.Holds R v10

/-! ### The variable map -/

theorem allowed10_data : ∀ k ∈ allowed10,
    Tree.tdxM k = pv10 k ∧ pForm k = (pf10 k : ℤ) ∧ keyM k = m10 k ∧ k ∈ vars10 := by
  decide +kernel

theorem data37 : Tree.tdxM 1 = pv10 37 ∧ pForm 1 = (pf10 37 : ℤ) ∧ keyM 1 = m10 37 ∧ 37 ∈ vars10 := by
  decide +kernel

theorem v10_facts {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c ∈ allowed10) :
    v10 c ∈ vars10 ∧ c.T.path.length = pv10 (v10 c) ∧ pForm (keyOf c) = (pf10 (v10 c) : ℤ) ∧
      keyM (keyOf c) = m10 (v10 c) := by
  have hpl := pathLen_keyOf c
  unfold v10
  split_ifs with h
  · rw [h.1] at hpl ⊢
    exact ⟨data37.2.2.2, hpl.trans data37.1, data37.2.1, data37.2.2.1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := allowed10_data (keyOf c) hk
    exact ⟨h4, hpl.trans h1, h2, h3⟩

theorem key_of_v10 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (j : ℕ) (hj : j ≠ 37)
    (h : v10 c = j) : keyOf c = j := by
  unfold v10 at h
  split_ifs at h with h'
  · exact absurd h.symm hj
  · exact h

/-! ### The branch rows from `FPair10` -/

theorem p511_holds {ι : Type*} (R : Finset ι) (v : ι → ℕ) (key : ι → ℕ)
    (hkey : ∀ c ∈ R, ∀ j, j ≠ 37 → v c = j → key c = j)
    (hcap : capR.Holds R v) (hP : ∑ c ∈ R, pf10 (v c) ≤ 1)
    (hF : ∀ c ∈ R, key c = 5 → ∀ c' ∈ R, key c' ≠ 11 ∧ key c' ≠ 12) :
    p511R.Holds R v ∧ p512R.Holds R v := by
  have hcapN : ∑ c ∈ R, pv10 (v c) ≤ 10 := by
    have h : ∑ c ∈ R, ((pv10 (v c) : ℕ) : ℚ) ≤ ((10 : ℕ) : ℚ) := hcap
    exact_mod_cast h
  have hPQ : ∑ c ∈ R, ((pf10 (v c) : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hP
  by_cases h5 : ∃ c ∈ R, key c = 5
  · obtain ⟨c5, hc5, hk5⟩ := h5
    have hno : ∀ c ∈ R, v c ≠ 11 ∧ v c ≠ 12 := fun c hc =>
      ⟨fun e => (hF c5 hc5 hk5 c hc).1 (hkey c hc 11 (by norm_num) e),
        fun e => (hF c5 hc5 hk5 c hc).2 (hkey c hc 12 (by norm_num) e)⟩
    constructor
    · show ∑ c ∈ R, ((if v c = 11 then 1 else 0) + 3 * (if v c = 5 then 1 else 0) : ℚ) ≤ 3
      have hle : ∀ c ∈ R, ((if v c = 11 then 1 else 0) + 3 * (if v c = 5 then 1 else 0) : ℚ) ≤
          3 * ((pf10 (v c) : ℕ) : ℚ) := by
        intro c hc
        rw [if_neg (hno c hc).1]
        by_cases e : v c = 5
        · rw [if_pos e, e, show pf10 5 = 1 from rfl]
          norm_num
        · rw [if_neg e]
          have : (0 : ℚ) ≤ ((pf10 (v c) : ℕ) : ℚ) := Nat.cast_nonneg _
          linarith
      have hs := Finset.sum_le_sum hle
      rw [← Finset.mul_sum] at hs
      linarith
    · show ∑ c ∈ R, ((if v c = 12 then 1 else 0) + 2 * (if v c = 5 then 1 else 0) : ℚ) ≤ 2
      have hle : ∀ c ∈ R, ((if v c = 12 then 1 else 0) + 2 * (if v c = 5 then 1 else 0) : ℚ) ≤
          2 * ((pf10 (v c) : ℕ) : ℚ) := by
        intro c hc
        rw [if_neg (hno c hc).2]
        by_cases e : v c = 5
        · rw [if_pos e, e, show pf10 5 = 1 from rfl]
          norm_num
        · rw [if_neg e]
          have : (0 : ℚ) ≤ ((pf10 (v c) : ℕ) : ℚ) := Nat.cast_nonneg _
          linarith
      have hs := Finset.sum_le_sum hle
      rw [← Finset.mul_sum] at hs
      linarith
  · push_neg at h5
    have hno5 : ∀ c ∈ R, v c ≠ 5 := fun c hc e => h5 c hc (hkey c hc 5 (by norm_num) e)
    constructor
    · show ∑ c ∈ R, ((if v c = 11 then 1 else 0) + 3 * (if v c = 5 then 1 else 0) : ℚ) ≤ 3
      have hN : ∑ c ∈ R, (if v c = 11 then 3 else 0) ≤ ∑ c ∈ R, pv10 (v c) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases e : v c = 11
        · rw [if_pos e, e]
          decide
        · rw [if_neg e]
          exact Nat.zero_le _
      have hN' : ∑ c ∈ R, (if v c = 11 then 3 else 0) = 3 * ∑ c ∈ R, (if v c = 11 then 1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        split_ifs <;> norm_num
      have hcnt : ∑ c ∈ R, (if v c = 11 then 1 else 0) ≤ 3 := by omega
      have heq : ∑ c ∈ R, ((if v c = 11 then 1 else 0) + 3 * (if v c = 5 then 1 else 0) : ℚ) =
          ((∑ c ∈ R, (if v c = 11 then 1 else 0) : ℕ) : ℚ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro c hc
        rw [if_neg (hno5 c hc)]
        split_ifs <;> norm_num
      rw [heq]
      exact_mod_cast hcnt
    · show ∑ c ∈ R, ((if v c = 12 then 1 else 0) + 2 * (if v c = 5 then 1 else 0) : ℚ) ≤ 2
      have hN : ∑ c ∈ R, (if v c = 12 then 4 else 0) ≤ ∑ c ∈ R, pv10 (v c) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases e : v c = 12
        · rw [if_pos e, e]
          decide
        · rw [if_neg e]
          exact Nat.zero_le _
      have hN' : ∑ c ∈ R, (if v c = 12 then 4 else 0) = 4 * ∑ c ∈ R, (if v c = 12 then 1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        split_ifs <;> norm_num
      have hcnt : ∑ c ∈ R, (if v c = 12 then 1 else 0) ≤ 2 := by omega
      have heq : ∑ c ∈ R, ((if v c = 12 then 1 else 0) + 2 * (if v c = 5 then 1 else 0) : ℚ) =
          ((∑ c ∈ R, (if v c = 12 then 1 else 0) : ℕ) : ℚ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro c hc
        rw [if_neg (hno5 c hc)]
        split_ifs <;> norm_num
      rw [heq]
      exact_mod_cast hcnt

/-! ### `Exc10` -/

theorem alpha10_rhs : (HK.S4.alpha 10 : ℚ) - ((10 : ℕ) : ℚ) - 1 ≤ 5 := by
  rw [HK.S4.alpha_eq_of_sandwich (x := 10) (k := 3) (by norm_num) (by norm_num)]
  norm_num

/-- **`Exc10` from the named inputs at length 10.** -/
theorem exc10_of (H : HK.HKData G) (hTL : TList10 H) (h27 : TdxPairAt H 10 27 27) (hT : ChfTable10 H)
    (hM : MRowAt H 10) (hF : FPair10 H) (hTR : TreeRows10 H) (hS : S3CRow10 H) : L72.Exc10 H := by
  intro f hf
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f
  change H.ρ.faceLen (H.ρ.face d₀) = 10 at hf
  change r10Exc H (H.ρ.face d₀) ≤ 1 / 3
  have hpairs : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 10 p.1 p.2 := by
    intro p hp
    by_cases h : p = (27, 27)
    · subst h
      exact h27
    · exact L72.pairsB H 10 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H 10 (by norm_num) (m2_chainPosAt H 10 (by norm_num))
    (m3_vsAt H 10 (by norm_num)) Tree.cnsSetA hpairs d₀ hf (fun R _ => Tree.cns_uncov_A R)
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hkey : ∀ c ∈ R, keyOf c ∈ allowed10 := fun c _ => hTL _ hf c
  have hv : ∀ c ∈ R, v10 c ∈ vars10 := fun c hc => (v10_facts c (hkey c hc)).1
  have hpv : ∀ c ∈ R, c.T.path.length = pv10 (v10 c) := fun c hc => (v10_facts c (hkey c hc)).2.1
  have hu : ∀ c ∈ R, chf H c ≤ u10 (v10 c) := fun c hc => hT d₀ hf c (hR c hc)
  have hcap : capR.Holds R v10 := by
    have h := capRow_holds H d₀ (by omega) R hdisj v10 pv10 hpv
    rw [hf] at h
    exact h
  obtain ⟨hitem, hK2, hK3⟩ := hTR d₀ hf R hR hdisj
  have hitem1 : item1R.Holds R v10 := holds_of_nat_le R v10 five10 1 hitem
  have hs3c : s3cR.Holds R v10 := hS d₀ hf R hR hdisj
  have hA : ∑ c ∈ R, pf10 (v10 c) ≤ 1 → p511R.Holds R v10 ∧ p512R.Holds R v10 := fun hP =>
    p511_holds R v10 keyOf (fun c _ j hj e => key_of_v10 c j hj e) hcap hP (hF d₀ hf R hR hdisj)
  have hB : 2 ≤ ∑ c ∈ R, pf10 (v10 c) → mrowR.Holds R v10 := by
    intro h2
    have hPZ : ∑ c ∈ R, pForm (keyOf c) = ((∑ c ∈ R, pf10 (v10 c) : ℕ) : ℤ) := by
      push_cast
      exact Finset.sum_congr rfl (fun c hc => (v10_facts c (hkey c hc)).2.2.1)
    have h2' : 2 ≤ ∑ c ∈ R, pForm (keyOf c) := by
      rw [hPZ]
      exact_mod_cast h2
    have hm := hM d₀ hf R hR hdisj h2'
    have hMQ : ∑ c ∈ R, (keyM (keyOf c) : ℚ) = ∑ c ∈ R, ((m10 (v10 c) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun c hc => by rw [(v10_facts c (hkey c hc)).2.2.2])
    show ∑ c ∈ R, ((m10 (v10 c) : ℕ) : ℚ) ≤ ((5 : ℕ) : ℚ)
    have ha := alpha10_rhs
    rw [← hMQ]
    push_cast
    linarith
  have hip := ip10_bound R v10 hv hcap hitem1 hs3c hA hB hK2 hK3
  -- the arithmetic
  have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u10 (v10 c) := Finset.sum_le_sum hu
  have hP : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, ((pv10 (v10 c) : ℕ) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  have hg : ∑ c ∈ R, g10 (v10 c) = ∑ c ∈ R, u10 (v10 c) - (∑ c ∈ R, ((pv10 (v10 c) : ℕ) : ℚ)) / 3 := by
    unfold g10
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  rw [hf] at hbook
  have hstar : chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 1 / 3 := by
    rw [hP] at hbook
    push_cast at hbook
    linarith
  unfold r10Exc
  exact max_le (by norm_num) hstar

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.v10_facts
#print axioms Erdos64.Planar.Top.R10F.p511_holds
#print axioms Erdos64.Planar.Top.R10F.exc10_of
