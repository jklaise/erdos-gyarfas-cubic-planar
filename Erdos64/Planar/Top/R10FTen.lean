/-
Erdős Problem 64 for cubic planar graphs: every face of length 10 ends with charge at most 0 under the tables of
Rules 1-11, and the R10 consequences (agent R10F, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FKill35
public import Erdos64.Planar.Top.R10FIP10z
public import Erdos64.Planar.Top.R10FMRow1011
public import Erdos64.Planar.Top.R10FExcLe

/-!
# Faces of length 10 at the zero threshold

* `ten_le_zero`: `chStar (dir) ≤ 0` for every face of length `10`, from `ChfTable10 H` (Table 5.4 at length 10, with
  exactly the values `u10`) and `MRowAt H 10`. The proof is `exc10_of'` with the program at the zero threshold
  (`ip10z_bound`) and its extra row `x35R` (`x35_holds`: no S5 with an S636, `noS5S636_10`; at most one S5 by
  ITEM1; at most one S636 by the M-row).
* `TenLeZero H`: this for every `10`-face; `tenLeZero_of`, `tenLeZero_ns` (from `BR10.R3PairsNSAt H 10`).
* Consequences of `TenLeZero H`: `r10Exc_ten_zero`, `r10_eq_zero` (R10 never sends), `dirR_eq_dir`,
  `rcv10_of_zero` (`Rcv10`, vacuously), `exc10_of_zero` (`Exc10`), `r10ExcLe_of_zero` (`R10ExcLe`, with the inputs of
  the other faces), `nR_eq_zero`, `r10EndAt_of_zero` (`R10EndAt H n vm` for every `n`, `vm`),
  `key1R10At_of_zero` (`Key1R10At H n`, vacuously).
* `tenFields_ns`: the two `10`-face fields of `LgiFaceInputsB10` (`rcv`, `exc10`) from `ChfTable10 H` and
  `BR10.R3PairsNSAt H 10` only; `lgiFaceInputsB10_of_ns`, `lgiFaceInputsA10_of_ns`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The row `x35R` -/

/-- The indicator of the key `5` (S636). -/
def x5n : ℕ → ℕ
  | 5 => 1
  | _ => 0

theorem x35_data : ∀ j ∈ vars10, x35n j = x3n j + x5n j ∧ x3n j ≤ five10 j ∧ x5n j ≤ pf10 j ∧
    4 * x5n j ≤ m10 j ∧ (x3n j ≠ 0 → j = 3) ∧ (x5n j ≠ 0 → j = 5) := by
  decide +kernel

/-- **The row `x35R` on a `10`-face**: at most one S5 or S636 (no S5 with an S636, `noS5S636_10`; at most one S5 by
ITEM1; at most one S636 by the M-row). -/
theorem x35_holds (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 10)
    (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hv : ∀ c ∈ R, v10 c ∈ vars10) (hitem : ∑ c ∈ R, five10 (v10 c) ≤ 1)
    (hB : 2 ≤ ∑ c ∈ R, pf10 (v10 c) → mrowR.Holds R v10) :
    x35R.Holds R v10 := by
  have hd := fun c (hc : c ∈ R) => x35_data (v10 c) (hv c hc)
  have hsplit : ∑ c ∈ R, x35n (v10 c) = ∑ c ∈ R, x3n (v10 c) + ∑ c ∈ R, x5n (v10 c) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c hc => (hd c hc).1)
  have h3 : ∑ c ∈ R, x3n (v10 c) ≤ 1 :=
    le_trans (Finset.sum_le_sum (fun c hc => (hd c hc).2.1)) hitem
  have h5 : ∑ c ∈ R, x5n (v10 c) ≤ 1 := by
    by_contra h5
    push_neg at h5
    have hP : 2 ≤ ∑ c ∈ R, pf10 (v10 c) :=
      le_trans (by omega : 2 ≤ ∑ c ∈ R, x5n (v10 c)) (Finset.sum_le_sum (fun c hc => (hd c hc).2.2.1))
    have hm := hB hP
    have hmQ : (∑ c ∈ R, ((m10 (v10 c) : ℕ) : ℚ)) ≤ ((5 : ℕ) : ℚ) := hm
    have hmN : ∑ c ∈ R, m10 (v10 c) ≤ 5 := by exact_mod_cast hmQ
    have h4 : 4 * ∑ c ∈ R, x5n (v10 c) ≤ ∑ c ∈ R, m10 (v10 c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun c hc => (hd c hc).2.2.2.1)
    omega
  have hk : 1 ≤ ∑ c ∈ R, x3n (v10 c) → ∑ c ∈ R, x5n (v10 c) = 0 := by
    intro h1
    obtain ⟨c, hc, hc3⟩ : ∃ c ∈ R, x3n (v10 c) ≠ 0 := by
      by_contra hall
      push_neg at hall
      rw [Finset.sum_eq_zero hall] at h1
      omega
    have hkey3 : keyOf c = 3 := key_of_v10 c 3 (by decide) ((hd c hc).2.2.2.2.1 hc3)
    apply Finset.sum_eq_zero
    intro c' hc'
    by_contra h5'
    have hkey5 : keyOf c' = 5 := key_of_v10 c' 5 (by decide) ((hd c' hc').2.2.2.2.2 h5')
    exact noS5S636_10 H d₀ hf R hR hdisj c hc hkey3 c' hc' hkey5
  apply holds_of_nat_le R v10 x35n 1
  rw [hsplit]
  by_cases h1 : 1 ≤ ∑ c ∈ R, x3n (v10 c)
  · rw [hk h1]
    omega
  · omega

/-! ### The zero bound -/

/-- **A face of length 10 ends with charge at most `0`** under the tables of Rules 1-11, given Table 5.4 at 10 and
the M-row at 10. -/
theorem ten_le_zero (H : HK.HKData G) (hT : ChfTable10 H) (hM : MRowAt H 10) (d₀ : G.Dart)
    (hf : H.ρ.faceLen (H.ρ.face d₀) = 10) : chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have hTL := tList10_proved H
  have h27 := pair2727_10 H
  have hTR := treeRows10_proved H
  have hS := s3c5Row10_proved H
  have hF := fPair10_proved H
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
  have hK5 : 5 ≤ ∑ c ∈ R, t310 (v10 c) → ∑ c ∈ R, s3c10 (v10 c) = 0 := hS d₀ hf R hR hdisj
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
  have hx35 := x35_holds H d₀ hf R hR hdisj hv hitem hB
  have hip := ip10z_bound R v10 hv hcap hitem1 hx35 hA hB hK2 hK3 hK5
  have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u10 (v10 c) := Finset.sum_le_sum hu
  have hP : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, ((pv10 (v10 c) : ℕ) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  have hg : ∑ c ∈ R, g10 (v10 c) = ∑ c ∈ R, u10 (v10 c) - (∑ c ∈ R, ((pv10 (v10 c) : ℕ) : ℚ)) / 3 := by
    unfold g10
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  rw [hf] at hbook
  rw [hP] at hbook
  push_cast at hbook
  linarith

/-- Every face of length `10` ends with charge at most `0` under the tables of Rules 1-11. -/
def TenLeZero (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 10 → chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0

theorem tenLeZero_of (H : HK.HKData G) (hT : ChfTable10 H) (hM : MRowAt H 10) : TenLeZero H :=
  fun d₀ hf => ten_le_zero H hT hM d₀ hf

/-- **`TenLeZero` from Table 5.4 at 10 and the non-survivor R3 pairs at 10.** -/
theorem tenLeZero_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10) : TenLeZero H :=
  tenLeZero_of H hT (mrowAt10_of H hNS)

/-! ### Consequences -/

section Consequences

variable (H : HK.HKData G) (hZ : TenLeZero H)
include hZ

theorem r10Exc_ten_zero (f : H.ρ.Face) (hf : H.ρ.faceLen f = 10) : r10Exc H f = 0 := by
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f
  change H.ρ.faceLen (H.ρ.face d₀) = 10 at hf
  change r10Exc H (H.ρ.face d₀) = 0
  unfold r10Exc
  exact max_eq_left (hZ d₀ hf)

/-- **R10 never sends.** -/
theorem r10_eq_zero (d : G.Dart) : r10 H d = 0 := by
  unfold r10
  split_ifs with h
  · exact r10Exc_ten_zero H hZ _ h.1
  · rfl

theorem dirR_eq_dir : dirR H = dir H := by
  funext d
  unfold dirR
  rw [r10_eq_zero H hZ d, add_zero]

/-- **`Rcv10`**, vacuously: no face of length `10` has positive charge. -/
theorem rcv10_of_zero : Rcv10 H := fun d₀ hd hpos => absurd (hZ d₀ hd) (not_le.2 hpos)

/-- **`Exc10`**: every excess is `0`. -/
theorem exc10_of_zero : L72.Exc10 H := by
  intro f hf
  rw [r10Exc_ten_zero H hZ f hf]
  norm_num

/-- **`R10ExcLe`** from `TenLeZero` and the inputs of the other faces. -/
theorem r10ExcLe_of_zero (hL : BoundMidLow H) (hM : BoundMidR10 H) (hS : LargeInputsSplit H) : R10ExcLe H :=
  r10ExcLe_of_exc10 H (exc10_of_zero H hZ) hL hM hS

/-- No cluster has an R10 end. -/
theorem nR_eq_zero {f : H.ρ.Face} (c : Cluster H f) : BR10.nR c = 0 := by
  simp [BR10.nR, BR10.rInd, r10_eq_zero H hZ]

/-- **Every end table `R10EndAt H n vm` holds.** -/
theorem r10EndAt_of_zero (n : ℕ) (vm : ℕ → ℕ) : BR10.R10EndAt H n vm := by
  intro d₀ hd c hc
  rw [nR_eq_zero H hZ c]
  exact Nat.zero_le _

/-- **`Key1R10At H n`**, vacuously (no R10 end). -/
theorem key1R10At_of_zero (n : ℕ) : BR10.Key1R10At H n := by
  intro d₀ hd c hc hk h1
  rw [nR_eq_zero H hZ c] at h1
  omega

end Consequences

/-! ### The forms with the R3 pairs -/

theorem r10_eq_zero_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10) (d : G.Dart) :
    r10 H d = 0 :=
  r10_eq_zero H (tenLeZero_ns H hT hNS) d

theorem rcv10_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10) : Rcv10 H :=
  rcv10_of_zero H (tenLeZero_ns H hT hNS)

theorem r10EndAt_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10) (n : ℕ)
    (vm : ℕ → ℕ) : BR10.R10EndAt H n vm :=
  r10EndAt_of_zero H (tenLeZero_ns H hT hNS) n vm

theorem key1R10At_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10) (n : ℕ) :
    BR10.Key1R10At H n :=
  key1R10At_of_zero H (tenLeZero_ns H hT hNS) n

/-- **The `10`-face fields of `LgiFaceInputsB10`** (`rcv`, `exc10`) from `ChfTable10 H` and
`BR10.R3PairsNSAt H 10` only. -/
theorem tenFields_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10) :
    Rcv10 H ∧ L72.Exc10 H :=
  ⟨rcv10_of_zero H (tenLeZero_ns H hT hNS), exc10_of_zero H (tenLeZero_ns H hT hNS)⟩

theorem lgiFaceInputsB10_of_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10)
    (hL : BoundMidLow H) (hMid : BoundMidR10 H) (hLarge : LgiLargeB H) : LgiFaceInputsB10 H :=
  ⟨hL, (tenFields_ns H hT hNS).1, hMid, (tenFields_ns H hT hNS).2, hLarge⟩

theorem lgiFaceInputsA10_of_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10)
    (hL : BoundMidLow H) (hMid : BoundMidR10 H) (hLarge : LgiLargeA H) : LgiFaceInputsA10 H :=
  ⟨hL, (tenFields_ns H hT hNS).1, hMid, (tenFields_ns H hT hNS).2, hLarge⟩

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.x35_holds
#print axioms Erdos64.Planar.Top.R10F.ten_le_zero
#print axioms Erdos64.Planar.Top.R10F.tenLeZero_ns
#print axioms Erdos64.Planar.Top.R10F.r10_eq_zero
#print axioms Erdos64.Planar.Top.R10F.rcv10_of_zero
#print axioms Erdos64.Planar.Top.R10F.exc10_of_zero
#print axioms Erdos64.Planar.Top.R10F.r10ExcLe_of_zero
#print axioms Erdos64.Planar.Top.R10F.r10EndAt_of_zero
#print axioms Erdos64.Planar.Top.R10F.key1R10At_of_zero
#print axioms Erdos64.Planar.Top.R10F.tenFields_ns
#print axioms Erdos64.Planar.Top.R10F.lgiFaceInputsB10_of_ns
#print axioms Erdos64.Planar.Top.R10F.lgiFaceInputsA10_of_ns
