/-
Erdős Problem 64 for cubic planar graphs: the contact core with exempt shortened classes, and the pair (27,27)
outside its survivor classes (agent RP27).
-/
module

public import Erdos64.Planar.HK.S3.CtcCore

/-!
# The pair (27,27) outside its survivor classes

`ctc_pairOK_of_runs` (`CtcCore.lean`) asks for a closed run in every shortened class. For the pair (27,27) two
shortened classes do not close (P341's survivor placement `(a = 2, d = -1)`): the class `(o = 2, a = 2)` and the wrap
class `(o = 1, r = 2)`. Here:

* `ctcCoverSX k1 k2 Dmax exA exR runs`: the shortened cover of `CtcCore.lean` in which a class `(o, a)` with
  `exA o a = true` and a wrap class `(o, r)` with `exR o r = true` need no run;
* `TdxPairOKX H Lmin k1 k2 Dmax exA exR`: `TdxPairOK` without the exempt classes above `Dmax`;
* `ctc_pairOKX_of_runs`: a copy of `ctc_pairOK_of_runs` with the exempt classes (the direct cover is unchanged);
* `p27Surv`, `Pair27Off`: the pair (27,27) at every placement except `(o = 2, a = 2)` and `(o = 1, a = L - 2)`;
  `p27_off_of_X` turns the exempt form with `p27ExA`, `p27ExR` into `Pair27Off`.

No new mathematics: the proofs are the ones of `ctc_pairOK_of_runs`, with the exempt classes skipped.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The shortened cover with exempt classes: `exA o a` for the classes `a < m1`, `exR o r` for the wrap classes. -/
def ctcCoverSX (k1 k2 Dmax : ℕ) (exA exR : ℕ → ℕ → Bool) (runs : List CRun) : Bool :=
  (List.range 4).all fun o =>
    ((List.range (tdxM k1)).all fun a =>
      ctcRigClass k1 k2 o a || exA o a ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          (List.range (4 * (ctcC k1 + ctcC k2) + 1)).all fun t =>
            ctcHasRunS runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3 + t) a) &&
    ((List.range (tdxM k2)).all fun r =>
      decide (r = 0) || exR o r ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          (List.range (4 * (ctcC k1 + ctcC k2) + 1)).all fun t =>
            ctcHasRunS runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r + t)
              (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + t))

theorem ctcCoverSX_spec1 {k1 k2 Dmax : ℕ} {exA exR : ℕ → ℕ → Bool} {runs : List CRun}
    (h : ctcCoverSX k1 k2 Dmax exA exR runs = true) (o : ℕ) (ho : o < 4) (a : ℕ) (ha : a < tdxM k1)
    (hnr : ctcRigClass k1 k2 o a = false) (hex : exA o a = false) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧ ∀ t, t ≤ 4 * (ctcC k1 + ctcC k2) →
      ctcHasRunS runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3 + t) a = true := by
  unfold ctcCoverSX at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1 a (List.mem_range.2 ha)
  simp only [hnr, hex, Bool.false_or, List.any_eq_true] at h2
  obtain ⟨δ, hδ, hrun⟩ := h2
  exact ⟨δ, List.mem_range.1 hδ, fun t ht => List.all_eq_true.1 hrun t (List.mem_range.2 (by omega))⟩

theorem ctcCoverSX_spec2 {k1 k2 Dmax : ℕ} {exA exR : ℕ → ℕ → Bool} {runs : List CRun}
    (h : ctcCoverSX k1 k2 Dmax exA exR runs = true) (o : ℕ) (ho : o < 4) (r : ℕ) (hr0 : 1 ≤ r)
    (hr : r < tdxM k2) (hex : exR o r = false) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧ ∀ t, t ≤ 4 * (ctcC k1 + ctcC k2) →
      ctcHasRunS runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r + t)
        (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + t) = true := by
  unfold ctcCoverSX at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 r (List.mem_range.2 hr)
  simp only [hex, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h2
  rcases h2 with h2 | ⟨δ, hδ, hrun⟩
  · omega
  · exact ⟨δ, hδ, fun t ht => List.all_eq_true.1 hrun t (List.mem_range.2 (by omega))⟩

/-- **`TdxPairOK` with exempt shortened classes.** Above `Dmax`, the classes `(o, a)` with `a < m1` and
`exA o a = true`, and the wrap classes `(o, L - a)` with `exR o (L - a) = true`, are not claimed. -/
def TdxPairOKX (H : HK.HKData G) (Lmin k1 k2 Dmax : ℕ) (exA exR : ℕ → ℕ → Bool) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o L a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
    c2.T = tdxT2 k2 o → H.ρ.faceLen f = L → Lmin ≤ L → a < L →
    (a < (tdxT1 k1 o).path.length ∨ L < a + (tdxT2 k2 o).path.length) →
    (Dmax < L → a < tdxM k1 → exA o a = false) →
    (Dmax < L → tdxM k1 ≤ a → exR o (L - a) = false) →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f → c1.faceSet = c2.faceSet

/-- **The contact core with exempt classes** (copy of `ctc_pairOK_of_runs`). -/
theorem ctc_pairOKX_of_runs (H : HK.HKData G) (Lmin k1 k2 Dmax : ℕ) (exA exR : ℕ → ℕ → Bool)
    (runs : List CRun) (hok : runs.all (ctcRunChk k1 k2) = true)
    (hcovD : ctcCoverD k1 k2 Dmax runs = true) (hcovS : ctcCoverSX k1 k2 Dmax exA exR runs = true)
    (hdat : ctcPairData k1 k2 = true) (hDm : tdxM k1 + tdxM k2 + 1 ≤ Dmax) (h128 : Dmax ≤ 128) :
    TdxPairOKX H Lmin k1 k2 Dmax exA exR := by
  intro f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov hexA hexR hd hPi1 hPi2
  simp only [ctcPairData, Bool.and_eq_true, decide_eq_true_eq] at hdat
  obtain ⟨⟨⟨⟨⟨hk1, hk1'⟩, hk2⟩, hk2'⟩, hm1two⟩, hm2two⟩ := hdat
  by_cases hrig : ctcRigClass k1 k2 o a = true
  · simp only [ctcRigClass, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrig
    obtain ⟨⟨hkk, ha0⟩, hcase⟩ := hrig
    subst hkk
    subst ha0
    have hd0 : c1.d₀ = c2.d₀ := by rw [hd]; rfl
    rcases hcase with ho03 | ⟨ho12, hmir⟩
    · have hT : c1.T = c2.T := by rw [hc1, hc2]; exact tdx_diag_T _ o ho03
      rw [tdx_diag_same c1 c2 hT hd]
    · rcases ho12 with rfl | rfl
      · exact ctc_mirror_key _ hmir c1 c2 hc1 hc2 hd0
      · exact (ctc_mirror_key _ hmir c2 c1 hc2 hc1 hd0.symm).symm
  · exfalso
    have hnr : ctcRigClass k1 k2 o a = false := by simpa using hrig
    rw [tdxT1_len, tdxT2_len] at hov
    have hl1 : c1.T.path.length = tdxM k1 := by rw [hc1, tdxT1_len]
    have hl2 : c2.T.path.length = tdxM k2 := by rw [hc2, tdxT2_len]
    have hm1L : tdxM k1 ≤ L := by rw [← hl1, ← hL]; exact tdx_path_le c1
    have hm2L : tdxM k2 ≤ L := by rw [← hl2, ← hL]; exact tdx_path_le c2
    have h3L : 3 ≤ L := by rw [← hL]; exact H.three_le_faceLen f
    by_cases hsmall : L ≤ Dmax
    · -- the direct case through the original realization
      obtain ⟨rr, hrr, hro, hrK, hra⟩ :=
        ctcCoverD_spec hcovD o ho L h3L hm1L hm2L hsmall a haL hov hnr
      have hck := List.all_eq_true.1 hok rr hrr
      unfold ctcRunChk at hck
      rw [hro, hrK, hra] at hck
      have hm1 : c1.T.path.length ≤ L := by omega
      have hm2 : c2.T.path.length ≤ L := by omega
      exact chkTopC_sound_pi2 c1 c2 L a rr.order hL hd hm1 hm2 (by omega) hPi1 hPi2 (hkItemsOf H)
        rr.nc rr.tree (by rw [hc1, hc2]; exact hck)
    · push_neg at hsmall
      have h4 : 4 ≤ L := by omega
      by_cases h1 : a < tdxM k1
      · obtain ⟨he1, he2, he3⟩ := tdxE1_spec (tdxM k1) (tdxM k2) a
        have he3' := he3 h1 (by omega)
        obtain ⟨δ, hδ, hrunS⟩ := ctcCoverSX_spec1 hcovS o ho a h1 hnr (hexA hsmall h1)
        have hgap : tdxE1 (tdxM k1) (tdxM k2) a + δ + 3 + 0 ≤ L := by omega
        refine ctc_pairW_block c1 c2 k1 k2 o L a (tdxE1 (tdxM k1) (tdxM k2) a + δ) 0 runs hok hc1 hc2
          hk1 hk1' hk2 hk2' hL h4 haL hd hPi1 hPi2 hgap
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            rw [Nat.mod_eq_of_lt (by omega)]
            exact usedER_le (by omega)) (fun _ => a) ?_ ?_
        · intro t _
          exact ctc_sig_id (vrOf H c1 c2) (fun j hj => usedER_le (by omega))
        · intro t ht
          have h := hrunS t ht
          simp only [Nat.add_zero]
          exact h
      · have h2 : L < a + tdxM k2 := by omega
        obtain ⟨he1, he2, he3⟩ := tdxE2_spec (tdxM k1) (tdxM k2) (L - a)
        have he3' := he3 (by omega) (by omega)
        obtain ⟨δ, hδ, hrunS⟩ := ctcCoverSX_spec2 hcovS o ho (L - a) (by omega) (by omega)
          (hexR hsmall (by omega))
        have hgap : tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ + 3 + (L - a) ≤ L := by omega
        refine ctc_pairW_block c1 c2 k1 k2 o L a (tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ) (L - a) runs hok
          hc1 hc2 hk1 hk1' hk2 hk2' hL h4 haL hd hPi1 hPi2 hgap
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            by_cases hai : a + i < L
            · rw [Nat.mod_eq_of_lt hai]
              exact usedER_ge (by omega)
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              exact usedER_le (by omega))
          (fun t => tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ + 3 + t) ?_ ?_
        · intro t ht
          have hw := ctc_sig_wrap (vrOf H c1 c2) (n1 := c1.T.n) (n2 := c2.T.n)
            (e := tdxE2 (tdxM k1) (tdxM k2) (L - a) + δ) (show L - a ≤ L by omega)
          rw [show L - (L - a) = a by omega] at hw
          omega
        · intro t ht
          exact hrunS t ht

/-! ### The pair (27,27) outside its survivor classes -/

/-- **The survivor classes of (27,27)** at the face length `L`: the mirror cluster first and the plain one starting two
positions later (`o = 2`, `a = 2`), or the same two clusters in the other order (`o = 1`, `a = L - 2`). -/
def p27Surv (o a L : ℕ) : Prop := (o = 2 ∧ a = 2) ∨ (o = 1 ∧ a + 2 = L)

/-- The exempt class `(o = 2, a = 2)`. -/
def p27ExA (o a : ℕ) : Bool := o == 2 && a == 2

/-- The exempt wrap class `(o = 1, r = 2)`. -/
def p27ExR (o r : ℕ) : Bool := o == 1 && r == 2

/-- **The pair (27,27) outside the survivor classes**, on faces of length at least `Lmin`: two key-27 clusters of
`Π_f` whose paths overlap at a placement that is not a survivor class have the same face set. -/
def Pair27Off (H : HK.HKData G) (Lmin : ℕ) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o L a : ℕ), o < 4 → c1.T = tdxT1 27 o →
    c2.T = tdxT2 27 o → H.ρ.faceLen f = L → Lmin ≤ L → a < L →
    (a < (tdxT1 27 o).path.length ∨ L < a + (tdxT2 27 o).path.length) → ¬ p27Surv o a L →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f → c1.faceSet = c2.faceSet

/-- The exempt form with `p27ExA`, `p27ExR` gives `Pair27Off`. -/
theorem p27_off_of_X {H : HK.HKData G} {Lmin Dmax : ℕ}
    (h : TdxPairOKX H Lmin 27 27 Dmax p27ExA p27ExR) : Pair27Off H Lmin := by
  intro f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov hns hd hPi1 hPi2
  refine h f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov ?_ ?_ hd hPi1 hPi2
  · intro _ _
    by_contra hc
    apply hns
    left
    unfold p27ExA at hc
    simpa [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] using hc
  · intro _ _
    by_contra hc
    apply hns
    right
    unfold p27ExR at hc
    have hc' : o = 1 ∧ L - a = 2 := by simpa [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] using hc
    exact ⟨hc'.1, by omega⟩

/-- `Pair27Off` for a larger lower bound. -/
theorem pair27Off_mono {H : HK.HKData G} {Lmin Lmin' : ℕ} (h : Pair27Off H Lmin) (hle : Lmin ≤ Lmin') :
    Pair27Off H Lmin' :=
  fun f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov hns hd hPi1 hPi2 =>
    h f c1 c2 o L a ho hc1 hc2 hL (le_trans hle hLmin) haL hov hns hd hPi1 hPi2

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.ctc_pairOKX_of_runs
#print axioms Erdos64.Planar.HK.S3.Tree.p27_off_of_X
