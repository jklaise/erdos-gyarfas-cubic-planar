/-
Erdős Problem 64 for cubic planar graphs: the pair (6,12) for every face length 5 ≤ L ≤ 128 by shortening
(Track TDX, Tier A).
-/
module

public import Erdos64.Planar.HK.S3.TdxRun612Cover
public import Erdos64.Planar.HK.S3.TdxNoContact
public import Erdos64.Planar.HK.S3.TdxUsedER
public import Erdos64.Planar.HK.S3.HKItemsInst

/-!
# The pair (6,12) for every face length up to 128

Clusters of the types `(6,3,6,5)` and `(3,6,5)` (in the four orientations `T1o o`, `T2o o`) with overlapping
paths do not exist on a face of length `5 ≤ L ≤ 128`.

* `L ≤ 10`: the run at the face length `L` itself (`TdxRun612S.lean`) and `chkTopX_sound_pi2`.
* `L ≥ 11`: no non-path vertex lies on `f` (`tdx_noContact_pair`), so the used positions are one block `usedER L e r`
  (`TdxUsedER.lean`). The block is shortened to the length `K = e + 3 + r ≤ 10` (`tdx_sig_usedER`), and the run at
  `K` refutes the real configuration through the restricted composition `chkTopX_short_soundR` (`TdxShortXR.lean`).

The proof uses no run with `K > 10`, so none of the modules `Run612Kz…`, `Run612Kx…`, `Run612Sp…`, `Run612B…`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tdx_T1o_len (o : ℕ) : (T1o o).path.length = 5 := by
  unfold T1o
  by_cases h : 2 ≤ o
  · rw [if_pos h]
    decide
  · rw [if_neg h]
    decide

theorem tdx_T2o_len (o : ℕ) : (T2o o).path.length = 4 := by
  unfold T2o
  by_cases h : o % 2 = 1
  · rw [if_pos h]
    decide
  · rw [if_neg h]
    decide

theorem tdx_T1o_cov (o : ℕ) : tdxRowCovT (T1o o) = true := by
  unfold T1o
  split_ifs
  · exact tdx_rowCov_06m
  · exact tdx_rowCov_06

theorem tdx_T2o_cov (o : ℕ) : tdxRowCovT (T2o o) = true := by
  unfold T2o
  split_ifs
  · exact tdx_rowCov_12m
  · exact tdx_rowCov_12

/-- The direct case: the run at the face length itself. -/
theorem tdx_pair612_direct {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (o L a : ℕ)
    (ho : o < 4) (hc1 : c1.T = T1o o) (hc2 : c2.T = T2o o) (hL : H.ρ.faceLen f = L) (h5 : 5 ≤ L)
    (hL10 : L ≤ 10) (haL : a < L) (ha : a < 5 ∨ L - 3 ≤ a) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) : False := by
  have hm1 : c1.T.path.length ≤ L := by rw [hc1, tdx_T1o_len]; omega
  have hm2 : c2.T.path.length ≤ L := by rw [hc2, tdx_T2o_len]; omega
  obtain ⟨rr, hrr, hro, hrK, hra⟩ := tdxRuns612_cover o ho L (by omega) h5 a haL ha
  have h1 := (tdxRuns612_ok rr hrr).1
  unfold chkRun612 at h1
  rw [hro, hrK, hra] at h1
  have hcheck : chkTopX (pairOf c1.T c2.T L a rr.order) rr.tree = true := by
    rw [hc1, hc2]
    exact h1
  exact chkTopX_sound_pi2 c1 c2 L a rr.order hL hd hm1 hm2 (by omega) hPi1 hPi2 (hkItemsOf H)
    rr.tree hcheck

/-- The shortened case for one block `(e, r)` of used positions. -/
theorem tdx_pair612_short {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (o L a e r K a' : ℕ) (ho : o < 4) (hc1 : c1.T = T1o o) (hc2 : c2.T = T2o o)
    (hL : H.ρ.faceLen f = L) (h11 : 11 ≤ L) (hL128 : L ≤ 128) (haL : a < L)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f)
    (hgap : e + 3 + r ≤ L) (he4 : 4 ≤ e) (hK : K = e + 3 + r) (hK10 : K ≤ 10)
    (hsa : sig (usedER L e r) a = a') (ha'K : a' < K) (ha'c : a' < 5 ∨ K - 3 ≤ a')
    (hpos2 : ∀ i, i < 4 → usedER L e r ((a + i) % L) = true) : False := by
  have hm1 : c1.T.path.length ≤ L := by rw [hc1, tdx_T1o_len]; omega
  have hm2 : c2.T.path.length ≤ L := by rw [hc2, tdx_T2o_len]; omega
  have hrc1 : tdxRowCovT c1.T = true := by rw [hc1]; exact tdx_T1o_cov o
  have hrc2 : tdxRowCovT c2.T = true := by rw [hc2]; exact tdx_T2o_cov o
  have hp1 : c1.T.path.length = 5 := by rw [hc1, tdx_T1o_len]
  have hp2 : c2.T.path.length = 4 := by rw [hc2, tdx_T2o_len]
  obtain ⟨rr, hrr, hro, hrK, hra⟩ := tdxRuns612_cover o ho K (by omega) (by omega) a' ha'K ha'c
  have hok := tdxRuns612_ok rr hrr
  -- the positions of the cluster vertices on `f` are used
  have hRinj : ∀ p q, p < L → q < L →
      (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).R p =
        (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).R q → p = q := by
    intro p q hp hq hpq
    by_contra hne
    have h1 := (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).hV0inj p q hp hq hne
    rw [← (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).hR0 p hp,
      ← (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).hR0 q hq] at h1
    exact h1 hpq
  have hnc : ∀ s v j, (s = 1 ∧ v < (pairOf c1.T c2.T L a rr.order).n1 ∨
      s = 2 ∧ v < (pairOf c1.T c2.T L a rr.order).n2) → j < (pairOf c1.T c2.T L a rr.order).L →
      (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).Vr s v =
        (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).R j →
      usedER (pairOf c1.T c2.T L a rr.order).L e r j = true := by
    intro s v j hsv hj hvj
    have hj' : j < L := hj
    have hpath := tdx_noContact_pair (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128) (by omega)
      hrc1 hrc2 s v j hsv hj' hvj
    rcases hpath with ⟨rfl, hvp⟩ | ⟨rfl, hvp⟩
    · obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hvp
      have hi' : i < (pairOf c1.T c2.T L a rr.order).path1.length := by simpa [pairOf] using hi
      have hr := (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).hpath1 i hi'
      have hgi : (pairOf c1.T c2.T L a rr.order).path1.getD i 0 = v := by
        show (c1.T.path.map Fin.val).getD i 0 = v
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simpa using hvi
      rw [hgi] at hr
      have hil : i < 5 := by simpa [hp1] using hi
      have hji : j = i := hRinj j i hj' (by omega) (hvj.symm.trans hr)
      exact usedER_le (by omega)
    · obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hvp
      have hi' : i < (pairOf c1.T c2.T L a rr.order).path2.length := by simpa [pairOf] using hi
      have hr := (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128).hpath2 i hi'
      have hgi : (pairOf c1.T c2.T L a rr.order).path2.getD i 0 = v := by
        show (c2.T.path.map Fin.val).getD i 0 = v
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simpa using hvi
      rw [hgi] at hr
      have hil : i < 4 := by simpa [hp2] using hi
      have hmod : (a + i) % L < L := Nat.mod_lt _ (by omega)
      have hji : j = (a + i) % L := hRinj j _ hj' hmod (hvj.symm.trans hr)
      rw [hji]
      exact hpos2 i hil
  have hc : CtcHyp (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128) (usedER L e r) :=
    tdx_ctcHyp_ER (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128) (by show 0 < L; omega) hnc
  have hX := tdx_xLeafTransfersR_realOf c1 c2 L a rr.order hL hd hm1 hm2 hL128 hPi1 hPi2
    (hkItemsOf H) (used := usedER L e r) (usedER_le (Nat.zero_le e)) (by omega)
  obtain ⟨-, -, hsL⟩ := tdx_sig_usedER hgap
  apply chkTopX_short_soundR (realOf H c1 c2 L a rr.order hL hd hm1 hm2 hL128) hc hX
    (show a < L from haL) rr.tree hok.2
  show chkTopX (pairOf c1.T c2.T (sig (usedER L e r) L) (sig (usedER L e r) a) rr.order) rr.tree = true
  rw [hsL, hsa, ← hK]
  have h1 := hok.1
  unfold chkRun612 at h1
  rw [hro, hrK, hra] at h1
  rw [hc1, hc2]
  exact h1

/-- **The pair (6,12) for every face length `5 ≤ L ≤ 128`.** Clusters of the types `T1o o` and `T2o o` whose paths
overlap (the placement `a` is `0 … 4` or `L - 3 … L - 1`) do not exist, when both are in `Πf`. -/
theorem tdx_pair612_le128 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (o L a : ℕ)
    (ho : o < 4) (hc1 : c1.T = T1o o) (hc2 : c2.T = T2o o) (hL : H.ρ.faceLen f = L) (h5 : 5 ≤ L)
    (hL128 : L ≤ 128) (haL : a < L) (ha : a < 5 ∨ L - 3 ≤ a) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) : False := by
  rcases Nat.lt_or_ge L 11 with hsmall | hbig
  · exact tdx_pair612_direct c1 c2 o L a ho hc1 hc2 hL h5 (by omega) haL ha hd hPi1 hPi2
  · rcases ha with ha5 | haL3
    · by_cases ha1 : a ≤ 1
      · have hgap : 4 + 3 + 0 ≤ L := by omega
        exact tdx_pair612_short c1 c2 o L a 4 0 7 a ho hc1 hc2 hL hbig hL128 haL hd hPi1 hPi2
          hgap (le_refl 4) rfl (by omega) ((tdx_sig_usedER hgap).1 a (by omega)) (by omega)
          (by omega) (fun i hi => by
            rw [Nat.mod_eq_of_lt (by omega)]
            exact usedER_le (by omega))
      · have hgap : (a + 3) + 3 + 0 ≤ L := by omega
        exact tdx_pair612_short c1 c2 o L a (a + 3) 0 (a + 6) a ho hc1 hc2 hL hbig hL128 haL hd
          hPi1 hPi2 hgap (by omega) (by omega) (by omega)
          ((tdx_sig_usedER hgap).1 a (by omega)) (by omega) (by omega) (fun i hi => by
            rw [Nat.mod_eq_of_lt (by omega)]
            exact usedER_le (by omega))
    · have hgap : 4 + 3 + (L - a) ≤ L := by omega
      have hsa : sig (usedER L 4 (L - a)) a = 7 := by
        have h1 := (tdx_sig_usedER hgap).2.1
        rw [show L - (L - a) = a by omega] at h1
        exact h1
      exact tdx_pair612_short c1 c2 o L a 4 (L - a) (7 + (L - a)) 7 ho hc1 hc2 hL hbig hL128 haL hd
        hPi1 hPi2 hgap (le_refl 4) (by omega) (by omega) hsa (by omega) (by omega)
        (fun i hi => by
          by_cases h : a + i < L
          · rw [Nat.mod_eq_of_lt h]
            exact usedER_ge (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            exact usedER_le (by omega))

#print axioms tdx_pair612_le128

end Erdos64.Planar.HK.S3.Tree
