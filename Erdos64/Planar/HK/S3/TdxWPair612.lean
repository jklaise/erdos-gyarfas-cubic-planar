/-
Erdős Problem 64 for cubic planar graphs: the pair (6,12) for every face length L ≥ 5 (Track TDX, item 3).
-/
module

public import Erdos64.Planar.HK.S3.TdxWUsedER
public import Erdos64.Planar.HK.S3.TdxPair612

/-!
# The pair (6,12) for every face length

The hnorm-free realization `realOfW` (`TdxWReal.lean`) exists for every face length, so the shortening route of
`TdxPair612.lean` runs on the W path without the bound `L ≤ 128`:

* `5 ≤ L ≤ 10`: the shortening with every position used (`sig` is the identity), and the run at `K = L`;
* `L ≥ 11`: the block `usedER L e r`, shortened to `K = e + 3 + r ≤ 10`, and the run at `K`.

Both cases go through `tdx_pair612W_core`, which takes the used set, its shortened values and its contact
hypotheses. The same core works for any pair whose runs satisfy `xOK`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The shortening core on the W path: a used set whose shortened length and placement are a run of
`tdxRuns612`, with the contact hypotheses for every decision order. -/
theorem tdx_pair612W_core {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (o L a K a' : ℕ) (used : ℕ → Bool) (ho : o < 4) (hc1 : c1.T = T1o o) (hc2 : c2.T = T2o o)
    (hL : H.ρ.faceLen f = L) (h5 : 5 ≤ L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (hK10 : K ≤ 10) (hK5 : 5 ≤ K) (ha'K : a' < K)
    (ha'c : a' < 5 ∨ K - 3 ≤ a') (hsL : sig used L = K) (hsa : sig used a = a')
    (h0 : used 0 = true)
    (hctc : ∀ (order : List (ℕ × ℕ)) (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L),
      CtcHypW (realOfW H c1 c2 L a order hL hd hm1 hm2) used) : False := by
  have hm1 : c1.T.path.length ≤ L := by rw [hc1, tdx_T1o_len]; omega
  have hm2 : c2.T.path.length ≤ L := by rw [hc2, tdx_T2o_len]; omega
  obtain ⟨rr, hrr, hro, hrK, hra⟩ := tdxRuns612_cover o ho K (by omega) hK5 a' ha'K ha'c
  have hok := tdxRuns612_ok rr hrr
  have hX := tdx_xLeafTransfersR_realOfW c1 c2 L a rr.order hL hd hm1 hm2 hPi1 hPi2
    (hkItemsOf H) (used := used) h0 (by omega)
  apply chkTopX_short_soundRW (realOfW H c1 c2 L a rr.order hL hd hm1 hm2) (hctc rr.order hm1 hm2) hX
    (show a < L from haL) rr.tree hok.2
  show chkTopX (pairOf c1.T c2.T (sig used L) (sig used a) rr.order) rr.tree = true
  rw [hsL, hsa]
  have h1 := hok.1
  unfold chkRun612 at h1
  rw [hro, hrK, hra] at h1
  rw [hc1, hc2]
  exact h1

/-- The contact hypotheses for the block `usedER L e r` on the W path, from the no-contact lemma. -/
theorem tdx_pair612W_ctcER {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (o L a e r : ℕ)
    (hc1 : c1.T = T1o o) (hc2 : c2.T = T2o o) (hL : H.ρ.faceLen f = L) (h11 : 11 ≤ L)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (he4 : 4 ≤ e)
    (hpos2 : ∀ i, i < 4 → usedER L e r ((a + i) % L) = true)
    (order : List (ℕ × ℕ)) (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) :
    CtcHypW (realOfW H c1 c2 L a order hL hd hm1 hm2) (usedER L e r) := by
  have hrc1 : tdxRowCovT c1.T = true := by rw [hc1]; exact tdx_T1o_cov o
  have hrc2 : tdxRowCovT c2.T = true := by rw [hc2]; exact tdx_T2o_cov o
  have hp1 : c1.T.path.length = 5 := by rw [hc1, tdx_T1o_len]
  have hp2 : c2.T.path.length = 4 := by rw [hc2, tdx_T2o_len]
  have hRinj : ∀ p q, p < L → q < L →
      (realOfW H c1 c2 L a order hL hd hm1 hm2).R p =
        (realOfW H c1 c2 L a order hL hd hm1 hm2).R q → p = q := by
    intro p q hp hq hpq
    by_contra hne
    have h1 := (realOfW H c1 c2 L a order hL hd hm1 hm2).hV0inj p q hp hq hne
    rw [← (realOfW H c1 c2 L a order hL hd hm1 hm2).hR0 p hp,
      ← (realOfW H c1 c2 L a order hL hd hm1 hm2).hR0 q hq] at h1
    exact h1 hpq
  have hnc : ∀ s v j, (s = 1 ∧ v < (pairOf c1.T c2.T L a order).n1 ∨
      s = 2 ∧ v < (pairOf c1.T c2.T L a order).n2) → j < (pairOf c1.T c2.T L a order).L →
      (realOfW H c1 c2 L a order hL hd hm1 hm2).Vr s v =
        (realOfW H c1 c2 L a order hL hd hm1 hm2).R j →
      usedER (pairOf c1.T c2.T L a order).L e r j = true := by
    intro s v j hsv hj hvj
    have hj' : j < L := hj
    have hpath := tdx_noContact_pairW (realOfW H c1 c2 L a order hL hd hm1 hm2) (by omega)
      hrc1 hrc2 s v j hsv hj' hvj
    rcases hpath with ⟨rfl, hvp⟩ | ⟨rfl, hvp⟩
    · obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hvp
      have hi' : i < (pairOf c1.T c2.T L a order).path1.length := by simpa [pairOf] using hi
      have hr := (realOfW H c1 c2 L a order hL hd hm1 hm2).hpath1 i hi'
      have hgi : (pairOf c1.T c2.T L a order).path1.getD i 0 = v := by
        show (c1.T.path.map Fin.val).getD i 0 = v
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simpa using hvi
      rw [hgi] at hr
      have hil : i < 5 := by simpa [hp1] using hi
      have hji : j = i := hRinj j i hj' (by omega) (hvj.symm.trans hr)
      exact usedER_le (by omega)
    · obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hvp
      have hi' : i < (pairOf c1.T c2.T L a order).path2.length := by simpa [pairOf] using hi
      have hr := (realOfW H c1 c2 L a order hL hd hm1 hm2).hpath2 i hi'
      have hgi : (pairOf c1.T c2.T L a order).path2.getD i 0 = v := by
        show (c2.T.path.map Fin.val).getD i 0 = v
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simpa using hvi
      rw [hgi] at hr
      have hil : i < 4 := by simpa [hp2] using hi
      have hmod : (a + i) % L < L := Nat.mod_lt _ (by omega)
      have hji : j = (a + i) % L := hRinj j _ hj' hmod (hvj.symm.trans hr)
      rw [hji]
      exact hpos2 i hil
  exact tdx_ctcHyp_ERW (realOfW H c1 c2 L a order hL hd hm1 hm2) (by show 0 < L; omega) hnc

/-- **The pair (6,12) for every face length `L ≥ 5`.** Clusters of the types `T1o o` and `T2o o` whose paths
overlap (the placement `a` is `0 … 4` or `L - 3 … L - 1`) do not exist, when both are in `Πf`. There is no upper
bound on `L`. -/
theorem tdx_pair612_all {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (o L a : ℕ)
    (ho : o < 4) (hc1 : c1.T = T1o o) (hc2 : c2.T = T2o o) (hL : H.ρ.faceLen f = L) (h5 : 5 ≤ L)
    (haL : a < L) (ha : a < 5 ∨ L - 3 ≤ a) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) : False := by
  rcases Nat.lt_or_ge L 11 with hsmall | hbig
  · -- every position used: the shortening is the identity
    have hsig : ∀ x, sig (fun _ => true) x = x := fun x => sig_id_of_used x (fun _ _ => rfl)
    exact tdx_pair612W_core c1 c2 o L a L a (fun _ => true) ho hc1 hc2 hL h5 haL hd hPi1 hPi2
      (by omega) h5 haL ha (hsig L) (hsig a) rfl
      (fun order hm1 hm2 =>
        { h0 := rfl
          hUL := rfl
          hL := (show 0 < L by omega)
          ctc := fun _ _ _ _ _ => rfl })
  · rcases ha with ha5 | haL3
    · by_cases ha1 : a ≤ 1
      · have hgap : 4 + 3 + 0 ≤ L := by omega
        have hpos2 : ∀ i, i < 4 → usedER L 4 0 ((a + i) % L) = true := fun i hi => by
          rw [Nat.mod_eq_of_lt (by omega)]
          exact usedER_le (by omega)
        exact tdx_pair612W_core c1 c2 o L a 7 a (usedER L 4 0) ho hc1 hc2 hL h5 haL hd hPi1 hPi2
          (by omega) (by omega) (by omega) (by omega) (tdx_sig_usedER hgap).2.2
          ((tdx_sig_usedER hgap).1 a (by omega)) (usedER_le (Nat.zero_le 4))
          (tdx_pair612W_ctcER c1 c2 o L a 4 0 hc1 hc2 hL hbig hd (le_refl 4) hpos2)
      · have hgap : (a + 3) + 3 + 0 ≤ L := by omega
        have hpos2 : ∀ i, i < 4 → usedER L (a + 3) 0 ((a + i) % L) = true := fun i hi => by
          rw [Nat.mod_eq_of_lt (by omega)]
          exact usedER_le (by omega)
        have hsL : sig (usedER L (a + 3) 0) L = a + 6 := by
          have := (tdx_sig_usedER hgap).2.2
          omega
        exact tdx_pair612W_core c1 c2 o L a (a + 6) a (usedER L (a + 3) 0) ho hc1 hc2 hL h5 haL hd
          hPi1 hPi2 (by omega) (by omega) (by omega) (by omega) hsL
          ((tdx_sig_usedER hgap).1 a (by omega)) (usedER_le (Nat.zero_le _))
          (tdx_pair612W_ctcER c1 c2 o L a (a + 3) 0 hc1 hc2 hL hbig hd (by omega) hpos2)
    · have hgap : 4 + 3 + (L - a) ≤ L := by omega
      have hsa : sig (usedER L 4 (L - a)) a = 7 := by
        have h1 := (tdx_sig_usedER hgap).2.1
        rw [show L - (L - a) = a by omega] at h1
        exact h1
      have hsL : sig (usedER L 4 (L - a)) L = 7 + (L - a) := by
        have := (tdx_sig_usedER hgap).2.2
        omega
      have hpos2 : ∀ i, i < 4 → usedER L 4 (L - a) ((a + i) % L) = true := fun i hi => by
        by_cases h : a + i < L
        · rw [Nat.mod_eq_of_lt h]
          exact usedER_ge (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          exact usedER_le (by omega)
      exact tdx_pair612W_core c1 c2 o L a (7 + (L - a)) 7 (usedER L 4 (L - a)) ho hc1 hc2 hL h5 haL
        hd hPi1 hPi2 (by omega) (by omega) (by omega) (by omega) hsL hsa (usedER_le (Nat.zero_le 4))
        (tdx_pair612W_ctcER c1 c2 o L a 4 (L - a) hc1 hc2 hL hbig hd (le_refl 4) hpos2)

#print axioms tdx_pair612_all

end Erdos64.Planar.HK.S3.Tree
