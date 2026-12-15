/-
Erdős Problem 64 for cubic planar graphs: R3 from shortened runs, for every face length (agent R3P).
-/
module

public import Erdos64.Planar.HK.S4.R3ShortSound
public import Erdos64.Planar.HK.S4.R3UsedPD

/-!
# R3 from shortened runs

`r3_short_run`: a real configuration (two clusters of `Π_f` with P-disjoint paths on a face of length `n ≤ 128`)
has no common vertex off `f` when the class `(o, min g1 2, min g2 2)` of its gaps is covered by shortened runs
(`sClassOK`). Proof: the used set `U = pdU` (both paths and the contacts) satisfies `CtcHypW`; its shortened
placement and length are `m1 + g1' + t1` and `m1 + m2 + g1' + g2' + t1 + t2` with `t1 + t2 ≤ 4 B`
(`pdE_sig_a`, `pdE_sig_L`, monotonicity, `pd_sig_upper`); the run at that `(K, a)` passes on the shortened pair,
so `chkTopR_short_soundW` refutes a common vertex off `f` (every accepting state would contain it).

`r3_pairAt_allS`: all classes covered gives `R3PairAt H n k1 k2` (unfolded) for every `n ≤ 128`.
`r3_pairAt_mix`: at one length `n`, classes covered by shortened runs and the other placements by exact runs.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **One real configuration from the shortened runs of its class.** -/
theorem r3_short_run (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (k1 k2 o n a : ℕ)
    (hc1 : c1.T = tdxT1 k1 o) (hc2 : c2.T = tdxT2 k2 o) (hL : H.ρ.faceLen f = n) (h128 : n ≤ 128)
    (ha1 : tdxM k1 ≤ a) (ha2 : a + tdxM k2 ≤ n) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (hk : ctcPairData k1 k2 = true)
    (hB : r3B k1 k2 = ctcC k1 + ctcC k2) (runs : List SRun) (hok : runs.all (sRunChk k1 k2) = true)
    (hcls : sClassOK k1 k2 o (min (a - tdxM k1) 2) (min (n - a - tdxM k2) 2) runs = true)
    (v : Fin c1.T.n) (w : Fin c2.T.n) (hvw : c1.φ v = c2.φ w) : c1.φ v ∈ H.ρ.faceVerts f := by
  by_contra hoff
  simp only [ctcPairData, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨hk1, hk1'⟩, hk2⟩, hk2'⟩, hm1two⟩, hm2two⟩ := hk
  have hl1 : c1.T.path.length = tdxM k1 := by rw [hc1, tdxT1_len]
  have hl2 : c2.T.path.length = tdxM k2 := by rw [hc2, tdxT2_len]
  have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
  have h4 : 4 ≤ n := by omega
  have han : a < n := by omega
  -- the base set and its shortened values
  have hEa : sig (pdE n (tdxM k1) a (tdxM k2)) a = tdxM k1 + min (a - tdxM k1) 2 :=
    pdE_sig_a (by omega) ha1 (by omega) ha2
  have hEn : sig (pdE n (tdxM k1) a (tdxM k2)) n =
      tdxM k1 + min (a - tdxM k1) 2 + tdxM k2 + min (n - a - tdxM k2) 2 :=
    pdE_sig_L (by omega) ha1 (by omega) ha2
  -- the used set with contacts (it does not depend on the decision order)
  have hlowA : sig (pdE n (tdxM k1) a (tdxM k2)) a ≤
      sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) a :=
    ctc_sig_mono pdE_le_pdU a
  have hint := sig_interval_mono (E := pdE n (tdxM k1) a (tdxM k2))
    (U := pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) pdE_le_pdU a (n - a)
  rw [show a + (n - a) = n by omega] at hint
  have hcov1 : ctcCovT c1.T (ctcTF k1) = true := by rw [hc1]; exact ctc_cov_key hk1 hk1' _
  have hcov2 : ctcCovT c2.T (ctcTF k2) = true := by rw [hc2]; exact ctc_cov_key hk2 hk2' _
  have hpos1 : ∀ i, i < c1.T.path.length → pdE n (tdxM k1) a (tdxM k2) i = true := fun i hi =>
    pdE_iff.2 (Or.inl (Or.inl (by omega)))
  have hpos2 : ∀ i, i < c2.T.path.length → pdE n (tdxM k1) a (tdxM k2) ((a + i) % n) = true := by
    intro i hi
    rw [Nat.mod_eq_of_lt (by omega)]
    exact pdE_iff.2 (Or.inl (Or.inr ⟨by omega, by omega⟩))
  have hupA : sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) a ≤
      sig (pdE n (tdxM k1) a (tdxM k2)) a + 4 * (ctcC k1 + ctcC k2) :=
    pd_sig_upper (realOfW H c1 c2 n a [] hL hd hm1 hm2) h4 hcov1 hcov2 hpos1 hpos2 a
  have hupN : sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) n ≤
      sig (pdE n (tdxM k1) a (tdxM k2)) n + 4 * (ctcC k1 + ctcC k2) :=
    pd_sig_upper (realOfW H c1 c2 n a [] hL hd hm1 hm2) h4 hcov1 hcov2 hpos1 hpos2 n
  -- the offsets and the run of the class
  obtain ⟨rr, hrr, hro, hrK, hra⟩ := sClassOK_spec hcls
    (t1 := sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) a - (tdxM k1 + min (a - tdxM k1) 2))
    (t2 := sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) n -
      sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) a - (tdxM k2 + min (n - a - tdxM k2) 2))
    (by rw [hB]; omega)
  have hK : rr.K = sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) n := by
    rw [hrK]; omega
  have hA : rr.a = sig (pdU (vrOf H c1 c2) c1.T.n c2.T.n n (tdxM k1) a (tdxM k2)) a := by
    rw [hra]; omega
  have hck := List.all_eq_true.1 hok rr hrr
  unfold sRunChk at hck
  rw [Bool.and_eq_true] at hck
  obtain ⟨hchk, hrok⟩ := hck
  rw [hro, hK, hA, ← hc1, ← hc2] at hchk
  -- the realization for the run's order
  have hc := pd_ctcHypW (realOfW H c1 c2 n a rr.order hL hd hm1 hm2) (m1 := tdxM k1) (a := a)
    (m2 := tdxM k2) (by omega) (by show 0 < n; omega)
  have hX := tdx_xLeafTransfersR3_realOfW c1 c2 n a rr.order hL hd hm1 hm2 hPi1 hPi2 (hkItemsOf H)
    hc.h0 (by omega)
  have hV1 : (realOfW H c1 c2 n a rr.order hL hd hm1 hm2).Vr 1 v.val = c1.φ v := by
    show vrOf H c1 c2 1 v.val = c1.φ v
    simp [vrOf, vtxOf_val]
  have hV2 : (realOfW H c1 c2 n a rr.order hL hd hm1 hm2).Vr 2 w.val = c2.φ w := by
    show vrOf H c1 c2 2 w.val = c2.φ w
    simp [vrOf, vtxOf_val]
  have hRj : ∀ j, j < n → (realOfW H c1 c2 n a rr.order hL hd hm1 hm2).R j = H.ρ.fvert c1.d₀ j := by
    intro j hj
    show rOf H c1 c2 n rr.order j = _
    simp [rOf, hj]
  refine chkTopR_short_soundW (realOfW H c1 c2 n a rr.order hL hd hm1 hm2) hc hX h128 han rr.nc rr.tree
    (ac := true) ?_ hrok hchk
  intro st hG hacc _
  obtain ⟨j, hj, hjv⟩ := acc_soundW (realOfW H c1 c2 n a rr.order hL hd hm1 hm2) hG hacc
    (v := v.val) (w := w.val) v.isLt w.isLt (by rw [hV1, hV2, hvw])
  apply hoff
  have hj' : j < n := hj
  rw [← hV1, hjv, hRj j hj']
  have hm := H.ρ.fvert_mem_faceVerts_ex c1.d₀ j
  rwa [c1.face_d₀] at hm

/-- **R3 for every face length from shortened runs** (`R3PairAt H n k1 k2` unfolded, every `n ≤ 128`). -/
theorem r3_pairAt_allS (H : HK.HKData G) (k1 k2 : ℕ) (runs : List SRun)
    (hok : runs.all (sRunChk k1 k2) = true) (hcov : sCoverAll k1 k2 runs = true)
    (hk : ctcPairData k1 k2 = true) (hB : r3B k1 k2 = ctcC k1 + ctcC k2) :
    ∀ n, n ≤ 128 →
    ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
      c2.T = tdxT2 k2 o → H.ρ.faceLen f = n → tdxM k1 ≤ a → a + tdxM k2 ≤ n →
      c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
      ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f := by
  intro n h128 f c1 c2 o a ho hc1 hc2 hL ha1 ha2 hd hPi1 hPi2 v w hvw
  exact r3_short_run H c1 c2 k1 k2 o n a hc1 hc2 hL h128 ha1 ha2 hd hPi1 hPi2 hk hB runs hok
    (sCoverAll_spec hcov ho (min_le_right _ _) (min_le_right _ _)) v w hvw

/-- **R3 at one face length from shortened and exact runs.** -/
theorem r3_pairAt_mix (H : HK.HKData G) (n k1 k2 : ℕ) (runsS : List SRun) (runsX : List RRun)
    (cls : List (ℕ × ℕ × ℕ)) (hokS : runsS.all (sRunChk k1 k2) = true)
    (hokX : runsX.all (r3RunChk k1 k2 n) = true)
    (hcls : cls.all (fun c => sClassOK k1 k2 c.1 c.2.1 c.2.2 runsS) = true)
    (hcov : r3CoverMix k1 k2 n cls runsX = true) (hk : ctcPairData k1 k2 = true)
    (hB : r3B k1 k2 = ctcC k1 + ctcC k2) (h128 : n ≤ 128) :
    ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
      c2.T = tdxT2 k2 o → H.ρ.faceLen f = n → tdxM k1 ≤ a → a + tdxM k2 ≤ n →
      c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
      ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f := by
  intro f c1 c2 o a ho hc1 hc2 hL ha1 ha2 hd hPi1 hPi2 v w hvw
  have hm2 : 1 ≤ tdxM k2 := by
    simp only [ctcPairData, Bool.and_eq_true, decide_eq_true_eq] at hk
    omega
  rcases r3CoverMix_spec hcov o ho a ha1 ha2 (by omega) with hmem | ⟨rr, hrr, hro, hra⟩
  · have h1 := List.all_eq_true.1 hcls _ hmem
    exact r3_short_run H c1 c2 k1 k2 o n a hc1 hc2 hL h128 ha1 ha2 hd hPi1 hPi2 hk hB runsS hokS h1 v w hvw
  · have hck := List.all_eq_true.1 hokX rr hrr
    unfold r3RunChk at hck
    rw [hro, hra] at hck
    have hm1' : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
    have hm2' : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
    exact chkTopR_sound_pi2 c1 c2 n a rr.order hL hd hm1' hm2' h128 hPi1 hPi2 rr.nc rr.tree
      (by rw [hc1, hc2]; exact hck) v w hvw

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.r3_short_run
#print axioms Erdos64.Planar.HK.S3.Tree.r3_pairAt_allS
#print axioms Erdos64.Planar.HK.S3.Tree.r3_pairAt_mix
