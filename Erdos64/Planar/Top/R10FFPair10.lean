/-
Erdős Problem 64 for cubic planar graphs: `FPair10` from refutation runs at face length 10, and `Exc10` from two
named inputs (agent R10F, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FFPRuns
public import Erdos64.Planar.Top.R10FExc10b

/-!
# `FPair10`: no `S636` with an `S36` or an `S365` on a `10`-face

* `R3KillAt H n k1 k2`: two `Π_f` clusters of the keys `k1`, `k2` at a P-disjoint placement on a face of length `n`
  do not exist (the statement `R3PairAt` with the conclusion `False`).
* `r3KillAt_of_runs`: `R3KillAt` from `RCert` runs with no `acc` leaf (`R3P.oRunChk`, checked with `ac = false`) that
  cover every orientation and every P-disjoint placement (`killCoverAt`), through `chkTopR_false_pi2`.
* `kill_pair`: two members of a path-disjoint family `R ⊆ Π_f` with distinct keys give an instance of
  `R3KillAt` (orientation `tdxOrient (mirOf c) (mirOf c')`, placement `offOf c.d₀ c'`; the glue of
  `routeCompatAt_of_pairs`).
* `fPair10_proved`: `FPair10 H` from the runs of `R10FFPRuns.lean` for `(5, 11)` and `(5, 12)` at `10`.
* `exc10_of''`: `Exc10 H` from `ChfTable10 H` and `MRowAt H 10` only.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No two `Π_f` clusters of the keys `k1`, `k2` at a P-disjoint placement on a face of length `n`. -/
def R3KillAt (H : HK.HKData G) (n k1 k2 : ℕ) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = Tree.tdxT1 k1 o →
    c2.T = Tree.tdxT2 k2 o → H.ρ.faceLen f = n → Tree.tdxM k1 ≤ a → a + Tree.tdxM k2 ≤ n →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f → False

/-- The P-disjoint cover at the length `n`: a run for every orientation and every P-disjoint placement. -/
def killCoverAt (k1 k2 n : ℕ) (runs : List R3P.ORun) : Bool :=
  (List.range 4).all fun o =>
    (List.range (n + 1)).all fun a =>
      !(decide (Tree.tdxM k1 ≤ a) && decide (a + Tree.tdxM k2 ≤ n)) ||
        runs.any fun r => r.o == o && r.K == n && r.a == a

theorem killCoverAt_spec {k1 k2 n : ℕ} {runs : List R3P.ORun} (h : killCoverAt k1 k2 n runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (ha1 : Tree.tdxM k1 ≤ a) (ha2 : a + Tree.tdxM k2 ≤ n) :
    ∃ r ∈ runs, r.o = o ∧ r.K = n ∧ r.a = a := by
  unfold killCoverAt at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 a (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with (h2 | h2) | ⟨r, hr, ⟨hro, hrK⟩, hra⟩
  · omega
  · omega
  · exact ⟨r, hr, hro, hrK, hra⟩

/-- **`R3KillAt` from refutation runs** (as `R3P.r_pairAt_of_runs`, with `chkTopR_false_pi2` for every placement). -/
theorem r3KillAt_of_runs (H : HK.HKData G) (n k1 k2 : ℕ) (runs : List R3P.ORun)
    (hok : runs.all (R3P.oRunChk k1 k2) = true) (hcov : killCoverAt k1 k2 n runs = true) (h128 : n ≤ 128) :
    R3KillAt H n k1 k2 := by
  intro f c1 c2 o a ho hc1 hc2 hL ha1 ha2 hd hPi1 hPi2
  obtain ⟨rr, hrr, hro, hrK, hra⟩ := killCoverAt_spec hcov o ho a ha1 ha2
  have hck := List.all_eq_true.1 hok rr hrr
  unfold R3P.oRunChk at hck
  rw [hro, hrK, hra] at hck
  have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact Tree.tdx_path_le c1
  have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact Tree.tdx_path_le c2
  exact Tree.chkTopR_false_pi2 c1 c2 n a rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc rr.tree
    (by rw [hc1, hc2]; exact hck)

/-- **Two members with distinct keys give an instance of `R3KillAt`** (glue of `routeCompatAt_of_pairs`). -/
theorem kill_pair (H : HK.HKData G) (d₀ : G.Dart) (n : ℕ) (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ R) (c' : Cluster H (H.ρ.face d₀)) (hc' : c' ∈ R)
    (hk : keyOf c ≠ keyOf c') (hK : R3KillAt H n (keyOf c) (keyOf c')) : False := by
  have hne : c ≠ c' := by
    rintro rfl
    exact hk rfl
  obtain ⟨-, hfd⟩ := offOf_spec c.d₀ c.face_d₀ c'
  have hle1 : Tree.tdxM (keyOf c) ≤ offOf c.d₀ c' := by
    rw [← pathLen_keyOf c]
    by_contra hlt
    push_neg at hlt
    have h2' := mrow_two_le_path c'
    exact off_disj c.d₀ c.face_d₀ c c' (hdisj c hc c' hc' hne) (offOf c.d₀ c') (by rw [offOf_self]; omega)
      (by rw [offOf_self]; omega) le_rfl (by omega)
  have hle2 : offOf c.d₀ c' + Tree.tdxM (keyOf c') ≤ n := by
    rw [← pathLen_keyOf c', ← hn]
    exact off_add_le c c' (fun hne' => hdisj c' hc' c hc hne')
  exact hK (H.ρ.face d₀) c c' (Tree.tdxOrient (mirOf c) (mirOf c')) (offOf c.d₀ c') (Tree.tdxOrient_lt _ _)
    (by rw [Tree.tdxT1_orient]; exact mirOf_spec c) (by rw [Tree.tdxT2_orient]; exact mirOf_spec c')
    hn hle1 hle2 hfd.symm (hR c hc) (hR c' hc')

theorem fp511_cov : killCoverAt 5 11 10 fp511Runs = true := by decide +kernel

theorem fp512_cov : killCoverAt 5 12 10 fp512Runs = true := by decide +kernel

/-- No `S636` (key `5`) with an `S36` (key `11`) at a P-disjoint placement on a `10`-face. -/
theorem fp511_kill (H : HK.HKData G) : R3KillAt H 10 5 11 :=
  r3KillAt_of_runs H 10 5 11 fp511Runs fp511Runs_ok fp511_cov (by norm_num)

/-- No `S636` (key `5`) with an `S365` (key `12`) at a P-disjoint placement on a `10`-face. -/
theorem fp512_kill (H : HK.HKData G) : R3KillAt H 10 5 12 :=
  r3KillAt_of_runs H 10 5 12 fp512Runs fp512Runs_ok fp512_cov (by norm_num)

/-- **`FPair10` PROVED** (runs of `R10FFPRuns.lean`). -/
theorem fPair10_proved (H : HK.HKData G) : FPair10 H := by
  intro d₀ hd R hR hdisj c hc h5 c' hc'
  refine ⟨fun h11 => ?_, fun h12 => ?_⟩
  · refine kill_pair H d₀ 10 hd R hR hdisj c hc c' hc' (by rw [h5, h11]; decide) ?_
    rw [h5, h11]
    exact fp511_kill H
  · refine kill_pair H d₀ 10 hd R hR hdisj c hc c' hc' (by rw [h5, h12]; decide) ?_
    rw [h5, h12]
    exact fp512_kill H

/-- **`Exc10` from Table 5.4 at 10 and the M-row at 10.** -/
theorem exc10_of'' (H : HK.HKData G) (hT : ChfTable10 H) (hM : MRowAt H 10) : L72.Exc10 H :=
  exc10_of' H hT hM (fPair10_proved H)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.r3KillAt_of_runs
#print axioms Erdos64.Planar.Top.R10F.kill_pair
#print axioms Erdos64.Planar.Top.R10F.fPair10_proved
#print axioms Erdos64.Planar.Top.R10F.exc10_of''
