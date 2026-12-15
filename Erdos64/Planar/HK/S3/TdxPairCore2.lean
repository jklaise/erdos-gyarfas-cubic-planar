/-
Erdős Problem 64 for cubic planar graphs: the hybrid generic core of a pair (Track TDX).
-/
module

public import Erdos64.Planar.HK.S3.TdxPairCore

/-!
# The hybrid core

`tdx_pairOK_of_runs2` proves `TdxPairOK H Lmin k1 k2` for every `Lmin` from one run list and four Boolean facts:

* `runs.all (tdxRunChkD k1 k2) = true`: every run passes its certificate check (any `XCert` leaf kind);
* `tdxCoverD k1 k2 runs = true`, the direct cover: every overlapping class at every length
  `3, m1, m2 ≤ K ≤ m1 + m2 + 1` has a run, except the rigidity classes;
* `tdxCoverS k1 k2 runs = true`, the shortened cover: every class that a face of length `L > m1 + m2 + 1` shortens
  to has a run that also passes `xOK`;
* `tdxPairData k1 k2 = true`, and `m1 + m2 + 1 ≤ 128`.

Faces of length `L ≤ m1 + m2 + 1` use the run at `K = L` through the original realization (`chkTopX_sound_pi2`,
all leaf kinds, `L ≤ 128`). Longer faces use the W path with one block of used positions. Only the runs of the
shortened classes need the restricted leaf kinds of `xOK`.

The shortened class of a placement `a < m1` is `(tdxE1 m1 m2 a + 3, a)`. The shortened class of a placement
`a = L - r` with `1 ≤ r < m2` is `(tdxE2 m1 m2 r + 3 + r, tdxE2 m1 m2 r + 3)`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The certificate check of one run (any leaf kind). -/
def tdxRunChkD (k1 k2 : ℕ) (r : Run612) : Bool :=
  chkTopX (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) r.K r.a r.order) r.tree

/-- The list has a run with the orientation `o`, the length `K`, the placement `a`, and `xOK`. -/
def tdxHasRunS (runs : List Run612) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a && xOK r.tree

/-- The end `e` of the used block for a placement `a < m1`. -/
def tdxE1 (m1 m2 a : ℕ) : ℕ := if m1 ≤ a + m2 then a + m2 - 1 else m1 - 1

/-- The end `e` of the used block for a placement `L - r`. -/
def tdxE2 (m1 m2 r : ℕ) : ℕ := if m1 ≤ m2 - r then m2 - 1 - r else m1 - 1

/-- The direct cover. -/
def tdxCoverD (k1 k2 : ℕ) (runs : List Run612) : Bool :=
  (List.range 4).all fun o =>
    (List.range (tdxM k1 + tdxM k2 + 2)).all fun K =>
      decide (K < 3) || decide (K < tdxM k1) || decide (K < tdxM k2) ||
        (List.range K).all fun a' =>
          (decide (tdxM k1 ≤ a') && decide (a' + tdxM k2 ≤ K)) || tdxRigClass k1 k2 o a' ||
            tdxHasRun runs o K a'

/-- The shortened cover. -/
def tdxCoverS (k1 k2 : ℕ) (runs : List Run612) : Bool :=
  (List.range 4).all fun o =>
    ((List.range (tdxM k1)).all fun a =>
      tdxRigClass k1 k2 o a || tdxHasRunS runs o (tdxE1 (tdxM k1) (tdxM k2) a + 3) a) &&
    ((List.range (tdxM k2)).all fun r =>
      decide (r = 0) ||
        tdxHasRunS runs o (tdxE2 (tdxM k1) (tdxM k2) r + 3 + r) (tdxE2 (tdxM k1) (tdxM k2) r + 3))

theorem tdxHasRunS_spec {runs : List Run612} {o K a : ℕ} (h : tdxHasRunS runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a ∧ xOK r.tree = true := by
  unfold tdxHasRunS at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

theorem tdxE1_spec (m1 m2 a : ℕ) :
    m1 - 1 ≤ tdxE1 m1 m2 a ∧ a + m2 - 1 ≤ tdxE1 m1 m2 a ∧
      (a < m1 → 1 ≤ m2 → tdxE1 m1 m2 a + 3 ≤ m1 + m2 + 1) := by
  unfold tdxE1
  split_ifs with h
  · exact ⟨by omega, by omega, fun _ _ => by omega⟩
  · exact ⟨by omega, by omega, fun _ _ => by omega⟩

theorem tdxE2_spec (m1 m2 r : ℕ) :
    m1 - 1 ≤ tdxE2 m1 m2 r ∧ m2 - 1 - r ≤ tdxE2 m1 m2 r ∧
      (1 ≤ m1 → r < m2 → tdxE2 m1 m2 r + 3 + r ≤ m1 + m2 + 1) := by
  unfold tdxE2
  split_ifs with h
  · exact ⟨by omega, by omega, fun _ _ => by omega⟩
  · exact ⟨by omega, by omega, fun _ _ => by omega⟩

theorem tdxCoverD_spec {k1 k2 : ℕ} {runs : List Run612} (h : tdxCoverD k1 k2 runs = true)
    (o : ℕ) (ho : o < 4) (K : ℕ) (h3 : 3 ≤ K) (hK1a : tdxM k1 ≤ K) (hK1b : tdxM k2 ≤ K)
    (hK2 : K ≤ tdxM k1 + tdxM k2 + 1) (a : ℕ) (haK : a < K) (hov : a < tdxM k1 ∨ K < a + tdxM k2)
    (hnr : tdxRigClass k1 k2 o a = false) : ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  apply tdxHasRun_spec
  unfold tdxCoverD at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 K (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((h2 | h2) | h2) | h2
  · omega
  · omega
  · omega
  · have h3' := List.all_eq_true.1 h2 a (List.mem_range.2 haK)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3'
    rcases h3' with (⟨h3a, h3b⟩ | h3') | h3'
    · omega
    · rw [hnr] at h3'
      exact absurd h3' (by decide)
    · exact h3'

theorem tdxCoverS_spec1 {k1 k2 : ℕ} {runs : List Run612} (h : tdxCoverS k1 k2 runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (ha : a < tdxM k1) (hnr : tdxRigClass k1 k2 o a = false) :
    tdxHasRunS runs o (tdxE1 (tdxM k1) (tdxM k2) a + 3) a = true := by
  unfold tdxCoverS at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1 a (List.mem_range.2 ha)
  rw [hnr, Bool.false_or] at h2
  exact h2

theorem tdxCoverS_spec2 {k1 k2 : ℕ} {runs : List Run612} (h : tdxCoverS k1 k2 runs = true)
    (o : ℕ) (ho : o < 4) (r : ℕ) (hr0 : 1 ≤ r) (hr : r < tdxM k2) :
    tdxHasRunS runs o (tdxE2 (tdxM k1) (tdxM k2) r + 3 + r) (tdxE2 (tdxM k1) (tdxM k2) r + 3) =
      true := by
  unfold tdxCoverS at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 r (List.mem_range.2 hr)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | h2
  · omega
  · exact h2

/-- The case of one block with a given run. -/
theorem tdx_pairW_block2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (k1 k2 o L a e r : ℕ)
    (rr : Run612) (hc1 : c1.T = tdxT1 k1 o) (hc2 : c2.T = tdxT2 k2 o) (hL : H.ρ.faceLen f = L)
    (h4 : 4 ≤ L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hPi1 : c1 ∈ PiF H f)
    (hPi2 : c2 ∈ PiF H f) (hrc1 : tdxRowCovT c1.T = true) (hrc2 : tdxRowCovT c2.T = true)
    (hgap : e + 3 + r ≤ L) (hro : rr.o = o) (hrK : rr.K = e + 3 + r)
    (hra : sig (usedER L e r) a = rr.a)
    (hck : chkTopX (pairOf (tdxT1 k1 rr.o) (tdxT2 k2 rr.o) rr.K rr.a rr.order) rr.tree = true)
    (hx : xOK rr.tree = true)
    (hpos1 : ∀ i, i < c1.T.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < c2.T.path.length → usedER L e r ((a + i) % L) = true) : False := by
  have hsL : sig (usedER L e r) L = e + 3 + r := (tdx_sig_usedER hgap).2.2
  refine tdx_pairW_core c1 c2 L a (usedER L e r) hL haL hd hPi1 hPi2 rr.order rr.tree ?_ hx
    (usedER_le (Nat.zero_le e)) ?_
  · rw [hsL, hra, hc1, hc2, ← hro, ← hrK]
    exact hck
  · intro hm1 hm2
    exact tdx_pairW_ctcER c1 c2 L a e r hL h4 hd hrc1 hrc2 hpos1 hpos2 rr.order hm1 hm2

/-- **The hybrid generic core.** -/
theorem tdx_pairOK_of_runs2 (H : HK.HKData G) (Lmin k1 k2 : ℕ) (runs : List Run612)
    (hok : runs.all (tdxRunChkD k1 k2) = true) (hcovD : tdxCoverD k1 k2 runs = true)
    (hcovS : tdxCoverS k1 k2 runs = true) (hdat : tdxPairData k1 k2 = true)
    (h128 : tdxM k1 + tdxM k2 + 1 ≤ 128) : TdxPairOK H Lmin k1 k2 := by
  intro f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov hd hPi1 hPi2
  by_cases hrig : tdxRigClass k1 k2 o a = true
  · simp only [tdxRigClass, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrig
    obtain ⟨⟨hkk, ho03⟩, ha0⟩ := hrig
    subst hkk
    subst ha0
    have hT : c1.T = c2.T := by rw [hc1, hc2]; exact tdx_diag_T _ o ho03
    rw [tdx_diag_same c1 c2 hT hd]
  · exfalso
    have hnr : tdxRigClass k1 k2 o a = false := by simpa using hrig
    simp only [tdxPairData, Bool.and_eq_true, decide_eq_true_eq] at hdat
    obtain ⟨⟨⟨⟨⟨hr1, hr1m⟩, hr2⟩, hr2m⟩, hm1two⟩, hm2two⟩ := hdat
    have hrc1 : tdxRowCovT c1.T = true := by
      rw [hc1]
      exact tdxRowCov_key (by simp [hr1, hr1m]) _
    have hrc2 : tdxRowCovT c2.T = true := by
      rw [hc2]
      exact tdxRowCov_key (by simp [hr2, hr2m]) _
    rw [tdxT1_len, tdxT2_len] at hov
    have hl1 : c1.T.path.length = tdxM k1 := by rw [hc1, tdxT1_len]
    have hl2 : c2.T.path.length = tdxM k2 := by rw [hc2, tdxT2_len]
    have hm1L : tdxM k1 ≤ L := by rw [← hl1, ← hL]; exact tdx_path_le c1
    have hm2L : tdxM k2 ≤ L := by rw [← hl2, ← hL]; exact tdx_path_le c2
    have h3L : 3 ≤ L := by rw [← hL]; exact H.three_le_faceLen f
    by_cases hsmall : L ≤ tdxM k1 + tdxM k2 + 1
    · -- the direct case through the original realization
      obtain ⟨rr, hrr, hro, hrK, hra⟩ :=
        tdxCoverD_spec hcovD o ho L h3L hm1L hm2L hsmall a haL hov hnr
      have hck := List.all_eq_true.1 hok rr hrr
      unfold tdxRunChkD at hck
      rw [hro, hrK, hra] at hck
      have hm1 : c1.T.path.length ≤ L := by omega
      have hm2 : c2.T.path.length ≤ L := by omega
      exact chkTopX_sound_pi2 c1 c2 L a rr.order hL hd hm1 hm2 (by omega) hPi1 hPi2 (hkItemsOf H)
        rr.tree (by rw [hc1, hc2]; exact hck)
    · push_neg at hsmall
      by_cases h1 : a < tdxM k1
      · -- the second path starts on the first
        obtain ⟨he1, he2, he3⟩ := tdxE1_spec (tdxM k1) (tdxM k2) a
        have he3' := he3 h1 (by omega)
        obtain ⟨rr, hrr, hro, hrK, hra, hx⟩ := tdxHasRunS_spec (tdxCoverS_spec1 hcovS o ho a h1 hnr)
        have hck := List.all_eq_true.1 hok rr hrr
        unfold tdxRunChkD at hck
        have hgap : tdxE1 (tdxM k1) (tdxM k2) a + 3 + 0 ≤ L := by omega
        exact tdx_pairW_block2 c1 c2 k1 k2 o L a (tdxE1 (tdxM k1) (tdxM k2) a) 0 rr hc1 hc2 hL
          (by omega) haL hd hPi1 hPi2 hrc1 hrc2 hgap hro hrK
          (by rw [hra]; exact (tdx_sig_usedER hgap).1 a (by omega)) hck hx
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            rw [Nat.mod_eq_of_lt (by omega)]
            exact usedER_le (by omega))
      · -- the second path wraps around to the start: r = L - a
        have h2 : L < a + tdxM k2 := by omega
        obtain ⟨he1, he2, he3⟩ := tdxE2_spec (tdxM k1) (tdxM k2) (L - a)
        have he3' := he3 (by omega) (by omega)
        obtain ⟨rr, hrr, hro, hrK, hra, hx⟩ :=
          tdxHasRunS_spec (tdxCoverS_spec2 hcovS o ho (L - a) (by omega) (by omega))
        have hck := List.all_eq_true.1 hok rr hrr
        unfold tdxRunChkD at hck
        have hgap : tdxE2 (tdxM k1) (tdxM k2) (L - a) + 3 + (L - a) ≤ L := by omega
        have hsa : sig (usedER L (tdxE2 (tdxM k1) (tdxM k2) (L - a)) (L - a)) a =
            tdxE2 (tdxM k1) (tdxM k2) (L - a) + 3 := by
          have := (tdx_sig_usedER hgap).2.1
          rw [show L - (L - a) = a by omega] at this
          exact this
        exact tdx_pairW_block2 c1 c2 k1 k2 o L a (tdxE2 (tdxM k1) (tdxM k2) (L - a)) (L - a) rr hc1 hc2
          hL (by omega) haL hd hPi1 hPi2 hrc1 hrc2 hgap hro hrK (by rw [hsa, hra]) hck hx
          (fun i hi => usedER_le (by omega))
          (fun i hi => by
            by_cases hai : a + i < L
            · rw [Nat.mod_eq_of_lt hai]
              exact usedER_ge (by omega)
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              exact usedER_le (by omega))

#print axioms tdx_pairOK_of_runs2

end Erdos64.Planar.HK.S3.Tree
