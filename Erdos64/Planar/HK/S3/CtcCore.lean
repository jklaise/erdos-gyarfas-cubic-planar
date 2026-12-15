/-
Erdős Problem 64 for cubic planar graphs: the generic core for pairs with contact types (Track CTC).
-/
module

public import Erdos64.Planar.HK.S3.CtcUsed
public import Erdos64.Planar.HK.S3.TdxMirror

/-!
# The generic core with contact types

`ctc_pairOK_of_runs` proves `TdxPairOK H Lmin k1 k2` for every `Lmin` from Boolean facts checked by `decide +kernel`:

* `runs.all (ctcRunChk k1 k2)`: every run passes its `CCert` check (no-contact list and tree);
* `ctcCoverD k1 k2 Dmax runs`: a run for every orientation, every length `3, m1, m2 ≤ K ≤ Dmax` and every
  overlapping placement, except the exempt classes (`ctcRigClass`);
* `ctcCoverS k1 k2 Dmax runs`: for every orientation and every shortened class (`a < m1`, or the wrap `r`), a widening
  `δ` and, for every `t ≤ 4 c` (`c = ctcC k1 + ctcC k2`, the number of contact faces), a run with `cOK` at the
  shortened length `E + δ + 3 + r + t`;
* `ctcPairData k1 k2`: keys in `1 … 36`, paths of length at least two.

For `L ≤ Dmax` the run at `K = L` is checked on the original realization (`chkTopC_sound_pi2`). For `L > Dmax` the used
set is the contact used set `ctcUsedV (vrOf H c1 c2) … L e r` (`CtcUsed.lean`): its shortened length is
`E + δ + 3 + r + t` with `t ≤ 4 c`, and the shortened placement is `a` or `K - r`.

The exempt classes are the same key at placement `0` with the same oriented type (rigidity) or the mirrored type of
a mirror-symmetric key (`ctcMirOK`: the row keys of `tdxMirTable` and the contact keys 22, 25, 26, 36).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The mirror data of the symmetric contact keys (format of `tdxMirTable`). -/
def ctcMirTable : List (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) := [
  (22, [2, 1, 0, 3, 9, 8, 7, 6, 5, 4, 11, 10], [2, 1, 0, 3, 9, 8, 7, 6, 5, 4, 11, 10], [1, 0, 2, 3],
    [2, 2, 1, 4], [1, 0, 2, 3]),
  (25, [2, 1, 0, 3, 9, 8, 7, 6, 5, 4, 11, 10, 15, 14, 13, 12, 18, 19, 16, 17],
    [2, 1, 0, 3, 9, 8, 7, 6, 5, 4, 11, 10, 15, 14, 13, 12, 18, 19, 16, 17], [1, 0, 2, 3, 5, 4],
    [2, 2, 1, 2, 4, 4], [1, 0, 2, 3, 5, 4]),
  (26, [3, 2, 1, 0, 9, 12, 11, 10, 8, 4, 7, 6, 5, 17, 16, 15, 14, 13],
    [3, 2, 1, 0, 9, 12, 11, 10, 8, 4, 7, 6, 5, 17, 16, 15, 14, 13], [2, 1, 0, 4, 3], [2, 0, 2, 2, 2],
    [2, 1, 0, 4, 3]),
  (36, [2, 1, 0, 3, 9, 8, 7, 6, 5, 4, 14, 13, 12, 11, 10], [2, 1, 0, 3, 9, 8, 7, 6, 5, 4, 14, 13, 12, 11, 10],
    [1, 0, 2, 3], [2, 2, 1, 2], [1, 0, 2, 3])]

/-- The mirror data of the contact key `k` passes the check. -/
def ctcMirOKc (k : ℕ) : Bool :=
  match ctcMirTable.lookup k with
  | some (sg, sgi, pi, s, pii) => decide (1 ≤ k ∧ k ≤ 36) && tdxMirChk (tdxKeyT k false) sg sgi pi s pii
  | none => false

/-- Key `k` has mirror data (row keys of `tdxMirTable` or contact keys of `ctcMirTable`). -/
def ctcMirOK (k : ℕ) : Bool := tdxMirOK k || ctcMirOKc k

theorem ctc_mir_table_ok : (ctcMirTable.map Prod.fst).all (fun k => ctcMirOKc k) = true := by decide +kernel

/-- **Mirror rigidity by key** (row and contact keys). -/
theorem ctc_mirror_key {H : HK.HKData G} {f : H.ρ.Face} (k : ℕ) (hk : ctcMirOK k = true)
    (c1 c2 : Cluster H f) (h1 : c1.T = tdxKeyT k false) (h2 : c2.T = tdxKeyT k true)
    (hd : c1.d₀ = c2.d₀) : c1.faceSet = c2.faceSet := by
  unfold ctcMirOK at hk
  rw [Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact tdx_mirror_key k hk c1 c2 h1 h2 hd
  · unfold ctcMirOKc at hk
    rcases hl : ctcMirTable.lookup k with _ | ⟨sg, sgi, pi, s, pii⟩
    · rw [hl] at hk
      exact absurd hk (by simp)
    · rw [hl] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hk1, hk36⟩, hchk⟩ := hk
      exact tdx_mirror_same (tdxKeyT k false) (tdx_keyT_mem hk1 hk36) sg sgi pi s pii hchk c1 c2 h1
        (h2.trans rfl) hd

/-- The exempt classes. -/
def ctcRigClass (k1 k2 o a : ℕ) : Bool :=
  k1 == k2 && a == 0 && (o == 0 || o == 3 || ((o == 1 || o == 2) && ctcMirOK k1))

/-- The list has a run with the orientation `o`, the length `K` and the placement `a`. -/
def ctcHasRun (runs : List CRun) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a

theorem ctcHasRun_spec {runs : List CRun} {o K a : ℕ} (h : ctcHasRun runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  unfold ctcHasRun at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1, hp.1.2, hp.2⟩

/-- The list has a run with the orientation `o`, the length `K`, the placement `a`, and `cOK`. -/
def ctcHasRunS (runs : List CRun) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a && cOK r.tree

theorem ctcHasRunS_spec {runs : List CRun} {o K a : ℕ} (h : ctcHasRunS runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a ∧ cOK r.tree = true := by
  unfold ctcHasRunS at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

/-- The direct cover up to `Dmax`. -/
def ctcCoverD (k1 k2 Dmax : ℕ) (runs : List CRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range (Dmax + 1)).all fun K =>
      decide (K < 3) || decide (K < tdxM k1) || decide (K < tdxM k2) ||
        (List.range K).all fun a' =>
          (decide (tdxM k1 ≤ a') && decide (a' + tdxM k2 ≤ K)) || ctcRigClass k1 k2 o a' ||
            ctcHasRun runs o K a'

theorem ctcCoverD_spec {k1 k2 Dmax : ℕ} {runs : List CRun} (h : ctcCoverD k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (K : ℕ) (h3 : 3 ≤ K) (hK1a : tdxM k1 ≤ K) (hK1b : tdxM k2 ≤ K)
    (hK2 : K ≤ Dmax) (a : ℕ) (haK : a < K) (hov : a < tdxM k1 ∨ K < a + tdxM k2)
    (hnr : ctcRigClass k1 k2 o a = false) : ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  apply ctcHasRun_spec
  unfold ctcCoverD at h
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

/-- The shortened cover: for every class a widening `δ`, and for every `t ≤ 4 c` a run with `cOK`. -/
def ctcCoverS (k1 k2 Dmax : ℕ) (runs : List CRun) : Bool :=
  (List.range 4).all fun o =>
    ((List.range (tdxM k1)).all fun a =>
      ctcRigClass k1 k2 o a ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          (List.range (4 * (ctcC k1 + ctcC k2) + 1)).all fun t =>
            ctcHasRunS runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3 + t) a) &&
    ((List.range (tdxM k2)).all fun r =>
      decide (r = 0) ||
        (List.range (Dmax - (tdxM k1 + tdxM k2))).any fun δ =>
          (List.range (4 * (ctcC k1 + ctcC k2) + 1)).all fun t =>
            ctcHasRunS runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r + t)
              (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + t))

theorem ctcCoverS_spec1 {k1 k2 Dmax : ℕ} {runs : List CRun} (h : ctcCoverS k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (ha : a < tdxM k1) (hnr : ctcRigClass k1 k2 o a = false) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧ ∀ t, t ≤ 4 * (ctcC k1 + ctcC k2) →
      ctcHasRunS runs o (tdxE1 (tdxM k1) (tdxM k2) a + δ + 3 + t) a = true := by
  unfold ctcCoverS at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1 a (List.mem_range.2 ha)
  rw [hnr, Bool.false_or, List.any_eq_true] at h2
  obtain ⟨δ, hδ, hrun⟩ := h2
  exact ⟨δ, List.mem_range.1 hδ, fun t ht => List.all_eq_true.1 hrun t (List.mem_range.2 (by omega))⟩

theorem ctcCoverS_spec2 {k1 k2 Dmax : ℕ} {runs : List CRun} (h : ctcCoverS k1 k2 Dmax runs = true)
    (o : ℕ) (ho : o < 4) (r : ℕ) (hr0 : 1 ≤ r) (hr : r < tdxM k2) :
    ∃ δ, δ < Dmax - (tdxM k1 + tdxM k2) ∧ ∀ t, t ≤ 4 * (ctcC k1 + ctcC k2) →
      ctcHasRunS runs o (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + r + t)
        (tdxE2 (tdxM k1) (tdxM k2) r + δ + 3 + t) = true := by
  unfold ctcCoverS at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 r (List.mem_range.2 hr)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h2
  rcases h2 with h2 | ⟨δ, hδ, hrun⟩
  · omega
  · exact ⟨δ, hδ, fun t ht => List.all_eq_true.1 hrun t (List.mem_range.2 (by omega))⟩

/-- The key facts of a pair: keys in `1 … 36`, paths of length at least two. -/
def ctcPairData (k1 k2 : ℕ) : Bool :=
  decide (1 ≤ k1) && decide (k1 ≤ 36) && decide (1 ≤ k2) && decide (k2 ≤ 36) && decide (2 ≤ tdxM k1) &&
    decide (2 ≤ tdxM k2)

/-- The W core for one run with a `CCert` tree. -/
theorem ctc_pairW_core {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (used : ℕ → Bool) (hL : H.ρ.faceLen f = L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (order : List (ℕ × ℕ))
    (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (tree : CCert)
    (hrun : chkTopC (pairOf c1.T c2.T (sig used L) (sig used a) order) nc tree = true)
    (hx : cOK tree = true) (h0 : used 0 = true)
    (hctc : ∀ (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L),
      CtcHypW (realOfW H c1 c2 L a order hL hd hm1 hm2) used) : False := by
  have hm1 : c1.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c2
  have hX := tdx_xLeafTransfersR3_realOfW c1 c2 L a order hL hd hm1 hm2 hPi1 hPi2
    (hkItemsOf H) (used := used) h0 (by omega)
  apply chkTopC_short_soundW (realOfW H c1 c2 L a order hL hd hm1 hm2) (hctc hm1 hm2) hX
    (show a < L from haL) nc tree hx
  show chkTopC (pairOf c1.T c2.T (sig used L) (sig used a) order) nc tree = true
  exact hrun

/-- The shortened case for one block `usedER L e r` with the contact used set: a run of each length
`e + 3 + r + t` (`t ≤ 4 c`) at the shortened placement gives `False`. -/
theorem ctc_pairW_block {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (k1 k2 o L a e r : ℕ)
    (runs : List CRun) (hok : runs.all (ctcRunChk k1 k2) = true)
    (hc1 : c1.T = tdxT1 k1 o) (hc2 : c2.T = tdxT2 k2 o) (hk1 : 1 ≤ k1) (hk1' : k1 ≤ 36)
    (hk2 : 1 ≤ k2) (hk2' : k2 ≤ 36) (hL : H.ρ.faceLen f = L) (h4 : 4 ≤ L) (haL : a < L)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f)
    (hgap : e + 3 + r ≤ L)
    (hpos1 : ∀ i, i < c1.T.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < c2.T.path.length → usedER L e r ((a + i) % L) = true) (ap : ℕ → ℕ)
    (hsa : ∀ t, sig (ctcUsedV (vrOf H c1 c2) c1.T.n c2.T.n L e r) L = e + 3 + r + t →
      sig (ctcUsedV (vrOf H c1 c2) c1.T.n c2.T.n L e r) a = ap t)
    (hruns : ∀ t, t ≤ 4 * (ctcC k1 + ctcC k2) → ctcHasRunS runs o (e + 3 + r + t) (ap t) = true) :
    False := by
  have hm1 : c1.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c2
  have hcov1 : ctcCovT c1.T (ctcTF k1) = true := by
    rw [hc1]
    exact ctc_cov_key hk1 hk1' _
  have hcov2 : ctcCovT c2.T (ctcTF k2) = true := by
    rw [hc2]
    exact ctc_cov_key hk2 hk2' _
  have hsE : sig (usedER L e r) L = e + 3 + r := (tdx_sig_usedER hgap).2.2
  have hlow := ctc_sig_lower (vrOf H c1 c2) c1.T.n c2.T.n L e r L
  have hup0 := ctc_sig_upper (realOfW H c1 c2 L a [] hL hd hm1 hm2) h4 hcov1 hcov2 hpos1 hpos2
  have hup : sig (ctcUsedV (vrOf H c1 c2) c1.T.n c2.T.n L e r) L ≤
      sig (usedER L e r) L + 4 * ((ctcTF k1).length + (ctcTF k2).length) := hup0
  have hC : (ctcTF k1).length + (ctcTF k2).length = ctcC k1 + ctcC k2 := rfl
  rw [hC] at hup
  obtain ⟨t, ht⟩ : ∃ t, sig (ctcUsedV (vrOf H c1 c2) c1.T.n c2.T.n L e r) L = e + 3 + r + t :=
    ⟨sig (ctcUsedV (vrOf H c1 c2) c1.T.n c2.T.n L e r) L - (e + 3 + r), by omega⟩
  have htc : t ≤ 4 * (ctcC k1 + ctcC k2) := by omega
  obtain ⟨rr, hrr, hro, hrK, hra, hx⟩ := ctcHasRunS_spec (hruns t htc)
  have hck := List.all_eq_true.1 hok rr hrr
  unfold ctcRunChk at hck
  have hsa' := hsa t ht
  refine ctc_pairW_core c1 c2 L a (ctcUsedV (vrOf H c1 c2) c1.T.n c2.T.n L e r) hL haL hd hPi1 hPi2
    rr.order rr.nc rr.tree ?_ hx (ctcUsedV_of_ER (usedER_le (Nat.zero_le e))) ?_
  · rw [ht, hsa', hc1, hc2, ← hro, ← hrK, ← hra]
    exact hck
  · intro hm1' hm2'
    exact ctc_ctcHypW (realOfW H c1 c2 L a rr.order hL hd hm1' hm2') (show 0 < L by omega)

/-- **The generic core for pairs with contact types.** -/
theorem ctc_pairOK_of_runs (H : HK.HKData G) (Lmin k1 k2 Dmax : ℕ) (runs : List CRun)
    (hok : runs.all (ctcRunChk k1 k2) = true) (hcovD : ctcCoverD k1 k2 Dmax runs = true)
    (hcovS : ctcCoverS k1 k2 Dmax runs = true) (hdat : ctcPairData k1 k2 = true)
    (hDm : tdxM k1 + tdxM k2 + 1 ≤ Dmax) (h128 : Dmax ≤ 128) : TdxPairOK H Lmin k1 k2 := by
  intro f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov hd hPi1 hPi2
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
        obtain ⟨δ, hδ, hrunS⟩ := ctcCoverS_spec1 hcovS o ho a h1 hnr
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
        obtain ⟨δ, hδ, hrunS⟩ := ctcCoverS_spec2 hcovS o ho (L - a) (by omega) (by omega)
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

#print axioms ctc_pairOK_of_runs

end Erdos64.Planar.HK.S3.Tree
