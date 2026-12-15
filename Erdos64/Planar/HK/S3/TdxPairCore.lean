/-
Erdős Problem 64 for cubic planar graphs: the generic core of a pair of the table of [HK] 3.4(1) on the W path
(Track TDX).
-/
module

public import Erdos64.Planar.HK.S3.TdxRigid
public import Erdos64.Planar.HK.S3.TdxWUsedER
public import Erdos64.Planar.HK.S3.Run612Defs
public import Erdos64.Planar.HK.S3.HKItemsInst

/-!
# The generic core of a pair

`tdx_pairOK_of_runs` proves the per-pair statement `TdxPairOK H Lmin k1 k2` (`TdxBridge.lean`) for every `Lmin`, from
three Boolean facts that a pair file checks by `decide +kernel`:

* `runs.all (tdxRunChk k1 k2) = true`: every run passes its certificate check and the side condition `xOK`;
* `tdxCoverG k1 k2 runs = true`: every orientation `o < 4`, every length `m1, m2 ≤ K ≤ m1 + m2 + 1` and every
  overlapping placement `a' < K` has a run, except the rigidity classes (same key, `o ∈ {0, 3}`, `a' = 0`);
* `tdxPairData k1 k2 = true`: both types (plain and mirrored) have row coverage, and both paths have at least two
  vertices.

The proof: the rigidity classes give `c1 = c2` (`tdx_diag_same`). For `L ≤ m1 + m2 + 1` the run at `K = L` applies
through the shortening with every position used. For larger `L` the used positions form one block `usedER L e r`
(no-contact lemma), and the shortened length is `K = e + 3 + r ≤ m1 + m2 + 1`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The path length of key `k`. -/
def tdxM (k : ℕ) : ℕ := (tdxKeyT k false).path.length

theorem tdxKeyT_len (k : ℕ) (m : Bool) : (tdxKeyT k m).path.length = tdxM k := by
  cases m <;> simp [tdxKeyT, tdxM, ClusterType.mirror]

theorem tdxT1_len (k o : ℕ) : (tdxT1 k o).path.length = tdxM k := tdxKeyT_len k _

theorem tdxT2_len (k o : ℕ) : (tdxT2 k o).path.length = tdxM k := tdxKeyT_len k _

/-- The check of one run of the ordered key pair `(k1, k2)`: the certificate and the side condition `xOK`. -/
def tdxRunChk (k1 k2 : ℕ) (r : Run612) : Bool :=
  chkTopX (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) r.K r.a r.order) r.tree && xOK r.tree

/-- The list has a run with the orientation `o`, the length `K` and the placement `a`. -/
def tdxHasRun (runs : List Run612) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a

/-- The rigidity classes: same key, the same oriented type (`o = 0` or `o = 3`), placement `0`. -/
def tdxRigClass (k1 k2 o a : ℕ) : Bool := k1 == k2 && (o == 0 || o == 3) && a == 0

/-- The cover check of a run list. -/
def tdxCoverG (k1 k2 : ℕ) (runs : List Run612) : Bool :=
  (List.range 4).all fun o =>
    (List.range (tdxM k1 + tdxM k2 + 2)).all fun K =>
      decide (K < tdxM k1) || decide (K < tdxM k2) ||
        (List.range K).all fun a' =>
          (decide (tdxM k1 ≤ a') && decide (a' + tdxM k2 ≤ K)) || tdxRigClass k1 k2 o a' ||
            tdxHasRun runs o K a'

/-- The type facts of a pair: row coverage of both types in both orientations, paths of length at least two. -/
def tdxPairData (k1 k2 : ℕ) : Bool :=
  tdxRowCovT (tdxKeyT k1 false) && tdxRowCovT (tdxKeyT k1 true) && tdxRowCovT (tdxKeyT k2 false) &&
    tdxRowCovT (tdxKeyT k2 true) && decide (2 ≤ tdxM k1) && decide (2 ≤ tdxM k2)

theorem tdxHasRun_spec {runs : List Run612} {o K a : ℕ} (h : tdxHasRun runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  unfold tdxHasRun at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1, hp.1.2, hp.2⟩

theorem tdxCoverG_spec {k1 k2 : ℕ} {runs : List Run612} (h : tdxCoverG k1 k2 runs = true)
    (o : ℕ) (ho : o < 4) (K : ℕ) (hK1a : tdxM k1 ≤ K) (hK1b : tdxM k2 ≤ K) (hK2 : K ≤ tdxM k1 + tdxM k2 + 1)
    (a : ℕ) (haK : a < K) (hov : a < tdxM k1 ∨ K < a + tdxM k2)
    (hnr : tdxRigClass k1 k2 o a = false) : ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  apply tdxHasRun_spec
  unfold tdxCoverG at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 K (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (h2 | h2) | h2
  · omega
  · omega
  · have h3 := List.all_eq_true.1 h2 a (List.mem_range.2 haK)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 with (⟨h3a, h3b⟩ | h3) | h3
    · omega
    · rw [hnr] at h3
      exact absurd h3 (by decide)
    · exact h3

theorem tdxRowCov_key {k : ℕ} (h : (tdxRowCovT (tdxKeyT k false) && tdxRowCovT (tdxKeyT k true)) = true)
    (m : Bool) : tdxRowCovT (tdxKeyT k m) = true := by
  simp only [Bool.and_eq_true] at h
  cases m
  · exact h.1
  · exact h.2

/-- **The W core for one run**: a used set whose shortened pair is the pair of a passing run gives `False`. -/
theorem tdx_pairW_core {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (used : ℕ → Bool) (hL : H.ρ.faceLen f = L) (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (order : List (ℕ × ℕ)) (tree : XCert)
    (hrun : chkTopX (pairOf c1.T c2.T (sig used L) (sig used a) order) tree = true)
    (hx : xOK tree = true) (h0 : used 0 = true)
    (hctc : ∀ (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L),
      CtcHypW (realOfW H c1 c2 L a order hL hd hm1 hm2) used) : False := by
  have hm1 : c1.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ L := by rw [← hL]; exact tdx_path_le c2
  have hX := tdx_xLeafTransfersR_realOfW c1 c2 L a order hL hd hm1 hm2 hPi1 hPi2
    (hkItemsOf H) (used := used) h0 (by omega)
  apply chkTopX_short_soundRW (realOfW H c1 c2 L a order hL hd hm1 hm2) (hctc hm1 hm2) hX
    (show a < L from haL) tree hx
  show chkTopX (pairOf c1.T c2.T (sig used L) (sig used a) order) tree = true
  exact hrun

/-- The contact hypotheses for one block `usedER L e r`, from the no-contact lemma. -/
theorem tdx_pairW_ctcER {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a e r : ℕ)
    (hL : H.ρ.faceLen f = L) (h4 : 4 ≤ L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hrc1 : tdxRowCovT c1.T = true) (hrc2 : tdxRowCovT c2.T = true)
    (hpos1 : ∀ i, i < c1.T.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < c2.T.path.length → usedER L e r ((a + i) % L) = true)
    (order : List (ℕ × ℕ)) (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) :
    CtcHypW (realOfW H c1 c2 L a order hL hd hm1 hm2) (usedER L e r) := by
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
    have hpath := tdx_noContact_pairW (realOfW H c1 c2 L a order hL hd hm1 hm2) h4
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
      have hil : i < c1.T.path.length := by simpa using hi
      have hji : j = i := hRinj j i hj' (by omega) (hvj.symm.trans hr)
      rw [hji]
      exact hpos1 i hil
    · obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hvp
      have hi' : i < (pairOf c1.T c2.T L a order).path2.length := by simpa [pairOf] using hi
      have hr := (realOfW H c1 c2 L a order hL hd hm1 hm2).hpath2 i hi'
      have hgi : (pairOf c1.T c2.T L a order).path2.getD i 0 = v := by
        show (c2.T.path.map Fin.val).getD i 0 = v
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simpa using hvi
      rw [hgi] at hr
      have hil : i < c2.T.path.length := by simpa using hi
      have hmod : (a + i) % L < L := Nat.mod_lt _ (by omega)
      have hji : j = (a + i) % L := hRinj j _ hj' hmod (hvj.symm.trans hr)
      rw [hji]
      exact hpos2 i hil
  exact tdx_ctcHyp_ERW (realOfW H c1 c2 L a order hL hd hm1 hm2) (by show 0 < L; omega) hnc

/-- The case of one block: the used set `usedER L e r` and the run of its shortened class give `False`. -/
theorem tdx_pairW_block (H : HK.HKData G) (k1 k2 : ℕ) (runs : List Run612)
    (hok : runs.all (tdxRunChk k1 k2) = true) (hcov : tdxCoverG k1 k2 runs = true)
    {f : H.ρ.Face} (c1 c2 : Cluster H f) (o L a e r a' : ℕ) (ho : o < 4)
    (hc1 : c1.T = tdxT1 k1 o) (hc2 : c2.T = tdxT2 k2 o) (hL : H.ρ.faceLen f = L) (h4 : 4 ≤ L)
    (haL : a < L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f)
    (hrc1 : tdxRowCovT c1.T = true) (hrc2 : tdxRowCovT c2.T = true)
    (hgap : e + 3 + r ≤ L) (hK1a : tdxM k1 ≤ e + 3 + r) (hK1b : tdxM k2 ≤ e + 3 + r)
    (hK2 : e + 3 + r ≤ tdxM k1 + tdxM k2 + 1) (hsa : sig (usedER L e r) a = a')
    (ha'K : a' < e + 3 + r) (hov' : a' < tdxM k1 ∨ e + 3 + r < a' + tdxM k2)
    (hnr : tdxRigClass k1 k2 o a' = false)
    (hpos1 : ∀ i, i < c1.T.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < c2.T.path.length → usedER L e r ((a + i) % L) = true) : False := by
  obtain ⟨rr, hrr, hro, hrK, hra⟩ := tdxCoverG_spec hcov o ho (e + 3 + r) hK1a hK1b hK2 a' ha'K hov' hnr
  have hck := List.all_eq_true.1 hok rr hrr
  unfold tdxRunChk at hck
  rw [Bool.and_eq_true] at hck
  have hsL : sig (usedER L e r) L = e + 3 + r := (tdx_sig_usedER hgap).2.2
  refine tdx_pairW_core c1 c2 L a (usedER L e r) hL haL hd hPi1 hPi2 rr.order rr.tree ?_ hck.2
    (usedER_le (Nat.zero_le e)) ?_
  · rw [hsL, hsa, hc1, hc2, ← hro, ← hrK, ← hra]
    exact hck.1
  · intro hm1 hm2
    exact tdx_pairW_ctcER c1 c2 L a e r hL h4 hd hrc1 hrc2 hpos1 hpos2 rr.order hm1 hm2

/-- **The generic core.** The per-pair statement from a run list, its cover and the type facts. -/
theorem tdx_pairOK_of_runs (H : HK.HKData G) (Lmin k1 k2 : ℕ) (runs : List Run612)
    (hok : runs.all (tdxRunChk k1 k2) = true) (hcov : tdxCoverG k1 k2 runs = true)
    (hdat : tdxPairData k1 k2 = true) : TdxPairOK H Lmin k1 k2 := by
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
    by_cases hsmall : L ≤ tdxM k1 + tdxM k2 + 1
    · -- every position used: the run at `K = L`
      obtain ⟨rr, hrr, hro, hrK, hra⟩ :=
        tdxCoverG_spec hcov o ho L hm1L hm2L hsmall a haL hov hnr
      have hck := List.all_eq_true.1 hok rr hrr
      unfold tdxRunChk at hck
      rw [Bool.and_eq_true] at hck
      have hsig : ∀ x, sig (fun _ => true) x = x := fun x => sig_id_of_used x (fun _ _ => rfl)
      refine tdx_pairW_core c1 c2 L a (fun _ => true) hL haL hd hPi1 hPi2 rr.order rr.tree ?_ hck.2
        rfl ?_
      · rw [hsig, hsig, hc1, hc2, ← hro, ← hrK, ← hra]
        exact hck.1
      · intro hm1 hm2
        exact
          { h0 := rfl
            hUL := rfl
            hL := (show 0 < L by omega)
            ctc := fun _ _ _ _ _ => rfl }
    · -- one block of used positions
      push_neg at hsmall
      by_cases h1 : a < tdxM k1
      · -- the second path starts on the first: e = max (m1 - 1) (a + m2 - 1), r = 0
        have hblock : ∀ e, tdxM k1 - 1 ≤ e → a + tdxM k2 - 1 ≤ e → e + 3 ≤ tdxM k1 + tdxM k2 + 1 →
            False := by
          intro e he1 he2 he3
          have hgap : e + 3 + 0 ≤ L := by omega
          exact tdx_pairW_block H k1 k2 runs hok hcov c1 c2 o L a e 0 a ho hc1 hc2 hL (by omega) haL
            hd hPi1 hPi2 hrc1 hrc2 hgap (by omega) (by omega) (by omega)
            ((tdx_sig_usedER hgap).1 a (by omega)) (by omega) (Or.inl h1) hnr
            (fun i hi => usedER_le (by omega))
            (fun i hi => by
              rw [Nat.mod_eq_of_lt (by omega)]
              exact usedER_le (by omega))
        by_cases hm : tdxM k1 ≤ a + tdxM k2
        · exact hblock (a + tdxM k2 - 1) (by omega) le_rfl (by omega)
        · exact hblock (tdxM k1 - 1) le_rfl (by omega) (by omega)
      · -- the second path wraps around to the start: r = L - a, e = max (m1 - 1) (m2 - 1 - r)
        have h2 : L < a + tdxM k2 := by omega
        have hblock : ∀ e, tdxM k1 - 1 ≤ e → tdxM k2 - 1 - (L - a) ≤ e →
            e + 3 + (L - a) ≤ tdxM k1 + tdxM k2 + 1 → False := by
          intro e he1 he2 he3
          have hgap : e + 3 + (L - a) ≤ L := by omega
          have hsa : sig (usedER L e (L - a)) a = e + 3 := by
            have := (tdx_sig_usedER hgap).2.1
            rw [show L - (L - a) = a by omega] at this
            exact this
          have hnr' : tdxRigClass k1 k2 o (e + 3) = false := by
            simp [tdxRigClass]
          exact tdx_pairW_block H k1 k2 runs hok hcov c1 c2 o L a e (L - a) (e + 3) ho hc1 hc2 hL
            (by omega) haL hd hPi1 hPi2 hrc1 hrc2 hgap (by omega) (by omega) he3 hsa (by omega)
            (Or.inr (by omega))
            hnr' (fun i hi => usedER_le (by omega))
            (fun i hi => by
              by_cases hai : a + i < L
              · rw [Nat.mod_eq_of_lt hai]
                exact usedER_ge (by omega)
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                exact usedER_le (by omega))
        by_cases hm : tdxM k1 ≤ tdxM k2 - (L - a)
        · exact hblock (tdxM k2 - 1 - (L - a)) (by omega) le_rfl (by omega)
        · exact hblock (tdxM k1 - 1) le_rfl (by omega) (by omega)

#print axioms tdx_pairOK_of_runs

end Erdos64.Planar.HK.S3.Tree
