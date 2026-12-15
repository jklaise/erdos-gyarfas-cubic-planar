/-
Erdős Problem 64 for cubic planar graphs: the generic bridge from the cluster family of a face to the
rows of the face-size integer programs (agent BRG, 2026-12-01).
-/
module

public import Erdos64.Planar.Top.BrgLP
public import Erdos64.Planar.Top.LgiLarge

/-!
# The bridge from the clusters of a face to the integer program

For a face `f = face d₀` of length `n`, the integer programs of [HK] §5 (and of the CA/BMS audits) bound
the charge of `f` through counts `x X` of the clusters of each type. This file connects them to the
Lean statements.

* **Named inputs at one face length** (all at exactly `faceLen f = n`, so that a statement that is
  false at some other length does not enter): `TdxPairAt` (the pair statement of [HK] 3.4(1), the
  form `TdxPairOK` with `L = n`), `ChainPosAt` (M-2), `VsAt` (M-3), `ChfTableAt` (Table 5.4 per key,
  for a list of keys). Each follows from the shared form at `Lmin ≤ n` / `n0 ≤ n`
  (`tdxPairAt_of_ok`, `chainPosAt_of_cns`, `vsAt_of_cns`, `chfTableAt_of_cns`).
* **The family** (`brg_family`): representatives of `Π_f` (REPS, `cns_exists_reps2`), path-disjoint
  (PAIRS at length `n`: `brg_disjoint_S2`, the copy of `cns_disjoint_S2` at one length; the pairs
  outside the set `S` are discharged by `hU`), covering the direct senders and with at most `1/3`
  off the paths (COVER: M-1 and M-4 are PROVED, `lgi_cnsCoverFace`, `lgi_cnsPathSep`).
* **The key of a cluster** (`keyOf`) and its path length `tdxM (keyOf c)`.
* **The arithmetic core** (`brg_of_book`): a bound `X ≤ 4 - n + ∑ U (v c) + (n - ∑ |P(c)|) κ` and a
  checked certificate (`Cert.ok`, `Top/BrgLP.lean`) for the integer program with objective
  `U X - κ |P(X)|` and target `n - 4 - κ n` give `X ≤ 0`. The variable map `v` is abstract (keys, or
  keys with classes); `κ` is `1/3` for `dir` (BOOK) and `1/3 + e` under R10 (`brg_book_R10`).
* **CAP** (`capRow`, `capRow_holds`): the capacity row (13), `∑ |P(X)| x X ≤ n`.
* **The bridge** (`brg_chStar_le_zero`): BOOK (`chStar_le_clusters`) + T54 (`chf c ≤ u (v c)`) + rows
  + certificate (the capacity row is always the first row) give `chStar ≤ 0` for `dir`.
* **The R10 form** (`brg_book_R10`): the bookkeeping (★) for `dirR` at faces of length at least `25`
  with a weight `w` on the positions (at most `e` off the paths), for `BoundMidR10`.
* `BoundMidLowAt`, `BoundMidR10At`: the named inputs at one length, and `boundMidLow_of_at`,
  `boundMidR10_of_at`: the named inputs from the sizes.
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The named inputs by face length -/

/-- `BoundMidLow` at one face length. -/
def BoundMidLowAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n →
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0

/-- `BoundMidR10` at one face length. -/
def BoundMidR10At (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n →
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0

theorem boundMidLow_of_at (H : HK.HKData G)
    (h : ∀ n, 9 ≤ n → n ≤ 24 → n ≠ 10 → BoundMidLowAt H n) : BoundMidLow H :=
  fun d₀ h9 h24 h10 => h _ h9 h24 h10 d₀ rfl

theorem boundMidR10_of_at (H : HK.HKData G)
    (h : ∀ n, 25 ≤ n → n ≤ 71 → BoundMidR10At H n) : BoundMidR10 H :=
  fun d₀ h25 h71 => h _ h25 h71 d₀ rfl

/-! ### Named inputs at one face length -/

/-- **The pair statement of [HK] 3.4(1) at one face length**: `TdxPairOK` with `L = n` in place of
`Lmin ≤ L`. -/
def TdxPairAt (H : HK.HKData G) (n k1 k2 : ℕ) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = Tree.tdxT1 k1 o →
    c2.T = Tree.tdxT2 k2 o → H.ρ.faceLen f = n → a < n →
    (a < (Tree.tdxT1 k1 o).path.length ∨ n < a + (Tree.tdxT2 k2 o).path.length) →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f → c1.faceSet = c2.faceSet

theorem tdxPairAt_of_ok (H : HK.HKData G) {Lmin n k1 k2 : ℕ} (hP : Tree.TdxPairOK H Lmin k1 k2)
    (h : Lmin ≤ n) : TdxPairAt H n k1 k2 := by
  intro f c1 c2 o a ho h1 h2 hfn ha hr hd hc1 hc2
  exact hP f c1 c2 o n a ho h1 h2 hfn h ha hr hd hc1 hc2

/-- **M-2 at one face length** (chain position, C4.7 with Lemma 1.3). -/
def ChainPosAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c ∈ PiF H (H.ρ.face d₀), ∀ d : G.Dart,
    H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 → H.ρ.face d.symm ∈ c.faceSet →
      ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i

/-- **M-3 at one face length** ([HK] 5.3(2), equation (5)). -/
def VsAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ →
    (∀ c ∈ PiF H (H.ρ.face d₀), d.fst ∉ c.pathVerts) → ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3

/-- **Table 5.4 at one face length**, for the keys of the list `ks`: every cluster of `Π_f` of key
`k ∈ ks` has charge at most `B k`. -/
def ChfTableAt (H : HK.HKData G) (n : ℕ) (ks : List ℕ) (B : ℕ → ℚ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c ∈ PiF H (H.ρ.face d₀),
    ∀ (k : ℕ) (m : Bool), k ∈ ks → c.T = Tree.tdxKeyT k m → chf H c ≤ B k

theorem chainPosAt_of_cns (H : HK.HKData G) {n0 n : ℕ} (h : CnsChainPos H n0) (hn : n0 ≤ n) :
    ChainPosAt H n :=
  fun d₀ hd => h d₀ (by omega)

theorem vsAt_of_cns (H : HK.HKData G) {n0 n : ℕ} (h : CnsVsPiF H n0) (hn : n0 ≤ n) : VsAt H n :=
  fun d₀ hd => h d₀ (by omega)

theorem chfTableAt_of_cns (H : HK.HKData G) {n0 n : ℕ} {B : ℕ → ℚ} (h : CnsChfTable H n0 B)
    (hn : n0 ≤ n) (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 36) : ChfTableAt H n ks B := by
  intro d₀ hd c hc k m hk hT
  exact h d₀ (by omega) c hc k m (hks k hk).1 (hks k hk).2 hT

/-- A table at one length with values below those of another table. -/
theorem chfTableAt_mono (H : HK.HKData G) {n : ℕ} {ks : List ℕ} {B B' : ℕ → ℚ}
    (h : ChfTableAt H n ks B) (hB : ∀ k ∈ ks, B k ≤ B' k) : ChfTableAt H n ks B' := by
  intro d₀ hd c hc k m hk hT
  exact (h d₀ hd c hc k m hk hT).trans (hB k hk)

/-! ### The pair bridge at one face length (copies of `cns_bridge_pair`, `cns_bridge_S`,
`cns_disjoint_S2` with `TdxPairAt`) -/

/-- One pair at one length. -/
theorem brg_bridge_pair (H : HK.HKData G) {n k k' : ℕ} (hP : TdxPairAt H n k k')
    {f : H.ρ.Face} (hL : H.ρ.faceLen f = n) (c c' : Cluster H f) (m m' : Bool)
    (hT : c.T = Tree.tdxKeyT k m) (hT' : c'.T = Tree.tdxKeyT k' m') (hc : c ∈ PiF H f)
    (hc' : c' ∈ PiF H f) (hov : ∃ v, v ∈ c.pathVerts ∧ v ∈ c'.pathVerts) :
    c.faceSet = c'.faceSet := by
  obtain ⟨a, ha, hda, hrange⟩ := Tree.tdx_overlap_range H c c' hov
  have hT1 : c.T = Tree.tdxT1 k (Tree.tdxOrient m m') := by rw [Tree.tdxT1_orient]; exact hT
  have hT2 : c'.T = Tree.tdxT2 k' (Tree.tdxOrient m m') := by rw [Tree.tdxT2_orient]; exact hT'
  rw [hT1, hT2, hL] at hrange
  rw [hL] at ha
  exact hP f c c' (Tree.tdxOrient m m') a (Tree.tdxOrient_lt m m') hT1 hT2 hL ha hrange hda hc hc'

/-- The S-bridge at one length. -/
theorem brg_bridge_S (H : HK.HKData G) (n : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c c' : Cluster H f) (hc : c ∈ PiF H f) (hc' : c' ∈ PiF H f) (x : V)
    (hx : x ∈ c.pathVerts) (hx' : x ∈ c'.pathVerts) (k k' : ℕ) (m m' : Bool)
    (hT : c.T = Tree.tdxKeyT k m) (hT' : c'.T = Tree.tdxKeyT k' m')
    (hk : Tree.cnsSort k k' ∈ S) : c.faceSet = c'.faceSet := by
  by_cases h : k ≤ k'
  · have hp : TdxPairAt H n k k' := by
      have h1 := hS _ hk
      rw [Tree.cnsSort_of_le h] at h1
      exact h1
    exact brg_bridge_pair H hp hL c c' m m' hT hT' hc hc' ⟨x, hx, hx'⟩
  · have hp : TdxPairAt H n k' k := by
      have h1 := hS _ hk
      rw [Tree.cnsSort_of_not_le h] at h1
      exact h1
    exact (brg_bridge_pair H hp hL c' c m' m hT' hT hc' hc ⟨x, hx', hx⟩).symm

/-- **PAIRS at one length**: the representatives of face sets and paths have disjoint paths, given
the pair statements of `S` at length `n`, the uncovered-pair hypothesis and path separation. -/
theorem brg_disjoint_S2 (H : HK.HKData G) (n : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c')
    (hsep : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts)
    (hU : Tree.CnsUncovAbsent S R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
  classical
  intro c hc c' hc' hne x hx hx'
  obtain ⟨k, hk1, hk36, m, hT⟩ := Tree.tdx_type_cases c.T c.mem
  obtain ⟨k', hk1', hk36', m', hT'⟩ := Tree.tdx_type_cases c'.T c'.mem
  by_cases hk : Tree.cnsSort k k' ∈ S
  · have hfs := brg_bridge_S H n S hS hL c c' (hR c hc) (hR c' hc') x hx hx' k k' m m' hT hT' hk
    apply hne
    apply hinj c hc c' hc' hfs
    ext y
    simp only [List.mem_toFinset]
    exact ⟨hsep c hc c' hc' hfs ⟨x, hx, hx'⟩ y, hsep c' hc' c hc hfs.symm ⟨x, hx', hx⟩ y⟩
  · exact hU c hc c' hc' hne ⟨x, hx, hx'⟩ k k' m m' hk1 hk36 hk1' hk36' hT hT' hk

/-! ### Cover and `1/3` at one face length (copies of `cns_cover_reps`, `cns_vs_reps`) -/

/-- **5.3(1) for the representatives**, from M-1 (PROVED) and M-2 at length `n`. -/
theorem brg_cover_reps (H : HK.HKData G) (n : ℕ) (hCP : ChainPosAt H n) (d₀ : G.Dart)
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n) (R : Finset (Cluster H (H.ρ.face d₀)))
    (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hcov : ∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
      c'.pathVerts.toFinset = c.pathVerts.toFinset) :
    ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i := by
  intro d hd hdir
  obtain ⟨c, hc, hg⟩ := lgi_cnsCoverFace H n d₀ (le_of_eq hn.symm) d hd hdir
  obtain ⟨c', hc', hfs, -⟩ := hcov c hc
  have hg' : H.ρ.face d.symm ∈ c'.faceSet := by rw [hfs]; exact hg
  obtain ⟨i, hi, hdi⟩ := hCP d₀ hn c' (hR c' hc') d hd hdir hg'
  exact ⟨c', hc', i, hi, hdi⟩

/-- **5.3(5) for the representatives**, from M-3 at length `n`. -/
theorem brg_vs_reps (H : HK.HKData G) (n : ℕ) (hV : VsAt H n) (d₀ : G.Dart)
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n) (R : Finset (Cluster H (H.ρ.face d₀)))
    (hcov : ∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
      c'.pathVerts.toFinset = c.pathVerts.toFinset) :
    ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3 := by
  intro d hd hnot
  apply hV d₀ hn d hd
  intro c hc hx
  obtain ⟨c', hc', -, hpv⟩ := hcov c hc
  have h1 : d.fst ∈ c.pathVerts.toFinset := List.mem_toFinset.2 hx
  rw [← hpv] at h1
  exact hnot c' hc' (List.mem_toFinset.1 h1)

/-- **The family of a face of length `n`**: representatives of `Π_f` (REPS), path-disjoint (PAIRS at
length `n`; the pairs outside `S` are discharged by `hU`), covering the direct senders, and with at
most `1/3` on every vertex off the paths (COVER at length `n`). -/
theorem brg_family (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (hCP : ChainPosAt H n) (hV : VsAt H n)
    (S : Set (ℕ × ℕ)) (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) (d₀ : G.Dart)
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (hU : ∀ R : Finset (Cluster H (H.ρ.face d₀)), (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
      Tree.CnsUncovAbsent S R) :
    ∃ R : Finset (Cluster H (H.ρ.face d₀)), (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) := by
  obtain ⟨R, hR, hcov, hinj⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  refine ⟨R, hR, ?_, brg_cover_reps H n hCP d₀ hn R hR hcov, brg_vs_reps H n hV d₀ hn R hcov⟩
  exact brg_disjoint_S2 H n S hS hn R hR hinj
    (cns_sep_of_pathSep H n (lgi_cnsPathSep H n h4) d₀ (le_of_eq hn.symm) R hR) (hU R hR)

/-! ### The key of a cluster -/

/-- The key of a cluster: a key `k` (`1 ≤ k ≤ 36`) with `c.T = tdxKeyT k m` for some `m`. -/
noncomputable def keyOf {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  Classical.choose (Tree.tdx_type_cases c.T c.mem)

theorem keyOf_spec {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    1 ≤ keyOf c ∧ keyOf c ≤ 36 ∧ ∃ m : Bool, c.T = Tree.tdxKeyT (keyOf c) m :=
  Classical.choose_spec (Tree.tdx_type_cases c.T c.mem)

theorem pathLen_keyOf {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    c.T.path.length = Tree.tdxM (keyOf c) := by
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  rw [hm]
  exact Tree.tdxKeyT_len (keyOf c) m

/-! ### The arithmetic core and the capacity row -/

/-- **The arithmetic core of the bridge.** A bound `X ≤ 4 - n + ∑ U (v c) + (n - ∑ |P(c)|) κ` (the
bookkeeping (★) of [HK] 5.3, with a per-cluster bound `U` and the amount `κ` per vertex off the
paths), the path lengths `pv`, and a checked certificate for the integer program with objective
`U X - κ pv X` and target `n - 4 - κ n` give `X ≤ 0`. -/
theorem brg_of_book {ι : Type*} (R : Finset ι) (v : ι → ℕ) (pv : ℕ → ℕ) (U : ℕ → ℚ) (κ : ℚ)
    (n : ℕ) (X : ℚ)
    (hbook : X ≤ 4 - (n : ℚ) + ∑ c ∈ R, U (v c) + ((n : ℚ) - ∑ c ∈ R, (pv (v c) : ℚ)) * κ)
    (vars : List ℕ) (hv : ∀ c ∈ R, v c ∈ vars) (rows : List Row)
    (hrows : ∀ r ∈ rows, r.Holds R v) (C : Cert)
    (hC : C.ok vars (fun j => U j - κ * (pv j : ℚ)) ((n : ℚ) - 4 - κ * (n : ℚ)) rows = true) :
    X ≤ 0 := by
  have hlp : ∑ c ∈ R, (U (v c) - κ * (pv (v c) : ℚ)) ≤ (n : ℚ) - 4 - κ * (n : ℚ) :=
    Cert.sound R v vars _ _ hv C rows hC hrows
  have hs : ∑ c ∈ R, (U (v c) - κ * (pv (v c) : ℚ)) =
      ∑ c ∈ R, U (v c) - κ * ∑ c ∈ R, (pv (v c) : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hs] at hlp
  have hk : ((n : ℚ) - ∑ c ∈ R, (pv (v c) : ℚ)) * κ =
      κ * (n : ℚ) - κ * ∑ c ∈ R, (pv (v c) : ℚ) := by ring
  rw [hk] at hbook
  linarith

/-- The capacity row (13) of [HK]: `∑ |P(X)| x X ≤ n`, with the path lengths `pv`. -/
def capRow (pv : ℕ → ℕ) (n : ℕ) : Row := ⟨fun j => (pv j : ℚ), (n : ℚ)⟩

/-- **CAP**: the capacity row holds on a path-disjoint family (`blockV_sum_length_le`). -/
theorem capRow_holds (H : HK.HKData G) (d₀ : G.Dart) (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (v : Cluster H (H.ρ.face d₀) → ℕ) (pv : ℕ → ℕ)
    (hpv : ∀ c ∈ R, c.T.path.length = pv (v c)) :
    (capRow pv (H.ρ.faceLen (H.ρ.face d₀))).Holds R v := by
  have h := blockV_sum_length_le H d₀ hn R hdisj
  have heq : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, (pv (v c) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  show ∑ c ∈ R, (pv (v c) : ℚ) ≤ (H.ρ.faceLen (H.ρ.face d₀) : ℚ)
  rw [← heq]
  exact h

/-! ### The bridge (the faces of `BoundMidLow`) -/

/-- **The bridge.** Let `f = face d₀` have length `n ≥ 9`, and let `R` be a family with the three
inputs of BOOK (`hdisj`, `hcover`, `hvs`). Let `v` give every member of `R` an IP variable with path
length `pv (v c)` and Table 5.4 bound `u (v c)`, let `vars` contain the variables that occur (the
T-list removes the others), and let `rows` hold on `R`. If the certificate `C` checks for the rows
`capRow pv n :: rows`, the objective `u X - |P(X)|/3` and the target `n - 4 - n/3`, then the face
ends with charge at most `0`. -/
theorem brg_chStar_le_zero (H : HK.HKData G) (d₀ : G.Dart) (n : ℕ)
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n) (h9 : 9 ≤ n)
    (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)
    (v : Cluster H (H.ρ.face d₀) → ℕ) (pv : ℕ → ℕ) (hpv : ∀ c ∈ R, c.T.path.length = pv (v c))
    (u : ℕ → ℚ) (hu : ∀ c ∈ R, chf H c ≤ u (v c))
    (vars : List ℕ) (hv : ∀ c ∈ R, v c ∈ vars)
    (rows : List Row) (hrows : ∀ r ∈ rows, r.Holds R v)
    (C : Cert) (hC : C.ok vars (fun j => u j - 1 / 3 * (pv j : ℚ))
      ((n : ℚ) - 4 - 1 / 3 * (n : ℚ)) (capRow pv n :: rows) = true) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have h9' : 9 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hbook := chStar_le_clusters H d₀ h9' R hdisj hcover hvs
  have hP : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, (pv (v c) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u (v c) := Finset.sum_le_sum hu
  have hcap := capRow_holds H d₀ h9' R hdisj v pv hpv
  rw [hn] at hcap hbook
  refine brg_of_book R v pv u (1 / 3) n _ ?_ vars hv (capRow pv n :: rows) ?_ C hC
  · rw [← hP]
    linarith
  · intro r hr
    rcases List.mem_cons.1 hr with h | h
    · rw [h]
      exact hcap
    · exact hrows r h

/-! ### The bookkeeping under R10 (the faces of `BoundMidR10`) -/

/-- Weights on the positions `range n` with at most `e` on every position outside the blocks: the
bound by the block sums (the form of `weight_split_le` with `e` in place of `11/18`). -/
theorem brg_weight_split {ι : Type*} (R : Finset ι) (n : ℕ) (w : ℕ → ℚ) (e : ℚ)
    (Bv : ι → Finset ℕ) (hBv : ∀ i ∈ R, Bv i ⊆ range n)
    (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (Bv i) (Bv j))
    (hw : ∀ v ∈ range n, (∀ i ∈ R, v ∉ Bv i) → w v ≤ e) :
    ∑ j ∈ range n, w j ≤
      ∑ i ∈ R, ∑ v ∈ Bv i, w v + ((n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ)) * e := by
  have hpd : (R : Set ι).PairwiseDisjoint Bv := fun i hi j hj hij => hdisj i hi j hj hij
  have hUn : R.biUnion Bv ⊆ range n := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact hBv i hi hvi
  have hUcard : (R.biUnion Bv).card = ∑ i ∈ R, (Bv i).card := card_biUnion hpd
  have hUle : (R.biUnion Bv).card ≤ n := by
    simpa using card_le_card hUn
  have hcompl : (((range n \ R.biUnion Bv).card : ℕ) : ℚ) =
      (n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ) := by
    rw [card_sdiff_of_subset hUn, card_range, Nat.cast_sub hUle, hUcard, Nat.cast_sum]
  have hsplit : ∑ j ∈ range n, w j =
      ∑ j ∈ range n \ R.biUnion Bv, w j + ∑ j ∈ R.biUnion Bv, w j :=
    (sum_sdiff (f := w) hUn).symm
  have hUsum : ∑ j ∈ R.biUnion Bv, w j = ∑ i ∈ R, ∑ v ∈ Bv i, w v :=
    sum_biUnion hpd
  have hcomp : ∑ j ∈ range n \ R.biUnion Bv, w j ≤
      ((n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ)) * e := by
    have h1 : ∑ j ∈ range n \ R.biUnion Bv, w j ≤ ∑ j ∈ range n \ R.biUnion Bv, e := by
      apply sum_le_sum
      intro v hv
      rw [mem_sdiff] at hv
      exact hw v hv.1 (fun i hi hvi => hv.2 (mem_biUnion.2 ⟨i, hi, hvi⟩))
    rw [sum_const, nsmul_eq_mul, hcompl] at h1
    linarith
  rw [hsplit, hUsum]
  linarith

/-- **The bookkeeping (★) under R10** for a face of length at least `25`: with a weight `w` on the
positions that covers the R10 receipts (`hin`) and is at most `e` off the cluster paths (`hw`),
`chStar` with `dirR` is at most `4 - n + ∑ (chf c + w on P(c)) + (n - ∑ |P(c)|) (1/3 + e)`. With
`brg_of_book` (`κ = 1/3 + e`, `U` = a per-variable bound on `chf c + w on P(c)`) this gives the faces
of `BoundMidR10`. -/
theorem brg_book_R10 (H : HK.HKData G) (d₀ : G.Dart) (hn : 25 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)
    (w : ℕ → ℚ) (e : ℚ)
    (hin : ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm ≤
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), w j)
    (hw : ∀ v ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
      (∀ c ∈ R, v ∉ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))) →
        w v ≤ e) :
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤
      4 - (H.ρ.faceLen (H.ρ.face d₀) : ℚ) + ∑ c ∈ R, (chf H c +
        ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), w v) +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R, (c.T.path.length : ℚ)) * (1 / 3 + e) := by
  have h9 : 9 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hn0 : 0 < H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h1 := chStar_le_clusters H d₀ h9 R hdisj hcover hvs
  have hlen : ∀ c ∈ R, c.T.path.length ≤ H.ρ.faceLen (H.ρ.face d₀) := fun c _ =>
    (path_length_le_nine c.T c.mem).trans h9
  have hsplit : ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), w j ≤
      ∑ c ∈ R, ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), w v +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R,
          ((blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))).card : ℚ)) * e :=
    brg_weight_split R (H.ρ.faceLen (H.ρ.face d₀)) w e
      (fun c => blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)))
      (fun c _ => blockV_subset_range hn0) (blockV_disjoint H d₀ R hdisj) hw
  have hcard : ∑ c ∈ R,
      ((blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))).card : ℚ) =
      ∑ c ∈ R, (c.T.path.length : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [card_blockV (hlen c hc)])
  rw [hcard] at hsplit
  have hexp : ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R, (c.T.path.length : ℚ)) * (1 / 3 + e) =
      ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R, (c.T.path.length : ℚ)) / 3 +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R, (c.T.path.length : ℚ)) * e := by ring
  rw [Finset.sum_add_distrib, hexp]
  rw [chStar_dirR_large H d₀ hn]
  linarith

end Erdos64.Planar.Top.Brg

end

#print axioms Erdos64.Planar.Top.Brg.boundMidLow_of_at
#print axioms Erdos64.Planar.Top.Brg.boundMidR10_of_at
#print axioms Erdos64.Planar.Top.Brg.tdxPairAt_of_ok
#print axioms Erdos64.Planar.Top.Brg.chainPosAt_of_cns
#print axioms Erdos64.Planar.Top.Brg.vsAt_of_cns
#print axioms Erdos64.Planar.Top.Brg.chfTableAt_of_cns
#print axioms Erdos64.Planar.Top.Brg.chfTableAt_mono
#print axioms Erdos64.Planar.Top.Brg.brg_bridge_pair
#print axioms Erdos64.Planar.Top.Brg.brg_bridge_S
#print axioms Erdos64.Planar.Top.Brg.brg_disjoint_S2
#print axioms Erdos64.Planar.Top.Brg.brg_cover_reps
#print axioms Erdos64.Planar.Top.Brg.brg_vs_reps
#print axioms Erdos64.Planar.Top.Brg.brg_family
#print axioms Erdos64.Planar.Top.Brg.keyOf_spec
#print axioms Erdos64.Planar.Top.Brg.pathLen_keyOf
#print axioms Erdos64.Planar.Top.Brg.brg_of_book
#print axioms Erdos64.Planar.Top.Brg.capRow_holds
#print axioms Erdos64.Planar.Top.Brg.brg_chStar_le_zero
#print axioms Erdos64.Planar.Top.Brg.brg_weight_split
#print axioms Erdos64.Planar.Top.Brg.brg_book_R10
