/-
Erdős Problem 64 for cubic planar graphs: the inputs of [HK] Lemma 5.5 (faces of length at least
72) from named inputs that match the existing work (agent CNS).
-/
module

public import Erdos64.Planar.Top.R10Assembly
public import Erdos64.Planar.HK.S3.CnsReps2
public import Erdos64.Planar.HK.S3.TdxPairCore

/-!
# The consumer plan for faces of length at least 72

`LargeInputs` (`Top/Assembly.lean`) and `LargeInputsSplit` (`Top/R10Assembly.lean`) ask, for every
face of length at least `72`, for one family `R` of clusters with four properties. This file builds
`R` from representatives of `Π_f`, one cluster for each pair (face set, path vertex set)
(`cns_exists_reps2`), and derives the four properties from named inputs. Every open item is a named
`Prop`. The named inputs on `Π_f` take a lower bound `n0` for the face length, so that the same
`Prop`s serve the faces of length `9` to `71` (`BoundMid`); here `n0 = 72`.

* `CnsCoverFace` ([HK] 5.3(1)): a face that sends a direct amount to `f` is a face of a cluster of
  `Π_f`.
* `CnsChainPos` (C4.7 with Lemma 1.3): in a cluster of `Π_f`, such a face has its `f`-edge as an
  inner edge of the path.
* `CnsVsPiF` ([HK] 5.3(2), contrapositive): a vertex of `f` on no path of `Π_f` sends at most `1/3`.
* `CnsPathSep`: two clusters of `Π_f` with the same face set and a common path vertex have the same
  path vertices. (Equal face sets do not give equal paths in general: key 25.)
* `CnsChfPiF` (Table 5.4) and `CnsI72PiF` (input I-72 of the R10D report): per-cluster bounds; their
  per-type forms are `CnsChfTable` and `CnsI72Table` with the arithmetic check `CnsTableOK`.

Pairs: route A takes `CnsUnprovedOK H 72` (all 264 unproved sorted key pairs). Route B takes
`CnsUnprovedOK27 H 72` (without `(27, 27)`) and the replacement `CnsRepl27` of the M27 report: the
family is `(R0 \ D) ∪ A`, where `D` removes one member of each overlapping pair of key-27
representatives and `A` holds the replacement clusters (for M27, `{T3R'}`, which is not in `Π_f`).

Results: `cns_largeInputs_A`, `cns_largeInputsSplit_A`, `cns_largeInputsR_A`, `cns_largeInputsSplit_B`,
`cns_largeInputsR_B`, and `cns_cubic_planar_A`, `cns_cubic_planar_B`: the statement of `cubic_planar`
from the named inputs of `FaceInputsRS` with `LargeInputsSplit` replaced by route A or route B.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Named inputs on `Π_f` (faces of length at least `n0`) -/

/-- **Named input M-1** ([HK] 5.3(1), face form). A face across a dart of `f` that sends a direct
amount to `f` lies in the face set of a cluster of `Π_f`. -/
def CnsCoverFace (H : HK.HKData G) (n0 : ℕ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ →
    dir H d.symm ≠ 0 → ∃ c ∈ PiF H (H.ρ.face d₀), H.ρ.face d.symm ∈ c.faceSet

/-- **Named input M-2** (C4.7 and Lemma 1.3, chain position). In every cluster of `Π_f`, a face of the
cluster that sends a direct amount across the dart `d` of `f` has `d` as an inner dart of the path. -/
def CnsChainPos (H : HK.HKData G) (n0 : ℕ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀), ∀ d : G.Dart,
    H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 → H.ρ.face d.symm ∈ c.faceSet →
      ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i

/-- **Named input M-3** ([HK] 5.3(2), contrapositive, equation (5)). A vertex of `f` on no path of a
cluster of `Π_f` sends at most `1/3`, counting the link it forwards. -/
def CnsVsPiF (H : HK.HKData G) (n0 : ℕ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ →
    (∀ c ∈ PiF H (H.ρ.face d₀), d.fst ∉ c.pathVerts) → ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3

/-- **Named input M-4** (path separation). Two clusters of `Π_f` with the same face set and a common
path vertex have the same path vertices. -/
def CnsPathSep (H : HK.HKData G) (n0 : ℕ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀),
    ∀ c' ∈ PiF H (H.ρ.face d₀), c.faceSet = c'.faceSet →
      (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts

/-- **Named input C-1** (Table 5.4: at most `17/18` per path vertex). -/
def CnsChfPiF (H : HK.HKData G) (n0 : ℕ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀),
    chf H c ≤ 17 / 18 * (c.T.path.length : ℚ)

/-- The per-cluster bound I-72 of `LargeInputsSplit` (even split of the R10 receipts). -/
def CnsI72 (H : HK.HKData G) (d₀ : G.Dart) (c : Cluster H (H.ρ.face d₀)) : Prop :=
  chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
    r10Split H d₀ v ≤ 17 / 18 * (c.T.path.length : ℚ)

/-- **Named input C-2** (I-72 for every cluster of `Π_f`). -/
def CnsI72PiF (H : HK.HKData G) (n0 : ℕ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀), CnsI72 H d₀ c

/-! ### Per-type forms of C-1 and C-2 -/

/-- A table of per-key bounds is within `17/18` per path vertex (an arithmetic check). -/
def CnsTableOK (B : ℕ → ℚ) : Prop := ∀ k, 1 ≤ k → k ≤ 36 → B k ≤ 17 / 18 * (Tree.tdxM k : ℚ)

/-- Table 5.4 per type: every cluster of `Π_f` of key `k` has charge at most `B k`. -/
def CnsChfTable (H : HK.HKData G) (n0 : ℕ) (B : ℕ → ℚ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀),
    ∀ (k : ℕ) (m : Bool), 1 ≤ k → k ≤ 36 → c.T = Tree.tdxKeyT k m → chf H c ≤ B k

/-- I-72 per type: every cluster of `Π_f` of key `k` has charge plus even-split weights at most
`B k`. -/
def CnsI72Table (H : HK.HKData G) (n0 : ℕ) (B : ℕ → ℚ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀),
    ∀ (k : ℕ) (m : Bool), 1 ≤ k → k ≤ 36 → c.T = Tree.tdxKeyT k m →
      chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
        r10Split H d₀ v ≤ B k

theorem cns_chfPiF_of_table (H : HK.HKData G) (n0 : ℕ) (B : ℕ → ℚ) (hB : CnsChfTable H n0 B)
    (hOK : CnsTableOK B) : CnsChfPiF H n0 := by
  intro d₀ hn c hc
  obtain ⟨k, hk1, hk36, m, hT⟩ := Tree.tdx_type_cases c.T c.mem
  have h1 := hB d₀ hn c hc k m hk1 hk36 hT
  have h2 := hOK k hk1 hk36
  have hlen : c.T.path.length = Tree.tdxM k := by rw [hT]; exact Tree.tdxKeyT_len k m
  have hlenQ : (c.T.path.length : ℚ) = (Tree.tdxM k : ℚ) := by rw [hlen]
  rw [hlenQ]
  exact h1.trans h2

theorem cns_i72PiF_of_table (H : HK.HKData G) (n0 : ℕ) (B : ℕ → ℚ) (hB : CnsI72Table H n0 B)
    (hOK : CnsTableOK B) : CnsI72PiF H n0 := by
  intro d₀ hn c hc
  obtain ⟨k, hk1, hk36, m, hT⟩ := Tree.tdx_type_cases c.T c.mem
  have h1 := hB d₀ hn c hc k m hk1 hk36 hT
  have h2 := hOK k hk1 hk36
  have hlen : c.T.path.length = Tree.tdxM k := by rw [hT]; exact Tree.tdxKeyT_len k m
  have hlenQ : (c.T.path.length : ℚ) = (Tree.tdxM k : ℚ) := by rw [hlen]
  show chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
    r10Split H d₀ v ≤ 17 / 18 * (c.T.path.length : ℚ)
  rw [hlenQ]
  exact h1.trans h2

/-- The even-split weights are nonnegative. -/
theorem cns_r10Split_nonneg (H : HK.HKData G) (d₀ : G.Dart) (p : ℕ) : 0 ≤ r10Split H d₀ p := by
  unfold r10Split
  have h1 := r10_nonneg H (H.ρ.fdart d₀ p).symm
  have h2 := r10_nonneg H (H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1 + p)).symm
  linarith

/-- I-72 gives the Table 5.4 bound `17/18` of `LargeInputs`. -/
theorem cns_chf_le_of_I72 (H : HK.HKData G) (d₀ : G.Dart) (c : Cluster H (H.ρ.face d₀))
    (h : CnsI72 H d₀ c) : chf H c ≤ 17 / 18 * (c.T.path.length : ℚ) := by
  have hs : 0 ≤ ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
      r10Split H d₀ v := Finset.sum_nonneg (fun v _ => cns_r10Split_nonneg H d₀ v)
  have h' : chf H c + ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
      r10Split H d₀ v ≤ 17 / 18 * (c.T.path.length : ℚ) := h
  linarith

/-! ### Cover and `1/3` for representatives of face sets and paths -/

/-- **5.3(1) for representatives** (PROVED from M-1 and M-2). -/
theorem cns_cover_reps (H : HK.HKData G) (n0 : ℕ) (hCF : CnsCoverFace H n0)
    (hCP : CnsChainPos H n0) (d₀ : G.Dart) (hn : n0 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hcov : ∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
      c'.pathVerts.toFinset = c.pathVerts.toFinset) :
    ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i := by
  intro d hd hdir
  obtain ⟨c, hc, hg⟩ := hCF d₀ hn d hd hdir
  obtain ⟨c', hc', hfs, -⟩ := hcov c hc
  have hg' : H.ρ.face d.symm ∈ c'.faceSet := by rw [hfs]; exact hg
  obtain ⟨i, hi, hdi⟩ := hCP d₀ hn c' (hR c' hc') d hd hdir hg'
  exact ⟨c', hc', i, hi, hdi⟩

/-- **5.3(5) for representatives** (PROVED from M-3). -/
theorem cns_vs_reps (H : HK.HKData G) (n0 : ℕ) (hV : CnsVsPiF H n0) (d₀ : G.Dart)
    (hn : n0 ≤ H.ρ.faceLen (H.ρ.face d₀)) (R : Finset (Cluster H (H.ρ.face d₀)))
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

/-- Path separation on a family inside `Π_f`. -/
theorem cns_sep_of_pathSep (H : HK.HKData G) (n0 : ℕ) (hPS : CnsPathSep H n0) (d₀ : G.Dart)
    (hn : n0 ≤ H.ρ.faceLen (H.ρ.face d₀)) (R : Finset (Cluster H (H.ρ.face d₀)))
    (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) :
    ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts :=
  fun c hc c' hc' h hov => hPS d₀ hn c (hR c hc) c' (hR c' hc') h hov

/-! ### Route A: all 264 unproved pairs as one named input -/

/-- **Route A, `LargeInputs`.** -/
theorem cns_largeInputs_A (H : HK.HKData G) (hP : Tree.CnsUnprovedOK H 72)
    (hCF : CnsCoverFace H 72) (hCP : CnsChainPos H 72) (hV : CnsVsPiF H 72)
    (hPS : CnsPathSep H 72) (hC : CnsChfPiF H 72) : LargeInputs H := by
  intro d₀ hn
  obtain ⟨R, hR, hcov, hinj⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  exact ⟨R, Tree.cns_disjoint_S2 H 72 Tree.cnsSetA (Tree.cns_setA_ok H 72 hP) hn R hR hinj
      (cns_sep_of_pathSep H 72 hPS d₀ hn R hR) (Tree.cns_uncov_A R),
    cns_cover_reps H 72 hCF hCP d₀ hn R hR hcov, cns_vs_reps H 72 hV d₀ hn R hcov,
    fun c hc => hC d₀ hn c (hR c hc)⟩

/-- **Route A, `LargeInputsSplit`.** -/
theorem cns_largeInputsSplit_A (H : HK.HKData G) (hP : Tree.CnsUnprovedOK H 72)
    (hCF : CnsCoverFace H 72) (hCP : CnsChainPos H 72) (hV : CnsVsPiF H 72)
    (hPS : CnsPathSep H 72) (hI : CnsI72PiF H 72) : LargeInputsSplit H := by
  intro d₀ hn
  obtain ⟨R, hR, hcov, hinj⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  exact ⟨R, Tree.cns_disjoint_S2 H 72 Tree.cnsSetA (Tree.cns_setA_ok H 72 hP) hn R hR hinj
      (cns_sep_of_pathSep H 72 hPS d₀ hn R hR) (Tree.cns_uncov_A R),
    cns_cover_reps H 72 hCF hCP d₀ hn R hR hcov, cns_vs_reps H 72 hV d₀ hn R hcov,
    fun c hc => hI d₀ hn c (hR c hc)⟩

/-- **Route A, `LargeInputsR`.** -/
theorem cns_largeInputsR_A (H : HK.HKData G) (hE : R10ExcLe H) (hP : Tree.CnsUnprovedOK H 72)
    (hCF : CnsCoverFace H 72) (hCP : CnsChainPos H 72) (hV : CnsVsPiF H 72)
    (hPS : CnsPathSep H 72) (hI : CnsI72PiF H 72) : LargeInputsR H :=
  largeInputsR_of_split H hE (cns_largeInputsSplit_A H hP hCF hCP hV hPS hI)

/-! ### Route B: the (27,27) replacement of the M27 report -/

/-- **Named input (route B, M27).** For every face of length at least `72` there are a family `R0` of
representatives of `Π_f` (one for each face set and path), a set `D` and a family `A` of clusters (not
necessarily in `Π_f`) with: (hit) every two distinct key-27 clusters of `R0` with a common path vertex
have a member in `D`; (disj) the path of a member of `A` meets no path of another member of `A` or of
`R0 \ D`; (vert) every path vertex of a member of `R0 ∩ D` is a path vertex of a member of `A` or
`R0 \ D`; (dart) every inner path dart of a member of `R0 ∩ D` that receives a direct amount is an inner
path dart of a member of `A` or `R0 \ D`; (I-72) every member of `A` satisfies I-72. -/
def CnsRepl27 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 72 ≤ H.ρ.faceLen (H.ρ.face d₀) →
    ∃ R0 D A : Finset (Cluster H (H.ρ.face d₀)),
      (∀ c ∈ R0, c ∈ PiF H (H.ρ.face d₀)) ∧
      (∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R0, c'.faceSet = c.faceSet ∧
        c'.pathVerts.toFinset = c.pathVerts.toFinset) ∧
      (∀ c ∈ R0, ∀ c' ∈ R0, c.faceSet = c'.faceSet →
        c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c') ∧
      (∀ c ∈ R0, ∀ c' ∈ R0, c ≠ c' → (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) →
        ∀ m m' : Bool, c.T = Tree.tdxKeyT 27 m → c'.T = Tree.tdxKeyT 27 m' → c ∈ D ∨ c' ∈ D) ∧
      (∀ a ∈ A, ∀ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) → a ≠ c →
        ∀ x ∈ a.pathVerts, x ∉ c.pathVerts) ∧
      (∀ e ∈ R0, e ∈ D → ∀ x ∈ e.pathVerts,
        ∃ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) ∧ x ∈ c.pathVerts) ∧
      (∀ e ∈ R0, e ∈ D → ∀ i, i + 1 < e.T.path.length → dir H (H.ρ.fdart e.d₀ i).symm ≠ 0 →
        ∃ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) ∧ ∃ j, j + 1 < c.T.path.length ∧
          H.ρ.fdart e.d₀ i = H.ρ.fdart c.d₀ j) ∧
      (∀ a ∈ A, CnsI72 H d₀ a)

/-- **Route B, `LargeInputsSplit`.** The family is `(R0 \ D) ∪ A`. -/
theorem cns_largeInputsSplit_B (H : HK.HKData G) (hP : Tree.CnsUnprovedOK27 H 72)
    (hRep : CnsRepl27 H) (hCF : CnsCoverFace H 72) (hCP : CnsChainPos H 72)
    (hV : CnsVsPiF H 72) (hPS : CnsPathSep H 72) (hI : CnsI72PiF H 72) : LargeInputsSplit H := by
  classical
  intro d₀ hn
  obtain ⟨R0, D, A, hR, hcov, hinj, hhit, hAdisj, hVcov, hEcov, hAI⟩ := hRep d₀ hn
  obtain ⟨K, hK⟩ : ∃ K : Finset (Cluster H (H.ρ.face d₀)), K = R0.filter (fun c => c ∉ D) :=
    ⟨_, rfl⟩
  have hKR : ∀ c ∈ K, c ∈ R0 ∧ c ∉ D := by
    intro c hc
    rw [hK] at hc
    exact Finset.mem_filter.1 hc
  have hRK : ∀ c ∈ R0, c ∉ D → c ∈ K := by
    intro c hc hcD
    rw [hK]
    exact Finset.mem_filter.2 ⟨hc, hcD⟩
  have hKP : ∀ c ∈ K, c ∈ PiF H (H.ρ.face d₀) := fun c hc => hR c (hKR c hc).1
  have hdK : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
    refine Tree.cns_disjoint_S2 H 72 Tree.cnsSetB (Tree.cns_setB_ok H 72 hP) hn K hKP
      (fun c hc c' hc' h1 h2 => hinj c (hKR c hc).1 c' (hKR c' hc').1 h1 h2)
      (cns_sep_of_pathSep H 72 hPS d₀ hn K hKP) (Tree.cns_uncov_of_no2727 K ?_)
    intro c hc c' hc' hne hov m m' hT hT'
    rcases hhit c (hKR c hc).1 c' (hKR c' hc').1 hne hov m m' hT hT' with h | h
    · exact (hKR c hc).2 h
    · exact (hKR c' hc').2 h
  have hmem : ∀ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) → c ∈ K ∪ A := by
    intro c h
    rcases h with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (hRK c h.1 h.2)
  have hmem' : ∀ c ∈ K ∪ A, c ∈ A ∨ (c ∈ R0 ∧ c ∉ D) := by
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact Or.inr (hKR c h)
    · exact Or.inl h
  refine ⟨K ∪ A, ?_, ?_, ?_, ?_⟩
  · intro c hc c' hc' hne x hx hx'
    rcases Finset.mem_union.1 hc with hcK | hcA
    · rcases Finset.mem_union.1 hc' with hc'K | hc'A
      · exact hdK c hcK c' hc'K hne x hx hx'
      · exact hAdisj c' hc'A c (Or.inr (hKR c hcK)) (Ne.symm hne) x hx' hx
    · exact hAdisj c hcA c' (hmem' c' hc') hne x hx hx'
  · intro d hd hdir
    obtain ⟨c, hc, i, hi, hdi⟩ := cns_cover_reps H 72 hCF hCP d₀ hn R0 hR hcov d hd hdir
    by_cases hcD : c ∈ D
    · have hdir' : dir H (H.ρ.fdart c.d₀ i).symm ≠ 0 := by rw [← hdi]; exact hdir
      obtain ⟨c', hc'm, j, hj, hdj⟩ := hEcov c hc hcD i hi hdir'
      exact ⟨c', hmem c' hc'm, j, hj, hdi.trans hdj⟩
    · exact ⟨c, Finset.mem_union_left _ (hRK c hc hcD), i, hi, hdi⟩
  · intro d hd hnot
    apply cns_vs_reps H 72 hV d₀ hn R0 hcov d hd
    intro c hc hx
    by_cases hcD : c ∈ D
    · obtain ⟨c', hc'm, hx'⟩ := hVcov c hc hcD d.fst hx
      exact hnot c' (hmem c' hc'm) hx'
    · exact hnot c (Finset.mem_union_left _ (hRK c hc hcD)) hx
  · intro c hc
    rcases Finset.mem_union.1 hc with hcK | hcA
    · exact hI d₀ hn c (hR c (hKR c hcK).1)
    · exact hAI c hcA

/-- **Route B, `LargeInputsR`.** -/
theorem cns_largeInputsR_B (H : HK.HKData G) (hE : R10ExcLe H) (hP : Tree.CnsUnprovedOK27 H 72)
    (hRep : CnsRepl27 H) (hCF : CnsCoverFace H 72) (hCP : CnsChainPos H 72)
    (hV : CnsVsPiF H 72) (hPS : CnsPathSep H 72) (hI : CnsI72PiF H 72) : LargeInputsR H :=
  largeInputsR_of_split H hE (cns_largeInputsSplit_B H hP hRep hCF hCP hV hPS hI)

/-! ### Assembly with the other named inputs of `FaceInputsRS` -/

/-- The named inputs of faces of length at least `72`, route A. -/
structure CnsLargeA (H : HK.HKData G) : Prop where
  pairs : Tree.CnsUnprovedOK H 72
  coverFace : CnsCoverFace H 72
  chainPos : CnsChainPos H 72
  vs : CnsVsPiF H 72
  pathSep : CnsPathSep H 72
  i72 : CnsI72PiF H 72

/-- The named inputs of faces of length at least `72`, route B. -/
structure CnsLargeB (H : HK.HKData G) : Prop where
  pairs : Tree.CnsUnprovedOK27 H 72
  repl : CnsRepl27 H
  coverFace : CnsCoverFace H 72
  chainPos : CnsChainPos H 72
  vs : CnsVsPiF H 72
  pathSep : CnsPathSep H 72
  i72 : CnsI72PiF H 72

/-- All named inputs of the face bound with R10, route A at faces of length at least `72`. -/
structure CnsFaceInputsA (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  exc : R10ExcLe H
  large : CnsLargeA H

/-- All named inputs of the face bound with R10, route B at faces of length at least `72`. -/
structure CnsFaceInputsB (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  exc : R10ExcLe H
  large : CnsLargeB H

theorem cns_faceInputsRS_of_A (H : HK.HKData G) (h : CnsFaceInputsA H) : FaceInputsRS H :=
  ⟨h.low, h.rcv, h.mid, h.exc, cns_largeInputsSplit_A H h.large.pairs h.large.coverFace
    h.large.chainPos h.large.vs h.large.pathSep h.large.i72⟩

theorem cns_faceInputsRS_of_B (H : HK.HKData G) (h : CnsFaceInputsB H) : FaceInputsRS H :=
  ⟨h.low, h.rcv, h.mid, h.exc, cns_largeInputsSplit_B H h.large.pairs h.large.repl
    h.large.coverFace h.large.chainPos h.large.vs h.large.pathSep h.large.i72⟩

/-- The Erdős–Gyárfás conjecture for cubic planar graphs from the named inputs, route A. -/
theorem cns_cubic_planar_A
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), CnsFaceInputsA H) : Controls.PlanarStatement.{u} :=
  cubic_planar_of_inputsRS fun V _ _ G _ H => cns_faceInputsRS_of_A H (h V G H)

/-- The Erdős–Gyárfás conjecture for cubic planar graphs from the named inputs, route B. -/
theorem cns_cubic_planar_B
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), CnsFaceInputsB H) : Controls.PlanarStatement.{u} :=
  cubic_planar_of_inputsRS fun V _ _ G _ H => cns_faceInputsRS_of_B H (h V G H)

#print axioms cns_chfPiF_of_table
#print axioms cns_i72PiF_of_table
#print axioms cns_chf_le_of_I72
#print axioms cns_cover_reps
#print axioms cns_vs_reps
#print axioms cns_largeInputs_A
#print axioms cns_largeInputsSplit_A
#print axioms cns_largeInputsR_A
#print axioms cns_largeInputsSplit_B
#print axioms cns_largeInputsR_B
#print axioms cns_cubic_planar_A
#print axioms cns_cubic_planar_B

end Erdos64.Planar.Top
