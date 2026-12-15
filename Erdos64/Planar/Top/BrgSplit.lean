/-
Erdős Problem 64 for cubic planar graphs: the `=P` count split of the integer-program bridge, the M-row as a
named input, and the all-keys pair glue (agent BRG2, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.Brg15
public import Erdos64.Planar.HK.S4.Arith

/-!
# The `=P` split and the M-row

The integer programs of [HK] 4.5 / Lemma 5.7 at the face sizes `12..14` and `19..71` split on the number of
`=P` clusters of the family: at most one (leaf A), or at least two (leaf B). Only leaf B has the M-row
(17) of [HK] 4.5(1): `∑ M x ≤ α(n) - n - 1` (with `w = 0`, text `M`). So the M-row is not a row of the
certificate check (`Cert.ok` uses the same rows on both sides of a split); the split is done here by cases,
and the bridge `brg_chStar_le_zero` is called once per leaf.

* `keyIsP`, `keyM`: the `=P` keys and the text `M` of [HK] Lemma 4.1 per key (`0` off `=P`). Not `=P`: the
  keys `3` `(5)`, `11` `(3,6)`, `12` `(3,6,5)`, `22`, `23`, `25`, `26`, `36`. The values equal the shape table
  `HK.S4.shape` of `Arith.lean` (COMPUTED, `BRG2/scripts/gen_brg2.py`).
* `pForm`: the `=P` indicator (the split form); `mRowB b`: the M-row with right-hand side `b`.
* `MRowAt H n` (**named input**, OPEN): for every path-disjoint family `R ⊆ Π_f` of a face of length `n`
  with at least two `=P` members, `∑ M ≤ α(n) - n - 1`. It contains [HK] 3.4(3) (route compatibility, R3).
* `brg_chStar_splitP`: the bridge with the split, for one face.
* `brg_face_splitP`: a face size with the split, from the pairs at length `n`, M-2, M-3, the M-row, Table 5.4
  for the keys `vars`, and two certificates.
* `allKeys`, `keyOf_mem_allKeys`: the 36 keys (the sizes without a T-list).
* `pairsAll_at`: every sorted key pair at length `n` (`TdxPairAt` on `cnsSetA`) from the open CTC pairs
  other than `(25, 25)` (the form of the CTC family assembly), `(25, 25)` (the statement of
  `ctc_pairZ_25_25`), and `(27, 27)` at length `n`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The `=P` keys and the text `M` -/

/-- `=P` per key (index = key). -/
def keyIsPList : List Bool := [false, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, false, false, true, false, false, true, true, true, true, true, true, true, true, true, false]

/-- The text `M` of [HK] Lemma 4.1 per key (index = key; `0` for the keys that are not `=P`). -/
def keyMList : List ℕ := [0, 1, 3, 0, 3, 4, 6, 6, 5, 8, 7, 0, 0, 8, 8, 7, 7, 10, 8, 7, 7, 4, 0, 0, 8, 0, 0, 9, 8, 8, 7, 8, 9, 8, 9, 14, 0]

/-- The key `k` is `=P`. -/
def keyIsP (k : ℕ) : Bool := keyIsPList.getD k false

/-- The text `M` of the key `k`. -/
def keyM (k : ℕ) : ℕ := keyMList.getD k 0

/-- The `=P` indicator, the integer form of the split. -/
def pForm (j : ℕ) : ℤ := if keyIsP j then 1 else 0

/-- The M-row with right-hand side `b`: `∑ M X x X ≤ b`. -/
def mRowB (b : ℚ) : Row := ⟨fun j => (keyM j : ℚ), b⟩

theorem keyM_of_not_P : ∀ k < 37, keyIsP k = false → keyM k = 0 := by
  decide +kernel

/-! ### The M-row at one face length (named input) -/

/-- **The M-row at one face length** (named input; [HK] 4.5(1), row (17) with `w = 0` and the text `M` of
Lemma 4.1, through Lemma 4.3 and Corollary 4.4): for every family `R ⊆ Π_f` of a face of length `n` with
disjoint paths and at least two `=P` members, `∑ M ≤ α(n) - n - 1`. The compatibility of the routes of the
`=P` members ([HK] 3.4(3), R3) is part of this input. -/
def MRowAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) →
    2 ≤ ∑ c ∈ R, pForm (keyOf c) →
    ∑ c ∈ R, (keyM (keyOf c) : ℚ) ≤ (HK.S4.alpha n : ℚ) - n - 1

/-! ### The bridge with the `=P` split -/

/-- **The bridge with the `=P` split.** As `brg_chStar_le_zero` with the keys as variables, for a family
`R ⊆ Π_f`: if the `=P` count is at most `1`, the certificate `CA` for the rows `[cap, count ≤ 1]` applies;
otherwise the M-row holds (`MRowAt`, right-hand side at most `b`), and the certificate `CB` for the rows
`[cap, count ≥ 2, M-row]` applies. -/
theorem brg_chStar_splitP (H : HK.HKData G) (d₀ : G.Dart) (n : ℕ)
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n) (h9 : 9 ≤ n) (hM : MRowAt H n)
    (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)
    (u : ℕ → ℚ) (hu : ∀ c ∈ R, chf H c ≤ u (keyOf c))
    (vars : List ℕ) (hv : ∀ c ∈ R, keyOf c ∈ vars)
    (b : ℚ) (hb : (HK.S4.alpha n : ℚ) - n - 1 ≤ b) (CA CB : Cert)
    (hCA : CA.ok vars (fun j => u j - 1 / 3 * (Tree.tdxM j : ℚ)) ((n : ℚ) - 4 - 1 / 3 * (n : ℚ))
      [capRow Tree.tdxM n, loRow pForm 1] = true)
    (hCB : CB.ok vars (fun j => u j - 1 / 3 * (Tree.tdxM j : ℚ)) ((n : ℚ) - 4 - 1 / 3 * (n : ℚ))
      [capRow Tree.tdxM n, hiRow pForm 1, mRowB b] = true) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  by_cases hs : ∑ c ∈ R, pForm (keyOf c) ≤ 1
  · refine brg_chStar_le_zero H d₀ n hn h9 R hdisj hcover hvs keyOf Tree.tdxM
      (fun c _ => pathLen_keyOf c) u hu vars hv [loRow pForm 1] ?_ CA hCA
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    show ∑ c ∈ R, ((pForm (keyOf c) : ℤ) : ℚ) ≤ ((1 : ℤ) : ℚ)
    have hq : ((∑ c ∈ R, pForm (keyOf c) : ℤ) : ℚ) ≤ ((1 : ℤ) : ℚ) := by exact_mod_cast hs
    push_cast at hq ⊢
    linarith
  · have h2 : 2 ≤ ∑ c ∈ R, pForm (keyOf c) := by omega
    refine brg_chStar_le_zero H d₀ n hn h9 R hdisj hcover hvs keyOf Tree.tdxM
      (fun c _ => pathLen_keyOf c) u hu vars hv [hiRow pForm 1, mRowB b] ?_ CB hCB
    intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · show ∑ c ∈ R, -((pForm (keyOf c) : ℤ) : ℚ) ≤ -(((1 : ℤ) : ℚ) + 1)
      rw [Finset.sum_neg_distrib]
      have hq : ((2 : ℤ) : ℚ) ≤ ((∑ c ∈ R, pForm (keyOf c) : ℤ) : ℚ) := by exact_mod_cast h2
      push_cast at hq ⊢
      linarith
    · show ∑ c ∈ R, (keyM (keyOf c) : ℚ) ≤ b
      exact (hM d₀ hn R hR hdisj h2).trans hb

/-- **A face size with the `=P` split.** Faces of length `n ≥ 9` end with charge at most `0`, given: the pair
statements of `S` at length `n` and the uncovered pairs (`hU`), every key in `vars` (`hvars`, the T-list),
M-2, M-3 and the M-row at length `n`, Table 5.4 for the keys of `vars` (`u`), a bound `b` for the right-hand
side of the M-row, and the two certificates. -/
theorem brg_face_splitP (H : HK.HKData G) (n : ℕ) (h9 : 9 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2)
    (hU : ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n →
      ∀ R : Finset (Cluster H (H.ρ.face d₀)), Tree.CnsUncovAbsent S R)
    (vars : List ℕ) (hvars : ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n →
      ∀ c : Cluster H (H.ρ.face d₀), keyOf c ∈ vars)
    (hCP : ChainPosAt H n) (hV : VsAt H n) (hM : MRowAt H n) (u : ℕ → ℚ) (hT : ChfTableAt H n vars u)
    (b : ℚ) (hb : (HK.S4.alpha n : ℚ) - n - 1 ≤ b) (CA CB : Cert)
    (hCA : CA.ok vars (fun j => u j - 1 / 3 * (Tree.tdxM j : ℚ)) ((n : ℚ) - 4 - 1 / 3 * (n : ℚ))
      [capRow Tree.tdxM n, loRow pForm 1] = true)
    (hCB : CB.ok vars (fun j => u j - 1 / 3 * (Tree.tdxM j : ℚ)) ((n : ℚ) - 4 - 1 / 3 * (n : ℚ))
      [capRow Tree.tdxM n, hiRow pForm 1, mRowB b] = true) :
    BoundMidLowAt H n := by
  intro d₀ hf
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H n (by omega) hCP hV S hS d₀ hf
    (fun R _ => hU d₀ hf R)
  have hkey : ∀ c ∈ R, keyOf c ∈ vars := fun c _ => hvars d₀ hf c
  have hu : ∀ c ∈ R, chf H c ≤ u (keyOf c) := by
    intro c hc
    obtain ⟨-, -, m, hm⟩ := keyOf_spec c
    exact hT d₀ hf c (hR c hc) (keyOf c) m (hkey c hc) hm
  exact brg_chStar_splitP H d₀ n hf h9 hM R hR hdisj hcover hvs u hu vars hkey b hb CA CB hCA hCB

/-! ### All keys and all pairs (the sizes without a T-list) -/

/-- The 36 keys. -/
def allKeys : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]

theorem allKeys_cover : ∀ k < 37, 1 ≤ k → k ∈ allKeys := by
  decide +kernel

theorem keyOf_mem_allKeys {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : keyOf c ∈ allKeys := by
  obtain ⟨h1, h36, -⟩ := keyOf_spec c
  exact allKeys_cover (keyOf c) (by omega) h1

/-- **PAIRS at length `n` for all keys**: every sorted key pair (`cnsSetA`), from the open CTC pairs other
than `(25, 25)` at `Lmin ≤ n` (the form of the CTC family assembly), the pair `(25, 25)` at `Lmin` (the
statement of `ctc_pairZ_25_25`), and the pair `(27, 27)` at exactly `n` (closed by P341 in Python at some
lengths only). The proved row-only and contact pairs enter through `ctc_unprovedOK27_of_open`. -/
theorem pairsAll_at (H : HK.HKData G) (Lmin n : ℕ) (hL : Lmin ≤ n)
    (hCtc : ∀ p ∈ Tree.ctcOpenPairs, p ≠ (25, 25) → Tree.TdxPairOK H Lmin p.1 p.2)
    (h2525 : Tree.TdxPairOK H Lmin 25 25) (h27 : TdxPairAt H n 27 27) :
    ∀ p ∈ Tree.cnsSetA, TdxPairAt H n p.1 p.2 := by
  classical
  have hopen : ∀ p ∈ Tree.ctcOpenPairs, Tree.TdxPairOK H Lmin p.1 p.2 := by
    intro p hp
    by_cases h : p = (25, 25)
    · subst h
      exact h2525
    · exact hCtc p hp h
  have hB := Tree.cns_setB_ok H Lmin (Tree.ctc_unprovedOK27_of_open H Lmin hopen)
  intro p hp
  obtain ⟨h1, h12, h2⟩ := hp
  by_cases h27' : p = (27, 27)
  · subst h27'
    exact h27
  · have hpB : p ∈ Tree.cnsSetB := by
      show 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 36 ∧ p ≠ (27, 27)
      exact ⟨h1, h12, h2, h27'⟩
    exact tdxPairAt_of_ok H (hB p hpB) hL

end Erdos64.Planar.Top.Brg

end

#print axioms Erdos64.Planar.Top.Brg.keyM_of_not_P
#print axioms Erdos64.Planar.Top.Brg.brg_chStar_splitP
#print axioms Erdos64.Planar.Top.Brg.brg_face_splitP
#print axioms Erdos64.Planar.Top.Brg.allKeys_cover
#print axioms Erdos64.Planar.Top.Brg.keyOf_mem_allKeys
#print axioms Erdos64.Planar.Top.Brg.pairsAll_at
