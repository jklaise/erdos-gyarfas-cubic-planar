/-
Erdős Problem 64 for cubic planar graphs: the (27,27) replacement under R10 at faces of length 25..71: the split of
`Repl27At` and the bridge for the replaced family (agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Glue

/-!
# The (27,27) replacement

At the face lengths where the pair (27,27) is not closed (33..49, 65..71), two key-27 representatives of `Π_f` may
overlap. The replaced family is `(R0 \ D) ∪ A` (as `CnsRepl27` at length at least 72): `D` removes one member of every
overlapping key-27 pair and `A` holds the replacement clusters (`T3R'`, key 1).

* The split of `Repl27At`: `Repl27FamAt` (fields 1-9 of `Repl27At` and two tightening fields, at one face, for
  given `R0 D A`), `Repl27Fam` (a witness exists: the (27,27) structure), `Repl27BndA`, `Repl27BndP`, `Repl27Bnd`
  (fields 10-11 for every witness), `Repl27MRow` (field 12 for every witness); `repl27At_of`.
* `br10_face_repl`: `BoundMidR10At H n` from `Repl27At`, Table 5.4 for the keys other than 27 on `Π_f`, the R10
  end table `R10EndAt` (any `vm`; `r10EndAt_two` is the trivial one), and two certificates over the variables
  `3 k + v` and `111` (the replacement clusters), with the pairing row `pairRow`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The split of `Repl27At` -/

open scoped Classical in
/-- **The (27,27) structure at the face of `d₀` for given `R0 D A`**: the fields 1-9 of `Repl27At`, and two
tightening fields: the removed members have key 27, and every replacement cluster is a subcluster of a removed member
(face set inside, path inside). -/
def Repl27FamAt (H : HK.HKData G) (d₀ : G.Dart) (R0 D A : Finset (Cluster H (H.ρ.face d₀))) : Prop :=
  (∀ c ∈ R0, c ∈ PiF H (H.ρ.face d₀)) ∧
  (∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R0, c'.faceSet = c.faceSet ∧
    c'.pathVerts.toFinset = c.pathVerts.toFinset) ∧
  (∀ c ∈ R0, ∀ c' ∈ R0, c.faceSet = c'.faceSet → c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c') ∧
  (∀ c ∈ R0, ∀ c' ∈ R0, c ≠ c' → (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) →
    ∀ m m' : Bool, c.T = Tree.tdxKeyT 27 m → c'.T = Tree.tdxKeyT 27 m' → c ∈ D ∨ c' ∈ D) ∧
  (∀ a ∈ A, ∀ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) → a ≠ c → ∀ x ∈ a.pathVerts, x ∉ c.pathVerts) ∧
  (∀ e ∈ R0, e ∈ D → ∀ x ∈ e.pathVerts, ∃ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) ∧ x ∈ c.pathVerts) ∧
  (∀ e ∈ R0, e ∈ D → ∀ i, i + 1 < e.T.path.length → dir H (H.ρ.fdart e.d₀ i).symm ≠ 0 →
    ∃ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) ∧ ∃ j, j + 1 < c.T.path.length ∧ H.ρ.fdart e.d₀ i = H.ρ.fdart c.d₀ j) ∧
  (∀ a ∈ A, keyOf a = 1) ∧
  A.card ≤ (R0.filter (fun c => c ∉ D ∧ keyOf c = 27)).card ∧
  (∀ e ∈ R0, e ∈ D → keyOf e = 27) ∧
  (∀ a ∈ A, ∃ e ∈ R0, e ∈ D ∧ a.faceSet ⊆ e.faceSet ∧ ∀ x ∈ a.pathVerts, x ∈ e.pathVerts)

/-- **Named input `Repl27Fam H n` (OPEN; RP27's target): the (27,27) structure at length `n`.** Every face of length
`n` has a witness `R0 D A`. -/
def Repl27Fam (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∃ R0 D A, Repl27FamAt H d₀ R0 D A

/-- **Named input `Repl27BndA H n uA` (OPEN): field 10.** Every replacement cluster of every witness has
`chf + R10 block weight ≤ uA`. -/
def Repl27BndA (H : HK.HKData G) (n : ℕ) (uA : ℚ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ R0 D A, Repl27FamAt H d₀ R0 D A →
    ∀ a ∈ A, chf H a + ∑ x ∈ blockV (startOf H d₀ a) a.T.path.length n, r10Split H d₀ x ≤ uA

/-- **Named input `Repl27BndP H n uP` (OPEN): field 11.** Every kept key-27 member of every witness has
`chf + R10 block weight ≤ uP`. -/
def Repl27BndP (H : HK.HKData G) (n : ℕ) (uP : ℚ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ R0 D A, Repl27FamAt H d₀ R0 D A →
    ∀ c ∈ R0, c ∉ D → keyOf c = 27 →
      chf H c + ∑ x ∈ blockV (startOf H d₀ c) c.T.path.length n, r10Split H d₀ x ≤ uP

/-- Fields 10-11. -/
def Repl27Bnd (H : HK.HKData G) (n : ℕ) (uA uP : ℚ) : Prop := Repl27BndA H n uA ∧ Repl27BndP H n uP

open scoped Classical in
/-- **Named input `Repl27MRow H n` (OPEN): field 12.** The weakened M-row of the replaced family of every witness
(members of `A` are `=P` with `M = 1`). -/
def Repl27MRow (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ R0 D A, Repl27FamAt H d₀ R0 D A →
    2 ≤ ∑ c ∈ R0.filter (fun c => c ∉ D), pForm (keyOf c) + (A.card : ℤ) →
      ∑ c ∈ R0.filter (fun c => c ∉ D), (keyMW (keyOf c) : ℚ) + (A.card : ℚ) ≤ (HK.S4.alpha n : ℚ) - n - 1

/-- **`Repl27At` from the three pieces.** -/
theorem repl27At_of (H : HK.HKData G) (n : ℕ) (uA uP : ℚ) (hF : Repl27Fam H n) (hB : Repl27Bnd H n uA uP)
    (hM : Repl27MRow H n) : Repl27At H n uA uP := by
  intro d₀ hd
  obtain ⟨R0, D, A, hFam⟩ := hF d₀ hd
  have hA := hB.1 d₀ hd R0 D A hFam
  have hP := hB.2 d₀ hd R0 D A hFam
  have hMR := hM d₀ hd R0 D A hFam
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, -, -⟩ := hFam
  exact ⟨R0, D, A, f1, f2, f3, f4, f5, f6, f7, f8, f9, hA, hP, hMR⟩

/-! ### Variables and rows of the replaced family -/

/-- The path length of the variable `j` (`111`: a replacement cluster, path length 2). -/
def pvRr (j : ℕ) : ℕ := if j = 111 then 2 else Tree.tdxM (j / 3)

/-- The `=P` form of the variable `j` (`111`: `=P`). -/
def pFormRr (j : ℕ) : ℤ := if j = 111 then 1 else pForm (j / 3)

/-- The weakened M-row with the replacement variable at `M = 1`. -/
def mRowWr (b : ℚ) : Row := ⟨fun j => if j = 111 then 1 else (keyMW (j / 3) : ℚ), b⟩

/-- The per-variable bound: `uA` for the replacement variable `111`, `uP` for the key-27 variables, else `UR u`. -/
def URr (u : ℕ → ℕ → ℚ) (uA uP : ℚ) (j : ℕ) : ℚ := if j = 111 then uA else if j / 3 = 27 then uP else UR u j

/-- The pairing row: at most as many replacement clusters as key-27 members. -/
def pairRow : Row := ⟨fun j => if j = 111 then 1 else if j / 3 = 27 then -1 else 0, 0⟩

/-- The trivial end table: every cluster has at most two R10 ends. -/
theorem r10EndAt_two (H : HK.HKData G) (n : ℕ) : R10EndAt H n (fun _ => 2) :=
  fun _ _ c _ => nR_le_two c

theorem tdxM_one : Tree.tdxM 1 = 2 := by decide

/-! ### The bridge for the replaced family -/

open scoped Classical in
/-- **A face size under R10 with the (27,27) replacement.** Faces of length `n ≥ 25` end with charge at most `0`
under R10, given `Exc10`, `Repl27At H n uA uP`, Table 5.4 on `Π_f` for the keys other than 27 (`u`), the R10 end
table `R10EndAt H n vm`, the variables `vars` (`3 k + v` for `v ≤ min 2 (vm k)`, and `111`), a bound `b` for the
right-hand side of the M-row, and two certificates (rows: capacity, the `=P` split, the pairing row, the M-row).
The pairs other than (27,27) (`pairsB`), M-2 and M-3 are PROVED. -/
theorem br10_face_repl (H : HK.HKData G) (n : ℕ) (h25 : 25 ≤ n) (hE : Exc10 H) (uA uP : ℚ)
    (hRep : Repl27At H n uA uP) (u : ℕ → ℕ → ℚ)
    (hT : ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c ∈ PiF H (H.ρ.face d₀), keyOf c ≠ 27 →
      chf H c ≤ u (keyOf c) (nR c))
    (vm : ℕ → ℕ) (hEnd : R10EndAt H n vm)
    (vars : List ℕ) (hvars : ∀ k v : ℕ, 1 ≤ k → k ≤ 36 → v ≤ 2 → v ≤ vm k → 3 * k + v ∈ vars)
    (hA : 111 ∈ vars) (b : ℚ) (hb : (HK.S4.alpha n : ℚ) - n - 1 ≤ b) (CA CB : Cert)
    (hCA : CA.ok vars (fun j => URr u uA uP j - 2 / 3 * (pvRr j : ℚ)) ((n : ℚ) - 4 - 2 / 3 * (n : ℚ))
      [capRow pvRr n, loRow pFormRr 1, pairRow] = true)
    (hCB : CB.ok vars (fun j => URr u uA uP j - 2 / 3 * (pvRr j : ℚ)) ((n : ℚ) - 4 - 2 / 3 * (n : ℚ))
      [capRow pvRr n, hiRow pFormRr 1, pairRow, mRowWr b] = true) :
    BoundMidR10At H n := by
  intro d₀ hf
  obtain ⟨R0, D, A, hR, hcov, hinj, hhit, hAdisj, hVcov, hEcov, hA1, hcard, hBA, hBP, hMR⟩ := hRep d₀ hf
  have h4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  set K := R0.filter (fun c => c ∉ D) with hK
  have hKR : ∀ c ∈ K, c ∈ R0 ∧ c ∉ D := fun c hc => Finset.mem_filter.1 hc
  have hRK : ∀ c ∈ R0, c ∉ D → c ∈ K := fun c hc hcD => Finset.mem_filter.2 ⟨hc, hcD⟩
  have hKP : ∀ c ∈ K, c ∈ PiF H (H.ρ.face d₀) := fun c hc => hR c (hKR c hc).1
  -- the kept members have disjoint paths (pairs of `cnsSetB` and the hit field)
  have hdK : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
    refine brg_disjoint_S2 H n Tree.cnsSetB (pairsB H n) hf K hKP
      (fun c hc c' hc' h1 h2 => hinj c (hKR c hc).1 c' (hKR c' hc').1 h1 h2)
      (cns_sep_of_pathSep H n (lgi_cnsPathSep H n h4) d₀ (le_of_eq hf.symm) K hKP)
      (Tree.cns_uncov_of_no2727 K ?_)
    intro c hc c' hc' hne hov m m' hT hT'
    rcases hhit c (hKR c hc).1 c' (hKR c' hc').1 hne hov m m' hT hT' with h | h
    · exact (hKR c hc).2 h
    · exact (hKR c' hc').2 h
  -- the family `K ∪ A`
  set Fm := K ∪ A with hFm
  have hmem : ∀ c, (c ∈ A ∨ (c ∈ R0 ∧ c ∉ D)) → c ∈ Fm := by
    intro c h
    rcases h with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (hRK c h.1 h.2)
  have hmem' : ∀ c ∈ Fm, c ∈ A ∨ (c ∈ R0 ∧ c ∉ D) := by
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact Or.inr (hKR c h)
    · exact Or.inl h
  have hFK : ∀ c ∈ Fm, c ∉ A → c ∈ K := by
    intro c hc hcA
    rcases Finset.mem_union.1 hc with h | h
    · exact h
    · exact absurd h hcA
  have hdisj : ∀ c ∈ Fm, ∀ c' ∈ Fm, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
    intro c hc c' hc' hne x hx hx'
    rcases Finset.mem_union.1 hc with hcK | hcA
    · rcases Finset.mem_union.1 hc' with hc'K | hc'A
      · exact hdK c hcK c' hc'K hne x hx hx'
      · exact hAdisj c' hc'A c (Or.inr (hKR c hcK)) (Ne.symm hne) x hx' hx
    · exact hAdisj c hcA c' (hmem' c' hc') hne x hx hx'
  have hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ Fm, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i := by
    intro d hd hdir
    obtain ⟨c, hc, i, hi, hdi⟩ := brg_cover_reps H n (m2_chainPosAt H n h4) d₀ hf R0 hR hcov d hd hdir
    by_cases hcD : c ∈ D
    · have hdir' : dir H (H.ρ.fdart c.d₀ i).symm ≠ 0 := by rw [← hdi]; exact hdir
      obtain ⟨c', hc'm, j, hj, hdj⟩ := hEcov c hc hcD i hi hdir'
      exact ⟨c', hmem c' hc'm, j, hj, hdi.trans hdj⟩
    · exact ⟨c, hmem c (Or.inr ⟨hc, hcD⟩), i, hi, hdi⟩
  have hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ Fm, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3 := by
    intro d hd hnot
    apply brg_vs_reps H n (m3_vsAt H n h4) d₀ hf R0 hcov d hd
    intro c hc hx
    by_cases hcD : c ∈ D
    · obtain ⟨c', hc'm, hx'⟩ := hVcov c hc hcD d.fst hx
      exact hnot c' (hmem c' hc'm) hx'
    · exact hnot c (hmem c (Or.inr ⟨hc, hcD⟩)) hx
  -- the variables
  set v : Cluster H (H.ρ.face d₀) → ℕ := fun c => if c ∈ A then 111 else vR c with hvdef
  have hvA : ∀ c ∈ A, v c = 111 := fun c hc => by rw [hvdef]; exact if_pos hc
  have hvK : ∀ c, c ∉ A → v c = vR c := fun c hc => by rw [hvdef]; exact if_neg hc
  have hdiv : ∀ c : Cluster H (H.ρ.face d₀), vR c / 3 = keyOf c := by
    intro c
    have := nR_le_two c
    unfold vR
    omega
  have hmod : ∀ c : Cluster H (H.ρ.face d₀), vR c % 3 = nR c := by
    intro c
    have := nR_le_two c
    unfold vR
    omega
  have hne111 : ∀ c : Cluster H (H.ρ.face d₀), vR c ≠ 111 := by
    intro c
    have := nR_le_two c
    obtain ⟨-, h36, -⟩ := keyOf_spec c
    unfold vR
    omega
  have e1 : Fm.filter (fun c => c ∈ A) = A := by
    ext c
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hmem c (Or.inl h), h⟩
  have hFAK : Fm.filter (fun c => c ∉ A) ⊆ K := by
    intro c hc
    rw [Finset.mem_filter] at hc
    exact hFK c hc.1 hc.2
  refine br10_core H d₀ n hf h25 hE Fm hdisj hcover hvs v pvRr ?_ (URr u uA uP) ?_ vars ?_ pFormRr
    [pairRow] [mRowWr b] ?_ ?_ CA CB hCA hCB
  · -- path lengths
    intro c hc
    by_cases hcA : c ∈ A
    · rw [hvA c hcA]
      unfold pvRr
      rw [if_pos rfl, pathLen_keyOf c, hA1 c hcA]
      exact tdxM_one
    · rw [hvK c hcA]
      unfold pvRr
      rw [if_neg (hne111 c), hdiv c]
      exact pathLen_keyOf c
  · -- per-member bounds
    intro c hc
    by_cases hcA : c ∈ A
    · rw [hvA c hcA]
      unfold URr
      rw [if_pos rfl, hf]
      exact hBA c hcA
    · have hcK := hFK c hc hcA
      rw [hvK c hcA]
      unfold URr
      rw [if_neg (hne111 c)]
      by_cases h27 : keyOf c = 27
      · rw [if_pos (by rw [hdiv c]; exact h27), hf]
        exact hBP c (hKR c hcK).1 (hKR c hcK).2 h27
      · rw [if_neg (by rw [hdiv c]; exact h27)]
        have h1 := hT d₀ hf c (hKP c hcK) h27
        have h2 := block_le_nR H hE d₀ c hn1
        unfold UR
        rw [hdiv c, hmod c]
        linarith
  · -- the variables occur
    intro c hc
    by_cases hcA : c ∈ A
    · rw [hvA c hcA]
      exact hA
    · rw [hvK c hcA]
      have hcK := hFK c hc hcA
      obtain ⟨h1, h36, -⟩ := keyOf_spec c
      unfold vR
      exact hvars (keyOf c) (nR c) h1 h36 (nR_le_two c) (hEnd d₀ hf c (hKP c hcK))
  · -- the pairing row
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    show ∑ c ∈ Fm, pairRow.a (v c) ≤ 0
    have hterm : ∀ c ∈ Fm, pairRow.a (v c) =
        (if c ∈ A then (1 : ℚ) else 0) - (if c ∉ A ∧ keyOf c = 27 then (1 : ℚ) else 0) := by
      intro c _
      by_cases hcA : c ∈ A
      · rw [hvA c hcA]
        simp [pairRow, hcA]
      · rw [hvK c hcA]
        show (if vR c = 111 then (1 : ℚ) else if vR c / 3 = 27 then -1 else 0) = _
        rw [if_neg (hne111 c), hdiv c]
        by_cases h27 : keyOf c = 27
        · simp [hcA, h27]
        · simp [hcA, h27]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, e1]
    have e2 : R0.filter (fun c => c ∉ D ∧ keyOf c = 27) ⊆ Fm.filter (fun c => c ∉ A ∧ keyOf c = 27) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      obtain ⟨hcR, hcD, h27⟩ := hc
      refine ⟨hmem c (Or.inr ⟨hcR, hcD⟩), ?_, h27⟩
      intro hcA
      have := hA1 c hcA
      omega
    have hc2 := Finset.card_le_card e2
    have hq : (A.card : ℚ) ≤ ((Fm.filter (fun c => c ∉ A ∧ keyOf c = 27)).card : ℚ) := by
      exact_mod_cast hcard.trans hc2
    linarith
  · -- the M-row
    intro h2 r hr
    rw [List.mem_singleton] at hr
    subst hr
    show ∑ c ∈ Fm, (mRowWr b).a (v c) ≤ b
    have hZ : ∑ c ∈ Fm, pFormRr (v c) =
        (A.card : ℤ) + ∑ c ∈ Fm.filter (fun c => c ∉ A), pForm (keyOf c) := by
      rw [← Finset.sum_filter_add_sum_filter_not Fm (fun c => c ∈ A), e1]
      congr 1
      · rw [Finset.sum_congr rfl (fun c hc => by rw [hvA c hc] : ∀ c ∈ A, pFormRr (v c) = pFormRr 111)]
        simp [pFormRr]
      · apply Finset.sum_congr rfl
        intro c hc
        have hcA := (Finset.mem_filter.1 hc).2
        rw [hvK c hcA]
        unfold pFormRr
        rw [if_neg (hne111 c), hdiv c]
    have hQ : ∑ c ∈ Fm, (mRowWr b).a (v c) =
        (A.card : ℚ) + ∑ c ∈ Fm.filter (fun c => c ∉ A), (keyMW (keyOf c) : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Fm (fun c => c ∈ A), e1]
      congr 1
      · rw [Finset.sum_congr rfl (fun c hc => by rw [hvA c hc] : ∀ c ∈ A, (mRowWr b).a (v c) = (mRowWr b).a 111)]
        simp [mRowWr]
      · apply Finset.sum_congr rfl
        intro c hc
        have hcA := (Finset.mem_filter.1 hc).2
        rw [hvK c hcA]
        show (if vR c = 111 then (1 : ℚ) else (keyMW (vR c / 3) : ℚ)) = _
        rw [if_neg (hne111 c), hdiv c]
    have hpF : ∑ c ∈ Fm.filter (fun c => c ∉ A), pForm (keyOf c) ≤ ∑ c ∈ K, pForm (keyOf c) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hFAK (fun c _ _ => ?_)
      unfold pForm
      split_ifs <;> norm_num
    have hmF : ∑ c ∈ Fm.filter (fun c => c ∉ A), (keyMW (keyOf c) : ℚ) ≤ ∑ c ∈ K, (keyMW (keyOf c) : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFAK (fun c _ _ => by positivity)
    have h2' : 2 ≤ ∑ c ∈ K, pForm (keyOf c) + (A.card : ℤ) := by
      rw [hZ] at h2
      linarith
    have hm := hMR h2'
    rw [hQ]
    linarith

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.repl27At_of
#print axioms Erdos64.Planar.Top.BR10.r10EndAt_two
#print axioms Erdos64.Planar.Top.BR10.br10_face_repl
