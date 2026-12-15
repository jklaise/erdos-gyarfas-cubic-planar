/-
Erdős Problem 64 for cubic planar graphs: one block of used positions and its shortened length (Track TDX, Tier A).
-/
module

public import Erdos64.Planar.HK.S3.TreeShortenCompose

/-!
# One block of used positions

When no non-path cluster vertex lies on `f` (`TdxNoContact.lean`), the used f-positions of a pair with overlapping
paths form one cyclic block: `0 … e` and `L - r … L - 1`. The set `usedER L e r` is that block (with every label
`≥ L - r`, which covers the fresh labels).

* `tdx_ctcHyp_ER`: the contact hypotheses `CtcHyp` of the shortening (`TreeShortenCompose.lean`) for `usedER`, from
  the fact that every cluster vertex on `f` sits at a used position.
* `tdx_sig_usedER`: when the gap has at least two positions (`e + 3 + r ≤ L`), the shortened length is
  `e + 3 + r`, the shortened position of `L - r` is `e + 3`, and the positions up to `e + 1` keep their value.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The used positions of one block: `0 … e`, and everything from `L - r` on. -/
def usedER (L e r : ℕ) (j : ℕ) : Bool := decide (j ≤ e) || decide (L - r ≤ j)

theorem usedER_le {L e r j : ℕ} (h : j ≤ e) : usedER L e r j = true := by
  simp [usedER, h]

theorem usedER_ge {L e r j : ℕ} (h : L - r ≤ j) : usedER L e r j = true := by
  simp [usedER, h]

theorem usedER_gap {L e r j : ℕ} (h1 : e < j) (h2 : j < L - r) : usedER L e r j = false := by
  simp only [usedER, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- The contact hypotheses for `usedER`, from the positions of the cluster vertices on `f`. -/
theorem tdx_ctcHyp_ER {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {e r : ℕ} (hL : 0 < P.L)
    (hnc : ∀ s v j, (s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2) → j < P.L → Rl.Vr s v = Rl.R j →
      usedER P.L e r j = true) :
    CtcHyp Rl (usedER P.L e r) where
  h0 := usedER_le (Nat.zero_le e)
  hUL := usedER_ge (Nat.sub_le P.L r)
  hL := hL
  ctc := fun s v j hv hR => by
    by_cases hj : j < P.L
    · exact hnc s v j hv hj hR
    · exact usedER_ge (by omega)

theorem tdx_lastUsed_gap {L e r : ℕ} : ∀ d, e + d < L - r → lastUsed (usedER L e r) (e + d) = e
  | 0, _ => lastUsed_of_used (usedER_le (le_refl e))
  | d + 1, h => by
    have hu : usedER L e r (e + d + 1) = false := usedER_gap (by omega) (by omega)
    rw [show e + (d + 1) = e + d + 1 by omega, lastUsed_succ_of_unused hu]
    exact tdx_lastUsed_gap d (by omega)

theorem tdx_wt_first {L e r : ℕ} (hg : e + 3 + r ≤ L) : wt (usedER L e r) (e + 1) = 1 := by
  have hl : lastUsed (usedER L e r) (e + 1) = e := tdx_lastUsed_gap 1 (by omega)
  unfold wt
  split_ifs with ha hb
  · rfl
  · rfl
  · exfalso
    apply hb
    left
    rw [hl]
    omega

theorem tdx_wt_mid {L e r x : ℕ} (h1 : e + 2 ≤ x) (h2 : x + 2 ≤ L - r) : wt (usedER L e r) x = 0 := by
  have hu : usedER L e r x = false := usedER_gap (by omega) (by omega)
  have hu1 : usedER L e r (x + 1) = false := usedER_gap (by omega) (by omega)
  have hl : lastUsed (usedER L e r) x = e := by
    have := tdx_lastUsed_gap (L := L) (e := e) (r := r) (x - e) (by omega)
    rwa [show e + (x - e) = x by omega] at this
  unfold wt
  split_ifs with ha hb
  · rw [hu] at ha
    exact absurd ha (by decide)
  · exfalso
    rw [hl, hu1] at hb
    rcases hb with hb | hb
    · omega
    · exact absurd hb (by decide)
  · rfl

theorem tdx_wt_last {L e r : ℕ} (hg : e + 3 + r ≤ L) : wt (usedER L e r) (L - r - 1) = 1 := by
  have hu1 : usedER L e r (L - r - 1 + 1) = true := usedER_ge (by omega)
  unfold wt
  split_ifs with ha hb
  · rfl
  · rfl
  · exfalso
    exact hb (Or.inr hu1)

theorem tdx_sig_gap {L e r : ℕ} (hg : e + 3 + r ≤ L) :
    ∀ d, e + 2 + d ≤ L - r - 1 → sig (usedER L e r) (e + 2 + d) = e + 2
  | 0, _ => by
    have h1 := sig_succ (used := usedER L e r) (e + 1)
    have h2 := tdx_wt_first (L := L) (e := e) (r := r) hg
    have h3 : sig (usedER L e r) (e + 1) = e + 1 :=
      sig_id_of_used (e + 1) (fun j hj => usedER_le (by omega))
    rw [show e + 2 + 0 = e + 1 + 1 by omega]
    omega
  | d + 1, h => by
    have h1 := sig_succ (used := usedER L e r) (e + 2 + d)
    have h2 := tdx_sig_gap hg d (by omega)
    have h3 := tdx_wt_mid (L := L) (e := e) (r := r) (x := e + 2 + d) (by omega) (by omega)
    rw [show e + 2 + (d + 1) = e + 2 + d + 1 by omega]
    omega

theorem tdx_sig_tail {L e r : ℕ} (hg : e + 3 + r ≤ L) :
    ∀ d, d ≤ r → sig (usedER L e r) (L - r + d) = sig (usedER L e r) (L - r) + d
  | 0, _ => rfl
  | d + 1, h => by
    have h1 := sig_succ (used := usedER L e r) (L - r + d)
    have h2 := tdx_sig_tail hg d (by omega)
    have h3 : wt (usedER L e r) (L - r + d) = 1 := wt_of_used (usedER_ge (by omega))
    rw [show L - r + (d + 1) = L - r + d + 1 by omega]
    omega

/-- **The shortened length of one block.** With a gap of at least two positions, the shortened length is
`e + 3 + r`, the start `L - r` of the second part goes to `e + 3`, and positions up to `e + 1` are fixed. -/
theorem tdx_sig_usedER {L e r : ℕ} (hg : e + 3 + r ≤ L) :
    (∀ x, x ≤ e + 1 → sig (usedER L e r) x = x) ∧
      sig (usedER L e r) (L - r) = e + 3 ∧ sig (usedER L e r) L = e + 3 + r := by
  have hpre : ∀ x, x ≤ e + 1 → sig (usedER L e r) x = x := fun x hx =>
    sig_id_of_used x (fun j hj => usedER_le (by omega))
  have hgap := tdx_sig_gap hg (L - r - 1 - (e + 2)) (by omega)
  rw [show e + 2 + (L - r - 1 - (e + 2)) = L - r - 1 by omega] at hgap
  have hs := sig_succ (used := usedER L e r) (L - r - 1)
  rw [show L - r - 1 + 1 = L - r by omega, hgap, tdx_wt_last hg] at hs
  have htail := tdx_sig_tail hg r le_rfl
  rw [show L - r + r = L by omega] at htail
  exact ⟨hpre, by omega, by omega⟩

#print axioms tdx_sig_usedER
#print axioms tdx_ctcHyp_ER

end Erdos64.Planar.HK.S3.Tree.Shorten
