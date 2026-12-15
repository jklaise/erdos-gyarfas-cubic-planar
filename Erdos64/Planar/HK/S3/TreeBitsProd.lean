/-
Erdős Problem 64 for cubic planar graphs: the production form of the bitmask checker (Track S3T).

`pairOKb` is a computable Boolean check of the hypotheses `PairOK`. The check is decidable on concrete
pairs, so it can be run once per pair. `chkTopB_prod` gives the equality of the fast checker with `chkTop`
for a pair that passes the check. `chkTopB_sound` transfers the soundness theorem `chkTop_sound` to the
fast checker.
-/
module

public import Erdos64.Planar.HK.S3.TreeBitsProof
public import Erdos64.Planar.HK.S3.TreeSound

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The computable hypotheses of `PairOK`. -/
def pairOKb (P : Pair) : Bool :=
  decide (0 < P.L) && decide (P.path1.length ≤ P.L) && decide (P.path2.length ≤ P.L) &&
    decide P.path1.Nodup && decide P.path2.Nodup &&
    decide (∀ v ∈ P.path1, v < P.n1) && decide (∀ v ∈ P.path2, v < P.n2) &&
    decide (∀ F ∈ P.faces1, ∀ v ∈ F, v < P.n1) && decide (∀ F ∈ P.faces2, ∀ v ∈ F, v < P.n2) &&
    decide (P.L + P.order.length ≤ 255)

theorem pairOK_of_pairOKb {P : Pair} (h : pairOKb P = true) : PairOK P := by
  simp only [pairOKb, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The production form: the fast checker equals `chkTop` for every pair that passes the check. -/
theorem chkTopB_prod {P : Pair} (h : pairOKb P = true) (c : Cert) :
    chkTopB P c = chkTop P c :=
  chkTopB_eq (pairOK_of_pairOKb h) c

/-- Soundness of the fast checker: a passing tree on a good realization gives `False`. -/
theorem chkTopB_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (c : Cert) (hP : pairOKb P = true) (h : chkTopB P c = true) : False := by
  apply chkTop_sound Rl c
  rw [← chkTopB_prod hP c]
  exact h

end Erdos64.Planar.HK.S3.Tree
