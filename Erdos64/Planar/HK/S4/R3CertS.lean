/-
Erdős Problem 64 for cubic planar graphs: shortened (all-k) R3 runs, Boolean part (agent R3P).
-/
module

public import Erdos64.Planar.HK.S4.R3Cert

/-!
# Shortened R3 runs: Boolean part

A shortened run is an `RCert` run at a shortened face length `K` and placement `a`; it stands for every real
configuration whose two-gap shortening (`TreeShorten.sig` of the used set: both paths and the contact positions) is
`(K, a)`. Its tree must use the transferable leaf kinds only (`rOK`): `XCert` subtrees with `xOK3`, `dl`, `acc`,
`wl2`; no `t1f` (free f-positions do not transfer through a compressed gap) and no `h235` (it may read the face `f`,
whose length changes).

Classes: for an orientation `o` and capped gaps `g1, g2 ≤ 2` the class `(o, g1, g2)` needs, for every pair of
contact offsets `t1 + t2 ≤ 4 B` (`B = ctcC k1 + ctcC k2`, the number of contact faces), a run at
`K = m1 + m2 + g1 + g2 + t1 + t2` and `a = m1 + g1 + t1` (`sClassOK`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3

mutual
/-- The transferable leaf kinds of a shortened run. -/
def rOK : RCert → Bool
  | .node ch => rOKs ch
  | .nodeR _ ch => rOKs ch
  | .x c => Shorten.xOK3 c
  | .dl _ _ _ _ _ _ _ => true
  | .acc => true
  | .t1f _ => false
  | .wl2 _ _ _ _ _ _ _ => true
  | .h235 _ _ _ _ => false

/-- The transferable leaf kinds for a list of children. -/
def rOKs : List RCert → Bool
  | [] => true
  | c :: cs => rOK c && rOKs cs
end

/-- One shortened run: orientation `o`, shortened length `K`, shortened placement `a`, decision order, no-contact
list, tree. -/
structure SRun where
  o : ℕ
  K : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  nc : List ((ℕ × ℕ) × (ℕ × ℕ))
  tree : RCert

/-- The check of one shortened run of the ordered key pair `(k1, k2)`: the tree check at `(K, a)` and `rOK`. -/
def sRunChk (k1 k2 : ℕ) (r : SRun) : Bool :=
  chkTopR true (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) r.K r.a r.order) r.nc r.tree && rOK r.tree

/-- The number of contact faces of key `k`: the length of `ctcTF k` (`HK/S3/CtcCov.lean`), restated here so that
the certificate modules need not import the CTC soundness chain; the equality is checked per pair (`decide`). -/
def r3TFlen (k : ℕ) : ℕ :=
  if k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 36 then 1 else if k = 27 then 1 else if k = 26 then 2
  else if k = 25 then 3 else 0

/-- The number of contact faces of the pair. -/
def r3B (k1 k2 : ℕ) : ℕ := r3TFlen k1 + r3TFlen k2

/-- The list has a shortened run with orientation `o`, length `K` and placement `a`. -/
def sHasRun (runs : List SRun) (o K a : ℕ) : Bool :=
  runs.any fun r => r.o == o && r.K == K && r.a == a

theorem sHasRun_spec {runs : List SRun} {o K a : ℕ} (h : sHasRun runs o K a = true) :
    ∃ r ∈ runs, r.o = o ∧ r.K = K ∧ r.a = a := by
  unfold sHasRun at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨r, hr, hp.1.1, hp.1.2, hp.2⟩

/-- The class `(o, g1, g2)` is covered: a run for every pair of contact offsets `t1 + t2 ≤ 4 B`. -/
def sClassOK (k1 k2 o g1 g2 : ℕ) (runs : List SRun) : Bool :=
  (List.range (4 * r3B k1 k2 + 1)).all fun t1 =>
    (List.range (4 * r3B k1 k2 + 1 - t1)).all fun t2 =>
      sHasRun runs o (tdxM k1 + tdxM k2 + g1 + g2 + t1 + t2) (tdxM k1 + g1 + t1)

theorem sClassOK_spec {k1 k2 o g1 g2 : ℕ} {runs : List SRun} (h : sClassOK k1 k2 o g1 g2 runs = true)
    {t1 t2 : ℕ} (ht : t1 + t2 ≤ 4 * r3B k1 k2) :
    ∃ r ∈ runs, r.o = o ∧ r.K = tdxM k1 + tdxM k2 + g1 + g2 + t1 + t2 ∧ r.a = tdxM k1 + g1 + t1 := by
  apply sHasRun_spec
  unfold sClassOK at h
  have h1 := List.all_eq_true.1 h t1 (List.mem_range.2 (by omega))
  exact List.all_eq_true.1 h1 t2 (List.mem_range.2 (by omega))

/-- Every class `(o, g1, g2)` with `o < 4`, `g1, g2 ≤ 2` is covered (the pairs without open classes). -/
def sCoverAll (k1 k2 : ℕ) (runs : List SRun) : Bool :=
  (List.range 4).all fun o => (List.range 3).all fun g1 => (List.range 3).all fun g2 =>
    sClassOK k1 k2 o g1 g2 runs

theorem sCoverAll_spec {k1 k2 : ℕ} {runs : List SRun} (h : sCoverAll k1 k2 runs = true) {o g1 g2 : ℕ}
    (ho : o < 4) (hg1 : g1 ≤ 2) (hg2 : g2 ≤ 2) : sClassOK k1 k2 o g1 g2 runs = true := by
  unfold sCoverAll at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 g1 (List.mem_range.2 (by omega))
  exact List.all_eq_true.1 h2 g2 (List.mem_range.2 (by omega))

/-- The mixed cover at one length `n`: every P-disjoint placement has its capped class in `cls` (each covered by
shortened runs, checked separately with `sClassOK`) or an exact run in `runsX`. -/
def r3CoverMix (k1 k2 n : ℕ) (cls : List (ℕ × ℕ × ℕ)) (runsX : List RRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range n).all fun a =>
      !(decide (tdxM k1 ≤ a) && decide (a + tdxM k2 ≤ n)) ||
        cls.contains (o, min (a - tdxM k1) 2, min (n - a - tdxM k2) 2) ||
        runsX.any (fun r => r.o == o && r.a == a)

theorem r3CoverMix_spec {k1 k2 n : ℕ} {cls : List (ℕ × ℕ × ℕ)} {runsX : List RRun}
    (h : r3CoverMix k1 k2 n cls runsX = true) (o : ℕ) (ho : o < 4) (a : ℕ) (ha1 : tdxM k1 ≤ a)
    (ha2 : a + tdxM k2 ≤ n) (han : a < n) :
    (o, min (a - tdxM k1) 2, min (n - a - tdxM k2) 2) ∈ cls ∨ ∃ r ∈ runsX, r.o = o ∧ r.a = a := by
  unfold r3CoverMix at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 a (List.mem_range.2 han)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ((h2 | h2) | h2) | ⟨r, hr, hro, hra⟩
  · omega
  · omega
  · exact Or.inl h2
  · exact Or.inr ⟨r, hr, hro, hra⟩

end Erdos64.Planar.HK.S3.Tree

end
