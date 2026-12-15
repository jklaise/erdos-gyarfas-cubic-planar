/-
Erdős Problem 64 for cubic planar graphs: overlap pairs at one face length from `RCert` runs (agent R3P).
-/
module

public import Erdos64.Planar.HK.S4.R3Sound
public import Erdos64.Planar.Top.S14CtcAt

/-!
# Overlap pairs from `RCert` runs

`S14.ctc_pairAt_of_runs` gives `TdxPairAt H n k1 k2` from `CCert` runs. This is the same statement from `RCert`
runs checked with `ac = false` (no accepting leaf), so that the overlap runs can use the leaves of `RCert`, in
particular `t1f` (T1 with free f-positions, sound at exact length). Intended use: S2024's `(27,27)` at `21`, whose
open classes close with 16- and 32-cycles through f-positions that no type vertex occupies.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R3P

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- One overlap run with an `RCert` tree: orientation, length, placement, order, no-contact list, tree. -/
structure ORun where
  o : ℕ
  K : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  nc : List ((ℕ × ℕ) × (ℕ × ℕ))
  tree : RCert

/-- The check of one overlap run (no accepting leaf). -/
def oRunChk (k1 k2 : ℕ) (r : ORun) : Bool :=
  chkTopR false (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) r.K r.a r.order) r.nc r.tree

/-- The overlap cover at the single length `n` (as `S14.ctcCoverAt`). -/
def oCoverAt (k1 k2 n : ℕ) (runs : List ORun) : Bool :=
  (List.range 4).all fun o =>
    (List.range n).all fun a' =>
      (decide (tdxM k1 ≤ a') && decide (a' + tdxM k2 ≤ n)) || ctcRigClass k1 k2 o a' ||
        runs.any fun r => r.o == o && r.K == n && r.a == a'

theorem oCoverAt_spec {k1 k2 n : ℕ} {runs : List ORun} (h : oCoverAt k1 k2 n runs = true)
    (o : ℕ) (ho : o < 4) (a : ℕ) (haK : a < n) (hov : a < tdxM k1 ∨ n < a + tdxM k2)
    (hnr : ctcRigClass k1 k2 o a = false) : ∃ r ∈ runs, r.o = o ∧ r.K = n ∧ r.a = a := by
  unfold oCoverAt at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h3' := List.all_eq_true.1 h1 a (List.mem_range.2 haK)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h3'
  rcases h3' with (⟨h3a, h3b⟩ | h3') | ⟨r, hr, ⟨hro, hrK⟩, hra⟩
  · omega
  · rw [hnr] at h3'
    exact absurd h3' (by decide)
  · exact ⟨r, hr, hro, hrK, hra⟩

/-- **Overlap pairs at one length from `RCert` runs** (copy of `S14.ctc_pairAt_of_runs` with `RCert`). -/
theorem r_pairAt_of_runs (H : HK.HKData G) (n k1 k2 : ℕ) (runs : List ORun)
    (hok : runs.all (oRunChk k1 k2) = true) (hcov : oCoverAt k1 k2 n runs = true)
    (hdat : ctcPairData k1 k2 = true) (h128 : n ≤ 128) : TdxPairAt H n k1 k2 := by
  intro f c1 c2 o a ho hc1 hc2 hL haL hov hd hPi1 hPi2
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
    obtain ⟨rr, hrr, hro, hrK, hra⟩ := oCoverAt_spec hcov o ho a haL hov hnr
    have hck := List.all_eq_true.1 hok rr hrr
    unfold oRunChk at hck
    rw [hro, hrK, hra] at hck
    have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
    have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
    exact chkTopR_false_pi2 c1 c2 n a rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc rr.tree
      (by rw [hc1, hc2]; exact hck)

end Erdos64.Planar.Top.R3P

end

#print axioms Erdos64.Planar.Top.R3P.r_pairAt_of_runs
