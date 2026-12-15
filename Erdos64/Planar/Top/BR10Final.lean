/-
Erdős Problem 64 for cubic planar graphs: the final glue of `BoundMidR10` (faces of length 25 to 71 under R10) with
the smallest set of named inputs (agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Top4
public import Erdos64.Planar.Top.RP27BndP
public import Erdos64.Planar.Top.T54MBR10

/-!
# `BoundMidR10` with the PROVED inputs filled in

`br10_boundMidR10_4` (`BR10Top4.lean`) with these inputs filled in from PROVED theorems:
* RP27: `p27_pair27_step1` (the (27,27) pairs at 25..31 and 50..63), `p27_repl27Fam`, `p27_repl27BndA` (`uA = 11/6`,
  raised to `2` by `repl27BndA_mono`), `p27_repl27BndP` (`uP = 13/3`), all at `n ≥ 12`;
* T54M: `t54m_h16`, `t54m_h21` (keys 16 and 21 at the face length 33);
* BR10: `br10_key1R10` (inside `br10_mid2`).

The remaining named inputs (`br10_boundMidR10_final`): `Exc10 H`; `R3PairsAt H n` at 25..31 and 57..63;
`R3PairsNSAt H n`, `ClsRoutesAt H n` and `TripleExclAt H n` at 33..56 and 65..71; and the non-local R10 end tables
(`br10vmNL<n>` at 33..36 and 69, `br10vm<n>` at 37..39, 65..68, 70, 71).
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The sizes 25..71 of `BoundMidR10` under R10, final form**: `br10_mid4` with the (27,27) inputs of RP27 and
the key-16/21 inputs of T54M filled in. -/
theorem br10_mid_final (H : HK.HKData G) (hE : Exc10 H)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hNS : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → R3PairsNSAt H n)
    (hCls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → ClsRoutesAt H n)
    (hTri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → TripleExclAt H n)
    (hEnd33 : R10EndAt H 33 br10vmNL33) (hEnd34 : R10EndAt H 34 br10vmNL34)
    (hEnd35 : R10EndAt H 35 br10vmNL35) (hEnd36 : R10EndAt H 36 br10vmNL36)
    (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39)
    (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67)
    (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vmNL69) (hEnd70 : R10EndAt H 70 br10vm70)
    (hEnd71 : R10EndAt H 71 br10vm71) :
    ∀ n, 25 ≤ n → n ≤ 71 → BoundMidR10At H n :=
  br10_mid4 H hE (RP27.p27_pair27_step1 H) hR3 hNS hCls hTri
    (fun n hn => RP27.p27_repl27Fam H n (by omega))
    (fun n hn => repl27BndA_mono H n (by norm_num) (RP27.p27_repl27BndA H hE n (by omega)))
    (fun n hn => RP27.p27_repl27BndP H hE n (by omega))
    hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39 hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71
    (T54M.t54m_h16 H) (T54M.t54m_h21 H)

/-- **`BoundMidR10 H`, final form**, from `Exc10`, the R3 pairs, the Form B inputs and the non-local R10 end
tables. -/
theorem br10_boundMidR10_final (H : HK.HKData G) (hE : Exc10 H)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hNS : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → R3PairsNSAt H n)
    (hCls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → ClsRoutesAt H n)
    (hTri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → TripleExclAt H n)
    (hEnd33 : R10EndAt H 33 br10vmNL33) (hEnd34 : R10EndAt H 34 br10vmNL34)
    (hEnd35 : R10EndAt H 35 br10vmNL35) (hEnd36 : R10EndAt H 36 br10vmNL36)
    (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39)
    (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67)
    (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vmNL69) (hEnd70 : R10EndAt H 70 br10vm70)
    (hEnd71 : R10EndAt H 71 br10vm71) :
    BoundMidR10 H :=
  boundMidR10_of_at H (br10_mid_final H hE hR3 hNS hCls hTri hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39
    hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71)

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.br10_mid_final
#print axioms Erdos64.Planar.Top.BR10.br10_boundMidR10_final
