/-
Erdős Problem 64 for cubic planar graphs: input I-72 (`CnsI72PiF H 72`) from `Exc10`, `Key27End6` and eight named
per-key inputs (agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.L72KeysA
public import Erdos64.Planar.Top.L72KeysB
public import Erdos64.Planar.Top.L72KeysC
public import Erdos64.Planar.Top.L72Key27

/-!
# I-72 at faces of length at least 72

`l72_cnsI72PiF`: the named input `CnsI72PiF H 72` of `Top/CnsLarge.lean` (route A and route B) from exactly these
hypotheses:
* `Exc10 H` (every face of length 10 has R10 excess at most `1/3`; `Top/L72Exc.lean`);
* `Key27End6 H` (key 27: the face next to the 3-row end of the path is not a 6-face; `Top/L72Key27.lean`);
* `CnsI72Key H k` for the eight keys `k = 2, 4, 10, 13, 14, 16, 21, 31` (I-72 for every cluster of that key).
The other 28 keys are PROVED: `l72_i72_tab2` (3, 22, 23, 25, 26, 36), `l72_i72_k*` (1, 5, 6, 7, 8, 9, 11, 12,
15, 17, 18, 19, 20, 24, 28, 29, 30, 33, 34, 35), `l72_i72_k32`, and `l72_i72_k27` (from `Key27End6`).
No hypothesis is `R10ExcLe`, `BoundMidR10`, `LargeInputs`, `LargeInputsR` or `LargeInputsSplit`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input `CnsI72Key H k`** (Table 5.4 with the R10 end weights, for one key; OPEN in Lean for the keys
2, 4, 10, 13, 14, 16, 21, 31). For every face `f` of length at least `72` and every cluster `c ∈ Π_f` of key `k`
(either orientation): `chf H c` plus the even-split R10 weights over the block of `c` is at most `17/18 |P(c)|`
(this is `CnsI72 H d₀ c`). -/
def CnsI72Key (H : HK.HKData G) (k : ℕ) : Prop :=
  ∀ d₀ : G.Dart, 72 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ c ∈ PiF H (H.ρ.face d₀), ∀ m : Bool,
    c.T = Tree.tdxKeyT k m → CnsI72 H d₀ c

/-- **I-72 at faces of length at least 72** (`CnsI72PiF H 72`) from `Exc10`, `Key27End6` and the eight named
per-key inputs. -/
theorem l72_cnsI72PiF (H : HK.HKData G) (hE : Exc10 H) (hK27 : Key27End6 H)
    (h2 : CnsI72Key H 2) (h4 : CnsI72Key H 4) (h10 : CnsI72Key H 10) (h13 : CnsI72Key H 13)
    (h14 : CnsI72Key H 14) (h16 : CnsI72Key H 16) (h21 : CnsI72Key H 21) (h31 : CnsI72Key H 31) :
    CnsI72PiF H 72 := by
  intro d₀ hn c hc
  obtain ⟨k, hk1, hk36, m, hT⟩ := Tree.tdx_type_cases c.T c.mem
  interval_cases k
  · exact l72_i72_k1 H hE d₀ hn c hc m hT
  · exact h2 d₀ hn c hc m hT
  · exact l72_i72_tab2 H hE d₀ hn c hc 3 (by decide) m hT
  · exact h4 d₀ hn c hc m hT
  · exact l72_i72_k5 H hE d₀ hn c hc m hT
  · exact l72_i72_k6 H hE d₀ hn c hc m hT
  · exact l72_i72_k7 H hE d₀ hn c hc m hT
  · exact l72_i72_k8 H hE d₀ hn c hc m hT
  · exact l72_i72_k9 H hE d₀ hn c hc m hT
  · exact h10 d₀ hn c hc m hT
  · exact l72_i72_k11 H hE d₀ hn c hc m hT
  · exact l72_i72_k12 H hE d₀ hn c hc m hT
  · exact h13 d₀ hn c hc m hT
  · exact h14 d₀ hn c hc m hT
  · exact l72_i72_k15 H hE d₀ hn c hc m hT
  · exact h16 d₀ hn c hc m hT
  · exact l72_i72_k17 H hE d₀ hn c hc m hT
  · exact l72_i72_k18 H hE d₀ hn c hc m hT
  · exact l72_i72_k19 H hE d₀ hn c hc m hT
  · exact l72_i72_k20 H hE d₀ hn c hc m hT
  · exact h21 d₀ hn c hc m hT
  · exact l72_i72_tab2 H hE d₀ hn c hc 22 (by decide) m hT
  · exact l72_i72_tab2 H hE d₀ hn c hc 23 (by decide) m hT
  · exact l72_i72_k24 H hE d₀ hn c hc m hT
  · exact l72_i72_tab2 H hE d₀ hn c hc 25 (by decide) m hT
  · exact l72_i72_tab2 H hE d₀ hn c hc 26 (by decide) m hT
  · exact l72_i72_k27 H hE hK27 d₀ hn c hc m hT
  · exact l72_i72_k28 H hE d₀ hn c hc m hT
  · exact l72_i72_k29 H hE d₀ hn c hc m hT
  · exact l72_i72_k30 H hE d₀ hn c hc m hT
  · exact h31 d₀ hn c hc m hT
  · exact l72_i72_k32 H hE d₀ hn c hc m hT
  · exact l72_i72_k33 H hE d₀ hn c hc m hT
  · exact l72_i72_k34 H hE d₀ hn c hc m hT
  · exact l72_i72_k35 H hE d₀ hn c hc m hT
  · exact l72_i72_tab2 H hE d₀ hn c hc 36 (by decide) m hT

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.l72_cnsI72PiF
