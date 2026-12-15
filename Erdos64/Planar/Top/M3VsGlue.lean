/-
Erdős Problem 64 for cubic planar graphs: the named input M-3 (`CnsVsPiF`) from its part (b) (agent M3).
-/
module

public import Erdos64.Planar.Top.CnsLarge
public import Erdos64.Planar.HK.S5.BookHvs
public import Erdos64.Planar.HK.S3.M3aNoThree

/-!
# M-3 from its part (b)

`CnsVsPiF H n0` ([HK] 5.3(2), contrapositive) says: a vertex `v = d.fst` of `f` on no path of a cluster of `Π_f`
sends at most `1/3` to `f`, counting the link that it forwards. It splits into two parts.

* (a) No `3`-face at `v` (PROVED, `Tree.m3a_no_three`, agent M2). Then Rule 15 gives the own amount `1/3`
  (`ownAmt_of_no_three`).
* (b) No link enters `f` at `v`: `lnk H (rot d).symm = 0`. This is the named `Prop` `M3bPiF H n0` here.

`m3_cnsVsPiF_of_b`: `M3bPiF H n0` gives `CnsVsPiF H n0` for every `n0 ≥ 4`. This is the proof of
`hvs_of_no_three_and_no_link` (`HK/S5/BookHvs.lean`) with `Π_f` in place of the finite set `R`.
-/

@[expose] public section

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **M-3 (b)** in `Π_f` form ([HK] 5.3(2) for links): no link enters `f` at a vertex of `f` that lies on no
path of a cluster of `Π_f`. -/
def M3bPiF (H : HK.HKData G) (n0 : ℕ) : Prop :=
  ∀ d₀ : G.Dart, n0 ≤ H.ρ.faceLen (H.ρ.face d₀) → ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ →
    (∀ c ∈ PiF H (H.ρ.face d₀), d.fst ∉ c.pathVerts) → lnk H (H.ρ.rot d).symm = 0

/-- **The glue of M-3.** Part (a) is proved (`m3a_no_three`); with part (b) the named input `CnsVsPiF` follows. -/
theorem m3_cnsVsPiF_of_b (H : HK.HKData G) (n0 : ℕ) (h4 : 4 ≤ n0) (hb : M3bPiF H n0) :
    CnsVsPiF H n0 := by
  intro d₀ hn d hd hoff
  have h4' : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := le_trans h4 hn
  obtain ⟨h1, h2⟩ := Erdos64.Planar.HK.S3.Tree.m3a_no_three H d₀ h4' d hd hoff
  have h0 : H.ρ.faceLen (H.ρ.face d) ≠ 3 := by
    rw [hd]
    omega
  linarith [ownAmt_of_no_three H d h0 h1 h2, hb d₀ hn d hd hoff]

#print axioms m3_cnsVsPiF_of_b

end Erdos64.Planar.Top
