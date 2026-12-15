/-
Erdős Problem 64 for cubic planar graphs: the named inputs of faces of length at least 72 that remain after Track LGI.
-/
module

public import Erdos64.Planar.Top.LgiPathSepTop
public import Erdos64.Planar.Top.LgiCoverFaceTop
public import Erdos64.Planar.HK.S3.LgiFamily

/-!
# The remaining named inputs of the face bound (faces of length at least 72)

Track LGI proves three of the inputs of `CnsLargeA` / `CnsLargeB` (`CnsLarge.lean`):

* M-1 `CnsCoverFace H 72`: `lgi_cnsCoverFace` (every `n0`);
* M-4 `CnsPathSep H 72`: `lgi_cnsPathSep` (every `n0 ≥ 4`);
* the row-only part of the pair input: `Tree.lgi_unprovedOK_of_contact` and `Tree.lgi_unprovedOK27_of_contact`, so the
  pair input is the contact pairs only (`Tree.LgiContactOK`, `Tree.LgiContactOK27`).

`LgiLargeA` and `LgiLargeB` list what is left, and `lgi_cubic_planar_A` / `lgi_cubic_planar_B` give the statement of
`cubic_planar` from them (through `cns_cubic_planar_A` / `cns_cubic_planar_B`).
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The named inputs of faces of length at least `72` left after Track LGI, route A. -/
structure LgiLargeA (H : HK.HKData G) : Prop where
  contact : Tree.LgiContactOK H 72
  chainPos : CnsChainPos H 72
  vs : CnsVsPiF H 72
  i72 : CnsI72PiF H 72

/-- The named inputs of faces of length at least `72` left after Track LGI, route B. -/
structure LgiLargeB (H : HK.HKData G) : Prop where
  contact : Tree.LgiContactOK27 H 72
  repl : CnsRepl27 H
  chainPos : CnsChainPos H 72
  vs : CnsVsPiF H 72
  i72 : CnsI72PiF H 72

theorem lgi_cnsLargeA (H : HK.HKData G) (h : LgiLargeA H) : CnsLargeA H :=
  ⟨Tree.lgi_unprovedOK_of_contact H 72 h.contact, lgi_cnsCoverFace H 72, h.chainPos, h.vs,
    lgi_cnsPathSep H 72 (by norm_num), h.i72⟩

theorem lgi_cnsLargeB (H : HK.HKData G) (h : LgiLargeB H) : CnsLargeB H :=
  ⟨Tree.lgi_unprovedOK27_of_contact H 72 h.contact, h.repl, lgi_cnsCoverFace H 72, h.chainPos, h.vs,
    lgi_cnsPathSep H 72 (by norm_num), h.i72⟩

/-- **`LargeInputsSplit` from the remaining inputs**, route A. -/
theorem lgi_largeInputsSplit_A (H : HK.HKData G) (h : LgiLargeA H) : LargeInputsSplit H :=
  cns_largeInputsSplit_A H (lgi_cnsLargeA H h).pairs (lgi_cnsLargeA H h).coverFace h.chainPos h.vs
    (lgi_cnsLargeA H h).pathSep h.i72

/-- **`LargeInputsSplit` from the remaining inputs**, route B. -/
theorem lgi_largeInputsSplit_B (H : HK.HKData G) (h : LgiLargeB H) : LargeInputsSplit H :=
  cns_largeInputsSplit_B H (lgi_cnsLargeB H h).pairs h.repl (lgi_cnsLargeB H h).coverFace h.chainPos
    h.vs (lgi_cnsLargeB H h).pathSep h.i72

/-- All named inputs of the face bound with R10 left after Track LGI, route A. -/
structure LgiFaceInputsA (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  exc : R10ExcLe H
  large : LgiLargeA H

/-- All named inputs of the face bound with R10 left after Track LGI, route B. -/
structure LgiFaceInputsB (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  exc : R10ExcLe H
  large : LgiLargeB H

/-- The Erdős–Gyárfás conjecture for cubic planar graphs from the inputs left after Track LGI, route A. -/
theorem lgi_cubic_planar_A
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), LgiFaceInputsA H) : Controls.PlanarStatement.{u} :=
  cns_cubic_planar_A fun V _ _ G _ H =>
    ⟨(h V G H).low, (h V G H).rcv, (h V G H).mid, (h V G H).exc, lgi_cnsLargeA H (h V G H).large⟩

/-- The Erdős–Gyárfás conjecture for cubic planar graphs from the inputs left after Track LGI, route B. -/
theorem lgi_cubic_planar_B
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), LgiFaceInputsB H) : Controls.PlanarStatement.{u} :=
  cns_cubic_planar_B fun V _ _ G _ H =>
    ⟨(h V G H).low, (h V G H).rcv, (h V G H).mid, (h V G H).exc, lgi_cnsLargeB H (h V G H).large⟩

#print axioms lgi_cnsLargeA
#print axioms lgi_cnsLargeB
#print axioms lgi_largeInputsSplit_A
#print axioms lgi_largeInputsSplit_B
#print axioms lgi_cubic_planar_A
#print axioms lgi_cubic_planar_B

end Erdos64.Planar.Top
