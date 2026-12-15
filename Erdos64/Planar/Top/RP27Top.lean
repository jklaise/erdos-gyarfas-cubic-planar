/-
Erdős Problem 64 for cubic planar graphs: faces of length at least 72, route B, with `CnsRepl27` and `Key27End6`
proved (agent RP27).
-/
module

public import Erdos64.Planar.Top.RP27Repl
public import Erdos64.Planar.Top.L72Top
public import Erdos64.Planar.Top.M3Use

/-!
# Faces of length at least 72 after RP27

`LgiLargeB H` (`Top/LgiLarge.lean`) from `Exc10 H` and T54M's eight per-key inputs `CnsI72Key H k`
(`k ∈ {2, 4, 10, 13, 14, 16, 21, 31}`): the contact pairs are `ctc_contactOK27_all`, M-2 and M-3 are PROVED
(`m23_lgiLargeB`), `CnsRepl27` is `p27_cnsRepl27` and `Key27End6` (input of `l72_cnsI72PiF`) is `p27_key27End6`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree HK.S5 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Faces of length at least 72, route B**: the remaining named inputs are `Exc10` and eight per-key I-72 inputs. -/
theorem p27_lgiLargeB (H : HK.HKData G) (hE : L72.Exc10 H) (h2 : L72.CnsI72Key H 2) (h4 : L72.CnsI72Key H 4)
    (h10 : L72.CnsI72Key H 10) (h13 : L72.CnsI72Key H 13) (h14 : L72.CnsI72Key H 14)
    (h16 : L72.CnsI72Key H 16) (h21 : L72.CnsI72Key H 21) (h31 : L72.CnsI72Key H 31) : LgiLargeB H :=
  m23_lgiLargeB H (Tree.ctc_contactOK27_all H 72) (p27_cnsRepl27 H hE)
    (L72.l72_cnsI72PiF H hE (p27_key27End6 H) h2 h4 h10 h13 h14 h16 h21 h31)

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_lgiLargeB
