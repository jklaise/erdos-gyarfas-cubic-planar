/-
Erdős Problem 64 for cubic planar graphs: the named input `CnsPathSep` (M-4) of `CnsLarge.lean` is proved (Track LGI).
-/
module

public import Erdos64.Planar.Top.CnsLarge
public import Erdos64.Planar.HK.S3.LgiPathSep

/-!
# Path separation, the named input M-4

`lgi_cnsPathSep`: `CnsPathSep H n0` holds for every `n0 ≥ 4`, so for `n0 = 72` (faces of length at least `72`) and
`n0 = 9` (`BoundMid`). It is `lgi_pathSub` (`HK/S3/LgiPathSep.lean`) with `F(c) = F(c')`. The membership of the two
clusters in `Π_f` is not used.
-/

@[expose] public section

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input M-4 (path separation) is PROVED** for every `n0 ≥ 4`. -/
theorem lgi_cnsPathSep (H : HK.HKData G) (n0 : ℕ) (h4 : 4 ≤ n0) : CnsPathSep H n0 := by
  intro d₀ hn c _ c' _ hfs hx
  exact HK.S3.Tree.lgi_pathSub c c' (by omega) (by rw [hfs]) hx

#print axioms lgi_cnsPathSep

end Erdos64.Planar.Top
