/-
Erdős Problem 64 for cubic planar graphs: the named input `CnsChainPos` (M-2) of `CnsLarge.lean` is proved (agent M2).
-/
module

public import Erdos64.Planar.Top.CnsLarge
public import Erdos64.Planar.HK.S3.M2ChainCore

/-!
# Chain position, the named input M-2

`m2_cnsChainPos`: `CnsChainPos H n0` holds for every `n0 ≥ 4`, so for `n0 = 72` (faces of length at least `72`) and
for the bridge sizes (`n0 ≤ 12`, `≤ 15`, `≤ 20`). A dart `d` of `f` with `dir H d.symm ≠ 0` has a 3- or 5-face across
it (`dir_sender`); if that face is in `F(c)`, the core `m2_core` (`HK/S3/M2ChainCore.lean`) gives the path position.
The membership of `c` in `Π_f` is not used.
-/

@[expose] public section

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input M-2 (chain position) is PROVED** for every `n0 ≥ 4`. -/
theorem m2_cnsChainPos (H : HK.HKData G) (n0 : ℕ) (h4 : 4 ≤ n0) : CnsChainPos H n0 := by
  intro d₀ hn c _ d hd hdir hg
  have h35 : H.ρ.faceLen (H.ρ.face d.symm) = 3 ∨ H.ρ.faceLen (H.ρ.face d.symm) = 5 := by
    by_contra hc
    rw [not_or] at hc
    exact hdir (dir_sender H d.symm hc.1 hc.2)
  exact HK.S3.Tree.m2_core c (by omega) hd hg h35

#print axioms m2_cnsChainPos

end Erdos64.Planar.Top
