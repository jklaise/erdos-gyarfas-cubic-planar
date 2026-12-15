/-
Erdős Problem 64 for cubic planar graphs: the chain faces of the clusters of the size-17 model (agent R10F,
2026-12-10). First brick of the MAX pilot and of the word realisation at chain positions: for the 20 keys of the
classes of the model, every path edge lies on a type face of the row size (`S1315.rowChkP`), so the face across the
path edge `k` of a cluster has the row size `k` of its type (`S1315.nbr_len_row`).
-/
module

public import Erdos64.Planar.Top.S1315Spoke
public import Erdos64.Planar.Top.R10FGapCover

/-!
# Chain faces at 17

* `keys17`: the keys of the 23 classes (`codeOfKey`; key 1 = classes 0-2, key 2 = classes 3-4).
* `rowChk17`: `S1315.rowChkP` for these keys, both orientations (`decide +kernel`).
* `nbr_len_row17`: for a cluster with a key in `keys17`, `|nbr c.d₀ k| = c.T.rowSizes[k]` on the path edges.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S3 Erdos64.Planar.Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The keys of the classes of the size-17 model. -/
def keys17 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 21, 24, 25, 26, 31, 32]

/-- Every path edge of a type of the model lies on a type face of the row size. -/
theorem rowChk17 : ∀ k ∈ keys17, ∀ m : Bool, S1315.rowChkP (Tree.tdxKeyT k m) := by
  decide +kernel

/-- **Chain faces at 17**: for a cluster with a key of the model, the face across the path edge `k` has the row size
`k` of the type. -/
theorem nbr_len_row17 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hk : keyOf c ∈ keys17) (k : ℕ)
    (hk1 : k + 1 < c.T.path.length) : H.ρ.faceLen (H.ρ.nbr c.d₀ k) = c.T.rowSizes.getD k 0 := by
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  have hchk : S1315.rowChkP c.T := by
    rw [hm]
    exact rowChk17 _ hk m
  exact S1315.nbr_len_row c hchk k hk1

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.rowChk17
#print axioms Erdos64.Planar.Top.R10F.Arr17C.nbr_len_row17
