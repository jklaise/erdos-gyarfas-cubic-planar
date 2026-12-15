/-
Erdős Problem 64 for cubic planar graphs: the HK items of `HK/S2/BaseItems.lean` as an `HKItems` instance
(Track S3L). This module imports both the S2 item chain and the S3 leaf chain. The two chains share no
declaration name since `ClusterExample.fvert_mem_faceVerts` was renamed to `fvert_mem_faceVerts_ex`.
-/
module

public import Erdos64.Planar.HK.S2.BaseItems
public import Erdos64.Planar.HK.S3.TreeX

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The HK items of `HK/S2/BaseItems.lean` (item23_one, item23_two, item23_three, item22_one, item22_two)
as an `HKItems` instance. -/
theorem hkItemsOf (H : HK.HKData G) : HKItems H where
  i23_one := fun f g hf hg hfg => H.item23_one f g hf hg hfg
  i23_two := fun f g hf hg hfg => H.item23_two f g hf hg hfg
  i23_three := fun f g h hf6 hg3 hh3 hfg hfh => H.item23_three f g h hf6 hg3 hh3 hfg hfh
  i22_one := fun n m hm2 hm7 f hinj htree => H.item22_one n m hm2 hm7 f hinj htree
  i22_two := fun d => H.item22_two 3 (by norm_num) (by norm_num) d

#print axioms hkItemsOf

end Erdos64.Planar.HK.S3.Tree
