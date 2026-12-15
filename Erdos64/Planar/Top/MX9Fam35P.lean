/-
Erdős Problem 64 for cubic planar graphs: the FAM2 placeholder bridge with the S35b cluster objects (agent MAX9,
2026-12-11). RP27's `closed_fam2` (`RP27PlaceFam217.lean`) with `famOccurs35` (`MX9Fam35.lean`) in place of T54M's
`famOccurs`, so that the FAM2 families with an S35b cluster object (code 4, values 1, 2, 3) can be closed. The proof is
RP27's, with `famCore35` in place of `famCore`.
-/
module

public import Erdos64.Planar.Top.RP27PlaceFam217
public import Erdos64.Planar.Top.MX9Fam35

/-!
# `closed_fam2_35`

`Closed H a0.cls a0.ori a0.gl a0.word` from `famOccurs35`, RP27's `fam2Kill` and `PairNA` for every certified pair.
`closed_fam2_of_35`: RP27's hypotheses (with T54M's `famOccurs`) give the same conclusion through this bridge.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset Erdos64.Planar HK.S3 Erdos64.Planar.L9 Erdos64.Planar.Top.RP27.Place
open Erdos64.Planar.Top.R10F.Arr17K (Arr getW validArr Realises classOf startOf)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The FAM2 placeholder bridge under `famOccurs35`.** A FAM2 leaf at the full task word of `a0`: its objects
`obs` have occurring pairs of `occ35` (`famOccurs35`), pass the FAM2 kill with the certified pairs `cp`, and every
certified pair is non-adjacent (`PairNA`). Then the leaf is closed. -/
theorem closed_fam2_35 (H : HK.HKData G) (a0 : Arr) (obs : List ℕ) (cp : List (ℕ × ℕ))
    (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68) (hkeys : topsKeysOK a0.cls = true)
    (hocc : famOccurs35 (R10F.Arr17C.slots a0.cls a0.ori a0.gl 0) obs = true)
    (hk : fam2Kill (R10F.Arr17C.slots a0.cls a0.ori a0.gl 0) a0.word obs cp = true)
    (hcp : ∀ pq ∈ cp, PairNA H a0 pq) : R10F.Arr17C.Closed H a0.cls a0.ori a0.gl a0.word := by
  intro D R a hL hE
  obtain ⟨pt, hv⟩ := hL.2.1
  have ha : a = a0 := rp27_arr_eq hfull hlt hE hv
  subst ha
  have hTop := rp27_topsOff hL hkeys
  obtain ⟨r0, c, hR, hW0⟩ := R10F.Arr17C.wordAt_live hL
  have hf : H.ρ.faceLen (H.ρ.face D) = 17 := hL.1.1
  have hW := T54M.wordOK_live hv hW0
  have hSl := T54M.slotOK_live hf hv hR hW0
  obtain ⟨hval, htot, hP⟩ := fam2Kill_facts hk
  refine famCore35 H D R _ hL hR obs hocc hval htot ?_
  refine hP.imp_of_mem fun {o o'} ho ho' h => fun x hx y hy => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h x hx y hy
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with (h4 | h4) | h4
  · obtain ⟨v, hov⟩ := hval o ho
    obtain ⟨v', hov'⟩ := hval o' ho'
    exact T54M.cna_nadj H D hf r0 _ _ hW hSl x y (T54M.objPos_lt hv o v hov x hx)
      (T54M.objPos_lt hv o' v' hov' y hy) h4
  · exact hcp _ h4 D R r0 c hf hTop hR
  · intro hadj
    exact hcp _ h4 D R r0 c hf hTop hR (H.faceAdj_comm hadj)

/-- RP27's hypotheses (T54M's `famOccurs`) also give the leaf through `closed_fam2_35`. -/
theorem closed_fam2_of_35 (H : HK.HKData G) (a0 : Arr) (obs : List ℕ) (cp : List (ℕ × ℕ))
    (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68) (hkeys : topsKeysOK a0.cls = true)
    (hocc : T54M.famOccurs (R10F.Arr17C.slots a0.cls a0.ori a0.gl 0) obs = true)
    (hk : fam2Kill (R10F.Arr17C.slots a0.cls a0.ori a0.gl 0) a0.word obs cp = true)
    (hcp : ∀ pq ∈ cp, PairNA H a0 pq) : R10F.Arr17C.Closed H a0.cls a0.ori a0.gl a0.word :=
  closed_fam2_35 H a0 obs cp hfull hlt hkeys (famOccurs35_of_famOccurs _ obs hocc) hk hcp

end Erdos64.Planar.Top.R10F.Max9

end

#print axioms Erdos64.Planar.Top.R10F.Max9.closed_fam2_35
#print axioms Erdos64.Planar.Top.R10F.Max9.closed_fam2_of_35
