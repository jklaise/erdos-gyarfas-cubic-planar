/-
Erdős Problem 64 for cubic planar graphs: the builder gives the stronger realisation `LmRealT`, and built models have
their f-labels on faces (agent R3P, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.LmRealT
public import Erdos64.Planar.L9.LmFacts

/-!
# Proofs for the target `LcSoundT`

* `RCtx.htopT`: a model face without an f-position contains no vertex of `f` (from `fd_top`, `fd_ne_f`: TopsOff).
* `lmRealT_of_realises`: the realisation `LmRealT` of the built model (same hypotheses as `lmReal_of_realises`).
* `dedupL_nodup`, `lmIdx_getD`, `lmWC_lmOf`: every f-label of a built model lies on a model face.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr Realises)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace RCtx

variable {H : HK.HKData G} {D : G.Dart} {a : Arr}

/-- **A model face without an f-position avoids `f`.** -/
theorem htopT (X : RCtx H D a) {W : List ℕ} {g : Guide} (hok : lmOK a W = true) :
    ∀ i < (lmOf a W g).faces.length, (lmOf a W g).fcp.getD i 0 = 0 → ∀ p,
      H.ρ.fvert (X.lmRealS W g hok).D p ∉ H.ρ.faceVerts (H.ρ.face ((X.lmRealS W g hok).Df i)) := by
  intro i hi hfcp p hmem
  rw [faces_length] at hi
  have hdi : (descs a W)[i] ∈ descs a W := List.getElem_mem hi
  have hfi : (lmOf a W g).fcp.getD i 0 = fcpOf a W (descs a W)[i] := by
    rw [lmOf_fcp, getD_eq_getElem' _ _ (by simpa using hi), List.getElem_map]
  rw [hfi] at hfcp
  have hq : fdPos a (descs a W)[i] = none := by
    unfold fcpOf at hfcp
    cases h : fdPos a (descs a W)[i] with
    | none => rfl
    | some q =>
      rw [h] at hfcp
      simp at hfcp
  change H.ρ.fvert (H.ρ.fdart D (wBase W)) p ∈
    H.ρ.faceVerts (H.ρ.face (X.dfOf ((descs a W).getD i default))) at hmem
  rw [fvert_shift, getD_eq_getElem' _ _ hi] at hmem
  rcases faces_at_fvert H D _ hmem with h | h | h
  · exact X.fd_ne_f hok hdi h
  · exact X.fd_top hdi hq _ h
  · exact X.fd_top hdi hq _ h

end RCtx

/-- **The builder gives `LmRealT`** (same hypotheses as `lmReal_of_realises`). -/
theorem lmRealT_of_realises (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr)
    (W : List ℕ) (g : Guide) (hK : H.ρ.faceLen (H.ρ.face D) = 17) (hTop : TopsOff H D R)
    (hR : Realises H D R a) (hok : lmOK a W = true) : Nonempty (LmRealT H (lmOf a W g)) := by
  have hcls : ∀ s < a.cls.length, a.cls.getD s 99 < 23 := fun s hs =>
    (RCtx.slotOK_parts ((lmOK_parts hok).2.1 s hs)).1
  obtain ⟨r, ⟨X⟩⟩ := rctx_of_realises H D R a hK hTop hR hcls
  exact ⟨⟨X.lmRealS W g hok, X.htopT hok⟩⟩

theorem dedupL_nodup {α : Type} [DecidableEq α] : ∀ l : List α, (dedupL l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedupL
    refine List.nodup_cons.2 ⟨?_, (dedupL_nodup xs).filter _⟩
    intro h
    have := (List.mem_filter.1 h).2
    simp at this

theorem lmIdx_getD {names : List Lab} (hnd : names.Nodup) {x : ℕ} (hx : x < names.length) :
    lmIdx names (names.getD x default) = x := by
  have hmem : names.getD x default ∈ names := getD_mem_of_lt' default hx
  obtain ⟨i, hi⟩ := posIn_of_mem hmem
  obtain ⟨h, hv⟩ := posIn_spec hi
  unfold lmIdx
  rw [hi]
  rw [getD_eq_getElem' _ _ hx] at hv
  exact (List.Nodup.getElem_inj_iff hnd).1 hv

/-- **Every f-label of a built model lies on a model face.** -/
theorem lmWC_lmOf (a : Arr) (W : List ℕ) (g : Guide) : lmWC (lmOf a W g) = true := by
  unfold lmWC
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  swap
  · rw [List.all_eq_true]
    intro q hq
    exact decide_eq_true (lmOf_fcp_mem_le a W g q hq)
  rw [List.all_eq_true]
  rintro ⟨x, q⟩ he
  rw [lmOf_fpos] at he
  obtain ⟨p, hmem, -⟩ := RCtx.mem_fposR he
  obtain ⟨hxn, -⟩ := mem_fposOf hmem
  obtain ⟨d, hd, hdl⟩ := RCtx.getD_mem_lmNames hxn
  rw [List.any_eq_true]
  refine ⟨(fdCyc a d).map (lmIdx (lmNames a W)), ?_, ?_⟩
  · rw [lmOf_faces]
    exact List.mem_map.2 ⟨fdCyc a d, List.mem_map.2 ⟨d, hd, rfl⟩, rfl⟩
  · rw [List.contains_iff_mem]
    exact List.mem_map.2 ⟨_, hdl, lmIdx_getD (dedupL_nodup _) hxn⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.lmRealT_of_realises
#print axioms Erdos64.Planar.L9.lmWC_lmOf
