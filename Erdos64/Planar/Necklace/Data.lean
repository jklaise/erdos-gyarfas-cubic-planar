/-
Erdős Problem 64 for cubic planar graphs: the HK data of the necklace graph `N_k` (Track N).
-/
module

public import Erdos64.Planar.HK.Interface
public import Erdos64.Planar.Necklace.PoleFaces
public import Erdos64.Planar.Necklace.Connect
public import Erdos64.Planar.Necklace.Lemma13
public import Erdos64.Planar.Necklace.U7
public import Erdos64.Planar.Map.Consequences

/-!
# The HK data of the necklace

`necklaceData` bundles the rotation system of `necklace R s t k` and the fields of
`Erdos64.Planar.HK.HKData` for it. The hypotheses are those of the top-level Case B: `R` is cubic,
`3`-edge-connected, with a rotation system `ρR` satisfying Euler's formula, `R.Adj s t`, `k ≥ 43`,
and `R` minus `st` has no cycle of length `4, 8, …, 128`.
-/

@[expose] public section

namespace Erdos64.Planar.Necklace

open SimpleGraph Finset Erdos64.Planar

variable {W : Type*} [Fintype W] [DecidableEq W] {R : SimpleGraph W} [DecidableRel R.Adj]
  {s t : W} {k : ℕ} [NeZero k]

omit [Fintype W] [DecidableEq W] [DecidableRel R.Adj] in
/-- An edge of a `3`-edge-connected graph is not a bridge. -/
theorem not_isBridge_dart (h3 : R.IsEdgeConnected 3) (d : R.Dart) : ¬ R.IsBridge d.edge :=
  fun hb => hb.not_isEdgeReachable_two ((h3 d.fst d.snd).anti (by norm_num))

/-- The HK data of the necklace graph. -/
noncomputable def necklaceData (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hst : R.Adj s t) (ρR : RotationSystem R)
    (heuler : Nat.card W + ρR.numFaces = Nat.card R.edgeSet + 2)
    (hRnoU7 : ∀ l : List W, Erdos64.IsCyc (R.deleteEdges {s(s, t)}).Adj l → l.length ∉ HK.U7)
    (hk : 43 ≤ k) : HK.HKData (necklace R s t k) :=
  have hconn : R.Connected := by
    have : Nonempty W := ⟨s⟩
    exact h3.connected (by norm_num)
  have hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm :=
    RotationSystem.face_ne_symm_of_not_isBridge ρR hconn heuler (dst s t hst)
      (not_isBridge_dart h3 _)
  have hRtd : ∀ f : ρR.Face, ρR.TailsDistinct f := fun f =>
    RotationSystem.tailsDistinct_of_cubic_bridgeless ρR hreg hconn heuler
      (fun d => not_isBridge_dart h3 d) f
  { ρ := rotSys (k := k) s t ρR
    cubic := isRegularOfDegree_necklace hreg
    connected := connected_necklace hst hreg h3 (by omega)
    euler := euler_necklace s t hst ρR hbr heuler
    faceCycle := tailsDistinct_necklace s t hst ρR hbr hRtd
    exc := {F1 s t hst ρR, F2 s t hst ρR}
    exc_card := exc_card_necklace s t hst ρR
    exc_len := fun f hf => exc_len_necklace s t hst ρR hreg hbr hk f hf
    lemma13 := fun f g hfg hnorm x y hxy hxf hyf hxg hyg =>
      lemma13_necklace s t hst hreg hconn h3 ρR heuler hbr f g hfg hnorm x y hxy hxf hyf hxg hyg
    sheet := fun v => v.2.val
    sheet_face := fun f hf x hx y hy => sheet_face_necklace s t hst ρR hbr f hf x hx y hy
    factS := fun a b y y' hsh hya hyb hy'a hy'b =>
      factS_necklace hst hreg h3 (by omega) a b y y' (ZMod.val_injective _ hsh) hya hyb hy'a hy'b
    noCut := fun a y y' hya hy'a => noCut_necklace hst hreg h3 (by omega) a y y' hya hy'a
    poleCut := fun a b y y' hya hyb hy'a hy'b hnot z hz => by
      obtain ⟨ha, hb⟩ :=
        poles_of_not_reachable hst hreg h3 (by omega) a b y y' hya hyb hy'a hy'b hnot
      have hmem : z = a ∨ z = b := by simpa using hz
      rcases hmem with h | h
      · rw [h]
        exact ⟨F1 s t hst ρR, Finset.mem_insert_self _ _, F2 s t hst ρR,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), F1_ne_F2 s t hst ρR hbr,
          (pole_mem_faceVerts s t hst ρR hbr a ha).1, (pole_mem_faceVerts s t hst ρR hbr a ha).2⟩
      · rw [h]
        exact ⟨F1 s t hst ρR, Finset.mem_insert_self _ _, F2 s t hst ρR,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), F1_ne_F2 s t hst ρR hbr,
          (pole_mem_faceVerts s t hst ρR hbr b hb).1, (pole_mem_faceVerts s t hst ρR hbr b hb).2⟩
    noU7 := fun l hl => noU7_necklace hst hk hRnoU7 l hl }

end Erdos64.Planar.Necklace
