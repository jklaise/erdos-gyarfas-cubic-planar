/-
Erdős Problem 64 for cubic planar graphs: placeholder bridges for R3P's fixed target `LcSoundT4` (agent RP27).
-/
module

public import Erdos64.Planar.Top.RP27PlaceT17
public import Erdos64.Planar.L9.LcF4

/-!
# Placeholder bridges, part 6: the target form `LcSoundT4`

R3P's core is proved in the form `L9.LcSoundT4 H` (R3P's `L9/LcF4.lean`, coordinator decision 12-11 06:2x): `LcSoundT`
with the r = 4 condition `lcF4 m c = true` on the certificate.

* `closed_runlT4`, `pair_coreT4`, `pairNA_of_modelT4`: as the `T` versions, with `hS : LcSoundT4 H` and
  `hf4 : lcF4 M c = true` after `hwb`. The FAM2 bridges (`closed_fam2`, MAX9's `closed_fam2_35`) take no core
  hypothesis; their certified pairs come from `pairNA_of_modelT4`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27.Place

open SimpleGraph Finset Erdos64.Planar HK.S3 Erdos64.Planar.L9
open Erdos64.Planar.Top.R10F.Arr17K (Arr getW validArr Realises classOf startOf)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The RUNL placeholder bridge** (form `LcSoundT4`). -/
theorem closed_runlT4 (H : HK.HKData G) (hS : LcSoundT4 H) (a0 : Arr) {W : List ℕ} {g : Guide} {M : LModel}
    {c : LC} (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68) (hkeys : topsKeysOK a0.cls = true)
    (hok : lmOK a0 W = true) (heq : lmOf a0 W g = M) (hwf : lmWF M = true) (hwx : lmWX M = true)
    (hwb : lmWB M = true) (hf4 : lcF4 M c = true) (hfc : M.forcedCh = []) (href : lcRefuted M c = true) :
    R10F.Arr17C.Closed H a0.cls a0.ori a0.gl a0.word := by
  intro D R a hL hE
  obtain ⟨p, hv⟩ := hL.2.1
  have hK : H.ρ.faceLen (H.ρ.face D) = 17 := hL.1.1
  have hR := hL.2.2
  have ha : a = a0 := rp27_arr_eq hfull hlt hE hv
  subst ha
  have hTop := rp27_topsOff hL hkeys
  obtain ⟨X⟩ := lmRealT_of_realises H D R _ W g hK hTop hR hok
  subst heq
  exact hS _ X c hwf hwx hwb (lmWC_lmOf _ W g) (fun q hq => by rw [hfc] at hq; simp at hq) hf4 href

/-- `pair_core` (form `LcSoundT4`). -/
theorem pair_coreT4 (H : HK.HKData G) (hS : LcSoundT4 H) {D : G.Dart} (hK : H.ρ.faceLen (H.ρ.face D) = 17)
    {M : LModel} (Rl : LmRealT H M) {r0 : ℕ} {W : List ℕ}
    (hD : Rl.D = H.ρ.fdart (H.ρ.fdart D r0) (wBase W)) {cert : LC} {i j p q : ℕ} (hwf : lmWF M = true)
    (hwx : lmWX M = true) (hwb : lmWB M = true) (hwc : lmWC M = true) (hf4 : lcF4 M cert = true)
    (hfc : M.forcedCh = [(i, j)]) (href : lcRefuted M cert = true) (hb : wBase W < 17) (hi : i < M.faces.length)
    (hj : j < M.faces.length) (hfi : M.fcp.getD i 0 = relP W p + 1) (hfj : M.fcp.getD j 0 = relP W q + 1)
    (hp : p < 17) (hq : q < 17) :
    ¬ H.FaceAdj (H.ρ.nbr D (r0 + p)) (H.ρ.nbr D (r0 + q)) := by
  intro hadj
  have hFi : H.ρ.face (Rl.Df i) = H.ρ.nbr Rl.D (relP W p) :=
    L9.RP27.l11_face_eq_nbr Rl.toLmRealS.toLmReal hi hfi
  have hFj : H.ρ.face (Rl.Df j) = H.ρ.nbr Rl.D (relP W q) :=
    L9.RP27.l11_face_eq_nbr Rl.toLmRealS.toLmReal hj hfj
  rw [hD, show relP W p = (p + 17 - wBase W) % 17 from rfl, rp27_nbr_rel H D hK hb hp] at hFi
  rw [hD, show relP W q = (q + 17 - wBase W) % 17 from rfl, rp27_nbr_rel H D hK hb hq] at hFj
  refine hS M Rl cert hwf hwx hwb hwc ?_ hf4 href
  intro x hx
  rw [hfc, List.mem_singleton] at hx
  subst hx
  show H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))
  rw [hFi, hFj]
  exact hadj

/-- **A certified pair from the closed facts of its pair model** (form `LcSoundT4`). -/
theorem pairNA_of_modelT4 (H : HK.HKData G) (hS : LcSoundT4 H) (a0 : Arr) {W : List ℕ} {g : Guide}
    {M : LModel} {cert : LC} {i j p q : ℕ} (hkeys : topsKeysOK a0.cls = true) (hok : lmOK a0 W = true)
    (heq : lmOf a0 W g = M) (hwf : lmWF M = true) (hwx : lmWX M = true) (hwb : lmWB M = true)
    (hf4 : lcF4 M cert = true) (hfc : M.forcedCh = [(i, j)]) (href : lcRefuted M cert = true) (hb : wBase W < 17)
    (hi : i < M.faces.length) (hj : j < M.faces.length) (hfi : M.fcp.getD i 0 = relP W p + 1)
    (hfj : M.fcp.getD j 0 = relP W q + 1) (hp : p < 17) (hq : q < 17) : PairNA H a0 (p, q) := by
  intro D R r0 c hK hTop hR
  subst heq
  exact pair_coreT4 H hS hK
    ⟨(rctxOf H D R a0 r0 c hK hTop hR (rp27_cls_lt hkeys)).lmRealS W g hok,
      (rctxOf H D R a0 r0 c hK hTop hR (rp27_cls_lt hkeys)).htopT hok⟩
    rfl hwf hwx hwb (lmWC_lmOf _ W g) hf4 hfc href hb hi hj hfi hfj hp hq

end Erdos64.Planar.Top.RP27.Place

end

#print axioms Erdos64.Planar.Top.RP27.Place.closed_runlT4
#print axioms Erdos64.Planar.Top.RP27.Place.pair_coreT4
#print axioms Erdos64.Planar.Top.RP27.Place.pairNA_of_modelT4
