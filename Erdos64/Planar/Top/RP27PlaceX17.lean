/-
Erdős Problem 64 for cubic planar graphs: placeholder bridges with the hypothesis `lmWX` (agent RP27).
-/
module

public import Erdos64.Planar.Top.RP27PlaceFam217
public import Erdos64.Planar.L9.LcCode

/-!
# Placeholder bridges, part 3: the target form `LcSoundSX`

R3P proves the core in the form `LcSoundSX H`: `LcSoundS H` with the one more hypothesis `lmWX m = true` (at most 16
faces, fewer than 128 labels, every positioned face carries the f-labels of its f-edge; every production module
`L9/P/Mnnnnn` proves `wx : lmWX M = true`).

* `LcSoundSX` (the target statement of R3P's core), `lcSoundSX_of_S` (from `LcSoundS`).
* `closed_runlX`, `pair_coreX`, `pairNA_of_modelX`: `closed_runl`, `pair_core`, `pairNA_of_model` with `hS : LcSoundSX H`
  and `hwx : lmWX M = true`. `closed_fam2` takes no core hypothesis (its certified pairs come as `PairNA`), so it is
  used as it is, with `pairNA_of_modelX` for the pairs.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27.Place

open SimpleGraph Finset Erdos64.Planar HK.S3 Erdos64.Planar.L9
open Erdos64.Planar.Top.R10F.Arr17K (Arr getW validArr Realises classOf startOf)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The target statement of R3P's core** (`LcSoundS` with `lmWX m = true`). -/
def LcSoundSX (H : HK.HKData G) : Prop :=
  ∀ (m : LModel) (Rl : LmRealS H m) (c : LC), lmWF m = true → lmWX m = true →
    (∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2))) → lcRefuted m c = true → False

theorem lcSoundSX_of_S {H : HK.HKData G} (hS : LcSoundS H) : LcSoundSX H :=
  fun m Rl c hwf _ hf hc => hS m Rl c hwf hf hc

/-- **The RUNL placeholder bridge** (form `LcSoundSX`). -/
theorem closed_runlX (H : HK.HKData G) (hS : LcSoundSX H) (a0 : Arr) {W : List ℕ} {g : Guide} {M : LModel}
    {c : LC} (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68) (hkeys : topsKeysOK a0.cls = true)
    (hok : lmOK a0 W = true) (heq : lmOf a0 W g = M) (hwf : lmWF M = true) (hwx : lmWX M = true)
    (hfc : M.forcedCh = []) (href : lcRefuted M c = true) : R10F.Arr17C.Closed H a0.cls a0.ori a0.gl a0.word := by
  intro D R a hL hE
  obtain ⟨p, hv⟩ := hL.2.1
  have hK : H.ρ.faceLen (H.ρ.face D) = 17 := hL.1.1
  have hR := hL.2.2
  have ha : a = a0 := rp27_arr_eq hfull hlt hE hv
  subst ha
  have hTop := rp27_topsOff hL hkeys
  obtain ⟨X⟩ := lmReal_of_realises H D R _ W g hK hTop hR hok
  subst heq
  exact hS _ X c hwf hwx (fun q hq => by rw [hfc] at hq; simp at hq) href

/-- `pair_core` (form `LcSoundSX`). -/
theorem pair_coreX (H : HK.HKData G) (hS : LcSoundSX H) {D : G.Dart} (hK : H.ρ.faceLen (H.ρ.face D) = 17)
    {M : LModel} (Rl : LmRealS H M) {r0 : ℕ} {W : List ℕ}
    (hD : Rl.D = H.ρ.fdart (H.ρ.fdart D r0) (wBase W)) {cert : LC} {i j p q : ℕ} (hwf : lmWF M = true)
    (hwx : lmWX M = true) (hfc : M.forcedCh = [(i, j)]) (href : lcRefuted M cert = true) (hb : wBase W < 17)
    (hi : i < M.faces.length) (hj : j < M.faces.length) (hfi : M.fcp.getD i 0 = relP W p + 1)
    (hfj : M.fcp.getD j 0 = relP W q + 1) (hp : p < 17) (hq : q < 17) :
    ¬ H.FaceAdj (H.ρ.nbr D (r0 + p)) (H.ρ.nbr D (r0 + q)) := by
  intro hadj
  have hFi : H.ρ.face (Rl.Df i) = H.ρ.nbr Rl.D (relP W p) := L9.RP27.l11_face_eq_nbr Rl.toLmReal hi hfi
  have hFj : H.ρ.face (Rl.Df j) = H.ρ.nbr Rl.D (relP W q) := L9.RP27.l11_face_eq_nbr Rl.toLmReal hj hfj
  rw [hD, show relP W p = (p + 17 - wBase W) % 17 from rfl, rp27_nbr_rel H D hK hb hp] at hFi
  rw [hD, show relP W q = (q + 17 - wBase W) % 17 from rfl, rp27_nbr_rel H D hK hb hq] at hFj
  apply hS M Rl cert hwf hwx _ href
  intro x hx
  rw [hfc, List.mem_singleton] at hx
  subst hx
  show H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))
  rw [hFi, hFj]
  exact hadj

/-- **A certified pair from the closed facts of its pair model** (form `LcSoundSX`). -/
theorem pairNA_of_modelX (H : HK.HKData G) (hS : LcSoundSX H) (a0 : Arr) {W : List ℕ} {g : Guide}
    {M : LModel} {cert : LC} {i j p q : ℕ} (hkeys : topsKeysOK a0.cls = true) (hok : lmOK a0 W = true)
    (heq : lmOf a0 W g = M) (hwf : lmWF M = true) (hwx : lmWX M = true) (hfc : M.forcedCh = [(i, j)])
    (href : lcRefuted M cert = true) (hb : wBase W < 17) (hi : i < M.faces.length) (hj : j < M.faces.length)
    (hfi : M.fcp.getD i 0 = relP W p + 1) (hfj : M.fcp.getD j 0 = relP W q + 1) (hp : p < 17) (hq : q < 17) :
    PairNA H a0 (p, q) := by
  intro D R r0 c hK hTop hR
  subst heq
  exact pair_coreX H hS hK ((rctxOf H D R a0 r0 c hK hTop hR (rp27_cls_lt hkeys)).lmRealS W g hok) rfl hwf hwx
    hfc href hb hi hj hfi hfj hp hq

end Erdos64.Planar.Top.RP27.Place

end

#print axioms Erdos64.Planar.Top.RP27.Place.lcSoundSX_of_S
#print axioms Erdos64.Planar.Top.RP27.Place.closed_runlX
#print axioms Erdos64.Planar.Top.RP27.Place.pairNA_of_modelX
