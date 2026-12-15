/-
Erdős Problem 64 for cubic planar graphs: placeholder bridges into R10F's `Closed` obligations, part 2 (FAM2) (agent
RP27).
-/
module

public import Erdos64.Planar.Top.RP27PlaceRunl17
public import Erdos64.Planar.Top.RP27L11Bridge
public import Erdos64.Planar.Top.T54M22FamCore

/-!
# Placeholder bridges, part 2: FAM2 leaves

A FAM2 kill is a FAM kill (T54M's `famCore`) in which some cross pairs of positions are not CNA by S17B's rule
(`cnaQ`) but certified by a pair model: a local model with the one forced chord `(i, j)` between the model faces at the
two positions, and an accepted certificate. `LcSoundS` (R3P's `lcSoundPair_of`, over `LmRealS`) then makes the two
faces non-adjacent.

* `rctxOf`: R3P's `RCtx` at the dart `fdart D r0` from `RealisesWith` with the explicit offset `r0` (the body of R3P's
  `rctx_of_realises`); the model dart of `(rctxOf …).lmRealS W g hok` is `fdart (fdart D r0) (wBase W)`.
* `pair_core`: the forced chord of an accepted pair model, at the f-positions `relP W p`, `relP W q`, gives
  `¬ FaceAdj (nbr D (r0 + p)) (nbr D (r0 + q))` (`l11_face_eq_nbr`, `rp27_nbr_rel`).
* `PairNA`, `pairNA_of_model`: the pair statement for every realisation of the literal arrangement `a0`, from the
  closed facts of the pair model (as in `L9/LcPilotD.lean`).
* `fam2Kill`: `famKill` with the pair test `cnaQ ∨ (p, q) ∈ cp ∨ (q, p) ∈ cp`; `fam2Kill_facts`.
* **`closed_fam2`**: `Closed H a0.cls a0.ori a0.gl a0.word` from `famOccurs`, `fam2Kill` and `PairNA` for every
  certified pair (`famCore`, with `cna_nadj` for the CNA pairs).
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27.Place

open SimpleGraph Finset Erdos64.Planar HK.S3 Erdos64.Planar.L9
open Erdos64.Planar.Top.R10F.Arr17K (Arr getW validArr Realises classOf startOf)
open Erdos64.Planar.Top.Brg (keyOf mirOf mirOf_spec)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The model context from `RealisesWith` -/

/-- R3P's `RCtx` at the dart `fdart D r0` from a realisation with the offset `r0` and the slot map `c`. -/
noncomputable def rctxOf (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (r0 : ℕ)
    (c : ℕ → Cluster H (H.ρ.face D)) (hK : H.ρ.faceLen (H.ρ.face D) = 17) (hTop : TopsOff H D R)
    (hR : R10F.Arr17C.RealisesWith H D R a r0 c) (hcls : ∀ s < a.cls.length, a.cls.getD s 99 < 23) :
    RCtx H (H.ρ.fdart D r0) a where
  f := H.ρ.face D
  hf := H.ρ.face_fdart D r0
  c := c
  hK := by
    rw [H.ρ.face_fdart]
    exact hK
  hT := by
    intro s hs
    obtain ⟨hcl, hmir, -⟩ := hR.2.2.2.1 s hs
    rw [mirOf_spec (c s), keyOf_eq (c s) (by rw [hcl]; exact hcls s hs), hcl, hmir]
    rfl
  hd := by
    intro s hs
    obtain ⟨-, -, hd0⟩ := hR.2.2.2.1 s hs
    rw [hd0, HK.S3.fdart_fdart H D r0 (startOf a s), Nat.add_comm]
  hgap := by
    intro j hj hg
    have e : H.ρ.nbr (H.ρ.fdart D r0) j = H.ρ.nbr D (r0 + j) := by
      unfold RotationSystem.nbr
      rw [HK.S3.fdart_fdart H D r0 j, Nat.add_comm]
    rw [e]
    exact hR.2.2.2.2 j hj (by simpa [isGapPos] using hg)
  htop := by
    intro s hs m hm hmr j
    have e : H.ρ.nbr (H.ρ.fdart D r0) j = H.ρ.nbr D (j + r0) := by
      unfold RotationSystem.nbr
      rw [HK.S3.fdart_fdart H D r0 j]
    rw [e]
    unfold cdart
    rw [dif_pos hm]
    exact hTop (c s) (hR.1 s hs) ⟨m, hm⟩ hmr (j + r0)

/-- The face across the f-edge at the model position `relP W x` of the model dart `fdart (fdart D r0) b`. -/
theorem rp27_nbr_rel (H : HK.HKData G) (D : G.Dart) (hK : H.ρ.faceLen (H.ρ.face D) = 17) {r0 b x : ℕ}
    (hb : b < 17) (hx : x < 17) :
    H.ρ.nbr (H.ρ.fdart (H.ρ.fdart D r0) b) ((x + 17 - b) % 17) = H.ρ.nbr D (r0 + x) := by
  unfold RotationSystem.nbr
  rw [HK.S3.fdart_fdart H (H.ρ.fdart D r0) b, HK.S3.fdart_fdart H D r0]
  rcases Nat.lt_or_ge x b with h | h
  · rw [show (x + 17 - b) % 17 + b + r0 = r0 + x + 17 by omega, ← hK, H.ρ.fdart_add_faceLen]
  · rw [show (x + 17 - b) % 17 + b + r0 = r0 + x by omega]

/-- The class codes of a template that passes `topsKeysOK` are below 23. -/
theorem rp27_cls_lt {a : Arr} (hkeys : topsKeysOK a.cls = true) : ∀ s < a.cls.length, a.cls.getD s 99 < 23 := by
  intro s hs
  have hmem : a.cls.getD s 99 ∈ a.cls := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
    exact List.getElem_mem hs
  have hk := List.all_eq_true.1 hkeys _ hmem
  rw [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact hk.1

/-! ### Pair models -/

/-- **The forced chord of an accepted pair model** joins the faces across the f-edges at `r0 + p` and `r0 + q`, so
these faces are not adjacent. -/
theorem pair_core (H : HK.HKData G) (hS : LcSoundS H) {D : G.Dart} (hK : H.ρ.faceLen (H.ρ.face D) = 17)
    {M : LModel} (Rl : LmRealS H M) {r0 : ℕ} {W : List ℕ}
    (hD : Rl.D = H.ρ.fdart (H.ρ.fdart D r0) (wBase W)) {cert : LC} {i j p q : ℕ} (hwf : lmWF M = true)
    (hfc : M.forcedCh = [(i, j)]) (href : lcRefuted M cert = true) (hb : wBase W < 17)
    (hi : i < M.faces.length) (hj : j < M.faces.length) (hfi : M.fcp.getD i 0 = relP W p + 1)
    (hfj : M.fcp.getD j 0 = relP W q + 1) (hp : p < 17) (hq : q < 17) :
    ¬ H.FaceAdj (H.ρ.nbr D (r0 + p)) (H.ρ.nbr D (r0 + q)) := by
  intro hadj
  have hFi : H.ρ.face (Rl.Df i) = H.ρ.nbr Rl.D (relP W p) := L9.RP27.l11_face_eq_nbr Rl.toLmReal hi hfi
  have hFj : H.ρ.face (Rl.Df j) = H.ρ.nbr Rl.D (relP W q) := L9.RP27.l11_face_eq_nbr Rl.toLmReal hj hfj
  rw [hD, show relP W p = (p + 17 - wBase W) % 17 from rfl, rp27_nbr_rel H D hK hb hp] at hFi
  rw [hD, show relP W q = (q + 17 - wBase W) % 17 from rfl, rp27_nbr_rel H D hK hb hq] at hFj
  apply hS M Rl cert hwf _ href
  intro x hx
  rw [hfc, List.mem_singleton] at hx
  subst hx
  show H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))
  rw [hFi, hFj]
  exact hadj

/-- The non-adjacency of the faces across the f-edges at the positions `pq` (relative to the offset of the
realisation), for every realisation of the arrangement `a0` with the tops off `f`. -/
def PairNA (H : HK.HKData G) (a0 : Arr) (pq : ℕ × ℕ) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (r0 : ℕ) (c : ℕ → Cluster H (H.ρ.face D)),
    H.ρ.faceLen (H.ρ.face D) = 17 → TopsOff H D R → R10F.Arr17C.RealisesWith H D R a0 r0 c →
      ¬ H.FaceAdj (H.ρ.nbr D (r0 + pq.1)) (H.ρ.nbr D (r0 + pq.2))

/-- **A certified pair from the closed facts of its pair model** (the literal arrangement `a0`, as in
`L9/LcPilotD.lean`). -/
theorem pairNA_of_model (H : HK.HKData G) (hS : LcSoundS H) (a0 : Arr) {W : List ℕ} {g : Guide} {M : LModel}
    {cert : LC} {i j p q : ℕ} (hkeys : topsKeysOK a0.cls = true) (hok : lmOK a0 W = true)
    (heq : lmOf a0 W g = M) (hwf : lmWF M = true) (hfc : M.forcedCh = [(i, j)]) (href : lcRefuted M cert = true)
    (hb : wBase W < 17) (hi : i < M.faces.length) (hj : j < M.faces.length) (hfi : M.fcp.getD i 0 = relP W p + 1)
    (hfj : M.fcp.getD j 0 = relP W q + 1) (hp : p < 17) (hq : q < 17) : PairNA H a0 (p, q) := by
  intro D R r0 c hK hTop hR
  subst heq
  exact pair_core H hS hK ((rctxOf H D R a0 r0 c hK hTop hR (rp27_cls_lt hkeys)).lmRealS W g hok) rfl hwf hfc
    href hb hi hj hfi hfj hp hq

/-! ### The FAM2 kill -/

/-- **The FAM2 kill**: `famKill` with the pair test `cnaQ` or a certified pair `(p, q)` or `(q, p)` of `cp`. -/
def fam2Kill (sl : List R10F.Arr17C.Slot) (w : ℕ) (obs : List ℕ) (cp : List (ℕ × ℕ)) : Bool :=
  let os := R10F.Arr17C.chunks4 obs
  let vals := os.map (R10F.Arr17C.objVal sl w)
  let tot := vals.foldl (fun s x => s + x.getD 0) 0
  !(vals.any Option.isNone) && (tot == 15 || tot == 47) &&
  (List.range os.length).all fun x => (List.range os.length).all fun y =>
    if x < y then
      (R10F.Arr17C.objPos sl (os.getD x (0, 0, 0, 0))).all fun p =>
        (R10F.Arr17C.objPos sl (os.getD y (0, 0, 0, 0))).all fun q =>
          p != q && (q + 17 - p) % 17 != 1 && (q + 17 - p) % 17 != 16 &&
            (R10F.Arr17C.cnaQ sl w p q || cp.contains (p, q) || cp.contains (q, p))
    else true

/-- The facts of a FAM2 kill (copy of T54M's `famKill_facts`). -/
theorem fam2Kill_facts {sl : List R10F.Arr17C.Slot} {w : ℕ} {obs : List ℕ} {cp : List (ℕ × ℕ)}
    (h : fam2Kill sl w obs cp = true) :
    (∀ o ∈ R10F.Arr17C.chunks4 obs, ∃ v, R10F.Arr17C.objVal sl w o = some v) ∧
    (((R10F.Arr17C.chunks4 obs).map fun o => (R10F.Arr17C.objVal sl w o).getD 0).sum = 15 ∨
      ((R10F.Arr17C.chunks4 obs).map fun o => (R10F.Arr17C.objVal sl w o).getD 0).sum = 47) ∧
    (R10F.Arr17C.chunks4 obs).Pairwise fun o o' => ∀ p ∈ R10F.Arr17C.objPos sl o,
      ∀ q ∈ R10F.Arr17C.objPos sl o', p ≠ q ∧ (q + 17 - p) % 17 ≠ 1 ∧ (q + 17 - p) % 17 ≠ 16 ∧
        ((R10F.Arr17C.cnaQ sl w p q = true ∨ (p, q) ∈ cp) ∨ (q, p) ∈ cp) := by
  unfold fam2Kill at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hnone, htot⟩, hpair⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    have h1 := hnone
    rw [Bool.not_eq_true'] at h1
    have h2 := List.any_eq_false.1 h1 _ (List.mem_map_of_mem ho)
    cases hx : R10F.Arr17C.objVal sl w o with
    | none => rw [hx] at h2; exact absurd rfl h2
    | some v => exact ⟨v, rfl⟩
  · simp only [Bool.or_eq_true, beq_iff_eq] at htot
    rw [T54M.foldl_add_getD, Nat.zero_add, List.map_map] at htot
    exact htot
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij p hp q hq
    rw [List.all_eq_true] at hpair
    have h1 := hpair i (List.mem_range.2 hi)
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_range.2 hj)
    rw [if_pos hij, List.all_eq_true] at h2
    have hgi : (R10F.Arr17C.chunks4 obs).getD i (0, 0, 0, 0) = (R10F.Arr17C.chunks4 obs)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hgj : (R10F.Arr17C.chunks4 obs).getD j (0, 0, 0, 0) = (R10F.Arr17C.chunks4 obs)[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgi, hgj] at h2
    have h3 := h2 p hp
    rw [List.all_eq_true] at h3
    have h4 := h3 q hq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h4
    obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h4
    rw [Bool.or_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h8
    exact ⟨h5, h6, h7, h8⟩

/-- **The FAM2 placeholder bridge.** A FAM2 leaf at the full task word of `a0`: its objects `obs` occur (`famOccurs`),
pass the FAM2 kill with the certified pairs `cp`, and every certified pair is non-adjacent (`PairNA`, from its pair
model by `pairNA_of_model`). Then the leaf is closed. -/
theorem closed_fam2 (H : HK.HKData G) (a0 : Arr) (obs : List ℕ) (cp : List (ℕ × ℕ))
    (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68) (hkeys : topsKeysOK a0.cls = true)
    (hocc : T54M.famOccurs (R10F.Arr17C.slots a0.cls a0.ori a0.gl 0) obs = true)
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
  refine T54M.famCore H D R _ hL hR obs hocc hval htot ?_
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

end Erdos64.Planar.Top.RP27.Place

end

#print axioms Erdos64.Planar.Top.RP27.Place.pair_core
#print axioms Erdos64.Planar.Top.RP27.Place.pairNA_of_model
#print axioms Erdos64.Planar.Top.RP27.Place.closed_fam2
