/-
Erdős Problem 64 for cubic planar graphs: placeholder bridges into R10F's `Closed` obligations, part 1 (RUNL) (agent
RP27).
-/
module

public import Erdos64.Planar.L9.LmTops
public import Erdos64.Planar.Top.R10FKill17
public import Erdos64.Planar.Top.RP27NoContact26_17
public import Erdos64.Planar.Top.T653NoContact17

/-!
# Placeholder bridges, part 1: RUNL leaves

A placeholder leaf `23 0` of R10F's certificates is emitted only at a complete word, so its task word `w` has no
digit `1` below 17 (`fullW`). Then `Ext order o gl w a` and `validArr` (word below `2^68`) give
`a = ⟨order, o, gl, w⟩` (`rp27_arr_eq`, by the digit extensionality `rp27_word_ext`). So the model of a leaf is the
model of the literal arrangement `a0 = ⟨order, o, gl, w⟩`, and its facts are the closed facts of R3P's replay
(`lmOK a0 W`, `lmOf a0 W g = M`, `lmWF M`, `lcRefuted M c`, as in `L9/LcPilotD.lean`).

* `topsKeysOK`, `rp27_topsOff`: `TopsOff` (R3P's named input of `lmReal_of_realises`) for a live family whose
  template has class codes below 23 with keys 1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 21 (no big tops), 26 (`noContact26_17`
  and `bigTopsNoPath_26`) or 24 (`noContact24_17` and `rp27_bigTopsNoPath_24`); the 3- and 5-tops by R3P's
  `topsOff_of_big` (C4.7, `m2_core`). The codes of `T54M.pts120` are 0-14 and 21.
* `LcSoundS H`: R3P's `LcSound` for one graph and over `LmRealS` (the form the core needs with T6 leaves);
  `lcSoundS_of`: from `LcSound` (stated for `V : Type`).
* **`closed_runl`**: `Closed H a0.cls a0.ori a0.gl a0.word` from `LcSoundS H` and the facts of the RUNL model
  (`forcedCh = []`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27.Place

open SimpleGraph Finset Erdos64.Planar HK.S3 Erdos64.Planar.L9
open Erdos64.Planar.Top.R10F.Arr17K (Arr getW validArr Realises classOf)
open Erdos64.Planar.Top.Brg (keyOf mirOf mirOf_spec)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Full words -/

/-- Every position below 17 of the word is assigned (no digit `1`). -/
def fullW (w : ℕ) : Bool := (List.range 17).all fun j => getW w j != 1

theorem rp27_word_lt {p : List ℕ} {a : Arr} (h : validArr p a = true) : a.word < 2 ^ 68 := by
  simp only [validArr, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h7⟩, -⟩, -⟩ := h
  exact of_decide_eq_true h7

/-- Digit extensionality: two words below `2^68` with the same 17 digits are equal. -/
theorem rp27_word_ext {x y : ℕ} (hx : x < 2 ^ 68) (hy : y < 2 ^ 68) (h : ∀ j < 17, getW x j = getW y j) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 68
  · have hj : i / 4 < 17 := by omega
    have e := congrArg (fun z => Nat.testBit z (i % 4)) (h (i / 4) hj)
    simp only [getW, Nat.testBit_and, Nat.testBit_shiftRight] at e
    have h15 : Nat.testBit 15 (i % 4) = true := by
      have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases h4 with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
    rw [h15, Bool.and_true, Bool.and_true, show 4 * (i / 4) + i % 4 = i by omega] at e
    exact e
  · have hp : 2 ^ 68 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hp)]

/-- **A full task word fixes the arrangement.** -/
theorem rp27_arr_eq {a0 a : Arr} {p : List ℕ} (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68)
    (hE : R10F.Arr17C.Ext a0.cls a0.ori a0.gl a0.word a) (hv : validArr p a = true) : a = a0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hE
  have hw : a.word = a0.word := by
    apply rp27_word_ext (rp27_word_lt hv) hlt
    intro j hj
    apply h4 j hj
    have h5 := List.all_eq_true.1 hfull j (List.mem_range.2 hj)
    simpa using h5
  obtain ⟨c1, o1, g1, w1⟩ := a
  obtain ⟨c0, o0, g0, w0⟩ := a0
  change c1 = c0 at h1
  change o1 = o0 at h2
  change g1 = g0 at h3
  change w1 = w0 at hw
  subst h1 h2 h3 hw
  rfl

/-! ### The tops of a live family -/

/-- The class codes of the template are below 23, with keys whose tops are known to be off `f`. -/
def topsKeysOK (order : List ℕ) : Bool :=
  order.all fun k => decide (k < 23) &&
    ([1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 21, 26, 24] : List ℕ).contains (keyOfCode k)

/-- A type with no top of length other than 3 and 5. -/
def noBigTops (T : ClusterType) : Bool :=
  (List.range T.faces.length).all fun m =>
    T.rows.contains m || (((facesN T).getD m []).length == 3 || ((facesN T).getD m []).length == 5)

theorem rp27_noBigTops : ([1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 21] : List ℕ).all
    (fun k => noBigTops (Tree.tdxKeyT k false) && noBigTops (Tree.tdxKeyT k true)) = true := by
  decide +kernel

/-- The big top of key 24 (T653) has no path vertex. -/
theorem rp27_bigTopsNoPath_24 :
    bigTopsNoPath (Tree.tdxKeyT 24 false) = true ∧ bigTopsNoPath (Tree.tdxKeyT 24 true) = true := by
  decide +kernel

theorem rp27_noBig_spec {T : ClusterType} (h : noBigTops T = true) {m : ℕ} (hm : m < T.faces.length)
    (hmr : m ∉ T.rows) (h3 : ((facesN T).getD m []).length ≠ 3) (h5 : ((facesN T).getD m []).length ≠ 5) :
    False := by
  unfold noBigTops at h
  have h1 := List.all_eq_true.1 h m (List.mem_range.2 hm)
  rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h1
  rcases h1 with h1 | h1 | h1
  · exact hmr (List.contains_iff_mem.1 h1)
  · exact h3 h1
  · exact h5 h1

theorem rp27_bigTops_spec {T : ClusterType} (h : bigTopsNoPath T = true) {m : ℕ} (hm : m < T.faces.length)
    (hmr : m ∉ T.rows) (h3 : ((facesN T).getD m []).length ≠ 3) (h5 : ((facesN T).getD m []).length ≠ 5) :
    ∀ v ∈ (facesN T).getD m [], ¬ ∃ w ∈ T.path, w.val = v := by
  unfold bigTopsNoPath at h
  have h1 := List.all_eq_true.1 h m (List.mem_range.2 hm)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · exact absurd (List.contains_iff_mem.1 h1) hmr
  · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 h3
    · exact absurd h1 h5
  · intro v hv hex
    obtain ⟨w, hw, hwv⟩ := hex
    have h2 := List.all_eq_true.1 h1 v hv
    rw [Bool.not_eq_true'] at h2
    have hc : (T.path.map Fin.val).contains v = true := List.contains_iff_mem.2 (List.mem_map.2 ⟨w, hw, hwv⟩)
    rw [hc] at h2
    exact absurd h2 (by decide)

/-- One cluster of `Π_f` (`|f| = 17`) with a key of `topsKeysOK`: its tops of length other than 3 and 5 are off `f`. -/
theorem rp27_top_off {H : HK.HKData G} {D : G.Dart} (c : Cluster H (H.ρ.face D))
    (hc : c ∈ PiF H (H.ρ.face D)) (hK : H.ρ.faceLen (H.ρ.face D) = 17)
    (hk : keyOf c ∈ ([1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 21, 26, 24] : List ℕ)) (m : Fin c.T.faces.length)
    (hmr : m.val ∉ c.T.rows) (h3 : ((facesN c.T).getD m.val []).length ≠ 3)
    (h5 : ((facesN c.T).getD m.val []).length ≠ 5) (j : ℕ) : H.ρ.face (c.dart m) ≠ H.ρ.nbr D j := by
  have hT : c.T = Tree.tdxKeyT (keyOf c) (mirOf c) := mirOf_spec c
  have hcd : cdart c m.val = c.dart m := by
    unfold cdart
    rw [dif_pos m.isLt]
  by_cases h26 : keyOf c = 26
  · have hnc := Top.RP27.noContact26_17 H (H.ρ.face D) c hc h26 hK
    have hb : bigTopsNoPath c.T = true := by
      rw [hT, h26]
      cases hm : mirOf c
      · exact bigTopsNoPath_26.1
      · exact bigTopsNoPath_26.2
    rw [← hcd]
    exact bigTop_off_of_noContact c hnc m.isLt (rp27_bigTops_spec hb m.isLt hmr h3 h5) j
  by_cases h24 : keyOf c = 24
  · have hnc := Top.RP27.noContact24_17 H (H.ρ.face D) c hc h24 hK
    have hb : bigTopsNoPath c.T = true := by
      rw [hT, h24]
      cases hm : mirOf c
      · exact rp27_bigTopsNoPath_24.1
      · exact rp27_bigTopsNoPath_24.2
    rw [← hcd]
    exact bigTop_off_of_noContact c hnc m.isLt (rp27_bigTops_spec hb m.isLt hmr h3 h5) j
  · exfalso
    have hk' : keyOf c ∈ ([1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 21] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
      omega
    have h1 := List.all_eq_true.1 rp27_noBigTops (keyOf c) hk'
    rw [Bool.and_eq_true] at h1
    have hb : noBigTops c.T = true := by
      rw [hT]
      cases hm : mirOf c
      · exact h1.1
      · exact h1.2
    exact rp27_noBig_spec hb m.isLt hmr h3 h5

/-- **`TopsOff` for a live family** whose template passes `topsKeysOK`. -/
theorem rp27_topsOff {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : R10F.Arr17C.Live H D R a) (hkeys : topsKeysOK a.cls = true) : TopsOff H D R := by
  obtain ⟨⟨hK, hF, -⟩, -, r, c, hcR, -, hall, hslot, -⟩ := hL
  apply topsOff_of_big (by rw [hK]; norm_num)
  intro x hx m hmr h3 h5 j
  obtain ⟨s, hs, rfl⟩ := hall x hx
  obtain ⟨hcl, -, -⟩ := hslot s hs
  have hmem : a.cls.getD s 99 ∈ a.cls := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
    exact List.getElem_mem hs
  have hk := List.all_eq_true.1 hkeys _ hmem
  rw [Bool.and_eq_true, decide_eq_true_eq] at hk
  have hkey : keyOf (c s) = keyOfCode (a.cls.getD s 99) := by
    rw [keyOf_eq (c s) (by rw [hcl]; exact hk.1), hcl]
  exact rp27_top_off (c s) (hF.1 _ hx) hK (by rw [hkey]; exact List.contains_iff_mem.1 hk.2) m hmr h3 h5 j

/-! ### The RUNL bridge -/

/-- **R3P's `LcSound` for one graph, over `LmRealS`** (the core statement with the sizes at the f-positions, which the
T6 leaves read). -/
def LcSoundS (H : HK.HKData G) : Prop :=
  ∀ (m : LModel) (Rl : LmRealS H m) (c : LC), lmWF m = true →
    (∀ p ∈ m.forcedCh, H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2))) → lcRefuted m c = true → False

/-- `LcSound` (stated for `V : Type`) gives `LcSoundS` for every graph on such a type. -/
theorem lcSoundS_of {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hS : LcSound) (H : HK.HKData G) : LcSoundS H :=
  fun m Rl c hwf hf hc => hS H m Rl.toLmReal c hwf hf hc

/-- **The RUNL placeholder bridge.** A RUNL leaf at the full task word of `a0`, with its model `M` (no forced chord)
and an accepted certificate `c`, is closed. -/
theorem closed_runl (H : HK.HKData G) (hS : LcSoundS H) (a0 : Arr) {W : List ℕ} {g : Guide} {M : LModel}
    {c : LC} (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68) (hkeys : topsKeysOK a0.cls = true)
    (hok : lmOK a0 W = true) (heq : lmOf a0 W g = M) (hwf : lmWF M = true) (hfc : M.forcedCh = [])
    (href : lcRefuted M c = true) : R10F.Arr17C.Closed H a0.cls a0.ori a0.gl a0.word := by
  intro D R a hL hE
  obtain ⟨p, hv⟩ := hL.2.1
  have hK : H.ρ.faceLen (H.ρ.face D) = 17 := hL.1.1
  have hR := hL.2.2
  have ha : a = a0 := rp27_arr_eq hfull hlt hE hv
  subst ha
  have hTop := rp27_topsOff hL hkeys
  obtain ⟨X⟩ := lmReal_of_realises H D R _ W g hK hTop hR hok
  subst heq
  exact hS _ X c hwf (fun q hq => by rw [hfc] at hq; simp at hq) href

/-- **The RUNL placeholder bridge from `LcSound`** (graphs on `V : Type`). -/
theorem closed_runl_of {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hS : LcSound) (H : HK.HKData G) (a0 : Arr) {W : List ℕ} {g : Guide} {M : LModel} {c : LC}
    (hfull : fullW a0.word = true) (hlt : a0.word < 2 ^ 68) (hkeys : topsKeysOK a0.cls = true)
    (hok : lmOK a0 W = true) (heq : lmOf a0 W g = M) (hwf : lmWF M = true) (hfc : M.forcedCh = [])
    (href : lcRefuted M c = true) : R10F.Arr17C.Closed H a0.cls a0.ori a0.gl a0.word :=
  closed_runl H (lcSoundS_of hS H) a0 hfull hlt hkeys hok heq hwf hfc href

end Erdos64.Planar.Top.RP27.Place

end

#print axioms Erdos64.Planar.Top.RP27.Place.rp27_arr_eq
#print axioms Erdos64.Planar.Top.RP27.Place.rp27_topsOff
#print axioms Erdos64.Planar.Top.RP27.Place.closed_runl
#print axioms Erdos64.Planar.Top.RP27.Place.closed_runl_of
