/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 10 (agent R3P, 2026-12-10):
`lmReal_of_realises`. A family `R` around the 17-face that realises the arrangement `a` (R10F's `Realises`), with
the tops of its members off `f` (C4.5, named input `TopsOff`), realises the model `lmOf a W g` of every window `W`
that passes `lmOK`.
-/
module

public import Erdos64.Planar.L9.LmBuildCna
public import Erdos64.Planar.L9.LmBuildForced

/-!
# Builder soundness, part 10: `lmReal_of_realises`

* `LmRealS`: `LmReal` with the sizes at the f-positions (`szat`, read by the T6 leaves of `LcCert`).
* `RCtx.lmRealS`: every field from the context (`fd_layout`, `fd_dist`, `fd_ne_f`, `fd_not_exc`, `forced_sound`,
  `cna_sound`, the allow masks, the f-edges of the positioned faces, the sizes).
* `TopsOff` (named input): C4.5 for the tops of the members (with S17B 6.4 for type 26).
* `keyOf_eq`: the class code of a cluster determines its key (codes below 23).
* `rctx_of_realises`, **`lmReal_of_realises`**.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr startOf chainOf getW build gapClass Realises classOf codeOfKey)
open Erdos64.Planar.Top.Brg (keyOf keyOf_spec mirOf mirOf_spec)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `LmReal` with the sizes at the f-positions (`szat`; `0` = class B, at least 11). -/
structure LmRealS (H : HK.HKData G) (m : LModel) extends LmReal H m where
  hszat : ∀ p < 17, (m.fpos.any fun ip => ip.2 == p) = true → (m.fpos.any fun ip => ip.2 == (p + 1) % 17) = true →
    (m.szat.getD p 0 ≠ 0 → H.ρ.faceLen (H.ρ.nbr D p) = m.szat.getD p 0) ∧
      (m.szat.getD p 0 = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D p))

/-! ### The fields of `lmOf` -/

/-- The labels of the model, numbered by first appearance. -/
def lmNames (a : Arr) (W : List ℕ) : List Lab := dedupL ((descs a W).map (fdCyc a)).flatten

/-- The f-position entry of a model face (`p + 1`, `0` for a top). -/
def fcpOf (a : Arr) (W : List ℕ) (d : FD) : ℕ := match fdPos a d with | some p => relP W p + 1 | none => 0

/-- The f-labels of the model with their positions relative to the base. -/
def fposR (a : Arr) (W : List ℕ) : List (ℕ × ℕ) := (fposOf (lmNames a W)).map fun ip => (ip.1, relP W ip.2)

theorem lmOf_faces (a : Arr) (W : List ℕ) (g : Guide) :
    (lmOf a W g).faces = ((descs a W).map (fdCyc a)).map (fun cy => cy.map (lmIdx (lmNames a W))) := rfl

theorem lmOf_fcp (a : Arr) (W : List ℕ) (g : Guide) : (lmOf a W g).fcp = (descs a W).map (fcpOf a W) := rfl

theorem lmOf_fpos (a : Arr) (W : List ℕ) (g : Guide) : (lmOf a W g).fpos = fposR a W := rfl

theorem lmOf_allow (a : Arr) (W : List ℕ) (g : Guide) :
    (lmOf a W g).allow = allowL (fposR a W) ((descs a W).map (fcpOf a W)) := rfl

theorem lmOf_forced (a : Arr) (W : List ℕ) (g : Guide) :
    (lmOf a W g).forced = (forcedPairs a W (descs a W)).map
      (fun xy => (lmIdx (lmNames a W) xy.1, lmIdx (lmNames a W) xy.2)) := rfl

theorem lmOf_cna (a : Arr) (W : List ℕ) (g : Guide) :
    (lmOf a W g).cna = cnaOf a (descs a W) (lmOf a W g).faces (lmOf a W g).forced := rfl

theorem lmOf_szat (a : Arr) (W : List ℕ) (g : Guide) : (lmOf a W g).szat = szatOf a W (fposR a W) := rfl

theorem faces_length (a : Arr) (W : List ℕ) (g : Guide) : (lmOf a W g).faces.length = (descs a W).length := by
  rw [lmOf_faces, List.length_map, List.length_map]

theorem faces_getD (a : Arr) (W : List ℕ) (g : Guide) {i : ℕ} (hi : i < (descs a W).length) :
    (lmOf a W g).faces.getD i [] = (fdCyc a (descs a W)[i]).map (lmIdx (lmNames a W)) := by
  have hi' : i < (((descs a W).map (fdCyc a)).map (fun cy => cy.map (lmIdx (lmNames a W)))).length := by
    simpa using hi
  rw [lmOf_faces, getD_eq_getElem' _ _ hi', List.getElem_map, List.getElem_map]

theorem mem_lmNames {a : Arr} {W : List ℕ} {d : FD} (hd : d ∈ descs a W) {l : Lab} (hl : l ∈ fdCyc a d) :
    l ∈ lmNames a W :=
  mem_dedupL (List.mem_flatten.2 ⟨fdCyc a d, List.mem_map.2 ⟨d, hd, rfl⟩, hl⟩)

theorem mem_of_mem_dedupL {α : Type} [DecidableEq α] : ∀ {l : List α} {v : α}, v ∈ dedupL l → v ∈ l
  | [], _, h => by simp [dedupL] at h
  | x :: xs, v, h => by
    unfold dedupL at h
    rcases List.mem_cons.1 h with h1 | h1
    · exact List.mem_cons.2 (Or.inl h1)
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedupL (List.mem_filter.1 h1).1)

theorem mem_fposOf {names : List Lab} {i p : ℕ} (h : (i, p) ∈ fposOf names) :
    i < names.length ∧ names.getD i default = Lab.f p := by
  unfold fposOf at h
  obtain ⟨i', hi', he⟩ := List.mem_filterMap.1 h
  rcases hn : names.getD i' default with q | ⟨s, v⟩ | ⟨q, k⟩ | q <;> rw [hn] at he <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨List.mem_range.1 hi', hn⟩

theorem labOf_f_lt {a : Arr} {s v q : ℕ} (h : labOf a s v = Lab.f q) : q < 17 := by
  unfold labOf at h
  split at h
  · cases h
    exact Nat.mod_lt _ (by norm_num)
  · cases h

/-- The f-labels of the model faces are f-positions. -/
theorem fdCyc_flab_lt {a : Arr} {W : List ℕ} (hok : lmOK a W = true) {d : FD} (hd : d ∈ descs a W) {q : ℕ}
    (h : Lab.f q ∈ fdCyc a d) : q < 17 := by
  obtain ⟨hW, -⟩ := lmOK_parts hok
  rcases mem_descs hd with ⟨s, m, -, -, rfl⟩ | ⟨p, hp, -, rfl⟩
  · obtain ⟨v, -, hv⟩ := List.mem_map.1 h
    exact labOf_f_lt hv
  · have hp17 := hW p hp
    simp only [fdCyc] at h
    rcases hc : gapCyc a p with _ | cyc
    · rw [hc] at h
      simp at h
    rw [hc, Option.getD_some] at h
    obtain ⟨l, r, hL, hR, -, rfl⟩ := gapCyc_some hc
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map, List.mem_range,
      List.mem_reverse] at h
    rcases h with (((h | h) | h) | ⟨k, -, hk⟩) | h
    · cases h
      exact Nat.mod_lt _ (by norm_num)
    · cases h
      exact hp17
    · unfold leftSide at hL
      split at hL
      · cases hL
        simp at h
      · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hL
        obtain ⟨v, -, hv⟩ := List.mem_map.1 h
        exact labOf_f_lt hv
    · cases hk
    · unfold rightSide at hR
      split at hR
      · cases hR
        simp at h
      · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hR
        obtain ⟨v, -, hv⟩ := List.mem_map.1 h
        exact labOf_f_lt hv

/-! ### Allow masks -/

theorem testBit_mask (P : ℕ → Bool) : ∀ (n : ℕ) {i : ℕ}, i < n → P i = true →
    ((List.range n).foldl (fun acc j => if P j = true then acc ||| (1 <<< j) else acc) 0).testBit i = true
  | 0, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, hi, hP => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hin : i < n
    · have ih := testBit_mask P n hin hP
      split
      · rw [Nat.testBit_or, ih, Bool.true_or]
      · exact ih
    · obtain rfl : i = n := by omega
      rw [if_pos hP, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self, Bool.or_true]

theorem lookupN_map_of_mem {l : List (ℕ × ℕ)} {f : ℕ → ℕ} {x p : ℕ} (huniq : ∀ q ∈ l, q.1 = x → q.2 = p)
    (hmem : (x, p) ∈ l) : lookupN (l.map fun ip => (ip.1, f ip.2)) x = some (f p) := by
  have hfind : (l.map fun ip => (ip.1, f ip.2)).find? (fun q => q.1 == x) = some (x, f p) := by
    rcases hf : (l.map fun ip => (ip.1, f ip.2)).find? (fun q => q.1 == x) with _ | q
    · have := List.find?_eq_none.1 hf (x, f p) (List.mem_map.2 ⟨(x, p), hmem, rfl⟩)
      simp at this
    · have hq := List.find?_some hf
      have hqm := List.mem_of_find?_eq_some hf
      obtain ⟨ip, hip, rfl⟩ := List.mem_map.1 hqm
      simp only [beq_iff_eq] at hq
      have := huniq ip hip hq
      exact hf.trans (by rw [hq, this])
  unfold lookupN
  rw [hfind]

namespace RCtx

variable {H : HK.HKData G} {D : G.Dart} {a : Arr}

theorem getD_mem_lmNames {W : List ℕ} {n : ℕ} (hn : n < (lmNames a W).length) :
    ∃ d ∈ descs a W, (lmNames a W).getD n default ∈ fdCyc a d := by
  have h := mem_of_mem_dedupL (getD_mem_of_lt' (default : Lab) hn)
  obtain ⟨cy, hcy, hx⟩ := List.mem_flatten.1 h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcy
  exact ⟨d, hd, hx⟩

theorem wBase_lt {W : List ℕ} (hok : lmOK a W = true) : wBase W < 17 := by
  unfold wBase
  rcases W with _ | ⟨w, ws⟩
  · simp
  · exact (lmOK_parts hok).1 w List.mem_cons_self

theorem fdart_shift (w0 q : ℕ) : H.ρ.fdart (H.ρ.fdart D w0) q = H.ρ.fdart D (q + w0) := by
  unfold RotationSystem.fdart
  rw [← Function.iterate_add_apply]

theorem fvert_shift (w0 q : ℕ) : H.ρ.fvert (H.ρ.fdart D w0) q = H.ρ.fvert D (q + w0) := by
  show (H.ρ.fdart (H.ρ.fdart D w0) q).fst = (H.ρ.fdart D (q + w0)).fst
  rw [fdart_shift]

theorem fvert_rel (X : RCtx H D a) {w0 p : ℕ} (hw : w0 < 17) (hp : p < 17) :
    H.ρ.fvert (H.ρ.fdart D w0) ((p + 17 - w0) % 17) = H.ρ.fvert D p := by
  rw [fvert_shift, HK.S3.fvert_eq_iff_mod H D, X.hK]
  omega

theorem fvert_rel_succ (X : RCtx H D a) {w0 p : ℕ} (hw : w0 < 17) (hp : p < 17) :
    H.ρ.fvert (H.ρ.fdart D w0) ((p + 17 - w0) % 17 + 1) = H.ρ.fvert D (p + 1) := by
  rw [fvert_shift, HK.S3.fvert_eq_iff_mod H D, X.hK]
  omega

theorem nbr_shift (w0 q : ℕ) : H.ρ.nbr (H.ρ.fdart D w0) q = H.ρ.nbr D (q + w0) := by
  unfold RotationSystem.nbr
  rw [fdart_shift]

/-- An entry of the relative f-label list. -/
theorem mem_fposR {W : List ℕ} {x q : ℕ} (h : (x, q) ∈ fposR a W) :
    ∃ p, (x, p) ∈ fposOf (lmNames a W) ∧ q = relP W p := by
  obtain ⟨⟨x', p⟩, hmem, he⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨p, hmem, rfl⟩

/-- **The realisation of the model of the window `W`** (model position 0 = the base `wBase W`). -/
noncomputable def lmRealS (X : RCtx H D a) (W : List ℕ) (g : Guide) (hok : lmOK a W = true) :
    LmRealS H (lmOf a W g) where
  D := H.ρ.fdart D (wBase W)
  psi := fun n => X.psiL ((lmNames a W).getD n default)
  Df := fun i => X.dfOf ((descs a W).getD i default)
  hK := by
    rw [H.ρ.face_fdart]
    exact X.hK
  hlen := by
    intro i hi
    rw [faces_length] at hi
    rw [faces_getD a W g hi, List.length_map, getD_eq_getElem' _ _ hi]
    exact (X.fd_layout hok (List.getElem_mem hi)).1
  hface := by
    intro i k hi hk
    rw [faces_length] at hi
    rw [faces_getD a W g hi, List.length_map] at hk
    have hk' : k < ((fdCyc a (descs a W)[i]).map (lmIdx (lmNames a W))).length := by simpa using hk
    rw [faces_getD a W g hi, getD_eq_getElem' _ _ hk', List.getElem_map]
    have hl : (fdCyc a (descs a W)[i])[k] ∈ lmNames a W :=
      mem_lmNames (List.getElem_mem hi) (List.getElem_mem hk)
    show H.ρ.fvert (X.dfOf ((descs a W).getD i default)) k =
      X.psiL ((lmNames a W).getD (lmIdx (lmNames a W) (fdCyc a (descs a W)[i])[k]) default)
    rw [getD_lmIdx hl, getD_eq_getElem' _ _ hi, (X.fd_layout hok (List.getElem_mem hi)).2 k hk,
      getD_eq_getElem' _ _ hk]
  hfpos := by
    intro x q hxq
    obtain ⟨p, hmem, rfl⟩ := mem_fposR (a := a) hxq
    obtain ⟨hxn, hxl⟩ := mem_fposOf hmem
    have hxl' : (lmNames a W).getD x default = Lab.f p := hxl
    have hp17 : p < 17 := by
      obtain ⟨d, hd, hdx⟩ := getD_mem_lmNames (a := a) hxn
      rw [hxl'] at hdx
      exact fdCyc_flab_lt hok hd hdx
    show X.psiL ((lmNames a W).getD x default) = H.ρ.fvert (H.ρ.fdart D (wBase W)) ((p + 17 - wBase W) % 17)
    rw [hxl', X.fvert_rel (wBase_lt hok) hp17]
    rfl
  hdist := by
    intro i j hij hj
    rw [faces_length] at hj
    have hi : i < (descs a W).length := by omega
    have hnd := nodupB_nodup (lmOK_parts hok).2.2.2.1
    have hne : (descs a W)[i] ≠ (descs a W)[j] := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).1 h
      omega
    show H.ρ.face (X.dfOf ((descs a W).getD i default)) ≠ H.ρ.face (X.dfOf ((descs a W).getD j default))
    rw [getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj]
    exact X.fd_dist hok (List.getElem_mem hi) (List.getElem_mem hj) hne
  hdistf := by
    intro i hi
    rw [faces_length] at hi
    show H.ρ.face (X.dfOf ((descs a W).getD i default)) ≠ H.ρ.face (H.ρ.fdart D (wBase W))
    rw [getD_eq_getElem' _ _ hi, H.ρ.face_fdart]
    exact X.fd_ne_f hok (List.getElem_mem hi)
  hnormf := by
    rw [H.ρ.face_fdart]
    exact X.not_exc
  hnorm := by
    intro i hi
    rw [faces_length] at hi
    show H.ρ.face (X.dfOf ((descs a W).getD i default)) ∉ H.exc
    rw [getD_eq_getElem' _ _ hi]
    exact X.fd_not_exc hok (List.getElem_mem hi)
  hforced := by
    intro u v huv
    rw [lmOf_forced] at huv
    obtain ⟨⟨x, y⟩, hxy, he⟩ := List.mem_map.1 huv
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hpsi, ⟨d1, hd1, hx⟩, ⟨d2, hd2, hy⟩⟩ := X.forced_sound hok hxy
    show X.psiL ((lmNames a W).getD (lmIdx (lmNames a W) x) default) =
      X.psiL ((lmNames a W).getD (lmIdx (lmNames a W) y) default)
    rw [getD_lmIdx (mem_lmNames hd1 hx), getD_lmIdx (mem_lmNames hd2 hy)]
    exact hpsi
  hcna := by
    intro i j hij
    rw [lmOf_cna] at hij
    unfold cnaOf at hij
    obtain ⟨i', hi', hij'⟩ := List.mem_flatMap.1 hij
    obtain ⟨j', hj', he⟩ := List.mem_filterMap.1 hij'
    split at he
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [Bool.and_eq_true] at hc
      have hjr := List.mem_filter.1 hj'
      have hi2 := List.mem_range.1 hi'
      have hj2 := List.mem_range.1 hjr.1
      have hlt : i' < j' := by simpa using hjr.2
      have hnd := nodupB_nodup (lmOK_parts hok).2.2.2.1
      have hne : (descs a W)[i'] ≠ (descs a W)[j'] := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).1 h
        omega
      have hr := hc.2
      rw [getD_eq_getElem' _ _ hi2, getD_eq_getElem' _ _ hj2] at hr
      show ¬ H.FaceAdj (H.ρ.face (X.dfOf ((descs a W).getD i' default)))
        (H.ρ.face (X.dfOf ((descs a W).getD j' default)))
      rw [getD_eq_getElem' _ _ hi2, getD_eq_getElem' _ _ hj2]
      exact X.cna_sound hok (List.getElem_mem hi2) (List.getElem_mem hj2) hne hr
    · simp at he
  hallow := by
    intro i x q hi hxq hmem
    rw [faces_length] at hi
    have hw := wBase_lt (a := a) hok
    have hxq' : (x, q) ∈ fposR a W := hxq
    obtain ⟨p, hxp', rfl⟩ := mem_fposR (a := a) hxq'
    obtain ⟨hxn, hxl⟩ := mem_fposOf hxp'
    have hpsi : X.psiL ((lmNames a W).getD x default) = H.ρ.fvert D p := by
      rw [hxl]
      rfl
    have hp17 : p < 17 := by
      obtain ⟨d, hd, hdx⟩ := getD_mem_lmNames (a := a) hxn
      rw [hxl] at hdx
      exact fdCyc_flab_lt hok hd hdx
    have hmem' : H.ρ.fvert D p ∈ H.ρ.faceVerts (H.ρ.face (X.dfOf ((descs a W).getD i default))) := by
      rw [← hpsi]
      exact hmem
    rw [getD_eq_getElem' _ _ hi] at hmem'
    have hdi : (descs a W)[i] ∈ descs a W := List.getElem_mem hi
    -- the allow mask of the label
    have hlook : allowOf (lmOf a W g) x = (List.range ((descs a W).map (fcpOf a W)).length).foldl (fun acc j =>
        if (((descs a W).map (fcpOf a W)).getD j 0 != 0 && (relP W p == ((descs a W).map (fcpOf a W)).getD j 0 - 1 ||
          relP W p == ((descs a W).map (fcpOf a W)).getD j 0 % 17)) = true then acc ||| (1 <<< j) else acc) 0 := by
      unfold allowOf
      rw [lmOf_allow]
      unfold allowL
      rw [lookupN_map_of_mem (f := fun q => (List.range ((descs a W).map (fcpOf a W)).length).foldl (fun acc j =>
        if (((descs a W).map (fcpOf a W)).getD j 0 != 0 && (q == ((descs a W).map (fcpOf a W)).getD j 0 - 1 ||
          q == ((descs a W).map (fcpOf a W)).getD j 0 % 17)) = true then acc ||| (1 <<< j) else acc) 0) _ hxq']
      · rfl
      · intro e he he1
        obtain ⟨p', hp', hep⟩ := mem_fposR (a := a) (x := e.1) (q := e.2) he
        obtain ⟨-, hql⟩ := mem_fposOf hp'
        rw [he1, hxl] at hql
        cases hql
        exact hep
    rw [hlook]
    have hfi : ((descs a W).map (fcpOf a W)).getD i 0 = fcpOf a W (descs a W)[i] := by
      rw [getD_eq_getElem' _ _ (by simpa using hi), List.getElem_map]
    rcases hq : fdPos a (descs a W)[i] with _ | qf
    · exfalso
      rcases faces_at_fvert H D p hmem' with h | h | h
      · exact X.fd_ne_f hok hdi h
      · exact X.fd_top hdi hq p h
      · exact X.fd_top hdi hq _ h
    · obtain ⟨hface, hq17⟩ := X.fd_pos hok hdi hq
      rw [hface] at hmem'
      have hm := face_meets_f H D X.hK (HK.S3.nbr_ne_face H D qf) (Or.inr X.not_exc) (fvert_mem_nbr H D qf)
        (fvert_succ_mem_nbr H D qf) hmem'
      have hf1 : ((descs a W).map (fcpOf a W)).getD i 0 = relP W qf + 1 := by
        rw [hfi]
        simp [fcpOf, hq]
      have hPi : (((descs a W).map (fcpOf a W)).getD i 0 != 0 && (relP W p == ((descs a W).map (fcpOf a W)).getD i 0 - 1 ||
          relP W p == ((descs a W).map (fcpOf a W)).getD i 0 % 17)) = true := by
        rw [hf1]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, Nat.add_sub_cancel]
        unfold relP
        exact ⟨by omega, by omega⟩
      have hil : i < ((descs a W).map (fcpOf a W)).length := by simpa using hi
      exact testBit_mask (fun j => (((descs a W).map (fcpOf a W)).getD j 0 != 0 &&
        (relP W p == ((descs a W).map (fcpOf a W)).getD j 0 - 1 ||
          relP W p == ((descs a W).map (fcpOf a W)).getD j 0 % 17))) _ hil hPi
  hfcp := by
    intro i q hi h
    rw [faces_length] at hi
    have hw := wBase_lt (a := a) hok
    have hfi : (lmOf a W g).fcp.getD i 0 = fcpOf a W (descs a W)[i] := by
      rw [lmOf_fcp, getD_eq_getElem' _ _ (by simpa using hi), List.getElem_map]
    rw [hfi] at h
    unfold fcpOf at h
    have hdi : (descs a W)[i] ∈ descs a W := List.getElem_mem hi
    rcases hq : fdPos a (descs a W)[i] with _ | qf
    · rw [hq] at h
      simp at h
    · rw [hq] at h
      simp only [Nat.add_right_cancel_iff] at h
      subst h
      obtain ⟨hface, hq17⟩ := X.fd_pos hok hdi hq
      show s(H.ρ.fvert (H.ρ.fdart D (wBase W)) ((qf + 17 - wBase W) % 17),
        H.ρ.fvert (H.ρ.fdart D (wBase W)) ((qf + 17 - wBase W) % 17 + 1)) ∈
        H.ρ.faceEdges (H.ρ.face (X.dfOf ((descs a W).getD i default)))
      rw [X.fvert_rel hw hq17, X.fvert_rel_succ hw hq17, getD_eq_getElem' _ _ hi, hface]
      exact fedge_mem_nbr H D qf
  hszat := by
    intro q hq hc1 hc2
    have hw := wBase_lt (a := a) hok
    have hq' : q < (szatOf a W (fposR a W)).length := by simp [szatOf, hq]
    have hval : (lmOf a W g).szat.getD q 0 = getW a.word ((q + wBase W) % 17) := by
      rw [lmOf_fpos] at hc1 hc2
      rw [lmOf_szat, getD_eq_getElem' _ _ hq']
      simp only [szatOf, List.getElem_map, List.getElem_range, hc1, hc2, Bool.and_self, ↓reduceIte]
    rw [hval, nbr_shift]
    have hnb : H.ρ.nbr D (q + wBase W) = H.ρ.nbr D ((q + wBase W) % 17) := X.nbr_mod (by rw [Nat.mod_mod])
    rw [hnb]
    have hp : (q + wBase W) % 17 < 17 := Nat.mod_lt _ (by norm_num)
    generalize (q + wBase W) % 17 = p at hp ⊢
    obtain ⟨-, hslot, -, -, -, -, -, hpos⟩ := lmOK_parts hok
    rcases hpos p hp with ⟨hg, hk | h0⟩ | ⟨s, hs, k, -, hkp, hkr, hw⟩
    · have := gapClass_known hk (X.hgap p hp hg)
      exact ⟨fun _ => this, fun h0 => by simp [gapKnown, h0] at hk⟩
    · have := gapClass_zero ((X.hgap p hp hg).trans h0)
      exact ⟨fun h => absurd h0 h, fun _ => this⟩
    · obtain ⟨hm, hrow⟩ := X.row_face_slot hs (hslot s hs) hkr
      have hn : H.ρ.nbr D p = H.ρ.face (cdart (X.c s) ((slotT a s).rows.getD k 0)) := by
        rw [hrow]
        exact X.nbr_mod (by omega)
      have hlen : H.ρ.faceLen (H.ρ.nbr D p) = getW a.word p := by
        rw [hn, cdart_len _ hm, X.hT s hs, hw]
      refine ⟨fun _ => hlen, fun h0 => ?_⟩
      have h1 : H.ρ.faceLen (H.ρ.nbr D p) = 0 := hlen.trans h0
      have h2 : 0 < H.ρ.faceLen (H.ρ.nbr D p) := H.ρ.faceLen_pos _
      omega

end RCtx

/-! ### From `Realises` -/

/-- **C4.5 for the tops of the family (named input; for type 26 the S17B computation 6.4)**: no internal face of
a member that is not a row face is a face across an f-edge. -/
def TopsOff (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) : Prop :=
  ∀ c ∈ R, ∀ m : Fin c.T.faces.length, m.val ∉ c.T.rows → ∀ j, H.ρ.face (c.dart m) ≠ H.ρ.nbr D j

theorem codeOfKey_inv : ∀ k < 37, 1 ≤ k → k ≠ 1 → k ≠ 2 → codeOfKey k < 23 → keyOfCode (codeOfKey k) = k := by
  decide

/-- The class code (below 23) of a cluster determines its key. -/
theorem keyOf_eq {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : classOf c < 23) :
    keyOf c = keyOfCode (classOf c) := by
  obtain ⟨h1, h36, -⟩ := keyOf_spec c
  unfold classOf at h ⊢
  by_cases hk1 : keyOf c = 1
  · simp only [hk1, ↓reduceIte] at h ⊢
    split_ifs <;> rfl
  · by_cases hk2 : keyOf c = 2
    · simp only [hk2, ↓reduceIte, OfNat.ofNat_ne_one, if_false] at h ⊢
      split_ifs <;> rfl
    · rw [if_neg hk1, if_neg hk2] at h ⊢
      exact (codeOfKey_inv _ (by omega) h1 hk1 hk2 h).symm

theorem rctx_of_realises (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr)
    (hK : H.ρ.faceLen (H.ρ.face D) = 17) (hTop : TopsOff H D R) (hR : Realises H D R a)
    (hcls : ∀ s < a.cls.length, a.cls.getD s 99 < 23) : ∃ r : ℕ, Nonempty (RCtx H (H.ρ.fdart D r) a) := by
  obtain ⟨r, c, hcR, -, -, hslot, hgap⟩ := hR
  refine ⟨r, ⟨{
    f := H.ρ.face D
    hf := H.ρ.face_fdart D r
    c := c
    hK := ?_
    hT := ?_
    hd := ?_
    hgap := ?_
    htop := ?_ }⟩⟩
  · rw [H.ρ.face_fdart]
    exact hK
  · intro s hs
    obtain ⟨hcl, hmir, -⟩ := hslot s hs
    rw [mirOf_spec (c s), keyOf_eq (c s) (by rw [hcl]; exact hcls s hs), hcl, hmir]
    rfl
  · intro s hs
    obtain ⟨-, -, hd0⟩ := hslot s hs
    rw [hd0, HK.S3.fdart_fdart H D r (startOf a s), Nat.add_comm]
  · intro j hj hg
    have e : H.ρ.nbr (H.ρ.fdart D r) j = H.ρ.nbr D (r + j) := by
      unfold RotationSystem.nbr
      rw [HK.S3.fdart_fdart H D r j, Nat.add_comm]
    rw [e]
    exact hgap j hj (by simpa [isGapPos] using hg)
  · intro s hs m hm hmr j
    have e : H.ρ.nbr (H.ρ.fdart D r) j = H.ρ.nbr D (j + r) := by
      unfold RotationSystem.nbr
      rw [HK.S3.fdart_fdart H D r j]
    rw [e]
    unfold cdart
    rw [dif_pos hm]
    exact hTop (c s) (hcR s hs) ⟨m, hm⟩ hmr (j + r)

/-- **Builder soundness (STEP C).** A family `R` around the 17-face that realises the arrangement `a`, with the
tops of its members off `f` (C4.5, named input), realises the model `lmOf a W g` of every window `W` that passes
`lmOK` (with any guide `g`). -/
theorem lmReal_of_realises (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr)
    (W : List ℕ) (g : Guide) (hK : H.ρ.faceLen (H.ρ.face D) = 17) (hTop : TopsOff H D R)
    (hR : Realises H D R a) (hok : lmOK a W = true) : Nonempty (LmRealS H (lmOf a W g)) := by
  have hcls : ∀ s < a.cls.length, a.cls.getD s 99 < 23 := fun s hs =>
    (RCtx.slotOK_parts ((lmOK_parts hok).2.1 s hs)).1
  obtain ⟨r, ⟨X⟩⟩ := rctx_of_realises H D R a hK hTop hR hcls
  exact ⟨X.lmRealS W g hok⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.RCtx.lmRealS
#print axioms Erdos64.Planar.L9.keyOf_eq
#print axioms Erdos64.Planar.L9.rctx_of_realises
#print axioms Erdos64.Planar.L9.lmReal_of_realises
