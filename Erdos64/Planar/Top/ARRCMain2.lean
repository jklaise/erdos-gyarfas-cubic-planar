/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 7: the arrangement of a family and `arr17Complete_proved`. Second version of `ARRCMain`
(failed draft: `List.getD_eq_getElem` / `List.getD_eq_default` are Mathlib names not imported; local copies `lgetD_eq`,
`lgetD_def` from core lemmas).
-/
module

public import Erdos64.Planar.Top.ARRCExt
public import Erdos64.Planar.Top.ARRCWord2

/-!
# `Arr17Complete` for the 120 points

`arr17_exists`: for a face of length 17, a family `R` with `FamOK`, `ClassVec R p` and `GapCover`, where `p` is a
non-empty list of classes of `cls120`, the arrangement of `R` (slot 0 = a member of the first class of `p`; the slots
in the order of their positions; orientations `!mirOf`; gaps from the starts; the word: the template digit at a chain
position, the gap class of the face at a gap position) is valid for `p` and realised by `R`.

`arr17Complete_proved`: `∀ p ∈ T54M.pts120, Arr17Complete H p`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open SimpleGraph Finset HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F Erdos64.Planar.Top.R10F.Arr17K
  Erdos64.Planar.Top.R10F.Arr17C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem lgetD_eq {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : n < l.length) : l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem lgetD_def {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : l.length ≤ n) : l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn, Option.getD_none]

/-- The 120 points are non-empty lists of classes of `cls120`. -/
theorem pts120_ok : ∀ p ∈ T54M.pts120, p ≠ [] ∧ ∀ x ∈ p, x ∈ cls120 := by
  decide +kernel

/-- **The arrangement of a family exists** (completeness of the arrangement model at a point whose classes are in
`cls120`). -/
theorem arr17_exists (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (R : Finset (Cluster H (H.ρ.face D))) (hF : FamOK H D R) {p : List ℕ} (hC : ClassVec R p)
    (hG : GapCover H D R) (hpne : p ≠ []) (hp : ∀ x ∈ p, x ∈ cls120) :
    ∃ a : Arr, validArr p a = true ∧ Realises H D R a := by
  obtain ⟨hpi, hdisj⟩ := hF
  obtain ⟨x0, pt, rfl⟩ := List.exists_cons_of_ne_nil hpne
  -- the member `c0` of the first class
  obtain ⟨c0, hc0, hcx0⟩ : ∃ c0 ∈ R, classOf c0 = x0 := by
    have h := hC x0
    have hpos : 0 < (R.filter (fun c => classOf c = x0)).card := by
      rw [h]
      exact List.count_pos_iff.2 (by simp)
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
    exact ⟨c, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩
  -- positions from the start of `c0`
  have hr : offR H D c0 < 17 := by
    have := (offR_spec H D c0).1
    rwa [hf] at this
  have hrel0 : relR H D (offR H D c0) c0 = 0 := relR_self H D hf c0
  generalize offR H D c0 = r at hr hrel0
  have hcls : ∀ x ∈ R, chainOf (classOf x) ≠ [] := fun x hx => cls120_chain _ (hp _ (cls_mem hC hx))
  have h0 : 0 ∈ startsR H D R r := mem_startsR.2 ⟨by norm_num, c0, hc0, hrel0⟩
  have hsep := startsR_sepOK H D hf hdisj hr c0 hcls h0
  have hpair : ∀ a ∈ startsR H D R r, ∀ b ∈ startsR H D R r, a < b → a + lnR H D R r c0 a < b :=
    fun a ha b hb hab => sep_pair H D hf hdisj hr c0 hcls ha hb hab
  have hlast : ∀ a ∈ startsR H D R r, a + lnR H D R r c0 a < 17 :=
    fun a ha => sep_last H D hf hdisj hr c0 hcls h0 ha
  obtain ⟨t, hhead⟩ := startsR_head H D R r h0
  have hnd := startsR_nodup H D R r
  have hmem : ∀ k, k ∈ startsR H D R r ↔ k < 17 ∧ ∃ x ∈ R, relR H D r x = k := fun k => mem_startsR
  have hccm : ∀ k ∈ startsR H D R r, clAt H D R r c0 k ∈ R ∧ relR H D r (clAt H D R r c0 k) = k :=
    fun k hk => clAt_mem hk
  have hccrel : ∀ x ∈ R, clAt H D R r c0 (relR H D r x) = x := fun x hx => clAt_rel H D hf hdisj hr c0 hx
  have hlnk : ∀ k, lnR H D R r c0 k = (chainOf (classOf (clAt H D R r c0 k))).length := fun k => rfl
  generalize lnR H D R r c0 = ln at hsep hpair hlast hlnk
  generalize clAt H D R r c0 = cc at hccm hccrel hlnk
  generalize startsR H D R r = ss at h0 hsep hpair hlast hhead hnd hmem hccm
  -- facts on the starts
  have hdart : ∀ k ∈ ss, (cc k).d₀ = H.ρ.fdart D (r + k) := by
    intro k hk
    have h := relR_dart H D hf hr (cc k)
    rwa [(hccm k hk).2] at h
  have hcc0 : cc 0 = c0 := by
    have h := hccrel c0 hc0
    rwa [hrel0] at h
  have hss0 : ss.getD 0 0 = 0 := by
    simp [hhead]
  have hne : ss ≠ [] := by
    rw [hhead]
    exact List.cons_ne_nil _ _
  have hspos0 : ∀ i ≤ ss.length,
      spos (ss.map (fun k => classOf (cc k))) (gapsF ln ss) i = ss.getD i 17 := by
    intro i hi
    have h := spos_gapsF (fun k => classOf (cc k)) ln (fun k => (hlnk k).symm) ss hne hsep i hi
    rw [hss0] at h
    omega
  -- the arrangement
  obtain ⟨cls, hcls_def⟩ : ∃ cls, cls = ss.map (fun k => classOf (cc k)) := ⟨_, rfl⟩
  obtain ⟨ori, hori_def⟩ : ∃ ori, ori = ss.map (fun k => !mirOf (cc k)) := ⟨_, rfl⟩
  obtain ⟨gl, hgl_def⟩ : ∃ gl, gl = gapsF ln ss := ⟨_, rfl⟩
  obtain ⟨tw, htw⟩ : ∃ tw, tw = (build cls ori gl).w := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wordOf (digOf H D r tw) 17 := ⟨_, rfl⟩
  have hspos : ∀ i ≤ ss.length, spos cls gl i = ss.getD i 17 := by
    rw [hcls_def, hgl_def]
    exact hspos0
  have hlc : cls.length = ss.length := by rw [hcls_def, List.length_map]
  have hlo : ori.length = ss.length := by rw [hori_def, List.length_map]
  have hlg : gl.length = ss.length := by rw [hgl_def, gapsF_length]
  have hget : ∀ s (hs : s < ss.length), ss.getD s 0 = ss[s] := fun s hs => lgetD_eq _ _ hs
  have hclsget : ∀ s (hs : s < ss.length), cls.getD s 99 = classOf (cc ss[s]) := by
    intro s hs
    rw [hcls_def, lgetD_eq (ss.map (fun k => classOf (cc k))) 99 (by rw [List.length_map]; exact hs),
      List.getElem_map]
  have horiget : ∀ s (hs : s < ss.length), ori.getD s true = !mirOf (cc ss[s]) := by
    intro s hs
    rw [hori_def, lgetD_eq (ss.map (fun k => !mirOf (cc k))) true (by rw [List.length_map]; exact hs),
      List.getElem_map]
  have hlnc : ∀ s (hs : s < ss.length), (chainOf (cls.getD s 99)).length = ln ss[s] := by
    intro s hs
    rw [hclsget s hs, hlnk]
  -- the digits of the word
  have hdig : ∀ q < 17, getW w q = digOf H D r tw q := by
    intro q hq
    rw [hw]
    exact (word_spec H D r tw).1 q hq
  have hgapdig : ∀ q < 17, getW tw q = 1 → getW w q = gapClass (H.ρ.faceLen (H.ρ.nbr D (r + q))) := by
    intro q hq h1
    rw [hdig q hq]
    unfold digOf
    rw [if_pos h1]
  have hh8c : ∀ j < 17, getW tw j ≠ 1 → getW w j = getW tw j := by
    intro j hj h1
    rw [hdig j hj]
    unfold digOf
    rw [if_neg h1]
  -- chain positions and gap positions of the template
  have hchainpos : ∀ k ∈ ss, ∀ i < ln k, getW tw (k + i) ≠ 1 := by
    intro k hk i hi
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 hk
    have hc := chainAt_slot cls ori gl 0 u i (by omega) (by omega) (by omega) (by rw [hlnc u hu]; exact hi)
    rw [hspos u (by omega), lgetD_eq _ _ hu, Nat.zero_add] at hc
    rw [htw]
    exact build_ne_one cls ori gl _ (by have := hlast _ hk; omega) hc
  have hgappos : ∀ q < 17, (∀ k ∈ ss, ∀ i < ln k, k + i ≠ q) → getW tw q = 1 := by
    intro q hq hno
    rw [htw]
    apply build_eq_one cls ori gl q hq
    cases hca : chainAt cls ori gl 0 q with
    | none => rfl
    | some v =>
      exfalso
      obtain ⟨u, i, hu, -, -, hi, hqu, -⟩ := chainAt_some cls ori gl 0 q v hca
      have hu' : u < ss.length := by omega
      rw [hspos u (by omega), lgetD_eq _ _ hu', Nat.zero_add] at hqu
      exact hno _ (List.getElem_mem hu') i (by rw [← hlnc u hu']; exact hi) hqu.symm
  -- gap values at gap positions (L5 by GapCover; no face of length 1, 2, 4, 8)
  have hh8g : ∀ j < 17, getW tw j = 1 → isGapVal (getW w j) = true := by
    intro j hj h1
    rw [hgapdig j hj h1]
    have h3 := H.three_le_faceLen (H.ρ.nbr D (r + j))
    have hU := H.faceLen_notMem_U7 (H.ρ.nbr D (r + j))
    have hn4 : H.ρ.faceLen (H.ρ.nbr D (r + j)) ≠ 4 := fun h => hU (by rw [h]; decide)
    have hn8 : H.ρ.faceLen (H.ρ.nbr D (r + j)) ≠ 8 := fun h => hU (by rw [h]; decide)
    have hn35 : ¬(H.ρ.faceLen (H.ρ.nbr D (r + j)) = 3 ∨ H.ρ.faceLen (H.ρ.nbr D (r + j)) = 5) := by
      intro h35
      obtain ⟨x, hx, i, hi, hdx⟩ := hG (r + j) h35
      have hk := (hmem _).2 ⟨relR_lt H D r x, x, hx, rfl⟩
      have hxk : cc (relR H D r x) = x := hccrel x hx
      have hpl := pathLen_cls x rfl (hcls x hx)
      have hik : i < ln (relR H D r x) := by
        rw [hlnk, hxk]
        omega
      have hdx' : H.ρ.fdart D (r + j) = H.ρ.fdart D (r + relR H D r x + i) := by
        rw [hdx, relR_dart H D hf hr x, HK.S5.fdart_fdart_face]
      have hmod : (r + j) % 17 = (r + relR H D r x + i) % 17 := by
        apply H.ρ.fdart_injOn D (by rw [hf]; exact Nat.mod_lt _ (by norm_num))
          (by rw [hf]; exact Nat.mod_lt _ (by norm_num))
        rw [fdart17_eq H D hf (Nat.mod_mod (r + j) 17), fdart17_eq H D hf (Nat.mod_mod (r + relR H D r x + i) 17)]
        exact hdx'
      have hj' : j = relR H D r x + i := by
        have := hlast _ hk
        omega
      exact hchainpos _ hk i hik (by rw [← hj']; exact h1)
    exact isGapVal_gapClass h3 (fun h => hn35 (Or.inl h)) hn4 (fun h => hn35 (Or.inr h)) hn8
  -- the realisation
  have hR : RealisesWith H D R ⟨cls, ori, gl, w⟩ r (fun s => cc (ss.getD s 0)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      have hs1 : s < ss.length := by
        have : s < cls.length := hs
        omega
      show cc (ss.getD s 0) ∈ R
      rw [hget s hs1]
      exact (hccm _ (List.getElem_mem hs1)).1
    · intro s hs s' hs' h
      have hs1 : s < ss.length := by
        have : s < cls.length := hs
        omega
      have hs2 : s' < ss.length := by
        have : s' < cls.length := hs'
        omega
      have h' : cc ss[s] = cc ss[s'] := by
        have h0' : cc (ss.getD s 0) = cc (ss.getD s' 0) := h
        rwa [hget s hs1, hget s' hs2] at h0'
      have e1 := (hccm _ (List.getElem_mem hs1)).2
      have e2 := (hccm _ (List.getElem_mem hs2)).2
      rw [h'] at e1
      exact (List.Nodup.getElem_inj hnd).1 (e1.symm.trans e2)
    · intro x hx
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 ((hmem _).2 ⟨relR_lt H D r x, x, hx, rfl⟩)
      refine ⟨i, ?_, ?_⟩
      · show i < cls.length
        omega
      · show cc (ss.getD i 0) = x
        rw [hget i hi, hix, hccrel x hx]
    · intro s hs
      have hs1 : s < ss.length := by
        have : s < cls.length := hs
        omega
      refine ⟨?_, ?_, ?_⟩
      · show classOf (cc (ss.getD s 0)) = cls.getD s 99
        rw [hclsget s hs1, hget s hs1]
      · show mirOf (cc (ss.getD s 0)) = !(ori.getD s true)
        rw [horiget s hs1, hget s hs1, Bool.not_not]
      · show (cc (ss.getD s 0)).d₀ = H.ρ.fdart D (r + spos cls gl s)
        rw [hget s hs1, hdart _ (List.getElem_mem hs1), hspos s (by omega), lgetD_eq _ _ hs1]
    · intro j hj h1
      show gapClass (H.ρ.faceLen (H.ρ.nbr D (r + j))) = getW w j
      have h1' : getW tw j = 1 := by
        rw [htw]
        exact h1
      rw [hgapdig j hj h1']
  -- the word represents the faces
  have hWR : WRep H D r w := fun j hj =>
    wordAt0 (a := ⟨cls, ori, gl, w⟩) (fun j hj h => hh8g j hj (by rw [htw]; exact h))
      (fun j hj h => by
        have h' : getW tw j ≠ 1 := by
          rw [htw]
          exact h
        have := hh8c j hj h'
        rw [htw] at this
        exact this) hR j hj
  have h3dig : ∀ i < 17, getW tw i = 3 → getW w i = 3 := by
    intro i hi h3
    rw [hh8c i hi (by omega), h3]
  -- the constraints
  have hh9 : ∀ con ∈ (build cls ori gl).cons, con.ok w = true := by
    intro con hcon
    have hcon' : con ∈ globalCons tw ++ (buildAux cls ori gl 0 w0 [] []).cons := by
      rw [htw]
      exact hcon
    rcases List.mem_append.1 hcon' with hg | hb
    · exact List.all_eq_true.1 (global_ok H D hf r w tw hWR h3dig) con hg
    · rcases mem_buildAux_cons cls ori gl 0 w0 [] [] con hb with hnil | ⟨s, hs1, -, -, hs⟩
      · simp at hnil
      · have hs' : s < ss.length := by omega
        obtain ⟨P, hPdef⟩ : ∃ P, ss[s] = P := ⟨_, rfl⟩
        have hPmem : P ∈ ss := hPdef ▸ List.getElem_mem hs'
        have hP0 : 0 + spos cls gl s = P := by
          rw [Nat.zero_add, hspos s (by omega), lgetD_eq _ _ hs', hPdef]
        have hLs : (chainOf (cls.getD s 99)).length = ln P := by rw [hlnc s hs', hPdef]
        have hxs : cls.getD s 99 = classOf (cc P) := by rw [hclsget s hs', hPdef]
        have hos : ori.getD s true = !mirOf (cc P) := by rw [horiget s hs', hPdef]
        have hcm := (hccm P hPmem).1
        have hdP := hdart P hPmem
        have hP17 := hlast P hPmem
        have hface : ∀ m, H.ρ.nbr D (r + (P + m) % 17) = H.ρ.nbr (cc P).d₀ m := by
          intro m
          rw [hdP, R10F.Arr17C.nbr_fdart]
          exact Arr17S.nbr_congr H D (by rw [hf]; omega)
        have hgB : getW tw ((P + 16) % 17) = 1 := by
          apply hgappos _ (Nat.mod_lt _ (by norm_num))
          intro k hk i hi heq
          have hk17 := hlast k hk
          rcases Nat.lt_or_ge k P with hkP | hkP
          · have := hpair k hk P hPmem hkP
            omega
          · omega
        have hgA : getW tw ((P + ln P) % 17) = 1 := by
          apply hgappos _ (Nat.mod_lt _ (by norm_num))
          intro k hk i hi heq
          rcases Nat.lt_trichotomy k P with hkP | rfl | hkP
          · have := hpair k hk P hPmem hkP
            omega
          · omega
          · have := hpair P hPmem k hk hkP
            omega
        have hok := slot_ok H hf (cc P) (hpi _ hcm) (x := cls.getD s 99) hxs.symm
          (by rw [hxs]; exact hp _ (cls_mem hC hcm)) (o := ori.getD s true)
          (by rw [hos, Bool.not_not]) (p := 0 + spos cls gl s) (w := w)
          (by rw [hP0, hgapdig _ (Nat.mod_lt _ (by norm_num)) hgB, ← hface 16])
          (by rw [hP0]; exact hh8g _ (Nat.mod_lt _ (by norm_num)) hgB)
          (by rw [hP0, hLs, hgapdig _ (Nat.mod_lt _ (by norm_num)) hgA, ← hface (ln P)])
          (by rw [hP0, hLs]; exact hh8g _ (Nat.mod_lt _ (by norm_num)) hgA)
        exact List.all_eq_true.1 hok con hs
  -- the conjuncts of `validArr`
  have hh1 : cls.head? = (x0 :: pt).head? := by
    simp [hcls_def, hhead, hcc0, hcx0]
  have hmemcc : ∀ x, x ∈ ss.map cc ↔ x ∈ R := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact (hccm k hk).1
    · intro hx
      exact List.mem_map.2 ⟨relR H D r x, (hmem _).2 ⟨relR_lt H D r x, x, hx, rfl⟩, hccrel x hx⟩
  have hndcc : (ss.map cc).Nodup := by
    apply List.Nodup.map_on _ hnd
    intro k hk k' hk' h
    have e1 := (hccm k hk).2
    have e2 := (hccm k' hk').2
    rw [h] at e1
    exact e1.symm.trans e2
  have hh2 : ∀ k < 23, cls.count k = (x0 :: pt).count k := by
    intro k _
    have hl : cls = (ss.map cc).map classOf := by
      rw [hcls_def, List.map_map]
      all_goals rfl
    rw [hl, count_map_perm hndcc hmemcc classOf k]
    exact hC k
  have hh6 : cls.foldl (fun s c => s + (chainOf c).length) 0 + gl.foldl (· + ·) 0 = 17 := by
    rw [sum_spos cls gl (by omega), hspos cls.length (by omega),
      lgetD_def ss 17 (n := cls.length) (by omega)]
  refine ⟨⟨cls, ori, gl, w⟩, ?_, ⟨r, fun s => cc (ss.getD s 0), hR⟩⟩
  apply validArr_of
  · exact hh1
  · exact hh2
  · show cls.length = ori.length
    omega
  · show cls.length = gl.length
    omega
  · show ∀ g ∈ gl, 1 ≤ g
    rw [hgl_def]
    exact gapsF_pos ln ss hsep
  · exact hh6
  · show w < 2 ^ 68
    rw [hw]
    exact (word_spec H D r tw).2
  · intro j hj h1
    exact hh8g j hj (by rw [htw]; exact h1)
  · intro j hj h1
    have h' : getW tw j ≠ 1 := by
      rw [htw]
      exact h1
    have := hh8c j hj h'
    rw [htw] at this
    exact this
  · exact hh9

/-- **`Arr17Complete` holds at every point of the size-17 model.** -/
theorem arr17Complete_proved (H : HK.HKData G) : ∀ p ∈ T54M.pts120, Arr17Complete H p := by
  intro p hp
  unfold Arr17Complete
  intro D hf R hF hC hG
  obtain ⟨hne, hcls⟩ := pts120_ok p hp
  exact arr17_exists H D hf R hF hC hG hne hcls

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.pts120_ok
#print axioms Erdos64.Planar.Top.ARRC.arr17_exists
#print axioms Erdos64.Planar.Top.ARRC.arr17Complete_proved

#print axioms Erdos64.Planar.Top.ARRC.lgetD_eq
#print axioms Erdos64.Planar.Top.ARRC.lgetD_def
