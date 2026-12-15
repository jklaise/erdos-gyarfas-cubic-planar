/-
Erdős Problem 64 for cubic planar graphs: slot positions and the data of a FAM object (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M22FamN4b

/-!
# Slots and the data of a FAM object

* `arr_facts`: a valid arrangement has lists of equal length, gaps at least 1, and total length 17.
* `spos_total`, `spos_mono`: a slot ends before the next slot starts, and before 17.
* `slotOf_eq`: a chain position of slot `s` has `slotOf = s + 1`.
* `objData`: an object with a value gives a start `st`, a length `len` (`1 ≤ len ≤ 16`) whose positions are positions
  of the object, and for every rebase `t` a block at `(st + 17 - t) % 17` with `p = len + 1`, the value, and the vertex
  control of `famBlocks_false`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem foldl_chain : ∀ (l : List ℕ) (init : ℕ),
    l.foldl (fun s c => s + (chainOf c).length) init = init + (l.map fun c => (chainOf c).length).sum
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_chain xs, List.map_cons, List.sum_cons]
    omega

theorem foldl_add_id : ∀ (l : List ℕ) (init : ℕ), l.foldl (· + ·) init = init + l.sum
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_add_id xs, List.sum_cons]
    omega

theorem foldl_add_getD : ∀ (l : List (Option ℕ)) (init : ℕ),
    l.foldl (fun s x => s + x.getD 0) init = init + (l.map fun x => x.getD 0).sum
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_add_getD xs, List.map_cons, List.sum_cons]
    omega

/-- The facts of a valid arrangement used here. -/
theorem arr_facts {p : List ℕ} {a : Arr} (hv : validArr p a = true) :
    a.cls.length = a.ori.length ∧ a.cls.length = a.gl.length ∧ (∀ g ∈ a.gl, 1 ≤ g) ∧
      (a.cls.map fun c => (chainOf c).length).sum + a.gl.sum = 17 := by
  have h := hv
  simp only [validArr, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩, -⟩ := h
  refine ⟨h3, h4, h5, ?_⟩
  rw [foldl_chain, foldl_add_id] at h6
  omega

theorem spos_total : ∀ (cs gs : List ℕ) (s : ℕ), cs.length = gs.length → s < cs.length →
    spos cs gs s + (chainOf (cs.getD s 99)).length + gs.getD s 0 ≤
      (cs.map fun c => (chainOf c).length).sum + gs.sum
  | [], _, _, _, hs => by simp at hs
  | _ :: _, [], _, hl, _ => by simp at hl
  | c :: cs, g :: gs, 0, _, _ => by
    rw [spos_zero]
    simp only [List.getD_cons_zero, List.map_cons, List.sum_cons]
    omega
  | c :: cs, g :: gs, s + 1, hl, hs => by
    rw [spos_succ]
    simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
    have := spos_total cs gs s (by simpa using hl) (by simpa using hs)
    omega

theorem spos_mono : ∀ (cs gs : List ℕ) (s1 s2 : ℕ), s1 < s2 → s2 ≤ cs.length → s2 ≤ gs.length →
    spos cs gs s1 + (chainOf (cs.getD s1 99)).length + gs.getD s1 0 ≤ spos cs gs s2
  | _, _, _, 0, h12, _, _ => absurd h12 (Nat.not_lt_zero _)
  | [], _, _, _ + 1, _, h2c, _ => by simp at h2c
  | _ :: _, [], _, _ + 1, _, _, h2g => by simp at h2g
  | c :: cs, g :: gs, 0, s2 + 1, _, _, _ => by
    rw [spos_zero, spos_succ]
    simp only [List.getD_cons_zero]
    omega
  | c :: cs, g :: gs, s1 + 1, s2 + 1, h12, h2c, h2g => by
    rw [spos_succ, spos_succ]
    simp only [List.getD_cons_succ]
    have := spos_mono cs gs s1 s2 (by omega) (by simpa using h2c) (by simpa using h2g)
    omega

theorem slotGet_eq_getElem (sl : List R10F.Arr17C.Slot) (i : ℕ) (hi : i < sl.length) :
    R10F.Arr17C.slotGet sl i = sl[i] := by
  unfold R10F.Arr17C.slotGet
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The slot of a chain position.** -/
theorem slotOf_eq (cs : List ℕ) (os : List Bool) (gs : List ℕ) (hlo : cs.length = os.length)
    (hlg : cs.length = gs.length) (s k : ℕ) (hs : s < cs.length) (hk : k < (chainOf (cs.getD s 99)).length) :
    R10F.Arr17C.slotOf (R10F.Arr17C.slots cs os gs 0) (spos cs gs s + k) = s + 1 := by
  have hsp := slots_spec cs os gs 0 hlo hlg
  have hget : ∀ i < cs.length, (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs 0) i).p = spos cs gs i ∧
      (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs 0) i).L = (chainOf (cs.getD i 99)).length := by
    intro i hi
    obtain ⟨-, -, h3, h4⟩ := hsp.2 i hi
    exact ⟨by rw [h3, Nat.zero_add], h4⟩
  rcases slotOf_key (R10F.Arr17C.slots cs os gs 0) (spos cs gs s + k) with ⟨h0, -⟩ | ⟨x, hx, hP, heq⟩
  · exact absurd h0 (slotOf_ne_zero _ _ s (by rw [hsp.1]; exact hs) (by rw [(hget s hs).1]; omega)
      (by rw [(hget s hs).1, (hget s hs).2]; omega))
  · obtain ⟨hi, hx1⟩ := mem_zip_range hx
    rw [heq]
    have hil : x.2 < cs.length := by rw [← hsp.1]; exact hi
    have hP' : (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs 0) x.2).p ≤ spos cs gs s + k ∧
        spos cs gs s + k < (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs 0) x.2).p +
          (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs 0) x.2).L := by
      rw [slotGet_eq_getElem _ _ hi, ← hx1]
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hP
    rw [(hget x.2 hil).1, (hget x.2 hil).2] at hP'
    by_contra hne
    have hne' : x.2 ≠ s := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have := spos_mono cs gs x.2 s h (by omega) (by omega)
      omega
    · have := spos_mono cs gs s x.2 h (by omega) (by omega)
      omega

theorem objVal_face (sl : List R10F.Arr17C.Slot) (w a' b v' : ℕ) :
    R10F.Arr17C.objVal sl w (0, a', b, v') = if R10F.Arr17C.known w a' then some (getW w a' - 2) else none :=
  rfl

theorem objVal_run (sl : List R10F.Arr17C.Slot) (w a' b v' : ℕ) :
    R10F.Arr17C.objVal sl w (1, a', b, v') = (R10F.Arr17C.runBnd sl w a' b).bind fun bd =>
      if 2 * b ≤ bd then some (bd - 2 * b) else none :=
  rfl

theorem objVal_clu (sl : List R10F.Arr17C.Slot) (w k a' b v' : ℕ) :
    R10F.Arr17C.objVal sl w (k + 2, a', b, v') =
      if a' < sl.length && (R10F.Arr17C.omegaOf (R10F.Arr17C.slotGet sl a').c).contains v' then some v'
      else none :=
  rfl

theorem objPos_face (sl : List R10F.Arr17C.Slot) (a' b v' : ℕ) : R10F.Arr17C.objPos sl (0, a', b, v') = [a'] :=
  rfl

theorem objPos_run (sl : List R10F.Arr17C.Slot) (a' b v' : ℕ) :
    R10F.Arr17C.objPos sl (1, a', b, v') = (List.range b).map fun t => (a' + t) % 17 :=
  rfl

theorem objPos_clu (sl : List R10F.Arr17C.Slot) (k a' b v' : ℕ) :
    R10F.Arr17C.objPos sl (k + 2, a', b, v') = (List.range 17).filter fun q => R10F.Arr17C.slotOf sl q == a' + 1 :=
  rfl

/-- **The data of a FAM object.** -/
theorem objData {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hf : H.ρ.faceLen (H.ρ.face D) = 17) {r0 : ℕ} {c : ℕ → Cluster H (H.ρ.face D)}
    (hR : R10F.Arr17C.RealisesWith H D R a r0 c) {p : List ℕ} (hv : validArr p a = true)
    (hW : WordOK H D r0 a.word) (hS : SlotOK H D r0 (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word)
    (k a' b v' v : ℕ)
    (hov : R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word (k, a', b, v') = some v)
    (hocc : (k == 0 || k == 1 || ([(3, 3), (6, 3), (6, 4)] : List (ℕ × ℕ)).contains
      ((R10F.Arr17C.slotGet (R10F.Arr17C.slots a.cls a.ori a.gl 0) a').c, v')) = true) :
    ∃ st len, st < 17 ∧ 1 ≤ len ∧ len ≤ 16 ∧
      (∀ i < len, (st + i) % 17 ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) (k, a', b, v')) ∧
      ∀ t < 17, ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (st + 17 - t) % 17 ∧
        B.p = len + 1 ∧ B.W.length - B.p = v ∧ ∀ x ∈ B.W,
          (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
          ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [objVal_face, Option.ite_none_right_eq_some] at hov
    obtain ⟨hkn, hv'⟩ := hov
    have hv2 := Option.some.inj hv'
    have ha17 : a' < 17 := by
      by_contra hc
      have h0 := getW_big (word_lt hv) (show 17 ≤ a' by omega)
      unfold R10F.Arr17C.known at hkn
      rw [h0] at hkn
      exact absurd hkn (by decide)
    refine ⟨a', 1, ha17, le_rfl, by norm_num, fun i hi => ?_, fun t ht => ?_⟩
    · rw [objPos_face, show i = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt ha17]
      exact List.mem_singleton_self _
    · obtain ⟨B, hok, hs, hp, hval, hctl⟩ := obj_face H D hf r0 a.word hW t a' ht hkn
      exact ⟨B, hok, hs, by rw [hp], by rw [hval, hv2], fun x hx => Or.inl (hctl x hx)⟩
  by_cases hk1 : k = 1
  · subst hk1
    rw [objVal_run, Option.bind_eq_some_iff] at hov
    obtain ⟨bd, hbd, hv'⟩ := hov
    rw [Option.ite_none_right_eq_some] at hv'
    obtain ⟨h2b, hv''⟩ := hv'
    have hv2 := Option.some.inj hv''
    obtain ⟨hb2, hb15, -, -, -⟩ := runBnd_facts hbd
    refine ⟨a' % 17, b, Nat.mod_lt _ (by norm_num), by omega, by omega, fun i hi => ?_, fun t ht => ?_⟩
    · rw [objPos_run, List.mem_map]
      exact ⟨i, List.mem_range.2 hi, by omega⟩
    · obtain ⟨B, hok, hs, hp, hval, hctl⟩ := obj_run H D hf r0 _ a.word hW hS t a' b bd ht hbd h2b
      exact ⟨B, hok, by rw [hs]; omega, hp, by rw [hval, hv2], fun x hx => Or.inl (hctl x hx)⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [objVal_clu, Option.ite_none_right_eq_some] at hov
  obtain ⟨hcond, hv'⟩ := hov
  have hv2 := Option.some.inj hv'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨ha', -⟩ := hcond
  obtain ⟨hlo, hlg, hgl1, h17⟩ := arr_facts hv
  have hsp := slots_spec a.cls a.ori a.gl 0 hlo hlg
  have ha'c : a' < a.cls.length := by rw [← hsp.1]; exact ha'
  obtain ⟨hcl, -, -, -⟩ := hsp.2 a' ha'c
  rw [show (k' + 2 == 0) = false from rfl, show (k' + 2 == 1) = false from rfl, Bool.false_or, Bool.false_or,
    hcl] at hocc
  simp only [List.contains_iff_mem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hocc
  have hocc' : (a.cls.getD a' 99, v) = (3, 3) ∨ (a.cls.getD a' 99, v) = (6, 3) ∨
      (a.cls.getD a' 99, v) = (6, 4) := by
    rw [← hv2]
    exact hocc
  have htot := spos_total a.cls a.gl a' hlg ha'c
  have hg1 : 1 ≤ a.gl.getD a' 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hgl1 _ (List.getElem_mem _)
  have hL1 : 1 ≤ (chainOf (a.cls.getD a' 99)).length := by
    rcases hocc' with h | h | h <;> (simp only [Prod.mk.injEq] at h; rw [h.1]; decide)
  refine ⟨spos a.cls a.gl a', (chainOf (a.cls.getD a' 99)).length, by omega, hL1, by omega,
    fun i hi => ?_, fun t ht => ?_⟩
  · rw [objPos_clu, Nat.mod_eq_of_lt (show spos a.cls a.gl a' + i < 17 by omega), List.mem_filter,
      List.mem_range]
    refine ⟨by omega, ?_⟩
    rw [slotOf_eq a.cls a.ori a.gl hlo hlg a' i ha'c hi]
    exact beq_self_eq_true _
  · exact obj_clu hf hR t a' v ht ha'c (by omega) hocc'

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.slotOf_eq
#print axioms Erdos64.Planar.Top.T54M.objData
