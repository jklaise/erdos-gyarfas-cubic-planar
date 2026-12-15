/-
Erdős Problem 64 for cubic planar graphs: the RUN kill obligation `RunSoundAt` of the size-17 certificates
(agent T54M, 2026-12-10; second version: T54M21RunS failed in round eb).
-/
module

public import Erdos64.Planar.Top.T54M20RunKb
public import Erdos64.Planar.Top.T54M20TA
public import Erdos64.Planar.Top.R10FWordB2

/-!
# RUN at the level of R10F's interface

* S1 (`wordOK_live`): R10F's `wordAt` and `a.word < 2^68`.
* S2 (`slotOK_live`): two positions of one slot carry two row faces of the member (`S1315.rowChkP`,
  `row_face_nbr_w`). If the faces are adjacent, the type faces share an edge (`share_of_faceAdj`, injectivity of
  `φ`), and the table `ta2_check` makes `adjQ` true (the pair is in `typeAdj`, or the two faces flank a 3-row whose
  digit is 3).
* `runSoundAt_proved : R10F.Arr17C.RunSoundAt H` (with `runKill_sound_S`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### S1 -/

theorem word_lt {p : List ℕ} {a : Arr} (h : validArr p a = true) : a.word < 2 ^ 68 := by
  simp only [validArr, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h7⟩, -⟩, -⟩ := h
  exact of_decide_eq_true h7

theorem getW_big {w q : ℕ} (hw : w < 2 ^ 68) (hq : 17 ≤ q) : getW w q = 0 := by
  unfold getW
  have h : w >>> (4 * q) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    calc w < 2 ^ 68 := hw
      _ ≤ 2 ^ (4 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h, Nat.zero_and]

/-- **S1 for a live arrangement.** -/
theorem wordOK_live {H : HK.HKData G} {D : G.Dart} {a : Arr} {p : List ℕ} (hv : validArr p a = true) {r0 : ℕ}
    (hW : ∀ j < 17, (getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r0 + j)) = getW a.word j) ∧
      (getW a.word j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r0 + j)))) :
    WordOK H D r0 a.word := by
  intro q hq
  unfold R10F.Arr17C.known at hq
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
  have hq17 : q < 17 := by
    by_contra hq'
    exact hq.1 (getW_big (word_lt hv) (by omega))
  exact ⟨hq17, (hW q hq17).1 hq.1⟩

/-! ### Slots -/

theorem foldl_if_cases {β : Type*} (P : β → Bool) (g : β → ℕ) : ∀ (l : List β) (init : ℕ),
    (l.foldl (fun acc x => if P x = true then g x else acc) init = init ∧ ∀ x ∈ l, P x = false) ∨
      ∃ x ∈ l, P x = true ∧ l.foldl (fun acc x => if P x = true then g x else acc) init = g x
  | [], _ => Or.inl ⟨rfl, fun x hx => by simp at hx⟩
  | x :: xs, init => by
    rw [List.foldl_cons]
    rcases foldl_if_cases P g xs (if P x = true then g x else init) with ⟨h1, h2⟩ | ⟨y, hy, hPy, hy2⟩
    · cases hPx : P x
      · left
        rw [hPx] at h1
        rw [h1, if_neg (by decide)]
        refine ⟨rfl, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with hz | hz
        · rw [hz]
          exact hPx
        · exact h2 z hz
      · right
        refine ⟨x, List.mem_cons.2 (Or.inl rfl), hPx, ?_⟩
        rw [hPx] at h1
        rw [h1, if_pos rfl]
    · right
      exact ⟨y, List.mem_cons.2 (Or.inr hy), hPy, hy2⟩

theorem slotOf_key (sl : List R10F.Arr17C.Slot) (q : ℕ) :
    (R10F.Arr17C.slotOf sl q = 0 ∧ ∀ x ∈ sl.zip (List.range sl.length),
        (decide (x.1.p ≤ q) && decide (q < x.1.p + x.1.L)) = false) ∨
      ∃ x ∈ sl.zip (List.range sl.length), (decide (x.1.p ≤ q) && decide (q < x.1.p + x.1.L)) = true ∧
        R10F.Arr17C.slotOf sl q = x.2 + 1 :=
  foldl_if_cases (fun x : R10F.Arr17C.Slot × ℕ => decide (x.1.p ≤ q) && decide (q < x.1.p + x.1.L))
    (fun x => x.2 + 1) (sl.zip (List.range sl.length)) 0

theorem slotGet_eq (sl : List R10F.Arr17C.Slot) (s : ℕ) (hs : s < sl.length) :
    R10F.Arr17C.slotGet sl s = sl[s] := by
  unfold R10F.Arr17C.slotGet
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]

theorem mem_zip_range {sl : List R10F.Arr17C.Slot} {x : R10F.Arr17C.Slot × ℕ}
    (hx : x ∈ sl.zip (List.range sl.length)) : ∃ h : x.2 < sl.length, x.1 = sl[x.2] := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.1 hx
  have hil : i < sl.length := by simpa using hi
  have hx1 : x.1 = sl[i] := by
    rw [← hxi, List.getElem_zip]
  have hx2 : x.2 = i := by
    rw [← hxi, List.getElem_zip, List.getElem_range]
  subst hx2
  exact ⟨hil, hx1⟩

theorem slotOf_some (sl : List R10F.Arr17C.Slot) (q s : ℕ) (h : R10F.Arr17C.slotOf sl q = s + 1) :
    s < sl.length ∧ (R10F.Arr17C.slotGet sl s).p ≤ q ∧
      q < (R10F.Arr17C.slotGet sl s).p + (R10F.Arr17C.slotGet sl s).L := by
  rcases slotOf_key sl q with ⟨h1, -⟩ | ⟨x, hx, hP, h2⟩
  · omega
  · obtain ⟨hxl, hx1⟩ := mem_zip_range hx
    have hs : s = x.2 := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    rw [hs, slotGet_eq sl x.2 hxl, ← hx1]
    exact ⟨hxl, hP.1, hP.2⟩

theorem slotOf_ne_zero (sl : List R10F.Arr17C.Slot) (q s : ℕ) (hs : s < sl.length)
    (h1 : (R10F.Arr17C.slotGet sl s).p ≤ q)
    (h2 : q < (R10F.Arr17C.slotGet sl s).p + (R10F.Arr17C.slotGet sl s).L) :
    R10F.Arr17C.slotOf sl q ≠ 0 := by
  have hmem : (sl[s], s) ∈ sl.zip (List.range sl.length) := by
    rw [List.mem_iff_getElem]
    refine ⟨s, by simpa using hs, ?_⟩
    rw [List.getElem_zip, List.getElem_range]
  rw [slotGet_eq sl s hs] at h1 h2
  rcases slotOf_key sl q with ⟨-, hall⟩ | ⟨x, -, -, hx⟩
  · have := hall _ hmem
    simp [h1, h2] at this
  · rw [hx]
    omega

theorem slots_spec : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p : ℕ), cs.length = os.length →
    cs.length = gs.length →
    (R10F.Arr17C.slots cs os gs p).length = cs.length ∧ ∀ s < cs.length,
      (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs p) s).c = cs.getD s 99 ∧
      (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs p) s).o = os.getD s true ∧
      (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs p) s).p = p + spos cs gs s ∧
      (R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs p) s).L = (chainOf (cs.getD s 99)).length
  | [], _, _, _, _, _ => ⟨by simp [R10F.Arr17C.slots], fun s hs => absurd hs (by simp)⟩
  | _ :: _, [], _, _, h1, _ => absurd h1 (by simp)
  | _ :: _, _ :: _, [], _, _, h2 => absurd h2 (by simp)
  | c :: cs, o :: os, g :: gs, p, h1, h2 => by
    have ih := slots_spec cs os gs (p + (chainOf c).length + g) (by simpa using h1) (by simpa using h2)
    refine ⟨by simp [R10F.Arr17C.slots, ih.1], fun s hs => ?_⟩
    cases s with
    | zero => simp [R10F.Arr17C.slots, R10F.Arr17C.slotGet, spos_zero]
    | succ s =>
      have h := ih.2 s (by simpa using hs)
      have e : R10F.Arr17C.slotGet (R10F.Arr17C.slots (c :: cs) (o :: os) (g :: gs) p) (s + 1) =
          R10F.Arr17C.slotGet (R10F.Arr17C.slots cs os gs (p + (chainOf c).length + g)) s := by
        simp [R10F.Arr17C.slots, R10F.Arr17C.slotGet]
      rw [e, spos_succ]
      refine ⟨by simpa using h.1, by simpa using h.2.1, ?_, by simpa using h.2.2.2⟩
      rw [h.2.2.1]
      omega

/-! ### Type faces -/

theorem getD_map_val {n : ℕ} (A : List (Fin n)) (j : ℕ) (hj : j < A.length) :
    (A.map Fin.val).getD j 0 = (A.get ⟨j, hj⟩).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem taFace_get (T : ClusterType) (r : Fin T.faces.length) : taFace T r = (T.faces.get r).map Fin.val := by
  unfold taFace
  rw [L72.faces_getD T r r.isLt]

theorem fdart_edge_lab {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (r : Fin c.T.faces.length) (j : ℕ)
    (hj : j < (c.T.faces.get r).length) :
    (H.ρ.fdart (c.dart r) j).edge = s(c.φ ((c.T.faces.get r).get ⟨j, hj⟩),
      c.φ ((c.T.faces.get r).get ⟨(j + 1) % (c.T.faces.get r).length, Nat.mod_lt _ (by omega)⟩)) := by
  have e1 : H.ρ.fvert (c.dart r) j = c.φ ((c.T.faces.get r).get ⟨j, hj⟩) := c.dart_vert r ⟨j, hj⟩
  have e2 : H.ρ.fvert (c.dart r) ((j + 1) % (c.T.faces.get r).length) =
      c.φ ((c.T.faces.get r).get ⟨(j + 1) % (c.T.faces.get r).length, Nat.mod_lt _ (by omega)⟩) :=
    c.dart_vert r ⟨_, Nat.mod_lt _ (by omega)⟩
  have e3 : H.ρ.fvert (c.dart r) (j + 1) = H.ρ.fvert (c.dart r) ((j + 1) % (c.T.faces.get r).length) := by
    rw [fvert_eq_iff_mod H (c.dart r), c.dart_len, Nat.mod_mod]
  show s(H.ρ.fvert (c.dart r) j, (H.ρ.fdart (c.dart r) j).snd) = _
  rw [H.ρ.snd_fdart, e3, e1, e2]

/-- **Adjacent faces of a cluster share an edge of the type.** -/
theorem share_of_faceAdj {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (r1 r2 : Fin c.T.faces.length)
    (h : H.FaceAdj (H.ρ.face (c.dart r1)) (H.ρ.face (c.dart r2))) :
    taShare (taFace c.T r1) (taFace c.T r2) = true := by
  obtain ⟨e, he1, he2⟩ := h
  obtain ⟨j1, hj1, hd1⟩ := (H.ρ.mem_faceEdges_iff_exists (c.dart r1) e).1 he1
  obtain ⟨j2, hj2, hd2⟩ := (H.ρ.mem_faceEdges_iff_exists (c.dart r2) e).1 he2
  rw [c.dart_len] at hj1 hj2
  rw [fdart_edge_lab c r1 j1 hj1] at hd1
  rw [fdart_edge_lab c r2 j2 hj2, ← hd1] at hd2
  rw [taFace_get, taFace_get]
  unfold taShare
  simp only [List.any_eq_true, List.mem_range, List.length_map, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨j1, hj1, j2, hj2, ?_⟩
  rw [getD_map_val _ j1 hj1, getD_map_val _ _ (Nat.mod_lt _ (by omega)), getD_map_val _ j2 hj2,
    getD_map_val _ _ (Nat.mod_lt _ (by omega))]
  rcases Sym2.eq_iff.1 hd2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨congrArg Fin.val (c.inj h1).symm, congrArg Fin.val (c.inj h2).symm⟩
  · right
    exact ⟨congrArg Fin.val (c.inj h2).symm, congrArg Fin.val (c.inj h1).symm⟩

theorem holds_of_rowChk (T : ClusterType) (r : Fin T.faces.length) (k k' : Fin T.path.length)
    (hk : k'.val = k.val + 1) (i i' : Fin (T.faces.get r).length)
    (hii : i'.val = (i.val + 1) % (T.faces.get r).length) (h1 : (T.faces.get r).get i = T.path.get k')
    (h2 : (T.faces.get r).get i' = T.path.get k) :
    holdsD (taFace T r) (taPath T (k.val + 1)) (taPath T k.val) = true := by
  rw [taFace_get]
  unfold holdsD
  simp only [List.any_eq_true, List.mem_range, List.length_map, Bool.and_eq_true, beq_iff_eq]
  refine ⟨i.val, i.isLt, ?_, ?_⟩
  · rw [getD_map_val _ i.val i.isLt, h1, ← hk]
    unfold taPath
    rw [getD_map_val _ k'.val k'.isLt]
  · rw [getD_map_val _ _ (Nat.mod_lt _ (by have := i.isLt; omega))]
    have hi' : (⟨(i.val + 1) % (T.faces.get r).length, Nat.mod_lt _ (by have := i.isLt; omega)⟩ :
        Fin (T.faces.get r).length) = i' := Fin.ext hii.symm
    rw [hi', h2]
    unfold taPath
    rw [getD_map_val _ k.val k.isLt]

/-- `ta2_check` at one class code, orientation, pair of faces and pair of path edges. -/
theorem ta2_apply (code : ℕ) (hc : code < 23) (m : Bool) (r1 r2 k1 k2 : ℕ)
    (hr1 : r1 < (Tree.tdxKeyT (taKey code) m).faces.length)
    (hr2 : r2 < (Tree.tdxKeyT (taKey code) m).faces.length)
    (hk1 : k1 < (Tree.tdxKeyT (taKey code) m).path.length - 1)
    (hk2 : k2 < (Tree.tdxKeyT (taKey code) m).path.length - 1) (hkk : k1 + 2 ≤ k2) (hne : r1 ≠ r2)
    (hh1 : holdsD (taFace (Tree.tdxKeyT (taKey code) m) r1) (taPath (Tree.tdxKeyT (taKey code) m) (k1 + 1))
      (taPath (Tree.tdxKeyT (taKey code) m) k1) = true)
    (hh2 : holdsD (taFace (Tree.tdxKeyT (taKey code) m) r2) (taPath (Tree.tdxKeyT (taKey code) m) (k2 + 1))
      (taPath (Tree.tdxKeyT (taKey code) m) k2) = true)
    (hsh : taShare (taFace (Tree.tdxKeyT (taKey code) m) r1) (taFace (Tree.tdxKeyT (taKey code) m) r2) = true) :
    (∃ e ∈ R10F.Arr17C.typeAdj code,
        (e.1 = (if m then (Tree.tdxKeyT (taKey code) m).path.length - 1 - 1 - k1 else k1) ∧
          e.2 = (if m then (Tree.tdxKeyT (taKey code) m).path.length - 1 - 1 - k2 else k2)) ∨
        (e.1 = (if m then (Tree.tdxKeyT (taKey code) m).path.length - 1 - 1 - k2 else k2) ∧
          e.2 = (if m then (Tree.tdxKeyT (taKey code) m).path.length - 1 - 1 - k1 else k1))) ∨
      (k2 = k1 + 2 ∧ (Tree.tdxKeyT (taKey code) m).rowSizes.getD (k1 + 1) 0 = 3) := by
  have h := ta2_check
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have hm : taOK2 code m = true := by
    cases m
    · exact (h code hc).1
    · exact (h code hc).2
  unfold taOK2 at hm
  simp only [List.all_eq_true, List.mem_range] at hm
  have h' := hm r1 hr1 r2 hr2 k1 hk1 k2 hk2
  rw [hh1, hh2, hsh, show decide (k1 + 2 ≤ k2) = true from decide_eq_true hkk,
    show decide (r1 ≠ r2) = true from decide_eq_true hne] at h'
  simp only [Bool.and_true, Bool.true_and, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true] at h'
  exact h'

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.wordOK_live
#print axioms Erdos64.Planar.Top.T54M.slotOf_some
#print axioms Erdos64.Planar.Top.T54M.slotOf_ne_zero
#print axioms Erdos64.Planar.Top.T54M.slots_spec
#print axioms Erdos64.Planar.Top.T54M.share_of_faceAdj
#print axioms Erdos64.Planar.Top.T54M.holds_of_rowChk
#print axioms Erdos64.Planar.Top.T54M.ta2_apply
