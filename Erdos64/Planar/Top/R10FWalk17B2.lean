/-
Erdős Problem 64 for cubic planar graphs: the tree walk of the size-17 certificates, part B (agent R10F, 2026-12-11;
second version: the first, `R10FWalk17B`, failed in `scan_21` and `scan_22`).
The soundness of the task-stack check `chkLoop`: if the check succeeds on a code list whose MAX and FAM records pass the
scan (`scanRecs`), and every placeholder leaf satisfies a predicate `P` that excludes the arrangement, then no live
normalised arrangement extends a task word of the stack.
-/
module

public import Erdos64.Planar.Top.R10FWalk17A2
public import Erdos64.Planar.Top.R10FScan17

/-!
# Tree walk, part B: `chkLoop`

* `MaxSound15`: the MAX obligation on the 15 pairs of the certificates.
* `PhAll P fuel st code`: `P` at the word of every `23` leaf (mirrors `chkLoop`).
* `scan_*`: one record of `scanRecs`.
* `slotGet_c`, `famOccurs_of`: the FAM restriction of the scan is T54M's `famOccurs`.
* `chkLoop_step`: one step of `chkLoop`.
* `chkLoop_scan`: the scan holds on the code that `chkLoop` returns.
* `chkLoop_sound`: the tree walk.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The MAX obligation on the 15 pairs of the certificates** (`allowed15`, checked by `scanRecs`). -/
def MaxSound15 (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (s pid : ℕ), Live H D R a → Normal a →
    (a.cls.getD s 99, pid) ∈ allowed15 → maxKill (slots a.cls a.ori a.gl 0) a.word s pid = true → False

/-- **The placeholder leaves of a task stack**: `P` at the word of every `23` leaf (mirrors `chkLoop`). -/
def PhAll (P : ℕ → Prop) : ℕ → List (List ℕ × ℕ × ℕ) → List ℕ → Prop
  | _, [], _ => True
  | 0, _ :: _, _ => True
  | fuel + 1, (gaps, w, _) :: st, code =>
    match code with
    | 13 :: rest => PhAll P fuel st rest
    | 20 :: _ :: _ :: rest => PhAll P fuel st rest
    | 21 :: n :: rest => PhAll P fuel st (rest.drop (4 * n))
    | 22 :: _ :: _ :: rest => PhAll P fuel st rest
    | 23 :: _ :: rest => P w ∧ PhAll P fuel st rest
    | 12 :: rest =>
      match gaps with
      | [] => True
      | h :: gs => PhAll P fuel ([6, 7, 9, 10, 0].map (fun v => (gs, setW w h v, h)) ++ st) rest
    | _ => True

/-! ### The scan, one record -/

theorem scan_skip1 {order : List ℕ} {amax afam : List (ℕ × ℕ)} {F r : ℕ} {rest : List ℕ}
    (hr : r ≠ 20 ∧ r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 23) (h : scanRecs order amax afam F (r :: rest) = true) :
    ∃ F', scanRecs order amax afam F' rest = true := by
  cases F with
  | zero => simp [scanRecs] at h
  | succ F =>
    refine ⟨F, ?_⟩
    simp only [scanRecs, if_neg hr.2.2.1, if_neg hr.1, if_neg hr.2.1, if_neg hr.2.2.2] at h
    exact h

theorem scan_20 {order : List ℕ} {amax afam : List (ℕ × ℕ)} {F i r : ℕ} {rest : List ℕ}
    (h : scanRecs order amax afam F (20 :: i :: r :: rest) = true) : ∃ F', scanRecs order amax afam F' rest = true := by
  cases F with
  | zero => simp [scanRecs] at h
  | succ F =>
    change scanRecs order amax afam F ((i :: r :: rest).drop 2) = true at h
    exact ⟨F, h⟩

theorem scan_21 {order : List ℕ} {amax afam : List (ℕ × ℕ)} {F n : ℕ} {rest : List ℕ}
    (h : scanRecs order amax afam F (21 :: n :: rest) = true) :
    famObjsOK order afam (rest.take (4 * n)) = true ∧ ∃ F', scanRecs order amax afam F' (rest.drop (4 * n)) = true := by
  cases F with
  | zero => simp [scanRecs] at h
  | succ F =>
    change (famObjsOK order afam (rest.take (4 * n)) && scanRecs order amax afam F (rest.drop (4 * n))) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, F, h.2⟩

theorem scan_22 {order : List ℕ} {amax afam : List (ℕ × ℕ)} {F s pid : ℕ} {rest : List ℕ}
    (h : scanRecs order amax afam F (22 :: s :: pid :: rest) = true) :
    amax.contains (order.getD s 99, pid) = true ∧ ∃ F', scanRecs order amax afam F' rest = true := by
  cases F with
  | zero => simp [scanRecs] at h
  | succ F =>
    change (amax.contains (order.getD s 99, pid) && scanRecs order amax afam F rest) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, F, h.2⟩

theorem scan_23 {order : List ℕ} {amax afam : List (ℕ × ℕ)} {F x : ℕ} {rest : List ℕ}
    (h : scanRecs order amax afam F (23 :: x :: rest) = true) : ∃ F', scanRecs order amax afam F' rest = true := by
  cases F with
  | zero => simp [scanRecs] at h
  | succ F =>
    change scanRecs order amax afam F ((x :: rest).drop 1) = true at h
    exact ⟨F, h⟩

/-! ### The FAM restriction -/

theorem slotGet_c : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p : ℕ), cs.length = os.length →
    cs.length = gs.length → ∀ s, (slotGet (slots cs os gs p) s).c = cs.getD s 99
  | _ :: _, _ :: _, _ :: _, _, _, _, 0 => rfl
  | _ :: cs, _ :: os, _ :: gs, _, h1, h2, s + 1 =>
    slotGet_c cs os gs _ (by simpa using h1) (by simpa using h2) s
  | [], [], [], _, _, _, _ => rfl
  | [], [], _ :: _, _, _, h2, _ => absurd h2 (by simp)
  | [], _ :: _, _, _, h1, _, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, h1, _, _ => absurd h1 (by simp)
  | _ :: _, _ :: _, [], _, _, h2, _ => absurd h2 (by simp)

theorem famOccurs_of (order : List ℕ) (o : List Bool) (gl : List ℕ) (h1 : order.length = o.length)
    (h2 : order.length = gl.length) (obs : List ℕ) (h : famObjsOK order allowedFam3 obs = true) :
    T54M.famOccurs (slots order o gl 0) obs = true := by
  unfold T54M.famOccurs
  unfold famObjsOK at h
  rw [List.all_eq_true] at h ⊢
  intro x hx
  rw [slotGet_c order o gl 0 h1 h2]
  exact h x hx

/-! ### One step of `chkLoop` -/

theorem chkLoop_step {sl : List Slot} {cons : List ACon} {fuel : ℕ} {gaps : List ℕ} {w g : ℕ}
    {st : List (List ℕ × ℕ × ℕ)} {code rest : List ℕ}
    (h : chkLoop sl cons (fuel + 1) ((gaps, w, g) :: st) code = some rest) :
    (∃ c', code = 13 :: c' ∧ pruned cons w g = true ∧ chkLoop sl cons fuel st c' = some rest) ∨
    (∃ i r c', code = 20 :: i :: r :: c' ∧ runKill sl w i r = true ∧ chkLoop sl cons fuel st c' = some rest) ∨
    (∃ n c', code = 21 :: n :: c' ∧ famKill sl w (c'.take (4 * n)) = true ∧
      chkLoop sl cons fuel st (c'.drop (4 * n)) = some rest) ∨
    (∃ s pid c', code = 22 :: s :: pid :: c' ∧ maxKill sl w s pid = true ∧ chkLoop sl cons fuel st c' = some rest) ∨
    (∃ x c', code = 23 :: x :: c' ∧ chkLoop sl cons fuel st c' = some rest) ∨
    (∃ c' hd gs, code = 12 :: c' ∧ gaps = hd :: gs ∧
      chkLoop sl cons fuel ([6, 7, 9, 10, 0].map (fun v => (gs, setW w hd v, hd)) ++ st) c' = some rest) := by
  simp only [chkLoop] at h
  split at h
  · split at h
    · rename_i hp
      simp only [Bool.and_eq_true] at hp
      exact Or.inl ⟨_, rfl, hp.2, h⟩
    · cases h
  · split at h
    · exact Or.inr (Or.inl ⟨_, _, _, rfl, by assumption, h⟩)
    · cases h
  · split at h
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, by assumption, h⟩))
    · cases h
  · split at h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, by assumption, h⟩)))
    · cases h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, h⟩))))
  · split at h
    · cases h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, h⟩))))
  · cases h

/-- **The scan holds on the code that `chkLoop` returns.** -/
theorem chkLoop_scan (order : List ℕ) (sl : List Slot) (cons : List ACon) :
    ∀ (fuel : ℕ) (st : List (List ℕ × ℕ × ℕ)) (code rest : List ℕ), chkLoop sl cons fuel st code = some rest →
      (∃ F, scanRecs order allowed15 allowedFam3 F code = true) →
      ∃ F, scanRecs order allowed15 allowedFam3 F rest = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro st code rest hck hscan
    cases st with
    | nil =>
      have e : chkLoop sl cons 0 [] code = some code := rfl
      rw [e] at hck
      cases hck
      exact hscan
    | cons t st =>
      have e : chkLoop sl cons 0 (t :: st) code = none := rfl
      rw [e] at hck
      cases hck
  | succ fuel ih =>
    intro st code rest hck hscan
    cases st with
    | nil =>
      have e : chkLoop sl cons (fuel + 1) [] code = some code := rfl
      rw [e] at hck
      cases hck
      exact hscan
    | cons t st =>
      obtain ⟨gaps, w, g⟩ := t
      obtain ⟨F, hF⟩ := hscan
      rcases chkLoop_step hck with ⟨c', rfl, -, hck'⟩ | ⟨i, r, c', rfl, -, hck'⟩ | ⟨n, c', rfl, -, hck'⟩ |
        ⟨s, pid, c', rfl, -, hck'⟩ | ⟨x, c', rfl, hck'⟩ | ⟨c', hd, gs, rfl, rfl, hck'⟩
      · exact ih st c' rest hck' (scan_skip1 (by decide) hF)
      · exact ih st c' rest hck' (scan_20 hF)
      · exact ih st _ rest hck' (scan_21 hF).2
      · exact ih st c' rest hck' (scan_22 hF).2
      · exact ih st c' rest hck' (scan_23 hF)
      · exact ih _ c' rest hck' (scan_skip1 (by decide) hF)

/-! ### The tree walk -/

/-- **Soundness of `chkLoop`.** For a live normalised arrangement `a`: if `chkLoop` succeeds on the template of `a`
from a stack of tasks (gap positions of the template, words that agree with the template), the scan holds and every
placeholder leaf satisfies `P` (which excludes `a`), then `a` extends no task word of the stack. -/
theorem chkLoop_sound {H : HK.HKData G} (hrun : RunSoundAt H) (hfam : T54M.FamSoundN H) (hmax : MaxSound15 H)
    {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr} (hL : Live H D R a) (hN : Normal a)
    (P : ℕ → Prop) (hP : ∀ w, P w → ¬ Extends w a.word) :
    ∀ (fuel : ℕ) (st : List (List ℕ × ℕ × ℕ)) (code rest : List ℕ),
      chkLoop (slots a.cls a.ori a.gl 0) (build a.cls a.ori a.gl).cons fuel st code = some rest →
      (∃ F, scanRecs a.cls allowed15 allowedFam3 F code = true) →
      PhAll P fuel st code →
      (∀ t ∈ st, (∀ h ∈ t.1, h ∈ (build a.cls a.ori a.gl).gaps) ∧
        ∀ q, getW (build a.cls a.ori a.gl).w q ≠ 1 → getW t.2.1 q = getW (build a.cls a.ori a.gl).w q) →
      ∀ t ∈ st, ¬ Extends t.2.1 a.word := by
  obtain ⟨p, hv⟩ := hL.2.1
  obtain ⟨hlo, hlg, hgapv, -⟩ := validArr_spec hv
  have hsp := span_valid hv
  have hgapsT := build_gaps a.cls a.ori a.gl (by omega)
  have hwt := word_tpl hv
  have hcons := (validArr_more hv).2.2
  intro fuel
  induction fuel with
  | zero =>
    intro st code rest hck _ _ _
    cases st with
    | nil => intro t ht; exact absurd ht List.not_mem_nil
    | cons t st =>
      have e : chkLoop (slots a.cls a.ori a.gl 0) (build a.cls a.ori a.gl).cons 0 (t :: st) code = none := rfl
      rw [e] at hck
      cases hck
  | succ fuel ih =>
    intro st code rest hck hscan hph hinv
    cases st with
    | nil => intro t ht; exact absurd ht List.not_mem_nil
    | cons t st =>
      obtain ⟨gaps, w, g⟩ := t
      obtain ⟨hgw, hwt'⟩ := hinv (gaps, w, g) List.mem_cons_self
      have hinvT : ∀ t ∈ st, (∀ h ∈ t.1, h ∈ (build a.cls a.ori a.gl).gaps) ∧
          ∀ q, getW (build a.cls a.ori a.gl).w q ≠ 1 → getW t.2.1 q = getW (build a.cls a.ori a.gl).w q :=
        fun t ht => hinv t (List.mem_cons_of_mem _ ht)
      have h3 : ∀ q, is3 (slots a.cls a.ori a.gl 0) w q = is3 (slots a.cls a.ori a.gl 0) a.word q :=
        is3_task a.cls a.ori a.gl (by omega) w a.word hwt' hwt
      obtain ⟨F, hF⟩ := hscan
      rcases chkLoop_step hck with ⟨c', rfl, hpr, hck'⟩ | ⟨i, r, c', rfl, hrk, hck'⟩ | ⟨n, c', rfl, hfk, hck'⟩ |
        ⟨s, pid, c', rfl, hmk, hck'⟩ | ⟨x, c', rfl, hck'⟩ | ⟨c', hd, gs, rfl, rfl, hck'⟩
      · -- 13: a pruned child
        have ihT := ih st c' rest hck' (scan_skip1 (by decide) hF) hph hinvT
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · intro hext
          obtain ⟨c, hc, hok⟩ := pruned_mono _ w a.word g hext hpr
          have h1 : c.ok a.word = true := List.all_eq_true.1 hcons c hc
          rw [hok] at h1
          cases h1
        · exact ihT t ht
      · -- 20: RUN
        have ihT := ih st c' rest hck' (scan_20 hF) hph hinvT
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · intro hext
          exact hrun D R a i r hL (runKill_mono _ w a.word i r hext h3 hrk)
        · exact ihT t ht
      · -- 21: FAM
        have hsc := scan_21 hF
        have ihT := ih st _ rest hck' hsc.2 hph hinvT
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · intro hext
          exact hfam D R a _ hL (famOccurs_of a.cls a.ori a.gl hlo hlg _ hsc.1)
            (famKill_mono _ w a.word _ hext h3 hfk)
        · exact ihT t ht
      · -- 22: MAX
        have hsc := scan_22 hF
        have ihT := ih st c' rest hck' hsc.2 hph hinvT
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · intro hext
          have hmem : (a.cls.getD s 99, pid) ∈ allowed15 := List.contains_iff_mem.1 hsc.1
          exact hmax D R a s pid hL hN hmem (maxKill_mono _ w a.word s pid hext hmk)
        · exact ihT t ht
      · -- 23: a placeholder leaf
        have hph' : P w ∧ PhAll P fuel st c' := hph
        have ihT := ih st c' rest hck' (scan_23 hF) hph'.2 hinvT
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hP w hph'.1
        · exact ihT t ht
      · -- 12: a branch on the gap position `hd`
        have hhd : hd ∈ (build a.cls a.ori a.gl).gaps := hgw hd List.mem_cons_self
        obtain ⟨hd17, hdT⟩ := hgapsT hd hhd
        have hinvC : ∀ t ∈ [6, 7, 9, 10, 0].map (fun v => (gs, setW w hd v, hd)) ++ st,
            (∀ h ∈ t.1, h ∈ (build a.cls a.ori a.gl).gaps) ∧
            ∀ q, getW (build a.cls a.ori a.gl).w q ≠ 1 → getW t.2.1 q = getW (build a.cls a.ori a.gl).w q := by
          intro t ht
          rcases List.mem_append.1 ht with ht | ht
          · obtain ⟨v, hv5, rfl⟩ := List.mem_map.1 ht
            have hv16 : v < 16 := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv5
              omega
            refine ⟨fun h hh => hgw h (List.mem_cons_of_mem _ hh), fun q hq => ?_⟩
            show getW (setW w hd v) q = _
            rw [getW_setW w hd q v hv16]
            by_cases hqd : q = hd
            · rw [hqd] at hq
              exact absurd hdT hq
            · rw [if_neg hqd]
              exact hwt' q hq
          · exact hinvT t ht
        have ihT := ih _ c' rest hck' (scan_skip1 (by decide) hF) hph hinvC
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · intro hext
          have hgv := hgapv hd hd17 hdT
          have hv5 : getW a.word hd ∈ [6, 7, 9, 10, 0] := by
            simp only [isGapVal, Bool.or_eq_true, beq_iff_eq] at hgv
            simp only [List.mem_cons, List.mem_nil_iff, or_false]
            omega
          apply ihT (gs, setW w hd (getW a.word hd), hd)
            (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨_, hv5, rfl⟩)))
          intro q hq
          show getW a.word q = getW (setW w hd (getW a.word hd)) q
          rw [getW_setW w hd q _ (getW_lt a.word hd)]
          by_cases hqd : q = hd
          · rw [if_pos hqd, hqd]
          · rw [if_neg hqd]
            have hq' : getW w q ≠ 1 := by
              intro h1
              apply hq
              show getW (setW w hd (getW a.word hd)) q = 1
              rw [getW_setW w hd q _ (getW_lt a.word hd), if_neg hqd]
              exact h1
            exact hext q hq'
        · exact ihT t (List.mem_append.2 (Or.inr ht))

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.chkLoop_step
#print axioms Erdos64.Planar.Top.R10F.Arr17C.chkLoop_scan
#print axioms Erdos64.Planar.Top.R10F.Arr17C.famOccurs_of
#print axioms Erdos64.Planar.Top.R10F.Arr17C.chkLoop_sound
