/-
Erdős Problem 64 for cubic planar graphs: the tree walk of the size-17 certificates, part C (agent R10F, 2026-12-11;
second version: in the first, `R10FWalk17C`, `afterPrefix gaps []` did not reduce for a variable `gaps`).
One template (`chkTpl`), one chunk theorem (`certRange`, a fold over templates), one prefix piece (`certPrefix`), a
split template (prefix cover `pcover`), and one cyclic order (range cover `rangesOK`).
-/
module

public import Erdos64.Planar.Top.R10FWalk17B2

/-!
# Tree walk, part C: templates, chunks, prefixes, orders

* `WalkSound H`: the kill obligations (RUN, FAM of T54M, MAX on `allowed15`).
* `TplClosed H order o gl`: no live normalised arrangement has this template.
* `PhOK`, `closed_phOK`: a placeholder predicate that excludes the arrangements of the template (R3P's `Closed`).
* `chkTpl_cases`, `chkTpl_scan`, `chkTpl_sound`.
* `PhList`, `fold_sound`, `certRange_sound`: one chunk theorem closes every template of its range.
* `afterPrefix_snoc`, `afterPrefix_rest`, `afterPrefix_inv`, `PrefixClosed`, `PhPrefix`, `certPrefix_sound`,
  `split_sound`: the prefix pieces of a split template close it.
* `order_sound`: the ranges of one cyclic order close all its templates.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The kill obligations of the tree walk.** -/
def WalkSound (H : HK.HKData G) : Prop := RunSoundAt H ∧ T54M.FamSoundN H ∧ MaxSound15 H

/-- **No live normalised arrangement has the template `(order, o, gl)`.** -/
def TplClosed (H : HK.HKData G) (order : List ℕ) (o : List Bool) (gl : List ℕ) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr), Live H D R a → Normal a →
    a.cls = order → a.ori = o → a.gl = gl → False

/-- A placeholder predicate excludes the live arrangements of the template. -/
def PhOK (H : HK.HKData G) (order : List ℕ) (o : List Bool) (gl : List ℕ) (P : ℕ → Prop) : Prop :=
  ∀ w, P w → ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr), Live H D R a →
    a.cls = order → a.ori = o → a.gl = gl → ¬ Extends w a.word

/-- R3P's obligation `Closed` is a placeholder predicate. -/
theorem closed_phOK (H : HK.HKData G) (order : List ℕ) (o : List Bool) (gl : List ℕ) :
    PhOK H order o gl (Closed H order o gl) := by
  intro w hC D R a hL hc ho hg he
  exact hC D R a hL ⟨hc, ho, hg, fun j _ hj => he j hj⟩

/-! ### One template -/

/-- The placeholder obligation of the code of one template (mirrors `chkTpl`). -/
def PhTpl (P : ℕ → Prop) (order : List ℕ) (o : List Bool) (gl : List ℕ) (code : List ℕ) : Prop :=
  match code with
  | 11 :: rest => PhAll P (rest.length + 1) [((build order o gl).gaps, (build order o gl).w, 17)] rest
  | _ => True

theorem chkTpl_cases {order : List ℕ} {o : List Bool} {gl : List ℕ} {code rest : List ℕ}
    (h : chkTpl order o gl code = some rest) :
    (∃ c', code = 10 :: c' ∧ rest = c' ∧ (build order o gl).cons.any (fun c =>
      c.pos.all (fun q => getW (build order o gl).w q != 1) && !(c.ok (build order o gl).w)) = true) ∨
    (∃ c', code = 11 :: c' ∧ chkLoop (slots order o gl 0) (build order o gl).cons (c'.length + 1)
      [((build order o gl).gaps, (build order o gl).w, 17)] c' = some rest) := by
  simp only [chkTpl] at h
  split at h
  · split at h
    · exact Or.inl ⟨_, rfl, (Option.some.inj h).symm, by assumption⟩
    · cases h
  · exact Or.inr ⟨_, rfl, h⟩
  · cases h

theorem chkTpl_scan (order : List ℕ) (o : List Bool) (gl : List ℕ) (code rest : List ℕ)
    (h : chkTpl order o gl code = some rest) (hscan : ∃ F, scanRecs order allowed15 allowedFam3 F code = true) :
    ∃ F, scanRecs order allowed15 allowedFam3 F rest = true := by
  obtain ⟨F, hF⟩ := hscan
  rcases chkTpl_cases h with ⟨c', rfl, rfl, -⟩ | ⟨c', rfl, hck⟩
  · exact scan_skip1 (by decide) hF
  · exact chkLoop_scan order _ _ _ _ c' rest hck (scan_skip1 (by decide) hF)

/-- **One template**: a successful `chkTpl` closes the template. -/
theorem chkTpl_sound {H : HK.HKData G} (hW : WalkSound H) (order : List ℕ) (o : List Bool) (gl : List ℕ)
    (P : ℕ → Prop) (hP : PhOK H order o gl P) (code rest : List ℕ) (h : chkTpl order o gl code = some rest)
    (hscan : ∃ F, scanRecs order allowed15 allowedFam3 F code = true) (hph : PhTpl P order o gl code) :
    TplClosed H order o gl := by
  intro D R a hL hN hc ho hg
  subst hc ho hg
  obtain ⟨p, hv⟩ := hL.2.1
  have hwt := word_tpl hv
  have hcons := (validArr_more hv).2.2
  obtain ⟨F, hF⟩ := hscan
  rcases chkTpl_cases h with ⟨c', rfl, -, hany⟩ | ⟨c', rfl, hck⟩
  · rw [List.any_eq_true] at hany
    obtain ⟨c, hc, hcc⟩ := hany
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcc
    obtain ⟨hall, hok⟩ := hcc
    have h1 : c.ok a.word = true := List.all_eq_true.1 hcons c hc
    rw [ok_congr c (build a.cls a.ori a.gl).w a.word (fun q hq => hwt q (hall q hq)), hok] at h1
    cases h1
  · have hP' : ∀ w, P w → ¬ Extends w a.word := fun w hw => hP w hw D R a hL rfl rfl rfl
    have hT := chkLoop_sound hW.1 hW.2.1 hW.2.2 hL hN P hP' _ _ c' rest hck (scan_skip1 (by decide) hF) hph
      (fun t ht => by
        rcases List.mem_singleton.1 ht with rfl
        exact ⟨fun _ hh => hh, fun _ _ => rfl⟩)
      _ List.mem_cons_self
    exact hT hwt

/-! ### One chunk theorem -/

/-- The placeholder obligation of a list of templates of one order (mirrors the fold of `certRange`). -/
def PhList (P : List Bool → List ℕ → ℕ → Prop) (order : List ℕ) : List (List Bool × List ℕ) → List ℕ → Prop
  | [], _ => True
  | t :: ts, code => PhTpl (P t.1 t.2) order t.1 t.2 code ∧
      ∀ code', chkTpl order t.1 t.2 code = some code' → PhList P order ts code'

theorem fold_sound {H : HK.HKData G} (hW : WalkSound H) (order : List ℕ) (P : List Bool → List ℕ → ℕ → Prop)
    (hP : ∀ o gl, PhOK H order o gl (P o gl)) :
    ∀ (ts : List (List Bool × List ℕ)) (code : List ℕ),
      ts.foldl (fun acc t => acc.bind (chkTpl order t.1 t.2)) (some code) = some [] →
      (∃ F, scanRecs order allowed15 allowedFam3 F code = true) → PhList P order ts code →
      ∀ t ∈ ts, TplClosed H order t.1 t.2
  | [], _, _, _, _ => fun _ ht => absurd ht List.not_mem_nil
  | t0 :: ts, code, h, hscan, hph => by
    have h' : ts.foldl (fun acc t => acc.bind (chkTpl order t.1 t.2)) (chkTpl order t0.1 t0.2 code) = some [] := h
    cases hc : chkTpl order t0.1 t0.2 code with
    | none =>
      rw [hc, fold_none] at h'
      cases h'
    | some c1 =>
      rw [hc] at h'
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact chkTpl_sound hW order _ _ _ (hP _ _) code c1 hc hscan hph.1
      · exact fold_sound hW order P hP ts c1 h' (chkTpl_scan order t0.1 t0.2 code c1 hc hscan) (hph.2 c1 hc) t ht

/-- **One chunk theorem closes every template of its range.** -/
theorem certRange_sound {H : HK.HKData G} (hW : WalkSound H) (first : ℕ) (perm : List ℕ)
    (P : List Bool → List ℕ → ℕ → Prop) (hP : ∀ o gl, PhOK H (first :: perm) o gl (P o gl))
    (k0 k1 : ℕ) (code : List ℕ) (h : certRange first perm k0 k1 code = true)
    (hscan : ∃ F, scanRecs (first :: perm) allowed15 allowedFam3 F code = true)
    (hph : PhList P (first :: perm) (((tplList first perm).drop k0).take (k1 - k0)) code) :
    ∀ k, k0 ≤ k → k < k1 → ∀ t, (tplList first perm)[k]? = some t → TplClosed H (first :: perm) t.1 t.2 := by
  have hall := fold_sound hW (first :: perm) P hP _ code (certRange_fold h) hscan hph
  intro k hk0 hk1 t ht
  apply hall
  have e1 : k0 + (k - k0) = k := by omega
  have e2 : k - k0 < k1 - k0 := by omega
  have hget : (((tplList first perm).drop k0).take (k1 - k0))[k - k0]? = some t := by
    rw [List.getElem?_take_of_lt e2, List.getElem?_drop, e1, ht]
  exact List.mem_of_getElem? hget

/-! ### Prefixes -/

theorem afterPrefix_nil (gaps : List ℕ) (w g : ℕ) : afterPrefix gaps [] w g = some (gaps, w, g) := by
  cases gaps <;> rfl

theorem afterPrefix_snoc : ∀ (gaps vs : List ℕ) (w g hd : ℕ) (gs : List ℕ) (w' g' v : ℕ),
    afterPrefix gaps vs w g = some (hd :: gs, w', g') → afterPrefix gaps (vs ++ [v]) w g = some (gs, setW w' hd v, hd)
  | gaps, [], w, g, hd, gs, w', g', v, h => by
    rw [afterPrefix_nil] at h
    have h' : (gaps, w, g) = (hd :: gs, w', g') := Option.some.inj h
    obtain ⟨rfl, rfl, rfl⟩ : gaps = hd :: gs ∧ w = w' ∧ g = g' := by simpa using h'
    exact afterPrefix_nil gs (setW w hd v) hd
  | g0 :: gs0, v0 :: vs, w, _, hd, gs, w', g', v, h => afterPrefix_snoc gs0 vs (setW w g0 v0) g0 hd gs w' g' v h
  | [], _ :: _, _, _, _, _, _, _, _, h => by cases h

theorem afterPrefix_rest : ∀ (gaps vs : List ℕ) (w g : ℕ) (task : List ℕ × ℕ × ℕ),
    afterPrefix gaps vs w g = some task → task.1.length + vs.length = gaps.length
  | gaps, [], w, g, task, h => by
    rw [afterPrefix_nil] at h
    have h' : (gaps, w, g) = task := Option.some.inj h
    rw [← h']
    simp
  | _ :: gs0, _ :: vs, w, _, task, h => by
    have := afterPrefix_rest gs0 vs _ _ task h
    simp only [List.length_cons]
    omega
  | [], _ :: _, _, _, _, h => by cases h

theorem afterPrefix_inv (TG : List ℕ) (Tw : ℕ) (hTG : ∀ h ∈ TG, getW Tw h = 1) :
    ∀ (gaps vs : List ℕ) (w g : ℕ) (task : List ℕ × ℕ × ℕ), afterPrefix gaps vs w g = some task →
      (∀ h ∈ gaps, h ∈ TG) → (∀ q, getW Tw q ≠ 1 → getW w q = getW Tw q) → (∀ v ∈ vs, v < 16) →
      (∀ h ∈ task.1, h ∈ TG) ∧ ∀ q, getW Tw q ≠ 1 → getW task.2.1 q = getW Tw q
  | gaps, [], w, g, task, h, hg, hw, _ => by
    rw [afterPrefix_nil] at h
    have h' : (gaps, w, g) = task := Option.some.inj h
    rw [← h']
    exact ⟨hg, hw⟩
  | g0 :: gs0, v0 :: vs, w, _, task, h, hg, hw, hv => by
    apply afterPrefix_inv TG Tw hTG gs0 vs (setW w g0 v0) g0 task h
      (fun x hx => hg x (List.mem_cons_of_mem _ hx)) _ (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    intro q hq
    rw [getW_setW w g0 q v0 (hv v0 List.mem_cons_self)]
    by_cases hqg : q = g0
    · rw [hqg] at hq
      exact absurd (hTG g0 (hg g0 List.mem_cons_self)) hq
    · rw [if_neg hqg]
      exact hw q hq
  | [], _ :: _, _, _, _, h, _, _, _ => by cases h

/-- **No live normalised arrangement of template `k` extends the task after the prefix `vs`.** -/
def PrefixClosed (H : HK.HKData G) (first : ℕ) (perm : List ℕ) (k : ℕ) (vs : List ℕ) : Prop :=
  ∀ o gl, (tplList first perm)[k]? = some (o, gl) →
    vs.length ≤ (build (first :: perm) o gl).gaps.length ∧
    ((∀ v ∈ vs, v < 16) → ∀ task, afterPrefix (build (first :: perm) o gl).gaps vs (build (first :: perm) o gl).w 17 =
        some task → ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr), Live H D R a → Normal a →
        a.cls = first :: perm → a.ori = o → a.gl = gl → ¬ Extends task.2.1 a.word)

/-- The placeholder obligation of a prefix piece. -/
def PhPrefix (P : List Bool → List ℕ → ℕ → Prop) (first : ℕ) (perm : List ℕ) (k : ℕ) (vs code : List ℕ) : Prop :=
  ∀ o gl task, (tplList first perm)[k]? = some (o, gl) →
    afterPrefix (build (first :: perm) o gl).gaps vs (build (first :: perm) o gl).w 17 = some task →
    PhAll (P o gl) (code.length + 1) [task] code

/-- **One prefix piece.** -/
theorem certPrefix_sound {H : HK.HKData G} (hW : WalkSound H) (first : ℕ) (perm : List ℕ)
    (P : List Bool → List ℕ → ℕ → Prop) (hP : ∀ o gl, PhOK H (first :: perm) o gl (P o gl))
    (k : ℕ) (vs code : List ℕ) (h : certPrefix first perm k vs code = true)
    (hscan : ∃ F, scanRecs (first :: perm) allowed15 allowedFam3 F code = true)
    (hph : PhPrefix P first perm k vs code) : PrefixClosed H first perm k vs := by
  obtain ⟨o, gl, task, hk, hap, hck⟩ := certPrefix_spec h
  intro o' gl' hk'
  rw [hk] at hk'
  have hog : o = o' ∧ gl = gl' := by simpa using hk'
  obtain ⟨rfl, rfl⟩ := hog
  refine ⟨afterPrefix_len _ _ _ _ _ hap, fun hv16 task' hap' D R a hL hN hc ho hg => ?_⟩
  rw [hap] at hap'
  have htask : task = task' := Option.some.inj hap'
  subst htask
  have hphT := hph o gl task hk hap
  have hP' : ∀ w, P o gl w → ¬ Extends w a.word := fun w hw => hP o gl w hw D R a hL hc ho hg
  obtain ⟨F, hF⟩ := hscan
  obtain ⟨p, hv⟩ := hL.2.1
  have hsp := span_valid hv
  rw [← hc, ← ho, ← hg] at hck hap
  rw [← hc] at hF
  have hinv := afterPrefix_inv (build a.cls a.ori a.gl).gaps (build a.cls a.ori a.gl).w
    (fun x hx => (build_gaps a.cls a.ori a.gl (by omega) x hx).2) _ vs _ 17 task hap (fun _ hx => hx)
    (fun _ _ => rfl) hv16
  exact chkLoop_sound hW.1 hW.2.1 hW.2.2 hL hN (P o gl) hP' _ [task] code [] hck ⟨F, hF⟩ hphT
    (fun t ht => by
      rcases List.mem_singleton.1 ht with rfl
      exact hinv)
    task List.mem_cons_self

/-- **A split template**: its prefix pieces (closed) cover all its gap-value assignments. -/
theorem split_sound {H : HK.HKData G} (first : ℕ) (perm : List ℕ) (k : ℕ) (t : List Bool × List ℕ)
    (ht : (tplList first perm)[k]? = some t) (S : List (List ℕ)) (d : ℕ) (hcov : pcover S d [] = true)
    (hS : ∀ vs ∈ S, PrefixClosed H first perm k vs) : TplClosed H (first :: perm) t.1 t.2 := by
  intro D R a hL hN hc ho hg
  obtain ⟨p, hv⟩ := hL.2.1
  obtain ⟨-, -, hgapv, -⟩ := validArr_spec hv
  have hsp := span_valid hv
  have hwt := word_tpl hv
  have ht' : (tplList first perm)[k]? = some (a.ori, a.gl) := by rw [ht, ho, hg]
  have key := cover_prefix_len (build a.cls a.ori a.gl).gaps.length
    (fun vs => (∀ v ∈ vs, v < 16) → ∀ task, afterPrefix (build a.cls a.ori a.gl).gaps vs (build a.cls a.ori a.gl).w 17 =
      some task → ¬ Extends task.2.1 a.word) ?_ S ?_ d [] hcov
  · exact key.2 (fun v hv' => absurd hv' List.not_mem_nil) _ (afterPrefix_nil _ _ _) hwt
  · -- the branch step
    intro vs hlen hch hv16 task hap hext
    have hrest := afterPrefix_rest _ _ _ _ _ hap
    have hinv := afterPrefix_inv (build a.cls a.ori a.gl).gaps (build a.cls a.ori a.gl).w
      (fun x hx => (build_gaps a.cls a.ori a.gl (by omega) x hx).2) _ vs _ 17 task hap (fun _ hx => hx)
      (fun _ _ => rfl) hv16
    obtain ⟨gaps', w', g'⟩ := task
    cases gaps' with
    | nil =>
      simp only [List.length_nil] at hrest
      omega
    | cons hd gs =>
      have hhd : hd ∈ (build a.cls a.ori a.gl).gaps := hinv.1 hd List.mem_cons_self
      obtain ⟨hd17, hdT⟩ := build_gaps a.cls a.ori a.gl (by omega) hd hhd
      have hgv := hgapv hd hd17 hdT
      have hv5 : getW a.word hd ∈ gapVals := by
        simp only [isGapVal, Bool.or_eq_true, beq_iff_eq] at hgv
        simp only [gapVals, List.mem_cons, List.mem_nil_iff, or_false]
        omega
      apply hch (getW a.word hd) hv5
        (fun v hv' => by
          rcases List.mem_append.1 hv' with hv' | hv'
          · exact hv16 v hv'
          · rw [List.mem_singleton.1 hv']
            exact getW_lt a.word hd)
        (gs, setW w' hd (getW a.word hd), hd) (afterPrefix_snoc _ _ _ _ hd gs w' g' _ hap)
      intro q hq
      show getW a.word q = getW (setW w' hd (getW a.word hd)) q
      rw [getW_setW w' hd q _ (getW_lt a.word hd)]
      by_cases hqd : q = hd
      · rw [if_pos hqd, hqd]
      · rw [if_neg hqd]
        have hq' : getW w' q ≠ 1 := by
          intro h1
          apply hq
          show getW (setW w' hd (getW a.word hd)) q = 1
          rw [getW_setW w' hd q _ (getW_lt a.word hd), if_neg hqd]
          exact h1
        exact hext q hq'
  · -- the prefix pieces
    intro vs hvs
    obtain ⟨hl, hcl⟩ := hS vs hvs a.ori a.gl ht'
    rw [← hc] at hl hcl
    exact ⟨hl, fun hv16 task hap => hcl hv16 task hap D R a hL hN rfl rfl rfl⟩

/-! ### One cyclic order -/

/-- **One cyclic order**: if every range of a range cover closes its templates, all templates are closed. -/
theorem order_sound {H : HK.HKData G} (first : ℕ) (perm : List ℕ) (RS : List (ℕ × ℕ))
    (hRS : rangesOK 0 RS (tplList first perm).length = true)
    (hR : ∀ r ∈ RS, ∀ k, r.1 ≤ k → k < r.2 → ∀ t, (tplList first perm)[k]? = some t →
      TplClosed H (first :: perm) t.1 t.2) :
    ∀ t ∈ tplList first perm, TplClosed H (first :: perm) t.1 t.2 := by
  intro t ht
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
  exact cover_ranges (fun j => ∀ t, (tplList first perm)[j]? = some t → TplClosed H (first :: perm) t.1 t.2)
    RS 0 _ hRS hR k (Nat.zero_le _) hk _ (List.getElem?_eq_getElem hk)

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.closed_phOK
#print axioms Erdos64.Planar.Top.R10F.Arr17C.chkTpl_sound
#print axioms Erdos64.Planar.Top.R10F.Arr17C.fold_sound
#print axioms Erdos64.Planar.Top.R10F.Arr17C.certRange_sound
#print axioms Erdos64.Planar.Top.R10F.Arr17C.certPrefix_sound
#print axioms Erdos64.Planar.Top.R10F.Arr17C.split_sound
#print axioms Erdos64.Planar.Top.R10F.Arr17C.order_sound
