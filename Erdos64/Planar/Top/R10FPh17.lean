/-
Erdős Problem 64 for cubic planar graphs: the placeholder leaves of the size-17 certificates as word lists (agent R10F,
2026-12-11, item 4 step 0). `phWords` replays the walk of `chkLoop` without the kill checks and lists the task words of
the `23` leaves. The lemmas reduce R3P's placeholder obligation of a chunk theorem (`PhList`) and of a prefix piece
(`PhPrefix`) to `∀ x ∈ <word list>, Closed H (first :: perm) x.1 x.2.1 x.2.2`, where `x = (o, gl, w)`: the template
`(o, gl)` of the leaf and its word `w`. The Python twin `fullproof/lean/R10F/scripts/r10f_ph_words.py` (run 115) writes
the same lists to `fullproof/lean/R10F/wd10/r10f_ph_words.jsonl`.
-/
module

public import Erdos64.Planar.Top.R10FWalk17D

/-!
# Placeholder leaves as word lists

* `skipLoop`, `skipTpl`: `chkLoop`, `chkTpl` without the checks (the code that the walk consumes);
  `skipLoop_of_chk`, `skipTpl_of_chk`.
* `phWords fuel st code`: the words of the `23` leaves of a task stack; `phAll_of_words`.
* `tplWords`, `phWordsList`: the leaves of one template and of a list of templates (a chunk), each with its
  template; `phTpl_of_words`, `phList_of_words`.
* `prefixWords`: the leaves of a prefix piece; `phPrefix_of_words`.
* `chunkPh_of_words`, `piecePh_of_words`: R3P's obligation of one chunk theorem and of one prefix piece.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The walk without checks -/

/-- `chkLoop` without the checks: the code that the walk consumes. -/
def skipLoop : ℕ → List (List ℕ × ℕ × ℕ) → List ℕ → Option (List ℕ)
  | _, [], code => some code
  | 0, _ :: _, _ => none
  | fuel + 1, (gaps, w, _) :: st, code =>
    match code with
    | 13 :: rest => skipLoop fuel st rest
    | 20 :: _ :: _ :: rest => skipLoop fuel st rest
    | 21 :: n :: rest => skipLoop fuel st (rest.drop (4 * n))
    | 22 :: _ :: _ :: rest => skipLoop fuel st rest
    | 23 :: _ :: rest => skipLoop fuel st rest
    | 12 :: rest =>
      match gaps with
      | [] => none
      | h :: gs => skipLoop fuel ([6, 7, 9, 10, 0].map (fun v => (gs, setW w h v, h)) ++ st) rest
    | _ => none

/-- `chkTpl` without the checks. -/
def skipTpl (order : List ℕ) (o : List Bool) (gl : List ℕ) (code : List ℕ) : Option (List ℕ) :=
  match code with
  | 10 :: rest => some rest
  | 11 :: rest => skipLoop (rest.length + 1) [((build order o gl).gaps, (build order o gl).w, 17)] rest
  | _ => none

theorem skipLoop_of_chk (sl : List Slot) (cons : List ACon) : ∀ (fuel : ℕ) (st : List (List ℕ × ℕ × ℕ))
    (code rest : List ℕ), chkLoop sl cons fuel st code = some rest → skipLoop fuel st code = some rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro st code rest h
    cases st with
    | nil =>
      have e : chkLoop sl cons 0 [] code = some code := rfl
      rw [e] at h
      exact h
    | cons t st =>
      have e : chkLoop sl cons 0 (t :: st) code = none := rfl
      rw [e] at h
      cases h
  | succ fuel ih =>
    intro st code rest h
    cases st with
    | nil =>
      have e : chkLoop sl cons (fuel + 1) [] code = some code := rfl
      rw [e] at h
      exact h
    | cons t st =>
      obtain ⟨gaps, w, g⟩ := t
      rcases chkLoop_step h with ⟨c', rfl, -, h'⟩ | ⟨i, r, c', rfl, -, h'⟩ | ⟨n, c', rfl, -, h'⟩ |
        ⟨s, pid, c', rfl, -, h'⟩ | ⟨x, c', rfl, h'⟩ | ⟨c', hd, gs, rfl, rfl, h'⟩
      · exact ih st c' rest h'
      · exact ih st c' rest h'
      · exact ih st _ rest h'
      · exact ih st c' rest h'
      · exact ih st c' rest h'
      · exact ih _ c' rest h'

theorem skipTpl_of_chk (order : List ℕ) (o : List Bool) (gl : List ℕ) (code rest : List ℕ)
    (h : chkTpl order o gl code = some rest) : skipTpl order o gl code = some rest := by
  rcases chkTpl_cases h with ⟨c', rfl, rfl, -⟩ | ⟨c', rfl, hck⟩
  · rfl
  · exact skipLoop_of_chk _ _ _ _ _ _ hck

/-! ### The leaf words -/

/-- **The words of the `23` leaves of a task stack** (the walk of `chkLoop` without the kill checks). -/
def phWords : ℕ → List (List ℕ × ℕ × ℕ) → List ℕ → List ℕ
  | _, [], _ => []
  | 0, _ :: _, _ => []
  | fuel + 1, (gaps, w, _) :: st, code =>
    match code with
    | 13 :: rest => phWords fuel st rest
    | 20 :: _ :: _ :: rest => phWords fuel st rest
    | 21 :: n :: rest => phWords fuel st (rest.drop (4 * n))
    | 22 :: _ :: _ :: rest => phWords fuel st rest
    | 23 :: _ :: rest => w :: phWords fuel st rest
    | 12 :: rest =>
      match gaps with
      | [] => []
      | h :: gs => phWords fuel ([6, 7, 9, 10, 0].map (fun v => (gs, setW w h v, h)) ++ st) rest
    | _ => []

theorem phAll_of_words (P : ℕ → Prop) : ∀ (fuel : ℕ) (st : List (List ℕ × ℕ × ℕ)) (code : List ℕ),
    (∀ w ∈ phWords fuel st code, P w) → PhAll P fuel st code := by
  intro fuel
  induction fuel with
  | zero =>
    intro st code _
    cases st with
    | nil => exact trivial
    | cons t st => exact trivial
  | succ fuel ih =>
    intro st code h
    cases st with
    | nil => exact trivial
    | cons t st =>
      obtain ⟨gaps, w, g⟩ := t
      simp only [phWords] at h
      simp only [PhAll]
      split
      · exact ih st _ h
      · exact ih st _ h
      · exact ih st _ h
      · exact ih st _ h
      · exact ⟨h w List.mem_cons_self, ih st _ (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))⟩
      · split
        · exact trivial
        · exact ih _ _ h
      · exact trivial

/-- The leaves of the code of one template, each with the template. -/
def tplWords (order : List ℕ) (o : List Bool) (gl : List ℕ) (code : List ℕ) : List (List Bool × List ℕ × ℕ) :=
  match code with
  | 11 :: rest =>
    (phWords (rest.length + 1) [((build order o gl).gaps, (build order o gl).w, 17)] rest).map (fun w => (o, gl, w))
  | _ => []

/-- **The leaves of a list of templates of one order** (mirrors the fold of `certRange`), each with its template. -/
def phWordsList (order : List ℕ) : List (List Bool × List ℕ) → List ℕ → List (List Bool × List ℕ × ℕ)
  | [], _ => []
  | t :: ts, code => tplWords order t.1 t.2 code ++
      (match skipTpl order t.1 t.2 code with
       | some code' => phWordsList order ts code'
       | none => [])

/-- **The leaves of a prefix piece**, each with the template. -/
def prefixWords (first : ℕ) (perm : List ℕ) (k : ℕ) (vs code : List ℕ) : List (List Bool × List ℕ × ℕ) :=
  match (tplList first perm)[k]? with
  | none => []
  | some (o, gl) =>
    match afterPrefix (build (first :: perm) o gl).gaps vs (build (first :: perm) o gl).w 17 with
    | none => []
    | some task => (phWords (code.length + 1) [task] code).map (fun w => (o, gl, w))

theorem phTpl_of_words (P : List Bool → List ℕ → ℕ → Prop) (order : List ℕ) (o : List Bool) (gl : List ℕ)
    (code : List ℕ) (h : ∀ x ∈ tplWords order o gl code, P x.1 x.2.1 x.2.2) : PhTpl (P o gl) order o gl code := by
  unfold PhTpl
  unfold tplWords at h
  split
  · apply phAll_of_words
    intro w hw
    exact h (o, gl, w) (List.mem_map.2 ⟨w, hw, rfl⟩)
  · exact trivial

theorem phList_of_words (P : List Bool → List ℕ → ℕ → Prop) (order : List ℕ) :
    ∀ (ts : List (List Bool × List ℕ)) (code : List ℕ),
      (∀ x ∈ phWordsList order ts code, P x.1 x.2.1 x.2.2) → PhList P order ts code
  | [], _, _ => trivial
  | t :: ts, code, h => by
    refine ⟨phTpl_of_words P order t.1 t.2 code (fun x hx => h x (List.mem_append_left _ hx)), fun code' hc => ?_⟩
    have hs := skipTpl_of_chk order t.1 t.2 code code' hc
    apply phList_of_words P order ts code'
    intro x hx
    apply h x
    apply List.mem_append_right
    rw [hs]
    exact hx

theorem phPrefix_of_words (P : List Bool → List ℕ → ℕ → Prop) (first : ℕ) (perm : List ℕ) (k : ℕ)
    (vs code : List ℕ) (h : ∀ x ∈ prefixWords first perm k vs code, P x.1 x.2.1 x.2.2) :
    PhPrefix P first perm k vs code := by
  intro o gl task hk hap
  apply phAll_of_words
  intro w hw
  apply h (o, gl, w)
  unfold prefixWords
  rw [hk]
  show (o, gl, w) ∈ (match afterPrefix (build (first :: perm) o gl).gaps vs (build (first :: perm) o gl).w 17 with
    | none => []
    | some task => (phWords (code.length + 1) [task] code).map (fun w => (o, gl, w)))
  rw [hap]
  exact List.mem_map.2 ⟨w, hw, rfl⟩

/-! ### R3P's obligation per chunk theorem and per prefix piece -/

/-- **R3P's obligation of one chunk theorem** `certRange first perm k0 k1 code = true`, from its leaf words. -/
theorem chunkPh_of_words {H : HK.HKData G} (first : ℕ) (perm : List ℕ) (k0 k1 : ℕ) (code : List ℕ)
    (h : ∀ x ∈ phWordsList (first :: perm) (((tplList first perm).drop k0).take (k1 - k0)) code,
      Closed H (first :: perm) x.1 x.2.1 x.2.2) :
    PhList (fun o gl => Closed H (first :: perm) o gl) (first :: perm)
      (((tplList first perm).drop k0).take (k1 - k0)) code :=
  phList_of_words (fun o gl w => Closed H (first :: perm) o gl w) (first :: perm) _ code h

/-- **R3P's obligation of one prefix piece** `certPrefix first perm k vs code = true`, from its leaf words. -/
theorem piecePh_of_words {H : HK.HKData G} (first : ℕ) (perm : List ℕ) (k : ℕ) (vs code : List ℕ)
    (h : ∀ x ∈ prefixWords first perm k vs code, Closed H (first :: perm) x.1 x.2.1 x.2.2) :
    PhPrefix (fun o gl => Closed H (first :: perm) o gl) first perm k vs code :=
  phPrefix_of_words (fun o gl w => Closed H (first :: perm) o gl w) first perm k vs code h

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.skipLoop_of_chk
#print axioms Erdos64.Planar.Top.R10F.Arr17C.phAll_of_words
#print axioms Erdos64.Planar.Top.R10F.Arr17C.phList_of_words
#print axioms Erdos64.Planar.Top.R10F.Arr17C.phPrefix_of_words
#print axioms Erdos64.Planar.Top.R10F.Arr17C.chunkPh_of_words
#print axioms Erdos64.Planar.Top.R10F.Arr17C.piecePh_of_words
