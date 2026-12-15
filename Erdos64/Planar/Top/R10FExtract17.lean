/-
Erdős Problem 64 for cubic planar graphs: the extraction lemmas of the size-17 tree production (agent R10F,
2026-12-10). A chunk theorem `certRange first perm k0 k1 code = true` accepts each template of its index range with
some code (`certRange_tpl`); a piece `certPrefix first perm k vs code = true` gives the template `k`, the task after
the prefix `vs` (with `|vs| ≤ |gaps|`), and a successful `chkLoop` run (`certPrefix_spec`). Also the Lean form of the
MAX restriction (coordinator decision of step 27, Option 2): `scanMax` reads the records of a code list with the
record lengths of `chkLoop` and checks that every MAX record uses one of the 15 pairs of `allowed15`.
-/
module

public import Erdos64.Planar.Top.R10FCover17
public import Erdos64.Planar.Top.R10FC17c.N001

/-!
# Extraction lemmas

* `certRange_fold`, `certRange_tpl`: a chunk theorem accepts every template of its range (index into `tplList`).
* `getElem?_of_drop`, `afterPrefix_len`, `certPrefix_spec`: the data of a prefix piece.
* `allowed15`, `scanMax`: the MAX restriction as a Boolean check of a code list; `scanMax_N001_1`: a test on the first
  chunk of `R10FC17c/N001`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open Erdos64.Planar.Top.R10F.Arr17K

/-- **A chunk theorem as a fold over `tplList`.** -/
theorem certRange_fold {first : ℕ} {perm : List ℕ} {k0 k1 : ℕ} {code : List ℕ}
    (h : certRange first perm k0 k1 code = true) :
    (((tplList first perm).drop k0).take (k1 - k0)).foldl
      (fun acc t => acc.bind (chkTpl (first :: perm) t.1 t.2)) (some code) = some [] := by
  simp only [certRange] at h
  split at h
  · rename_i heq
    exact heq
  · cases h

/-- **A chunk theorem accepts every template of its range** with some code. -/
theorem certRange_tpl {first : ℕ} {perm : List ℕ} {k0 k1 : ℕ} {code : List ℕ}
    (h : certRange first perm k0 k1 code = true) {k : ℕ} (hk0 : k0 ≤ k) (hk1 : k < k1)
    {t : List Bool × List ℕ} (ht : (tplList first perm)[k]? = some t) :
    ∃ c r, chkTpl (first :: perm) t.1 t.2 c = some r := by
  have hf := certRange_fold h
  apply fold_some (fun (t : List Bool × List ℕ) => chkTpl (first :: perm) t.1 t.2) _ code [] hf t
  have e1 : k0 + (k - k0) = k := by omega
  have e2 : k - k0 < k1 - k0 := by omega
  have hget : (((tplList first perm).drop k0).take (k1 - k0))[k - k0]? = some t := by
    rw [List.getElem?_take_of_lt e2, List.getElem?_drop, e1, ht]
  exact List.mem_of_getElem? hget

theorem getElem?_of_drop {α : Type} {l : List α} {k : ℕ} {x : α} {rest : List α} (h : l.drop k = x :: rest) :
    l[k]? = some x := by
  have h1 : (l.drop k)[0]? = some x := by simp [h]
  simpa using h1

/-- A successful prefix walk has a prefix no longer than the gap list. -/
theorem afterPrefix_len : ∀ (gaps vs : List ℕ) (w g : ℕ) (task : List ℕ × ℕ × ℕ),
    afterPrefix gaps vs w g = some task → vs.length ≤ gaps.length
  | gaps, [], w, g, task, h => by simp
  | g' :: gs, v :: vs, w, g, task, h => by
    have h' := afterPrefix_len gs vs (setW w g' v) g' task h
    simp only [List.length_cons]
    omega
  | [], _ :: _, w, g, task, h => by cases h

/-- **The data of a prefix piece**: the template `k` of `tplList`, the task after the prefix, and a successful
`chkLoop` run from that task. -/
theorem certPrefix_spec {first : ℕ} {perm : List ℕ} {k : ℕ} {vs code : List ℕ}
    (h : certPrefix first perm k vs code = true) :
    ∃ (o : List Bool) (gl : List ℕ) (task : List ℕ × ℕ × ℕ), (tplList first perm)[k]? = some (o, gl) ∧
      afterPrefix (build (first :: perm) o gl).gaps vs (build (first :: perm) o gl).w 17 = some task ∧
      chkLoop (slots (first :: perm) o gl 0) (build (first :: perm) o gl).cons (code.length + 1) [task] code =
        some [] := by
  simp only [certPrefix] at h
  split at h
  · cases h
  · rename_i o gl rest hdrop
    split at h
    · cases h
    · rename_i task hap
      split at h
      · rename_i hck
        exact ⟨o, gl, task, getElem?_of_drop hdrop, hap, hck⟩
      · cases h

/-! ### The MAX restriction -/

/-- The MAX pairs (class, pattern) that the certificates use (runs 108, 109). -/
def allowed15 : List (ℕ × ℕ) :=
  [(3, 6), (6, 0), (6, 2), (0, 26), (0, 25), (0, 33), (7, 0), (12, 4), (5, 6), (5, 5), (7, 1), (3, 1), (0, 34),
    (4, 1), (12, 0)]

/-- Every MAX record `22 s p` of the code (read with the record lengths of `chkLoop`: `20 i r`, `21 n` and `4 n`
naturals, `22 s p`, `23 x`, and one natural for `10`, `11`, `12`, `13`) has `(order[s], p)` in `allowed`. -/
def scanMax (order : List ℕ) (allowed : List (ℕ × ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, r :: rest =>
    if r = 22 then
      (match rest with
       | s :: pid :: rest' => allowed.contains (order.getD s 99, pid) && scanMax order allowed fuel rest'
       | _ => true)
    else if r = 20 then scanMax order allowed fuel (rest.drop 2)
    else if r = 21 then
      (match rest with
       | n :: rest' => scanMax order allowed fuel (rest'.drop (4 * n))
       | [] => true)
    else if r = 23 then scanMax order allowed fuel (rest.drop 1)
    else scanMax order allowed fuel rest

/-- Test of the MAX restriction on the first chunk of `R10FC17c/N001`. -/
theorem scanMax_N001_1 : scanMax [0, 0, 1, 1, 1, 1, 21] allowed15 cn001_1.length cn001_1 = true := by
  decide +kernel

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.certRange_fold
#print axioms Erdos64.Planar.Top.R10F.Arr17C.certRange_tpl
#print axioms Erdos64.Planar.Top.R10F.Arr17C.afterPrefix_len
#print axioms Erdos64.Planar.Top.R10F.Arr17C.certPrefix_spec
#print axioms Erdos64.Planar.Top.R10F.Arr17C.scanMax_N001_1
