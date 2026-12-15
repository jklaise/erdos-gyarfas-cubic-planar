/-
Erdős Problem 64 for cubic planar graphs: the prefix check of the size-17 arrangement certificates (agent R10F,
2026-12-10). A template whose tree is too large for one `decide +kernel` is split at its first gap positions: the
subtree below a gap-value prefix `vs` is checked on its own (`certPrefix`). A split template is covered when its root
and the nodes above the split level are branch nodes and every prefix of the split level has its certificate (the
generator `fullproof/lean/R10F/scripts/r10f_cert17_fix.py` writes all 5 children of every split node).
-/
module

public import Erdos64.Planar.Top.R10FCert17b

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open Erdos64.Planar.Top.R10F.Arr17K

/-- The templates of a cyclic order, in the order of `certRange`. -/
def tplList (first : ℕ) (perm : List ℕ) : List (List Bool × List ℕ) :=
  let order := first :: perm
  let m := order.length
  let G := 17 - order.foldl (fun s c => s + (chainOf c).length) 0
  (orientsP order).foldr (fun o acc => (comps G m).map (fun gl => (o, gl)) ++ acc) []

/-- The task after the gap-value prefix: remaining gaps, word, last assigned gap (`17` if none). -/
def afterPrefix : List ℕ → List ℕ → ℕ → ℕ → Option (List ℕ × ℕ × ℕ)
  | gaps, [], w, g => some (gaps, w, g)
  | g :: gs, v :: vs, w, _ => afterPrefix gs vs (setW w g v) g
  | [], _ :: _, _, _ => none

/-- **The check of the subtree below the gap-value prefix `vs`** of template `k` of the cyclic order
`first :: perm` (the code is the record of that subtree: `13` if the last prefix value is pruned, or a node). -/
def certPrefix (first : ℕ) (perm : List ℕ) (k : ℕ) (vs : List ℕ) (code : List ℕ) : Bool :=
  let order := first :: perm
  match (tplList first perm).drop k with
  | [] => false
  | (o, gl) :: _ =>
    let t := build order o gl
    match afterPrefix t.gaps vs t.w 17 with
    | none => false
    | some task =>
      match chkLoop (slots order o gl 0) t.cons (code.length + 1) [task] code with
      | some [] => true
      | _ => false

end Erdos64.Planar.Top.R10F.Arr17C

end
