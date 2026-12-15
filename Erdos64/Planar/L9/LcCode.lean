/-
Erdős Problem 64 for cubic planar graphs: compact certificate blocks for the L9 production (agent R3P, 2026-12-10).
A block of certificate trees is written as one natural number (its bytes, least significant first, are a postorder
token stream) and decoded by the kernel. The decoder needs no proof: `lcRefuted` checks whatever tree it produces.
-/
module

public import Erdos64.Planar.L9.LcSplit

/-!
# Compact certificate blocks

* `digs fuel n len acc`: the `len` bytes of `n` (least significant first) in front of `acc`, by halving.
* `parseLC`: a postorder stack machine from tokens to trees; `decLC n len`: the trees of a block.
  Tokens: `0` = `pr`; `1 k` = `node` of the last `k` trees; `2 code n d₁ … dₙ` = `fm`; `3 n c₁ … cₙ m (a b)₁ … (a b)ₘ`
  = `t7`; `4 v n w₁ … wₙ m (a b)₁ … (a b)ₘ` = `t3`; `5 r n v₁ … vₙ m d₁ … dₘ` = `t6`.
* `chkKidsLC_len`, `chkKidsLC_append`: a kid check is the conjunction of the checks of consecutive parts.
* `lcRefuted_of_pre`: `lcRefuted` from the base model and the check at the root.
* `lmWX`: extra per-model checks (packed widths; positioned faces carry their f-labels).
-/

@[expose] public section

namespace Erdos64.Planar.L9

deriving instance DecidableEq for LS
deriving instance DecidableEq for Prep

/-- The `len` bytes of `n` (least significant first) in front of `acc`, by halving (`fuel` = depth). -/
def digs : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | fuel + 1, n, len, acc =>
    if len == 0 then acc
    else if len == 1 then n :: acc
    else
      let h := len / 2
      digs fuel (n % Nat.shiftLeft 1 (8 * h)) h (digs fuel (Nat.shiftRight n (8 * h)) (len - h) acc)

/-- The first `k` tokens and the rest. -/
def takeT : Nat → List Nat → List Nat × List Nat
  | 0, r => ([], r)
  | _ + 1, [] => ([], [])
  | k + 1, x :: r => let p := takeT k r; (x :: p.1, p.2)

/-- The first `k` token pairs and the rest. -/
def takeP : Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, r => ([], r)
  | k + 1, x :: y :: r => let p := takeP k r; ((x, y) :: p.1, p.2)
  | _ + 1, _ => ([], [])

/-- The postorder stack machine (`fuel` bounds the number of items). -/
def parseLC : Nat → List Nat → List LC → List LC
  | 0, _, st => st
  | _ + 1, [], st => st
  | f + 1, t :: r, st =>
    if t == 0 then parseLC f r (LC.pr :: st)
    else if t == 1 then
      match r with
      | k :: r' => parseLC f r' (LC.node (st.take k).reverse :: st.drop k)
      | [] => st
    else if t == 2 then
      match r with
      | code :: n :: r' => let p := takeT n r'; parseLC f p.2 (LC.fm code p.1 :: st)
      | _ => st
    else if t == 3 then
      match r with
      | n :: r' =>
        let p := takeT n r'
        match p.2 with
        | m :: r'' => let q := takeP m r''; parseLC f q.2 (LC.t7 p.1 q.1 :: st)
        | [] => st
      | [] => st
    else if t == 4 then
      match r with
      | v :: n :: r' =>
        let p := takeT n r'
        match p.2 with
        | m :: r'' => let q := takeP m r''; parseLC f q.2 (LC.t3 v p.1 q.1 :: st)
        | [] => st
      | _ => st
    else if t == 5 then
      match r with
      | rr :: n :: r' =>
        let p := takeT n r'
        match p.2 with
        | m :: r'' => let q := takeT m r''; parseLC f q.2 (LC.t6 rr p.1 q.1 :: st)
        | [] => st
      | _ => st
    else st

/-- **The trees of a block** written as the number `n` with `len` bytes. -/
def decLC (n len : Nat) : List LC := (parseLC len (digs 40 n len []) []).reverse

/-- **Extra per-model checks** for the soundness proof: at most 16 faces and fewer than 128 labels (the packed
widths of `PS`), and every positioned face (f-position entry `q + 1`) carries the f-labels of positions `q` and
`q + 1` on its cycle. -/
def lmWX (m : LModel) : Bool :=
  decide (m.faces.length ≤ 16) && decide (m.nl < 128) &&
    (List.range m.faces.length).all fun i =>
      m.fcp.getD i 0 == 0 ||
        ((m.fpos.any fun xp => xp.2 == m.fcp.getD i 0 - 1 && (m.faces.getD i []).contains xp.1) &&
          (m.fpos.any fun xp => xp.2 == m.fcp.getD i 0 % 17 && (m.faces.getD i []).contains xp.1))

/-- A kid check that holds has as many options as kids. -/
theorem chkKidsLC_len {m : LModel} {pre : Prep} {k : Nat} {s : PS} :
    ∀ {os : List (Option ((Nat × Nat) × (Nat × Nat)))} {cs : List LC},
      chkKidsLC m pre k s os cs = true → os.length = cs.length
  | [], [], _ => rfl
  | o :: os, c :: cs, h => by
    rw [chkKidsLC_cons, Bool.and_eq_true] at h
    simp [chkKidsLC_len h.2]
  | [], _ :: _, h => by simp [chkKidsLC] at h
  | o :: _, [], h => by cases o <;> simp [chkKidsLC] at h

/-- **Appending parts.** -/
theorem chkKidsLC_append {m : LModel} {pre : Prep} {k : Nat} {s : PS}
    {os1 : List (Option ((Nat × Nat) × (Nat × Nat)))} {cs1 : List LC}
    {os2 : List (Option ((Nat × Nat) × (Nat × Nat)))} {cs2 : List LC}
    (h1 : chkKidsLC m pre k s os1 cs1 = true) (h2 : chkKidsLC m pre k s os2 cs2 = true) :
    chkKidsLC m pre k s (os1 ++ os2) (cs1 ++ cs2) = true :=
  chkKidsLC_append_true (chkKidsLC_len h1) h1 h2

/-- **The root.** -/
theorem lcRefuted_of_pre {m : LModel} {pre : Prep} {c : LC} (hp : lmPrep m = some pre)
    (h : chkLC m pre 0 (toPS pre.st) c = true) : lcRefuted m c = true := by
  unfold lcRefuted
  rw [hp]
  exact h

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.chkKidsLC_append
#print axioms Erdos64.Planar.L9.lcRefuted_of_pre
