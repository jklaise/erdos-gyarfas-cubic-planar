/-
Erdős Problem 64 for cubic planar graphs: certificates for the local models of L9 (pilot, agent R3P, 2026-12-09;
Boolean part only, no graph and no soundness).
-/
module

public import Erdos64.Planar.L9.LmCheck

/-!
# L9 certificates

The kernel checks a certificate tree instead of repeating the search of `lmRefuted` (`LmCheck.lean`).

* State `PS`: parent pointers (7 bits per label), face masks (16 bits) and f-label + 1 (7 bits) at the roots, all
  packed in natural numbers; the no-chord relations (bit `16 x + y`), the edge relations (14 bits at slot `16 x + y`),
  the chosen chord positions (L11). `umerge` identifies two classes without tests: a branch that is followed further
  needs no test, only a cut needs a witness.
* `LC.node kids`: one kid per option of the next UNC pair (`optsOf`: the no-chord option unless the pair is a forced
  chord, then the chord options unless L11 blocks them). A kid is a subtree, or a failure witness `LC.fm code d`:
  0 a common class (no-chord option); for a chord, at merge `d[0]`: 1 T1 (face `d[1]` on both classes), 2 two
  f-vertices, 3 T5 (face `d[1]` not allowed), 4 more than three faces, 5 T2 (an edge on three faces, with positions),
  6 T4 (faces `x < y` with a violated relation); 7 a common class off the chord ends.
* Leaves: `t7` (a cycle of length in U7 with distinct classes and an edge witness per edge), `t3` (four distinct
  neighbours), `t6` (third faces: a path of free edges through linked vertices whose end edges lie on one face, or a
  closed cycle of free edges with the size, f or face rule), `pr` (the witness prune; the witness length must be in
  U7: the conjunct that `LmCheck.witPrune` lacks).
* `lcRefuted m c`: the base model (`lmPrep`, computed once) and the tree.
-/

@[expose] public section

namespace Erdos64.Planar.L9

/-- Field `i` of width `w` of a packed natural number. -/
def pg (w x i : Nat) : Nat := (x >>> (w * i)) % (1 <<< w)

/-- Set field `i` of width `w` to `v`. -/
def ps (w x i v : Nat) : Nat := x - (pg w x i <<< (w * i)) + (v <<< (w * i))

def packL (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (packL w xs <<< w)

structure PS where
  par : Nat
  msk : Nat
  fl : Nat
  relN : Nat
  relE : Nat
  ch : List (Nat × Nat)

def pfind (par : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => if pg 7 par x == x then x else pfind par n (pg 7 par x)

def fnd (s : PS) (x : Nat) : Nat := pfind s.par 128 x

/-- Identify the classes of `a` and `b` (no test). -/
def umerge (s : PS) (a b : Nat) : PS :=
  let ra := fnd s a
  let rb := fnd s b
  if ra == rb then s else
  { s with par := ps 7 s.par rb ra,
           msk := ps 16 s.msk ra (pg 16 s.msk ra ||| pg 16 s.msk rb),
           fl := ps 7 s.fl ra (if pg 7 s.fl ra != 0 then pg 7 s.fl ra else pg 7 s.fl rb) }

def pairEq (x y A B : Nat) : Bool := (x == A && y == B) || (x == B && y == A)

/-- An edge witness: tag `t > 0` is face `t - 1` at position `p`; tag `0` is the f-edge from position `p`. -/
def edgeWP (m : LModel) (s : PS) (A B t p : Nat) : Bool :=
  if t == 0 then
    match fLabAt m p, fLabAt m ((p + 1) % m.K) with
    | some lp, some lq => pairEq (fnd s lp) (fnd s lq) A B
    | _, _ => false
  else
    decide (t - 1 < m.faces.length) && decide (p < (faceAt m (t - 1)).length) &&
      pairEq (fnd s ((faceAt m (t - 1)).getD p 0))
        (fnd s ((faceAt m (t - 1)).getD ((p + 1) % (faceAt m (t - 1)).length) 0)) A B

/-- A failing identification of `a` and `b` in state `s`, with the failure `code` and data `d`. -/
def mergeFail (m : LModel) (s : PS) (a b code : Nat) (d : List Nat) : Bool :=
  let ra := fnd s a
  let rb := fnd s b
  let ma := pg 16 s.msk ra
  let mb := pg 16 s.msk rb
  let fa := pg 7 s.fl ra
  let fb := pg 7 s.fl rb
  let nm := ma ||| mb
  let nfl := if fa != 0 then fa else fb
  if code == 1 then ra != rb && ma.testBit (d.getD 0 0) && mb.testBit (d.getD 0 0)
  else if code == 2 then ra != rb && fa != 0 && fb != 0
  else if code == 3 then
    ra != rb && nfl != 0 && nm.testBit (d.getD 0 0) && !(allowOf m (nfl - 1)).testBit (d.getD 0 0)
  else if code == 4 then ra != rb && decide (popc nm m.faces.length + (if nfl != 0 then 1 else 0) > 3)
  else if code == 5 then
    let s2 := umerge s a b
    let R := fnd s2 a
    let W := fnd s2 (d.getD 0 0)
    R != W && nodupN [d.getD 1 0, d.getD 3 0, d.getD 5 0] &&
      edgeWP m s2 R W (d.getD 1 0) (d.getD 2 0) && edgeWP m s2 R W (d.getD 3 0) (d.getD 4 0) &&
      edgeWP m s2 R W (d.getD 5 0) (d.getD 6 0)
  else if code == 6 then
    let s2 := umerge s a b
    let R := fnd s2 a
    let x := d.getD 0 0
    let y := d.getD 1 0
    let e := pg 14 s2.relE (x * 16 + y)
    decide (x < y) && (pg 16 s2.msk R).testBit x && (pg 16 s2.msk R).testBit y &&
      (s2.relN.testBit (x * 16 + y) || (e != 0 && fnd s2 (e % 128 - 1) != R && fnd s2 (e / 128 - 1) != R))
  else false

def setNon (s : PS) (p : Nat × Nat) : PS := { s with relN := s.relN ||| (1 <<< (p.1 * 16 + p.2)) }

def chordPre (m : LModel) (s : PS) (p : Nat × Nat) (ab : (Nat × Nat) × (Nat × Nat)) : PS :=
  { s with relE := ps 14 s.relE (p.1 * 16 + p.2) ((ab.1.1 + 1) + 128 * (ab.1.2 + 1)),
           ch := if m.fcp.getD p.1 0 == 0 || m.fcp.getD p.2 0 == 0 then s.ch
                 else (m.fcp.getD p.1 0, m.fcp.getD p.2 0) :: s.ch }

def chordPost (s1 : PS) (ab : (Nat × Nat) × (Nat × Nat)) : PS :=
  umerge (umerge s1 ab.1.1 ab.2.1) ab.1.2 ab.2.2

def chordFail (m : LModel) (s1 : PS) (p : Nat × Nat) (ab : (Nat × Nat) × (Nat × Nat)) (code : Nat)
    (d : List Nat) : Bool :=
  if code == 7 then
    let s3 := chordPost s1 ab
    let c := fnd s3 (d.getD 0 0)
    (faceAt m p.1).contains (d.getD 0 0) && (faceAt m p.2).contains (d.getD 1 0) && c == fnd s3 (d.getD 1 0) &&
      c != fnd s3 ab.1.1 && c != fnd s3 ab.1.2
  else if d.getD 0 0 == 1 then mergeFail m s1 ab.1.1 ab.2.1 code (d.drop 1)
  else if d.getD 0 0 == 2 then mergeFail m (umerge s1 ab.1.1 ab.2.1) ab.1.2 ab.2.2 code (d.drop 1)
  else false

def l11P (m : LModel) (s : PS) (i j : Nat) : Bool :=
  let pi := m.fcp.getD i 0
  let pj := m.fcp.getD j 0
  if pi == 0 || pj == 0 then false else
  s.ch.any fun cd =>
    nodupN [pi, pj, cd.1, cd.2] &&
      insideC m.K (pi - 1) (pj - 1) (cd.1 - 1) != insideC m.K (pi - 1) (pj - 1) (cd.2 - 1)

/-- The options of the UNC pair at position `k` of the order, in the certificate's order. -/
def optsOf (m : LModel) (pre : Prep) (s : PS) (k : Nat) : List (Option ((Nat × Nat) × (Nat × Nat))) :=
  let p := m.order.getD k (0, 0)
  (if m.forcedCh.contains p then [] else [none]) ++
    (if l11P m s p.1 p.2 then [] else (chordsOf pre p.1 p.2).map some)

/-! ### Leaves -/

def t7Ok (m : LModel) (s : PS) (cyc : List Nat) (ed : List (Nat × Nat)) : Bool :=
  let R := cyc.map (fnd s)
  inU7 cyc.length && ed.length == cyc.length && nodupN R &&
    (List.range cyc.length).all fun q =>
      edgeWP m s (R.getD q 0) (R.getD ((q + 1) % cyc.length) 0) (ed.getD q (0, 0)).1 (ed.getD q (0, 0)).2

def t3Ok (m : LModel) (s : PS) (v : Nat) (ws : List Nat) (ed : List (Nat × Nat)) : Bool :=
  let R := (v :: ws).map (fnd s)
  ws.length == 4 && ed.length == 4 && nodupN R &&
    (List.range 4).all fun q =>
      edgeWP m s (R.getD 0 0) (R.getD (q + 1) 0) (ed.getD q (0, 0)).1 (ed.getD q (0, 0)).2

def leafEdges (m : LModel) (s : PS) : List ((Nat × Nat) × Nat) :=
  ((List.range m.faces.length).flatMap fun i =>
    (List.range (faceAt m i).length).map fun q =>
      (ordP (fnd s ((faceAt m i).getD q 0)) (fnd s ((faceAt m i).getD ((q + 1) % (faceAt m i).length) 0)), i + 1)) ++
  m.fedges.map (fun e => (ordP (fnd s e.1) (fnd s e.2), 0))

def tagsE (ae : List ((Nat × Nat) × Nat)) (A B : Nat) : List Nat :=
  dedupN (ae.filterMap fun t => if t.1 == ordP A B then some t.2 else none)

def oneTag (ae : List ((Nat × Nat) × Nat)) (A B : Nat) : Option Nat :=
  match tagsE ae A B with
  | [g] => some g
  | _ => none

def nbrsV (ae : List ((Nat × Nat) × Nat)) (V : Nat) : List Nat :=
  dedupN (ae.filterMap fun t => if t.1.1 == V then some t.1.2 else if t.1.2 == V then some t.1.1 else none)

def linkedV (m : LModel) (s : PS) (ae : List ((Nat × Nat) × Nat)) (V : Nat) : Bool :=
  (nbrsV ae V).length == 3 &&
    popc (pg 16 s.msk V) m.faces.length + (if pg 7 s.fl V != 0 then 1 else 0) == 2 &&
    ((nbrsV ae V).filter fun W => (tagsE ae V W).length == 1).length == 2

def fposC (m : LModel) (s : PS) (V : Nat) : Option Nat :=
  if pg 7 s.fl V != 0 then some (fPosOf m (pg 7 s.fl V - 1)) else none

def t6Closed (m : LModel) (s : PS) (ae : List ((Nat × Nat) × Nat)) (r : Nat) (Xs : List Nat) (d : List Nat) :
    Bool :=
  let L := Xs.length
  if r == 3 then
    let t := d.getD 0 0
    decide (t < L) && oneTag ae (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) == some 0 &&
      (match fposC m s (Xs.getD t 0), fposC m s (Xs.getD ((t + 1) % L) 0) with
       | some pa, some pb =>
         (m.szat.getD (if (pb + m.K - pa) % m.K == 1 then pa else pb) 0 != 0 &&
            m.szat.getD (if (pb + m.K - pa) % m.K == 1 then pa else pb) 0 != L) ||
         (m.szat.getD (if (pb + m.K - pa) % m.K == 1 then pa else pb) 0 == 0 && decide (L < 11))
       | _, _ => false)
  else if r == 4 then
    let fv := Xs.filter (fun V => (fposC m s V).isSome)
    let fe2 := (List.range L).filter fun t =>
      match fposC m s (Xs.getD t 0), fposC m s (Xs.getD ((t + 1) % L) 0) with
      | some pa, some pb => (pa + m.K - pb) % m.K == 1 || (pb + m.K - pa) % m.K == 1
      | _, _ => false
    fv.length != 2 || fe2.length != 1 ||
      !(fv.contains (Xs.getD (fe2.getD 0 0) 0) && fv.contains (Xs.getD ((fe2.getD 0 0 + 1) % L) 0))
  else if r == 5 then
    let fi := d.getD 0 0
    let cyF := (faceAt m fi).map (fnd s)
    let com := Xs.filter (fun V => cyF.contains V)
    com.length == 1 || decide (3 ≤ com.length) ||
      (com.length == 2 &&
        (!(tagsE ae (com.getD 0 0) (com.getD 1 0)).contains (fi + 1) ||
          !(List.range L).any (fun t =>
            ordP (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) == ordP (com.getD 0 0) (com.getD 1 0))))
  else false

def t6Ok (m : LModel) (s : PS) (r : Nat) (vs : List Nat) (d : List Nat) : Bool :=
  let ae := leafEdges m s
  let Xs := vs.map (fnd s)
  if r == 1 then
    decide (3 ≤ Xs.length) && nodupN Xs &&
      (List.range (Xs.length - 1)).all (fun t => (oneTag ae (Xs.getD t 0) (Xs.getD (t + 1) 0)).isSome) &&
      (List.range (Xs.length - 2)).all (fun t => linkedV m s ae (Xs.getD (t + 1) 0)) &&
      oneTag ae (Xs.getD 0 0) (Xs.getD 1 0) == oneTag ae (Xs.getD (Xs.length - 2) 0) (Xs.getD (Xs.length - 1) 0)
  else
    decide (3 ≤ Xs.length) && nodupN Xs &&
      (List.range Xs.length).all (fun t =>
        (oneTag ae (Xs.getD t 0) (Xs.getD ((t + 1) % Xs.length) 0)).isSome) &&
      Xs.all (linkedV m s ae) && t6Closed m s ae r Xs d

/-- The witness prune (the witness length must be in U7). -/
def witPruneP (m : LModel) (pre : Prep) (s : PS) (k : Nat) : Bool :=
  !m.wit.isEmpty && inU7 m.wit.length && nodupN (m.wit.map (fnd s)) &&
    decide (((m.wit.map (fnd s)).filter (fun c => ((pre.cand.getD k []).map (fnd s)).contains c)).length < 2)

/-! ### The certificate tree -/

inductive LC where
  | node (ch : List LC) : LC
  | fm (code : Nat) (d : List Nat) : LC
  | t7 (cyc : List Nat) (ed : List (Nat × Nat)) : LC
  | t3 (v : Nat) (ws : List Nat) (ed : List (Nat × Nat)) : LC
  | t6 (r : Nat) (vs : List Nat) (d : List Nat) : LC
  | pr : LC

mutual
def chkLC (m : LModel) (pre : Prep) (k : Nat) (s : PS) : LC → Bool
  | .node ch => decide (k < m.order.length) && chkKidsLC m pre k s (optsOf m pre s k) ch
  | .fm _ _ => false
  | .t7 cyc ed => decide (m.order.length ≤ k) && t7Ok m s cyc ed
  | .t3 v ws ed => decide (m.order.length ≤ k) && t3Ok m s v ws ed
  | .t6 r vs d => decide (m.order.length ≤ k) && t6Ok m s r vs d
  | .pr => witPruneP m pre s k

def chkKidsLC (m : LModel) (pre : Prep) (k : Nat) (s : PS) :
    List (Option ((Nat × Nat) × (Nat × Nat))) → List LC → Bool
  | [], [] => true
  | none :: os, (.fm code d) :: cs =>
    (code == 0 && (faceAt m (m.order.getD k (0, 0)).1).contains (d.getD 0 0) &&
      (faceAt m (m.order.getD k (0, 0)).2).contains (d.getD 1 0) && fnd s (d.getD 0 0) == fnd s (d.getD 1 0)) &&
      chkKidsLC m pre k s os cs
  | none :: os, c :: cs =>
    chkLC m pre (k + 1) (setNon s (m.order.getD k (0, 0))) c && chkKidsLC m pre k s os cs
  | (some ab) :: os, (.fm code d) :: cs =>
    chordFail m (chordPre m s (m.order.getD k (0, 0)) ab) (m.order.getD k (0, 0)) ab code d &&
      chkKidsLC m pre k s os cs
  | (some ab) :: os, c :: cs =>
    chkLC m pre (k + 1) (chordPost (chordPre m s (m.order.getD k (0, 0)) ab) ab) c && chkKidsLC m pre k s os cs
  | _, _ => false
end

def toPS (st : LS) : PS :=
  { par := packL 7 st.rep, msk := packL 16 st.fm, fl := packL 7 st.fl,
    relN := st.rel.foldl (fun acc r => match r.2 with
      | none => acc ||| (1 <<< (r.1.1 * 16 + r.1.2))
      | some _ => acc) 0,
    relE := st.rel.foldl (fun acc r => match r.2 with
      | some e => ps 14 acc (r.1.1 * 16 + r.1.2) ((e.1 + 1) + 128 * (e.2 + 1))
      | none => acc) 0,
    ch := [] }

/-- **The certificate check of a local model**: the base model and the certificate tree. -/
def lcRefuted (m : LModel) (c : LC) : Bool :=
  match lmPrep m with
  | none => false
  | some pre => chkLC m pre 0 (toPS pre.st) c

end Erdos64.Planar.L9

end
