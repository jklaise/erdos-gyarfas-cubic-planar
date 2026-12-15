/-
Erdős Problem 64 for cubic planar graphs: the local-model checker L9 (pilot, agent R3P, 2026-12-08; Boolean part only,
no graph and no soundness).
-/
module

/-!
# L9: the Boolean local-model checker

A port of S17B's `s17b_lm.Search` (`S17B/s17b_lm.py`, stage 3) to Boolean Lean functions that the kernel can run
(`decide +kernel`). Every function is structurally recursive (no well-founded recursion).

* `LModel`: the builder output (labels `0 … nl-1`, model faces as label cycles, f-labels with positions and the face
  masks they may meet, f-edges, forced identifications, the builder's CNA pairs, the search order of the UNC pairs, the
  f-positions of the faces (L11), forced chords (FAM2 pair certification), the witness cycle of a RUNL window, the
  sizes of the f-neighbours (0 = class B), and T7 cycle hints).
* `LS`: union-find state (class representative per label, face mask and f-label at the representative, decided pair
  relations, chosen chord positions for L11).
* `lmMerge`: an identification with the monotone tests T1, two f-vertices, T5, a vertex on more than three faces,
  T2 at the merged vertex, T4 for decided pairs.
* `lmPrep`: forced identifications, pair statuses (FA / CNA / UNC; a base model with one common vertex or two
  non-edge common vertices is not refuted), global T2, free edges, the order check (the order lists exactly the UNC
  pairs), the witness check.
* `lmDfs`: the pattern search (per UNC pair: no chord if there is no common vertex; a chord = one free edge of each
  face, both orientations), the L11 rule for chords between f-neighbours, the witness prune (the witness cycle keeps
  distinct classes and at most one of them can still be identified).
* `lmLeafBad`: the complete-pattern tests T3 (degree), T6 (third faces), T7 (a cycle hint of length 4, 8, 16 or 32
  with distinct classes and edges in the quotient).
* `lmRefuted m`: every chord pattern is refuted.
-/

@[expose] public section

namespace Erdos64.Planar.L9

/-- A local model. -/
structure LModel where
  nl : Nat
  faces : List (List Nat)
  fpos : List (Nat × Nat)
  allow : List (Nat × Nat)
  fedges : List (Nat × Nat)
  forced : List (Nat × Nat)
  cna : List (Nat × Nat)
  order : List (Nat × Nat)
  fcp : List Nat
  forcedCh : List (Nat × Nat)
  wit : List Nat
  szat : List Nat
  hints : List (List Nat)
  K : Nat

/-- The union-find state. `fl` holds the f-label plus one (0: no f-label). -/
structure LS where
  rep : List Nat
  fm : List Nat
  fl : List Nat
  rel : List ((Nat × Nat) × Option (Nat × Nat))
  ch : List (Nat × Nat)

/-! ### Small list helpers (structural recursion) -/

def dedupN : List Nat → List Nat
  | [] => []
  | x :: xs => let r := dedupN xs; if r.contains x then r else x :: r

def dedupP : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => let r := dedupP xs; if r.contains x then r else x :: r

def nodupN : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupN xs

def ordP (a b : Nat) : Nat × Nat := if a ≤ b then (a, b) else (b, a)

def lookupN (l : List (Nat × Nat)) (x : Nat) : Option Nat :=
  match l.find? (fun p => p.1 == x) with
  | some p => some p.2
  | none => none

def popc (n w : Nat) : Nat := (List.range w).foldl (fun acc i => if n.testBit i then acc + 1 else acc) 0

def inU7 (n : Nat) : Bool := n == 4 || n == 8 || n == 16 || n == 32 || n == 64 || n == 128

/-- `x` lies strictly inside the cyclic interval from `a` to `b` (forward, modulo `K`). -/
def insideC (K a b x : Nat) : Bool :=
  decide (0 < (x + K - a) % K) && decide ((x + K - a) % K < (b + K - a) % K)

/-- Two labels are consecutive in a cycle. -/
def consecC (cyc : List Nat) (a b : Nat) : Bool :=
  let n := cyc.length
  (List.range n).any fun k =>
    let x := cyc.getD k 0
    let y := cyc.getD ((k + 1) % n) 0
    (x == a && y == b) || (x == b && y == a)

/-- The unordered edges of a cycle. -/
def edgesOf (cyc : List Nat) : List (Nat × Nat) :=
  let n := cyc.length
  (List.range n).map fun k => ordP (cyc.getD k 0) (cyc.getD ((k + 1) % n) 0)

/-! ### The model data -/

def nfOf (m : LModel) : Nat := m.faces.length

def faceAt (m : LModel) (i : Nat) : List Nat := m.faces.getD i []

def labMask (m : LModel) (x : Nat) : Nat :=
  (List.range m.faces.length).foldl (fun acc i => if (faceAt m i).contains x then acc ||| (1 <<< i) else acc) 0

def isFLab (m : LModel) (x : Nat) : Bool := m.fpos.any (fun p => p.1 == x)

def fPosOf (m : LModel) (x : Nat) : Nat := (lookupN m.fpos x).getD 0

def fLabAt (m : LModel) (q : Nat) : Option Nat :=
  match m.fpos.find? (fun p => p.2 == q) with
  | some p => some p.1
  | none => none

def allowOf (m : LModel) (x : Nat) : Nat := (lookupN m.allow x).getD 0

def initLS (m : LModel) : LS :=
  { rep := List.range m.nl
    fm := (List.range m.nl).map (labMask m)
    fl := (List.range m.nl).map (fun x => if isFLab m x then x + 1 else 0)
    rel := []
    ch := [] }

def gR (st : LS) (x : Nat) : Nat := st.rep.getD x x

def relOf (st : LS) (i j : Nat) : Option (Option (Nat × Nat)) :=
  match st.rel.find? (fun r => r.1 == (i, j)) with
  | some r => some r.2
  | none => none

def classesOf (m : LModel) (st : LS) (i : Nat) : List Nat := (faceAt m i).map (gR st)

def commonC (m : LModel) (st : LS) (i j : Nat) : List Nat :=
  let a := classesOf m st i
  (dedupN (classesOf m st j)).filter (fun x => a.contains x)

/-! ### Identification with the monotone tests -/

/-- The (neighbour class, face tag) pairs at the class `ra` on face `i` (tag `i + 1`). -/
def faceNbrs (m : LModel) (rep : List Nat) (ra i : Nat) : List (Nat × Nat) :=
  let cy := faceAt m i
  let n := cy.length
  (List.range n).foldl (fun acc k =>
    if rep.getD (cy.getD k 0) 0 == ra then
      (rep.getD (cy.getD ((k + n - 1) % n) 0) 0, i + 1) :: (rep.getD (cy.getD ((k + 1) % n) 0) 0, i + 1) :: acc
    else acc) []

/-- T2 at one vertex: every neighbour class is reached through at most two faces (f has tag 0). -/
def t2At (prs : List (Nat × Nat)) : Bool :=
  prs.all fun p => decide ((dedupN ((prs.filter (fun q => q.1 == p.1)).map (·.2))).length ≤ 2)

def lmMerge (m : LModel) (st : LS) (a b : Nat) : Option LS :=
  let ra := gR st a
  let rb := gR st b
  if ra == rb then some st else
  let ma := st.fm.getD ra 0
  let mb := st.fm.getD rb 0
  if ma &&& mb != 0 then none else
  let fa := st.fl.getD ra 0
  let fb := st.fl.getD rb 0
  if fa != 0 && fb != 0 then none else
  let nm := ma ||| mb
  let nfl := if fa != 0 then fa else fb
  if nfl != 0 && (nm &&& allowOf m (nfl - 1)) != nm then none else
  if popc nm m.faces.length + (if nfl != 0 then 1 else 0) > 3 then none else
  let rep' := st.rep.map (fun r => if r == rb then ra else r)
  let st' : LS := { st with rep := rep', fm := st.fm.set ra nm, fl := st.fl.set ra nfl }
  let fl := (List.range m.faces.length).filter (fun i => nm.testBit i)
  let prs := fl.flatMap (faceNbrs m rep' ra)
  let prsF : List (Nat × Nat) :=
    if nfl == 0 then [] else
      let p0 := fPosOf m (nfl - 1)
      [(p0 + 1) % m.K, (p0 + m.K - 1) % m.K].filterMap fun q =>
        match fLabAt m q with
        | some lq => some (rep'.getD lq 0, 0)
        | none => none
  if !t2At (prs ++ prsF) then none else
  let t4 := fl.all fun x => fl.all fun y =>
    if x < y then
      match relOf st' x y with
      | some none => false
      | some (some e) => rep'.getD e.1 0 == ra || rep'.getD e.2 0 == ra
      | none => true
    else true
  if t4 then some st' else none

/-! ### The base model -/

structure Prep where
  st : LS
  unc : List (Nat × Nat)
  free : List (List (Nat × Nat))
  cand : List (List Nat)

def mergeAll (m : LModel) : Option LS → List (Nat × Nat) → Option LS
  | none, _ => none
  | some st, [] => some st
  | some st, p :: ps => mergeAll m (lmMerge m st p.1 p.2) ps

/-- All class edges with their tags (face `i` has tag `i + 1`, f has tag 0). -/
def tagEdges (m : LModel) (st : LS) : List ((Nat × Nat) × Nat) :=
  ((List.range m.faces.length).flatMap fun i => (edgesOf (classesOf m st i)).map (fun e => (e, i + 1))) ++
    m.fedges.map (fun e => (ordP (gR st e.1) (gR st e.2), 0))

def tagsOf (te : List ((Nat × Nat) × Nat)) (e : Nat × Nat) : List Nat :=
  dedupN ((te.filter (fun t => t.1 == e)).map (·.2))

def lmPrep (m : LModel) : Option Prep :=
  match mergeAll m (some (initLS m)) m.forced with
  | none => none
  | some st0 =>
    let nf := m.faces.length
    let prs := (List.range nf).flatMap fun i => ((List.range nf).filter (fun j => i < j)).map fun j => (i, j)
    -- statuses
    let step : Option (LS × List (Nat × Nat)) → Nat × Nat → Option (LS × List (Nat × Nat)) := fun acc p =>
      match acc with
      | none => none
      | some (st, unc) =>
        let com := commonC m st p.1 p.2
        if com.length == 2 then
          let c0 := com.getD 0 0
          let c1 := com.getD 1 0
          if consecC (classesOf m st p.1) c0 c1 && consecC (classesOf m st p.2) c0 c1 then
            some ({ st with rel := (p, some (c0, c1)) :: st.rel }, unc)
          else none
        else if com.length != 0 then none
        else if m.cna.contains p then some ({ st with rel := (p, none) :: st.rel }, unc)
        else some (st, unc ++ [p])
    match prs.foldl step (some (st0, [])) with
    | none => none
    | some (st1, unc) =>
      let te := tagEdges m st1
      let edgeOK := te.all fun t => decide ((te.filter (fun u => u.1 == t.1)).length ≤ 2)
      let fset := m.fedges.map (fun e => ordP (gR st1 e.1) (gR st1 e.2))
      let fcnt : Nat × Nat → Nat := fun e =>
        ((List.range nf).flatMap fun i => edgesOf (classesOf m st1 i)).filter (fun d => d == e) |>.length
      let free := (List.range nf).map fun i =>
        let cy := faceAt m i
        let n := cy.length
        ((List.range n).map fun k => (cy.getD k 0, cy.getD ((k + 1) % n) 0)).filter fun ab =>
          let e := ordP (gR st1 ab.1) (gR st1 ab.2)
          fcnt e == 1 && !fset.contains e
      let ordOK := m.order.all (fun p => unc.contains p) && unc.all (fun p => m.order.contains p) &&
        m.order.length == unc.length && m.forcedCh.all (fun p => unc.contains p)
      let wl := m.wit.length
      let witOK := m.wit.isEmpty ||
        (List.range wl).all fun k =>
          let e := ordP (gR st1 (m.wit.getD k 0)) (gR st1 (m.wit.getD ((k + 1) % wl) 0))
          te.any (fun t => t.1 == e)
      let candOf : Nat → List Nat := fun k =>
        (m.order.drop k).flatMap fun p =>
          ((free.getD p.1 []) ++ (free.getD p.2 [])).flatMap fun ab => [ab.1, ab.2]
      if edgeOK && ordOK && witOK then
        some { st := st1, unc := unc, free := free,
               cand := (List.range (m.order.length + 1)).map candOf }
      else none

/-! ### Complete-pattern tests -/

/-- T6 (third faces), a port of `Search.t6`: `true` when a test fails (the pattern is refuted). -/
def t6Bad (m : LModel) (st : LS) (te : List ((Nat × Nat) × Nat)) (nbrN : Nat → Nat) (vfN : Nat → Nat)
    (fcls : List (Nat × Nat)) : Bool :=
  let es := dedupP (te.map (·.1))
  let free := es.filter (fun e => (tagsOf te e).length == 1)
  if free.isEmpty then false else
  let nfr := free.length
  let atv : Nat → List Nat := fun v =>
    (List.range nfr).filter fun k => let e := free.getD k (0, 0); e.1 == v || e.2 == v
  let verts := dedupN (free.flatMap (fun e => [e.1, e.2]))
  let linked := verts.filter fun v => nbrN v == 3 && vfN v == 2 && (atv v).length == 2
  -- components of free edges (component id per free edge), joined at linked vertices
  let comp0 := List.range nfr
  let comp := linked.foldl (fun c v =>
    let ks := atv v
    let a := c.getD (ks.getD 0 0) 0
    let b := c.getD (ks.getD 1 0) 0
    if a == b then c else c.map (fun x => if x == b then a else x)) comp0
  let ids := dedupN comp
  let fposC : Nat → Option Nat := fun c => lookupN fcls c
  ids.any fun cid =>
    let ces := (List.range nfr).filter (fun k => comp.getD k 0 == cid) |>.map (fun k => free.getD k (0, 0))
    if ces.length < 2 then false else
    let tg := ces.map (fun e => (tagsOf te e).getD 0 0)
    if !nodupN tg then true else
    let cv := dedupN (ces.flatMap (fun e => [e.1, e.2]))
    let closed := cv.all (fun v => linked.contains v) && cv.length == ces.length
    if !closed then false else
    let L := ces.length
    if inU7 L || decide (L < 3) then true else
    let fe := ces.filter (fun e => (tagsOf te e).contains 0)
    let badSz : Bool :=
      match fe with
      | [] => false
      | e :: _ =>
        match fposC e.1, fposC e.2 with
        | some pa, some pb =>
          let q := if (pb + m.K - pa) % m.K == 1 then pa else pb
          let szq := m.szat.getD q 0
          (szq != 0 && szq != L) || (szq == 0 && decide (L < 11))
        | _, _ => false
    if badSz then true else
    let fv := cv.filter (fun v => (fposC v).isSome)
    let badF : Bool :=
      if fv.isEmpty then false else
        let fe2 := ces.filter fun e =>
          match fposC e.1, fposC e.2 with
          | some pa, some pb => (pa + m.K - pb) % m.K == 1 || (pb + m.K - pa) % m.K == 1
          | _, _ => false
        fv.length != 2 || fe2.length != 1 ||
          (match fe2 with
           | e :: _ => !(fv.contains e.1 && fv.contains e.2)
           | [] => true)
    if badF then true else
    (List.range m.faces.length).any fun fi =>
      let cy := classesOf m st fi
      let com := cv.filter (fun v => cy.contains v)
      if com.length == 1 || decide (com.length ≥ 3) then true
      else if com.length == 2 then
        let e := ordP (com.getD 0 0) (com.getD 1 0)
        !((tagsOf te e).contains (fi + 1)) || !ces.contains e
      else false

/-- The complete-pattern tests: `true` when T3, T6 or T7 (a cycle hint) refutes the pattern. -/
def lmLeafBad (m : LModel) (st : LS) : Bool :=
  let te := tagEdges m st
  let es := dedupP (te.map (·.1))
  let nbrs : Nat → List Nat := fun v => dedupN (es.filterMap fun e =>
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none)
  let vs := dedupN (es.flatMap (fun e => [e.1, e.2]))
  if vs.any (fun v => decide ((nbrs v).length > 3)) then true else
  let fcls := m.fpos.map (fun p => (gR st p.1, p.2))
  let vfN : Nat → Nat := fun v =>
    (dedupN ((te.filter (fun t => (t.1.1 == v || t.1.2 == v) && t.2 != 0)).map (·.2))).length +
      (if fcls.any (fun p => p.1 == v) then 1 else 0)
  if t6Bad m st te (fun v => (nbrs v).length) vfN fcls then true else
  (m.wit :: m.hints).any fun h =>
    let cl := h.map (gR st)
    let n := cl.length
    decide (n > 0) && inU7 n && decide (n ≤ 32) && nodupN cl &&
      (List.range n).all fun k => es.contains (ordP (cl.getD k 0) (cl.getD ((k + 1) % n) 0))

/-! ### The search -/

def chordsOf (pre : Prep) (i j : Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  (pre.free.getD i []).flatMap fun a => (pre.free.getD j []).flatMap fun b => [(a, b), (a, (b.2, b.1))]

def l11Blocked (m : LModel) (st : LS) (i j : Nat) : Bool :=
  let pi := m.fcp.getD i 0
  let pj := m.fcp.getD j 0
  if pi == 0 || pj == 0 then false else
  st.ch.any fun cd =>
    nodupN [pi, pj, cd.1, cd.2] &&
      insideC m.K (pi - 1) (pj - 1) (cd.1 - 1) != insideC m.K (pi - 1) (pj - 1) (cd.2 - 1)

def witPrune (m : LModel) (pre : Prep) (st : LS) (k : Nat) : Bool :=
  if m.wit.isEmpty then false else
  let cl := m.wit.map (gR st)
  let mg := (pre.cand.getD k []).map (gR st)
  nodupN cl && decide ((cl.filter (fun c => mg.contains c)).length < 2)

/-- The pattern search from position `k` of the order: `true` when every pattern below is refuted. -/
def lmDfs (m : LModel) (pre : Prep) : Nat → Nat → LS → Bool
  | 0, _, _ => false
  | fuel + 1, k, st =>
    if witPrune m pre st k then true else
    if k ≥ m.order.length then lmLeafBad m st else
    let p := m.order.getD k (0, 0)
    let i := p.1
    let j := p.2
    let pi := m.fcp.getD i 0
    let pj := m.fcp.getD j 0
    let ch' := if pi == 0 || pj == 0 then st.ch else (pi, pj) :: st.ch
    let noneOK : Bool :=
      if m.forcedCh.contains p then true
      else if (commonC m st i j).isEmpty then lmDfs m pre fuel (k + 1) { st with rel := (p, none) :: st.rel }
      else true
    let chordOK : Bool :=
      if l11Blocked m st i j then true else
      (chordsOf pre i j).all fun ab =>
        let st1 : LS := { st with rel := (p, some ab.1) :: st.rel, ch := ch' }
        match lmMerge m st1 ab.1.1 ab.2.1 with
        | none => true
        | some st2 =>
          match lmMerge m st2 ab.1.2 ab.2.2 with
          | none => true
          | some st3 =>
            let ra := gR st3 ab.1.1
            let rb := gR st3 ab.1.2
            if (commonC m st3 i j).all (fun c => c == ra || c == rb) then lmDfs m pre fuel (k + 1) st3
            else true
    noneOK && chordOK

/-- **The local-model checker**: every chord pattern of the model is refuted. -/
def lmRefuted (m : LModel) : Bool :=
  match lmPrep m with
  | none => false
  | some pre => lmDfs m pre (m.order.length + 2) 0 pre.st

end Erdos64.Planar.L9

end
