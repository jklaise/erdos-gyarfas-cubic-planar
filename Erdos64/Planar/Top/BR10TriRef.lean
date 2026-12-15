/-
Erdős Problem 64 for cubic planar graphs: the triple exclusion, refutation rules A, T3 and tree4
(agent BR10, 2026-12-08).
-/
module

public import Erdos64.Planar.Top.BR10TriBase

/-!
# Triple exclusion: the refutation rules

A center `c` with two partners `c1`, `c2` (attachments `Attach c c1 p1`, `Attach c c2 p2`) is refuted from the two
patterns alone (`TriCtx`: the attachments, the data facts of the patterns, path-disjointness of `c1`, `c2`, and R3 for
`(c1, c2)` when their keys are not a survivor pair).

* Vertex references `(side, vertex)` (side 0: center, 1, 2: partners) and canonical ids `canon` (a partner vertex
  attached to a center vertex is that center vertex). `gv_canon`: the canonical id is the same graph vertex.
  `canon_dist`: provably distinct canonical ids (`distC`) are distinct graph vertices.
* `adjB` / `adj_sound`: a type edge of one of the three clusters joins the two graph vertices.
* Rule A (`chkA`): a center vertex off `f` shared with both partners, partner keys not a survivor pair (R3).
* Rule T3 (`chkT3`): a vertex with four distinct neighbours (`H.cubic`).
* Rule tree4 (`chkTr`): four faces of the clusters forming a tree of total length `22 = 2·3 + 2^4` (`item22_one`).
* `pairChk_sound`: a pattern pair that passes `pairChk` cannot occur.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Data: references, canonical ids and the checks -/

/-- A vertex reference: `(side, vertex)`, side `0` the center, `1`, `2` the partners. -/
abbrev VRef := ℕ × ℕ

/-- The center vertex that the pattern attaches to the partner vertex `w`, if any. -/
def cidOf (p : Pat) (w : ℕ) : Option ℕ := ((patIds p).find? (fun e => e.2 == w)).map Prod.fst

/-- The canonical id of a reference. -/
def canon (p1 p2 : Pat) (r : VRef) : VRef :=
  if r.1 = 1 then (match cidOf p1 r.2 with | some v => (0, v) | none => (1, r.2))
  else if r.1 = 2 then (match cidOf p2 r.2 with | some v => (0, v) | none => (2, r.2))
  else (0, r.2)

/-- Two canonical ids of different partners, both off `f`, under survivor partner keys: they may be one vertex. -/
def unsure (p1 p2 : Pat) (a b : VRef) : Bool :=
  survU (patPk p1) (patPk p2) &&
    ((a.1 == 1 && (b.1 == 2 && (!((patPonf p1).contains a.2) && !((patPonf p2).contains b.2)))) ||
      (a.1 == 2 && (b.1 == 1 && (!((patPonf p2).contains a.2) && !((patPonf p1).contains b.2)))))

/-- Provably distinct canonical ids. -/
def distC (p1 p2 : Pat) (a b : VRef) : Bool := (a != b) && !unsure p1 p2 a b

/-- The type of side `s`. -/
def tyOf (p1 p2 : Pat) (s : ℕ) : ClusterType :=
  if s = 1 then tdxKeyT (patPk p1) (patPm p1)
  else if s = 2 then tdxKeyT (patPk p2) (patPm p2) else tdxKeyT (patK p1) (patMc p1)

/-- A valid reference. -/
def validR (p1 p2 : Pat) (r : VRef) : Bool := decide (r.1 ≤ 2) && decide (r.2 < (tyOf p1 p2 r.1).n)

/-- The face `m` of side `s`, as a list of numbers. -/
def faceOf (p1 p2 : Pat) (s m : ℕ) : List ℕ := ((tyOf p1 p2 s).faces.getD m []).map Fin.val

/-- The canonical edges of the face `A = (s, m)`. -/
def edgesOf (p1 p2 : Pat) (A : ℕ × ℕ) : List (VRef × VRef) :=
  (List.range (faceOf p1 p2 A.1 A.2).length).map fun t =>
    (canon p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD t 0),
      canon p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD ((t + 1) % (faceOf p1 p2 A.1 A.2).length) 0))

/-- `u` and `x` are joined by a type edge of one of the three clusters (canonical ids). -/
def adjB (p1 p2 : Pat) (u x : VRef) : Bool :=
  (List.range 3).any fun s => (List.range (tyOf p1 p2 s).faces.length).any fun m =>
    (edgesOf p1 p2 (s, m)).any fun e =>
      (e.1 == canon p1 p2 u && e.2 == canon p1 p2 x) || (e.2 == canon p1 p2 u && e.1 == canon p1 p2 x)

/-- The faces `A`, `B` have a common canonical edge. -/
def shareB (p1 p2 : Pat) (A B : ℕ × ℕ) : Bool :=
  (edgesOf p1 p2 A).any fun e => (edgesOf p1 p2 B).any fun e' =>
    (e.1 == e'.1 && e.2 == e'.2) || (e.1 == e'.2 && e.2 == e'.1)

/-- The faces `A`, `B` provably have no common edge. -/
def noShareB (p1 p2 : Pat) (A B : ℕ × ℕ) : Bool :=
  (edgesOf p1 p2 A).all fun e => (edgesOf p1 p2 B).all fun e' =>
    (distC p1 p2 e.1 e'.1 || distC p1 p2 e.2 e'.2) && (distC p1 p2 e.1 e'.2 || distC p1 p2 e.2 e'.1)

/-- The faces `A`, `B` are provably different faces. -/
def fdistB (p1 p2 : Pat) (A B : ℕ × ℕ) : Bool :=
  ((faceOf p1 p2 A.1 A.2).length != (faceOf p1 p2 B.1 B.2).length) ||
    (faceOf p1 p2 A.1 A.2).any fun x => (faceOf p1 p2 B.1 B.2).all fun y =>
      distC p1 p2 (canon p1 p2 (A.1, x)) (canon p1 p2 (B.1, y))

/-- A valid face reference. -/
def validF (p1 p2 : Pat) (A : ℕ × ℕ) : Bool := decide (A.1 ≤ 2) && decide (A.2 < (tyOf p1 p2 A.1).faces.length)

/-- Refutation witnesses. -/
inductive TriW where
  | a (v w1 w2 : ℕ)
  | t3 (u x1 x2 x3 x4 : VRef)
  | tr (A0 A1 A2 A3 : ℕ × ℕ) (q2 q3 : ℕ)

/-- Rule A. -/
def chkA (p1 p2 : Pat) (v w1 w2 : ℕ) : Bool :=
  !survU (patPk p1) (patPk p2) && ((patIds p1).contains (v, w1) && ((patIds p2).contains (v, w2) &&
    (!(patConf p1).contains v && (decide (v < (tyOf p1 p2 0).n) && (decide (w1 < (tyOf p1 p2 1).n) &&
      decide (w2 < (tyOf p1 p2 2).n))))))

/-- Rule T3. -/
def chkT3 (p1 p2 : Pat) (u x1 x2 x3 x4 : VRef) : Bool :=
  validR p1 p2 u && (validR p1 p2 x1 && (validR p1 p2 x2 && (validR p1 p2 x3 && (validR p1 p2 x4 &&
    (adjB p1 p2 u x1 && (adjB p1 p2 u x2 && (adjB p1 p2 u x3 && (adjB p1 p2 u x4 &&
    (distC p1 p2 (canon p1 p2 x1) (canon p1 p2 x2) && (distC p1 p2 (canon p1 p2 x1) (canon p1 p2 x3) &&
    (distC p1 p2 (canon p1 p2 x1) (canon p1 p2 x4) && (distC p1 p2 (canon p1 p2 x2) (canon p1 p2 x3) &&
    (distC p1 p2 (canon p1 p2 x2) (canon p1 p2 x4) && distC p1 p2 (canon p1 p2 x3) (canon p1 p2 x4))))))))))))))

/-- The parent of the third face (index `q < 2`). -/
def sel2 (A0 A1 : ℕ × ℕ) (q : ℕ) : ℕ × ℕ := if q = 0 then A0 else A1

/-- The parent of the fourth face (index `q < 3`), and the two other earlier faces. -/
def sel3 (A0 A1 A2 : ℕ × ℕ) (q : ℕ) : ℕ × ℕ := if q = 0 then A0 else if q = 1 then A1 else A2
def oth3a (A0 A1 : ℕ × ℕ) (q : ℕ) : ℕ × ℕ := if q = 0 then A1 else A0
def oth3b (A1 A2 : ℕ × ℕ) (q : ℕ) : ℕ × ℕ := if q = 2 then A1 else A2

/-- Rule tree4. -/
def chkTr (p1 p2 : Pat) (A0 A1 A2 A3 : ℕ × ℕ) (q2 q3 : ℕ) : Bool :=
  validF p1 p2 A0 && (validF p1 p2 A1 && (validF p1 p2 A2 && (validF p1 p2 A3 &&
    (decide ((faceOf p1 p2 A0.1 A0.2).length + (faceOf p1 p2 A1.1 A1.2).length +
      (faceOf p1 p2 A2.1 A2.2).length + (faceOf p1 p2 A3.1 A3.2).length = 22) &&
    (shareB p1 p2 A1 A0 && (decide (q2 < 2) && (shareB p1 p2 A2 (sel2 A0 A1 q2) &&
    (noShareB p1 p2 A2 (sel2 A0 A1 (1 - q2)) && (decide (q3 < 3) && (shareB p1 p2 A3 (sel3 A0 A1 A2 q3) &&
    (noShareB p1 p2 A3 (oth3a A0 A1 q3) && (noShareB p1 p2 A3 (oth3b A1 A2 q3) &&
    (fdistB p1 p2 A0 A1 && (fdistB p1 p2 A0 A2 && (fdistB p1 p2 A0 A3 && (fdistB p1 p2 A1 A2 &&
    (fdistB p1 p2 A1 A3 && fdistB p1 p2 A2 A3)))))))))))))))))

/-- The check of a witness. -/
def wChk (p1 p2 : Pat) : TriW → Bool
  | .a v w1 w2 => chkA p1 p2 v w1 w2
  | .t3 u x1 x2 x3 x4 => chkT3 p1 p2 u x1 x2 x3 x4
  | .tr A0 A1 A2 A3 q2 q3 => chkTr p1 p2 A0 A1 A2 A3 q2 q3

/-- Same center (key and mirror). -/
def sameC (p1 p2 : Pat) : Bool := (patK p1 == patK p2) && (patMc p1 == patMc p2)

/-- The faces of a type as lists of numbers. -/
def facesN (X : ClusterType) : List (List ℕ) := X.faces.map (List.map Fin.val)

/-- The check of a pattern pair: the witness for the same center, else the two center types differ. -/
def pairChk (p1 p2 : Pat) (w : TriW) : Bool :=
  if sameC p1 p2 then wChk p1 p2 w
  else facesN (tdxKeyT (patK p1) (patMc p1)) != facesN (tdxKeyT (patK p2) (patMc p2))

/-- A default pattern. -/
def dfltPat : Pat := (0, false, 0, false, [], [], [])

/-- The on-`f` partner vertices are path vertices. -/
def patPonfOK (p : Pat) : Bool :=
  (patPonf p).all fun w => ((tdxKeyT (patPk p) (patPm p)).path.map Fin.val).contains w

/-- The common vertices are in range. -/
def patIdsOK (p : Pat) : Bool :=
  (patIds p).all fun e => decide (e.1 < (tdxKeyT (patK p) (patMc p)).n) && decide (e.2 < (tdxKeyT (patPk p) (patPm p)).n)

/-- The data facts of a pattern. -/
def patDataOK (p : Pat) : Bool := patPonfOK p && patIdsOK p

/-! ### List facts -/

theorem getD_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem cidOf_some {p : Pat} {w v : ℕ} (h : cidOf p w = some v) : (v, w) ∈ patIds p := by
  unfold cidOf at h
  rcases hf : (patIds p).find? (fun e => e.2 == w) with _ | e
  · rw [hf] at h
    simp at h
  · rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    subst h
    have hee : (e.1, w) = e := by rw [← he]
    rw [hee]
    exact hm

theorem cidOf_none {p : Pat} {w : ℕ} (h : cidOf p w = none) (v : ℕ) : (v, w) ∉ patIds p := by
  intro hm
  unfold cidOf at h
  rcases hf : (patIds p).find? (fun e => e.2 == w) with _ | e
  · have := List.find?_eq_none.1 hf (v, w) hm
    simp at this
  · rw [hf] at h
    simp at h

theorem patDataOK_ids {p : Pat} (h : patDataOK p = true) {v w : ℕ} (hm : (v, w) ∈ patIds p) :
    v < (tdxKeyT (patK p) (patMc p)).n ∧ w < (tdxKeyT (patPk p) (patPm p)).n := by
  unfold patDataOK at h
  rw [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.1 h.2 (v, w) hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2

theorem patDataOK_ponf {p : Pat} (h : patDataOK p = true) {w : ℕ} (hw : w ∈ patPonf p) :
    w ∈ (tdxKeyT (patPk p) (patPm p)).path.map Fin.val := by
  unfold patDataOK at h
  rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 h.1 w hw
  simpa using h1

/-! ### The clusters of a triple -/

section Sound

variable {H : HK.HKData G} {f : H.ρ.Face}

/-- The cluster of side `s`. -/
def clOf (c c1 c2 : Cluster H f) (s : ℕ) : Cluster H f := if s = 1 then c1 else if s = 2 then c2 else c

/-- The image of a vertex number (a junk value out of range). -/
noncomputable def phiN (X : Cluster H f) (x : ℕ) : V := if h : x < X.T.n then X.φ ⟨x, h⟩ else X.d₀.fst

/-- The graph vertex of a reference. -/
noncomputable def gv (c c1 c2 : Cluster H f) (r : VRef) : V := phiN (clOf c c1 c2 r.1) r.2

theorem phiN_of {X : Cluster H f} {x : ℕ} (h : x < X.T.n) : phiN X x = X.φ ⟨x, h⟩ := dif_pos h

/-- **The context of a triple.** -/
structure TriCtx (c c1 c2 : Cluster H f) (p1 p2 : Pat) : Prop where
  h1 : Attach c c1 p1
  h2 : Attach c c2 p2
  ok1 : patDataOK p1 = true
  ok2 : patDataOK p2 = true
  d12 : ∀ x ∈ c1.pathVerts, x ∉ c2.pathVerts
  r3 : survU (patPk p1) (patPk p2) = false →
    ∀ (w1 : Fin c1.T.n) (w2 : Fin c2.T.n), c1.φ w1 = c2.φ w2 → c1.φ w1 ∈ H.ρ.faceVerts f

variable {c c1 c2 : Cluster H f} {p1 p2 : Pat}

theorem tyOf_eq (ctx : TriCtx c c1 c2 p1 p2) (s : ℕ) : tyOf p1 p2 s = (clOf c c1 c2 s).T := by
  unfold tyOf clOf
  split_ifs
  · exact ctx.h1.2.1.symm
  · exact ctx.h2.2.1.symm
  · exact ctx.h1.1.symm

theorem tyOf_n (ctx : TriCtx c c1 c2 p1 p2) (s : ℕ) : (tyOf p1 p2 s).n = (clOf c c1 c2 s).T.n := by
  rw [tyOf_eq ctx]

theorem faceOf_eq (ctx : TriCtx c c1 c2 p1 p2) (s m : ℕ) :
    faceOf p1 p2 s m = ((clOf c c1 c2 s).T.faces.getD m []).map Fin.val :=
  congrArg (fun T : ClusterType => (T.faces.getD m []).map Fin.val) (tyOf_eq ctx s)

theorem faces_len (ctx : TriCtx c c1 c2 p1 p2) (s : ℕ) :
    (tyOf p1 p2 s).faces.length = (clOf c c1 c2 s).T.faces.length :=
  congrArg (fun T : ClusterType => T.faces.length) (tyOf_eq ctx s)

theorem clOf0 : clOf c c1 c2 0 = c := rfl
theorem clOf1 : clOf c c1 c2 1 = c1 := rfl
theorem clOf2 : clOf c c1 c2 2 = c2 := rfl

theorem gv0 {x : ℕ} (h : x < c.T.n) : gv c c1 c2 (0, x) = c.φ ⟨x, h⟩ := phiN_of h
theorem gv1 {x : ℕ} (h : x < c1.T.n) : gv c c1 c2 (1, x) = c1.φ ⟨x, h⟩ := phiN_of h
theorem gv2 {x : ℕ} (h : x < c2.T.n) : gv c c1 c2 (2, x) = c2.φ ⟨x, h⟩ := phiN_of h

theorem valid_lt (ctx : TriCtx c c1 c2 p1 p2) {r : VRef} (h : validR p1 p2 r = true) :
    r.1 ≤ 2 ∧ r.2 < (clOf c c1 c2 r.1).T.n := by
  unfold validR at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact ⟨h.1, (tyOf_n ctx r.1) ▸ h.2⟩

/-! ### Canonical ids -/

/-- A canonical id: a center vertex, or a partner vertex that the pattern does not attach. -/
def CanonOK (c c1 c2 : Cluster H f) (p1 p2 : Pat) (a : VRef) : Prop :=
  (a.1 = 0 ∧ a.2 < c.T.n) ∨ (a.1 = 1 ∧ a.2 < c1.T.n ∧ cidOf p1 a.2 = none) ∨
    (a.1 = 2 ∧ a.2 < c2.T.n ∧ cidOf p2 a.2 = none)

theorem center_lt1 (ctx : TriCtx c c1 c2 p1 p2) {v w : ℕ} (hm : (v, w) ∈ patIds p1) : v < c.T.n := by
  have h := (patDataOK_ids ctx.ok1 hm).1
  rw [← ctx.h1.1] at h
  exact h

theorem center_lt2 (ctx : TriCtx c c1 c2 p1 p2) {v w : ℕ} (hm : (v, w) ∈ patIds p2) : v < c.T.n := by
  have h := (patDataOK_ids ctx.ok2 hm).1
  rw [← ctx.h2.1] at h
  exact h

/-- **The canonical id of a valid reference is the same graph vertex, and it is canonical.** -/
theorem canon_spec (ctx : TriCtx c c1 c2 p1 p2) (r : VRef) (hr : validR p1 p2 r = true) :
    CanonOK c c1 c2 p1 p2 (canon p1 p2 r) ∧ gv c c1 c2 (canon p1 p2 r) = gv c c1 c2 r := by
  obtain ⟨s, x⟩ := r
  have hs : s ≤ 2 := (valid_lt ctx hr).1
  have hx : x < (clOf c c1 c2 s).T.n := (valid_lt ctx hr).2
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · exact ⟨Or.inl ⟨rfl, hx⟩, rfl⟩
  · have e : canon p1 p2 (1, x) = (match cidOf p1 x with | some v => (0, v) | none => (1, x)) := rfl
    rw [e]
    rcases hcid : cidOf p1 x with _ | v
    · exact ⟨Or.inr (Or.inl ⟨rfl, hx, hcid⟩), rfl⟩
    · have hm := cidOf_some hcid
      have hv := center_lt1 ctx hm
      have hx1 : x < c1.T.n := hx
      refine ⟨Or.inl ⟨rfl, hv⟩, ?_⟩
      show gv c c1 c2 (0, v) = gv c c1 c2 (1, x)
      rw [gv0 hv, gv1 hx1]
      exact (ctx.h1.2.2.1 ⟨v, hv⟩ ⟨x, hx1⟩).1 hm
  · have e : canon p1 p2 (2, x) = (match cidOf p2 x with | some v => (0, v) | none => (2, x)) := rfl
    rw [e]
    rcases hcid : cidOf p2 x with _ | v
    · exact ⟨Or.inr (Or.inr ⟨rfl, hx, hcid⟩), rfl⟩
    · have hm := cidOf_some hcid
      have hv := center_lt2 ctx hm
      have hx2 : x < c2.T.n := hx
      refine ⟨Or.inl ⟨rfl, hv⟩, ?_⟩
      show gv c c1 c2 (0, v) = gv c c1 c2 (2, x)
      rw [gv0 hv, gv2 hx2]
      exact (ctx.h2.2.2.1 ⟨v, hv⟩ ⟨x, hx2⟩).1 hm

theorem canon_eq (ctx : TriCtx c c1 c2 p1 p2) {r r' : VRef} (hr : validR p1 p2 r = true)
    (hr' : validR p1 p2 r' = true) (h : canon p1 p2 r = canon p1 p2 r') : gv c c1 c2 r = gv c c1 c2 r' := by
  rw [← (canon_spec ctx r hr).2, ← (canon_spec ctx r' hr').2, h]

/-- A path vertex of a cluster from the pattern's on-`f` list. -/
theorem pathVert_of {X : Cluster H f} {k : ℕ} {m : Bool} (hT : X.T = tdxKeyT k m) {w : ℕ} (hw : w < X.T.n)
    (hp : w ∈ (tdxKeyT k m).path.map Fin.val) : X.φ ⟨w, hw⟩ ∈ X.pathVerts := by
  have hpv : X.T.path.map Fin.val = (tdxKeyT k m).path.map Fin.val :=
    congrArg (fun T : ClusterType => T.path.map Fin.val) hT
  rw [← hpv, List.mem_map] at hp
  obtain ⟨i, hi, hiw⟩ := hp
  have : (⟨w, hw⟩ : Fin X.T.n) = i := Fin.ext hiw.symm
  rw [this]
  exact List.mem_map_of_mem hi

/-- Two vertices of different partners that are equal lie off `f` (path-disjointness). -/
theorem off_of_eq12 (ctx : TriCtx c c1 c2 p1 p2) {w1 w2 : ℕ} (h1 : w1 < c1.T.n) (h2 : w2 < c2.T.n)
    (heq : c1.φ ⟨w1, h1⟩ = c2.φ ⟨w2, h2⟩) : c1.φ ⟨w1, h1⟩ ∉ H.ρ.faceVerts f := by
  intro hf
  have hp1 : w1 ∈ patPonf p1 := (ctx.h1.2.2.2.2 ⟨w1, h1⟩).2 hf
  have hp2 : w2 ∈ patPonf p2 := (ctx.h2.2.2.2.2 ⟨w2, h2⟩).2 (heq ▸ hf)
  have hv1 := pathVert_of ctx.h1.2.1 h1 (patDataOK_ponf ctx.ok1 hp1)
  have hv2 := pathVert_of ctx.h2.2.1 h2 (patDataOK_ponf ctx.ok2 hp2)
  rw [← heq] at hv2
  exact ctx.d12 _ hv1 hv2

/-- Partner vertices of different partners, not `unsure`, are distinct. -/
theorem ne12 (ctx : TriCtx c c1 c2 p1 p2) {w1 w2 : ℕ} (h1 : w1 < c1.T.n) (h2 : w2 < c2.T.n)
    (hu : (survU (patPk p1) (patPk p2) && (!((patPonf p1).contains w1) && !((patPonf p2).contains w2))) = false) :
    c1.φ ⟨w1, h1⟩ ≠ c2.φ ⟨w2, h2⟩ := by
  intro heq
  have hoff := off_of_eq12 ctx h1 h2 heq
  rcases hs : survU (patPk p1) (patPk p2) with _ | _
  · exact hoff (ctx.r3 hs _ _ heq)
  · rw [hs, Bool.true_and, Bool.and_eq_false_iff] at hu
    rcases hu with hu | hu
    · rw [Bool.not_eq_false', List.contains_iff_mem] at hu
      exact hoff ((ctx.h1.2.2.2.2 ⟨w1, h1⟩).1 hu)
    · rw [Bool.not_eq_false', List.contains_iff_mem] at hu
      exact hoff (heq ▸ (ctx.h2.2.2.2.2 ⟨w2, h2⟩).1 hu)

/-- **Provably distinct canonical ids are distinct graph vertices.** -/
theorem dist_ok (ctx : TriCtx c c1 c2 p1 p2) {a b : VRef} (ha : CanonOK c c1 c2 p1 p2 a)
    (hb : CanonOK c c1 c2 p1 p2 b) (h : distC p1 p2 a b = true) : gv c c1 c2 a ≠ gv c c1 c2 b := by
  unfold distC at h
  rw [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨hne, hu⟩ := h
  obtain ⟨s, x⟩ := a
  obtain ⟨s', y⟩ := b
  simp only [CanonOK] at ha hb
  rcases ha with ⟨rfl, hx⟩ | ⟨rfl, hx, hcx⟩ | ⟨rfl, hx, hcx⟩ <;>
    rcases hb with ⟨rfl, hy⟩ | ⟨rfl, hy, hcy⟩ | ⟨rfl, hy, hcy⟩
  · rw [gv0 hx, gv0 hy]
    intro he
    exact hne (by rw [show x = y from congrArg Fin.val (c.inj he)])
  · rw [gv0 hx, gv1 hy]
    intro he
    exact cidOf_none hcy x ((ctx.h1.2.2.1 ⟨x, hx⟩ ⟨y, hy⟩).2 he)
  · rw [gv0 hx, gv2 hy]
    intro he
    exact cidOf_none hcy x ((ctx.h2.2.2.1 ⟨x, hx⟩ ⟨y, hy⟩).2 he)
  · rw [gv1 hx, gv0 hy]
    intro he
    exact cidOf_none hcx y ((ctx.h1.2.2.1 ⟨y, hy⟩ ⟨x, hx⟩).2 he.symm)
  · rw [gv1 hx, gv1 hy]
    intro he
    exact hne (by rw [show x = y from congrArg Fin.val (c1.inj he)])
  · rw [gv1 hx, gv2 hy]
    apply ne12 ctx hx hy
    simpa [unsure] using hu
  · rw [gv2 hx, gv0 hy]
    intro he
    exact cidOf_none hcx y ((ctx.h2.2.2.1 ⟨y, hy⟩ ⟨x, hx⟩).2 he.symm)
  · rw [gv2 hx, gv1 hy]
    intro he
    apply ne12 ctx hy hx (by simpa [unsure, Bool.and_comm] using hu)
    exact he.symm
  · rw [gv2 hx, gv2 hy]
    intro he
    exact hne (by rw [show x = y from congrArg Fin.val (c2.inj he)])

theorem canon_dist (ctx : TriCtx c c1 c2 p1 p2) {r r' : VRef} (hr : validR p1 p2 r = true)
    (hr' : validR p1 p2 r' = true) (h : distC p1 p2 (canon p1 p2 r) (canon p1 p2 r') = true) :
    gv c c1 c2 r ≠ gv c c1 c2 r' := by
  rw [← (canon_spec ctx r hr).2, ← (canon_spec ctx r' hr').2]
  exact dist_ok ctx (canon_spec ctx r hr).1 (canon_spec ctx r' hr').1 h

/-! ### Faces and edges -/

/-- The dart of the face `m` of side `s` (a junk dart out of range). -/
noncomputable def dartN (X : Cluster H f) (m : ℕ) : G.Dart := if h : m < X.T.faces.length then X.dart ⟨m, h⟩ else X.d₀

/-- The graph face of the face `m` of side `s`. -/
noncomputable def faceN (X : Cluster H f) (m : ℕ) : H.ρ.Face := H.ρ.face (dartN X m)

theorem faceN_len (X : Cluster H f) {m : ℕ} (hm : m < X.T.faces.length) :
    H.ρ.faceLen (faceN X m) = (X.T.faces.get ⟨m, hm⟩).length := by
  unfold faceN dartN
  rw [dif_pos hm]
  exact X.dart_len ⟨m, hm⟩

/-- The `t`-th vertex of the face `m` of side `s` is the graph vertex of the reference. -/
theorem gv_face (ctx : TriCtx c c1 c2 p1 p2) (s m t : ℕ) (hm : m < (clOf c c1 c2 s).T.faces.length)
    (ht : t < ((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).length) :
    (faceOf p1 p2 s m).getD t 0 = (((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).get ⟨t, ht⟩).val ∧
      gv c c1 c2 (s, (faceOf p1 p2 s m).getD t 0) = H.ρ.fvert (dartN (clOf c c1 c2 s) m) t := by
  have hF : faceOf p1 p2 s m = ((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).map Fin.val := by
    rw [faceOf_eq ctx, getD_of_lt hm]
    try rfl
  have hx : (faceOf p1 p2 s m).getD t 0 = (((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).get ⟨t, ht⟩).val := by
    rw [hF, getD_of_lt (by rw [List.length_map]; exact ht), List.getElem_map]
    try rfl
  refine ⟨hx, ?_⟩
  rw [hx]
  show phiN (clOf c c1 c2 s) _ = _
  rw [phiN_of (Fin.isLt _)]
  unfold dartN
  rw [dif_pos hm]
  exact ((clOf c c1 c2 s).dart_vert ⟨m, hm⟩ ⟨t, ht⟩).symm

/-- The face vertices are periodic. -/
theorem fvert_mod (d : G.Dart) (j : ℕ) :
    H.ρ.fvert d (j % H.ρ.faceLen (H.ρ.face d)) = H.ρ.fvert d j := by
  show (H.ρ.fdart d (j % H.ρ.faceLen (H.ρ.face d))).fst = (H.ρ.fdart d j).fst
  rw [fdart_mod_face H d j]

/-- The face of the dart of side `s` has the face's length. -/
theorem dartN_len (X : Cluster H f) {m : ℕ} (hm : m < X.T.faces.length) :
    H.ρ.faceLen (H.ρ.face (dartN X m)) = (X.T.faces.get ⟨m, hm⟩).length := faceN_len X hm

/-- **The edge `t` of the face `m` of side `s`**: its two ends as graph vertices of references. -/
theorem edge_ends (ctx : TriCtx c c1 c2 p1 p2) (s m t : ℕ) (hs : s ≤ 2)
    (hm : m < (clOf c c1 c2 s).T.faces.length) (ht : t < ((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).length) :
    validR p1 p2 (s, (faceOf p1 p2 s m).getD t 0) = true ∧
      validR p1 p2 (s, (faceOf p1 p2 s m).getD ((t + 1) % (faceOf p1 p2 s m).length) 0) = true ∧
      gv c c1 c2 (s, (faceOf p1 p2 s m).getD t 0) = H.ρ.fvert (dartN (clOf c c1 c2 s) m) t ∧
      gv c c1 c2 (s, (faceOf p1 p2 s m).getD ((t + 1) % (faceOf p1 p2 s m).length) 0) =
        H.ρ.fvert (dartN (clOf c c1 c2 s) m) (t + 1) := by
  have hL : (faceOf p1 p2 s m).length = ((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).length := by
    rw [faceOf_eq ctx, getD_of_lt hm, List.length_map]
    try rfl
  have ht' : (t + 1) % (faceOf p1 p2 s m).length < ((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).length := by
    rw [hL]
    exact Nat.mod_lt _ (by omega)
  obtain ⟨hx0, hg0⟩ := gv_face ctx s m t hm ht
  obtain ⟨hx1, hg1⟩ := gv_face ctx s m _ hm ht'
  have hv : ∀ u : ℕ, u < (clOf c c1 c2 s).T.n → validR p1 p2 (s, u) = true := by
    intro u hu
    unfold validR
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, tyOf_n ctx]
    exact ⟨hs, hu⟩
  refine ⟨hv _ (by rw [hx0]; exact Fin.isLt _), hv _ (by rw [hx1]; exact Fin.isLt _), hg0, ?_⟩
  rw [hg1, hL, ← dartN_len _ hm, fvert_mod]

theorem adj_fvert (d : G.Dart) (t : ℕ) : G.Adj (H.ρ.fvert d t) (H.ρ.fvert d (t + 1)) := by
  have h := (H.ρ.fdart d t).adj
  rw [H.ρ.snd_fdart] at h
  exact h

/-- Membership in the canonical edges. -/
theorem mem_edgesOf {e : VRef × VRef} {A : ℕ × ℕ} (h : e ∈ edgesOf p1 p2 A) :
    ∃ t < (faceOf p1 p2 A.1 A.2).length,
      e = (canon p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD t 0),
        canon p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD ((t + 1) % (faceOf p1 p2 A.1 A.2).length) 0)) := by
  unfold edgesOf at h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  exact ⟨t, List.mem_range.1 ht, rfl⟩

theorem edgesOf_mem {A : ℕ × ℕ} {t : ℕ} (ht : t < (faceOf p1 p2 A.1 A.2).length) :
    (canon p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD t 0),
      canon p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD ((t + 1) % (faceOf p1 p2 A.1 A.2).length) 0)) ∈
      edgesOf p1 p2 A := by
  unfold edgesOf
  exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩

/-- The face index is in range from the length of the face list. -/
theorem m_lt (ctx : TriCtx c c1 c2 p1 p2) {s m : ℕ} (h : m < (tyOf p1 p2 s).faces.length) :
    m < (clOf c c1 c2 s).T.faces.length := by
  rw [← faces_len ctx]
  exact h

theorem t_lt (ctx : TriCtx c c1 c2 p1 p2) {s m t : ℕ} (hm : m < (clOf c c1 c2 s).T.faces.length)
    (h : t < (faceOf p1 p2 s m).length) : t < ((clOf c c1 c2 s).T.faces.get ⟨m, hm⟩).length := by
  rw [faceOf_eq ctx, getD_of_lt hm, List.length_map] at h
  exact h

/-- **A type edge joins the two graph vertices** (`adjB`). -/
theorem adj_sound (ctx : TriCtx c c1 c2 p1 p2) {u x : VRef} (hu : validR p1 p2 u = true)
    (hx : validR p1 p2 x = true) (h : adjB p1 p2 u x = true) : G.Adj (gv c c1 c2 u) (gv c c1 c2 x) := by
  unfold adjB at h
  obtain ⟨s, hs, h⟩ := List.any_eq_true.1 h
  obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  rw [List.mem_range] at hs hm
  obtain ⟨t, ht, rfl⟩ := mem_edgesOf he
  have hm' := m_lt ctx hm
  have ht' := t_lt ctx hm' ht
  obtain ⟨hv0, hv1, hg0, hg1⟩ := edge_ends ctx s m t (by omega) hm' ht'
  have hadj := adj_fvert (H := H) (dartN (clOf c c1 c2 s) m) t
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← canon_eq ctx hv0 hu h1, ← canon_eq ctx hv1 hx h2, hg0, hg1]
    exact hadj
  · rw [← canon_eq ctx hv1 hu h1, ← canon_eq ctx hv0 hx h2, hg0, hg1]
    exact hadj.symm

/-! ### Rule T3 -/

/-- Four distinct neighbours of one vertex contradict the cubic degree. -/
theorem four_nbrs_false (H : HK.HKData G) {u a b c d : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
    (hd : G.Adj u d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  have hnd : [a, b, c, d].Nodup := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have hsub : [a, b, c, d].toFinset ⊆ G.neighborFinset u := by
    intro x hx
    rw [List.mem_toFinset] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, SimpleGraph.card_neighborFinset_eq_degree, H.cubic.degree_eq] at h1
  simp at h1

theorem chkT3_sound (ctx : TriCtx c c1 c2 p1 p2) {u x1 x2 x3 x4 : VRef}
    (h : chkT3 p1 p2 u x1 x2 x3 x4 = true) : False := by
  unfold chkT3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hu, h1, h2, h3, h4, a1, a2, a3, a4, d12, d13, d14, d23, d24, d34⟩ := h
  exact four_nbrs_false H (adj_sound ctx hu h1 a1) (adj_sound ctx hu h2 a2) (adj_sound ctx hu h3 a3)
    (adj_sound ctx hu h4 a4) (canon_dist ctx h1 h2 d12) (canon_dist ctx h1 h3 d13) (canon_dist ctx h1 h4 d14)
    (canon_dist ctx h2 h3 d23) (canon_dist ctx h2 h4 d24) (canon_dist ctx h3 h4 d34)

/-! ### Rule A -/

theorem chkA_sound (ctx : TriCtx c c1 c2 p1 p2) {v w1 w2 : ℕ} (h : chkA p1 p2 v w1 w2 = true) : False := by
  unfold chkA at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨hs, hm1, hm2, hc, hv, hw1, hw2⟩ := h
  rw [tyOf_n ctx] at hv hw1 hw2
  have e1 : c.φ ⟨v, hv⟩ = c1.φ ⟨w1, hw1⟩ := (ctx.h1.2.2.1 ⟨v, hv⟩ ⟨w1, hw1⟩).1 hm1
  have e2 : c.φ ⟨v, hv⟩ = c2.φ ⟨w2, hw2⟩ := (ctx.h2.2.2.1 ⟨v, hv⟩ ⟨w2, hw2⟩).1 hm2
  have hoff : c.φ ⟨v, hv⟩ ∉ H.ρ.faceVerts f := by
    intro hf
    have hmem : v ∈ patConf p1 := (ctx.h1.2.2.2.1 ⟨v, hv⟩).2 hf
    have h' := List.contains_iff_mem.2 hmem
    rw [hc] at h'
    exact Bool.false_ne_true h'
  have := ctx.r3 hs _ _ (e1.symm.trans e2)
  rw [← e1] at this
  exact hoff this

/-! ### Rule tree4 -/

/-- Valid face references give in-range face indices. -/
theorem validF_lt (ctx : TriCtx c c1 c2 p1 p2) {A : ℕ × ℕ} (h : validF p1 p2 A = true) :
    A.1 ≤ 2 ∧ A.2 < (clOf c c1 c2 A.1).T.faces.length := by
  unfold validF at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact ⟨h.1, m_lt ctx h.2⟩

/-- The graph face of a face reference. -/
noncomputable def gface (c c1 c2 : Cluster H f) (A : ℕ × ℕ) : H.ρ.Face := faceN (clOf c c1 c2 A.1) A.2

theorem gface_len (ctx : TriCtx c c1 c2 p1 p2) {A : ℕ × ℕ} (h : validF p1 p2 A = true) :
    H.ρ.faceLen (gface c c1 c2 A) = (faceOf p1 p2 A.1 A.2).length := by
  obtain ⟨-, hm⟩ := validF_lt ctx h
  unfold gface
  rw [faceN_len _ hm, faceOf_eq ctx, getD_of_lt hm, List.length_map]
  try rfl

/-- The edge of the dart `t` of a face reference, from its canonical ends. -/
theorem dart_edge (ctx : TriCtx c c1 c2 p1 p2) {A : ℕ × ℕ} (hA : validF p1 p2 A = true) {t : ℕ}
    (ht : t < (faceOf p1 p2 A.1 A.2).length) :
    validR p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD t 0) = true ∧
      validR p1 p2 (A.1, (faceOf p1 p2 A.1 A.2).getD ((t + 1) % (faceOf p1 p2 A.1 A.2).length) 0) = true ∧
      (H.ρ.fdart (dartN (clOf c c1 c2 A.1) A.2) t).edge =
        s(gv c c1 c2 (A.1, (faceOf p1 p2 A.1 A.2).getD t 0),
          gv c c1 c2 (A.1, (faceOf p1 p2 A.1 A.2).getD ((t + 1) % (faceOf p1 p2 A.1 A.2).length) 0)) := by
  obtain ⟨hs, hm⟩ := validF_lt ctx hA
  obtain ⟨hv0, hv1, hg0, hg1⟩ := edge_ends ctx A.1 A.2 t hs hm (t_lt ctx hm ht)
  refine ⟨hv0, hv1, ?_⟩
  rw [hg0, hg1]
  show s((H.ρ.fdart _ t).fst, (H.ρ.fdart _ t).snd) = _
  rw [H.ρ.snd_fdart]
  rfl

/-- **A common canonical edge gives adjacent faces.** -/
theorem share_sound (ctx : TriCtx c c1 c2 p1 p2) {A B : ℕ × ℕ} (hA : validF p1 p2 A = true)
    (hB : validF p1 p2 B = true) (h : shareB p1 p2 A B = true) : H.FaceAdj (gface c c1 c2 A) (gface c c1 c2 B) := by
  unfold shareB at h
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  obtain ⟨e', he', h⟩ := List.any_eq_true.1 h
  obtain ⟨t, ht, rfl⟩ := mem_edgesOf he
  obtain ⟨t', ht', rfl⟩ := mem_edgesOf he'
  obtain ⟨a0, a1, ea⟩ := dart_edge ctx hA ht
  obtain ⟨b0, b1, eb⟩ := dart_edge ctx hB ht'
  have hmemA : (H.ρ.fdart (dartN (clOf c c1 c2 A.1) A.2) t).edge ∈ H.ρ.faceEdges (gface c c1 c2 A) :=
    (H.ρ.mem_faceEdges_iff_exists _ _).2 ⟨t, by rw [← gface_len ctx hA] at ht; exact ht, rfl⟩
  have hmemB : (H.ρ.fdart (dartN (clOf c c1 c2 B.1) B.2) t').edge ∈ H.ρ.faceEdges (gface c c1 c2 B) :=
    (H.ρ.mem_faceEdges_iff_exists _ _).2 ⟨t', by rw [← gface_len ctx hB] at ht'; exact ht', rfl⟩
  refine ⟨_, hmemA, ?_⟩
  rw [ea]
  rw [eb] at hmemB
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [canon_eq ctx a0 b0 h1, canon_eq ctx a1 b1 h2]
    exact hmemB
  · rw [canon_eq ctx a0 b1 h1, canon_eq ctx a1 b0 h2, Sym2.eq_swap]
    exact hmemB

/-- **No provably common edge: the faces are not adjacent.** -/
theorem noShare_sound (ctx : TriCtx c c1 c2 p1 p2) {A B : ℕ × ℕ} (hA : validF p1 p2 A = true)
    (hB : validF p1 p2 B = true) (h : noShareB p1 p2 A B = true) :
    ¬ H.FaceAdj (gface c c1 c2 A) (gface c c1 c2 B) := by
  rintro ⟨e, heA, heB⟩
  obtain ⟨t, ht, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists _ e).1 heA
  obtain ⟨t', ht', he⟩ := (H.ρ.mem_faceEdges_iff_exists _ _).1 heB
  have htA : t < (faceOf p1 p2 A.1 A.2).length := by
    have := gface_len ctx hA
    unfold gface faceN at this
    rw [this] at ht
    exact ht
  have htB : t' < (faceOf p1 p2 B.1 B.2).length := by
    have := gface_len ctx hB
    unfold gface faceN at this
    rw [this] at ht'
    exact ht'
  obtain ⟨a0, a1, ea⟩ := dart_edge ctx hA htA
  obtain ⟨b0, b1, eb⟩ := dart_edge ctx hB htB
  unfold noShareB at h
  have hc := List.all_eq_true.1 (List.all_eq_true.1 h _ (edgesOf_mem htA)) _ (edgesOf_mem htB)
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have heq := he.trans ea
  rw [eb, Sym2.eq_iff] at heq
  rcases heq with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · rcases hc1 with hd | hd
    · exact canon_dist ctx a0 b0 hd q1.symm
    · exact canon_dist ctx a1 b1 hd q2.symm
  · rcases hc2 with hd | hd
    · exact canon_dist ctx a0 b1 hd q2.symm
    · exact canon_dist ctx a1 b0 hd q1.symm

/-- **Provably different faces are different graph faces.** -/
theorem fdist_sound (ctx : TriCtx c c1 c2 p1 p2) {A B : ℕ × ℕ} (hA : validF p1 p2 A = true)
    (hB : validF p1 p2 B = true) (h : fdistB p1 p2 A B = true) : gface c c1 c2 A ≠ gface c c1 c2 B := by
  intro hAB
  unfold fdistB at h
  rw [Bool.or_eq_true, bne_iff_ne] at h
  rcases h with hlen | h
  · apply hlen
    rw [← gface_len ctx hA, ← gface_len ctx hB, hAB]
  · obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    obtain ⟨t, htlt, rfl⟩ := List.getElem_of_mem hx
    have hxd : (faceOf p1 p2 A.1 A.2)[t] = (faceOf p1 p2 A.1 A.2).getD t 0 := (getD_of_lt htlt).symm
    obtain ⟨a0, -, ea⟩ := dart_edge ctx hA htlt
    have hmem : gv c c1 c2 (A.1, (faceOf p1 p2 A.1 A.2).getD t 0) ∈ H.ρ.faceVerts (gface c c1 c2 B) := by
      rw [← hAB]
      have h1 : (H.ρ.fdart (dartN (clOf c c1 c2 A.1) A.2) t).fst ∈ H.ρ.faceVerts (gface c c1 c2 A) := by
        have := H.ρ.fst_mem_faceVerts (H.ρ.fdart (dartN (clOf c c1 c2 A.1) A.2) t)
        rw [H.ρ.face_fdart] at this
        exact this
      have h2 : (H.ρ.fdart (dartN (clOf c c1 c2 A.1) A.2) t).fst = gv c c1 c2 (A.1, (faceOf p1 p2 A.1 A.2).getD t 0) := by
        obtain ⟨hs, hm⟩ := validF_lt ctx hA
        exact (edge_ends ctx A.1 A.2 t hs hm (t_lt ctx hm htlt)).2.2.1.symm
      rw [← h2]
      exact h1
    obtain ⟨t', ht', hv⟩ := (H.ρ.mem_faceVerts_iff_exists _ _).1 hmem
    have htB : t' < (faceOf p1 p2 B.1 B.2).length := by
      have := gface_len ctx hB
      unfold gface faceN at this
      rw [this] at ht'
      exact ht'
    obtain ⟨b0, -, -⟩ := dart_edge ctx hB htB
    have hgv : H.ρ.fvert (dartN (clOf c c1 c2 B.1) B.2) t' = gv c c1 c2 (B.1, (faceOf p1 p2 B.1 B.2).getD t' 0) := by
      obtain ⟨hs, hm⟩ := validF_lt ctx hB
      exact (edge_ends ctx B.1 B.2 t' hs hm (t_lt ctx hm htB)).2.2.1.symm
    have hy := List.all_eq_true.1 h ((faceOf p1 p2 B.1 B.2).getD t' 0)
      (by rw [getD_of_lt htB]; exact List.getElem_mem htB)
    rw [hxd] at hy
    exact canon_dist ctx a0 b0 hy (by rw [← hgv]; exact hv.symm)

/-- Four faces as a sequence. -/
def faces4 {α : Type*} (a b c d : α) (i : ℕ) : α := if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem chkTr_sound (ctx : TriCtx c c1 c2 p1 p2) {A0 A1 A2 A3 : ℕ × ℕ} {q2 q3 : ℕ}
    (h : chkTr p1 p2 A0 A1 A2 A3 q2 q3 = true) : False := by
  unfold chkTr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨v0, v1, v2, v3, hsum, s10, hq2, s2, n2, hq3, s3, n3a, n3b, f01, f02, f03, f12, f13, f23⟩ := h
  set F := faces4 (gface c c1 c2 A0) (gface c c1 c2 A1) (gface c c1 c2 A2) (gface c c1 c2 A3) with hF
  have hinj : ∀ i ≤ 3, ∀ j ≤ 3, F i = F j → i = j := by
    intro i hi j hj hij
    interval_cases i <;> interval_cases j <;> simp only [hF, faces4] at hij <;>
      first
      | rfl
      | exact absurd hij (fdist_sound ctx v0 v1 f01)
      | exact absurd hij.symm (fdist_sound ctx v0 v1 f01)
      | exact absurd hij (fdist_sound ctx v0 v2 f02)
      | exact absurd hij.symm (fdist_sound ctx v0 v2 f02)
      | exact absurd hij (fdist_sound ctx v0 v3 f03)
      | exact absurd hij.symm (fdist_sound ctx v0 v3 f03)
      | exact absurd hij (fdist_sound ctx v1 v2 f12)
      | exact absurd hij.symm (fdist_sound ctx v1 v2 f12)
      | exact absurd hij (fdist_sound ctx v1 v3 f13)
      | exact absurd hij.symm (fdist_sound ctx v1 v3 f13)
      | exact absurd hij (fdist_sound ctx v2 v3 f23)
      | exact absurd hij.symm (fdist_sound ctx v2 v3 f23)
  have vsel2 : ∀ q, validF p1 p2 (sel2 A0 A1 q) = true := fun q => by unfold sel2; split_ifs <;> assumption
  have vsel3 : ∀ q, validF p1 p2 (sel3 A0 A1 A2 q) = true := fun q => by unfold sel3; split_ifs <;> assumption
  have vo3a : ∀ q, validF p1 p2 (oth3a A0 A1 q) = true := fun q => by unfold oth3a; split_ifs <;> assumption
  have vo3b : ∀ q, validF p1 p2 (oth3b A1 A2 q) = true := fun q => by unfold oth3b; split_ifs <;> assumption
  have a10 := share_sound ctx v1 v0 s10
  have a2 := share_sound ctx v2 (vsel2 q2) s2
  have na2 := noShare_sound ctx v2 (vsel2 (1 - q2)) n2
  have a3 := share_sound ctx v3 (vsel3 q3) s3
  have na3a := noShare_sound ctx v3 (vo3a q3) n3a
  have na3b := noShare_sound ctx v3 (vo3b q3) n3b
  have F0 : F 0 = gface c c1 c2 A0 := rfl
  have F1 : F 1 = gface c c1 c2 A1 := rfl
  have F2 : F 2 = gface c c1 c2 A2 := rfl
  have F3 : F 3 = gface c c1 c2 A3 := rfl
  have htree : ∀ i, 1 ≤ i → i ≤ 3 → ∃! j, j < i ∧ H.FaceAdj (F i) (F j) := by
    intro i hi1 hi3
    interval_cases i
    · refine ⟨0, ⟨by omega, by rw [F1, F0]; exact a10⟩, fun j hj => ?_⟩
      have := hj.1
      omega
    · interval_cases q2
      · have p20 : H.FaceAdj (gface c c1 c2 A2) (gface c c1 c2 A0) := a2
        have n21 : ¬ H.FaceAdj (gface c c1 c2 A2) (gface c c1 c2 A1) := na2
        refine ⟨0, ⟨by omega, by rw [F2, F0]; exact p20⟩, fun j hj => ?_⟩
        obtain ⟨hj2, hadj⟩ := hj
        interval_cases j
        · rfl
        · rw [F2, F1] at hadj
          exact absurd hadj n21
      · have p21 : H.FaceAdj (gface c c1 c2 A2) (gface c c1 c2 A1) := a2
        have n20 : ¬ H.FaceAdj (gface c c1 c2 A2) (gface c c1 c2 A0) := na2
        refine ⟨1, ⟨by omega, by rw [F2, F1]; exact p21⟩, fun j hj => ?_⟩
        obtain ⟨hj2, hadj⟩ := hj
        interval_cases j
        · rw [F2, F0] at hadj
          exact absurd hadj n20
        · rfl
    · interval_cases q3
      · have p30 : H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A0) := a3
        have n31 : ¬ H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A1) := na3a
        have n32 : ¬ H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A2) := na3b
        refine ⟨0, ⟨by omega, by rw [F3, F0]; exact p30⟩, fun j hj => ?_⟩
        obtain ⟨hj2, hadj⟩ := hj
        interval_cases j
        · rfl
        · rw [F3, F1] at hadj
          exact absurd hadj n31
        · rw [F3, F2] at hadj
          exact absurd hadj n32
      · have p31 : H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A1) := a3
        have n30 : ¬ H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A0) := na3a
        have n32 : ¬ H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A2) := na3b
        refine ⟨1, ⟨by omega, by rw [F3, F1]; exact p31⟩, fun j hj => ?_⟩
        obtain ⟨hj2, hadj⟩ := hj
        interval_cases j
        · rw [F3, F0] at hadj
          exact absurd hadj n30
        · rfl
        · rw [F3, F2] at hadj
          exact absurd hadj n32
      · have p32 : H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A2) := a3
        have n30 : ¬ H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A0) := na3a
        have n31 : ¬ H.FaceAdj (gface c c1 c2 A3) (gface c c1 c2 A1) := na3b
        refine ⟨2, ⟨by omega, by rw [F3, F2]; exact p32⟩, fun j hj => ?_⟩
        obtain ⟨hj2, hadj⟩ := hj
        interval_cases j
        · rw [F3, F0] at hadj
          exact absurd hadj n30
        · rw [F3, F1] at hadj
          exact absurd hadj n31
        · rfl
  have hne := H.item22_one 3 4 (by norm_num) (by norm_num) F hinj htree
  have l0 := gface_len ctx v0
  have l1 := gface_len ctx v1
  have l2 := gface_len ctx v2
  have l3 := gface_len ctx v3
  apply hne
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, F0, F1, F2, F3,
    l0, l1, l2, l3]
  omega

/-! ### A pattern pair -/

theorem wChk_sound (ctx : TriCtx c c1 c2 p1 p2) {w : TriW} (h : wChk p1 p2 w = true) : False := by
  cases w with
  | a v w1 w2 => exact chkA_sound ctx h
  | t3 u x1 x2 x3 x4 => exact chkT3_sound ctx h
  | tr A0 A1 A2 A3 q2 q3 => exact chkTr_sound ctx h

/-- **A pattern pair that passes `pairChk` cannot occur.** -/
theorem pairChk_sound (ctx : TriCtx c c1 c2 p1 p2) {w : TriW} (h : pairChk p1 p2 w = true) : False := by
  unfold pairChk at h
  split_ifs at h with hs
  · exact wChk_sound ctx h
  · rw [bne_iff_ne] at h
    apply h
    have e1 := congrArg facesN ctx.h1.1
    have e2 := congrArg facesN ctx.h2.1
    rw [← e1, ← e2]

end Sound

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.canon_spec
#print axioms Erdos64.Planar.Top.BR10.canon_dist
#print axioms Erdos64.Planar.Top.BR10.adj_sound
#print axioms Erdos64.Planar.Top.BR10.chkT3_sound
#print axioms Erdos64.Planar.Top.BR10.chkA_sound
#print axioms Erdos64.Planar.Top.BR10.chkTr_sound
#print axioms Erdos64.Planar.Top.BR10.pairChk_sound
