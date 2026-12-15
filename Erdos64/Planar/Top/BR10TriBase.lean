/-
Erdős Problem 64 for cubic planar graphs: the triple exclusion, base part (patterns, attachments, rule A)
(agent BR10, 2026-12-07).
-/
module

public import Erdos64.Planar.Top.BR10FormBR3
public import Erdos64.Planar.HK.S4.RP27CSound

/-!
# Triple exclusion: attachment patterns and rule A

A partner `c'` that shares a vertex off `f` with a center `c` (a survivor pair) is described by RP27's class
completeness `R3PairAtCls` (`HK/S4/RP27CSound.lean`): the pair carries the labels of a class state `κ` (`LabMatch`).
From `c`'s side only a small **pattern** matters (`Pat`): the keys and mirror bits of `c` and `c'`, the common
vertices off `f` (`(v, w)` with `c.φ v = c'.φ w`), and the vertices on `f` of both sides.

* `patOf k1 k2 n e s`: the pattern of the class entry `e = (o, a, κ)` of the sorted pair `(k1, k2)` at `n`, seen from
  side `s` (`1`: the first cluster is the center, `2`: the second).
* `Attach c c' p`: the facts that the pattern states (types, `c.φ v = c'.φ w ↔ (v, w) ∈ ids`, on `f` iff listed).
* `attach_of_labMatch1/2`: `LabMatch` gives `Attach` (with the data check `noCommonF`).
* `attach_of_ov1/2`: a common vertex off `f` of a survivor pair gives a class entry and its `Attach`.
* `ruleA_false`: a center vertex off `f` shared with two partners whose keys form a non-survivor pair contradicts
  R3 (`surv_of_ov`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Patterns -/

/-- An attachment pattern: center key, center mirror, partner key, partner mirror, the common vertices off `f`
`(center vertex, partner vertex)`, the vertices on `f` of the center, the vertices on `f` of the partner. -/
abbrev Pat := ℕ × Bool × ℕ × Bool × List (ℕ × ℕ) × List ℕ × List ℕ

def patK (p : Pat) : ℕ := p.1
def patMc (p : Pat) : Bool := p.2.1
def patPk (p : Pat) : ℕ := p.2.2.1
def patPm (p : Pat) : Bool := p.2.2.2.1
def patIds (p : Pat) : List (ℕ × ℕ) := p.2.2.2.2.1
def patConf (p : Pat) : List ℕ := p.2.2.2.2.2.1
def patPonf (p : Pat) : List ℕ := p.2.2.2.2.2.2

/-- `true` iff the label is at least `n` (a vertex off `f`). -/
def labGe (n : ℕ) : Option ℕ → Bool
  | some l => decide (n ≤ l)
  | none => false

/-- `true` iff the label is below `n` (a vertex on `f`). -/
def labLt (n : ℕ) : Option ℕ → Bool
  | some l => decide (l < n)
  | none => false

/-- The common vertices off `f` of side `s` (first coordinate) and side `t` of a class state. -/
def idsOf (n n1 n2 s t : ℕ) (κ : State) : List (ℕ × ℕ) :=
  (List.range n1).flatMap fun v =>
    ((List.range n2).filter fun w => labGe n (lkp κ (s, v)) && (lkp κ (s, v) == lkp κ (t, w))).map fun w => (v, w)

/-- The vertices on `f` of side `s`. -/
def onfOf (n m s : ℕ) (κ : State) : List ℕ :=
  (List.range m).filter fun v => labLt n (lkp κ (s, v))

/-- The pattern of the class entry `e = (o, a, κ)` of the sorted pair `(k1, k2)` at `n`, from side `s`. -/
def patOf (k1 k2 n : ℕ) (e : ℕ × ℕ × State) (s : ℕ) : Pat :=
  if s = 1 then
    (k1, decide (2 ≤ e.1), k2, decide (e.1 % 2 = 1),
      idsOf n (tdxKeyT k1 (decide (2 ≤ e.1))).n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n 1 2 e.2.2,
      onfOf n (tdxKeyT k1 (decide (2 ≤ e.1))).n 1 e.2.2, onfOf n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n 2 e.2.2)
  else
    (k2, decide (e.1 % 2 = 1), k1, decide (2 ≤ e.1),
      idsOf n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n (tdxKeyT k1 (decide (2 ≤ e.1))).n 2 1 e.2.2,
      onfOf n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n 2 e.2.2, onfOf n (tdxKeyT k1 (decide (2 ≤ e.1))).n 1 e.2.2)

/-- The data check of a class entry: no vertex of side 1 and vertex of side 2 carry one label below `n`. -/
def noCommonF (n n1 n2 : ℕ) (κ : State) : Bool :=
  (List.range n1).all fun v => (List.range n2).all fun w =>
    !(labLt n (lkp κ (1, v)) && (lkp κ (1, v) == lkp κ (2, w)))

theorem mem_idsOf {n n1 n2 s t v w : ℕ} {κ : State} :
    (v, w) ∈ idsOf n n1 n2 s t κ ↔
      v < n1 ∧ w < n2 ∧ labGe n (lkp κ (s, v)) = true ∧ lkp κ (s, v) = lkp κ (t, w) := by
  unfold idsOf
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨v', hv', w', ⟨hw', hge, heq⟩, rfl, rfl⟩
    exact ⟨hv', hw', hge, heq⟩
  · rintro ⟨hv, hw, hge, heq⟩
    exact ⟨v, hv, w, ⟨hw, hge, heq⟩, rfl, rfl⟩

theorem mem_onfOf {n m s v : ℕ} {κ : State} : v ∈ onfOf n m s κ ↔ v < m ∧ labLt n (lkp κ (s, v)) = true := by
  unfold onfOf
  simp only [List.mem_filter, List.mem_range]

theorem noCommonF_spec {n n1 n2 : ℕ} {κ : State} (h : noCommonF n n1 n2 κ = true) {v w : ℕ} (hv : v < n1)
    (hw : w < n2) (hl : labLt n (lkp κ (1, v)) = true) : lkp κ (1, v) ≠ lkp κ (2, w) := by
  unfold noCommonF at h
  have h1 := List.all_eq_true.1 h v (List.mem_range.2 hv)
  have h2 := List.all_eq_true.1 h1 w (List.mem_range.2 hw)
  intro heq
  have h3 : (!(labLt n (lkp κ (1, v)) && (lkp κ (1, v) == lkp κ (2, w)))) = true := h2
  rw [hl, heq] at h3
  simp at h3

theorem labGe_of {n l : ℕ} (h : n ≤ l) : labGe n (some l) = true := by
  simp [labGe, h]

theorem labLt_of {n l : ℕ} (h : l < n) : labLt n (some l) = true := by
  simp [labLt, h]

theorem labGe_iff {n l : ℕ} : labGe n (some l) = true ↔ n ≤ l := by
  simp [labGe]

theorem labLt_iff {n l : ℕ} : labLt n (some l) = true ↔ l < n := by
  simp [labLt]

/-! ### Attachments -/

/-- **The facts of a pattern** for a center `c` and a partner `c'`. -/
def Attach {H : HK.HKData G} {f : H.ρ.Face} (c c' : Cluster H f) (p : Pat) : Prop :=
  c.T = tdxKeyT (patK p) (patMc p) ∧ c'.T = tdxKeyT (patPk p) (patPm p) ∧
    (∀ (v : Fin c.T.n) (w : Fin c'.T.n), (v.val, w.val) ∈ patIds p ↔ c.φ v = c'.φ w) ∧
    (∀ v : Fin c.T.n, v.val ∈ patConf p ↔ c.φ v ∈ H.ρ.faceVerts f) ∧
    (∀ w : Fin c'.T.n, w.val ∈ patPonf p ↔ c'.φ w ∈ H.ρ.faceVerts f)

/-- A vertex `fvert d₀ ℓ` lies on the face of `d₀`. -/
theorem fvert_mem_face {H : HK.HKData G} (d₀ : G.Dart) (ℓ : ℕ) :
    H.ρ.fvert d₀ ℓ ∈ H.ρ.faceVerts (H.ρ.face d₀) := by
  have h := H.ρ.fst_mem_faceVerts (H.ρ.fdart d₀ ℓ)
  rw [H.ρ.face_fdart] at h
  exact h

/-- On or off `f` from a label (side `s` of a `LabMatch`). -/
theorem onf_iff_label {H : HK.HKData G} {f : H.ρ.Face} (d₁ : G.Dart) (hd₁ : H.ρ.face d₁ = f) (x : V) (n : ℕ)
    (lab : Option ℕ) (h : ∃ ℓ, lab = some ℓ ∧ (ℓ < n → x = H.ρ.fvert d₁ ℓ) ∧ (n ≤ ℓ → x ∉ H.ρ.faceVerts f)) :
    labLt n lab = true ↔ x ∈ H.ρ.faceVerts f := by
  obtain ⟨ℓ, hl, hon, hoff⟩ := h
  subst hl
  rw [labLt_iff]
  constructor
  · intro hlt
    rw [hon hlt, ← hd₁]
    exact fvert_mem_face d₁ ℓ
  · intro hx
    by_contra hge
    exact hoff (by omega) hx

/-- **`LabMatch` gives the attachment of side 2 on side 1** (the first cluster is the center). -/
theorem attach_of_labMatch1 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (k1 k2 n o a : ℕ)
    (κ : State) (hT1 : c1.T = tdxT1 k1 o) (hT2 : c2.T = tdxT2 k2 o) (hL : LabMatch c1 c2 n κ)
    (hF : noCommonF n (tdxKeyT k1 (decide (2 ≤ o))).n (tdxKeyT k2 (decide (o % 2 = 1))).n κ = true) :
    Attach c1 c2 (patOf k1 k2 n (o, a, κ) 1) := by
  obtain ⟨hL1, hL2, hL3⟩ := hL
  have e1 : c1.T = tdxKeyT k1 (decide (2 ≤ o)) := hT1
  have e2 : c2.T = tdxKeyT k2 (decide (o % 2 = 1)) := hT2
  have hn1 : c1.T.n = (tdxKeyT k1 (decide (2 ≤ o))).n := by rw [e1]
  have hn2 : c2.T.n = (tdxKeyT k2 (decide (o % 2 = 1))).n := by rw [e2]
  refine ⟨e1, e2, fun v w => ?_, fun v => ?_, fun w => ?_⟩
  · show (v.val, w.val) ∈ idsOf n (tdxKeyT k1 (decide (2 ≤ o))).n (tdxKeyT k2 (decide (o % 2 = 1))).n 1 2 κ ↔ _
    rw [mem_idsOf, hL3 v w]
    constructor
    · rintro ⟨-, -, -, heq⟩
      exact heq
    · intro heq
      obtain ⟨ℓ, hl, -, -⟩ := hL1 v
      refine ⟨v.isLt.trans_eq hn1, w.isLt.trans_eq hn2, ?_, heq⟩
      rw [hl]
      by_contra hge
      rw [labGe_iff] at hge
      exact noCommonF_spec hF (v.isLt.trans_eq hn1) (w.isLt.trans_eq hn2) (by rw [hl, labLt_iff]; omega) heq
  · show v.val ∈ onfOf n (tdxKeyT k1 (decide (2 ≤ o))).n 1 κ ↔ _
    rw [mem_onfOf, ← onf_iff_label c1.d₀ c1.face_d₀ (c1.φ v) n _ (hL1 v)]
    exact ⟨fun h => h.2, fun h => ⟨v.isLt.trans_eq hn1, h⟩⟩
  · show w.val ∈ onfOf n (tdxKeyT k2 (decide (o % 2 = 1))).n 2 κ ↔ _
    rw [mem_onfOf, ← onf_iff_label c1.d₀ c1.face_d₀ (c2.φ w) n _ (hL2 w)]
    exact ⟨fun h => h.2, fun h => ⟨w.isLt.trans_eq hn2, h⟩⟩

/-- **`LabMatch` gives the attachment of side 1 on side 2** (the second cluster is the center). -/
theorem attach_of_labMatch2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (k1 k2 n o a : ℕ)
    (κ : State) (hT1 : c1.T = tdxT1 k1 o) (hT2 : c2.T = tdxT2 k2 o) (hL : LabMatch c1 c2 n κ)
    (hF : noCommonF n (tdxKeyT k1 (decide (2 ≤ o))).n (tdxKeyT k2 (decide (o % 2 = 1))).n κ = true) :
    Attach c2 c1 (patOf k1 k2 n (o, a, κ) 2) := by
  obtain ⟨hL1, hL2, hL3⟩ := hL
  have e1 : c1.T = tdxKeyT k1 (decide (2 ≤ o)) := hT1
  have e2 : c2.T = tdxKeyT k2 (decide (o % 2 = 1)) := hT2
  have hn1 : c1.T.n = (tdxKeyT k1 (decide (2 ≤ o))).n := by rw [e1]
  have hn2 : c2.T.n = (tdxKeyT k2 (decide (o % 2 = 1))).n := by rw [e2]
  refine ⟨e2, e1, fun w v => ?_, fun w => ?_, fun v => ?_⟩
  · show (w.val, v.val) ∈ idsOf n (tdxKeyT k2 (decide (o % 2 = 1))).n (tdxKeyT k1 (decide (2 ≤ o))).n 2 1 κ ↔ _
    rw [mem_idsOf, eq_comm (a := c2.φ w), hL3 v w]
    constructor
    · rintro ⟨-, -, -, heq⟩
      exact heq.symm
    · intro heq
      obtain ⟨ℓ, hl, -, -⟩ := hL1 v
      refine ⟨w.isLt.trans_eq hn2, v.isLt.trans_eq hn1, ?_, heq.symm⟩
      rw [← heq, hl]
      by_contra hge
      rw [labGe_iff] at hge
      exact noCommonF_spec hF (v.isLt.trans_eq hn1) (w.isLt.trans_eq hn2) (by rw [hl, labLt_iff]; omega) heq
  · show w.val ∈ onfOf n (tdxKeyT k2 (decide (o % 2 = 1))).n 2 κ ↔ _
    rw [mem_onfOf, ← onf_iff_label c1.d₀ c1.face_d₀ (c2.φ w) n _ (hL2 w)]
    exact ⟨fun h => h.2, fun h => ⟨w.isLt.trans_eq hn2, h⟩⟩
  · show v.val ∈ onfOf n (tdxKeyT k1 (decide (2 ≤ o))).n 1 κ ↔ _
    rw [mem_onfOf, ← onf_iff_label c1.d₀ c1.face_d₀ (c1.φ v) n _ (hL1 v)]
    exact ⟨fun h => h.2, fun h => ⟨v.isLt.trans_eq hn1, h⟩⟩

/-! ### Class extraction -/

/-- **A survivor overlap, center first**: the center `c` and the partner `c'` of the sorted pair `(k1, k2)` share a
vertex off `f`; class completeness gives a class entry `e ∈ cl` and the attachment of `c'` on `c` from side 1. -/
theorem attach_of_ov1 {H : HK.HKData G} {d₀ : G.Dart} {n : ℕ} (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (k1 k2 : ℕ) (cl : List (ℕ × ℕ × State)) (hcl : R3PairAtCls H n k1 k2 cl)
    (hok : ∀ e ∈ cl, noCommonF n (tdxKeyT k1 (decide (2 ≤ e.1))).n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n e.2.2 = true)
    (c c' : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hc' : c' ∈ PiF H (H.ρ.face d₀))
    (hd : ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) (hd' : ∀ x ∈ c'.pathVerts, x ∉ c.pathVerts)
    (hk : keyOf c = k1) (hk' : keyOf c' = k2) (hov : OvOff c c') :
    ∃ e ∈ cl, Attach c c' (patOf k1 k2 n e 1) := by
  obtain ⟨o, a, ho, hT1, hT2, ha1, ha2, hfd⟩ := exists_place hn c c' hd hd'
  rw [hk] at hT1 ha1
  rw [hk'] at hT2 ha2
  rcases hcl (H.ρ.face d₀) c c' o a ho hT1 hT2 hn ha1 ha2 hfd hc hc' with hno | ⟨κ, hmem, hL⟩
  · obtain ⟨v, v', heq, hnot⟩ := hov
    exact absurd (hno v v' heq) hnot
  · exact ⟨(o, a, κ), hmem, attach_of_labMatch1 c c' k1 k2 n o a κ hT1 hT2 hL (hok _ hmem)⟩

/-- **A survivor overlap, center second** (the partner `c'` is the first cluster of the sorted pair). -/
theorem attach_of_ov2 {H : HK.HKData G} {d₀ : G.Dart} {n : ℕ} (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (k1 k2 : ℕ) (cl : List (ℕ × ℕ × State)) (hcl : R3PairAtCls H n k1 k2 cl)
    (hok : ∀ e ∈ cl, noCommonF n (tdxKeyT k1 (decide (2 ≤ e.1))).n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n e.2.2 = true)
    (c c' : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (hc' : c' ∈ PiF H (H.ρ.face d₀))
    (hd : ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) (hd' : ∀ x ∈ c'.pathVerts, x ∉ c.pathVerts)
    (hk' : keyOf c' = k1) (hk : keyOf c = k2) (hov : OvOff c c') :
    ∃ e ∈ cl, Attach c c' (patOf k1 k2 n e 2) := by
  obtain ⟨o, a, ho, hT1, hT2, ha1, ha2, hfd⟩ := exists_place hn c' c hd' hd
  rw [hk'] at hT1 ha1
  rw [hk] at hT2 ha2
  rcases hcl (H.ρ.face d₀) c' c o a ho hT1 hT2 hn ha1 ha2 hfd hc' hc with hno | ⟨κ, hmem, hL⟩
  · obtain ⟨v, v', heq, hnot⟩ := ovOff_symm hov
    exact absurd (hno v v' heq) hnot
  · exact ⟨(o, a, κ), hmem, attach_of_labMatch2 c' c k1 k2 n o a κ hT1 hT2 hL (hok _ hmem)⟩

/-! ### Rule A -/

/-- A `=P` key is between `1` and `36`. -/
theorem keyIsP_range : ∀ k < 37, keyIsP k = true → 1 ≤ k := by
  decide +kernel

theorem keyIsP_lt37 (k : ℕ) (h : keyIsP k = true) : k < 37 := by
  by_contra hk
  push_neg at hk
  have hf : keyIsP k = false := by
    unfold keyIsP
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [keyIsPList]; omega)]
    rfl
  rw [hf] at h
  exact absurd h (by decide)

/-- The key of a cluster of an attachment. -/
theorem keyOf_attach {H : HK.HKData G} {f : H.ρ.Face} {c c' : Cluster H f} {p : Pat} (h : Attach c c' p)
    (hP : keyIsP (patPk p) = true) : keyOf c' = patPk p :=
  keyOf_eq_of_T c' (keyIsP_range _ (keyIsP_lt37 _ hP) hP) (by have := keyIsP_lt37 _ hP; omega) h.2.1

/-- **Rule A**: a center vertex `v` off `f`, shared with both partners, whose keys form a non-survivor pair,
contradicts R3 (`surv_of_ov`). -/
theorem ruleA_false {H : HK.HKData G} {d₀ : G.Dart} {n : ℕ} (hR3 : R3PairsNSAt H n)
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n) (c c1 c2 : Cluster H (H.ρ.face d₀))
    (hc1 : c1 ∈ PiF H (H.ρ.face d₀)) (hc2 : c2 ∈ PiF H (H.ρ.face d₀))
    (hd12 : ∀ x ∈ c1.pathVerts, x ∉ c2.pathVerts) (hd21 : ∀ x ∈ c2.pathVerts, x ∉ c1.pathVerts)
    (p1 p2 : Pat) (h1 : Attach c c1 p1) (h2 : Attach c c2 p2)
    (hP1 : keyIsP (patPk p1) = true) (hP2 : keyIsP (patPk p2) = true)
    (hns : survU (patPk p1) (patPk p2) = false) (v w1 w2 : ℕ)
    (hv : v < (tdxKeyT (patK p1) (patMc p1)).n) (hw1 : w1 < (tdxKeyT (patPk p1) (patPm p1)).n)
    (hw2 : w2 < (tdxKeyT (patPk p2) (patPm p2)).n)
    (hi1 : (v, w1) ∈ patIds p1) (hi2 : (v, w2) ∈ patIds p2) (hoff : v ∉ patConf p1) : False := by
  have hvn : v < c.T.n := by rw [h1.1]; exact hv
  have hw1n : w1 < c1.T.n := by rw [h1.2.1]; exact hw1
  have hw2n : w2 < c2.T.n := by rw [h2.2.1]; exact hw2
  have e1 : c.φ ⟨v, hvn⟩ = c1.φ ⟨w1, hw1n⟩ := (h1.2.2.1 ⟨v, hvn⟩ ⟨w1, hw1n⟩).1 hi1
  have e2 : c.φ ⟨v, hvn⟩ = c2.φ ⟨w2, hw2n⟩ := (h2.2.2.1 ⟨v, hvn⟩ ⟨w2, hw2n⟩).1 hi2
  have hnot : c.φ ⟨v, hvn⟩ ∉ H.ρ.faceVerts (H.ρ.face d₀) := fun hx => hoff ((h1.2.2.2.1 ⟨v, hvn⟩).2 hx)
  have hov : OvOff c1 c2 := ⟨⟨w1, hw1n⟩, ⟨w2, hw2n⟩, e1.symm.trans e2, by rw [← e1]; exact hnot⟩
  have hk1 := keyOf_attach h1 hP1
  have hk2 := keyOf_attach h2 hP2
  have hs := surv_of_ov H n hR3 hn c1 c2 hc1 hc2 hd12 hd21 (by rw [hk1]; exact hP1) (by rw [hk2]; exact hP2) hov
  rw [hk1, hk2, hns] at hs
  exact Bool.false_ne_true hs

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.attach_of_labMatch1
#print axioms Erdos64.Planar.Top.BR10.attach_of_labMatch2
#print axioms Erdos64.Planar.Top.BR10.attach_of_ov1
#print axioms Erdos64.Planar.Top.BR10.attach_of_ov2
#print axioms Erdos64.Planar.Top.BR10.ruleA_false
