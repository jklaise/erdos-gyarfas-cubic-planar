/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 5 (agent R3P, 2026-12-10):
the realisation context of an arrangement, the label values `psiL`, the model darts `dfOf`, and the basic facts
(list helpers, slot facts, positioned faces).
-/
module

public import Erdos64.Planar.L9.LmModel

/-!
# Builder soundness, part 5: the realisation context

* List helpers: `posIn_spec`, `posIn_of_mem`, `mem_dedupL`, `getD_app4` (positions in `A ++ l ++ F ++ r.reverse`).
* `RCtx H D a`: the slot clusters of the arrangement `a` read from the dart `D` of the 17-face (model position 0):
  types, path starts, gap classes, tops off f (C4.5, named input upstream).
* `RCtx.psiL`: the vertex of a label; `RCtx.dfOf`: the dart of a model face.
* `psiL_labOf`: a type vertex label is the cluster image of the vertex.
* Slot facts from `slotOK`; positioned faces: the gap face `p` and the row faces are the faces across f-edges.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr startOf chainOf getW build gapClass)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### List helpers -/

theorem posIn_spec {α : Type} [DecidableEq α] :
    ∀ {l : List α} {v : α} {i : ℕ}, posIn l v = some i → ∃ h : i < l.length, l[i] = v
  | [], _, _, h => by simp [posIn] at h
  | x :: xs, v, i, h => by
    unfold posIn at h
    by_cases hx : x = v
    · rw [if_pos hx] at h
      cases h
      exact ⟨by simp, hx⟩
    · rw [if_neg hx] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hj', hjv⟩ := posIn_spec hj
      exact ⟨by simp; omega, by simpa using hjv⟩

theorem posIn_of_mem {α : Type} [DecidableEq α] : ∀ {l : List α} {v : α}, v ∈ l → ∃ i, posIn l v = some i
  | [], _, h => by simp at h
  | x :: xs, v, h => by
    unfold posIn
    by_cases hx : x = v
    · exact ⟨0, by rw [if_pos hx]⟩
    · rw [if_neg hx]
      rcases List.mem_cons.1 h with h1 | h1
      · exact absurd h1.symm hx
      · obtain ⟨i, hi⟩ := posIn_of_mem h1
        exact ⟨i + 1, by simp [hi]⟩

theorem posIn_none {α : Type} [DecidableEq α] {l : List α} {v : α} (h : posIn l v = none) : v ∉ l := by
  intro hv
  obtain ⟨i, hi⟩ := posIn_of_mem hv
  rw [h] at hi
  cases hi

theorem mem_dedupL {α : Type} [DecidableEq α] : ∀ {l : List α} {v : α}, v ∈ l → v ∈ dedupL l
  | [], _, h => by simp at h
  | x :: xs, v, h => by
    unfold dedupL
    by_cases hx : v = x
    · subst hx
      exact List.mem_cons_self
    · rcases List.mem_cons.1 h with h1 | h1
      · exact absurd h1 hx
      · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem_dedupL h1, by simpa using hx⟩)

theorem nodupB_nodup {α : Type} [DecidableEq α] : ∀ {l : List α}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold nodupB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.2 ⟨h.1, nodupB_nodup h.2⟩

theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {i : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The value of a label index: `lmIdx` finds the label. -/
theorem getD_lmIdx {names : List Lab} {x : Lab} (hx : x ∈ names) : names.getD (lmIdx names x) default = x := by
  obtain ⟨i, hi⟩ := posIn_of_mem hx
  obtain ⟨h, hv⟩ := posIn_spec hi
  unfold lmIdx
  rw [hi, Option.getD_some, getD_eq_getElem' _ _ h, hv]

theorem getD_eq_of_lt {α : Type} {l : List α} {i : ℕ} (d d' : α) (h : i < l.length) : l.getD i d = l.getD i d' := by
  rw [getD_eq_getElem' _ _ h, getD_eq_getElem' _ _ h]

/-- **Positions in `A ++ l ++ F ++ r.reverse`.** -/
theorem getD_app4 {α : Type} [Inhabited α] (A l F r : List α) (P : ℕ → α → Prop)
    (hA : ∀ k < A.length, P k (A.getD k default))
    (hl : ∀ j < l.length, P (A.length + j) (l.getD j default))
    (hF : ∀ j < F.length, P (A.length + l.length + j) (F.getD j default))
    (hr : ∀ j < r.length, P (A.length + l.length + F.length + r.length - 1 - j) (r.getD j default)) :
    ∀ k < (A ++ l ++ F ++ r.reverse).length, P k ((A ++ l ++ F ++ r.reverse).getD k default) := by
  intro k hk
  simp only [List.length_append, List.length_reverse] at hk
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : k < A.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left h1]
    have := hA k h1
    rwa [List.getD_eq_getElem?_getD] at this
  by_cases h2 : k < A.length + l.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega)]
    have := hl (k - A.length) (by omega)
    rw [List.getD_eq_getElem?_getD] at this
    rwa [show A.length + (k - A.length) = k by omega] at this
  by_cases h3 : k < A.length + l.length + F.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    have := hF (k - A.length - l.length) (by omega)
    rw [List.getD_eq_getElem?_getD] at this
    simp only [List.length_append]
    rwa [show A.length + l.length + (k - A.length - l.length) = k by omega,
      show k - A.length - l.length = k - (A.length + l.length) by omega] at this
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega)]
    have := hr (A.length + l.length + F.length + r.length - 1 - k) (by omega)
    rw [List.getD_eq_getElem?_getD] at this
    simp only [List.length_append]
    rwa [show A.length + l.length + F.length + r.length - 1 - (A.length + l.length + F.length + r.length - 1 - k)
        = k by omega,
      show A.length + l.length + F.length + r.length - 1 - k =
        r.length - 1 - (k - (A.length + l.length + F.length)) by omega] at this

/-! ### The realisation context -/

/-- **The realisation context** of the arrangement `a` from the dart `D` of the 17-face (model position 0). -/
structure RCtx (H : HK.HKData G) (D : G.Dart) (a : Arr) where
  f : H.ρ.Face
  hf : H.ρ.face D = f
  c : ℕ → Cluster H f
  hK : H.ρ.faceLen (H.ρ.face D) = 17
  hT : ∀ s < a.cls.length, (c s).T = slotT a s
  hd : ∀ s < a.cls.length, (c s).d₀ = H.ρ.fdart D (startOf a s)
  hgap : ∀ j < 17, isGapPos a j = true → gapClass (H.ρ.faceLen (H.ρ.nbr D j)) = getW a.word j
  htop : ∀ s < a.cls.length, ∀ m, m < (c s).T.faces.length → m ∉ (c s).T.rows → ∀ j,
    H.ρ.face (cdart (c s) m) ≠ H.ρ.nbr D j

namespace RCtx

variable {H : HK.HKData G} {D : G.Dart} {a : Arr}

/-- The vertex of a label. -/
noncomputable def psiL (X : RCtx H D a) : Lab → V
  | .f p => H.ρ.fvert D p
  | .c s v => phiN (X.c s) v
  | .g p k => H.ρ.fvert (H.ρ.fdart D p).symm (2 + ((leftSide a p).getD []).length + k)
  | .sp p => (H.ρ.spoke D p).snd

/-- The dart of a model face. -/
noncomputable def dfOf (X : RCtx H D a) : FD → G.Dart
  | .cl s m => cdart (X.c s) m
  | .gp p => (H.ρ.fdart D p).symm

theorem faceLen_f (X : RCtx H D a) : H.ρ.faceLen X.f = 17 := by
  rw [← X.hf]
  exact X.hK

theorem not_exc (X : RCtx H D a) : H.ρ.face D ∉ H.exc := fun h => by
  have := H.exc_len _ h
  rw [X.hK] at this
  omega

theorem fvert_mod (X : RCtx H D a) (j : ℕ) : H.ρ.fvert D (j % 17) = H.ρ.fvert D j := by
  rw [HK.S3.fvert_eq_iff_mod H D, X.hK, Nat.mod_mod]

theorem fdart_mod17 (X : RCtx H D a) {i j : ℕ} (h : i % 17 = j % 17) : H.ρ.fdart D i = H.ρ.fdart D j :=
  fdart_eq_of_mod H D (by rw [X.hK]; exact h)

theorem nbr_mod (X : RCtx H D a) {i j : ℕ} (h : i % 17 = j % 17) : H.ρ.nbr D i = H.ρ.nbr D j := by
  unfold RotationSystem.nbr
  rw [X.fdart_mod17 h]

theorem spoke_mod (X : RCtx H D a) {i j : ℕ} (h : i % 17 = j % 17) : H.ρ.spoke D i = H.ρ.spoke D j := by
  unfold RotationSystem.spoke
  rw [X.fdart_mod17 h]

/-- The path dart `i` of slot `s` is the f-dart at `startOf a s + i`. -/
theorem fdart_slot (X : RCtx H D a) {s : ℕ} (hs : s < a.cls.length) (i : ℕ) :
    H.ρ.fdart (X.c s).d₀ i = H.ρ.fdart D (startOf a s + i) := by
  rw [X.hd s hs, HK.S3.fdart_fdart H D (startOf a s) i, Nat.add_comm]

theorem fvert_slot (X : RCtx H D a) {s : ℕ} (hs : s < a.cls.length) (i : ℕ) :
    H.ρ.fvert (X.c s).d₀ i = H.ρ.fvert D (startOf a s + i) := by
  show (H.ρ.fdart (X.c s).d₀ i).fst = (H.ρ.fdart D (startOf a s + i)).fst
  rw [X.fdart_slot hs]

theorem faceLen_slot (X : RCtx H D a) (s : ℕ) : H.ρ.faceLen (H.ρ.face (X.c s).d₀) = 17 := by
  rw [(X.c s).face_d₀]
  exact X.faceLen_f

/-! ### Slot facts -/

theorem slotOK_parts {s : ℕ} (h : slotOK a s = true) :
    a.cls.getD s 99 < 23 ∧ (slotT a s).path.length = slotL a s + 1 ∧ rowOK (slotT a s) = true ∧
      arcOKR (slotT a s) = true ∧ arcOKL (slotT a s) = true := by
  unfold slotOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Type vertex labels.** -/
theorem psiL_labOf (X : RCtx H D a) {s : ℕ} (hs : s < a.cls.length) (v : ℕ) :
    X.psiL (labOf a s v) = phiN (X.c s) v := by
  unfold labOf
  rcases hp : posIn ((slotT a s).path.map Fin.val) v with _ | i
  · rfl
  · obtain ⟨hi, hiv⟩ := posIn_spec hp
    show H.ρ.fvert D ((startOf a s + i) % 17) = phiN (X.c s) v
    rw [X.fvert_mod, ← X.fvert_slot hs]
    have hi' : i < (X.c s).T.path.length := by
      rw [X.hT s hs]
      simpa using hi
    rw [← phiN_path (X.c s) hi']
    congr 1
    have hv : ((slotT a s).path.map Fin.val).getD i 0 = v := by
      rw [getD_eq_getElem' _ _ hi]
      exact hiv
    rw [X.hT s hs]
    exact hv

/-! ### Positioned faces -/

/-- The row face `k` of slot `s` is the face across the f-edge `startOf a s + k`. -/
theorem row_face_slot (X : RCtx H D a) {s : ℕ} (hs : s < a.cls.length) (hok : slotOK a s = true) {k : ℕ}
    (hk : k < (slotT a s).rows.length) :
    (slotT a s).rows.getD k 0 < (X.c s).T.faces.length ∧
      H.ρ.face (cdart (X.c s) ((slotT a s).rows.getD k 0)) = H.ρ.nbr D (startOf a s + k) := by
  have hrow := (slotOK_parts hok).2.2.1
  rw [← X.hT s hs] at hrow hk ⊢
  obtain ⟨h1, h2⟩ := row_face (X.c s) hrow hk
  refine ⟨h1, ?_⟩
  rw [h2]
  unfold RotationSystem.nbr
  rw [X.fdart_slot hs]

end RCtx

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.getD_app4
#print axioms Erdos64.Planar.L9.getD_lmIdx
#print axioms Erdos64.Planar.L9.RCtx.psiL_labOf
#print axioms Erdos64.Planar.L9.RCtx.row_face_slot
