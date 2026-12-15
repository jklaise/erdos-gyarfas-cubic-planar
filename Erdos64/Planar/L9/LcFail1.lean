/-
Erdős Problem 64 for cubic planar graphs: LcSound, tools for the failure codes (agent R3P, 2026-12-11): roots of
classes, `popc`, at most three faces at a vertex, f-labels at positions, and the edge witnesses `edgeWP`.
-/
module

public import Erdos64.Planar.L9.LcFreeT1
public import Erdos64.Planar.L9.LcInvT

/-!
# Tools for the failure codes

* `SInv.fnd_fnd`, `SInv.psi_fnd`, `psi_of_fnd`: classes and their roots.
* `popc_eq`: `popc n w` counts the set bits below `w`.
* `faces_at_le`: distinct model faces at a vertex, and `f`, are at most three.
* `nodupN_nodup`, `fpos_inj`, `fLabAt_mem`, `fpos_lt17`.
* `tagFace`, `tagFace_ne`, `edgeWP_sound`: an edge witness puts the image edge on the face of its tag.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-! ### Roots -/

theorem SInv.fnd_fnd {Rl : LmReal H m} {s : PS} (h : SInv Rl s) {x : ℕ} (hx : x < m.nl) :
    fnd s (fnd s x) = fnd s x := by
  have hN : m.nl ≤ 128 := by have := h.nl; omega
  rw [fnd_root h.uf hN hx, fnd_root h.uf hN (rootOf_lt h.uf hx)]
  exact rootOf_of_root h.uf (rootOf_lt h.uf hx) (rootOf_root h.uf hx)

theorem SInv.psi_fnd {Rl : LmReal H m} {s : PS} (h : SInv Rl s) {x : ℕ} (hx : x < m.nl) :
    Rl.psi (fnd s x) = Rl.psi x :=
  h.cls _ (h.fnd_lt hx) x hx (h.fnd_fnd hx)

theorem psi_of_fnd {Rl : LmReal H m} {s : PS} (h : SInv Rl s) {x A : ℕ} (hx : x < m.nl) (hA : A < m.nl)
    (hAr : fnd s A = A) (hxA : fnd s x = A) : Rl.psi x = Rl.psi A :=
  h.cls x hx A hA (by rw [hxA, hAr])

/-! ### Counting faces at a vertex -/

theorem popc_fold (n : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    l.foldl (fun acc i => if n.testBit i then acc + 1 else acc) acc = acc + (l.filter (fun i => n.testBit i)).length
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, popc_fold n l, List.filter_cons]
    split_ifs with h
    · simp only [List.length_cons]
      omega
    · rfl

theorem popc_eq (n w : ℕ) : popc n w = ((List.range w).filter (fun i => n.testBit i)).length := by
  unfold popc
  rw [popc_fold, Nat.zero_add]

/-- **At most three faces at a vertex**: distinct model faces at `v`, and `f` if `flag`. -/
theorem faces_at_le (Rl : LmReal H m) {v : V} (d : G.Dart) (hd : d.fst = v) {L : List ℕ} (hL : L.Nodup)
    (hlt : ∀ i ∈ L, i < m.faces.length) (hv : ∀ i ∈ L, v ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i))) (flag : Bool)
    (hF : flag = true → v ∈ H.ρ.faceVerts (H.ρ.face Rl.D)) : L.length + (if flag then 1 else 0) ≤ 3 := by
  classical
  let A : Finset H.ρ.Face := {H.ρ.face d, H.ρ.face (H.ρ.rot d), H.ρ.face (H.ρ.rot (H.ρ.rot d))}
  have hA : A.card ≤ 3 := Finset.card_le_three
  have inA : ∀ f : H.ρ.Face, v ∈ H.ρ.faceVerts f → f ∈ A := by
    intro f hf
    rw [← hd] at hf
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d hf with h | h | h <;> simp [A, h]
  let l : List H.ρ.Face := L.map (fun i => H.ρ.face (Rl.Df i)) ++ (if flag then [H.ρ.face Rl.D] else [])
  have hl : l.Nodup := by
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun i hi j hj e => ?_) hL
      by_contra hij
      exact face_ne Rl (hlt i hi) (hlt j hj) hij e
    · split_ifs <;> simp
    · intro x hx y hy hxy
      split_ifs at hy with hfl
      · rw [List.mem_singleton] at hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        rw [hy] at hxy
        exact Rl.hdistf i (hlt i hi) hxy
      · simp at hy
  have hsub : l.toFinset ⊆ A := by
    intro f hf
    rw [List.mem_toFinset] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      exact inA _ (hv i hi)
    · split_ifs at hf with hfl
      · rw [List.mem_singleton] at hf
        rw [hf]
        exact inA _ (hF hfl)
      · simp at hf
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hl] at hc
  have hlen : l.length = L.length + (if flag then 1 else 0) := by
    simp only [l, List.length_append, List.length_map]
    split_ifs <;> simp
  omega

/-! ### f-labels -/

theorem nodupN_nodup : ∀ {l : List ℕ}, nodupN l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [nodupN, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodupN_nodup h.2⟩
    have h2 := List.contains_iff_mem.2 hx
    rw [h.1] at h2
    exact Bool.false_ne_true h2

theorem lmWF_nodup2 (hwf : lmWF m = true) : (m.fpos.map (·.2)).Nodup := by
  unfold lmWF at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  exact nodupN_nodup hwf.1.1.2

/-- Two f-labels at one position are equal. -/
theorem fpos_inj (hwf : lmWF m = true) {x y p : ℕ} (hx : (x, p) ∈ m.fpos) (hy : (y, p) ∈ m.fpos) : x = y := by
  have := List.inj_on_of_nodup_map (lmWF_nodup2 hwf) hx hy rfl
  simp only [Prod.mk.injEq] at this
  exact this.1

theorem fLabAt_mem {q x : ℕ} (h : fLabAt m q = some x) : (x, q) ∈ m.fpos := by
  unfold fLabAt at h
  split at h
  · rename_i p hp
    simp only [Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hp
    have hq := List.find?_some hp
    rw [beq_iff_eq] at hq
    rw [← h, ← hq]
    exact hm
  · cases h

theorem fpos_lt17 (hwf : lmWF m = true) {x p : ℕ} (h : (x, p) ∈ m.fpos) : p < 17 :=
  (lmWF_parts hwf).2.1 _ h

/-- The f-label at a position is on `f` at that position. -/
theorem psi_fpos (Rl : LmReal H m) {x p : ℕ} (h : (x, p) ∈ m.fpos) : Rl.psi x = H.ρ.fvert Rl.D p :=
  Rl.hfpos x p h

/-! ### Edge witnesses -/

/-- The face of a tag: `f` for `0`, model face `t - 1` otherwise. -/
noncomputable def tagFace (Rl : LmReal H m) (t : ℕ) : H.ρ.Face :=
  if t = 0 then H.ρ.face Rl.D else H.ρ.face (Rl.Df (t - 1))

theorem tagFace_ne (Rl : LmReal H m) {t t' : ℕ} (ht : t = 0 ∨ t - 1 < m.faces.length)
    (ht' : t' = 0 ∨ t' - 1 < m.faces.length) (hne : t ≠ t') : tagFace Rl t ≠ tagFace Rl t' := by
  unfold tagFace
  by_cases h0 : t = 0 <;> by_cases h0' : t' = 0
  · omega
  · rw [if_pos h0, if_neg h0']
    exact fun e => Rl.hdistf (t' - 1) (by omega) e.symm
  · rw [if_neg h0, if_pos h0']
    exact Rl.hdistf (t - 1) (by omega)
  · rw [if_neg h0, if_neg h0']
    exact face_ne Rl (by omega) (by omega) (by omega)

theorem pairEq_spec {x y A B : ℕ} (h : pairEq x y A B = true) : (x = A ∧ y = B) ∨ (x = B ∧ y = A) := by
  unfold pairEq at h
  simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h

/-- Two labels on an edge of a face whose classes are `A`, `B`: then `A`, `B` are roots and their images are on the
edge. -/
theorem edge_of_pair {Rl : LmReal H m} {s : PS} (hs : SInv Rl s) {x y A B : ℕ} (hx : x < m.nl) (hy : y < m.nl)
    (hp : pairEq (fnd s x) (fnd s y) A B = true) {C : H.ρ.Face} (hC : s(Rl.psi x, Rl.psi y) ∈ H.ρ.faceEdges C) :
    A < m.nl ∧ B < m.nl ∧ fnd s A = A ∧ fnd s B = B ∧ s(Rl.psi A, Rl.psi B) ∈ H.ρ.faceEdges C := by
  rcases pairEq_spec hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]
    refine ⟨hs.fnd_lt hx, hs.fnd_lt hy, hs.fnd_fnd hx, hs.fnd_fnd hy, ?_⟩
    rw [hs.psi_fnd hx, hs.psi_fnd hy]
    exact hC
  · rw [← e1, ← e2]
    refine ⟨hs.fnd_lt hy, hs.fnd_lt hx, hs.fnd_fnd hy, hs.fnd_fnd hx, ?_⟩
    rw [hs.psi_fnd hx, hs.psi_fnd hy, Sym2.eq_swap]
    exact hC

/-- **An edge witness puts the image edge on the face of its tag.** -/
theorem edgeWP_sound (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) {s : PS} (hs : SInv Rl s)
    {A B t p : ℕ} (h : edgeWP m s A B t p = true) :
    A < m.nl ∧ B < m.nl ∧ fnd s A = A ∧ fnd s B = B ∧ (t = 0 ∨ t - 1 < m.faces.length) ∧
      s(Rl.psi A, Rl.psi B) ∈ H.ρ.faceEdges (tagFace Rl t) := by
  unfold edgeWP at h
  by_cases ht : t = 0
  · rw [if_pos (by simp [ht])] at h
    unfold tagFace
    rw [if_pos ht]
    split at h
    · rename_i lp lq hlp hlq
      have mp := fLabAt_mem hlp
      have mq := fLabAt_mem hlq
      have hK : m.K = 17 := (lmWF_parts hwf).1
      rw [hK] at mq
      have hp17 := fpos_lt17 hwf mp
      have hL : H.ρ.faceLen (H.ρ.face Rl.D) = 17 := by rw [Rl.hK, hK]
      have hedge : s(Rl.psi lp, Rl.psi lq) ∈ H.ρ.faceEdges (H.ρ.face Rl.D) := by
        rw [psi_fpos Rl mp, psi_fpos Rl mq, ← hL, fvert_succ_mod Rl.D (by rw [hL]; exact hp17)]
        exact (H.ρ.mem_faceEdges_iff_exists Rl.D _).2 ⟨p, by rw [hL]; exact hp17, H.ρ.edge_fdart Rl.D p⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := edge_of_pair hs (fpos_lt hwb mp) (fpos_lt hwb mq) h hedge
      exact ⟨h1, h2, h3, h4, Or.inl ht, h5⟩
    · cases h
  · rw [if_neg (by simp [ht])] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hti, hpl⟩, hpe⟩ := h
    unfold tagFace
    rw [if_neg ht]
    have hpl' : p < (m.faces.getD (t - 1) []).length := hpl
    have hedge := face_edge Rl hti hpl'
    have hp1 : (p + 1) % (m.faces.getD (t - 1) []).length < (m.faces.getD (t - 1) []).length :=
      Nat.mod_lt _ (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := edge_of_pair hs (lab_lt hwb (getD_mem_of_lt hpl'))
      (lab_lt hwb (getD_mem_of_lt hp1)) hpe hedge
    exact ⟨h1, h2, h3, h4, Or.inr hti, h5⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.faces_at_le
#print axioms Erdos64.Planar.L9.edgeWP_sound
