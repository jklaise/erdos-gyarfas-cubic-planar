/-
Erdős Problem 64 for cubic planar graphs: LcSound, tools for the free edges of the true chord (agent R3P,
2026-12-11): face edges of the model, positions of an edge on a face, f-edges, `ordP`, and counts of filtered lists.
-/
module

public import Erdos64.Planar.L9.LcChord

/-!
# Tools for the free edges

* `fvert_succ_mod`, `face_edge`, `edge_pos_eq`: the edge between consecutive labels of a model face is an edge of the
  face, and an edge has one position on a face.
* `fedge_lt`, `fedge_edge`: an f-edge of the model is an edge of `f`.
* `ordP_eq`, `psi_of_gR`, `sym2_of_ordP`: equal class edges have equal image edges.
* `len_filter_map_zero`, `len_filter_map_one`, `len_filter_flat_zero`, `len_filter_flat_one`: counts.
* `getD_range_map`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-! ### Edges of faces -/

theorem fvert_succ_mod (d : G.Dart) {q : ℕ} (hq : q < H.ρ.faceLen (H.ρ.face d)) :
    H.ρ.fvert d ((q + 1) % H.ρ.faceLen (H.ρ.face d)) = H.ρ.fvert d (q + 1) := by
  rcases Nat.lt_or_ge (q + 1) (H.ρ.faceLen (H.ρ.face d)) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have he : q + 1 = H.ρ.faceLen (H.ρ.face d) := by omega
    rw [he, Nat.mod_self, H.ρ.fvert_faceLen d]

/-- The edge between consecutive labels of a model face is an edge of the face. -/
theorem face_edge (Rl : LmReal H m) {i q : ℕ} (hi : i < m.faces.length) (hq : q < (m.faces.getD i []).length) :
    s(Rl.psi ((m.faces.getD i []).getD q 0),
      Rl.psi ((m.faces.getD i []).getD ((q + 1) % (m.faces.getD i []).length) 0)) ∈
      H.ρ.faceEdges (H.ρ.face (Rl.Df i)) := by
  have hl := Rl.hlen i hi
  have hq1 : (q + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  rw [← Rl.hface i q hi hq, ← Rl.hface i _ hi hq1, ← hl, fvert_succ_mod (Rl.Df i) (by rw [hl]; exact hq)]
  exact (H.ρ.mem_faceEdges_iff_exists (Rl.Df i) _).2 ⟨q, by rw [hl]; exact hq, H.ρ.edge_fdart (Rl.Df i) q⟩

/-- **An edge has one position on a face.** -/
theorem edge_pos_eq (d : G.Dart) {q q' : ℕ} (hq : q < H.ρ.faceLen (H.ρ.face d))
    (hq' : q' < H.ρ.faceLen (H.ρ.face d))
    (h : s(H.ρ.fvert d q, H.ρ.fvert d (q + 1)) = s(H.ρ.fvert d q', H.ρ.fvert d (q' + 1))) : q = q' := by
  have hl3 := H.three_le_faceLen (H.ρ.face d)
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact H.ρ.fvert_injOn d (H.faceCycle _) hq hq' h1
  · exfalso
    rw [← fvert_succ_mod d hq'] at h1
    rw [← fvert_succ_mod d hq] at h2
    have e1 := H.ρ.fvert_injOn d (H.faceCycle _) hq (Nat.mod_lt _ (by omega)) h1
    have e2 := H.ρ.fvert_injOn d (H.faceCycle _) (Nat.mod_lt _ (by omega)) hq' h2
    rcases Nat.lt_or_ge (q' + 1) (H.ρ.faceLen (H.ρ.face d)) with c1 | c1
    · rw [Nat.mod_eq_of_lt c1] at e1
      rcases Nat.lt_or_ge (q + 1) (H.ρ.faceLen (H.ρ.face d)) with c2 | c2
      · rw [Nat.mod_eq_of_lt c2] at e2
        omega
      · have h3 : q + 1 = H.ρ.faceLen (H.ρ.face d) := by omega
        rw [h3, Nat.mod_self] at e2
        omega
    · have h3 : q' + 1 = H.ρ.faceLen (H.ρ.face d) := by omega
      rw [h3, Nat.mod_self] at e1
      rcases Nat.lt_or_ge (q + 1) (H.ρ.faceLen (H.ρ.face d)) with c2 | c2
      · rw [Nat.mod_eq_of_lt c2] at e2
        omega
      · omega

/-- The positions of an edge on a model face, in terms of labels. -/
theorem face_pos_eq (Rl : LmReal H m) {i q q' : ℕ} (hi : i < m.faces.length) (hq : q < (m.faces.getD i []).length)
    (hq' : q' < (m.faces.getD i []).length)
    (h : s(Rl.psi ((m.faces.getD i []).getD q 0),
        Rl.psi ((m.faces.getD i []).getD ((q + 1) % (m.faces.getD i []).length) 0)) =
      s(Rl.psi ((m.faces.getD i []).getD q' 0),
        Rl.psi ((m.faces.getD i []).getD ((q' + 1) % (m.faces.getD i []).length) 0))) : q = q' := by
  have hl := Rl.hlen i hi
  have hq1 : (q + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  have hq1' : (q' + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  rw [← Rl.hface i q hi hq, ← Rl.hface i _ hi hq1, ← Rl.hface i q' hi hq', ← Rl.hface i _ hi hq1', ← hl,
    fvert_succ_mod (Rl.Df i) (by rw [hl]; exact hq), fvert_succ_mod (Rl.Df i) (by rw [hl]; exact hq')] at h
  exact edge_pos_eq (Rl.Df i) (by rw [hl]; exact hq) (by rw [hl]; exact hq') h

/-! ### f-edges -/

theorem lmWF_parts (hwf : lmWF m = true) :
    m.K = 17 ∧ (∀ p ∈ m.fpos, p.2 < 17) ∧
      ∀ e ∈ m.fedges, ∃ p ∈ m.fpos, p.1 = e.1 ∧ ∃ q ∈ m.fpos, q.1 = e.2 ∧ q.2 = (p.2 + 1) % 17 := by
  unfold lmWF at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hwf
  exact ⟨hwf.1.1.1.1, hwf.1.2, hwf.2⟩

theorem fpos_lt (hwb : lmWB m = true) {x p : ℕ} (h : (x, p) ∈ m.fpos) : x < m.nl := by
  unfold lmWB at hwb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwb
  exact hwb.1.2 _ h

theorem fedge_lt (hwf : lmWF m = true) (hwb : lmWB m = true) {f1 f2 : ℕ} (he : (f1, f2) ∈ m.fedges) :
    f1 < m.nl ∧ f2 < m.nl := by
  obtain ⟨p, hp, hp1, q, hq, hq1, -⟩ := (lmWF_parts hwf).2.2 _ he
  have hp1' : p.1 = f1 := hp1
  have hq1' : q.1 = f2 := hq1
  refine ⟨?_, ?_⟩
  · rw [← hp1']
    exact fpos_lt hwb (x := p.1) (p := p.2) hp
  · rw [← hq1']
    exact fpos_lt hwb (x := q.1) (p := q.2) hq

/-- **An f-edge of the model is an edge of `f`.** -/
theorem fedge_edge (Rl : LmReal H m) (hwf : lmWF m = true) {f1 f2 : ℕ} (he : (f1, f2) ∈ m.fedges) :
    s(Rl.psi f1, Rl.psi f2) ∈ H.ρ.faceEdges (H.ρ.face Rl.D) := by
  obtain ⟨hK, hlt, hfe⟩ := lmWF_parts hwf
  obtain ⟨p, hp, hp1, q, hq, hq1, hq2⟩ := hfe _ he
  have hp1' : p.1 = f1 := hp1
  have hq1' : q.1 = f2 := hq1
  have hL : H.ρ.faceLen (H.ρ.face Rl.D) = 17 := by rw [Rl.hK, hK]
  have e1 : Rl.psi f1 = H.ρ.fvert Rl.D p.2 := by
    rw [← hp1']
    exact Rl.hfpos p.1 p.2 hp
  have e2 : Rl.psi f2 = H.ρ.fvert Rl.D (p.2 + 1) := by
    rw [← hq1', Rl.hfpos q.1 q.2 hq, hq2, ← hL, fvert_succ_mod Rl.D (by rw [hL]; exact hlt p hp)]
  rw [e1, e2]
  exact (H.ρ.mem_faceEdges_iff_exists Rl.D _).2 ⟨p.2, by rw [hL]; exact hlt p hp, H.ρ.edge_fdart Rl.D p.2⟩

/-! ### Class edges -/

theorem ordP_eq {a b c d : ℕ} (h : ordP a b = ordP c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold ordP at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem psi_of_gR {Rl : LmReal H m} {st : LS} (hst : LSInv Rl st) {x y : ℕ} (hx : x < m.nl) (hy : y < m.nl)
    (h : gR st x = gR st y) : Rl.psi x = Rl.psi y := by
  rw [gR_eq (by rw [hst.len]; exact hx), gR_eq (by rw [hst.len]; exact hy)] at h
  rw [← hst.cls x hx, ← hst.cls y hy, h]

theorem sym2_of_ordP {Rl : LmReal H m} {st : LS} (hst : LSInv Rl st) {x y a b : ℕ} (hx : x < m.nl)
    (hy : y < m.nl) (ha : a < m.nl) (hb : b < m.nl)
    (h : ordP (gR st x) (gR st y) = ordP (gR st a) (gR st b)) : s(Rl.psi x, Rl.psi y) = s(Rl.psi a, Rl.psi b) := by
  rcases ordP_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [psi_of_gR hst hx ha h1, psi_of_gR hst hy hb h2]
  · rw [psi_of_gR hst hx hb h1, psi_of_gR hst hy ha h2, Sym2.eq_swap]

/-! ### Counts -/

theorem len_filter_map_zero {β : Type*} (E : ℕ → β) (p : β → Bool) (n : ℕ) (h : ∀ k < n, p (E k) = false) :
    (((List.range n).map E).filter p).length = 0 := by
  have h0 : ((List.range n).map E).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [h k (List.mem_range.1 hk)]
    simp
  rw [h0]
  rfl

theorem len_filter_map_one {β : Type*} (E : ℕ → β) (p : β → Bool) {k : ℕ} :
    ∀ n, k < n → p (E k) = true → (∀ k' < n, p (E k') = true → k' = k) →
      (((List.range n).map E).filter p).length = 1
  | 0, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, hk, hp, hu => by
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
    rcases Nat.lt_or_ge k n with h | h
    · rw [len_filter_map_one E p n h hp (fun k' hk' => hu k' (by omega))]
      have hn : p (E n) = false := by
        rcases hq : p (E n) with _ | _
        · rfl
        · exact absurd (hu n (by omega) hq) (by omega)
      simp [hn]
    · have hkn : n = k := by omega
      rw [len_filter_map_zero E p n (fun k' hk' => by
        rcases hq : p (E k') with _ | _
        · rfl
        · exact absurd (hu k' (by omega) hq) (by omega))]
      rw [hkn]
      simp [hp]

theorem len_filter_flat_zero {β : Type*} (F : ℕ → List β) (p : β → Bool) :
    ∀ n, (∀ i < n, ((F i).filter p).length = 0) → (((List.range n).flatMap F).filter p).length = 0
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append,
      len_filter_flat_zero F p n (fun i hi => h i (by omega))]
    simp [h n (by omega)]

theorem len_filter_flat_one {β : Type*} (F : ℕ → List β) (p : β → Bool) {i : ℕ} :
    ∀ n, i < n → ((F i).filter p).length = 1 → (∀ i' < n, i' ≠ i → ((F i').filter p).length = 0) →
      (((List.range n).flatMap F).filter p).length = 1
  | 0, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, hi, h1, h0 => by
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append]
    rcases Nat.lt_or_ge i n with h | h
    · rw [len_filter_flat_one F p n h h1 (fun i' hi' hne => h0 i' (by omega) hne)]
      simp [h0 n (by omega) (by omega)]
    · have hin : n = i := by omega
      rw [len_filter_flat_zero F p n (fun i' hi' => h0 i' (by omega) (by omega))]
      rw [hin]
      simp [h1]

theorem getD_range_map {α : Type*} (f : ℕ → List α) {i n : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i [] = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.face_pos_eq
#print axioms Erdos64.Planar.L9.fedge_edge
#print axioms Erdos64.Planar.L9.len_filter_flat_one
