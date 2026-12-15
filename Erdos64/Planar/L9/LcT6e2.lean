/-
Erdős Problem 64 for cubic planar graphs: LcSound, the face of a closed cycle is the cycle (agent R3P, 2026-12-11);
leaf edges of model faces are complete; model vertices on `f` are f-classes.
-/
module

public import Erdos64.Planar.L9.LcT6e1

/-!
# The face of a closed cycle

* `closed_nbrs`: a `U`-neighbour of a cycle vertex is its predecessor or its successor.
* `closed_len`: `U` has the length of the cycle.
* `leafEdge_complete`: an image edge of two face-label classes on a model face is a leaf edge with that tag.
* `lmWX_contact`, `fclass_of_on_f`: a face-label class whose image is on `f` has an f-entry.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **`U`-neighbours of a cycle vertex.** -/
theorem closed_nbrs {L : ℕ} (hL : 3 ≤ L) (X : ℕ → V) (hinj : ∀ a < L, ∀ b < L, X a = X b → a = b) (dU : G.Dart)
    (hU : ∀ t < L, s(X t, X ((t + 1) % L)) ∈ H.ρ.faceEdges (H.ρ.face dU)) {t : ℕ} (ht : t < L) {z : V}
    (hz : s(X t, z) ∈ H.ρ.faceEdges (H.ρ.face dU)) : z = X (prevI L t) ∨ z = X ((t + 1) % L) := by
  have hp := hU (prevI L t) (Nat.mod_lt _ (by omega))
  rw [succ_prevI ht, Sym2.eq_swap] at hp
  have hn := hU t ht
  have hv := (verts_of_faceEdge hn).1
  refine face_nbr_two dU hv hp hn ?_ hz
  intro e
  have := hinj (prevI L t) (Nat.mod_lt _ (by omega)) ((t + 1) % L) (Nat.mod_lt _ (by omega)) e
  have h2 := succ_prevI ht
  rw [this] at h2
  rcases Nat.lt_or_ge (t + 1) L with c | c
  · rw [Nat.mod_eq_of_lt c] at h2
    rcases Nat.lt_or_ge (t + 1 + 1) L with c2 | c2
    · rw [Nat.mod_eq_of_lt c2] at h2
      omega
    · rw [show t + 1 + 1 = L by omega, Nat.mod_self] at h2
      omega
  · rw [show t + 1 = L by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < L by omega)] at h2
    omega

/-- **The face of a closed cycle has the length of the cycle.** -/
theorem closed_len {L : ℕ} (hL : 3 ≤ L) (X : ℕ → V) (hinj : ∀ a < L, ∀ b < L, X a = X b → a = b) (dU : G.Dart)
    (hU : ∀ t < L, s(X t, X ((t + 1) % L)) ∈ H.ρ.faceEdges (H.ρ.face dU)) :
    H.ρ.faceLen (H.ρ.face dU) = L := by
  classical
  have hlen := H.ρ.faceLen_pos dU
  set n := H.ρ.faceLen (H.ρ.face dU) with hn
  have hXU : ∀ t < L, ∃ j < n, H.ρ.fvert dU j = X t := by
    intro t ht
    exact (H.ρ.mem_faceVerts_iff_exists dU _).1 (verts_of_faceEdge (hU t ht)).1
  obtain ⟨q0, hq0, hq0e⟩ := hXU 0 (by omega)
  have step : ∀ j, ∃ t < L, H.ρ.fvert dU (q0 + j) = X t := by
    intro j
    induction j with
    | zero => exact ⟨0, by omega, hq0e⟩
    | succ j ih =>
      obtain ⟨t, ht, he⟩ := ih
      have hedge : s(H.ρ.fvert dU (q0 + j), H.ρ.fvert dU (q0 + j + 1)) ∈ H.ρ.faceEdges (H.ρ.face dU) := by
        have := H.ρ.edge_mem_faceEdges (H.ρ.fdart dU (q0 + j))
        rwa [H.ρ.edge_fdart, H.ρ.face_fdart] at this
      rw [he] at hedge
      rcases closed_nbrs hL X hinj dU hU ht hedge with e | e
      · exact ⟨prevI L t, Nat.mod_lt _ (by omega), by rw [← Nat.add_assoc]; exact e⟩
      · exact ⟨(t + 1) % L, Nat.mod_lt _ (by omega), by rw [← Nat.add_assoc]; exact e⟩
  have hall : ∀ p < n, ∃ t < L, H.ρ.fvert dU p = X t := by
    intro p hp
    obtain ⟨t, ht, he⟩ := step (p + n - q0)
    refine ⟨t, ht, ?_⟩
    rw [show q0 + (p + n - q0) = p + n by omega, H.ρ.fvert_add_faceLen dU] at he
    exact he
  have hSU : (Finset.range n).image (H.ρ.fvert dU) = (Finset.range L).image X := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, ht, he⟩ := hall p hp
      exact ⟨t, ht, he.symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨j, hj, he⟩ := hXU t ht
      exact ⟨j, hj, he⟩
  have c1 : ((Finset.range n).image (H.ρ.fvert dU)).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb e
    exact H.ρ.fvert_injOn dU (H.faceCycle _) (by simpa using ha) (by simpa using hb) e
  have c2 : ((Finset.range L).image X).card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb e
    exact hinj a (by simpa using ha) b (by simpa using hb) e
  rw [hSU, c2] at c1
  exact c1.symm

/-- **Leaf edges of model faces are complete.** -/
theorem leafEdge_complete (Rl : LmReal H m) (hwb : lmWB m = true) {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hk : m.order.length ≤ k) {A B i : ℕ} (hA : FaceMem m s A) (hB : FaceMem m s B) (hi : i < m.faces.length)
    (he : s(Rl.psi A, Rl.psi B) ∈ H.ρ.faceEdges (H.ρ.face (Rl.Df i))) : (ordP A B, i + 1) ∈ leafEdges m s := by
  have hl := Rl.hlen i hi
  obtain ⟨q, hq, hqe⟩ := (H.ρ.mem_faceEdges_iff_exists (Rl.Df i) _).1 he
  rw [H.ρ.edge_fdart] at hqe
  have hq' : q < (m.faces.getD i []).length := by rw [← hl]; exact hq
  have hq1 : (q + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  have px : Rl.psi ((m.faces.getD i []).getD q 0) = H.ρ.fvert (Rl.Df i) q := (Rl.hface i q hi hq').symm
  have py : Rl.psi ((m.faces.getD i []).getD ((q + 1) % (m.faces.getD i []).length) 0) =
      H.ρ.fvert (Rl.Df i) (q + 1) := by
    rw [← Rl.hface i _ hi hq1, ← hl, fvert_succ_mod (Rl.Df i) hq]
  have hx := getD_mem_of_lt hq'
  have hy := getD_mem_of_lt hq1
  have fx : FaceMem m s (fnd s ((m.faces.getD i []).getD q 0)) := ⟨i, hi, _, hx, rfl⟩
  have fy : FaceMem m s (fnd s ((m.faces.getD i []).getD ((q + 1) % (m.faces.getD i []).length) 0)) :=
    ⟨i, hi, _, hy, rfl⟩
  have hsx := h.sinv.psi_fnd (lab_lt hwb hx)
  have hsy := h.sinv.psi_fnd (lab_lt hwb hy)
  have hmem : (ordP (fnd s ((m.faces.getD i []).getD q 0))
      (fnd s ((m.faces.getD i []).getD ((q + 1) % (m.faces.getD i []).length) 0)), i + 1) ∈ leafEdges m s := by
    unfold leafEdges
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨q, ?_, rfl⟩⟩)
    exact List.mem_range.2 hq'
  rcases Sym2.eq_iff.1 hqe with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have ex := psi_inj_leaf Rl hwb h hk fx hA (by rw [hsx, px, e1])
    have ey := psi_inj_leaf Rl hwb h hk fy hB (by rw [hsy, py, e2])
    rw [ex, ey] at hmem
    exact hmem
  · have ex := psi_inj_leaf Rl hwb h hk fx hB (by rw [hsx, px, e1])
    have ey := psi_inj_leaf Rl hwb h hk fy hA (by rw [hsy, py, e2])
    rw [ex, ey, ordP_comm] at hmem
    exact hmem

theorem lmWX_contact (hwx : lmWX m = true) {i : ℕ} (hi : i < m.faces.length) (hc : m.fcp.getD i 0 ≠ 0) :
    (∃ y1, (y1, m.fcp.getD i 0 - 1) ∈ m.fpos ∧ y1 ∈ m.faces.getD i []) ∧
      (∃ y2, (y2, m.fcp.getD i 0 % 17) ∈ m.fpos ∧ y2 ∈ m.faces.getD i []) := by
  unfold lmWX at hwx
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, List.contains_iff_mem] at hwx
  rcases hwx.2 i hi with h0 | ⟨⟨x1, hx1, h11, h12⟩, ⟨x2, hx2, h21, h22⟩⟩
  · exact absurd h0 hc
  · refine ⟨⟨x1.1, ?_, h12⟩, ⟨x2.1, ?_, h22⟩⟩
    · rw [← h11]
      exact hx1
    · rw [← h21]
      exact hx2

/-- **A face-label class whose image is on `f` has an f-entry.** -/
theorem fclass_of_on_f (Rl : LmRealT H m) (hwf : lmWF m = true) (hwx : lmWX m = true) (hwb : lmWB m = true)
    {pre : Prep} {s : PS} (hs : SInv Rl.toLmRealS.toLmReal s) (hX : XInv m pre s) {A : ℕ} (hA : FaceMem m s A)
    (hF : Rl.psi A ∈ H.ρ.faceVerts (H.ρ.face Rl.D)) : pg 7 s.fl A ≠ 0 := by
  obtain ⟨i, hi, z, hz, rfl⟩ := hA
  have hzl := lab_lt hwb hz
  rw [hs.psi_fnd hzl] at hF
  obtain ⟨pz, hpz, hpze⟩ := (H.ρ.mem_faceVerts_iff_exists Rl.D _).1 hF
  have hzi := psi_mem_face Rl.toLmRealS.toLmReal hi hz
  by_cases hc : m.fcp.getD i 0 = 0
  · exact (Rl.htop i hi hc pz (by rw [hpze]; exact hzi)).elim
  obtain ⟨⟨y1, hy1, hy1i⟩, ⟨y2, hy2, hy2i⟩⟩ := lmWX_contact hwx hi hc
  have hK : m.K = 17 := (lmWF_parts hwf).1
  have hL : H.ρ.faceLen (H.ρ.face Rl.D) = 17 := by rw [Rl.hK, hK]
  set c := m.fcp.getD i 0 with hcdef
  have hedge := Rl.hfcp i (c - 1) hi (by omega)
  rw [show c - 1 + 1 = c by omega] at hedge
  have p1 := Rl.hfpos y1 _ hy1
  have p2 := Rl.hfpos y2 _ hy2
  have hc17 : c - 1 < 17 := fpos_lt17 hwf hy1
  have e2 : H.ρ.fvert Rl.D (c % 17) = H.ρ.fvert Rl.D c := by
    rw [← hL, ← fvert_mod_len Rl.D c]
  rw [e2] at p2
  obtain ⟨u1, u2⟩ := verts_of_faceEdge hedge
  have uF : H.ρ.fvert Rl.D (c - 1) ∈ H.ρ.faceVerts (H.ρ.face Rl.D) := H.ρ.fvert_mem_faceVerts_ex Rl.D _
  have vF : H.ρ.fvert Rl.D c ∈ H.ρ.faceVerts (H.ρ.face Rl.D) := H.ρ.fvert_mem_faceVerts_ex Rl.D _
  have huv : H.ρ.fvert Rl.D (c - 1) ≠ H.ρ.fvert Rl.D c := by
    intro e
    rw [fvert_mod_len Rl.D c, hL] at e
    have := H.ρ.fvert_injOn Rl.D (H.faceCycle _) (by rw [hL]; exact hc17)
      (by rw [hL]; exact Nat.mod_lt _ (by omega)) e
    omega
  rcases common_two_d Rl.D (Rl.Df i) (fun e => Rl.hdistf i hi e.symm) Rl.hnormf uF u1 vF u2 huv hF hzi with e | e
  · have := same_face Rl.toLmRealS.toLmReal hi hz hy1i (by rw [p1]; exact e)
    rw [this]
    exact hX.flC y1 _ hy1
  · have := same_face Rl.toLmRealS.toLmReal hi hz hy2i (by rw [p2]; exact e)
    rw [this]
    exact hX.flC y2 _ hy2

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.closed_len
#print axioms Erdos64.Planar.L9.leafEdge_complete
#print axioms Erdos64.Planar.L9.fclass_of_on_f
