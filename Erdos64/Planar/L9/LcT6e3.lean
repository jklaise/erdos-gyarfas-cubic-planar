/-
Erdős Problem 64 for cubic planar graphs: LcSound, the closed-cycle setup and the face rule r = 5 (agent R3P,
2026-12-11).
-/
module

public import Erdos64.Planar.L9.LcT6e2

/-!
# Closed cycles: setup and rule r = 5

* `common_pair`: two distinct faces, one normal, with a common vertex share exactly the two ends of one edge.
* `ClosedSetup`: the facts of a closed t6 cycle at a complete node (the face `U` of the cycle, its length, its
  vertices, its neighbours, the known tags).
* `closed_setup`: the setup from the t6 conditions.
* `t6_r5_false`: the face rule r = 5 never holds.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **Two faces with a common vertex share exactly the two ends of one edge.** -/
theorem common_pair (dA dB : G.Dart) (hne : H.ρ.face dA ≠ H.ρ.face dB) (hn : H.ρ.face dA ∉ H.exc) {x : V}
    (hx1 : x ∈ H.ρ.faceVerts (H.ρ.face dA)) (hx2 : x ∈ H.ρ.faceVerts (H.ρ.face dB)) :
    ∃ a b, a ≠ b ∧ a ∈ H.ρ.faceVerts (H.ρ.face dA) ∧ a ∈ H.ρ.faceVerts (H.ρ.face dB) ∧
      b ∈ H.ρ.faceVerts (H.ρ.face dA) ∧ b ∈ H.ρ.faceVerts (H.ρ.face dB) ∧
      s(a, b) ∈ H.ρ.faceEdges (H.ρ.face dA) ∧ s(a, b) ∈ H.ρ.faceEdges (H.ρ.face dB) ∧
      ∀ w, w ∈ H.ρ.faceVerts (H.ρ.face dA) → w ∈ H.ρ.faceVerts (H.ρ.face dB) → w = a ∨ w = b := by
  obtain ⟨k, m', hk, hm, h1, h2, hall⟩ := HK.S2.pair_cross H hne hn dA dB rfl rfl hx1 hx2
  have hlA := H.three_le_faceLen (H.ρ.face dA)
  have hlB := H.three_le_faceLen (H.ρ.face dB)
  rw [wrapN_eq hk] at h1 hall
  rw [wrapN_eq hm] at h2 hall
  refine ⟨H.ρ.fvert dA k, H.ρ.fvert dA ((k + 1) % H.ρ.faceLen (H.ρ.face dA)), ?_, H.ρ.fvert_mem_faceVerts_ex dA k,
    ?_, H.ρ.fvert_mem_faceVerts_ex dA _, ?_, ?_, ?_, ?_⟩
  · intro e
    have := H.ρ.fvert_injOn dA (H.faceCycle _) hk (Nat.mod_lt _ (by omega)) e
    rcases Nat.lt_or_ge (k + 1) (H.ρ.faceLen (H.ρ.face dA)) with c | c
    · rw [Nat.mod_eq_of_lt c] at this
      omega
    · rw [show k + 1 = H.ρ.faceLen (H.ρ.face dA) by omega, Nat.mod_self] at this
      omega
  · rw [← h2]
    exact H.ρ.fvert_mem_faceVerts_ex dB _
  · rw [← h1]
    exact H.ρ.fvert_mem_faceVerts_ex dB _
  · rw [fvert_succ_mod dA hk]
    exact (H.ρ.mem_faceEdges_iff_exists dA _).2 ⟨k, hk, H.ρ.edge_fdart dA k⟩
  · rw [← h1, ← h2, fvert_succ_mod dB hm, Sym2.eq_swap]
    exact (H.ρ.mem_faceEdges_iff_exists dB _).2 ⟨m', hm, H.ρ.edge_fdart dB m'⟩
  · intro w hw1 hw2
    obtain ⟨p, hp, hpw⟩ := (H.ρ.mem_faceVerts_iff_exists dA w).1 hw1
    obtain ⟨q, hq, hqw⟩ := (H.ρ.mem_faceVerts_iff_exists dB w).1 hw2
    rcases hall p q hp hq (hpw.trans hqw.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl hpw.symm
    · exact Or.inr hpw.symm

/-- **The facts of a closed t6 cycle** with classes `Xs` at a complete node. -/
structure ClosedSetup (Rl : LmReal H m) (s : PS) (Xs : List ℕ) (dU : G.Dart) : Prop where
  len3 : 3 ≤ Xs.length
  nodup : Xs.Nodup
  fmem : ∀ t < Xs.length, FaceMem m s (Xs.getD t 0)
  inj : ∀ a < Xs.length, ∀ b < Xs.length, Rl.psi (Xs.getD a 0) = Rl.psi (Xs.getD b 0) → a = b
  edge : ∀ t < Xs.length,
    s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD ((t + 1) % Xs.length) 0)) ∈ H.ρ.faceEdges (H.ρ.face dU)
  tags : ∀ t < Xs.length, ∀ g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % Xs.length) 0),
    tagFace Rl g ≠ H.ρ.face dU
  known : ∀ t < Xs.length, ∀ g, KnownTag m s (Xs.getD t 0) g → tagFace Rl g ≠ H.ρ.face dU
  cover : ∀ v ∈ H.ρ.faceVerts (H.ρ.face dU), ∃ t < Xs.length, v = Rl.psi (Xs.getD t 0)
  flen : H.ρ.faceLen (H.ρ.face dU) = Xs.length

/-- **The closed-cycle setup.** -/
theorem closed_setup (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {pre : Prep} {k : ℕ} {s : PS} (h : TInv Rl k s) (hX : XInv m pre s) (hk : m.order.length ≤ k)
    {Xs : List ℕ} (hn3 : 3 ≤ Xs.length) (hXn : Xs.Nodup)
    (hone : ∀ t < Xs.length, (oneTag (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % Xs.length) 0)).isSome = true)
    (hlink : ∀ V ∈ Xs, linkedV m s (leafEdges m s) V = true) : ∃ dU, ClosedSetup Rl s Xs dU := by
  have hs := h.sinv
  obtain ⟨dU, hU, hK⟩ := closed_face Rl hwf hwb hwc h hX hk hn3 hXn hone hlink
  have hfm : ∀ t < Xs.length, FaceMem m s (Xs.getD t 0) := by
    intro t ht
    obtain ⟨g, hg, -⟩ := oneTag_spec (hone t ht)
    have hm : g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % Xs.length) 0) := by rw [hg]; simp
    exact (entry_info Rl hwf hwb hwc hs (mem_tagsE.1 hm)).1
  have hinj : ∀ a < Xs.length, ∀ b < Xs.length, Rl.psi (Xs.getD a 0) = Rl.psi (Xs.getD b 0) → a = b :=
    fun a ha b hb e => getD_inj_of_nodup hXn ha hb (psi_inj_leaf Rl hwb h hk (hfm a ha) (hfm b hb) e)
  have hlen := closed_len (H := H) hn3 (fun t => Rl.psi (Xs.getD t 0)) hinj dU (fun t ht => (hU t ht).1)
  refine ⟨dU, hn3, hXn, hfm, hinj, fun t ht => (hU t ht).1, fun t ht => (hU t ht).2, hK, ?_, hlen⟩
  intro v hv
  -- every vertex of U is a cycle vertex
  have hl := H.ρ.faceLen_pos dU
  obtain ⟨q0, hq0, hq0e⟩ := (H.ρ.mem_faceVerts_iff_exists dU _).1 (verts_of_faceEdge (hU 0 (by omega)).1).1
  have step : ∀ j, ∃ t < Xs.length, H.ρ.fvert dU (q0 + j) = Rl.psi (Xs.getD t 0) := by
    intro j
    induction j with
    | zero => exact ⟨0, by omega, hq0e⟩
    | succ j ih =>
      obtain ⟨t, ht, he⟩ := ih
      have hedge : s(H.ρ.fvert dU (q0 + j), H.ρ.fvert dU (q0 + j + 1)) ∈ H.ρ.faceEdges (H.ρ.face dU) := by
        have := H.ρ.edge_mem_faceEdges (H.ρ.fdart dU (q0 + j))
        rwa [H.ρ.edge_fdart, H.ρ.face_fdart] at this
      rw [he] at hedge
      rcases closed_nbrs hn3 (fun t => Rl.psi (Xs.getD t 0)) hinj dU (fun t ht => (hU t ht).1) ht hedge with e | e
      · exact ⟨prevI Xs.length t, Nat.mod_lt _ (by omega), by rw [← Nat.add_assoc]; exact e⟩
      · exact ⟨(t + 1) % Xs.length, Nat.mod_lt _ (by omega), by rw [← Nat.add_assoc]; exact e⟩
  obtain ⟨p, hp, hpv⟩ := (H.ρ.mem_faceVerts_iff_exists dU v).1 hv
  obtain ⟨t, ht, he⟩ := step (p + H.ρ.faceLen (H.ρ.face dU) - q0)
  rw [show q0 + (p + H.ρ.faceLen (H.ρ.face dU) - q0) = p + H.ρ.faceLen (H.ρ.face dU) by omega,
    H.ρ.fvert_add_faceLen dU, hpv] at he
  exact ⟨t, ht, he⟩

/-- A cycle class on a model face is a class of a label of the face, and conversely (complete node). -/
theorem mem_cyF_iff (Rl : LmReal H m) (hwb : lmWB m = true) {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hk : m.order.length ≤ k) {fi A : ℕ} (hfi : fi < m.faces.length) (hA : FaceMem m s A) :
    ((faceAt m fi).map (fnd s)).contains A = true ↔ Rl.psi A ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df fi)) := by
  rw [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [h.sinv.psi_fnd (lab_lt hwb hz)]
    exact psi_mem_face Rl hfi hz
  · intro hv
    obtain ⟨p, hp, hpv⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Df fi) _).1 hv
    rw [Rl.hlen fi hfi] at hp
    have hz := getD_mem_of_lt hp
    refine ⟨_, hz, ?_⟩
    apply psi_inj_leaf Rl hwb h hk ⟨fi, hfi, _, hz, rfl⟩ hA
    rw [h.sinv.psi_fnd (lab_lt hwb hz), ← Rl.hface fi p hfi hp, hpv]

/-- **The face rule r = 5 never holds.** -/
theorem t6_r5_false (Rl : LmReal H m) (hwb : lmWB m = true) {pre : Prep} {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hX : XInv m pre s) (hk : m.order.length ≤ k) {Xs : List ℕ} {dU : G.Dart} (hS : ClosedSetup Rl s Xs dU)
    (d : List ℕ) : t6Closed m s (leafEdges m s) 5 Xs d = false := by
  rw [Bool.eq_false_iff]
  intro ht
  unfold t6Closed at ht
  simp only [show (5 == 3) = false from rfl, show (5 == 4) = false from rfl, show (5 == 5) = true from rfl,
    if_true, Bool.false_eq_true, if_false] at ht
  set fi := d.getD 0 0 with hfi
  set com := Xs.filter (fun V => ((faceAt m fi).map (fnd s)).contains V) with hcom
  have hcomnd : com.Nodup := hS.nodup.filter _
  by_cases hfin : fi < m.faces.length
  swap
  · have hnil : faceAt m fi = [] := by
      unfold faceAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hc0 : com = [] := by
      rw [hcom, hnil]
      simp
    rw [hc0] at ht
    simp at ht
  -- members of com are cycle vertices on face fi
  have memc : ∀ V, V ∈ com ↔ ∃ t < Xs.length, V = Xs.getD t 0 ∧
      Rl.psi (Xs.getD t 0) ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df fi)) := by
    intro V
    rw [hcom, List.mem_filter]
    constructor
    · rintro ⟨hV, hc⟩
      obtain ⟨t, ht', rfl⟩ := List.mem_iff_getElem.1 hV
      have hg : Xs.getD t 0 = Xs[t] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
      refine ⟨t, ht', hg.symm, ?_⟩
      rw [hg]
      exact (mem_cyF_iff Rl hwb h hk hfin (by rw [← hg]; exact hS.fmem t ht')).1 hc
    · rintro ⟨t, ht', rfl, hv⟩
      exact ⟨getD_mem_of_lt ht', (mem_cyF_iff Rl hwb h hk hfin (hS.fmem t ht')).2 hv⟩
  -- U is not face fi
  have hUfi : H.ρ.face (Rl.Df fi) ≠ H.ρ.face dU := by
    intro e
    have hv := (verts_of_faceEdge (hS.edge 0 (by have := hS.len3; omega))).1
    rw [← e] at hv
    obtain ⟨p, hp, hpv⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Df fi) _).1 hv
    rw [Rl.hlen fi hfin] at hp
    have hz := getD_mem_of_lt hp
    have hfz : fnd s ((m.faces.getD fi []).getD p 0) = Xs.getD 0 0 := by
      apply psi_inj_leaf Rl hwb h hk ⟨fi, hfin, _, hz, rfl⟩ (hS.fmem 0 (by have := hS.len3; omega))
      rw [h.sinv.psi_fnd (lab_lt hwb hz), ← Rl.hface fi p hfin hp, hpv]
    have kt : KnownTag m s (Xs.getD 0 0) (fi + 1) := by
      refine ⟨fun h0 => absurd h0 (by omega), fun _ => ⟨by simpa using hfin, ?_⟩⟩
      rw [Nat.add_sub_cancel, ← hfz]
      exact hX.mskC fi hfin _ hz
    apply hS.known 0 (by have := hS.len3; omega) (fi + 1) kt
    unfold tagFace
    rw [if_neg (by omega), Nat.add_sub_cancel, e]
  have hnorm := Rl.hnorm fi hfin
  -- the counts
  by_cases hc0 : com = []
  · rw [hc0] at ht
    simp at ht
  have hcn : com ≠ [] := hc0
  obtain ⟨V0, hV0⟩ := List.exists_mem_of_ne_nil com hcn
  obtain ⟨t0, ht0, rfl, hv0⟩ := (memc V0).1 hV0
  have hv0U : Rl.psi (Xs.getD t0 0) ∈ H.ρ.faceVerts (H.ρ.face dU) := (verts_of_faceEdge (hS.edge t0 ht0)).1
  obtain ⟨a, b, hab, aA, aU, bA, bU, eA, eU, hall⟩ := common_pair (Rl.Df fi) dU hUfi hnorm hv0 hv0U
  obtain ⟨ta, hta, rfl⟩ := hS.cover a aU
  obtain ⟨tb, htb, rfl⟩ := hS.cover b bU
  have ma : Xs.getD ta 0 ∈ com := (memc _).2 ⟨ta, hta, rfl, aA⟩
  have mb : Xs.getD tb 0 ∈ com := (memc _).2 ⟨tb, htb, rfl, bA⟩
  have hab' : Xs.getD ta 0 ≠ Xs.getD tb 0 := fun e => hab (by rw [e])
  -- every member of com is the class of a or of b
  have hmem2 : ∀ V ∈ com, V = Xs.getD ta 0 ∨ V = Xs.getD tb 0 := by
    intro V hV
    obtain ⟨t, ht', rfl, hv⟩ := (memc V).1 hV
    rcases hall _ hv (verts_of_faceEdge (hS.edge t ht')).1 with e | e
    · exact Or.inl (congrArg (Xs.getD · 0) (hS.inj t ht' ta hta e))
    · exact Or.inr (congrArg (Xs.getD · 0) (hS.inj t ht' tb htb e))
  have hlen2 : com.length = 2 := by
    have hsub : com ⊆ [Xs.getD ta 0, Xs.getD tb 0] := by
      intro V hV
      rcases hmem2 V hV with e | e <;> simp [e]
    have h1 := List.Nodup.length_le_of_subset hcomnd hsub
    have h2 := two_le_length_of ma mb hab'
    simp at h1
    omega
  -- the two members of com
  have hc01 : (com.getD 0 0 = Xs.getD ta 0 ∧ com.getD 1 0 = Xs.getD tb 0) ∨
      (com.getD 0 0 = Xs.getD tb 0 ∧ com.getD 1 0 = Xs.getD ta 0) := by
    have m0 : com.getD 0 0 ∈ com := getD_mem_of_lt (by omega)
    have m1 : com.getD 1 0 ∈ com := getD_mem_of_lt (by omega)
    have n01 : com.getD 0 0 ≠ com.getD 1 0 := fun e => absurd (getD_inj_of_nodup hcomnd (by omega) (by omega) e)
      (by omega)
    rcases hmem2 _ m0 with e0 | e0 <;> rcases hmem2 _ m1 with e1 | e1
    · exact absurd (e0.trans e1.symm) n01
    · exact Or.inl ⟨e0, e1⟩
    · exact Or.inr ⟨e0, e1⟩
    · exact absurd (e0.trans e1.symm) n01
  -- the edge of a and b on face fi is a leaf edge with tag fi + 1
  have hcont : (tagsE (leafEdges m s) (com.getD 0 0) (com.getD 1 0)).contains (fi + 1) = true := by
    have he := leafEdge_complete Rl hwb h hk (hS.fmem ta hta) (hS.fmem tb htb) hfin eA
    apply List.contains_iff_mem.2
    rcases hc01 with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1]
      exact mem_tagsE.2 he
    · rw [e0, e1, tagsE_comm]
      exact mem_tagsE.2 he
  -- the edge of a and b on U is a cycle edge
  have hany : ((List.range Xs.length).any fun t =>
      ordP (Xs.getD t 0) (Xs.getD ((t + 1) % Xs.length) 0) == ordP (com.getD 0 0) (com.getD 1 0)) = true := by
    have hn := closed_nbrs hS.len3 (fun t => Rl.psi (Xs.getD t 0)) hS.inj dU hS.edge hta eU
    rw [List.any_eq_true]
    have hord : ordP (com.getD 0 0) (com.getD 1 0) = ordP (Xs.getD ta 0) (Xs.getD tb 0) := by
      rcases hc01 with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · rw [e0, e1]
      · rw [e0, e1, ordP_comm]
    rcases hn with e | e
    · have htb' := hS.inj tb htb (prevI Xs.length ta) (Nat.mod_lt _ (by have := hS.len3; omega)) e
      refine ⟨prevI Xs.length ta, List.mem_range.2 (Nat.mod_lt _ (by have := hS.len3; omega)), ?_⟩
      rw [succ_prevI hta, hord, htb', ordP_comm]
      simp
    · have htb' := hS.inj tb htb ((ta + 1) % Xs.length) (Nat.mod_lt _ (by have := hS.len3; omega)) e
      refine ⟨ta, List.mem_range.2 hta, ?_⟩
      rw [hord, htb']
      simp
  rw [hlen2, hcont, hany] at ht
  revert ht
  decide

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.closed_setup
#print axioms Erdos64.Planar.L9.t6_r5_false
