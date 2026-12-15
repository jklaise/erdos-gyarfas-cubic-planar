/-
Erdős Problem 64 for cubic planar graphs: the boundary cycle of a run of f-neighbours at length 17 (L7 of the
size-17 certificates; agent T54M, 2026-12-10; third version: T54M20Run failed in round dv, T54M20Runb in round dw).
-/
module

public import Erdos64.Planar.Top.T54M17R35
public import Erdos64.Planar.HK.Cycles
public import Erdos64.Planar.CycleList

/-!
# The run-boundary cycle (L7)

Let `f = face D` have length 17 and let `g k = nbr D (i + k)`, `k < r`, be consecutive f-neighbours. Let `t3` mark
some interior positions whose faces are 3-faces. If every pair `a + 2 ≤ b < r` is not adjacent, except `b = a + 2`
with `t3 (a + 1)`, then the boundary of the union of the faces `g k` is a cycle of length
`∑ |g k| - 2 (r - 1) - 2 #t3` (`run_cycle17`, `run_cycle17_end`).

* `exists_isCyc_shortcut`: a list step. If `u, t, v` are consecutive on a cycle of length at least 4 and `u` is
  adjacent to `v`, the list without `t` is a cycle.
* `run_cycle17`: induction over the positions that are not marked. Step `k -> k + 1`: glue `g (k + 1)` along the spoke
  edge (`exists_isCyc_glue_mem`). Step `k -> k + 2` (`k + 1` marked, a 3-face with apex `t`): glue `g (k + 2)` along
  the apex edge, then remove `t` (the f-edge of the 3-face closes the cycle). The cycle keeps every f-edge of the run
  and has its vertices on the run faces.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### A list step: remove a vertex between two adjacent vertices -/

theorem exists_isCyc_shortcut {α : Type*} {r : α → α → Prop} (hs : Std.Symm r) {l : List α} {u t v : α}
    (hl : Erdos64.IsCyc r l) (h4 : 4 ≤ l.length) (hut : s(u, t) ∈ CycleList.cycEdges l)
    (htv : s(t, v) ∈ CycleList.cycEdges l) (huv : u ≠ v) (hr : r u v) :
    ∃ l' : List α, Erdos64.IsCyc r l' ∧ l'.length + 1 = l.length ∧ (∀ x, x ∈ l' → x ∈ l) ∧
      (∀ e, e ∈ CycleList.cycEdges l → e ≠ s(u, t) → e ≠ s(t, v) → e ∈ CycleList.cycEdges l') ∧
      s(u, v) ∈ CycleList.cycEdges l' := by
  obtain ⟨rest, hc, hperm, hE⟩ := CycleList.exists_isCyc_front hs hl htv
  have hlen : (t :: v :: rest).length = l.length := hperm.length_eq
  rcases List.eq_nil_or_concat rest with hnil | ⟨rest', w, hrw⟩
  · subst hnil
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  rw [List.concat_eq_append] at hrw
  subst hrw
  have hnd : (t :: v :: (rest' ++ [w])).Nodup := hc.2.1
  have htn : t ∉ v :: (rest' ++ [w]) := (List.nodup_cons.1 hnd).1
  have hnd' : (v :: (rest' ++ [w])).Nodup := (List.nodup_cons.1 hnd).2
  have hsplit : ∀ z : α, CycleList.pathEdges (v :: (rest' ++ [w] ++ [z])) =
      CycleList.pathEdges (v :: (rest' ++ [w])) ++ [s(w, z)] := by
    intro z
    have h := CycleList.pathEdges_append_pair (v :: rest') w z
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using h
  have hold : CycleList.cycEdges (t :: v :: (rest' ++ [w])) =
      s(t, v) :: (CycleList.pathEdges (v :: (rest' ++ [w])) ++ [s(w, t)]) := by
    rw [CycleList.cycEdges_cons_cons, hsplit t]
  have hwmem : w ∈ v :: (rest' ++ [w]) := by simp
  -- the entry before `t` is `u`
  have hwu : w = u := by
    have h := hE.mem_iff.2 hut
    rw [hold, List.mem_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact absurd (h1.trans h2) huv
      · exact absurd h1 huv
    · exact absurd (CycleList.mem_of_mem_pathEdges _ h).2 htn
    · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1.symm
      · exact absurd (by rw [h2]; exact hwmem) htn
  rw [← hwu] at huv hr ⊢
  have hlen' : (v :: (rest' ++ [w])).length + 1 = l.length := by
    rw [← hlen]
    simp
  have hnew : CycleList.cycEdges (v :: (rest' ++ [w])) =
      CycleList.pathEdges (v :: (rest' ++ [w])) ++ [s(w, v)] := by
    rw [CycleList.cycEdges_cons, List.cons_append, hsplit v]
  refine ⟨v :: (rest' ++ [w]), ?_, hlen', ?_, ?_, ?_⟩
  · rw [CycleList.isCyc_cons_iff]
    refine ⟨by omega, hnd', ?_⟩
    rw [CycleList.isPath_append_singleton]
    refine ⟨CycleList.isPath_of_cons hc.2.2.1, fun z hz => ?_⟩
    have hlast : (v :: (rest' ++ [w])).getLast? = some w := by
      rw [← List.cons_append]
      exact List.getLast?_concat
    rw [hlast] at hz
    obtain rfl := Option.some.inj hz
    exact hr
  · intro x hx
    exact hperm.mem_iff.1 (List.mem_cons_of_mem t hx)
  · intro e he h1 h2
    have he' := hE.mem_iff.2 he
    rw [hold, List.mem_cons, List.mem_append, List.mem_singleton] at he'
    rcases he' with h | h | h
    · exact absurd h h2
    · rw [hnew]
      exact List.mem_append_left _ h
    · exact absurd h h1
  · rw [hnew]
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-! ### The run -/

/-- The number of marked positions below `k`. -/
def cnt3 (t3 : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt3 t3 k + (if t3 k then 1 else 0)

/-- The sum of the lengths of the run faces below `k`. -/
noncomputable def sumF (H : HK.HKData G) (D : G.Dart) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumF H D i k + H.ρ.faceLen (H.ρ.nbr D (i + k))

theorem edge_not_mem_of (H : HK.HKData G) (d : G.Dart) (F : H.ρ.Face) (h1 : F ≠ H.ρ.face d)
    (h2 : F ≠ H.ρ.face d.symm) : d.edge ∉ H.ρ.faceEdges F := fun h => by
  rcases (H.ρ.mem_faceEdges_iff d F).1 h with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- **L7 (the induction)**: at every position `k` that is not marked, the boundary cycle of the run faces up to `k`. -/
theorem run_cycle17 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (i r : ℕ)
    (hr : r ≤ 17) (t3 : ℕ → Bool)
    (ht3 : ∀ k, t3 k = true → 1 ≤ k ∧ k + 1 < r ∧ H.ρ.faceLen (H.ρ.nbr D (i + k)) = 3)
    (hnorm : ∀ k < r, H.ρ.nbr D (i + k) ∉ H.exc)
    (hna : ∀ a b, a + 2 ≤ b → b < r → (b = a + 2 ∧ t3 (a + 1) = true) ∨
      ¬ H.FaceAdj (H.ρ.nbr D (i + a)) (H.ρ.nbr D (i + b))) :
    ∀ k, k < r → t3 k = false → ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + 2 * k + 2 * cnt3 t3 k = sumF H D i (k + 1) ∧
      (∀ x ∈ l, ∃ j ≤ k, x ∈ H.ρ.faceVerts (H.ρ.nbr D (i + j))) ∧
      (∀ e ∈ H.ρ.faceEdges (H.ρ.nbr D (i + k)),
        (∀ j < k, e ∉ H.ρ.faceEdges (H.ρ.nbr D (i + j))) → e ∈ CycleList.cycEdges l) ∧
      (∀ j ≤ k, (H.ρ.fdart D (i + j)).edge ∈ CycleList.cycEdges l) := by
  have hdist : ∀ a b, a < r → b < r → a ≠ b → H.ρ.nbr D (i + a) ≠ H.ρ.nbr D (i + b) := by
    intro a b ha hb hab h
    rw [← nbr_mod17 H D hf (i + a), ← nbr_mod17 H D hf (i + b)] at h
    exact nbr_ne17 H D hf (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (by omega) h
  have hfne : ∀ j, H.ρ.nbr D (i + j) ≠ H.ρ.face D := fun j h => S12.nbr_ne_face' H D (i + j) h.symm
  have hsym : ∀ j, H.ρ.face (H.ρ.spoke D (i + (j + 1))).symm = H.ρ.nbr D (i + j) := by
    intro j
    rw [spoke_symm_face H D 17 hf, ← nbr_mod17 H D hf (i + (j + 1) + 17 - 1), ← nbr_mod17 H D hf (i + j)]
    congr 1
    omega
  have hfsp : ∀ j, H.ρ.face (H.ρ.spoke D (i + j)) = H.ρ.nbr D (i + j) := fun j => H.ρ.face_spoke D _
  -- an f-edge is not the edge of a dart whose two faces are run faces
  have hfe : ∀ j (d : G.Dart) a b, H.ρ.face d = H.ρ.nbr D (i + a) → H.ρ.face d.symm = H.ρ.nbr D (i + b) →
      (H.ρ.fdart D (i + j)).edge ≠ d.edge := by
    intro j d a b ha hb h
    have hm : d.edge ∈ H.ρ.faceEdges (H.ρ.face D) := by
      rw [← h, ← H.ρ.face_fdart D (i + j)]
      exact H.ρ.edge_mem_faceEdges _
    rcases (H.ρ.mem_faceEdges_iff d _).1 hm with h' | h'
    · exact hfne a (by rw [← ha]; exact h'.symm)
    · exact hfne b (by rw [← hb]; exact h'.symm)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk hk3
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- the first face
    refine ⟨H.ρ.faceList (H.ρ.fdart D (i + 0)).symm, H.isCyc_faceList _, ?_, ?_, ?_, ?_⟩
    · have hl : (H.ρ.faceList (H.ρ.fdart D (i + 0)).symm).length = H.ρ.faceLen (H.ρ.nbr D (i + 0)) := by
        rw [RotationSystem.length_faceList]
        rfl
      simp only [cnt3, sumF]
      omega
    · intro x hx
      exact ⟨0, le_rfl, (H.ρ.mem_faceList_iff _ x).1 hx⟩
    · intro e he _
      exact (H.ρ.mem_cycEdges_faceList_iff _ e).2 he
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact (H.ρ.mem_cycEdges_faceList_iff _ _).2 (H.ρ.edge_mem_faceEdges_symm _)
  by_cases hp : t3 (k - 1) = true
  · -- step over a marked 3-face
    have hk2 : 2 ≤ k := by
      have := (ht3 (k - 1) hp).1
      omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hp' : t3 (m + 1) = true := by simpa using hp
    have h3 : H.ρ.faceLen (H.ρ.nbr D (i + (m + 1))) = 3 := (ht3 (m + 1) hp').2.2
    have hm3 : t3 m = false := by
      cases hm : t3 m
      · rfl
      · exfalso
        have h3m := (ht3 m hm).2.2
        have hadj := adj_succ H D (i + m)
        rw [show i + m + 1 = i + (m + 1) by omega] at hadj
        exact H.not_faceAdj_of_sum 2 (by norm_num) (by norm_num) _ _
          (hdist m (m + 1) (by omega) (by omega) (by omega)) (by rw [h3m, h3]; norm_num) hadj
    obtain ⟨l, hl, hlen, hmem, hedge, hfed⟩ := ih m (by omega) (by omega) hm3
    -- the apex dart of the 3-face
    have h2 : H.ρ.rot (H.ρ.spoke D (i + (m + 1))).symm = (H.ρ.spoke D (i + (m + 1) + 1)).symm := by
      have := tri_dart2 H D (i + (m + 1)) h3
      rw [show (2 : ℕ) = 1 + 1 from rfl, H.ρ.fdart_succ, tri_dart1, H.ρ.facePerm_apply] at this
      exact this
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = H.ρ.rot (H.ρ.spoke D (i + (m + 1) + 1)).symm := ⟨_, rfl⟩
    have hf1 : H.ρ.face δ = H.ρ.nbr D (i + (m + 2)) := by
      rw [hδ, ← H.ρ.facePerm_apply, H.ρ.face_facePerm, H.ρ.face_spoke]
      congr 1
    have hf2 : H.ρ.face δ.symm = H.ρ.nbr D (i + m) := by
      have hrot : H.ρ.facePerm δ.symm = (H.ρ.spoke D (i + (m + 1))).symm := by
        rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, hδ, ← h2, H.ρ.rot_rot_rot H.cubic]
      rw [← H.ρ.face_facePerm, hrot, hsym m]
    have hfst : δ.fst = (H.ρ.spoke D (i + (m + 1))).snd := by
      have e1 : δ.fst = (H.ρ.spoke D (i + (m + 1) + 1)).snd := by
        rw [hδ, H.ρ.fst_rot]
        rfl
      have e2 := congrArg (fun d : G.Dart => d.fst) h2
      simp only [H.ρ.fst_rot] at e2
      rw [e1]
      exact e2.symm
    -- the three edges at the apex
    have hT1 : H.ρ.face (H.ρ.spoke D (i + (m + 1))) = H.ρ.nbr D (i + (m + 1)) := hfsp (m + 1)
    have hT2 : H.ρ.face (H.ρ.spoke D (i + (m + 1) + 1)).symm = H.ρ.nbr D (i + (m + 1)) := hsym (m + 1)
    have hG2 : H.ρ.face (H.ρ.spoke D (i + (m + 1) + 1)) = H.ρ.nbr D (i + (m + 2)) := by
      rw [H.ρ.face_spoke]
      congr 1
    have hδm : δ.edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + m)) := by
      rw [← hf2]
      exact H.ρ.edge_mem_faceEdges_symm δ
    have hδm2 : δ.edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + (m + 2))) := by
      rw [← hf1]
      exact H.ρ.edge_mem_faceEdges δ
    have hδT : δ.edge ∉ H.ρ.faceEdges (H.ρ.nbr D (i + (m + 1))) := edge_not_mem_of H δ _
      (by rw [hf1]; exact hdist (m + 1) (m + 2) (by omega) (by omega) (by omega))
      (by rw [hf2]; exact hdist (m + 1) m (by omega) (by omega) (by omega))
    have he1 : δ.edge ∈ CycleList.cycEdges l := by
      refine hedge _ hδm fun j hj => edge_not_mem_of H δ _ ?_ ?_
      · rw [hf1]
        exact hdist j (m + 2) (by omega) (by omega) (by omega)
      · rw [hf2]
        exact hdist j m (by omega) (by omega) (by omega)
    have he2 : δ.edge ∈ CycleList.cycEdges (H.ρ.faceList (H.ρ.fdart D (i + (m + 2))).symm) :=
      (H.ρ.mem_cycEdges_faceList_iff _ _).2 hδm2
    have hcom : ∀ x, x ∈ l → x ∈ H.ρ.faceList (H.ρ.fdart D (i + (m + 2))).symm → x = δ.fst ∨ x = δ.snd := by
      intro x hx hx'
      have hx2 : x ∈ H.ρ.faceVerts (H.ρ.nbr D (i + (m + 2))) := (H.ρ.mem_faceList_iff _ x).1 hx'
      obtain ⟨j, hj, hxj⟩ := hmem x hx
      rcases Nat.lt_or_ge j m with hjm | hjm
      · rcases hna j (m + 2) (by omega) (by omega) with ⟨h1, -⟩ | hn
        · omega
        · exact absurd hx2 (Finset.disjoint_left.1 (H.disjoint_faceVerts_of_not_faceAdj
            (hdist j (m + 2) (by omega) (by omega) (by omega)) hn) hxj)
      · have hjm' : j = m := by omega
        rw [hjm'] at hxj
        refine H.common_vertex_two_faces δ (Or.inl ?_) ?_ ?_
        · rw [hf1]
          exact hnorm (m + 2) hk
        · rw [hf1]
          exact hx2
        · rw [hf2]
          exact hxj
    obtain ⟨l1, hl1, hlen1, hmem1, hedge1⟩ :=
      CycleList.exists_isCyc_glue_mem G.symm hl (H.isCyc_faceList _) he1 he2 hcom
    -- remove the apex
    have hsp1 : (H.ρ.spoke D (i + (m + 1))).edge = s(H.ρ.fvert D (i + (m + 1)), δ.fst) := by
      rw [hfst]
      show s((H.ρ.spoke D (i + (m + 1))).fst, (H.ρ.spoke D (i + (m + 1))).snd) = _
      rw [show (H.ρ.spoke D (i + (m + 1))).fst = H.ρ.fvert D (i + (m + 1)) from H.ρ.fst_rot _]
    have hsp2 : (H.ρ.spoke D (i + (m + 1) + 1)).edge = s(δ.fst, H.ρ.fvert D (i + (m + 2))) := by
      have e1 : δ.fst = (H.ρ.spoke D (i + (m + 1) + 1)).snd := by
        rw [hδ, H.ρ.fst_rot]
        rfl
      rw [e1]
      show s((H.ρ.spoke D (i + (m + 1) + 1)).fst, (H.ρ.spoke D (i + (m + 1) + 1)).snd) = _
      rw [show (H.ρ.spoke D (i + (m + 1) + 1)).fst = H.ρ.fvert D (i + (m + 2)) from H.ρ.fst_rot _,
        Sym2.eq_swap]
    have hs1m : (H.ρ.spoke D (i + (m + 1))).edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + m)) := by
      rw [← hsym m]
      exact H.ρ.edge_mem_faceEdges_symm _
    have hs1T : (H.ρ.spoke D (i + (m + 1))).edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + (m + 1))) := by
      rw [← hT1]
      exact H.ρ.edge_mem_faceEdges _
    have hs2T : (H.ρ.spoke D (i + (m + 1) + 1)).edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + (m + 1))) := by
      rw [← hT2, ← SimpleGraph.Dart.edge_symm]
      exact H.ρ.edge_mem_faceEdges _
    have hs2G : (H.ρ.spoke D (i + (m + 1) + 1)).edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + (m + 2))) := by
      rw [← hG2]
      exact H.ρ.edge_mem_faceEdges _
    have hut : s(H.ρ.fvert D (i + (m + 1)), δ.fst) ∈ CycleList.cycEdges l1 := by
      rw [← hsp1]
      refine (hedge1 _).2 ⟨Or.inl (hedge _ hs1m fun j hj => edge_not_mem_of H _ _ ?_ ?_), ?_⟩
      · rw [hT1]
        exact hdist j (m + 1) (by omega) (by omega) (by omega)
      · rw [hsym m]
        exact hdist j m (by omega) (by omega) (by omega)
      · intro h
        exact hδT (by rw [show δ.edge = s(δ.fst, δ.snd) from rfl, ← h]; exact hs1T)
    have htv : s(δ.fst, H.ρ.fvert D (i + (m + 2))) ∈ CycleList.cycEdges l1 := by
      rw [← hsp2]
      refine (hedge1 _).2 ⟨Or.inr ((H.ρ.mem_cycEdges_faceList_iff _ _).2 hs2G), ?_⟩
      intro h
      exact hδT (by rw [show δ.edge = s(δ.fst, δ.snd) from rfl, ← h]; exact hs2T)
    have hadjf : G.Adj (H.ρ.fvert D (i + (m + 1))) (H.ρ.fvert D (i + (m + 2))) := by
      have h := (H.ρ.fdart D (i + (m + 1))).adj
      rw [show (H.ρ.fdart D (i + (m + 1))).snd = H.ρ.fvert D (i + (m + 2)) by
        rw [H.ρ.snd_fdart]; congr 1] at h
      exact h
    have h4 : 4 ≤ l1.length := by
      have h31 := hl.1
      have h32 := H.three_le_faceLen (H.ρ.face (H.ρ.fdart D (i + (m + 2))).symm)
      rw [RotationSystem.length_faceList] at hlen1
      omega
    obtain ⟨l2, hl2, hlen2, hmem2, hedge2, hnew2⟩ :=
      exists_isCyc_shortcut G.symm hl1 h4 hut htv hadjf.ne hadjf
    refine ⟨l2, hl2, ?_, ?_, ?_, ?_⟩
    · have hlf : (H.ρ.faceList (H.ρ.fdart D (i + (m + 2))).symm).length =
          H.ρ.faceLen (H.ρ.nbr D (i + (m + 2))) := by
        rw [RotationSystem.length_faceList]
        rfl
      have hc : cnt3 t3 (m + 2) = cnt3 t3 m + 1 := by simp [cnt3, hm3, hp']
      have hs : sumF H D i (m + 2 + 1) = sumF H D i (m + 1) + H.ρ.faceLen (H.ρ.nbr D (i + (m + 1))) +
          H.ρ.faceLen (H.ρ.nbr D (i + (m + 2))) := rfl
      rw [hc, hs, h3]
      omega
    · intro x hx
      rcases (hmem1 x).1 (hmem2 x hx) with hx | hx
      · obtain ⟨j, hj, hxj⟩ := hmem x hx
        exact ⟨j, by omega, hxj⟩
      · exact ⟨m + 2, le_rfl, (H.ρ.mem_faceList_iff _ x).1 hx⟩
    · intro e he hnot
      refine hedge2 e ((hedge1 e).2 ⟨Or.inr ((H.ρ.mem_cycEdges_faceList_iff _ e).2 he), ?_⟩) ?_ ?_
      · intro h
        exact hnot m (by omega) (by rw [h]; exact hδm)
      · intro h
        exact hnot m (by omega) (by rw [h, ← hsp1]; exact hs1m)
      · intro h
        exact hnot (m + 1) (by omega) (by rw [h, ← hsp2]; exact hs2T)
    · intro j hj
      have hne1 : (H.ρ.fdart D (i + j)).edge ≠ s(H.ρ.fvert D (i + (m + 1)), δ.fst) := by
        rw [← hsp1]
        exact hfe j _ (m + 1) m hT1 (hsym m)
      have hne2 : (H.ρ.fdart D (i + j)).edge ≠ s(δ.fst, H.ρ.fvert D (i + (m + 2))) := by
        rw [← hsp2]
        exact hfe j _ (m + 2) (m + 1) hG2 hT2
      have hneδ : (H.ρ.fdart D (i + j)).edge ≠ s(δ.fst, δ.snd) := hfe j δ (m + 2) m hf1 hf2
      rcases Nat.lt_or_ge j (m + 1) with hj1 | hj1
      · exact hedge2 _ ((hedge1 _).2 ⟨Or.inl (hfed j (by omega)), hneδ⟩) hne1 hne2
      · rcases Nat.lt_or_ge j (m + 2) with hj2 | hj2
        · obtain rfl : j = m + 1 := by omega
          have hfm : (H.ρ.fdart D (i + (m + 1))).edge =
              s(H.ρ.fvert D (i + (m + 1)), H.ρ.fvert D (i + (m + 2))) := by
            show s((H.ρ.fdart D (i + (m + 1))).fst, (H.ρ.fdart D (i + (m + 1))).snd) = _
            rw [H.ρ.snd_fdart]
            rfl
          rw [hfm]
          exact hnew2
        · obtain rfl : j = m + 2 := by omega
          exact hedge2 _ ((hedge1 _).2 ⟨Or.inr ((H.ρ.mem_cycEdges_faceList_iff _ _).2
            (H.ρ.edge_mem_faceEdges_symm _)), hneδ⟩) hne1 hne2
  · -- step to the next face
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm3 : t3 m = false := by simpa using hp
    obtain ⟨l, hl, hlen, hmem, hedge, hfed⟩ := ih m (by omega) (by omega) hm3
    have hsp_m : (H.ρ.spoke D (i + (m + 1))).edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + m)) := by
      rw [← hsym m]
      exact H.ρ.edge_mem_faceEdges_symm _
    have hsp_m1 : (H.ρ.spoke D (i + (m + 1))).edge ∈ H.ρ.faceEdges (H.ρ.nbr D (i + (m + 1))) := by
      rw [← hfsp (m + 1)]
      exact H.ρ.edge_mem_faceEdges _
    have he1 : (H.ρ.spoke D (i + (m + 1))).edge ∈ CycleList.cycEdges l := by
      refine hedge _ hsp_m fun j hj => edge_not_mem_of H _ _ ?_ ?_
      · rw [hfsp]
        exact hdist j (m + 1) (by omega) (by omega) (by omega)
      · rw [hsym]
        exact hdist j m (by omega) (by omega) (by omega)
    have he2 : (H.ρ.spoke D (i + (m + 1))).edge ∈
        CycleList.cycEdges (H.ρ.faceList (H.ρ.fdart D (i + (m + 1))).symm) :=
      (H.ρ.mem_cycEdges_faceList_iff _ _).2 hsp_m1
    have hcom : ∀ x, x ∈ l → x ∈ H.ρ.faceList (H.ρ.fdart D (i + (m + 1))).symm →
        x = (H.ρ.spoke D (i + (m + 1))).fst ∨ x = (H.ρ.spoke D (i + (m + 1))).snd := by
      intro x hx hx'
      have hx2 : x ∈ H.ρ.faceVerts (H.ρ.nbr D (i + (m + 1))) := (H.ρ.mem_faceList_iff _ x).1 hx'
      obtain ⟨j, hj, hxj⟩ := hmem x hx
      rcases Nat.lt_or_ge j m with hjm | hjm
      · rcases hna j (m + 1) (by omega) (by omega) with ⟨h1, h2⟩ | hn
        · have : t3 m = true := by
            rw [show m = j + 1 by omega]
            exact h2
          rw [hm3] at this
          exact absurd this (by decide)
        · exact absurd hx2 (Finset.disjoint_left.1 (H.disjoint_faceVerts_of_not_faceAdj
            (hdist j (m + 1) (by omega) (by omega) (by omega)) hn) hxj)
      · have hjm' : j = m := by omega
        rw [hjm'] at hxj
        refine H.common_vertex_two_faces (H.ρ.spoke D (i + (m + 1))) (Or.inl ?_) ?_ ?_
        · rw [hfsp]
          exact hnorm (m + 1) hk
        · rw [hfsp]
          exact hx2
        · rw [hsym]
          exact hxj
    obtain ⟨l', hl', hlen', hmem', hedge'⟩ :=
      CycleList.exists_isCyc_glue_mem G.symm hl (H.isCyc_faceList _) he1 he2 hcom
    refine ⟨l', hl', ?_, ?_, ?_, ?_⟩
    · have hlf : (H.ρ.faceList (H.ρ.fdart D (i + (m + 1))).symm).length =
          H.ρ.faceLen (H.ρ.nbr D (i + (m + 1))) := by
        rw [RotationSystem.length_faceList]
        rfl
      have hc : cnt3 t3 (m + 1) = cnt3 t3 m := by simp [cnt3, hm3]
      have hs : sumF H D i (m + 1 + 1) = sumF H D i (m + 1) + H.ρ.faceLen (H.ρ.nbr D (i + (m + 1))) := rfl
      rw [hc, hs]
      omega
    · intro x hx
      rcases (hmem' x).1 hx with hx | hx
      · obtain ⟨j, hj, hxj⟩ := hmem x hx
        exact ⟨j, by omega, hxj⟩
      · exact ⟨m + 1, le_rfl, (H.ρ.mem_faceList_iff _ x).1 hx⟩
    · intro e he hnot
      refine (hedge' e).2 ⟨Or.inr ((H.ρ.mem_cycEdges_faceList_iff _ e).2 he), ?_⟩
      intro h
      exact hnot m (by omega) (by rw [h]; exact hsp_m)
    · intro j hj
      refine (hedge' _).2 ⟨?_, hfe j _ (m + 1) m (hfsp (m + 1)) (hsym m)⟩
      rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
      · exact Or.inl (hfed j (by omega))
      · obtain rfl : j = m + 1 := by omega
        exact Or.inr ((H.ρ.mem_cycEdges_faceList_iff _ _).2 (H.ρ.edge_mem_faceEdges_symm _))

/-- **L7**: the boundary cycle of the whole run. -/
theorem run_cycle17_end (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (i r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ 17) (t3 : ℕ → Bool)
    (ht3 : ∀ k, t3 k = true → 1 ≤ k ∧ k + 1 < r ∧ H.ρ.faceLen (H.ρ.nbr D (i + k)) = 3)
    (hnorm : ∀ k < r, H.ρ.nbr D (i + k) ∉ H.exc)
    (hna : ∀ a b, a + 2 ≤ b → b < r → (b = a + 2 ∧ t3 (a + 1) = true) ∨
      ¬ H.FaceAdj (H.ρ.nbr D (i + a)) (H.ρ.nbr D (i + b))) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧ l.length + 2 * (r - 1) + 2 * cnt3 t3 r = sumF H D i r ∧
      (∀ x ∈ l, ∃ j < r, x ∈ H.ρ.faceVerts (H.ρ.nbr D (i + j))) ∧
      (∀ j < r, (H.ρ.fdart D (i + j)).edge ∈ CycleList.cycEdges l) := by
  have hlast : t3 (r - 1) = false := by
    cases h : t3 (r - 1)
    · rfl
    · have := (ht3 (r - 1) h).2.1
      omega
  obtain ⟨l, hl, hlen, hmem, -, hfed⟩ := run_cycle17 H D hf i r hr t3 ht3 hnorm hna (r - 1) (by omega) hlast
  refine ⟨l, hl, ?_, fun x hx => ?_, fun j hj => hfed j (by omega)⟩
  · have hc : cnt3 t3 r = cnt3 t3 (r - 1) := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hl' : t3 s = false := by simpa using hlast
      simp [cnt3, hl']
    have hs : sumF H D i r = sumF H D i (r - 1 + 1) := by rw [Nat.sub_add_cancel hr1]
    rw [hc, hs]
    exact hlen
  · obtain ⟨j, hj, hxj⟩ := hmem x hx
    exact ⟨j, by omega, hxj⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.exists_isCyc_shortcut
#print axioms Erdos64.Planar.Top.T54M.run_cycle17
#print axioms Erdos64.Planar.Top.T54M.run_cycle17_end
