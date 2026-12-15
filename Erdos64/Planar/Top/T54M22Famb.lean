/-
Erdős Problem 64 for cubic planar graphs: the generic FAM core at length 17 (agent T54M, 2026-12-10; second version: T54M22Fam failed in round ep).
-/
module

public import Erdos64.Planar.Top.T54M22Blkc
public import Erdos64.Planar.Top.MRowCompat

/-!
# The FAM core (generic form)

`famBlocks_false`: blocks on the face of `E0` (`|f| = 17`), each with a list `P b` of positions, such that
* every block is `OK` and ends by 17,
* every vertex of a block path lies on a face `nbr E0 k` with `k ∈ P b`, or has two distinct G-neighbours on such
  faces (vertex control),
* two different blocks have disjoint position ranges and every cross pair of their faces is NOT adjacent
  (the parameter `hNA`; FAM gets it from `cnaQ`, R3P's FAM2 from its certified pair facts),
* the values `|W| - p` sum to 15 or 47,
give a cycle of length 32 or 64, against `noU7`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex of a cubic graph has no four distinct neighbours. -/
theorem nbrs4_false (H : HK.HKData G) {x a b c d : V} (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hd : G.Adj x d) (hnd : [a, b, c, d].Nodup) : False := by
  have hsub : [a, b, c, d].toFinset ⊆ G.neighborFinset x := by
    intro y hy
    rw [List.mem_toFinset] at hy
    rw [SimpleGraph.mem_neighborFinset]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, SimpleGraph.card_neighborFinset_eq_degree, H.cubic x] at h1
  simp at h1

/-- A face holds one of any two distinct neighbours of its vertex `fvert d 0`. -/
theorem face_has_nbr0 (H : HK.HKData G) (d : G.Dart) {y1 y2 : V} (h12 : y1 ≠ y2)
    (h1 : G.Adj (H.ρ.fvert d 0) y1) (h2 : G.Adj (H.ρ.fvert d 0) y2) :
    y1 ∈ H.ρ.faceVerts (H.ρ.face d) ∨ y2 ∈ H.ρ.faceVerts (H.ρ.face d) := by
  have hL := H.three_le_faceLen (H.ρ.face d)
  have ha : G.Adj (H.ρ.fvert d 0) (H.ρ.fvert d 1) := by
    have h := (H.ρ.fdart d 0).adj
    rw [show (H.ρ.fdart d 0).snd = H.ρ.fvert d 1 from H.ρ.snd_fdart d 0] at h
    exact h
  have hc : G.Adj (H.ρ.fvert d 0) (H.ρ.fvert d (H.ρ.faceLen (H.ρ.face d) - 1)) := by
    have h := (H.ρ.fdart d (H.ρ.faceLen (H.ρ.face d) - 1)).adj
    rw [show (H.ρ.fdart d (H.ρ.faceLen (H.ρ.face d) - 1)).snd = H.ρ.fvert d 0 from by
      rw [H.ρ.snd_fdart, show H.ρ.faceLen (H.ρ.face d) - 1 + 1 = H.ρ.faceLen (H.ρ.face d) by omega,
        H.ρ.fvert_faceLen]] at h
    exact h.symm
  have hac : H.ρ.fvert d 1 ≠ H.ρ.fvert d (H.ρ.faceLen (H.ρ.face d) - 1) :=
    ne_fvert d _ rfl (by omega) (by omega) (by omega)
  by_contra hno
  push_neg at hno
  have hy1a : y1 ≠ H.ρ.fvert d 1 := fun h => hno.1 (by rw [h]; exact H.ρ.fvert_mem_faceVerts_ex d _)
  have hy1c : y1 ≠ H.ρ.fvert d (H.ρ.faceLen (H.ρ.face d) - 1) := fun h =>
    hno.1 (by rw [h]; exact H.ρ.fvert_mem_faceVerts_ex d _)
  have hy2a : y2 ≠ H.ρ.fvert d 1 := fun h => hno.2 (by rw [h]; exact H.ρ.fvert_mem_faceVerts_ex d _)
  have hy2c : y2 ≠ H.ρ.fvert d (H.ρ.faceLen (H.ρ.face d) - 1) := fun h =>
    hno.2 (by rw [h]; exact H.ρ.fvert_mem_faceVerts_ex d _)
  refine nbrs4_false H ha hc h1 h2 ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  exact ⟨⟨hac, hy1a.symm, hy2a.symm⟩, ⟨hy1c.symm, hy2c.symm⟩, h12⟩

/-- **A face at a vertex holds one of any two distinct neighbours of the vertex.** -/
theorem face_has_nbr (H : HK.HKData G) (d : G.Dart) {x y1 y2 : V} (hx : x ∈ H.ρ.faceVerts (H.ρ.face d))
    (h12 : y1 ≠ y2) (h1 : G.Adj x y1) (h2 : G.Adj x y2) :
    y1 ∈ H.ρ.faceVerts (H.ρ.face d) ∨ y2 ∈ H.ρ.faceVerts (H.ρ.face d) := by
  obtain ⟨j, -, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists d x).1 hx
  have e : H.ρ.fvert d j = H.ρ.fvert (H.ρ.fdart d j) 0 := by
    rw [H.ρ.fvert_fdart, Nat.zero_add]
  rw [e] at h1 h2
  have h := face_has_nbr0 H (H.ρ.fdart d j) h12 h1 h2
  rwa [H.ρ.face_fdart] at h

/-- Two faces next to `f` that are not adjacent have no common vertex. -/
theorem nbr_sep (H : HK.HKData G) (E0 : G.Dart) {k k' : ℕ}
    (h : ¬ H.FaceAdj (H.ρ.nbr E0 k) (H.ρ.nbr E0 k')) {z : V} (hz : z ∈ H.ρ.faceVerts (H.ρ.nbr E0 k))
    (hz' : z ∈ H.ρ.faceVerts (H.ρ.nbr E0 k')) : False := by
  have hne : H.ρ.nbr E0 k ≠ H.ρ.nbr E0 k' := by
    intro he
    apply h
    rw [he]
    exact ⟨_, H.ρ.edge_mem_faceEdges_symm (H.ρ.fdart E0 k'), H.ρ.edge_mem_faceEdges_symm (H.ρ.fdart E0 k')⟩
  exact Finset.disjoint_left.1 (H.disjoint_faceVerts_of_not_faceAdj hne h) hz hz'

/-- **The FAM core.** -/
theorem famBlocks_false (H : HK.HKData G) (E0 : G.Dart) (hf : H.ρ.faceLen (H.ρ.face E0) = 17)
    (B : List (FaceBlock V)) (P : FaceBlock V → List ℕ)
    (hok : ∀ b ∈ B, b.OK H E0) (hend : ∀ b ∈ B, b.s + b.p ≤ 17)
    (hctl : ∀ b ∈ B, ∀ x ∈ b.W, (∃ k ∈ P b, x ∈ H.ρ.faceVerts (H.ρ.nbr E0 k)) ∨
      (∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧ (∃ k ∈ P b, y1 ∈ H.ρ.faceVerts (H.ρ.nbr E0 k)) ∧
        (∃ k ∈ P b, y2 ∈ H.ρ.faceVerts (H.ρ.nbr E0 k))))
    (hNA : B.Pairwise fun b b' => (b.s + b.p ≤ b'.s ∨ b'.s + b'.p ≤ b.s) ∧
      ∀ k ∈ P b, ∀ k' ∈ P b', ¬ H.FaceAdj (H.ρ.nbr E0 k) (H.ρ.nbr E0 k'))
    (hsum : (B.map fun b => b.W.length - b.p).sum = 15 ∨ (B.map fun b => b.W.length - b.p).sum = 47) :
    False := by
  -- the paths of different blocks are disjoint
  have hWD : B.Pairwise fun b b' => ∀ x ∈ b.W, x ∉ b'.W := by
    refine hNA.imp_of_mem fun {b b'} hb hb' h => ?_
    obtain ⟨-, hna⟩ := h
    intro x hx hx'
    rcases hctl b hb x hx with ⟨k, hk, hxk⟩ | ⟨y1, y2, h12, h1, h2, ⟨k1, hk1, hy1⟩, ⟨k2, hk2, hy2⟩⟩ <;>
      rcases hctl b' hb' x hx' with ⟨k', hk', hxk'⟩ | ⟨y1', y2', h12', h1', h2', ⟨k1', hk1', hy1'⟩, ⟨k2', hk2', hy2'⟩⟩
    · exact nbr_sep H E0 (hna k hk k' hk') hxk hxk'
    · rcases face_has_nbr H (H.ρ.fdart E0 k).symm hxk h12' h1' h2' with h | h
      · exact nbr_sep H E0 (hna k hk k1' hk1') h hy1'
      · exact nbr_sep H E0 (hna k hk k2' hk2') h hy2'
    · rcases face_has_nbr H (H.ρ.fdart E0 k').symm hxk' h12 h1 h2 with h | h
      · exact nbr_sep H E0 (hna k1 hk1 k' hk') hy1 h
      · exact nbr_sep H E0 (hna k2 hk2 k' hk') hy2 h
    · by_cases e1 : y1 = y1'
      · exact nbr_sep H E0 (hna k1 hk1 k1' hk1') hy1 (e1 ▸ hy1')
      by_cases e2 : y1 = y2'
      · exact nbr_sep H E0 (hna k1 hk1 k2' hk2') hy1 (e2 ▸ hy2')
      by_cases e3 : y2 = y1'
      · exact nbr_sep H E0 (hna k2 hk2 k1' hk1') hy2 (e3 ▸ hy1')
      by_cases e4 : y2 = y2'
      · exact nbr_sep H E0 (hna k2 hk2 k2' hk2') hy2 (e4 ▸ hy2')
      refine nbrs4_false H h1 h2 h1' h2' ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨h12, e1, e2⟩, ⟨e3, e4⟩, h12'⟩
  -- sort by position
  set S := B.mergeSort fun b b' => decide (b.s ≤ b'.s) with hS
  have hperm : S.Perm B := List.mergeSort_perm _ _
  have hSle : S.Pairwise fun b b' => decide (b.s ≤ b'.s) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) B
  have hSmem : ∀ b ∈ S, b ∈ B := fun b hb => hperm.mem_iff.1 hb
  have hNAs : S.Pairwise fun b b' => (b.s + b.p ≤ b'.s ∨ b'.s + b'.p ≤ b.s) :=
    (hperm.pairwise_iff (fun h => by rcases h with h | h; exacts [Or.inr h, Or.inl h])).2
      (hNA.imp fun h => h.1)
  have hWDs : S.Pairwise fun b b' => ∀ x ∈ b.W, x ∉ b'.W :=
    (hperm.pairwise_iff (fun h x hx hx' => h x hx' hx)).2 hWD
  have hSsort : S.Pairwise fun b b' => b.s + b.p ≤ b'.s := by
    refine (hSle.and hNAs).imp_of_mem fun {b b'} hb hb' h => ?_
    obtain ⟨h1, h2⟩ := h
    simp only [decide_eq_true_eq] at h1
    have hp' := (hok b' (hSmem b' hb')).1
    rcases h2 with h2 | h2
    · exact h2
    · omega
  have hSB : BlocksFrom (H.ρ.faceLen (H.ρ.face E0)) 0 S := by
    rw [hf]
    exact blocksFrom_of_pairwise S hSsort (fun b hb => ⟨Nat.zero_le _, hend b (hSmem b hb)⟩) (by omega)
  obtain ⟨l, hl, hlen⟩ := exists_isCyc_blocks H E0 S (fun b hb => hok b (hSmem b hb)) hSB hWDs
  have hp : (S.map FaceBlock.p).sum = (B.map FaceBlock.p).sum := (hperm.map _).sum_eq
  have hw : (S.map fun b => b.W.length).sum = (B.map fun b => b.W.length).sum := (hperm.map _).sum_eq
  have hsplit : (B.map fun b => b.W.length).sum =
      (B.map FaceBlock.p).sum + (B.map fun b => b.W.length - b.p).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    have := (hok b hb).2.1
    omega
  rw [hp, hw, hsplit, hf] at hlen
  have hl32 : l.length = 32 ∨ l.length = 64 := by omega
  rcases hl32 with h | h <;> exact H.noU7 l hl (by rw [h]; decide)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.face_has_nbr
#print axioms Erdos64.Planar.Top.T54M.famBlocks_false
