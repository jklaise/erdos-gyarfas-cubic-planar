/-
Erdős Problem 64 for cubic planar graphs: the route of a cluster as a path along `f` (R1'), the composition of
several routes into one cycle (R2), and the core of every M-row form (agent MROW2, Step 1, 2026-12-02).
-/
module

public import Erdos64.Planar.HK.S4.MrowRoute

/-!
# Composing routes along a face

* `Cluster.routePath` (R1'): a route `Q` of a cluster `c` (`routeOK`) is a path of `G` from `fvert c.d₀ 0` to
  `fvert c.d₀ (|P| - 1)` with no repeated vertex, and every vertex of it on `f` is a path vertex of `c`. All parts
  are the parts of `Cluster.exists_isCyc_route` (`MrowRoute.lean`).
* `FaceBlock`, `FaceBlock.OK`: a block on the face of a dart `D` (positions `s, …, s + p - 1` of the face and a
  replacement path `W` with the same ends). The last clause of `OK` (vertices of `W` on the face lie in the block)
  is the R1718 repair of the composition lemma: a route may pass through inner path vertices.
* `BlocksFrom n t B`: the blocks are sorted, start at or after `t`, do not overlap, and end by `n`.
* `blockWalk`: the walk along the face from position `t` to `n`, each block replaced by its `W`.
* `exists_isCyc_blocks` (R2): sorted blocks with pairwise disjoint replacements give a cycle of `G` of length
  `|f| + Σ |W| - Σ p`. Blocks may touch (empty arcs between them).
* `HKData.blocks_false`: the core of the M-row forms; if that length is in `U7`, `noU7` gives `False`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Cluster

variable {H : HKData G} {f : H.ρ.Face}

/-- **R1'.** A route of `c` is a path along `f` from the first to the last path vertex of `c`; its vertices on
`f` are path vertices of `c`. -/
theorem routePath (c : Cluster H f) (Q : List (Fin c.T.n)) (hQ : c.T.routeOK Q = true) :
    Erdos64.IsPath G.Adj (Q.map c.φ) ∧ (Q.map c.φ).Nodup ∧
    (Q.map c.φ).head? = some (H.ρ.fvert c.d₀ 0) ∧
    (Q.map c.φ).getLast? = some (H.ρ.fvert c.d₀ (c.T.path.length - 1)) ∧
    ∀ x ∈ Q.map c.φ, x ∈ H.ρ.faceVerts f → ∃ i < c.T.path.length, x = H.ρ.fvert c.d₀ i := by
  unfold ClusterType.routeOK at hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hQ
  obtain ⟨⟨⟨⟨⟨h2, hnd⟩, hhead⟩, hlast⟩, hch⟩, hsafe⟩ := hQ
  have hp1 : 1 ≤ c.T.path.length := by
    by_contra hcon
    have hnil : c.T.path = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, List.head?_nil, List.head?_eq_none_iff] at hhead
    rw [hhead] at h2
    simp at h2
  have hP0 : c.T.path.head? = some (c.T.path[0]'(by omega)) := by
    rw [List.head?_eq_getElem?]
    exact List.getElem?_eq_getElem _
  have hPl : c.T.path.getLast? = some (c.T.path[c.T.path.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem _
  have hφ0 : c.φ (c.T.path[0]'(by omega)) = H.ρ.fvert c.d₀ 0 := c.path_eq ⟨0, by omega⟩
  have hφl : c.φ (c.T.path[c.T.path.length - 1]'(by omega)) =
      H.ρ.fvert c.d₀ (c.T.path.length - 1) := c.path_eq ⟨c.T.path.length - 1, by omega⟩
  refine ⟨c.route_isPath Q hch, List.Nodup.map c.inj hnd, ?_, ?_, ?_⟩
  · rw [List.head?_map, hhead, hP0]
    simp [hφ0]
  · rw [List.getLast?_map, hlast, hPl]
    simp [hφl]
  · intro x hx hxf
    obtain ⟨v, hvQ, rfl⟩ := List.mem_map.1 hx
    by_cases hvp : v ∈ c.T.path
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvp
      exact ⟨i, hi, c.path_eq ⟨i, hi⟩⟩
    · exact absurd hxf (c.route_not_mem_f (hsafe v hvQ) hvp)

end Cluster

/-- A block on the face of a dart: the positions `s, …, s + p - 1` and their replacement `W`. -/
structure FaceBlock (V : Type*) where
  /-- The first position of the block. -/
  s : ℕ
  /-- The number of positions of the block. -/
  p : ℕ
  /-- The replacement path. -/
  W : List V

namespace FaceBlock

/-- The block conditions on the face of `D`: at least two positions, `W` at least as long, a path with no
repeated vertex from position `s` to position `s + p - 1`, whose vertices on the face lie in the block. -/
def OK (H : HKData G) (D : G.Dart) (b : FaceBlock V) : Prop :=
  2 ≤ b.p ∧ b.p ≤ b.W.length ∧ Erdos64.IsPath G.Adj b.W ∧ b.W.Nodup ∧
    b.W.head? = some (H.ρ.fvert D b.s) ∧ b.W.getLast? = some (H.ρ.fvert D (b.s + b.p - 1)) ∧
    ∀ x ∈ b.W, x ∈ H.ρ.faceVerts (H.ρ.face D) → ∃ i < b.p, x = H.ρ.fvert D (b.s + i)

end FaceBlock

/-- The blocks are sorted, start at or after `t`, do not overlap, and end by `n`. -/
def BlocksFrom (n : ℕ) : ℕ → List (FaceBlock V) → Prop
  | t, [] => t ≤ n
  | t, b :: B => t ≤ b.s ∧ BlocksFrom n (b.s + b.p) B

theorem BlocksFrom.le {n : ℕ} : ∀ {t : ℕ} {B : List (FaceBlock V)}, BlocksFrom n t B → t ≤ n
  | _, [], h => h
  | _, _ :: _, h => le_trans h.1 (le_trans (Nat.le_add_right _ _) (BlocksFrom.le h.2))

theorem BlocksFrom.mem {n : ℕ} : ∀ {t : ℕ} {B : List (FaceBlock V)}, BlocksFrom n t B →
    ∀ b ∈ B, t ≤ b.s ∧ b.s + b.p ≤ n
  | _, [], _, b, hb => absurd hb (by simp)
  | _, b' :: B, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨h.1, BlocksFrom.le h.2⟩
    · obtain ⟨h1, h2⟩ := BlocksFrom.mem h.2 b hb'
      exact ⟨le_trans h.1 (le_trans (Nat.le_add_right _ _) h1), h2⟩

/-- The walk along the face of `D` from position `t` to position `n`, each block replaced by its `W`. -/
noncomputable def blockWalk (H : HKData G) (D : G.Dart) (n : ℕ) : ℕ → List (FaceBlock V) → List V
  | t, [] => (List.range' t (n - t)).map (H.ρ.fvert D)
  | t, b :: B => (List.range' t (b.s - t)).map (H.ρ.fvert D) ++ b.W ++ blockWalk H D n (b.s + b.p) B

section Walk

variable (H : HKData G) (D : G.Dart)

theorem blockWalk_mem {n : ℕ} : ∀ {t : ℕ} {B : List (FaceBlock V)}, BlocksFrom n t B →
    ∀ x ∈ blockWalk H D n t B, (∃ j, t ≤ j ∧ j < n ∧ x = H.ρ.fvert D j) ∨ ∃ b ∈ B, x ∈ b.W
  | t, [], hB, x, hx => by
    left
    rw [blockWalk, RotationSystem.mem_map_fvert_range'] at hx
    obtain ⟨j, hj1, hj2, rfl⟩ := hx
    exact ⟨j, hj1, by omega, rfl⟩
  | t, b :: B, hB, x, hx => by
    have htb := hB.1
    have hbn := (BlocksFrom.mem hB b List.mem_cons_self).2
    rw [blockWalk, List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · left
      rw [RotationSystem.mem_map_fvert_range'] at hx
      obtain ⟨j, hj1, hj2, rfl⟩ := hx
      exact ⟨j, hj1, by omega, rfl⟩
    · exact Or.inr ⟨b, List.mem_cons_self, hx⟩
    · rcases blockWalk_mem hB.2 x hx with ⟨j, hj1, hj2, rfl⟩ | ⟨b', hb', hx'⟩
      · exact Or.inl ⟨j, by omega, hj2, rfl⟩
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', hx'⟩

theorem blockWalk_onF {n : ℕ} {t : ℕ} {B : List (FaceBlock V)} (hB : BlocksFrom n t B)
    (hok : ∀ b ∈ B, b.OK H D) (x : V) (hx : x ∈ blockWalk H D n t B)
    (hxf : x ∈ H.ρ.faceVerts (H.ρ.face D)) : ∃ j, t ≤ j ∧ j < n ∧ x = H.ρ.fvert D j := by
  rcases blockWalk_mem H D hB x hx with h | ⟨b, hb, hxb⟩
  · exact h
  · obtain ⟨i, hi, rfl⟩ := (hok b hb).2.2.2.2.2.2 x hxb hxf
    have hbt := BlocksFrom.mem hB b hb
    exact ⟨b.s + i, by omega, by omega, rfl⟩

theorem blockWalk_head {n : ℕ} : ∀ {t : ℕ} {B : List (FaceBlock V)}, BlocksFrom n t B →
    (∀ b ∈ B, b.OK H D) → (blockWalk H D n t B ++ [H.ρ.fvert D n]).head? = some (H.ρ.fvert D t)
  | t, [], hB, _ => by
    rw [blockWalk]
    by_cases ht : t < n
    · rw [List.head?_append, RotationSystem.head?_map_range' (H.ρ.fvert D) (s := t) (n := n - t) (by omega)]
      rfl
    · have htn : t = n := le_antisymm (BlocksFrom.le hB) (by omega)
      subst htn
      simp
  | t, b :: B, hB, hok => by
    rw [blockWalk, List.append_assoc, List.append_assoc]
    by_cases ht : t < b.s
    · rw [List.head?_append, RotationSystem.head?_map_range' (H.ρ.fvert D) (s := t) (n := b.s - t) (by omega)]
      rfl
    · have htb : b.s = t := le_antisymm (by omega) hB.1
      have hW := (hok b List.mem_cons_self).2.2.2.2.1
      rw [show b.s - t = 0 by omega, List.range'_zero, List.map_nil, List.nil_append, List.head?_append, hW,
        htb]
      rfl

theorem blockWalk_chain {n : ℕ} : ∀ {t : ℕ} {B : List (FaceBlock V)}, BlocksFrom n t B →
    (∀ b ∈ B, b.OK H D) → List.IsChain G.Adj (blockWalk H D n t B ++ [H.ρ.fvert D n])
  | t, [], hB, _ => by
    have htn := BlocksFrom.le hB
    have hx : (List.range' t (n - t)).map (H.ρ.fvert D) ++ [H.ρ.fvert D n] =
        (List.range' t (n - t + 1)).map (H.ρ.fvert D) := by
      rw [List.range'_concat, List.map_append, List.map_cons, List.map_nil,
        show t + 1 * (n - t) = n by omega]
    rw [blockWalk, hx]
    exact H.ρ.isChain_map_fvert_range' D _ _
  | t, b :: B, hB, hok => by
    obtain ⟨h2, hpW, hpath, -, hhead, hlast, -⟩ := hok b List.mem_cons_self
    have hrest := blockWalk_chain hB.2 (fun b' hb' => hok b' (List.mem_cons_of_mem _ hb'))
    have hrh := blockWalk_head H D hB.2 (fun b' hb' => hok b' (List.mem_cons_of_mem _ hb'))
    have hWch : List.IsChain G.Adj b.W := (isPath_iff_isChain G.Adj _).1 hpath
    rw [blockWalk, List.append_assoc, List.append_assoc]
    refine List.isChain_append.2 ⟨H.ρ.isChain_map_fvert_range' D _ _, List.isChain_append.2 ⟨hWch, hrest, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [Option.mem_def, hlast] at hx
      rw [Option.mem_def, hrh] at hy
      rw [← Option.some.inj hx, ← Option.some.inj hy]
      have := H.ρ.adj_fvert_succ D (b.s + b.p - 1)
      rwa [show b.s + b.p - 1 + 1 = b.s + b.p by omega] at this
    · intro x hx y hy
      by_cases hts : t < b.s
      · rw [Option.mem_def, RotationSystem.getLast?_map_range' (H.ρ.fvert D) (s := t) (n := b.s - t) (by omega)]
          at hx
        rw [Option.mem_def, List.head?_append, hhead] at hy
        have hy' : H.ρ.fvert D b.s = y := by simpa using hy
        rw [← Option.some.inj hx, ← hy']
        have := H.ρ.adj_fvert_succ D (t + (b.s - t) - 1)
        rwa [show t + (b.s - t) - 1 + 1 = b.s by omega] at this
      · rw [show b.s - t = 0 by omega, List.range'_zero, List.map_nil] at hx
        simp at hx

theorem blockWalk_length {n : ℕ} : ∀ {t : ℕ} {B : List (FaceBlock V)}, BlocksFrom n t B →
    (blockWalk H D n t B).length + (B.map FaceBlock.p).sum = (n - t) + (B.map fun b => b.W.length).sum
  | t, [], hB => by
    rw [blockWalk, List.length_map, List.length_range']
    simp
  | t, b :: B, hB => by
    have h1 := blockWalk_length hB.2
    have h2 := BlocksFrom.le hB.2
    have h3 := hB.1
    rw [blockWalk, List.length_append, List.length_append, List.length_map, List.length_range', List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons]
    omega

theorem blockWalk_nodup {n : ℕ} (hn : n = H.ρ.faceLen (H.ρ.face D)) : ∀ {t : ℕ} {B : List (FaceBlock V)},
    BlocksFrom n t B → (∀ b ∈ B, b.OK H D) → B.Pairwise (fun b b' => ∀ x ∈ b.W, x ∉ b'.W) →
    (blockWalk H D n t B).Nodup
  | t, [], hB, _, _ => by
    rw [blockWalk]
    exact H.ρ.nodup_map_fvert_range' D (H.faceCycle _) (by have := BlocksFrom.le hB; omega)
  | t, b :: B, hB, hok, hdisj => by
    have htd := H.faceCycle (H.ρ.face D)
    have htb := hB.1
    have hbn := (BlocksFrom.mem hB b List.mem_cons_self).2
    obtain ⟨h2, -, -, hWnd, -, -, hWf⟩ := hok b List.mem_cons_self
    have hokB : ∀ b' ∈ B, b'.OK H D := fun b' hb' => hok b' (List.mem_cons_of_mem _ hb')
    obtain ⟨hdb, hdB⟩ := List.pairwise_cons.1 hdisj
    have hrest := blockWalk_nodup hn hB.2 hokB hdB
    rw [blockWalk]
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨H.ρ.nodup_map_fvert_range' D htd (by omega), hWnd, ?_⟩,
      hrest, ?_⟩
    · intro x hx y hy hxy
      rw [RotationSystem.mem_map_fvert_range'] at hx
      obtain ⟨j, hj1, hj2, rfl⟩ := hx
      subst hxy
      obtain ⟨i, hi, hji⟩ := hWf _ hy (H.ρ.fvert_mem_faceVerts D j)
      have := H.ρ.fvert_injOn D htd (by omega) (by omega) hji
      omega
    · intro x hx y hy hxy
      subst hxy
      have hBs := BlocksFrom.le hB.2
      rcases List.mem_append.1 hx with hx | hx
      · rw [RotationSystem.mem_map_fvert_range'] at hx
        obtain ⟨j, hj1, hj2, rfl⟩ := hx
        obtain ⟨j', hj1', hj2', hjj⟩ := blockWalk_onF H D hB.2 hokB _ hy (H.ρ.fvert_mem_faceVerts D j)
        have := H.ρ.fvert_injOn D htd (by omega) (by omega) hjj
        omega
      · by_cases hxf : x ∈ H.ρ.faceVerts (H.ρ.face D)
        · obtain ⟨i, hi, rfl⟩ := hWf x hx hxf
          obtain ⟨j', hj1', hj2', hjj⟩ := blockWalk_onF H D hB.2 hokB _ hy hxf
          have := H.ρ.fvert_injOn D htd (by omega) (by omega) hjj
          omega
        · rcases blockWalk_mem H D hB.2 x hy with ⟨j', -, -, rfl⟩ | ⟨b', hb', hxb'⟩
          · exact hxf (H.ρ.fvert_mem_faceVerts D j')
          · exact hdb b' hb' x hx hxb'

/-- **R2.** Sorted blocks on the face of `D` with pairwise disjoint replacements give a cycle of `G`: the walk
along the face with each block replaced by its `W`. Its length is `|f| + Σ |W| - Σ p`. -/
theorem exists_isCyc_blocks (B : List (FaceBlock V)) (hok : ∀ b ∈ B, b.OK H D)
    (hB : BlocksFrom (H.ρ.faceLen (H.ρ.face D)) 0 B)
    (hdisj : B.Pairwise fun b b' => ∀ x ∈ b.W, x ∉ b'.W) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + (B.map FaceBlock.p).sum = H.ρ.faceLen (H.ρ.face D) + (B.map fun b => b.W.length).sum := by
  obtain ⟨n, hn⟩ : ∃ n, n = H.ρ.faceLen (H.ρ.face D) := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  have hlen := blockWalk_length H D hB
  rw [Nat.sub_zero] at hlen
  have hpW : (B.map FaceBlock.p).sum ≤ (B.map fun b => b.W.length).sum :=
    List.sum_le_sum fun b hb => (hok b hb).2.1
  have h3 : 3 ≤ n := by rw [hn]; exact H.three_le_faceLen _
  have hl3 : 3 ≤ (blockWalk H D n 0 B).length := by omega
  have hne : blockWalk H D n 0 B ≠ [] := by
    intro h
    rw [h] at hl3
    simp at hl3
  have hhead := blockWalk_head H D hB hok
  have hhead0 : (blockWalk H D n 0 B).head? = some (H.ρ.fvert D 0) := by
    obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hne
    rw [has] at hhead ⊢
    simpa using hhead
  have hch := blockWalk_chain H D hB hok
  have hfn : H.ρ.fvert D n = H.ρ.fvert D 0 := by rw [hn]; exact H.ρ.fvert_faceLen D
  rw [hfn] at hch
  exact ⟨_, isCyc_of_isChain hl3 (blockWalk_nodup H D hn hB hok hdisj) hhead0 hch, hlen⟩

end Walk

/-- **The core of the M-row forms.** Sorted blocks with pairwise disjoint replacements, whose total length
`m = |f| + Σ |W| - Σ p` is in `U7`, contradict `noU7`. -/
theorem HKData.blocks_false (H : HKData G) (D : G.Dart) (B : List (FaceBlock V)) (hok : ∀ b ∈ B, b.OK H D)
    (hB : BlocksFrom (H.ρ.faceLen (H.ρ.face D)) 0 B)
    (hdisj : B.Pairwise fun b b' => ∀ x ∈ b.W, x ∉ b'.W) (m : ℕ)
    (hm : m + (B.map FaceBlock.p).sum = H.ρ.faceLen (H.ρ.face D) + (B.map fun b => b.W.length).sum)
    (hU : m ∈ U7) : False := by
  obtain ⟨l, hl, hlen⟩ := exists_isCyc_blocks H D B hok hB hdisj
  exact H.noU7 l hl (by rw [show l.length = m by omega]; exact hU)

end Erdos64.Planar.HK.S3

end

#print axioms Erdos64.Planar.HK.S3.Cluster.routePath
#print axioms Erdos64.Planar.HK.S3.exists_isCyc_blocks
#print axioms Erdos64.Planar.HK.S3.HKData.blocks_false
