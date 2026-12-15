/-
Erdős Problem 64 for cubic planar graphs: the geometric part of [HK] item 2.15 (the third
face `g` at `y 0` of a `(6,6,6,6,6)`-face has `|g| ≥ 10`). Track H2b3; blueprint
`BLUEPRINT_HK_S2_2026-11-29.md`, item 2.15. The certificate table is `Tables215.table215`
(`Item215.lean`); the labels and the graph `S` are `S2C.lean`.
-/
module

public import Erdos64.Planar.HK.S2.S2C

/-!
# Item 2.15: the third face at `y 0`

Let `D = fdart (ed 0) 2` (from `y 0` to `p^0_0`, label `10`) and `g = face D.symm`
(the third face at `y 0`). Put `e = rot D`. Then `face e = g`, `fvert e 0 = y 0`,
`fvert e 1 = q := p^4_1` (label `19`), and `fvert e (L-1) = p^0_0`. The walk
`w t = fvert e (L - 1 - t)` starts at the base `W 10` and ends at `w (L - 2) = q`.

The interior positions of `e` avoid `nbr 0` and `nbr 4` (the common-vertex lemma on
the two sides of `D` and of `e.symm`), so a labelled interior vertex has a label in
`{2,3,7,8,12,…,17}`. The least `k ≥ 1` with `w k` labelled gives a row `(c, k, A)` of
`Tables215.table215`; the arc `A` and the walk `w 1, …, w (k-1)` close to a cycle of
length `k + |A| - 1 ∈ {4, 8, 16}`, contradicting `noU7`. So `L ≥ 10`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2.Geom215

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S2 Erdos64.Planar.HK.S2.Setup5
open Erdos64.Planar.HK.S2.S2C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Decidable facts about the 2.15 table and the labels (checked by the kernel) -/

theorem t215_shape : ∀ r ∈ Tables215.table215, r.2.2 = r.1 :: (r.2.2.tail.dropLast ++ [10]) := by
  decide

theorem t215_walk : ∀ r ∈ Tables215.table215, Tables215.walkE Tables215.edgesS r.2.2 = true := by
  decide

theorem t215_nodup : ∀ r ∈ Tables215.table215, r.2.2.Nodup := by decide

theorem t215_cyc : ∀ r ∈ Tables215.table215,
    r.2.1 + (r.2.2.length - 1) = 4 ∨ r.2.1 + (r.2.2.length - 1) = 8 ∨
      r.2.1 + (r.2.2.length - 1) = 16 := by decide

theorem t215_lab : ∀ r ∈ Tables215.table215, ∀ l ∈ r.2.2, l < 20 := by decide

set_option synthInstance.maxSize 4096 in
theorem t215_keys : ∀ c < 20, ∀ k < 8,
    ((c ∈ [2, 3, 7, 8, 12, 13, 14, 15, 16, 17] ∨ c = 19) ∧ 1 ≤ k ∧ k ≤ 7) →
      ∃ r ∈ Tables215.table215, r.1 = c ∧ r.2.1 = k := by decide

set_option synthInstance.maxSize 4096 in
/-- Off `nbr 0` and `nbr 4`, the labels of `S` lie in `{2,3,7,8,12,…,17}`. -/
theorem t215_E : ∀ c < 20, c ∉ [0, 1, 4, 5, 6, 9, 10, 11, 18, 19] →
    c ∈ [2, 3, 7, 8, 12, 13, 14, 15, 16, 17] := by decide

set_option synthInstance.maxSize 4096 in
theorem t215_Eocc : ∀ c < 20, c ∈ [0, 1, 4, 5, 6, 9, 10, 11, 18, 19] →
    ∃ m < 6, ∃ p < 6, (m = 1 ∨ m = 5) ∧ p < lenOf m ∧ lab m p = c := by decide

/-! ### The arc of a table row, as a walk of `G` -/

section Arc

variable {H : HK.HKData G} {d₀ : G.Dart}

theorem adjE_adjS (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) {a b : ℕ}
    (h : Tables215.adjE Tables215.edgesS a b = true) : G.Adj (W H d₀ a) (W H d₀ b) := by
  simp only [Tables215.adjE, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, h⟩ := h
  have hE := edgesS_adj hP hL e he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hE
    exact hE
  · rw [h1, h2] at hE
    exact hE.symm

theorem chain_walkS (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) :
    ∀ A : List ℕ, Tables215.walkE Tables215.edgesS A = true →
      List.IsChain G.Adj (A.map (W H d₀))
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: l, h => by
    have h' : Tables215.adjE Tables215.edgesS a b = true ∧
        Tables215.walkE Tables215.edgesS (b :: l) = true := by
      simpa [Tables215.walkE] using h
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨adjE_adjS hP hL h'.1, chain_walkS hP hL (b :: l) h'.2⟩

/-- A chain of the mapped range `s, …, s + n - 1`, from the adjacencies of consecutive indices. -/
theorem chain_range_adj {α : Type*} (R : α → α → Prop) (w : ℕ → α) (n : ℕ) :
    ∀ s : ℕ, (∀ t, s ≤ t → t + 1 < s + n → R (w t) (w (t + 1))) →
      List.IsChain R ((List.range' s n).map w) := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s h
    cases n with
    | zero => simp
    | succ m =>
      have ih' := ih (s + 1) (fun t h1 h2 => h t (by omega) (by omega))
      rw [List.range'_succ, List.map_cons, List.range'_succ, List.map_cons]
      rw [List.range'_succ, List.map_cons] at ih'
      exact List.isChain_cons_cons.2 ⟨h s le_rfl (by omega), ih'⟩

end Arc

/-! ### The cycle of a row, for the walk `w` (positions `0, …, k`, base `w 0 = W 10`) -/

section Cycle

variable {H : HK.HKData G} {d₀ : G.Dart}

theorem cycle_row15 (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {L k c : ℕ} (w : ℕ → V) (hk1 : 1 ≤ k) (hkL : k < L)
    (hadj : ∀ t, t < k → G.Adj (w t) (w (t + 1)))
    (hinj : ∀ p q, p < L → q < L → w p = w q → p = q)
    (hw0 : W H d₀ 10 = w 0) (hcW : W H d₀ c = w k)
    (hmin : ∀ t, 1 ≤ t → t < k → ¬ ∃ c', c' < 20 ∧ W H d₀ c' = w t)
    {A B : List ℕ} (hshape : A = c :: (B ++ [10]))
    (hwalk : Tables215.walkE Tables215.edgesS A = true) (hnd : A.Nodup)
    (hlab : ∀ l ∈ A, l < 20)
    (hcyc : k + (A.length - 1) = 4 ∨ k + (A.length - 1) = 8 ∨ k + (A.length - 1) = 16) : False := by
  have hAlen : 2 ≤ A.length := by
    rw [hshape]
    simp only [List.length_cons, List.length_append]
    omega
  have hX : A.map (W H d₀) = W H d₀ c :: (B.map (W H d₀) ++ [W H d₀ 10]) := by
    rw [hshape]
    simp
  have hchainX : List.IsChain G.Adj (A.map (W H d₀)) := chain_walkS hP hL A hwalk
  have hnodX : (A.map (W H d₀)).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy => W_injective_S hP hL (hlab x hx) (hlab y hy) hxy) hnd
  have hlast : (A.map (W H d₀)).getLast? = some (W H d₀ 10) := by
    rw [hX, List.getLast?_cons, List.getLast?_append, List.getLast?_singleton]
    simp
  -- the inner walk `w 1, …, w (k - 1)` and the closing walk `w 1, …, w k`
  have hnodJ : ((List.range' 1 (k - 1)).map w).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy => hinj x y
      (by have := List.mem_range'_1.1 hx; omega) (by have := List.mem_range'_1.1 hy; omega) hxy)
      List.nodup_range'
  have hsplit : (List.range' 1 (k - 1)).map w ++ [w k] = (List.range' 1 k).map w := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, List.range'_concat, List.map_append, List.map_singleton,
      show 1 + 1 * m = m + 1 by omega]
  have hJ : List.IsChain G.Adj ((List.range' 1 k).map w) :=
    chain_range_adj G.Adj w k 1 (fun t _ h2 => hadj t (by omega))
  have hboundary : ∀ x ∈ (A.map (W H d₀)).getLast?,
      ∀ y ∈ ((List.range' 1 k).map w).head?, G.Adj x y := by
    intro x hx y hy
    rw [hlast, Option.mem_def, Option.some.injEq] at hx
    rw [RotationSystem.head?_map_range' w (by omega : 0 < k), Option.mem_def,
      Option.some.injEq] at hy
    rw [← hx, ← hy, hw0]
    exact hadj 0 (by omega)
  have hchainAll : List.IsChain G.Adj
      (A.map (W H d₀) ++ (List.range' 1 k).map w) :=
    List.isChain_append.2 ⟨hchainX, hJ, hboundary⟩
  have hdisj : ∀ a ∈ A.map (W H d₀), ∀ b ∈ (List.range' 1 (k - 1)).map w, a ≠ b := by
    intro a ha b hb hab
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj, hjb⟩ := List.mem_map.1 hb
    obtain ⟨hj1, hj2⟩ := List.mem_range'_1.1 hj
    exact hmin j hj1 (by omega) ⟨l, hlab l hl, hab.trans hjb.symm⟩
  have hnodCyc : (A.map (W H d₀) ++ (List.range' 1 (k - 1)).map w).Nodup :=
    List.nodup_append.2 ⟨hnodX, hnodJ, fun a ha b hb => hdisj a ha b hb⟩
  have hlenCyc : (A.map (W H d₀) ++ (List.range' 1 (k - 1)).map w).length
      = A.length + (k - 1) := by
    simp
  have hcycExt : (A.map (W H d₀) ++ (List.range' 1 (k - 1)).map w) ++ [W H d₀ c] =
      A.map (W H d₀) ++ (List.range' 1 k).map w := by
    rw [List.append_assoc, hcW, hsplit]
  have hcyc' : Erdos64.IsCyc G.Adj (A.map (W H d₀) ++ (List.range' 1 (k - 1)).map w) := by
    refine isCyc_of_isChain (x := W H d₀ c) ?_ hnodCyc ?_ ?_
    · rw [hlenCyc]
      omega
    · rw [hX]
      simp
    · rw [hcycExt]
      exact hchainAll
  have hU : (A.map (W H d₀) ++ (List.range' 1 (k - 1)).map w).length ∈ U7 := by
    rw [hlenCyc]
    simp only [U7, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact H.noU7 _ hcyc' hU

end Cycle

/-! ### The core: the walk along the third face, the least labelled index, and the cycle -/

section Core

variable {H : HK.HKData G} {d₀ : G.Dart}

/-- If `3 ≤ L ≤ 9`, the third face `face (fdart (ed 0) 2).symm` of length `L` is impossible. -/
theorem core215 (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) {L : ℕ}
    (hLf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (ed H d₀ 0) 2).symm) = L) (hL3 : 3 ≤ L) (hL9 : L ≤ 9) :
    False := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : G.Dart, D = H.ρ.fdart (ed H d₀ 0) 2 := ⟨_, rfl⟩
  rw [← hD] at hLf
  obtain ⟨e, he⟩ : ∃ e : G.Dart, e = H.ρ.rot D := ⟨_, rfl⟩
  have hn0 : H.Normal (H.ρ.nbr d₀ 0) := normal_nbr (hL 0 (by norm_num))
  have hn4 : H.Normal (H.ρ.nbr d₀ 4) := normal_nbr (hL 4 (by norm_num))
  -- the two faces at the edge `D`: `nbr 0` and the third face `g`
  have hDf : H.ρ.face D = H.ρ.nbr d₀ 0 := by rw [hD, H.ρ.face_fdart]; rfl
  have hDsnd : D.snd = H.ρ.fvert (ed H d₀ 0) 3 := by
    rw [hD]
    exact H.ρ.snd_fdart (ed H d₀ 0) 2
  have hDfst : D.fst = yv H d₀ 0 := by
    rw [hD]
    exact fvert_ed_two (H := H) (d₀ := d₀) 0
  -- `e = facePerm D.symm` lies on the third face, and the face walk of `e` ends at `D.symm`
  have hecomp : H.ρ.facePerm D.symm = e := by rw [he, H.ρ.facePerm_symm_apply]
  have hfe1 : H.ρ.fdart D.symm 1 = e := hecomp
  have hfaceE : H.ρ.face e = H.ρ.face D.symm := by rw [← hfe1, H.ρ.face_fdart]
  have hLe : H.ρ.faceLen (H.ρ.face e) = L := by rw [hfaceE]; exact hLf
  have hperiod : H.ρ.fdart D.symm L = D.symm := by
    have h := H.ρ.fdart_add_faceLen D.symm 0
    rw [hLf, zero_add] at h
    exact h
  have hfeL : H.ρ.fdart e (L - 1) = D.symm := by
    rw [← hfe1, fdart_fdart (H := H) (d₀ := D.symm) 1 (L - 1), show 1 + (L - 1) = L by omega]
    exact hperiod
  have hbase : H.ρ.fvert e (L - 1) = H.ρ.fvert (ed H d₀ 0) 3 := by
    rw [← hDsnd]
    exact congrArg (fun x : G.Dart => x.fst) hfeL
  have hvert0 : H.ρ.fvert e 0 = yv H d₀ 0 := by
    rw [← hDfst, he]
    exact H.ρ.fst_rot D
  have hvert1 : H.ρ.fvert e 1 = e.snd := H.ρ.fst_facePerm e
  have hefst : e.fst = yv H d₀ 0 := by
    rw [he, H.ρ.fst_rot, hDfst]
  -- the three neighbours of `y 0`: `x 0`, `p^0_0` and `q = p^4_1`
  have hadj_x0 : G.Adj (yv H d₀ 0) (H.ρ.fvert d₀ 0) :=
    (adj_spoke (H := H) (d₀ := d₀) 0).symm
  have hadj_p0 : G.Adj (yv H d₀ 0) (H.ρ.fvert (ed H d₀ 0) 3) := by
    have h := H.ρ.adj_fvert_succ (ed H d₀ 0) 2
    rw [fvert_ed_two] at h
    exact h
  have hm4 : H.ρ.faceLen (H.ρ.face (ed H d₀ 4)) = 5 + 1 := hL 4 (by norm_num)
  have h5 : H.ρ.fvert (ed H d₀ 4) (4 + 1) = yv H d₀ 0 :=
    (fvert_ed_last hm4).trans (yv_add_five hP 0)
  have hadj_q : G.Adj (yv H d₀ 0) (H.ρ.fvert (ed H d₀ 4) 4) := by
    have h := H.ρ.adj_fvert_succ (ed H d₀ 4) 4
    rw [h5] at h
    exact h.symm
  have hs4 : (H.ρ.fdart (ed H d₀ 4) 4).snd = yv H d₀ 0 :=
    (H.ρ.snd_fdart (ed H d₀ 4) 4).trans h5
  -- the labels `0`, `10`, `19` are `x 0`, `p^0_0`, `q`
  have hW0 : W H d₀ 0 = H.ρ.fvert d₀ 0 := W_small (by norm_num)
  have hW10 : W H d₀ 10 = H.ρ.fvert (ed H d₀ 0) 3 := W_p0 (j := 0) (by norm_num)
  have hW19 : W H d₀ 19 = H.ρ.fvert (ed H d₀ 4) 4 := W_p1 (j := 4) (by norm_num)
  have hne_p_q : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert (ed H d₀ 0) 3 := by
    intro h
    have := W_injective_S hP hL (a := 0) (b := 10) (by norm_num) (by norm_num)
      (hW0.trans (h.trans hW10.symm))
    omega
  have hne_p_r : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert (ed H d₀ 4) 4 := by
    intro h
    have := W_injective_S hP hL (a := 0) (b := 19) (by norm_num) (by norm_num)
      (hW0.trans (h.trans hW19.symm))
    omega
  have hne_q_r : H.ρ.fvert (ed H d₀ 0) 3 ≠ H.ρ.fvert (ed H d₀ 4) 4 := by
    intro h
    have := W_injective_S hP hL (a := 10) (b := 19) (by norm_num) (by norm_num)
      (hW10.trans (h.trans hW19.symm))
    omega
  -- the head of `e` is `q`
  have hDrot : D = H.ρ.rot (H.ρ.spoke d₀ 0).symm := by
    have h2 : H.ρ.fdart (ed H d₀ 0) 2 = H.ρ.facePerm (H.ρ.fdart (ed H d₀ 0) 1) :=
      H.ρ.fdart_succ (ed H d₀ 0) 1
    rw [hD, h2, fdart_ed_one, H.ρ.facePerm_apply]
  have hrr : H.ρ.rot (H.ρ.rot D) = (H.ρ.spoke d₀ 0).symm := by
    rw [hDrot, H.ρ.rot_rot_rot H.cubic]
  have hes : e.snd = H.ρ.fvert (ed H d₀ 4) 4 := by
    have hw : G.Adj (yv H d₀ 0) e.snd := by
      have h := e.adj
      rw [hefst] at h
      exact h
    rcases adj_three H.cubic hadj_x0 hadj_p0 hadj_q hne_p_q hne_p_r hne_q_r hw with h | h | h
    · -- `e.snd = x 0` gives `e = (spoke 0).symm = rot (rot D)`, so `rot (rot D) = rot D`
      exfalso
      have hEq : e = (H.ρ.spoke d₀ 0).symm :=
        Dart.ext _ _ (Prod.ext hefst (h.trans (H.ρ.fst_spoke d₀ 0).symm))
      exact H.ρ.rot_ne_self H.cubic (H.ρ.rot D) (hrr.trans (hEq.symm.trans he))
    · -- `e.snd = p^0_0` forces `e = D`, and then `rot D = D`
      exfalso
      have hEq : e = D := Dart.ext _ _ (Prod.ext (hefst.trans hDfst.symm) (h.trans hDsnd.symm))
      exact H.ρ.rot_ne_self H.cubic D (he.symm.trans hEq)
    · exact h
  have hvert1' : H.ρ.fvert e 1 = H.ρ.fvert (ed H d₀ 4) 4 := hvert1.trans hes
  -- the dart `(fdart (ed 4) 4).symm` is `e`
  have hD4 : (H.ρ.fdart (ed H d₀ 4) 4).symm = e :=
    Dart.ext _ _ (Prod.ext (hs4.trans hefst.symm) hes.symm)
  -- the interior positions `2 ≤ j ≤ L - 2` of `e` avoid `nbr 0` and `nbr 4`
  have hN0 : ∀ j, 2 ≤ j → j + 2 ≤ L → H.ρ.fvert e j ∉ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := by
    intro j hj2 hjL hmem
    have hxf : H.ρ.fvert e j ∈ H.ρ.faceVerts (H.ρ.face D) := by
      rw [hDf]
      exact hmem
    have hxg : H.ρ.fvert e j ∈ H.ρ.faceVerts (H.ρ.face D.symm) := by
      rw [← hfaceE]
      exact (H.ρ.mem_faceVerts_iff_exists e _).2 ⟨j, by rw [hLe]; omega, rfl⟩
    rcases H.common_vertex_two_faces D (Or.inl (by rw [hDf]; exact hn0)) hxf hxg with h | h
    · have h0 : H.ρ.fvert e j = H.ρ.fvert e 0 := h.trans (hDfst.trans hvert0.symm)
      have := H.ρ.fvert_injOn e (H.faceCycle _) (by rw [hLe]; omega) (by rw [hLe]; omega) h0
      omega
    · have h1 : H.ρ.fvert e j = H.ρ.fvert e (L - 1) := h.trans (hDsnd.trans hbase.symm)
      have := H.ρ.fvert_injOn e (H.faceCycle _) (by rw [hLe]; omega) (by rw [hLe]; omega) h1
      omega
  have hN4 : ∀ j, 2 ≤ j → j + 2 ≤ L → H.ρ.fvert e j ∉ H.ρ.faceVerts (H.ρ.nbr d₀ 4) := by
    intro j hj2 hjL hmem
    have hxf : H.ρ.fvert e j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (ed H d₀ 4) 4)) := by
      rw [H.ρ.face_fdart]
      exact hmem
    have hxg : H.ρ.fvert e j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (ed H d₀ 4) 4).symm) := by
      rw [hD4]
      exact (H.ρ.mem_faceVerts_iff_exists e _).2 ⟨j, by rw [hLe]; omega, rfl⟩
    rcases H.common_vertex_two_faces (H.ρ.fdart (ed H d₀ 4) 4)
      (Or.inl (by rw [H.ρ.face_fdart]; exact hn4)) hxf hxg with h | h
    · have h1 : H.ρ.fvert e j = H.ρ.fvert e 1 := h.trans hvert1'.symm
      have := H.ρ.fvert_injOn e (H.faceCycle _) (by rw [hLe]; omega) (by rw [hLe]; omega) h1
      omega
    · have h0 : H.ρ.fvert e j = H.ρ.fvert e 0 := h.trans (hs4.trans hvert0.symm)
      have := H.ρ.fvert_injOn e (H.faceCycle _) (by rw [hLe]; omega) (by rw [hLe]; omega) h0
      omega
  -- the walk `w t = fvert e (L - 1 - t)` from the base `W 10`
  obtain ⟨w, hw⟩ : ∃ w : ℕ → V, ∀ t, w t = H.ρ.fvert e (L - 1 - t) :=
    ⟨fun t => H.ρ.fvert e (L - 1 - t), fun t => rfl⟩
  have hw0 : W H d₀ 10 = w 0 := by
    rw [hw, Nat.sub_zero, hbase, hW10]
  have hWend : W H d₀ 19 = w (L - 2) := by
    rw [hw, show L - 1 - (L - 2) = 1 by omega, hW19]
    exact hvert1'.symm
  have hadj : ∀ t, t < L - 2 → G.Adj (w t) (w (t + 1)) := by
    intro t ht
    have h1 := H.ρ.adj_fvert_succ e (L - 2 - t)
    rw [show L - 2 - t + 1 = L - 1 - t by omega] at h1
    rw [hw, hw, show L - 1 - (t + 1) = L - 2 - t by omega]
    exact h1.symm
  have hinj : ∀ p q, p < L → q < L → w p = w q → p = q := by
    intro p q hp hq hpq
    rw [hw, hw] at hpq
    have := H.ρ.fvert_injOn e (H.faceCycle _) (by rw [hLe]; omega) (by rw [hLe]; omega) hpq
    omega
  -- the least `k ≥ 1` such that `w k` is a labelled vertex of `S`
  have hex : ∃ t, 1 ≤ t ∧ ∃ c, c < 20 ∧ W H d₀ c = w t :=
    ⟨L - 2, by omega, 19, by norm_num, hWend⟩
  have hspec := Nat.find_spec hex
  have hmin' := fun t (ht : t < Nat.find hex) => Nat.find_min hex ht
  have hle : Nat.find hex ≤ L - 2 :=
    Nat.find_min' hex ⟨by omega, 19, by norm_num, hWend⟩
  generalize hk : Nat.find hex = k at hspec hmin' hle
  obtain ⟨hk1, c, hc20, hcW⟩ := hspec
  have hmin : ∀ t, 1 ≤ t → t < k → ¬ ∃ c', c' < 20 ∧ W H d₀ c' = w t :=
    fun t ht1 htk hQ => hmin' t htk ⟨ht1, hQ⟩
  have hgood : (c ∈ [2, 3, 7, 8, 12, 13, 14, 15, 16, 17] ∨ c = 19) ∧ 1 ≤ k ∧ k ≤ 7 := by
    refine ⟨?_, hk1, by omega⟩
    by_cases hint : k + 3 ≤ L
    · left
      by_cases hEc : c ∈ [0, 1, 4, 5, 6, 9, 10, 11, 18, 19]
      · exfalso
        obtain ⟨m, _, p, _, hmc, hpl, hlab⟩ := t215_Eocc c hc20 hEc
        have hm' : m = 0 ∨ (1 ≤ m ∧ m ≤ 5) := Or.inr ⟨by omega, by omega⟩
        have hVW : Vt H d₀ m p = W H d₀ c := by
          rw [Vt_eq_W_S hP hL hm' hpl, hlab]
        have hmem := Vt_mem_S hP hL hm' hpl
        have hwk : H.ρ.fvert e (L - 1 - k) = W H d₀ c := (hw k).symm.trans hcW.symm
        rcases hmc with rfl | rfl
        · have hm1 : Vt H d₀ 1 p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := hmem
          apply hN0 (L - 1 - k) (by omega) (by omega)
          rw [hwk, ← hVW]
          exact hm1
        · have hm5 : Vt H d₀ 5 p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 4) := hmem
          apply hN4 (L - 1 - k) (by omega) (by omega)
          rw [hwk, ← hVW]
          exact hm5
      · exact t215_E c hc20 hEc
    · right
      have hkL2 : k = L - 2 := by omega
      have hcW19 : W H d₀ c = W H d₀ 19 := by
        rw [hcW, hWend, hkL2]
      exact W_injective_S hP hL hc20 (by norm_num) hcW19
  obtain ⟨r, hr, hrc, hrk⟩ := t215_keys c hc20 k (by omega) hgood
  have hsh : r.2.2 = c :: (r.2.2.tail.dropLast ++ [10]) := by
    rw [← hrc]
    exact t215_shape r hr
  have hcyc : k + (r.2.2.length - 1) = 4 ∨ k + (r.2.2.length - 1) = 8 ∨
      k + (r.2.2.length - 1) = 16 := by
    rw [← hrk]
    exact t215_cyc r hr
  exact cycle_row15 hP hL w hk1 (show k < L by omega) (fun t ht => hadj t (by omega)) hinj hw0 hcW
    hmin hsh (t215_walk r hr) (t215_nodup r hr) (fun l hl => t215_lab r hr l hl) hcyc

end Core

section Main

variable {H : HK.HKData G} {d₀ : G.Dart}

/-- **[HK] item 2.15 (geometric part, index `0`).** If `|nbr d₀ k| = 6` for `k = 0, …, 4`,
then the third face `face (fdart (ed d₀ 0) 2).symm` at `y 0` (other than `nbr 4` and `nbr 0`)
has length at least `10`. -/
theorem item215 (hP : Pent H d₀) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) :
    10 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.fdart (ed H d₀ 0) 2).symm) := by
  by_contra hlt
  exact core215 hP hL (L := H.ρ.faceLen (H.ρ.face (H.ρ.fdart (ed H d₀ 0) 2).symm)) rfl
    (H.three_le_faceLen _) (by omega)

end Main

end Erdos64.Planar.HK.S2.Geom215
