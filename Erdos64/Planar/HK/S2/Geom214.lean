/-
Erdős Problem 64 for cubic planar graphs: the geometric part of [HK] item 2.14 (a `(6,6,6,6,k)`-face has
`k = 6` or `k ≥ 10`). Track H2b3; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, item 2.14.
The abstract certificate table is `Tables.table214` (`Item214.lean`); the labelled vertices and their
distinctness are `S2C.lean`.
-/
module

public import Erdos64.Planar.HK.S2.S2C

/-!
# Item 2.14: the walk, the least index, and the cycle

Let `f` be the 5-face, with the six-faces `nbr d₀ k` (`1 ≤ k ≤ 4`), and let `L = |nbr d₀ 0|` with `L = 7` or `9`
(`6` and `8` are excluded: `6 ≤ L` by `six_le_nbr`, and `8 ∈ U7`). The face `nbr d₀ 0` has the walk
`P j = fvert (ed d₀ 0) j`: `x 1, x 0, y 0` at `0, 1, 2`, `y 1` at `L - 1`.

The interior positions `3 ≤ j ≤ L - 2` are not on `f`, `nbr 1`, `nbr 4`. The least `k ≥ 1` such that `P (2 + k)` is
a labelled vertex of `S′` has its label `c` with `c ∈ {8,14,15,16,17}` (interior) or `c = 6` (`k = L - 3`).
The table row `(c, k, A)` (`Tables.table214`) gives a path `A` of `S′` from `c` to `5 = y 0` with `k + |A| - 1 ∈ {4,8,16}`.
The arc `A` and the walk `P 3, …, P (k + 1)` close to a cycle of length `k + |A| - 1`, contradicting `noU7`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2.Geom214

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S2 Erdos64.Planar.HK.S2.Setup5
open Erdos64.Planar.HK.S2.S2C

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Decidable facts about the 2.14 table and the labels (checked by the kernel) -/

theorem t214_shape : ∀ r ∈ Tables.table214, r.2.2 = r.1 :: (r.2.2.tail.dropLast ++ [5]) := by
  decide

theorem t214_walk : ∀ r ∈ Tables.table214, Tables.walkE Tables.edgesSp r.2.2 = true := by decide

theorem t214_nodup : ∀ r ∈ Tables.table214, r.2.2.Nodup := by decide

theorem t214_len : ∀ r ∈ Tables.table214, 2 ≤ r.2.2.length := by decide

theorem t214_cyc : ∀ r ∈ Tables.table214,
    r.2.1 + (r.2.2.length - 1) = 4 ∨ r.2.1 + (r.2.2.length - 1) = 8 ∨
      r.2.1 + (r.2.2.length - 1) = 16 := by decide

theorem t214_lab : ∀ r ∈ Tables.table214, ∀ l ∈ r.2.2, l < 20 ∧ l ≠ 10 ∧ l ≠ 11 := by decide

set_option synthInstance.maxSize 4096 in
theorem t214_keys : ∀ c < 20, ∀ k < 7,
    ((c = 8 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17) ∧ 1 ≤ k ∧ k ≤ 5) ∨ (c = 6 ∧ 4 ≤ k ∧ k ≤ 6) →
      ∃ r ∈ Tables.table214, r.1 = c ∧ r.2.1 = k := by decide

set_option synthInstance.maxSize 4096 in
/-- The labels of `S′` that occur on the faces `f`, `nbr 1`, `nbr 4` (the labels `0..7, 9, 12, 13, 18, 19`). -/
theorem t_E : ∀ c < 20, c ≠ 10 → c ≠ 11 → c ∉ [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 18, 19] →
    c = 8 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 := by decide

theorem t_Eocc : ∀ c < 20, c ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 18, 19] →
    ∃ m < 6, ∃ p < 6, (m = 0 ∨ m = 2 ∨ m = 5) ∧ p < lenOf m ∧ lab m p = c := by decide

/-! ### The arc of a table row, as a walk of `G` -/

section Arc

variable {H : HK.HKData G} {d₀ : G.Dart}

theorem adjE_adj (hP : Pent H d₀)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) {a b : ℕ}
    (h : Tables.adjE Tables.edgesSp a b = true) : G.Adj (W H d₀ a) (W H d₀ b) := by
  simp only [Tables.adjE, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, h⟩ := h
  have hE := edgesSp_adj hP hL e he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hE
    exact hE
  · rw [h1, h2] at hE
    exact hE.symm

theorem chain_walkSp (hP : Pent H d₀)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) :
    ∀ A : List ℕ, Tables.walkE Tables.edgesSp A = true →
      List.IsChain G.Adj (A.map (W H d₀))
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: l, h => by
    have h' : Tables.adjE Tables.edgesSp a b = true ∧
        Tables.walkE Tables.edgesSp (b :: l) = true := by
      simpa [Tables.walkE] using h
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨adjE_adj hP hL h'.1, chain_walkSp hP hL (b :: l) h'.2⟩

end Arc

section Cycle

variable {H : HK.HKData G} {d₀ : G.Dart}

/-- The row contradiction: an arc `A = c :: (B ++ [5])` of `S′` and the walk `P 3, …, P (k + 1)` close to a
cycle of length `k + |A| - 1 ∈ {4, 8, 16}`, which contradicts `noU7`. -/
theorem row_contra (hP : Pent H d₀)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6)
    {L k c : ℕ} (hLface : H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = L) (hk1 : 1 ≤ k) (hkL : k + 3 ≤ L)
    (hcW : W H d₀ c = H.ρ.fvert (ed H d₀ 0) (2 + k))
    (hmin : ∀ t, 1 ≤ t → t < k → ¬ ∃ c', c' < 20 ∧ c' ≠ 10 ∧ c' ≠ 11 ∧
      W H d₀ c' = H.ρ.fvert (ed H d₀ 0) (2 + t))
    {A B : List ℕ} (hshape : A = c :: (B ++ [5]))
    (hwalk : Tables.walkE Tables.edgesSp A = true) (hnd : A.Nodup)
    (hlab : ∀ l ∈ A, l < 20 ∧ l ≠ 10 ∧ l ≠ 11)
    (hcyc : k + (A.length - 1) = 4 ∨ k + (A.length - 1) = 8 ∨ k + (A.length - 1) = 16) : False := by
  have hAlen : A.length = B.length + 2 := by
    rw [hshape]
    simp
  have hX : A.map (W H d₀) = W H d₀ c :: (B.map (W H d₀) ++ [W H d₀ 5]) := by
    rw [hshape]
    simp
  have hW5 : W H d₀ 5 = H.ρ.fvert (ed H d₀ 0) 2 := by
    rw [fvert_ed_two]
    exact W_y hP hL (i := 0) (by norm_num)
  have hchainX : List.IsChain G.Adj (A.map (W H d₀)) := chain_walkSp hP hL A hwalk
  have hnodX : (A.map (W H d₀)).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy =>
      W_injective_Sp hP hL (hlab x hx).1 (hlab x hx).2.1 (hlab x hx).2.2
        (hlab y hy).1 (hlab y hy).2.1 (hlab y hy).2.2 hxy) hnd
  have hlast : (A.map (W H d₀)).getLast? = some (W H d₀ 5) := by
    rw [hX, List.getLast?_cons, List.getLast?_append, List.getLast?_singleton]
    simp
  -- the inner walk `P 3, …, P (k + 1)` and the closing walk `P 3, …, P (k + 2)`
  have hnodJ : ((List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0))).Nodup :=
    H.ρ.nodup_map_fvert_range' (ed H d₀ 0) (H.faceCycle _) (by rw [hLface]; omega)
  have hsplit : (List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0)) ++
      [H.ρ.fvert (ed H d₀ 0) (2 + k)] = (List.range' 3 k).map (H.ρ.fvert (ed H d₀ 0)) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, List.range'_concat, List.map_append, List.map_singleton,
      show 2 + (m + 1) = 3 + 1 * m by omega]
  have hJ : List.IsChain G.Adj ((List.range' 3 k).map (H.ρ.fvert (ed H d₀ 0))) :=
    H.ρ.isChain_map_fvert_range' (ed H d₀ 0) 3 k
  have hboundary : ∀ x ∈ (A.map (W H d₀)).getLast?,
      ∀ y ∈ ((List.range' 3 k).map (H.ρ.fvert (ed H d₀ 0))).head?, G.Adj x y := by
    intro x hx y hy
    rw [hlast, Option.mem_def, Option.some.injEq] at hx
    rw [RotationSystem.head?_map_range' _ (by omega : 0 < k), Option.mem_def,
      Option.some.injEq] at hy
    rw [← hx, ← hy, hW5]
    exact H.ρ.adj_fvert_succ (ed H d₀ 0) 2
  have hchainAll : List.IsChain G.Adj
      (A.map (W H d₀) ++ (List.range' 3 k).map (H.ρ.fvert (ed H d₀ 0))) :=
    List.isChain_append.2 ⟨hchainX, hJ, hboundary⟩
  -- the cycle is the arc followed by the inner walk
  have hdisj : ∀ a ∈ A.map (W H d₀), ∀ b ∈ (List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0)),
      a ≠ b := by
    intro a ha b hb hab
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj3, hjk, hjb⟩ := (H.ρ.mem_map_fvert_range' (ed H d₀ 0)).1 hb
    refine hmin (j - 2) (by omega) (by omega)
      ⟨l, (hlab l hl).1, (hlab l hl).2.1, (hlab l hl).2.2, ?_⟩
    rw [show 2 + (j - 2) = j by omega]
    exact hab.trans hjb.symm
  have hnodCyc : (A.map (W H d₀) ++ (List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0))).Nodup :=
    List.nodup_append.2 ⟨hnodX, hnodJ, fun a ha b hb => hdisj a ha b hb⟩
  have hlenCyc : (A.map (W H d₀) ++ (List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0))).length
      = A.length + (k - 1) := by
    simp
  have hcycExt : (A.map (W H d₀) ++ (List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0))) ++
      [W H d₀ c] = A.map (W H d₀) ++ (List.range' 3 k).map (H.ρ.fvert (ed H d₀ 0)) := by
    rw [List.append_assoc, hcW, hsplit]
  have hcyc' : Erdos64.IsCyc G.Adj
      (A.map (W H d₀) ++ (List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0))) := by
    refine isCyc_of_isChain (x := W H d₀ c) ?_ hnodCyc ?_ ?_
    · rw [hlenCyc]
      omega
    · rw [hX]
      simp
    · rw [hcycExt]
      exact hchainAll
  have hU : (A.map (W H d₀) ++ (List.range' 3 (k - 1)).map (H.ρ.fvert (ed H d₀ 0))).length ∈ U7 := by
    rw [hlenCyc]
    simp only [U7, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact H.noU7 _ hcyc' hU

end Cycle

section Core

variable {H : HK.HKData G} {d₀ : G.Dart}

/-- The core of 2.14: `|nbr d₀ 0| ∈ {7, 9}` is impossible. -/
theorem core214 (hP : Pent H d₀)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) {L : ℕ}
    (hLf : H.ρ.faceLen (H.ρ.nbr d₀ 0) = L) (hLc : L = 7 ∨ L = 9) : False := by
  classical
  have hLface : H.ρ.faceLen (H.ρ.face (ed H d₀ 0)) = L := hLf
  have hn0 : H.Normal (H.ρ.nbr d₀ 0) := H.normal_of_faceLen_le (by rw [hLf]; omega)
  have hpos : ∀ j, j < L → H.ρ.fvert (ed H d₀ 0) j ∈ H.ρ.faceVerts (H.ρ.nbr d₀ 0) := fun j hj =>
    (H.ρ.mem_faceVerts_iff_exists (ed H d₀ 0) _).2 ⟨j, by rw [hLface]; exact hj, rfl⟩
  have hinj : ∀ p q, p < L → q < L →
      H.ρ.fvert (ed H d₀ 0) p = H.ρ.fvert (ed H d₀ 0) q → p = q := fun p q hp hq e =>
    H.ρ.fvert_injOn (ed H d₀ 0) (H.faceCycle _) (by rw [hLface]; exact hp)
      (by rw [hLface]; exact hq) e
  have hyL : H.ρ.fvert (ed H d₀ 0) (L - 1) = yv H d₀ 1 :=
    fvert_ed_last (by rw [hLface]; omega)
  -- the interior positions avoid `f`, `nbr 1` and `nbr 4`
  have hF : ∀ p, 3 ≤ p → p < L → H.ρ.fvert (ed H d₀ 0) p ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro p hp3 hpL hmem
    rcases inter_F_nbr hP 0 hmem (hpos p hpL) with e | e
    · have e' : H.ρ.fvert (ed H d₀ 0) p = H.ρ.fvert (ed H d₀ 0) 1 := by
        rw [fvert_ed_one]
        exact e
      have := hinj p 1 hpL (by omega) e'
      omega
    · have e' : H.ρ.fvert (ed H d₀ 0) p = H.ρ.fvert (ed H d₀ 0) 0 := by
        rw [fvert_ed_zero]
        exact e
      have := hinj p 0 hpL (by omega) e'
      omega
  have hN1 : ∀ p, 3 ≤ p → p + 2 ≤ L →
      H.ρ.fvert (ed H d₀ 0) p ∉ H.ρ.faceVerts (H.ρ.nbr d₀ (0 + 1)) := by
    intro p hp3 hpL2 hmem
    rcases inter_nbr_succ 0 (Or.inl hn0) (hpos p (by omega)) hmem with e | e
    · have e' : H.ρ.fvert (ed H d₀ 0) p = H.ρ.fvert (ed H d₀ 0) 0 := by
        rw [fvert_ed_zero]
        exact e
      have := hinj p 0 (by omega) (by omega) e'
      omega
    · have e' : H.ρ.fvert (ed H d₀ 0) p = H.ρ.fvert (ed H d₀ 0) (L - 1) := by
        rw [hyL]
        exact e
      have := hinj p (L - 1) (by omega) (by omega) e'
      omega
  have hN4 : ∀ p, 3 ≤ p → p + 2 ≤ L →
      H.ρ.fvert (ed H d₀ 0) p ∉ H.ρ.faceVerts (H.ρ.nbr d₀ 4) := by
    intro p hp3 hpL2 hmem
    have hw' : H.ρ.fvert (ed H d₀ 0) p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ (4 + 1)) := by
      rw [show (4 : ℕ) + 1 = 0 + 5 from rfl, nbr_add_five hP]
      exact hpos p (by omega)
    rcases inter_nbr_succ 4 (Or.inl (normal_nbr (hL 4 (by norm_num) (by norm_num)))) hmem hw'
      with e | e
    · have h5 : H.ρ.fvert d₀ (4 + 1) = H.ρ.fvert d₀ 0 := fvert_add_five hP 0
      have e' : H.ρ.fvert (ed H d₀ 0) p = H.ρ.fvert (ed H d₀ 0) 1 := by
        rw [fvert_ed_one]
        exact e.trans h5
      have := hinj p 1 (by omega) (by omega) e'
      omega
    · have h5 : yv H d₀ (4 + 1) = yv H d₀ 0 := yv_add_five hP 0
      have e' : H.ρ.fvert (ed H d₀ 0) p = H.ρ.fvert (ed H d₀ 0) 2 := by
        rw [fvert_ed_two]
        exact e.trans h5
      have := hinj p 2 (by omega) (by omega) e'
      omega
  -- the least index `k` of a walk vertex that is a labelled vertex of `S′`
  have hW6 : W H d₀ 6 = H.ρ.fvert (ed H d₀ 0) (2 + (L - 3)) := by
    rw [show 2 + (L - 3) = L - 1 by omega, hyL]
    exact W_y hP hL (i := 1) (by norm_num)
  have hex : ∃ t, 1 ≤ t ∧ ∃ c, c < 20 ∧ c ≠ 10 ∧ c ≠ 11 ∧
      W H d₀ c = H.ρ.fvert (ed H d₀ 0) (2 + t) :=
    ⟨L - 3, by omega, 6, by norm_num, by norm_num, by norm_num, hW6⟩
  have hspec := Nat.find_spec hex
  have hmin' := fun t (ht : t < Nat.find hex) => Nat.find_min hex ht
  have hle : Nat.find hex ≤ L - 3 :=
    Nat.find_min' hex ⟨by omega, 6, by norm_num, by norm_num, by norm_num, hW6⟩
  generalize hk : Nat.find hex = k at hspec hmin' hle
  obtain ⟨hk1, c, hc20, hc10, hc11, hcW⟩ := hspec
  have hmin : ∀ t, 1 ≤ t → t < k → ¬ ∃ c', c' < 20 ∧ c' ≠ 10 ∧ c' ≠ 11 ∧
      W H d₀ c' = H.ρ.fvert (ed H d₀ 0) (2 + t) := fun t ht1 htk hQ =>
    hmin' t htk ⟨ht1, hQ⟩
  have hgood : ((c = 8 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17) ∧ 1 ≤ k ∧ k ≤ 5) ∨
      (c = 6 ∧ 4 ≤ k ∧ k ≤ 6) := by
    by_cases hint : k + 4 ≤ L
    · left
      refine ⟨?_, hk1, by omega⟩
      by_cases hEc : c ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 18, 19]
      · exfalso
        obtain ⟨m, hm6, p, hp6, hmc, hpl, hlab⟩ := t_Eocc c hc20 hEc
        rcases hmc with rfl | rfl | rfl
        · have e : Vt H d₀ 0 p = H.ρ.fvert (ed H d₀ 0) (2 + k) := by
            rw [Vt_eq_W hP hL (Or.inl rfl) hpl, hlab, hcW]
          exact hF (2 + k) (by omega) (by omega)
            (by rw [← e]; exact Vt_mem hP hL (Or.inl rfl) hpl)
        · have e : Vt H d₀ 2 p = H.ρ.fvert (ed H d₀ 0) (2 + k) := by
            rw [Vt_eq_W hP hL (Or.inr ⟨by norm_num, by norm_num⟩) hpl, hlab, hcW]
          exact hN1 (2 + k) (by omega) (by omega)
            (by rw [← e]; exact Vt_mem hP hL (Or.inr ⟨by norm_num, by norm_num⟩) hpl)
        · have e : Vt H d₀ 5 p = H.ρ.fvert (ed H d₀ 0) (2 + k) := by
            rw [Vt_eq_W hP hL (Or.inr ⟨by norm_num, by norm_num⟩) hpl, hlab, hcW]
          exact hN4 (2 + k) (by omega) (by omega)
            (by rw [← e]; exact Vt_mem hP hL (Or.inr ⟨by norm_num, by norm_num⟩) hpl)
      · exact t_E c hc20 hc10 hc11 hEc
    · right
      have hkL : k + 3 = L := by omega
      have hcw6 : W H d₀ c = W H d₀ 6 := by
        rw [hcW, hW6]
        congr 1
        omega
      have hc6 : c = 6 := W_injective_Sp hP hL hc20 hc10 hc11 (by norm_num) (by norm_num)
        (by norm_num) hcw6
      exact ⟨hc6, by omega, by omega⟩
  obtain ⟨r, hr, hrc, hrk⟩ := t214_keys c hc20 k (by omega) hgood
  have hsh : r.2.2 = c :: (r.2.2.tail.dropLast ++ [5]) := by
    rw [← hrc]
    exact t214_shape r hr
  have hcyc : k + (r.2.2.length - 1) = 4 ∨ k + (r.2.2.length - 1) = 8 ∨
      k + (r.2.2.length - 1) = 16 := by
    rw [← hrk]
    exact t214_cyc r hr
  exact row_contra hP hL hLface hk1 (by omega) hcW hmin hsh (t214_walk r hr) (t214_nodup r hr)
    (fun l hl => t214_lab r hr l hl) hcyc

end Core

section Main

variable {H : HK.HKData G} {d₀ : G.Dart}

/-- **[HK] item 2.14 (geometric part).** If `|nbr d₀ k| = 6` for `k = 1..4`, then `|nbr d₀ 0| = 6` or
`|nbr d₀ 0| ≥ 10`. -/
theorem item214 (hP : Pent H d₀)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 6) :
    H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6 ∨ 10 ≤ H.ρ.faceLen (H.ρ.nbr d₀ 0) := by
  have h6 := six_le_nbr hP 0
  have hU := H.faceLen_notMem_U7 (H.ρ.nbr d₀ 0)
  by_cases h10 : 10 ≤ H.ρ.faceLen (H.ρ.nbr d₀ 0)
  · exact Or.inr h10
  by_cases h6' : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6
  · exact Or.inl h6'
  exfalso
  have hne8 : H.ρ.faceLen (H.ρ.nbr d₀ 0) ≠ 8 := by
    intro e
    apply hU
    rw [e]
    simp [U7]
  rcases (show H.ρ.faceLen (H.ρ.nbr d₀ 0) = 7 ∨ H.ρ.faceLen (H.ρ.nbr d₀ 0) = 9 by omega) with h | h
  · exact core214 hP hL (L := H.ρ.faceLen (H.ρ.nbr d₀ 0)) rfl (Or.inl h)
  · exact core214 hP hL (L := H.ρ.faceLen (H.ρ.nbr d₀ 0)) rfl (Or.inr h)

end Main

end Erdos64.Planar.HK.S2.Geom214
