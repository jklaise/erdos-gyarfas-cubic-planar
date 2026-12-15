/-
Erdős Problem 64 for cubic planar graphs: LcSound, the t6 path rule r = 1 (agent R3P, 2026-12-11): along a path of
single-tag edges through linked vertices all edges lie on one face `U` (the third face at the inner vertices), and
the end edges lie on their common tag face `T ≠ U`, so `T` and `U` would share three vertices.
-/
module

public import Erdos64.Planar.L9.LcT6c

/-!
# The t6 path rule

* `ordP_comm`, `tagsE_comm`, `nbrsV_of_mem`, `verts_of_faceEdge`.
* `tagDart`, `tagFace_eq`, `tagFace_normal`.
* `entry_info`: both classes of a leaf-edge entry are roots with face labels, and the image edge is on the tag face.
* `t6_path_false`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem ordP_comm (a b : ℕ) : ordP a b = ordP b a := by
  unfold ordP
  split_ifs <;> first | rfl | (simp only [Prod.mk.injEq]; omega)

theorem tagsE_comm (ae : List ((ℕ × ℕ) × ℕ)) (a b : ℕ) : tagsE ae a b = tagsE ae b a := by
  unfold tagsE
  rw [ordP_comm]

theorem nbrsV_of_mem {ae : List ((ℕ × ℕ) × ℕ)} {A W g : ℕ} (h : (ordP A W, g) ∈ ae) (hne : A ≠ W) :
    W ∈ nbrsV ae A := by
  unfold nbrsV
  rw [mem_dedupN, List.mem_filterMap]
  refine ⟨_, h, ?_⟩
  unfold ordP
  split_ifs with h1 h2 h3 <;> simp_all

theorem verts_of_faceEdge {F : H.ρ.Face} {u v : V} (h : s(u, v) ∈ H.ρ.faceEdges F) :
    u ∈ H.ρ.faceVerts F ∧ v ∈ H.ρ.faceVerts F := by
  obtain ⟨d, hd, he⟩ := Finset.mem_image.1 h
  have hF := H.ρ.mem_darts.1 hd
  have h1 := H.ρ.fst_mem_faceVerts d
  have h2 := H.ρ.snd_mem_faceVerts d
  rw [hF] at h1 h2
  have he' : s(d.fst, d.snd) = s(u, v) := he
  rcases Sym2.eq_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩
  · rw [e1] at h1
    rw [e2] at h2
    exact ⟨h2, h1⟩

/-- The dart of the face of a tag. -/
noncomputable def tagDart (Rl : LmReal H m) (t : ℕ) : G.Dart := if t = 0 then Rl.D else Rl.Df (t - 1)

theorem tagFace_eq (Rl : LmReal H m) (t : ℕ) : tagFace Rl t = H.ρ.face (tagDart Rl t) := by
  unfold tagFace tagDart
  split_ifs <;> rfl

theorem tagFace_normal (Rl : LmReal H m) {t : ℕ} (ht : t = 0 ∨ t - 1 < m.faces.length) :
    H.ρ.face (tagDart Rl t) ∉ H.exc := by
  unfold tagDart
  split_ifs with h
  · exact Rl.hnormf
  · rcases ht with ht | ht
    · exact absurd ht h
    · exact Rl.hnorm _ ht

/-- **Both classes of a leaf-edge entry.** -/
theorem entry_info (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {s : PS} (hs : SInv Rl s) {A B g : ℕ} (ht : (ordP A B, g) ∈ leafEdges m s) :
    FaceMem m s A ∧ FaceMem m s B ∧ (g = 0 ∨ g - 1 < m.faces.length) ∧
      s(Rl.psi A, Rl.psi B) ∈ H.ρ.faceEdges (tagFace Rl g) := by
  obtain ⟨A', B', he, fA, fB, -, -, -, -, hv, hedge⟩ := leafEdge_sound Rl hwf hwb hwc hs ht
  rcases ordP_eq he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2] at hedge
    rw [← e1] at fA
    rw [← e2] at fB
    exact ⟨fA, fB, hv, hedge⟩
  · rw [← e1, ← e2, Sym2.eq_swap] at hedge
    rw [← e1] at fB
    rw [← e2] at fA
    exact ⟨fB, fA, hv, hedge⟩

theorem fmem_root {Rl : LmReal H m} (hwb : lmWB m = true) {s : PS} (hs : SInv Rl s) {A : ℕ} (h : FaceMem m s A) :
    fnd s A = A := by
  obtain ⟨i, hi, x, hx, rfl⟩ := h
  exact hs.fnd_fnd (lab_lt hwb hx)

/-- **No t6 path leaf at a complete node.** -/
theorem t6_path_false (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {pre : Prep} {k : ℕ} {s : PS} (h : TInv Rl k s) (hX : XInv m pre s) (hk : m.order.length ≤ k)
    (vs d : List ℕ) : t6Ok m s 1 vs d = false := by
  rw [Bool.eq_false_iff]
  intro ht
  unfold t6Ok at ht
  simp only [beq_self_eq_true, if_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨hn3, hnd⟩, hone⟩, hlink⟩, hends⟩ := ht
  have hs := h.sinv
  set Xs := vs.map (fnd s) with hXs
  set n := Xs.length with hn
  have hXn := nodupN_nodup hnd
  -- the single tags of the path edges
  have hg : ∀ t < n - 1, ∃ g, tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0) = [g] ∧
      oneTag (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0) = some g := fun t ht => oneTag_spec (hone t ht)
  have hinfo : ∀ t < n - 1, ∀ g, tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0) = [g] →
      FaceMem m s (Xs.getD t 0) ∧ FaceMem m s (Xs.getD (t + 1) 0) ∧ (g = 0 ∨ g - 1 < m.faces.length) ∧
        s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD (t + 1) 0)) ∈ H.ρ.faceEdges (tagFace Rl g) := by
    intro t ht g hg'
    have hm : g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0) := by rw [hg']; simp
    exact entry_info Rl hwf hwb hwc hs (mem_tagsE.1 hm)
  have hdist : ∀ a < n, ∀ b < n, a ≠ b → FaceMem m s (Xs.getD a 0) → FaceMem m s (Xs.getD b 0) →
      Rl.psi (Xs.getD a 0) ≠ Rl.psi (Xs.getD b 0) := by
    intro a ha b hb hab fa fb e
    exact hab (getD_inj_of_nodup hXn ha hb (psi_inj_leaf Rl hwb h hk fa fb e))
  -- the third face at an inner vertex
  have hthird : ∀ t, 1 ≤ t → t ≤ n - 2 → ∃ dC : G.Dart,
      s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD (t - 1) 0)) ∈ H.ρ.faceEdges (H.ρ.face dC) ∧
      s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD (t + 1) 0)) ∈ H.ρ.faceEdges (H.ρ.face dC) ∧
      (∀ g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t - 1) 0), tagFace Rl g ≠ H.ρ.face dC) ∧
      (∀ g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0), tagFace Rl g ≠ H.ρ.face dC) := by
    intro t ht1 ht2
    obtain ⟨g1, hg1, -⟩ := hg (t - 1) (by omega)
    obtain ⟨g2, hg2, -⟩ := hg t (by omega)
    rw [show t - 1 + 1 = t by omega] at hg1
    obtain ⟨ft, -, -, -⟩ := hinfo t (by omega) g2 hg2
    have hm1 : g1 ∈ tagsE (leafEdges m s) (Xs.getD (t - 1) 0) (Xs.getD t 0) := by rw [hg1]; simp
    have hm2 : g2 ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0) := by rw [hg2]; simp
    rw [tagsE_comm] at hm1
    have ne1 : Xs.getD t 0 ≠ Xs.getD (t - 1) 0 := fun e =>
      absurd (getD_inj_of_nodup hXn (by omega) (by omega) e) (by omega)
    have ne2 : Xs.getD t 0 ≠ Xs.getD (t + 1) 0 := fun e =>
      absurd (getD_inj_of_nodup hXn (by omega) (by omega) e) (by omega)
    have n1 := nbrsV_of_mem (mem_tagsE.1 hm1) ne1
    have n2 := nbrsV_of_mem (mem_tagsE.1 hm2) ne2
    have ne12 : Xs.getD (t - 1) 0 ≠ Xs.getD (t + 1) 0 := fun e =>
      absurd (getD_inj_of_nodup hXn (by omega) (by omega) e) (by omega)
    have o1 : (tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t - 1) 0)).length = 1 := by
      rw [tagsE_comm, hg1]; rfl
    have o2 : (tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0)).length = 1 := by
      rw [hg2]; rfl
    have hl := hlink (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hl
    obtain ⟨dC, -, e1, e2, n1', n2', -⟩ :=
      linked_third Rl hwf hwb hwc h hX hk (fmem_root hwb hs ft) hl n1 n2 ne12 o1 o2
    exact ⟨dC, e1, e2, n1', n2'⟩
  -- all path edges on the third face of vertex 1
  obtain ⟨dU, e10, e12, t10, t12⟩ := hthird 1 le_rfl (by omega)
  have S : ∀ t, t ≤ n - 2 → s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD (t + 1) 0)) ∈ H.ρ.faceEdges (H.ρ.face dU) ∧
      ∀ g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0), tagFace Rl g ≠ H.ρ.face dU := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, fun g hg' => t10 g (by rw [tagsE_comm]; exact hg')⟩
      rw [Sym2.eq_swap]
      exact e10
    | succ t ih =>
      intro ht
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · exact ⟨e12, t12⟩
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨dC, f1, f2, g1', g2'⟩ := hthird (t + 1) (by omega) (by omega)
      rw [show t + 1 - 1 = t by omega] at f1 g1'
      obtain ⟨gt, hgt, -⟩ := hg t (by omega)
      have hmt : gt ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (t + 1) 0) := by rw [hgt]; simp
      obtain ⟨-, -, -, et⟩ := hinfo t (by omega) gt hgt
      have hgU := ih2 gt hmt
      have hgC := g1' gt (by rw [tagsE_comm]; exact hmt)
      rw [Sym2.eq_swap] at f1
      have hUC : H.ρ.face dC = H.ρ.face dU := by
        by_contra hne
        rcases edge_two_faces ih1 f1 et (Ne.symm hne) with e | e
        · exact hgU e
        · exact hgC e
      rw [hUC] at f2 g2'
      exact ⟨f2, g2'⟩
  -- the end edges and their common tag face
  obtain ⟨g0, hg0, ho0⟩ := hg 0 (by omega)
  simp only [Nat.zero_add] at hg0 ho0
  obtain ⟨gl, hgl, hol⟩ := hg (n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hgl hol
  rw [ho0, hol, Option.some.injEq] at hends
  obtain ⟨f0, f1', v0, et0⟩ := hinfo 0 (by omega) g0 hg0
  obtain ⟨-, fl, -, etl⟩ := hinfo (n - 2) (by omega) gl (by rw [show n - 2 + 1 = n - 1 by omega]; exact hgl)
  rw [show n - 2 + 1 = n - 1 by omega] at etl fl
  rw [← hends] at etl
  obtain ⟨S0e, S0t⟩ := S 0 (by omega)
  obtain ⟨Sle, -⟩ := S (n - 2) le_rfl
  rw [show n - 2 + 1 = n - 1 by omega] at Sle
  have hT : tagFace Rl g0 ≠ H.ρ.face dU := S0t g0 (by rw [hg0]; simp)
  rw [tagFace_eq] at hT et0 etl
  obtain ⟨a0T, a1T⟩ := verts_of_faceEdge et0
  obtain ⟨a0U, a1U⟩ := verts_of_faceEdge S0e
  obtain ⟨-, alT⟩ := verts_of_faceEdge etl
  obtain ⟨-, alU⟩ := verts_of_faceEdge Sle
  have d01 := hdist 0 (by omega) 1 (by omega) (by omega) f0 f1'
  rcases common_two_d (tagDart Rl g0) dU hT (tagFace_normal Rl v0) a0T a0U a1T a1U d01 alT alU with e | e
  · exact hdist (n - 1) (by omega) 0 (by omega) (by omega) fl f0 e
  · exact hdist (n - 1) (by omega) 1 (by omega) (by omega) fl f1' e

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.t6_path_false
