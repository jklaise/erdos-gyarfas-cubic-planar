/-
Erdős Problem 64 for cubic planar graphs: at length 18 at most one face of length 9 is next to `f`, and at most two
clusters of a path-disjoint family have a 9-face at an end (row R9c') (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M19Row

/-!
# Row R9c' at length 18

* `nine18_idx`, `nine18_face`: at `|f| = 18` the faces across two edges of `f` are not both 9-faces unless they are the
  same face: two adjacent 9-faces close a 16-cycle (`not_faceAdj_of_sum`, `9 + 9 = 2 + 2^4`); two non-adjacent
  9-faces and `f` form a tree of faces with `18 + 9 + 9 = 2·2 + 2^5` (`item22_one`).
* `Flank9 c`: the face across the edge before the path of `c`, or after it, has length 9.
* `flank9_card18`: in a path-disjoint family at `|f| = 18` at most two clusters satisfy `Flank9`. Their 9-faces are
  the one 9-face `g` next to `f`; each such cluster has a path vertex on the edge of `g` on `f`
  (`common_vertex_two_faces`); the paths are disjoint and that edge has two ends.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cluster has a 9-face at an end: the face across the edge before its path or after it has length 9. -/
def Flank9 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : Prop :=
  H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 9 ∨ H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) = 9

/-- **At most one 9-face next to a face of length 18** (index form). -/
theorem nine18_idx (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 18) {i j : ℕ} (hi : i < 18)
    (hj : j < 18) (h1 : H.ρ.faceLen (H.ρ.nbr D i) = 9) (h2 : H.ρ.faceLen (H.ρ.nbr D j) = 9) : i = j := by
  by_contra hij
  have hn : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have hne : H.ρ.nbr D i ≠ H.ρ.nbr D j := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact R10F.nbr_ne_of_lt H D (by omega) hn h (by omega)
    · exact (R10F.nbr_ne_of_lt H D (by omega) hn h (by omega)).symm
  by_cases hadj : H.FaceAdj (H.ρ.nbr D j) (H.ρ.nbr D i)
  · exact H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _ hne.symm (by norm_num [h1, h2]) hadj
  · let F : ℕ → H.ρ.Face := fun k => if k = 0 then H.ρ.face D else if k = 1 then H.ρ.nbr D i else H.ρ.nbr D j
    have hfi : H.ρ.face D ≠ H.ρ.nbr D i := S12.nbr_ne_face' H D i
    have hfj : H.ρ.face D ≠ H.ρ.nbr D j := S12.nbr_ne_face' H D j
    have hinj : ∀ a ≤ 2, ∀ b ≤ 2, F a = F b → a = b := by
      intro a ha b hb hab
      interval_cases a <;> interval_cases b
      all_goals first
        | rfl
        | exact absurd hab hfi
        | exact absurd hab.symm hfi
        | exact absurd hab hfj
        | exact absurd hab.symm hfj
        | exact absurd hab hne
        | exact absurd hab.symm hne
    have htree : ∀ a, 1 ≤ a → a ≤ 2 → ∃! b, b < a ∧ H.FaceAdj (F a) (F b) := by
      intro a h1a ha2
      interval_cases a
      · refine ⟨0, ⟨by norm_num, S12.faceAdj_nbr H D i⟩, fun b hb => ?_⟩
        have := hb.1
        omega
      · refine ⟨0, ⟨by norm_num, S12.faceAdj_nbr H D j⟩, fun b hb => ?_⟩
        obtain ⟨hb2, hbadj⟩ := hb
        interval_cases b
        · rfl
        · exact absurd hbadj hadj
    apply H.item22_one 2 5 (by norm_num) (by norm_num) F hinj htree
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    show H.ρ.faceLen (H.ρ.face D) + H.ρ.faceLen (H.ρ.nbr D i) + H.ρ.faceLen (H.ρ.nbr D j) = 2 * 2 + 2 ^ 5
    norm_num [hf, h1, h2]

/-- **At most one 9-face next to a face of length 18** (face form): two darts of the face whose reverse faces have
length 9 have the same reverse face. -/
theorem nine18_face (H : HK.HKData G) (d1 d2 : G.Dart) (hface : H.ρ.face d2 = H.ρ.face d1)
    (hf : H.ρ.faceLen (H.ρ.face d1) = 18) (h1 : H.ρ.faceLen (H.ρ.face d1.symm) = 9)
    (h2 : H.ρ.faceLen (H.ρ.face d2.symm) = 9) : H.ρ.face d2.symm = H.ρ.face d1.symm := by
  obtain ⟨b, hb, rfl⟩ := H.ρ.exists_fdart_eq d1 hface
  rw [hf] at hb
  have h0 : H.ρ.faceLen (H.ρ.nbr d1 0) = 9 := h1
  have hb9 : H.ρ.faceLen (H.ρ.nbr d1 b) = 9 := h2
  have e := nine18_idx H d1 hf (by norm_num) hb h0 hb9
  subst e
  rfl

theorem pathLen_two {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : 2 ≤ c.T.path.length := by
  have h : ∀ k ∈ allKeys, 2 ≤ Tree.tdxM k := by decide +kernel
  rw [pathLen_keyOf]
  exact h _ (keyOf_mem_allKeys c)

open scoped Classical in
/-- **Row R9c' at length 18** (counting form): at most two clusters of a path-disjoint family have a 9-face at an
end. -/
theorem flank9_card18 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 18)
    (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :
    (R.filter fun c => Flank9 c).card ≤ 2 := by
  by_cases hex : ∃ c ∈ R, Flank9 c
  · obtain ⟨c0, -, h0⟩ := hex
    -- the 9-face of `c₀` and its edge `E₀` on `f`
    obtain ⟨E0, hE0f, hE09⟩ : ∃ E : G.Dart, H.ρ.face E = H.ρ.face d₀ ∧ H.ρ.faceLen (H.ρ.face E.symm) = 9 := by
      rcases h0 with h | h
      · exact ⟨H.ρ.fdart c0.d₀ _, by rw [H.ρ.face_fdart, c0.face_d₀], h⟩
      · exact ⟨H.ρ.fdart c0.d₀ _, by rw [H.ρ.face_fdart, c0.face_d₀], h⟩
    have hn : H.ρ.face d₀ ∉ H.exc := fun h => by
      have := H.exc_len _ h
      omega
    have hf' : H.ρ.faceLen (H.ρ.face E0) = 18 := by rw [hE0f, hf]
    -- the vertices of `f` on that 9-face are the ends of `E₀`
    have hon : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face E0.symm) →
        x = E0.fst ∨ x = E0.snd := by
      intro x hx1 hx2
      rw [← hE0f] at hx1
      exact H.common_vertex_two_faces E0 (Or.inl (by rw [hE0f]; exact hn)) hx1 hx2
    -- every cluster with a 9-face at an end has an end of `E₀` on its path
    have htouch : ∀ c : Cluster H (H.ρ.face d₀), Flank9 c → E0.fst ∈ c.pathVerts ∨ E0.snd ∈ c.pathVerts := by
      intro c h9
      have hpl := pathLen_two c
      have key : ∀ x, x ∈ c.pathVerts → x ∈ H.ρ.faceVerts (H.ρ.face d₀) →
          x ∈ H.ρ.faceVerts (H.ρ.face E0.symm) → E0.fst ∈ c.pathVerts ∨ E0.snd ∈ c.pathVerts := by
        intro x hxp hxf hxg
        rcases hon x hxf hxg with e | e
        · left
          rw [← e]
          exact hxp
        · right
          rw [← e]
          exact hxp
      rcases h9 with h | h
      · -- the 9-face before the path: the vertex `0` of `c`
        have hg : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm = H.ρ.face E0.symm :=
          nine18_face H E0 _ (by rw [H.ρ.face_fdart, c.face_d₀, hE0f]) hf' hE09 h
        have e : (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm.fst = H.ρ.fvert c.d₀ 0 := by
          show (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).snd = _
          rw [H.ρ.snd_fdart, show H.ρ.faceLen (H.ρ.face d₀) - 1 + 1 = H.ρ.faceLen (H.ρ.face c.d₀) by
            rw [c.face_d₀]; omega, H.ρ.fvert_faceLen]
        refine key _ (S12.fvert_mem_pathVerts c 0 (by omega)) ?_ ?_
        · have h' := H.ρ.fvert_mem_faceVerts c.d₀ 0
          rwa [c.face_d₀] at h'
        · rw [← hg, ← e]
          exact H.ρ.fst_mem_faceVerts _
      · -- the 9-face after the path: the last vertex of `c`
        have hg : H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm = H.ρ.face E0.symm :=
          nine18_face H E0 _ (by rw [H.ρ.face_fdart, c.face_d₀, hE0f]) hf' hE09 h
        refine key _ (S12.fvert_mem_pathVerts c (c.T.path.length - 1) (by omega)) ?_ ?_
        · have h' := H.ρ.fvert_mem_faceVerts c.d₀ (c.T.path.length - 1)
          rwa [c.face_d₀] at h'
        · rw [← hg]
          exact H.ρ.snd_mem_faceVerts _
    -- the count
    have hsub : (R.filter fun c => Flank9 c) ⊆
        (R.filter fun c => E0.fst ∈ c.pathVerts) ∪ (R.filter fun c => E0.snd ∈ c.pathVerts) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases htouch c hc.2 with h | h
      · exact Or.inl ⟨hc.1, h⟩
      · exact Or.inr ⟨hc.1, h⟩
    have hone : ∀ u : V, (R.filter fun c => u ∈ c.pathVerts).card ≤ 1 := by
      intro u
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      exact hdisj a ha.1 b hb.1 hab u ha.2 hb.2
    calc (R.filter fun c => Flank9 c).card
        ≤ ((R.filter fun c => E0.fst ∈ c.pathVerts) ∪ (R.filter fun c => E0.snd ∈ c.pathVerts)).card :=
          Finset.card_le_card hsub
      _ ≤ (R.filter fun c => E0.fst ∈ c.pathVerts).card + (R.filter fun c => E0.snd ∈ c.pathVerts).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hone _) (hone _)
  · push_neg at hex
    have h0 : (R.filter fun c => Flank9 c) = ∅ := Finset.filter_eq_empty_iff.2 (fun c hc => hex c hc)
    rw [h0, Finset.card_empty]
    norm_num

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.nine18_idx
#print axioms Erdos64.Planar.Top.T54M.nine18_face
#print axioms Erdos64.Planar.Top.T54M.pathLen_two
#print axioms Erdos64.Planar.Top.T54M.flank9_card18
