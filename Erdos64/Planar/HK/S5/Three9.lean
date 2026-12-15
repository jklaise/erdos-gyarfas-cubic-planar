/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, the semi-adjacency of the
receivers of a `(6,6,6)` 3-face (N2s), and the unconditional `chStar_three_holds`.
-/
module

public import Erdos64.Planar.HK.S5.Three8

/-!
# Lemma 5.2 for `3`-faces: the receivers of a `(6,6,6)` 3-face are semi-adjacent

Let `f = face d` be a `3`-face with corners `c₀, c₁, c₂` (`fvert d k`). Spoke `k` goes from `c_k`
to its far end `y_k = (spoke d k).snd`, and `R_k = gFace d k` is the third face at `y_k`.

* `far_not_corner`: `y₀` is not a corner of `f`.
* `rot2_fdart_one`: the third dart at `c₁` is `(fdart d 0).symm`.
* `hS6_zero`: for a `(6,6,6)` base, `R₀ ≠ f` and `¬ FaceAdj f R₀`. The face `R₀` is adjacent to
  `f` only if it is `nbr 1`. Then `nbr 0` and `nbr 1` share `c₁` and `y₀`, so `lemma13` gives an
  edge `c₁ y₀`; the cubic structure at `c₁` gives `y₀ = y₁`; and the cubic structure at `y₀` gives a
  face of `nbr 0` with two darts of the same tail, or a face walk of length `3`, both contradicting
  `faceCycle`.
* `hS6_all`: all three receivers, by rotating the base.
* `chStar_three_holds`: Lemma 5.2 for `3`-faces, with no hypothesis.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset Erdos64.Planar.HK.S2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- Two corners of a `3`-face with distinct indices in `{0, 1, 2}` are distinct. -/
theorem corner_ne3 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) : H.ρ.fvert d a ≠ H.ρ.fvert d b := by
  intro h
  exact hab (H.ρ.fvert_injOn d (H.faceCycle _) (by rw [h3]; exact ha) (by rw [h3]; exact hb) h)

/-- The far end of a dart lies on its face. -/
theorem dart_snd_mem (H : HK.HKData G) (X : G.Dart) :
    X.snd ∈ H.ρ.faceVerts (H.ρ.face X) := by
  have e : H.ρ.fvert X 1 = X.snd := (H.ρ.snd_fdart X 0).symm
  rw [← e]
  exact distinct7_fvert_mem_faceVerts H X 1

/-- The far end of the spoke at `0` is not a corner of the `3`-face. -/
theorem far_not_corner (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3) :
    (H.ρ.spoke d 0).snd ∉ H.ρ.faceVerts (H.ρ.face d) := by
  intro hy
  obtain ⟨k, hk, hkv⟩ := (H.ρ.mem_faceVerts_iff_exists d _).1 hy
  rw [h3] at hk
  interval_cases k
  · exact (H.ρ.spoke d 0).adj.ne (by rw [delta0_spoke_fst H d 0, hkv])
  · have hdart : H.ρ.spoke d 0 = H.ρ.fdart d 0 := by
      apply SimpleGraph.Dart.ext _ _
      apply Prod.ext
      · exact delta0_spoke_fst H d 0
      · show (H.ρ.spoke d 0).snd = (H.ρ.fdart d 0).snd
        rw [H.ρ.snd_fdart d 0]
        exact hkv.symm
    have hf : H.ρ.nbr d 0 = H.ρ.face d := by
      rw [← H.ρ.face_spoke d 0, hdart, H.ρ.face_fdart]
    exact (nbr_adj H d 0).2 hf.symm
  · have hs3 : (H.ρ.fdart d 2).snd = H.ρ.fvert d 0 := by
      rw [H.ρ.snd_fdart d 2]
      have e := three_fdart_period H d h3 0
      unfold RotationSystem.fvert
      rw [e]
    have hdart : H.ρ.spoke d 0 = (H.ρ.fdart d 2).symm := by
      apply SimpleGraph.Dart.ext _ _
      apply Prod.ext
      · show (H.ρ.spoke d 0).fst = (H.ρ.fdart d 2).snd
        rw [delta0_spoke_fst H d 0, hs3]
      · show (H.ρ.spoke d 0).snd = (H.ρ.fdart d 2).fst
        exact hkv.symm
    have hf : H.ρ.nbr d 0 = H.ρ.nbr d 2 := by
      rw [← H.ρ.face_spoke d 0, hdart]
      rfl
    exact three_nbr_ne H d h3 0 hf

/-- The far end of the spoke at `1` is not a corner of the `3`-face. -/
theorem far_not_corner_one (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3) :
    (H.ρ.spoke d 1).snd ∉ H.ρ.faceVerts (H.ρ.face d) := by
  have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d 1)) = 3 := by
    rw [H.ρ.face_fdart]
    exact h3
  have key := far_not_corner H (H.ρ.fdart d 1) h3'
  have e : H.ρ.spoke (H.ρ.fdart d 1) 0 = H.ρ.spoke d 1 := by
    unfold RotationSystem.spoke
    rw [H.ρ.fdart_zero]
  rw [e, H.ρ.face_fdart] at key
  exact key

/-- The third dart at the corner `c₁`: `rot (rot (fdart d 1)) = (fdart d 0).symm`. -/
theorem rot2_fdart_one (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3) :
    H.ρ.rot (H.ρ.rot (H.ρ.fdart d 1)) = (H.ρ.fdart d 0).symm := by
  have hw : ((H.ρ.fdart d 0).symm).fst = (H.ρ.fdart d 1).fst := by
    show (H.ρ.fdart d 0).snd = H.ρ.fvert d 1
    rw [H.ρ.snd_fdart d 0]
  rcases H.ρ.eq_or_eq_rot_or_eq_rot_rot H.cubic (H.ρ.fdart d 1) ((H.ρ.fdart d 0).symm) hw with
    h | h | h
  · exfalso
    have e : ((H.ρ.fdart d 0).symm).snd = (H.ρ.fdart d 1).snd :=
      congrArg (fun x : G.Dart => x.snd) h
    rw [H.ρ.snd_fdart d 1] at e
    exact corner_ne3 H d h3 0 (1 + 1) (by norm_num) (by norm_num) (by norm_num) e
  · exfalso
    have e : ((H.ρ.fdart d 0).symm).snd = (H.ρ.spoke d 1).snd :=
      congrArg (fun x : G.Dart => x.snd) h
    apply far_not_corner_one H d h3
    rw [← e]
    exact distinct7_fvert_mem_faceVerts H d 0
  · exact h.symm

/-- `R₁`-case: if the receiver `R₀` is the neighbour `nbr 1`, the configuration is contradictory. -/
theorem not_nbr1 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h60 : H.ρ.faceLen (H.ρ.nbr d 0) = 6)
    (hR1 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)) = H.ρ.nbr d 1) : False := by
  have hy0 := far_not_corner H d h3
  have hyR : (H.ρ.spoke d 0).snd ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) := by
    have e : (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)).fst = (H.ρ.spoke d 0).snd := by
      rw [delta0_rot_fst H, delta0_rot_fst H]
      rfl
    rw [← e]
    exact distinct7_fvert_mem_faceVerts H _ 0
  have hrs : H.ρ.face (H.ρ.rot (H.ρ.spoke d 0).symm) = H.ρ.nbr d 0 := by
    rw [H.ρ.face_rot, Dart.symm_symm, H.ρ.face_spoke]
  have hy0nb1 : (H.ρ.spoke d 0).snd ∈ H.ρ.faceVerts (H.ρ.nbr d 1) := by
    rw [← hR1]
    exact hyR
  have hy0nb0 : (H.ρ.spoke d 0).snd ∈ H.ρ.faceVerts (H.ρ.nbr d 0) := by
    have h := dart_snd_mem H (H.ρ.spoke d 0)
    rwa [H.ρ.face_spoke] at h
  have hc1nb0 : H.ρ.fvert d 1 ∈ H.ρ.faceVerts (H.ρ.nbr d 0) :=
    distinct7_fvert_succ_mem_nbr H d 0
  have hc1nb1 : H.ρ.fvert d 1 ∈ H.ρ.faceVerts (H.ρ.nbr d 1) :=
    distinct7_fvert_mem_nbr H d 1
  have hc1y : H.ρ.fvert d 1 ≠ (H.ρ.spoke d 0).snd := fun h =>
    hy0 (by rw [← h]; exact distinct7_fvert_mem_faceVerts H d 1)
  have hne01 : H.ρ.nbr d 0 ≠ H.ρ.nbr d 1 := by
    have h := (faces_at_distinct H (H.ρ.fdart d 1)).2.2
    have e1 : H.ρ.face (H.ρ.rot (H.ρ.fdart d 1)) = H.ρ.nbr d 1 := H.ρ.face_spoke d 1
    have e0 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d 1))) = H.ρ.nbr d 0 :=
      congrArg H.ρ.face (rot2_fdart_one H d h3)
    rw [e1, e0] at h
    exact fun e => h e.symm
  have hN0 : H.Normal (H.ρ.nbr d 0) := H.normal_of_faceLen_le (by rw [h60]; norm_num)
  obtain ⟨hadjc, -, -⟩ := H.lemma13 (H.ρ.nbr d 0) (H.ρ.nbr d 1) hne01 (Or.inl hN0)
    (H.ρ.fvert d 1) (H.ρ.spoke d 0).snd hc1y hc1nb0 hy0nb0 hc1nb1 hy0nb1
  -- the dart from the corner `c₁` to the far end `y₀`
  let e : G.Dart := ⟨(H.ρ.fvert d 1, (H.ρ.spoke d 0).snd), hadjc⟩
  have he_fst : e.fst = (H.ρ.fdart d 1).fst := rfl
  rcases H.ρ.eq_or_eq_rot_or_eq_rot_rot H.cubic (H.ρ.fdart d 1) e he_fst with h | h | h
  · -- `e = fdart d 1`: then `y₀` is the corner `c₂`
    exfalso
    apply hy0
    have h' : e.snd = (H.ρ.fdart d 1).snd := congrArg (fun x : G.Dart => x.snd) h
    rw [H.ρ.snd_fdart d 1] at h'
    have h'' : (H.ρ.spoke d 0).snd = H.ρ.fvert d (1 + 1) := h'
    rw [h'']
    exact distinct7_fvert_mem_faceVerts H d (1 + 1)
  · -- `e = spoke d 1`: the far ends coincide, `y₀ = y₁`
    have hy01 : (H.ρ.spoke d 0).snd = (H.ρ.spoke d 1).snd := by
      have h' : e.snd = (H.ρ.rot (H.ρ.fdart d 1)).snd := congrArg (fun x : G.Dart => x.snd) h
      exact h'
    have hy01' : (H.ρ.spoke d 1).symm.fst = (H.ρ.spoke d 0).symm.fst := hy01.symm
    rcases H.ρ.eq_or_eq_rot_or_eq_rot_rot H.cubic ((H.ρ.spoke d 0).symm) ((H.ρ.spoke d 1).symm)
      hy01' with h4 | h4 | h4
    · -- the two reversed spokes coincide: the corners `c₀` and `c₁` coincide
      exfalso
      have h5 : ((H.ρ.spoke d 1).symm).snd = ((H.ρ.spoke d 0).symm).snd :=
        congrArg (fun x : G.Dart => x.snd) h4
      have h6' : H.ρ.fvert d 1 = H.ρ.fvert d 0 := by
        rw [← delta0_spoke_fst H d 1, ← delta0_spoke_fst H d 0]
        exact h5
      exact corner_ne3 H d h3 1 0 (by norm_num) (by norm_num) (by norm_num) h6'
    · -- Case A: the face `nbr 0` closes after three steps, contradicting `faceCycle`
      exfalso
      have q1 : H.ρ.facePerm ((H.ρ.fdart d 0).symm) = H.ρ.spoke d 0 := by
        unfold RotationSystem.spoke
        rw [H.ρ.facePerm_apply, Dart.symm_symm]
      have q2 : H.ρ.facePerm (H.ρ.spoke d 0) = (H.ρ.spoke d 1).symm := by
        rw [H.ρ.facePerm_apply]
        exact h4.symm
      have q3 : H.ρ.facePerm ((H.ρ.spoke d 1).symm) = (H.ρ.fdart d 0).symm := by
        rw [H.ρ.facePerm_apply, Dart.symm_symm]
        exact rot2_fdart_one H d h3
      have p3 : H.ρ.fdart ((H.ρ.fdart d 0).symm) 3 = (H.ρ.fdart d 0).symm := by
        show H.ρ.facePerm (H.ρ.facePerm (H.ρ.facePerm ((H.ρ.fdart d 0).symm))) = _
        rw [q1, q2, q3]
      have hv : H.ρ.fvert ((H.ρ.fdart d 0).symm) 0 = H.ρ.fvert ((H.ρ.fdart d 0).symm) 3 := by
        show ((H.ρ.fdart d 0).symm).fst = (H.ρ.fdart ((H.ρ.fdart d 0).symm) 3).fst
        rw [p3]
      have hl6 : H.ρ.faceLen (H.ρ.face ((H.ρ.fdart d 0).symm)) = 6 := h60
      exact absurd (H.ρ.fvert_injOn ((H.ρ.fdart d 0).symm) (H.faceCycle _)
        (by rw [hl6]; norm_num) (by rw [hl6]; norm_num) hv) (by norm_num)
    · -- Case B: two darts of `nbr 0` with the same tail, distinct
      exfalso
      have hab : H.ρ.rot (H.ρ.spoke d 0).symm ≠ H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm) := by
        intro he
        have h2 : H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm) = (H.ρ.spoke d 0).symm := by
          have := congrArg H.ρ.rot he
          rw [H.ρ.rot_rot_rot H.cubic] at this
          exact this
        have h1 : H.ρ.rot (H.ρ.spoke d 0).symm = (H.ρ.spoke d 0).symm := he.trans h2
        exact (faces_at_distinct H _).1 (congrArg H.ρ.face h1).symm
      have hmemA : H.ρ.rot (H.ρ.spoke d 0).symm ∈ H.ρ.darts (H.ρ.nbr d 0) := by
        rw [H.ρ.mem_darts]
        exact hrs
      have hmemB : (H.ρ.spoke d 1).symm ∈ H.ρ.darts (H.ρ.nbr d 0) := by
        rw [H.ρ.mem_darts, three_face_spoke_symm H d h3 1]
        exact three_nbr_period H d h3 0
      have htail : (H.ρ.rot (H.ρ.spoke d 0).symm).fst = ((H.ρ.spoke d 1).symm).fst := by
        rw [delta0_rot_fst H]
        exact hy01
      have hA := H.faceCycle (H.ρ.nbr d 0) _ hmemA _ hmemB htail
      exact hab (hA.trans h4)
  · -- `e = rot (rot (fdart d 1))`: then `y₀` is the corner `c₀`
    exfalso
    apply hy0
    have h' : (H.ρ.spoke d 0).snd = ((H.ρ.fdart d 0).symm).snd := by
      have h'' : e.snd = ((H.ρ.fdart d 0).symm).snd := by
        rw [h, rot2_fdart_one H d h3]
      exact h''
    rw [show (H.ρ.spoke d 0).snd = H.ρ.fvert d 0 from h']
    exact distinct7_fvert_mem_faceVerts H d 0

/-- For a `(6,6,6)` base, the receiver `R₀` is not `f` and not adjacent to `f`. -/
theorem hS6_zero (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h60 : H.ρ.faceLen (H.ρ.nbr d 0) = 6) :
    H.ρ.face d ≠ gFace H d 0 ∧ ¬ H.FaceAdj (H.ρ.face d) (gFace H d 0) := by
  rw [gFace_eq_receiver H d 0]
  have hy0 := far_not_corner H d h3
  have hyR : (H.ρ.spoke d 0).snd ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm))) := by
    have e : (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)).fst = (H.ρ.spoke d 0).snd := by
      rw [delta0_rot_fst H, delta0_rot_fst H]
      rfl
    rw [← e]
    exact distinct7_fvert_mem_faceVerts H _ 0
  have hRf : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d 0).symm)) ≠ H.ρ.face d := by
    intro h
    apply hy0
    rw [← h]
    exact hyR
  refine ⟨Ne.symm hRf, fun hadj => ?_⟩
  obtain ⟨k, hk, hRk⟩ := adj_face_nbr H d h3 _ hRf hadj
  have hrs : H.ρ.face (H.ρ.rot (H.ρ.spoke d 0).symm) = H.ρ.nbr d 0 := by
    rw [H.ρ.face_rot, Dart.symm_symm, H.ρ.face_spoke]
  interval_cases k
  · exact (faces_at_distinct H _).2.2 (hrs.trans hRk.symm)
  · exact not_nbr1 H d h3 h60 hRk
  · exact (faces_at_distinct H _).2.1 ((three_face_spoke_symm H d h3 0).trans hRk.symm)

/-- The rotation of the second spoke: `gFace (fdart d 2) i = gFace d (i+2)`. -/
theorem gFace_fdart_two (H : HK.HKData G) (d : G.Dart) (i : ℕ) :
    gFace H (H.ρ.fdart d 2) i = gFace H d (i + 2) := by
  have e : H.ρ.fdart d 2 = H.ρ.fdart (H.ρ.fdart d 1) 1 := (fdart_fdart' H d 1 1).symm
  rw [e, gFace_fdart_one, gFace_fdart_one]

/-- The `(6,6,6)` receivers are semi-adjacent to `f`, for every spoke. -/
theorem hS6_all (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h6 : ∀ k, nz H d k = 6) (j : ℕ) (hj : j < 3) :
    H.ρ.face d ≠ gFace H d j ∧ ¬ H.FaceAdj (H.ρ.face d) (gFace H d j) := by
  interval_cases j
  · exact hS6_zero H d h3 (h6 0)
  · have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d 1)) = 3 := by
      rw [H.ρ.face_fdart]
      exact h3
    have h6' : ∀ k, nz H (H.ρ.fdart d 1) k = 6 := fun k => by
      rw [nz_fdart]
      exact h6 _
    have key := hS6_zero H (H.ρ.fdart d 1) h3' (h6' 0)
    rw [H.ρ.face_fdart, gFace_fdart_one] at key
    exact key
  · have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d 2)) = 3 := by
      rw [H.ρ.face_fdart]
      exact h3
    have h6' : ∀ k, nz H (H.ρ.fdart d 2) k = 6 := fun k => by
      rw [nz_fdart]
      exact h6 _
    have key := hS6_zero H (H.ρ.fdart d 2) h3' (h6' 0)
    rw [H.ρ.face_fdart, gFace_fdart_two] at key
    exact key

/-- The six neighbour lengths of a `(6,6,6)` 3-face are all `6`. -/
theorem nz_all_six (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h0 : nz H d 0 = 6) (h1 : nz H d 1 = 6) (h2 : nz H d 2 = 6) : ∀ k, nz H d k = 6 := by
  intro k
  rw [three_nz_mod H d h3 k]
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h <;>
    rw [h] <;> assumption

/-- Lemma 5.2 for `3`-faces, with no hypothesis. -/
theorem chStar_three_holds (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d) = 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d)) ≤ 0 :=
  chStar_three_of_S6 H d h3 (fun h0 h1 h2 j hj =>
    hS6_all H d h3 (nz_all_six H d h3 h0 h1 h2) j hj)

end Erdos64.Planar.HK.S5

end
