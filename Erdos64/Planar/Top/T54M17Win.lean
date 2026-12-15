/-
Erdős Problem 64 for cubic planar graphs: no 9-face beside a `(3,5,6,3)` row window or a `(3,6,5,3)` row window
(agent T54M, 2026-12-09).
-/
module

public import Erdos64.Planar.Top.R10FStar

/-!
# No `9`-face beside a `(3,5,6,3)` window

Let `e` be a dart of a normal face `f` (`|f| ≥ 6`).

* `win9356`: if the faces across the edges `1, 2, 3, 4` of `e` have the lengths `3, 5, 6, 3` (`T1`, `F`, `S`, `T2`),
  the face `X` across the edge `0` is not a `9`-face.
* `win3653`: if the faces across the edges `1, 2, 3, 4` have the lengths `3, 6, 5, 3` (`T1`, `S`, `F`, `T2`), the face
  across the edge `5` is not a `9`-face (the mirror window).

Proof of `win9356` (`win3653` is the mirror). The neighbours of `F` in order are `f, T1, X, y, S`, and those of `S`
are `f, F, y, W, xk, T2` (`y` is the third face at the top vertex `c` of the spoke between `F` and `S`, `xk` the face
across the edge `5`). Suppose `|X| = 9`.
* If `X` and `S` have no common vertex, the tree `X, F, S` has `9 + 5 + 6 = 2·2 + 2^4` (`item22_one`).
* Otherwise the faces at the vertices of `S` show that the vertex `s1` (after `c` on `S`) lies on `X`: at `c` the
  faces are `S, y, F`, at `s2` they are `S, xk, W`, and `X = y` or `X = W` puts `s1` on `X`; the other vertices of
  `S` have no face of length `9` (`X ≠ xk` because `f` is normal). The vertex `b` of `F` between `X` and `y` and the
  vertex `s1` are two common vertices of `X` and `y`, so Lemma 1.3 gives the edge `b s1`, and the walk
  `w3 w2 a b s1 s2 t w4` (the boundary of `F`, `S` and the triangle `b c s1`) is a cycle of length `8`.
No pocket lemma is used: the face `S` has only one edge (`s1 s2`) whose other face is not known.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices of a face on a list of distinct indices below its length are distinct. -/
theorem fvert_map_nodup (H : HK.HKData G) (D : G.Dart) (l : List ℕ) (hl : l.Nodup)
    (hlt : ∀ i ∈ l, i < H.ρ.faceLen (H.ρ.face D)) : (l.map (H.ρ.fvert D)).Nodup :=
  List.Nodup.map_on (fun i hi j hj h => H.ρ.fvert_injOn D (H.faceCycle _) (hlt i hi) (hlt j hj) h) hl

/-- Eight distinct vertices, each adjacent to the next and the last to the first, form a cycle. -/
theorem isCyc8 {a0 a1 a2 a3 a4 a5 a6 a7 : V} (hnd : [a0, a1, a2, a3, a4, a5, a6, a7].Nodup)
    (h01 : G.Adj a0 a1) (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3) (h34 : G.Adj a3 a4) (h45 : G.Adj a4 a5)
    (h56 : G.Adj a5 a6) (h67 : G.Adj a6 a7) (h70 : G.Adj a7 a0) :
    Erdos64.IsCyc G.Adj [a0, a1, a2, a3, a4, a5, a6, a7] := by
  refine ⟨by simp, hnd, ?_, ?_⟩
  · show G.Adj a0 a1 ∧ G.Adj a1 a2 ∧ G.Adj a2 a3 ∧ G.Adj a3 a4 ∧ G.Adj a4 a5 ∧ G.Adj a5 a6 ∧ G.Adj a6 a7 ∧ True
    exact ⟨h01, h12, h23, h34, h45, h56, h67, trivial⟩
  · intro a b ha hb
    have ha' : a0 = a := Option.some.inj ha
    have hb' : a7 = b := Option.some.inj hb
    rw [← ha', ← hb']
    exact h70

/-- **No 9-face before a `(3,5,6,3)` window.** -/
theorem win9356 (H : HK.HKData G) (e : G.Dart) (hn : H.ρ.face e ∉ H.exc) (h6 : 6 ≤ H.ρ.faceLen (H.ρ.face e))
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 6) (h4 : H.ρ.faceLen (H.ρ.nbr e 4) = 3) :
    H.ρ.faceLen (H.ρ.nbr e 0) ≠ 9 := by
  intro h0
  have hF5 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 2).symm) = 5 := h2
  have hS6 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) = 6 := h3
  have hFn : H.ρ.face (H.ρ.fdart e 2).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hF5]; norm_num)
  have hXn : H.ρ.nbr e 0 ∉ H.exc := H.normal_of_faceLen_le (by rw [h0]; norm_num)
  have hne_f : ∀ {p p' : ℕ}, p < p' → p' < 6 → H.ρ.nbr e p ≠ H.ρ.nbr e p' := fun hpp hp' =>
    R10F.nbr_ne_of_lt H e (by omega) hn hpp (by omega)
  have hne_F : ∀ {p p' : ℕ}, p < p' → p' < 5 →
      H.ρ.nbr (H.ρ.fdart e 2).symm p ≠ H.ρ.nbr (H.ρ.fdart e 2).symm p' := fun hpp hp' =>
    R10F.nbr_ne_of_lt H _ (by rw [hF5]; norm_num) hFn hpp (by rw [hF5]; exact hp')
  -- the faces across the darts of `F` and of `S`
  have nF1 : H.ρ.nbr (H.ρ.fdart e 2).symm 1 = H.ρ.nbr e 1 := S12.nbr_symm_one H e 1
  have nF4 : H.ρ.nbr (H.ρ.fdart e 2).symm 4 = H.ρ.nbr e 3 := S12.nbr_symm_last H e 2 4 h2
  have nF2 : H.ρ.nbr (H.ρ.fdart e 2).symm 2 = H.ρ.nbr e 0 := by
    have hx1 : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.rot (H.ρ.spoke e 2).symm := by
      have h : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 1) :=
        H.ρ.fdart_succ _ 1
      rw [h, S12.fdart_symm_one, H.ρ.facePerm_apply]
    have hx3 : (H.ρ.spoke e 2).symm = H.ρ.rot (H.ρ.spoke e 1).symm := by
      have h : H.ρ.fdart (H.ρ.fdart e 1).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 1).symm 1) :=
        H.ρ.fdart_succ _ 1
      rw [S12.fdart_symm_last H e 1 2 h1, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
      exact h
    have hr1 : H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 2) = (H.ρ.spoke e 1).symm := by
      rw [hx1, hx3, H.ρ.rot_rot_rot H.cubic]
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm = _
    rw [← H.ρ.face_rot, hr1]
    exact H.ρ.face_spoke_succ_symm e H.cubic 0
  have nS1 : H.ρ.nbr (H.ρ.fdart e 3).symm 1 = H.ρ.nbr e 2 := S12.nbr_symm_one H e 2
  have nS5 : H.ρ.nbr (H.ρ.fdart e 3).symm 5 = H.ρ.nbr e 4 := S12.nbr_symm_last H e 3 5 h3
  -- `y`: the third face at `c` is the face across the dart `3` of `F` and across the dart `2` of `S`
  have hc : H.ρ.fvert (H.ρ.fdart e 2).symm 4 = (H.ρ.fdart (H.ρ.fdart e 3).symm 2).fst := by
    show (H.ρ.fdart (H.ρ.fdart e 2).symm 4).fst = _
    rw [S12.fdart_symm_last H e 2 4 h2]
    have a := H.ρ.snd_fdart (H.ρ.fdart e 3).symm 1
    rw [S12.fdart_symm_one] at a
    exact a
  have nS2 : H.ρ.nbr (H.ρ.fdart e 3).symm 2 = H.ρ.nbr (H.ρ.fdart e 2).symm 3 := by
    have hmem : (H.ρ.fdart (H.ρ.fdart e 3).symm 2).fst ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart e 2).symm 3) := by
      rw [← hc]
      exact S12.fvert_succ_mem_nbr H _ 3
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic _ hmem with h | h | h
    · rw [H.ρ.face_fdart] at h
      exact absurd (h.trans nF4.symm) (hne_F (by norm_num) (by norm_num))
    · rw [H.ρ.face_rot] at h
      exact h.symm
    · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 2)) = (H.ρ.fdart (H.ρ.fdart e 3).symm 1).symm :=
        S12.rot_rot_fdart_succ H _ 1
      rw [e2] at h
      exact absurd (h.trans nS1).symm (S12.nbr_ne_face' H (H.ρ.fdart e 2).symm 3)
  -- `xk`: the face across the dart `4` of `S` is the face across the edge `5`
  have ht : (H.ρ.spoke e 4).snd = (H.ρ.spoke e 5).snd := by
    have a := H.ρ.snd_fdart (H.ρ.fdart e 4).symm 1
    rw [S12.fdart_symm_one] at a
    exact a.trans (congrArg (fun d : G.Dart => d.fst) (S12.fdart_symm_last H e 4 2 h4))
  have hDS5 : H.ρ.fdart (H.ρ.fdart e 3).symm 5 = (H.ρ.spoke e 4).symm := S12.fdart_symm_last H e 3 5 h3
  have nS4 : H.ρ.nbr (H.ρ.fdart e 3).symm 4 = H.ρ.nbr e 5 := by
    have hmem : (H.ρ.fdart (H.ρ.fdart e 3).symm 5).fst ∈ H.ρ.faceVerts (H.ρ.nbr e 5) := by
      rw [hDS5]
      show (H.ρ.spoke e 4).snd ∈ _
      rw [ht]
      exact S12.spoke_snd_mem_nbr H e 5
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic _ hmem with h | h | h
    · rw [H.ρ.face_fdart] at h
      exact absurd h.symm (hne_f (p := 3) (p' := 5) (by norm_num) (by norm_num))
    · rw [H.ρ.face_rot] at h
      exact absurd (nS5.symm.trans h.symm) (hne_f (by norm_num) (by norm_num))
    · have e5 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 5)) = (H.ρ.fdart (H.ρ.fdart e 3).symm 4).symm :=
        S12.rot_rot_fdart_succ H _ 4
      rw [e5] at h
      exact h.symm
  -- the vertices `w2`, `a`, `b` of `F` are not on `S`
  have hp1S : H.ρ.fvert (H.ρ.fdart e 2).symm 1 ∉ H.ρ.faceVerts (H.ρ.nbr e 3) := by
    rw [H.ρ.fvert_symm_one e 2]
    intro hm
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 2) hm with h | h | h
    · rw [H.ρ.face_fdart] at h
      exact S12.nbr_ne_face' H e 3 h.symm
    · rw [H.ρ.face_rot] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 3) = H.ρ.faceLen (H.ρ.nbr e 2) := congrArg H.ρ.faceLen h
      omega
    · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 2)) = (H.ρ.fdart e 1).symm := S12.rot_rot_fdart_succ H e 1
      rw [e2] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 3) = H.ρ.faceLen (H.ρ.nbr e 1) := congrArg H.ρ.faceLen h
      omega
  have hp2S : H.ρ.fvert (H.ρ.fdart e 2).symm 2 ∉ H.ρ.faceVerts (H.ρ.nbr e 3) := by
    intro hm
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 2).symm 2) hm with h | h | h
    · rw [H.ρ.face_fdart] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 3) = H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 2).symm) := congrArg H.ρ.faceLen h
      omega
    · rw [H.ρ.face_rot] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 3) = H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart e 2).symm 2) :=
        congrArg H.ρ.faceLen h
      rw [nF2] at hl
      omega
    · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 2)) = (H.ρ.fdart (H.ρ.fdart e 2).symm 1).symm :=
        S12.rot_rot_fdart_succ H _ 1
      rw [e2] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 3) = H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart e 2).symm 1) :=
        congrArg H.ρ.faceLen h
      rw [nF1] at hl
      omega
  have hbS : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ∉ H.ρ.faceVerts (H.ρ.nbr e 3) := by
    intro hm
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 2).symm 3) hm with h | h | h
    · rw [H.ρ.face_fdart] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 3) = H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 2).symm) := congrArg H.ρ.faceLen h
      omega
    · rw [H.ρ.face_rot] at h
      exact hne_F (show 3 < 4 by norm_num) (by norm_num) (h.symm.trans nF4.symm)
    · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 3)) = (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm :=
        S12.rot_rot_fdart_succ H _ 2
      rw [e2] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 3) = H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart e 2).symm 2) :=
        congrArg H.ρ.faceLen h
      rw [nF2] at hl
      omega
  -- the vertex `s1` of `S` lies on `X` (else `X`, `S` are disjoint and the tree `X, F, S` closes a 16-cycle)
  have hs1 : H.ρ.fvert (H.ρ.fdart e 3).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 0) := by
    by_contra hs1
    have hdis : Disjoint (H.ρ.faceVerts (H.ρ.nbr e 0)) (H.ρ.faceVerts (H.ρ.nbr e 3)) := by
      rw [Finset.disjoint_left]
      intro v hvX hvS
      obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists (H.ρ.fdart e 3).symm v).1 hvS
      rw [hS6] at hj
      interval_cases j
      · rw [H.ρ.fvert_symm_zero e 3] at hvX
        rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 4) hvX with h | h | h
        · rw [H.ρ.face_fdart] at h
          exact S12.nbr_ne_face' H e 0 h.symm
        · rw [H.ρ.face_rot] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.nbr e 4) := congrArg H.ρ.faceLen h
          omega
        · have e4 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 4)) = (H.ρ.fdart e 3).symm := S12.rot_rot_fdart_succ H e 3
          rw [e4] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.nbr e 3) := congrArg H.ρ.faceLen h
          omega
      · rw [H.ρ.fvert_symm_one e 3] at hvX
        rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 3) hvX with h | h | h
        · rw [H.ρ.face_fdart] at h
          exact S12.nbr_ne_face' H e 0 h.symm
        · rw [H.ρ.face_rot] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.nbr e 3) := congrArg H.ρ.faceLen h
          omega
        · have e3 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 3)) = (H.ρ.fdart e 2).symm := S12.rot_rot_fdart_succ H e 2
          rw [e3] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.nbr e 2) := congrArg H.ρ.faceLen h
          omega
      · rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 3).symm 2) hvX with h | h | h
        · rw [H.ρ.face_fdart] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) :=
            congrArg H.ρ.faceLen h
          omega
        · rw [H.ρ.face_rot] at h
          apply hs1
          rw [h]
          exact S12.fvert_succ_mem_nbr H _ 2
        · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 2)) =
              (H.ρ.fdart (H.ρ.fdart e 3).symm 1).symm := S12.rot_rot_fdart_succ H _ 1
          rw [e2] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart e 3).symm 1) :=
            congrArg H.ρ.faceLen h
          rw [nS1] at hl
          omega
      · exact hs1 hvX
      · rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 3).symm 4) hvX with h | h | h
        · rw [H.ρ.face_fdart] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) :=
            congrArg H.ρ.faceLen h
          omega
        · rw [H.ρ.face_rot] at h
          have h' : H.ρ.nbr e 0 = H.ρ.nbr e 5 := h.trans nS4
          exact hne_f (by norm_num) (by norm_num) h'
        · have e3 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 4)) =
              (H.ρ.fdart (H.ρ.fdart e 3).symm 3).symm := S12.rot_rot_fdart_succ H _ 3
          rw [e3] at h
          apply hs1
          rw [h]
          exact S12.fvert_mem_nbr H _ 3
      · rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 3).symm 5) hvX with h | h | h
        · rw [H.ρ.face_fdart] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) :=
            congrArg H.ρ.faceLen h
          omega
        · rw [H.ρ.face_rot] at h
          have hl : H.ρ.faceLen (H.ρ.nbr e 0) = H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart e 3).symm 5) :=
            congrArg H.ρ.faceLen h
          rw [nS5] at hl
          omega
        · have e4 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 5)) =
              (H.ρ.fdart (H.ρ.fdart e 3).symm 4).symm := S12.rot_rot_fdart_succ H _ 4
          rw [e4] at h
          have h' : H.ρ.nbr e 0 = H.ρ.nbr e 5 := h.trans nS4
          exact hne_f (by norm_num) (by norm_num) h'
    -- the tree `X, F, S`
    have hna : ¬ H.FaceAdj (H.ρ.nbr e 3) (H.ρ.nbr e 0) := H.not_faceAdj_of_disjoint hdis.symm
    have hadjFX : H.FaceAdj (H.ρ.nbr e 2) (H.ρ.nbr e 0) := by
      have a := S12.faceAdj_nbr H (H.ρ.fdart e 2).symm 2
      rw [nF2] at a
      exact H.faceAdj_comm a
    have hadjSF : H.FaceAdj (H.ρ.nbr e 3) (H.ρ.nbr e 2) := S12.faceAdj_spoke H e 2
    have hXF : H.ρ.nbr e 0 ≠ H.ρ.nbr e 2 := fun h => by
      have hl := congrArg H.ρ.faceLen h
      omega
    have hXS : H.ρ.nbr e 0 ≠ H.ρ.nbr e 3 := fun h => by
      have hl := congrArg H.ρ.faceLen h
      omega
    have hFS : H.ρ.nbr e 2 ≠ H.ρ.nbr e 3 := fun h => by
      have hl := congrArg H.ρ.faceLen h
      omega
    let Fm : ℕ → H.ρ.Face := fun k => if k = 0 then H.ρ.nbr e 0 else if k = 1 then H.ρ.nbr e 2 else H.ρ.nbr e 3
    have hinj : ∀ a ≤ 2, ∀ b ≤ 2, Fm a = Fm b → a = b := by
      intro a ha b hb hab
      interval_cases a <;> interval_cases b
      all_goals first
        | rfl
        | exact absurd hab hXF
        | exact absurd hab.symm hXF
        | exact absurd hab hXS
        | exact absurd hab.symm hXS
        | exact absurd hab hFS
        | exact absurd hab.symm hFS
    have htree : ∀ a, 1 ≤ a → a ≤ 2 → ∃! b, b < a ∧ H.FaceAdj (Fm a) (Fm b) := by
      intro a h1a ha2
      interval_cases a
      · refine ⟨0, ⟨by norm_num, hadjFX⟩, fun b hb => ?_⟩
        have := hb.1
        omega
      · refine ⟨1, ⟨by norm_num, hadjSF⟩, fun b hb => ?_⟩
        obtain ⟨hb2, hbadj⟩ := hb
        interval_cases b
        · exact absurd hbadj hna
        · rfl
    apply H.item22_one 2 4 (by norm_num) (by norm_num) Fm hinj htree
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    show H.ρ.faceLen (H.ρ.nbr e 0) + H.ρ.faceLen (H.ρ.nbr e 2) + H.ρ.faceLen (H.ρ.nbr e 3) = 2 * 2 + 2 ^ 4
    norm_num [h0, h2, h3]
  -- the chord `b s1` (Lemma 1.3 for `X` and `y`)
  have hbX : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 0) := by
    rw [← nF2]
    exact S12.fvert_succ_mem_nbr H _ 2
  have hbY : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart e 2).symm 3) :=
    S12.fvert_mem_nbr H _ 3
  have hsY : H.ρ.fvert (H.ρ.fdart e 3).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart e 2).symm 3) := by
    rw [← nS2]
    exact S12.fvert_succ_mem_nbr H _ 2
  have hXY : H.ρ.nbr e 0 ≠ H.ρ.nbr (H.ρ.fdart e 2).symm 3 := by
    rw [← nF2]
    exact hne_F (by norm_num) (by norm_num)
  have hs1S : H.ρ.fvert (H.ρ.fdart e 3).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 3) := H.ρ.fvert_mem_faceVerts _ 3
  have hbs : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ≠ H.ρ.fvert (H.ρ.fdart e 3).symm 3 := fun h =>
    hbS (by rw [h]; exact hs1S)
  obtain ⟨hadj, -, -⟩ := H.lemma13 _ _ hXY (Or.inl hXn) _ _ hbs hbX hs1 hbY hsY
  -- the 8-cycle `w3 w2 a b s1 s2 t w4`
  have hw3 : H.ρ.fvert (H.ρ.fdart e 2).symm 0 = H.ρ.fvert (H.ρ.fdart e 3).symm 1 :=
    (H.ρ.fvert_symm_zero e 2).trans (H.ρ.fvert_symm_one e 3).symm
  have hnd : [H.ρ.fvert (H.ρ.fdart e 2).symm 0, H.ρ.fvert (H.ρ.fdart e 2).symm 1,
      H.ρ.fvert (H.ρ.fdart e 2).symm 2, H.ρ.fvert (H.ρ.fdart e 2).symm 3, H.ρ.fvert (H.ρ.fdart e 3).symm 3,
      H.ρ.fvert (H.ρ.fdart e 3).symm 4, H.ρ.fvert (H.ρ.fdart e 3).symm 5,
      H.ρ.fvert (H.ρ.fdart e 3).symm 0].Nodup := by
    have hL : [H.ρ.fvert (H.ρ.fdart e 2).symm 0, H.ρ.fvert (H.ρ.fdart e 2).symm 1,
        H.ρ.fvert (H.ρ.fdart e 2).symm 2, H.ρ.fvert (H.ρ.fdart e 2).symm 3, H.ρ.fvert (H.ρ.fdart e 3).symm 3,
        H.ρ.fvert (H.ρ.fdart e 3).symm 4, H.ρ.fvert (H.ρ.fdart e 3).symm 5, H.ρ.fvert (H.ρ.fdart e 3).symm 0] =
        [0, 1, 2, 3].map (H.ρ.fvert (H.ρ.fdart e 2).symm) ++ [3, 4, 5, 0].map (H.ρ.fvert (H.ρ.fdart e 3).symm) :=
      rfl
    rw [hL, List.nodup_append]
    refine ⟨fvert_map_nodup H _ _ (by decide) (fun i hi => ?_), fvert_map_nodup H _ _ (by decide) (fun i hi => ?_),
      ?_⟩
    · rw [hF5]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · rw [hS6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hyS : H.ρ.fvert (H.ρ.fdart e 3).symm j ∈ H.ρ.faceVerts (H.ρ.nbr e 3) := H.ρ.fvert_mem_faceVerts _ j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl | rfl | rfl
      · rw [hw3] at hxy
        have hj6 : j < H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) := by rw [hS6]; omega
        have := H.ρ.fvert_injOn (H.ρ.fdart e 3).symm (H.faceCycle _) (by rw [hS6]; norm_num) hj6 hxy
        omega
      · exact hp1S (by rw [hxy]; exact hyS)
      · exact hp2S (by rw [hxy]; exact hyS)
      · exact hbS (by rw [hxy]; exact hyS)
  have a56 : G.Adj (H.ρ.fvert (H.ρ.fdart e 3).symm 5) (H.ρ.fvert (H.ρ.fdart e 3).symm 0) := by
    have a : G.Adj (H.ρ.fvert (H.ρ.fdart e 3).symm 5) (H.ρ.fvert (H.ρ.fdart e 3).symm 6) :=
      H.ρ.adj_fvert_succ _ 5
    have hl := H.ρ.fvert_faceLen (H.ρ.fdart e 3).symm
    rw [hS6] at hl
    rw [hl] at a
    exact a
  have a70 : G.Adj (H.ρ.fvert (H.ρ.fdart e 3).symm 0) (H.ρ.fvert (H.ρ.fdart e 2).symm 0) := by
    rw [hw3]
    exact H.ρ.adj_fvert_succ _ 0
  have hcyc := isCyc8 hnd (H.ρ.adj_fvert_succ _ 0) (H.ρ.adj_fvert_succ _ 1) (H.ρ.adj_fvert_succ _ 2) hadj
    (H.ρ.adj_fvert_succ _ 3) (H.ρ.adj_fvert_succ _ 4) a56 a70
  exact H.noU7 _ hcyc (by show 8 ∈ HK.U7; decide)

/-- **No 9-face after a `(3,6,5,3)` window** (the mirror of `win9356`). -/
theorem win3653 (H : HK.HKData G) (e : G.Dart) (hn : H.ρ.face e ∉ H.exc) (h6 : 6 ≤ H.ρ.faceLen (H.ρ.face e))
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 6)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 5) (h4 : H.ρ.faceLen (H.ρ.nbr e 4) = 3) :
    H.ρ.faceLen (H.ρ.nbr e 5) ≠ 9 := by
  intro h5
  have hF5 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) = 5 := h3
  have hS6 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 2).symm) = 6 := h2
  have hFn : H.ρ.face (H.ρ.fdart e 3).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hF5]; norm_num)
  have hSn : H.ρ.face (H.ρ.fdart e 2).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hS6]; norm_num)
  have hYn : H.ρ.nbr e 5 ∉ H.exc := H.normal_of_faceLen_le (by rw [h5]; norm_num)
  have hne_f : ∀ {p p' : ℕ}, p < p' → p' < 6 → H.ρ.nbr e p ≠ H.ρ.nbr e p' := fun hpp hp' =>
    R10F.nbr_ne_of_lt H e (by omega) hn hpp (by omega)
  have hne_F : ∀ {p p' : ℕ}, p < p' → p' < 5 →
      H.ρ.nbr (H.ρ.fdart e 3).symm p ≠ H.ρ.nbr (H.ρ.fdart e 3).symm p' := fun hpp hp' =>
    R10F.nbr_ne_of_lt H _ (by rw [hF5]; norm_num) hFn hpp (by rw [hF5]; exact hp')
  have hne_S : ∀ {p p' : ℕ}, p < p' → p' < 6 →
      H.ρ.nbr (H.ρ.fdart e 2).symm p ≠ H.ρ.nbr (H.ρ.fdart e 2).symm p' := fun hpp hp' =>
    R10F.nbr_ne_of_lt H _ (by rw [hS6]; norm_num) hSn hpp (by rw [hS6]; exact hp')
  -- the faces across the darts of `F = nbr e 3` and of `S = nbr e 2`
  have nF1 : H.ρ.nbr (H.ρ.fdart e 3).symm 1 = H.ρ.nbr e 2 := S12.nbr_symm_one H e 2
  have nF4 : H.ρ.nbr (H.ρ.fdart e 3).symm 4 = H.ρ.nbr e 4 := S12.nbr_symm_last H e 3 4 h3
  have nF3 : H.ρ.nbr (H.ρ.fdart e 3).symm 3 = H.ρ.nbr e 5 := by
    have hz2 : (H.ρ.spoke e 5).symm = H.ρ.rot (H.ρ.spoke e 4).symm := by
      have h : H.ρ.fdart (H.ρ.fdart e 4).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 4).symm 1) :=
        H.ρ.fdart_succ _ 1
      rw [S12.fdart_symm_last H e 4 2 h4, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
      exact h
    have hz1 : (H.ρ.spoke e 4).symm = H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 3).symm := by
      have h : H.ρ.fdart (H.ρ.fdart e 3).symm 4 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 3).symm 3) :=
        H.ρ.fdart_succ _ 3
      rw [S12.fdart_symm_last H e 3 4 h3, H.ρ.facePerm_apply] at h
      exact h
    have hz3 : H.ρ.rot (H.ρ.spoke e 5).symm = (H.ρ.fdart (H.ρ.fdart e 3).symm 3).symm := by
      rw [hz2, hz1, H.ρ.rot_rot_rot H.cubic]
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 3).symm 3).symm = _
    rw [← hz3, ← H.ρ.facePerm_apply, H.ρ.face_facePerm, H.ρ.face_spoke]
  have nS1 : H.ρ.nbr (H.ρ.fdart e 2).symm 1 = H.ρ.nbr e 1 := S12.nbr_symm_one H e 1
  have nS5 : H.ρ.nbr (H.ρ.fdart e 2).symm 5 = H.ρ.nbr e 3 := S12.nbr_symm_last H e 2 5 h2
  have nS2 : H.ρ.nbr (H.ρ.fdart e 2).symm 2 = H.ρ.nbr e 0 := by
    have hx1 : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.rot (H.ρ.spoke e 2).symm := by
      have h : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 1) :=
        H.ρ.fdart_succ _ 1
      rw [h, S12.fdart_symm_one, H.ρ.facePerm_apply]
    have hx3 : (H.ρ.spoke e 2).symm = H.ρ.rot (H.ρ.spoke e 1).symm := by
      have h : H.ρ.fdart (H.ρ.fdart e 1).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 1).symm 1) :=
        H.ρ.fdart_succ _ 1
      rw [S12.fdart_symm_last H e 1 2 h1, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
      exact h
    have hr1 : H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 2) = (H.ρ.spoke e 1).symm := by
      rw [hx1, hx3, H.ρ.rot_rot_rot H.cubic]
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm = _
    rw [← H.ρ.face_rot, hr1]
    exact H.ρ.face_spoke_succ_symm e H.cubic 0
  -- `y'`: the third face at `c'` is the face across the dart `2` of `F` and across the dart `4` of `S`
  have hc : H.ρ.fvert (H.ρ.fdart e 2).symm 5 = (H.ρ.fdart (H.ρ.fdart e 3).symm 2).fst := by
    show (H.ρ.fdart (H.ρ.fdart e 2).symm 5).fst = _
    rw [S12.fdart_symm_last H e 2 5 h2]
    have a := H.ρ.snd_fdart (H.ρ.fdart e 3).symm 1
    rw [S12.fdart_symm_one] at a
    exact a
  have nS4 : H.ρ.nbr (H.ρ.fdart e 2).symm 4 = H.ρ.nbr (H.ρ.fdart e 3).symm 2 := by
    have hmem : (H.ρ.fdart (H.ρ.fdart e 3).symm 2).fst ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart e 2).symm 4) := by
      rw [← hc]
      exact S12.fvert_succ_mem_nbr H _ 4
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic _ hmem with h | h | h
    · rw [H.ρ.face_fdart] at h
      exact absurd (h.trans nS5.symm) (hne_S (by norm_num) (by norm_num))
    · rw [H.ρ.face_rot] at h
      exact h
    · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 2)) = (H.ρ.fdart (H.ρ.fdart e 3).symm 1).symm :=
        S12.rot_rot_fdart_succ H _ 1
      rw [e2] at h
      exact absurd (h.trans nF1) (S12.nbr_ne_face' H (H.ρ.fdart e 2).symm 4).symm
  -- the vertices `w4`, `a'`, `b'` of `F` are not on `S`
  have hp0S : H.ρ.fvert (H.ρ.fdart e 3).symm 0 ∉ H.ρ.faceVerts (H.ρ.nbr e 2) := by
    rw [H.ρ.fvert_symm_zero e 3]
    intro hm
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 4) hm with h | h | h
    · rw [H.ρ.face_fdart] at h
      exact S12.nbr_ne_face' H e 2 h.symm
    · rw [H.ρ.face_rot] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 2) = H.ρ.faceLen (H.ρ.nbr e 4) := congrArg H.ρ.faceLen h
      omega
    · have e4 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 4)) = (H.ρ.fdart e 3).symm := S12.rot_rot_fdart_succ H e 3
      rw [e4] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 2) = H.ρ.faceLen (H.ρ.nbr e 3) := congrArg H.ρ.faceLen h
      omega
  have hp4S : H.ρ.fvert (H.ρ.fdart e 3).symm 4 ∉ H.ρ.faceVerts (H.ρ.nbr e 2) := by
    intro hm
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 3).symm 4) hm with h | h | h
    · rw [H.ρ.face_fdart] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 2) = H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) := congrArg H.ρ.faceLen h
      omega
    · rw [H.ρ.face_rot] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 2) = H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart e 3).symm 4) :=
        congrArg H.ρ.faceLen h
      rw [nF4] at hl
      omega
    · have e3 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 4)) = (H.ρ.fdart (H.ρ.fdart e 3).symm 3).symm :=
        S12.rot_rot_fdart_succ H _ 3
      rw [e3] at h
      have h' : H.ρ.nbr e 2 = H.ρ.nbr e 5 := h.trans nF3
      exact hne_f (by norm_num) (by norm_num) h'
  have hbS : H.ρ.fvert (H.ρ.fdart e 3).symm 3 ∉ H.ρ.faceVerts (H.ρ.nbr e 2) := by
    intro hm
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 3).symm 3) hm with h | h | h
    · rw [H.ρ.face_fdart] at h
      have hl : H.ρ.faceLen (H.ρ.nbr e 2) = H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) := congrArg H.ρ.faceLen h
      omega
    · rw [H.ρ.face_rot] at h
      have h' : H.ρ.nbr e 2 = H.ρ.nbr e 5 := h.trans nF3
      exact hne_f (by norm_num) (by norm_num) h'
    · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 3).symm 3)) = (H.ρ.fdart (H.ρ.fdart e 3).symm 2).symm :=
        S12.rot_rot_fdart_succ H _ 2
      rw [e2] at h
      exact hne_F (show 1 < 2 by norm_num) (by norm_num) (nF1.trans h)
  -- the vertex `s2'` of `S` lies on `Y = nbr e 5` (else the tree `Y, F, S` closes a 16-cycle)
  have hs2 : H.ρ.fvert (H.ρ.fdart e 2).symm 4 ∈ H.ρ.faceVerts (H.ρ.nbr e 5) := by
    by_contra hs2
    have hdis : Disjoint (H.ρ.faceVerts (H.ρ.nbr e 5)) (H.ρ.faceVerts (H.ρ.nbr e 2)) := by
      rw [Finset.disjoint_left]
      intro v hvY hvS
      obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists (H.ρ.fdart e 2).symm v).1 hvS
      rw [hS6] at hj
      interval_cases j
      · rw [H.ρ.fvert_symm_zero e 2] at hvY
        rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 3) hvY with h | h | h
        · rw [H.ρ.face_fdart] at h
          exact S12.nbr_ne_face' H e 5 h.symm
        · rw [H.ρ.face_rot] at h
          exact hne_f (show 3 < 5 by norm_num) (by norm_num) h.symm
        · have e3 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 3)) = (H.ρ.fdart e 2).symm := S12.rot_rot_fdart_succ H e 2
          rw [e3] at h
          exact hne_f (show 2 < 5 by norm_num) (by norm_num) h.symm
      · rw [H.ρ.fvert_symm_one e 2] at hvY
        rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 2) hvY with h | h | h
        · rw [H.ρ.face_fdart] at h
          exact S12.nbr_ne_face' H e 5 h.symm
        · rw [H.ρ.face_rot] at h
          exact hne_f (show 2 < 5 by norm_num) (by norm_num) h.symm
        · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 2)) = (H.ρ.fdart e 1).symm := S12.rot_rot_fdart_succ H e 1
          rw [e2] at h
          exact hne_f (show 1 < 5 by norm_num) (by norm_num) h.symm
      · rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 2).symm 2) hvY with h | h | h
        · rw [H.ρ.face_fdart] at h
          exact hne_f (show 2 < 5 by norm_num) (by norm_num) h.symm
        · rw [H.ρ.face_rot] at h
          have h' : H.ρ.nbr e 5 = H.ρ.nbr e 0 := h.trans nS2
          exact hne_f (show 0 < 5 by norm_num) (by norm_num) h'.symm
        · have e1 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 2)) =
              (H.ρ.fdart (H.ρ.fdart e 2).symm 1).symm := S12.rot_rot_fdart_succ H _ 1
          rw [e1] at h
          have h' : H.ρ.nbr e 5 = H.ρ.nbr e 1 := h.trans nS1
          exact hne_f (show 1 < 5 by norm_num) (by norm_num) h'.symm
      · rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 2).symm 3) hvY with h | h | h
        · rw [H.ρ.face_fdart] at h
          exact hne_f (show 2 < 5 by norm_num) (by norm_num) h.symm
        · rw [H.ρ.face_rot] at h
          apply hs2
          rw [h]
          exact S12.fvert_succ_mem_nbr H _ 3
        · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 3)) =
              (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm := S12.rot_rot_fdart_succ H _ 2
          rw [e2] at h
          have h' : H.ρ.nbr e 5 = H.ρ.nbr e 0 := h.trans nS2
          exact hne_f (show 0 < 5 by norm_num) (by norm_num) h'.symm
      · exact hs2 hvY
      · rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 2).symm 5) hvY with h | h | h
        · rw [H.ρ.face_fdart] at h
          exact hne_f (show 2 < 5 by norm_num) (by norm_num) h.symm
        · rw [H.ρ.face_rot] at h
          have h' : H.ρ.nbr e 5 = H.ρ.nbr e 3 := h.trans nS5
          exact hne_f (show 3 < 5 by norm_num) (by norm_num) h'.symm
        · have e4 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 5)) =
              (H.ρ.fdart (H.ρ.fdart e 2).symm 4).symm := S12.rot_rot_fdart_succ H _ 4
          rw [e4] at h
          apply hs2
          rw [h]
          exact S12.fvert_mem_nbr H _ 4
    -- the tree `Y, F, S`
    have hna : ¬ H.FaceAdj (H.ρ.nbr e 2) (H.ρ.nbr e 5) := H.not_faceAdj_of_disjoint hdis.symm
    have hadjFY : H.FaceAdj (H.ρ.nbr e 3) (H.ρ.nbr e 5) := by
      have a := S12.faceAdj_nbr H (H.ρ.fdart e 3).symm 3
      rw [nF3] at a
      exact H.faceAdj_comm a
    have hadjSF : H.FaceAdj (H.ρ.nbr e 2) (H.ρ.nbr e 3) := H.faceAdj_comm (S12.faceAdj_spoke H e 2)
    have hYF : H.ρ.nbr e 5 ≠ H.ρ.nbr e 3 := fun h => by
      have hl := congrArg H.ρ.faceLen h
      omega
    have hYS : H.ρ.nbr e 5 ≠ H.ρ.nbr e 2 := fun h => by
      have hl := congrArg H.ρ.faceLen h
      omega
    have hFS : H.ρ.nbr e 3 ≠ H.ρ.nbr e 2 := fun h => by
      have hl := congrArg H.ρ.faceLen h
      omega
    let Fm : ℕ → H.ρ.Face := fun k => if k = 0 then H.ρ.nbr e 5 else if k = 1 then H.ρ.nbr e 3 else H.ρ.nbr e 2
    have hinj : ∀ a ≤ 2, ∀ b ≤ 2, Fm a = Fm b → a = b := by
      intro a ha b hb hab
      interval_cases a <;> interval_cases b
      all_goals first
        | rfl
        | exact absurd hab hYF
        | exact absurd hab.symm hYF
        | exact absurd hab hYS
        | exact absurd hab.symm hYS
        | exact absurd hab hFS
        | exact absurd hab.symm hFS
    have htree : ∀ a, 1 ≤ a → a ≤ 2 → ∃! b, b < a ∧ H.FaceAdj (Fm a) (Fm b) := by
      intro a h1a ha2
      interval_cases a
      · refine ⟨0, ⟨by norm_num, hadjFY⟩, fun b hb => ?_⟩
        have := hb.1
        omega
      · refine ⟨1, ⟨by norm_num, hadjSF⟩, fun b hb => ?_⟩
        obtain ⟨hb2, hbadj⟩ := hb
        interval_cases b
        · exact absurd hbadj hna
        · rfl
    apply H.item22_one 2 4 (by norm_num) (by norm_num) Fm hinj htree
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    show H.ρ.faceLen (H.ρ.nbr e 5) + H.ρ.faceLen (H.ρ.nbr e 3) + H.ρ.faceLen (H.ρ.nbr e 2) = 2 * 2 + 2 ^ 4
    norm_num [h5, h3, h2]
  -- the chord `b' s2'` (Lemma 1.3 for `Y` and `y'`)
  have hbY : H.ρ.fvert (H.ρ.fdart e 3).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 5) := by
    rw [← nF3]
    exact S12.fvert_mem_nbr H _ 3
  have hby : H.ρ.fvert (H.ρ.fdart e 3).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart e 3).symm 2) :=
    S12.fvert_succ_mem_nbr H _ 2
  have hsy : H.ρ.fvert (H.ρ.fdart e 2).symm 4 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart e 3).symm 2) := by
    rw [← nS4]
    exact S12.fvert_mem_nbr H _ 4
  have hYy : H.ρ.nbr e 5 ≠ H.ρ.nbr (H.ρ.fdart e 3).symm 2 := by
    rw [← nF3]
    exact (hne_F (by norm_num) (by norm_num)).symm
  have hs2S : H.ρ.fvert (H.ρ.fdart e 2).symm 4 ∈ H.ρ.faceVerts (H.ρ.nbr e 2) := H.ρ.fvert_mem_faceVerts _ 4
  have hbs : H.ρ.fvert (H.ρ.fdart e 3).symm 3 ≠ H.ρ.fvert (H.ρ.fdart e 2).symm 4 := fun h =>
    hbS (by rw [h]; exact hs2S)
  obtain ⟨hadj, -, -⟩ := H.lemma13 _ _ hYy (Or.inl hYn) _ _ hbs hbY hs2 hby hsy
  -- the 8-cycle `b' a' w4 w3 w2 t1 s1' s2'`
  have hw3 : H.ρ.fvert (H.ρ.fdart e 3).symm 1 = H.ρ.fvert (H.ρ.fdart e 2).symm 0 :=
    (H.ρ.fvert_symm_one e 3).trans (H.ρ.fvert_symm_zero e 2).symm
  have hnd : [H.ρ.fvert (H.ρ.fdart e 3).symm 3, H.ρ.fvert (H.ρ.fdart e 3).symm 4,
      H.ρ.fvert (H.ρ.fdart e 3).symm 0, H.ρ.fvert (H.ρ.fdart e 3).symm 1, H.ρ.fvert (H.ρ.fdart e 2).symm 1,
      H.ρ.fvert (H.ρ.fdart e 2).symm 2, H.ρ.fvert (H.ρ.fdart e 2).symm 3,
      H.ρ.fvert (H.ρ.fdart e 2).symm 4].Nodup := by
    have hL : [H.ρ.fvert (H.ρ.fdart e 3).symm 3, H.ρ.fvert (H.ρ.fdart e 3).symm 4,
        H.ρ.fvert (H.ρ.fdart e 3).symm 0, H.ρ.fvert (H.ρ.fdart e 3).symm 1, H.ρ.fvert (H.ρ.fdart e 2).symm 1,
        H.ρ.fvert (H.ρ.fdart e 2).symm 2, H.ρ.fvert (H.ρ.fdart e 2).symm 3, H.ρ.fvert (H.ρ.fdart e 2).symm 4] =
        [3, 4, 0, 1].map (H.ρ.fvert (H.ρ.fdart e 3).symm) ++ [1, 2, 3, 4].map (H.ρ.fvert (H.ρ.fdart e 2).symm) :=
      rfl
    rw [hL, List.nodup_append]
    refine ⟨fvert_map_nodup H _ _ (by decide) (fun i hi => ?_), fvert_map_nodup H _ _ (by decide) (fun i hi => ?_),
      ?_⟩
    · rw [hF5]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · rw [hS6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hyS : H.ρ.fvert (H.ρ.fdart e 2).symm j ∈ H.ρ.faceVerts (H.ρ.nbr e 2) := H.ρ.fvert_mem_faceVerts _ j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl | rfl | rfl
      · exact hbS (by rw [hxy]; exact hyS)
      · exact hp4S (by rw [hxy]; exact hyS)
      · exact hp0S (by rw [hxy]; exact hyS)
      · rw [hw3] at hxy
        have hj6 : j < H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 2).symm) := by rw [hS6]; omega
        have := H.ρ.fvert_injOn (H.ρ.fdart e 2).symm (H.faceCycle _) (by rw [hS6]; norm_num) hj6 hxy
        omega
  have a40 : G.Adj (H.ρ.fvert (H.ρ.fdart e 3).symm 4) (H.ρ.fvert (H.ρ.fdart e 3).symm 0) := by
    have a : G.Adj (H.ρ.fvert (H.ρ.fdart e 3).symm 4) (H.ρ.fvert (H.ρ.fdart e 3).symm 5) :=
      H.ρ.adj_fvert_succ _ 4
    have hl := H.ρ.fvert_faceLen (H.ρ.fdart e 3).symm
    rw [hF5] at hl
    rw [hl] at a
    exact a
  have a3S : G.Adj (H.ρ.fvert (H.ρ.fdart e 3).symm 1) (H.ρ.fvert (H.ρ.fdart e 2).symm 1) := by
    rw [hw3]
    exact H.ρ.adj_fvert_succ _ 0
  have hcyc := isCyc8 hnd (H.ρ.adj_fvert_succ _ 3) a40 (H.ρ.adj_fvert_succ _ 0) a3S
    (H.ρ.adj_fvert_succ _ 1) (H.ρ.adj_fvert_succ _ 2) (H.ρ.adj_fvert_succ _ 3) hadj.symm
  exact H.noU7 _ hcyc (by show 8 ∈ HK.U7; decide)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.win9356
#print axioms Erdos64.Planar.Top.T54M.win3653
