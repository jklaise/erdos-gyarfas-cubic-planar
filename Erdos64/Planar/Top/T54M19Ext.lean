/-
Erdős Problem 64 for cubic planar graphs: a key-2 cluster (plain) of `Π_f` has no 9-face before its path with a
3-face before that: the extension `hk02 ⊂ hk15` (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M19IP

/-!
# The extension `hk02 ⊂ hk15`

Labels of `hk02`: `T = [3,1,0]` (`t = 3`), `F = [3,5,4,2,1]` (`a = 5`, `q = 4`), path `0,1,2`. Let `X0` be the face
before the path (the walk `a → t → v₀ → v₋₁ → apex → …`, as in `k04f_x0`) and `T2` the face before `X0`. If `|X0| = 9`
and `|T2| = 3`, then `T2, X0` and the cluster form a cluster of type `hk15 = (3,9,3,5)` (labels of `T54M19IP.lean`:
`sinv19`, `pinv19`, `rr19`, two new faces). This contradicts `c ∈ Π_f` (`rel_ext_false`). The new vertices are the
vertices `3..8` of `X0` and `v₋₂` (off `X0`: `not_mem_of_edge`); `injN_face1` is `injN_face` with one new vertex off
the new face.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Injectivity of the new labels: every new label but `l0` lies on the face of `E` at the positions `npos`; the
vertex `w0` of `l0` is off that face and differs from every old vertex. -/
theorem injN_face1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (sinv : List ℕ) (E : G.Dart) (L : ℕ)
    (hL : H.ρ.faceLen (H.ρ.face E) = L) (npos : List ℕ) (n' l0 : ℕ) (w0 : V)
    (hpos : ∀ a < n', c.T.n ≤ sinv.getD a c.T.n → a ≠ l0 → npos.getD a 0 < L)
    (hnn : ∀ a < n', ∀ b < n', c.T.n ≤ sinv.getD a c.T.n → c.T.n ≤ sinv.getD b c.T.n → a ≠ l0 → b ≠ l0 →
      npos.getD a 0 = npos.getD b 0 → a = b)
    (hno : ∀ a < n', c.T.n ≤ sinv.getD a c.T.n → a ≠ l0 → ∀ v : Fin c.T.n, c.φ v ≠ H.ρ.fvert E (npos.getD a 0))
    (hw0E : w0 ∉ H.ρ.faceVerts (H.ρ.face E)) (hw0 : ∀ v : Fin c.T.n, c.φ v ≠ w0) :
    ∀ a < n', ∀ b < n', c.T.n ≤ sinv.getD a c.T.n →
      phiI c sinv (fun l => if l = l0 then w0 else H.ρ.fvert E (npos.getD l 0)) a =
        phiI c sinv (fun l => if l = l0 then w0 else H.ρ.fvert E (npos.getD l 0)) b → a = b := by
  intro a ha b hb hna hab
  rw [phiI_new c sinv _ a hna] at hab
  by_cases hnb : c.T.n ≤ sinv.getD b c.T.n
  · rw [phiI_new c sinv _ b hnb] at hab
    by_cases ha0 : a = l0
    · by_cases hb0 : b = l0
      · rw [ha0, hb0]
      · exfalso
        simp only [if_pos ha0, if_neg hb0] at hab
        exact hw0E (by rw [hab]; exact H.ρ.fvert_mem_faceVerts_ex E _)
    · by_cases hb0 : b = l0
      · exfalso
        simp only [if_neg ha0, if_pos hb0] at hab
        exact hw0E (by rw [← hab]; exact H.ρ.fvert_mem_faceVerts_ex E _)
      · simp only [if_neg ha0, if_neg hb0] at hab
        apply hnn a ha b hb hna hnb ha0 hb0
        by_contra hne
        exact ne_fvert E L hL (hpos a ha hna ha0) (hpos b hb hnb hb0) hne hab
  · rw [phiI_old c sinv _ b ⟨sinv.getD b c.T.n, by omega⟩ rfl] at hab
    by_cases ha0 : a = l0
    · simp only [if_pos ha0] at hab
      exact absurd hab.symm (hw0 _)
    · simp only [if_neg ha0] at hab
      exact absurd hab.symm (hno a ha hna ha0 _)

/-- The positions on `X0` of the new labels other than `0` (labels of `hk15`). -/
theorem npos19_ok : ∀ a < 13, 6 ≤ sinv19.getD a 6 → a ≠ 0 →
    3 ≤ [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0 ∧ [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0 < 9 := by
  decide

theorem npos19_inj : ∀ a < 13, ∀ b < 13, 6 ≤ sinv19.getD a 6 → 6 ≤ sinv19.getD b 6 → a ≠ 0 → b ≠ 0 →
    [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0 = [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD b 0 → a = b := by
  have h : ∀ a < 13, ∀ b < 13, 6 ≤ sinv19.getD a 6 → 6 ≤ sinv19.getD b 6 →
      [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0 = [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD b 0 → a = b := by
    decide
  exact fun a ha b hb h1 h2 _ _ h5 => h a ha b hb h1 h2 h5

/-- `rot` of the reverse of `fdart d j` (as `k10e_rot_fdart_symm`, `T54MK10E.lean`). -/
theorem k19_rot_fdart_symm (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.fdart d j).symm = H.ρ.fdart d (j + 1) := by
  rw [H.ρ.fdart_succ, H.ρ.facePerm_apply]

/-- **Key 2, plain: no 9-face before the path with a 3-face before it.** -/
theorem k2f_x15 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 2 false)
    (hX9 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 9)
    (hT3 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 2)) = 3) : False := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  have hn6 : c.T.n = 6 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 5 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5 := by rw [L72.face_len_tv c 1 m1, L1]
  -- darts of the type faces
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hS : H.ρ.fdart (c.dart ⟨1, m1⟩) 3 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 3 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  have p1 : H.ρ.fdart (c.dart ⟨1, m1⟩) (4 + 1) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨1, m1⟩) 0
    rw [l1] at h
    exact h
  -- the dart of `f` before the path
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k19_rot_fdart_symm H, hper]
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k19_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [hP, SimpleGraph.Dart.symm_symm] at h
    exact h
  have r4a : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    rw [k19_rot_fdart_symm H, p0]
  have r4b : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := k19_rot_fdart_symm H (c.dart ⟨1, m1⟩) 4
    rw [hQ, SimpleGraph.Dart.symm_symm, p1] at h
    exact h
  have rr0 : H.ρ.rot (H.ρ.rot c.d₀) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  -- the walk along `X0` from `E = a → t`
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r4b, ← r4a, H.ρ.rot_rot_rot H.cubic]
  have s0 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r0, rr0]
  have f1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm, s1]
  have f2 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1) =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s0]
  have f3 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1 + 1) = H.ρ.spoke c.d₀ (H.ρ.faceLen f - 1) := by
    rw [H.ρ.fdart_succ _ (0 + 1 + 1), f2, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]
    rfl
  have hXE : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))) = _
    rw [H.ρ.face_rot, ← f2, H.ρ.face_fdart]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) = 9 := by rw [← hXE]; exact hX9
  have hEn : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the vertices `0..4` of `X0`
  have e0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 0 = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 :=
    H.ρ.fvert_symm_zero _ 0
  have e1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 1 = H.ρ.fvert (c.dart ⟨1, m1⟩) 0 :=
    H.ρ.fvert_symm_one _ 0
  have e2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 2 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have e3 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 3 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have e4 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4 = (H.ρ.spoke c.d₀ (H.ρ.faceLen f - 1)).snd := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1 + 1)
    rw [f3] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm j ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEne : ∀ m (hm : m < c.T.faces.length), H.ρ.faceLen (H.ρ.face (c.dart ⟨m, hm⟩)) ≠ 9 →
      H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ≠ H.ρ.face (c.dart ⟨m, hm⟩) := by
    intro m hm h9 h
    rw [← h, hE9] at h9
    exact h9 rfl
  have hEf : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE9] at h'
    omega
  -- the type vertex 1 is not on `X0` (the edge `1 0` lies on `T` and `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
    have hy : (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).snd ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
      rw [H.ρ.snd_fdart]
      have h := hmemE 2
      rw [e2] at h
      exact h
    refine not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 1) hy ?_ ?_
    · rw [H.ρ.face_fdart]
      exact hEne 0 m0 (by rw [l0]; norm_num)
    · rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
      exact hEf
  -- the type vertex 3 has the neighbours 5, 0, 1
  have nadj3 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 1 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 2 →
      x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 1 → ¬ G.Adj x (H.ρ.fvert (c.dart ⟨1, m1⟩) 0) := by
    intro x h0 h1 h2
    have g1 : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
      rw [← r4b, ← r4a, H.ρ.rot_rot_rot H.cubic]
    have g2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0)) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
      rw [g1, r4a]
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 0) x ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact h0
    · rw [g1]
      exact h1
    · rw [g2, H.ρ.snd_fdart]
      exact h2
  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
    rw [← e1]
    exact hmemE 1
  -- the type vertices 2 and 4 are not on `X0` (both lie on `F` with 3, and are not adjacent to 3)
  have off2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 3 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 3 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 1 (by omega) (by omega) (by rw [hT]; decide)))
  have off4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 2 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 2 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 1 (by omega) (by omega) (by rw [hT]; decide)))
  -- `f`: its vertices and its normality
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have vv1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 = H.ρ.fvert c.d₀ 1 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).fst = _
    rw [hP]
    exact H.ρ.snd_fdart c.d₀ 0
  have vv2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 = H.ρ.fvert c.d₀ 2 := by
    show (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).fst = _
    rw [hS]
    exact H.ρ.snd_fdart c.d₀ 1
  have vv0 : H.ρ.fvert (c.dart ⟨0, m0⟩) 2 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨0, m0⟩) 1
    rw [hP] at h
    exact h.symm
  have hFn : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.face (H.ρ.fdart c.d₀ 1).symm := by
    rw [← hS, H.ρ.face_fdart]
  -- the face `T2` and the vertex `v₋₂`
  have hn2 : 2 ≤ H.ρ.faceLen f := by omega
  have t0 : H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 0 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    rw [H.ρ.fvert_symm_zero, show H.ρ.faceLen f - 2 + 1 = H.ρ.faceLen f - 1 by omega]
  have t1 : H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 1 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) :=
    H.ρ.fvert_symm_one _ _
  have t2 : H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 2 = (H.ρ.spoke c.d₀ (H.ρ.faceLen f - 1)).snd := by
    show (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 2).fst = _
    rw [S12.fdart_symm_last H c.d₀ (H.ρ.faceLen f - 2) 2 hT3,
      show H.ρ.faceLen f - 2 + 1 = H.ρ.faceLen f - 1 by omega]
    rfl
  have hT2L : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm) = 3 := hT3
  have offm2 : H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) ∉
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
    have hy : (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).snd ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
      rw [H.ρ.snd_fdart, show H.ρ.faceLen f - 2 + 1 = H.ρ.faceLen f - 1 by omega, ← e3]
      exact hmemE 3
    refine not_mem_of_edge H _ hEn (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)) hy ?_ ?_
    · rw [H.ρ.face_fdart, c.face_d₀]
      exact hEf
    · intro h
      have h' := congrArg H.ρ.faceLen h
      rw [hE9, hT2L] at h'
      omega
  have hmemf : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts (H.ρ.face c.d₀) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  -- the old vertices as vertices of the type faces
  have c0 : c.φ ⟨0, by omega⟩ = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 :=
    (fvert_tv_nat c 0 m0 2 ⟨0, by omega⟩ 0 rfl (by rw [hT]; decide)).symm
  have c1 : c.φ ⟨1, by omega⟩ = H.ρ.fvert (c.dart ⟨0, m0⟩) 1 :=
    (fvert_tv_nat c 0 m0 1 ⟨1, by omega⟩ 1 rfl (by rw [hT]; decide)).symm
  have c2 : c.φ ⟨2, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 :=
    (fvert_tv_nat c 1 m1 3 ⟨2, by omega⟩ 2 rfl (by rw [hT]; decide)).symm
  have c3 : c.φ ⟨3, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 0 :=
    (fvert_tv_nat c 1 m1 0 ⟨3, by omega⟩ 3 rfl (by rw [hT]; decide)).symm
  have c4 : c.φ ⟨4, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 2 :=
    (fvert_tv_nat c 1 m1 2 ⟨4, by omega⟩ 4 rfl (by rw [hT]; decide)).symm
  have c5 : c.φ ⟨5, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 :=
    (fvert_tv_nat c 1 m1 1 ⟨5, by omega⟩ 5 rfl (by rw [hT]; decide)).symm
  -- `q` is not `v₋₂` (Lemma 1.3 at the edge `1` of `f`)
  have hq : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) := by
    intro h
    have hxF : H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 1).symm) := by
      rw [← h, ← hFn]
      exact H.ρ.fvert_mem_faceVerts_ex _ 2
    have hxf : H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 1)) := by
      rw [H.ρ.face_fdart]
      exact hmemf _
    have hn' : H.ρ.face (H.ρ.fdart c.d₀ 1) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart c.d₀ 1).symm ∉ H.exc := by
      right
      rw [← hFn]
      exact H.normal_of_faceLen_le (by rw [l1]; norm_num)
    rcases H.common_vertex_two_faces (H.ρ.fdart c.d₀ 1) hn' hxf hxF with h' | h'
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) h'
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) (h'.trans (H.ρ.snd_fdart c.d₀ 1))
  -- the extension to `hk15`
  have hw0 : ∀ v : Fin c.T.n, c.φ v ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) := by
    intro v
    obtain ⟨v, hv⟩ := v
    have hv6 : v < 6 := by omega
    have onE : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm j ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) :=
      fun j h => offm2 (by rw [← h]; exact hmemE j)
    interval_cases v
    · rw [c0, vv0]
      exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega)
    · rw [c1, vv1]
      exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega)
    · rw [c2, vv2]
      exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega)
    · rw [c3, ← e1]
      exact onE 1
    · rw [c4]
      exact hq
    · rw [c5, ← e0]
      exact onE 0
  have hno : ∀ a < (Tree.tdxKeyT 15 false).n,
      c.T.n ≤ sinv19.getD a c.T.n → a ≠ 0 → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0) := by
    intro a ha hna ha0 v
    have hpos : 3 ≤ [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0 ∧ [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0 < 9 := by
      rw [hn6] at hna
      rw [show (Tree.tdxKeyT 15 false).n = 13 from by decide] at ha
      exact npos19_ok a ha hna ha0
    obtain ⟨v, hv⟩ := v
    have hv6 : v < 6 := by omega
    have hpE : ∀ j < 3, ∀ k, H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0) := by
      intro j hj k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) hpos.2 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hpE 2 (by norm_num) _ (e2.trans c0.symm)
    · exact hoff _ (by rw [c1]; exact off1)
    · exact hoff _ (by rw [c2]; exact off2)
    · exact hpE 1 (by norm_num) _ (e1.trans c3.symm)
    · exact hoff _ (by rw [c4]; exact off4)
    · exact hpE 0 (by norm_num) _ (e0.trans c5.symm)
  have hm01 : ∀ m' < (Tree.tdxKeyT 15 false).faces.length,
      c.T.faces.length ≤ pinv19.getD m' c.T.faces.length → m' = 0 ∨ m' = 1 := by
    rw [hT]; decide
  have hTlen : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 2)) = 3 := by
    rw [H.ρ.face_fdart]
    exact hT3
  have hXlen : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4)) = 9 := by
    rw [H.ρ.face_fdart]
    exact hE9
  obtain ⟨s13, s4, s5, s03, s19, sl0, sl1, spath, spath2⟩ := x15_shape
  -- the new vertices and the new darts
  obtain ⟨NEWV, hNEWV⟩ : ∃ g : ℕ → V, g = fun l => if l = 0 then H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2)
      else H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0].getD l 0) :=
    ⟨_, rfl⟩
  obtain ⟨DNEW, hDNEW⟩ : ∃ g : ℕ → G.Dart, g = fun m' => if m' = 0 then
      H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 2 else H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4 :=
    ⟨_, rfl⟩
  have D0 : DNEW 0 = H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 2 := by rw [hDNEW]; rfl
  have D1 : DNEW 1 = H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4 := by rw [hDNEW]; rfl
  have nw : ∀ l, c.T.n ≤ sinv19.getD l c.T.n ↔ 6 ≤ sinv19.getD l 6 := fun l => by rw [hn6]
  have N0 : phiI c sinv19 NEWV 0 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) := by
    rw [phiI_new c sinv19 NEWV 0 ((nw 0).2 (by decide)), hNEWV]
    rfl
  have N1 : phiI c sinv19 NEWV 1 = H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 3 := by
    rw [phiI_new c sinv19 NEWV 1 ((nw 1).2 (by decide)), hNEWV]
    rfl
  have N5 : phiI c sinv19 NEWV 5 = H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4 := by
    rw [phiI_new c sinv19 NEWV 5 ((nw 5).2 (by decide)), hNEWV]
    rfl
  have N8 : phiI c sinv19 NEWV 8 = H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 8 := by
    rw [phiI_new c sinv19 NEWV 8 ((nw 8).2 (by decide)), hNEWV]
    rfl
  have N9 : phiI c sinv19 NEWV 9 = H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 7 := by
    rw [phiI_new c sinv19 NEWV 9 ((nw 9).2 (by decide)), hNEWV]
    rfl
  have N10 : phiI c sinv19 NEWV 10 = H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 6 := by
    rw [phiI_new c sinv19 NEWV 10 ((nw 10).2 (by decide)), hNEWV]
    rfl
  have N11 : phiI c sinv19 NEWV 11 = H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 5 := by
    rw [phiI_new c sinv19 NEWV 11 ((nw 11).2 (by decide)), hNEWV]
    rfl
  have so : ∀ l k, sinv19.getD l 6 = k → sinv19.getD l c.T.n = k := fun l k h => by rw [hn6]; exact h
  have O2 : phiI c sinv19 NEWV 2 = c.φ ⟨0, by omega⟩ := phiI_old c sinv19 NEWV 2 _ (so 2 0 (by decide))
  have O3 : phiI c sinv19 NEWV 3 = c.φ ⟨1, by omega⟩ := phiI_old c sinv19 NEWV 3 _ (so 3 1 (by decide))
  have O4 : phiI c sinv19 NEWV 4 = c.φ ⟨2, by omega⟩ := phiI_old c sinv19 NEWV 4 _ (so 4 2 (by decide))
  have O6 : phiI c sinv19 NEWV 6 = c.φ ⟨3, by omega⟩ := phiI_old c sinv19 NEWV 6 _ (so 6 3 (by decide))
  have O7 : phiI c sinv19 NEWV 7 = c.φ ⟨5, by omega⟩ := phiI_old c sinv19 NEWV 7 _ (so 7 5 (by decide))
  have hm01 : ∀ m' < (Tree.tdxKeyT 15 false).faces.length,
      c.T.faces.length ≤ pinv19.getD m' c.T.faces.length → m' = 0 ∨ m' = 1 := by
    rw [hT]; decide
  have hTlen : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)).symm 2)) = 3 := by
    rw [H.ρ.face_fdart]
    exact hT3
  have hXlen : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4)) = 9 := by
    rw [H.ρ.face_fdart]
    exact hE9
  have hinj : ∀ a < (Tree.tdxKeyT 15 false).n, ∀ b < (Tree.tdxKeyT 15 false).n,
      c.T.n ≤ sinv19.getD a c.T.n → phiI c sinv19 NEWV a = phiI c sinv19 NEWV b → a = b := by
    rw [hNEWV]
    refine injN_face1 c sinv19 _ 9 hE9 _ _ 0 _ ?_ ?_ hno offm2 hw0
    · intro a ha hna ha0
      rw [s13] at ha
      exact (npos19_ok a ha ((nw a).1 hna) ha0).2
    · intro a ha b hb hna hnb ha0 hb0
      rw [s13] at ha hb
      exact npos19_inj a ha b hb ((nw a).1 hna) ((nw b).1 hnb) ha0 hb0
  refine rel_ext_false H c hc (Tree.tdxKeyT 15 false) x15_mem sinv19 pinv19 rr19 NEWV DNEW
    (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 2)) (by rw [H.ρ.face_fdart, c.face_d₀])
    (by rw [hT]; exact x15_sinj) hinj ?_ (by rw [hT]; exact x15_hold) ?_ ?_ ?_ (by rw [hT]; exact x15_cov)
    1 (by rw [s4]; norm_num) (by rw [hT]; decide) ?_
  · -- the path of `hk15`: `v₋₂, v₋₁, v₀, v₁, v₂`
    intro i hi
    rw [s5] at hi
    rw [spath i hi, H.ρ.fvert_fdart]
    interval_cases i
    · rw [N0, Nat.zero_add]
    · rw [N1, e3, show 1 + (H.ρ.faceLen f - 2) = H.ρ.faceLen f - 1 by omega]
    · rw [O2, c0, vv0, show 2 + (H.ρ.faceLen f - 2) = 0 + H.ρ.faceLen f by omega,
        H.ρ.fvert_add_len c.d₀ _ hfL 0]
    · rw [O3, c1, vv1, show 3 + (H.ρ.faceLen f - 2) = 1 + H.ρ.faceLen f by omega,
        H.ρ.fvert_add_len c.d₀ _ hfL 1]
    · rw [O4, c2, vv2, show 4 + (H.ρ.faceLen f - 2) = 2 + H.ρ.faceLen f by omega,
        H.ρ.fvert_add_len c.d₀ _ hfL 2]
  · -- the new faces are not `f`
    intro m' hm' hn h
    rcases hm01 m' hm' hn with rfl | rfl
    · rw [D0] at h
      rw [h] at hTlen
      omega
    · rw [D1] at h
      rw [h] at hXlen
      omega
  · -- their lengths
    intro m' hm' hn
    rcases hm01 m' hm' hn with rfl | rfl
    · rw [D0, hTlen, s03]
    · rw [D1, hXlen, s19]
  · -- their vertices
    intro m' hm' hn i hi
    rcases hm01 m' hm' hn with rfl | rfl
    · -- `T2 = [5, 1, 0]`
      rw [s03] at hi
      rw [D0, H.ρ.fvert_fdart]
      interval_cases i
      · rw [show labOf (Tree.tdxKeyT 15 false) 0 0 = 5 from by decide, N5, e4, Nat.zero_add, t2]
      · rw [show labOf (Tree.tdxKeyT 15 false) 0 1 = 1 from by decide, N1, e3,
          show 1 + 2 = 0 + 3 from rfl, H.ρ.fvert_add_len _ 3 hT2L 0, t0]
      · rw [show labOf (Tree.tdxKeyT 15 false) 0 2 = 0 from by decide, N0,
          show 2 + 2 = 1 + 3 from rfl, H.ρ.fvert_add_len _ 3 hT2L 1, t1]
    · -- `X0 = [5, 11, 10, 9, 8, 7, 6, 2, 1]`
      rw [s19] at hi
      rw [D1, H.ρ.fvert_fdart]
      interval_cases i
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 0 = 5 from by decide, N5, Nat.zero_add]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 1 = 11 from by decide, N11, show 1 + 4 = 5 from rfl]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 2 = 10 from by decide, N10, show 2 + 4 = 6 from rfl]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 3 = 9 from by decide, N9, show 3 + 4 = 7 from rfl]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 4 = 8 from by decide, N8, show 4 + 4 = 8 from rfl]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 5 = 7 from by decide, O7, c5, ← e0,
          show 5 + 4 = 0 + 9 from rfl, H.ρ.fvert_add_len _ 9 hE9 0]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 6 = 6 from by decide, O6, c3, ← e1,
          show 6 + 4 = 1 + 9 from rfl, H.ρ.fvert_add_len _ 9 hE9 1]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 7 = 2 from by decide, O2, c0, ← e2,
          show 7 + 4 = 2 + 9 from rfl, H.ρ.fvert_add_len _ 9 hE9 2]
      · rw [show labOf (Tree.tdxKeyT 15 false) 1 8 = 1 from by decide, N1,
          show 8 + 4 = 3 + 9 from rfl, H.ρ.fvert_add_len _ 9 hE9 3]
  · -- the new 9-face is not a face of the cluster
    rw [D1]
    exact not_mem_faceSet_len c _ (by rw [hXlen, hT]; decide)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.injN_face1
#print axioms Erdos64.Planar.Top.T54M.npos19_ok
#print axioms Erdos64.Planar.Top.T54M.npos19_inj
#print axioms Erdos64.Planar.Top.T54M.k19_rot_fdart_symm
#print axioms Erdos64.Planar.Top.T54M.k2f_x15
