/-
Erdős Problem 64 for cubic planar graphs: MX1 in the mirror orientation, a key-2 cluster (mirror) of `Π_f` has no
9-face after its path with a 3-face after that: the extension `hk02.mirror ⊂ hk15.mirror` (agent T54M, 2026-12-10; second version of T54M17X15T, whose compile failed in round de).
-/
module

public import Erdos64.Planar.Top.T54M17R1Ib

/-!
# The extension `hk02.mirror ⊂ hk15.mirror` (MX1, mirror orientation)

Labels of `hk02.mirror`: `T = [0,1,3]`, `F = [1,2,4,5,3]`, path `2,1,0` (`v0, v1, v2`; `t = 3`, `q = 4`, `a = 5`).
Let `X = nbr c.d₀ 2` be the face after the path and `T2 = nbr c.d₀ 3`. The walk along `X` from `E = v3 → v2` is
`v3, v2, t, a, …` (as in `k04t_xk`). If `|X| = 9` and `|T2| = 3`, then `T2`, `X` and the cluster form a cluster of
type `hk15.mirror = (5,3,9,3)` (labels: `T2 = [0,1,5]`, `X = [1,2,6,7,8,9,10,11,5]`, path `4,3,2,1,0`; the
relabelling `sinv19`, `pinv19`, `rr19` of the plain case). This contradicts `c ∈ Π_f` (`rel_ext_false`). The new
vertices: `v3` and the positions `4..8` of `X`, and `v4` (off `X`). `r1_caseI_proved`: case I of row R1 with MX1 in
both orientations.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem x15t_mem : Tree.tdxKeyT 15 true ∈ orientedTypes := tdx_keyT_mem_t (by norm_num) (by norm_num)

theorem x15t_sinj : ∀ a < (Tree.tdxKeyT 15 true).n, ∀ b < (Tree.tdxKeyT 15 true).n,
    sinv19.getD a (Tree.tdxKeyT 2 true).n < (Tree.tdxKeyT 2 true).n →
    sinv19.getD a (Tree.tdxKeyT 2 true).n = sinv19.getD b (Tree.tdxKeyT 2 true).n → a = b := by
  decide +kernel

theorem x15t_hold : ∀ m' < (Tree.tdxKeyT 15 true).faces.length,
    pinv19.getD m' (Tree.tdxKeyT 2 true).faces.length < (Tree.tdxKeyT 2 true).faces.length →
      faceLenOf (Tree.tdxKeyT 15 true) m' =
          faceLenOf (Tree.tdxKeyT 2 true) (pinv19.getD m' (Tree.tdxKeyT 2 true).faces.length) ∧
        ∀ i < faceLenOf (Tree.tdxKeyT 15 true) m',
          (L72.tv (Tree.tdxKeyT 2 true) (pinv19.getD m' (Tree.tdxKeyT 2 true).faces.length)
            (i + rr19.getD m' 0)).map Fin.val =
            some (sinv19.getD (labOf (Tree.tdxKeyT 15 true) m' i) (Tree.tdxKeyT 2 true).n) := by
  decide +kernel

theorem x15t_cov : ∀ m < (Tree.tdxKeyT 2 true).faces.length, ∃ m' < (Tree.tdxKeyT 15 true).faces.length,
    pinv19.getD m' (Tree.tdxKeyT 2 true).faces.length = m := by
  decide +kernel

theorem x15t_shape : (Tree.tdxKeyT 15 true).n = 13 ∧ (Tree.tdxKeyT 15 true).faces.length = 4 ∧
    (Tree.tdxKeyT 15 true).path.length = 5 ∧ faceLenOf (Tree.tdxKeyT 15 true) 0 = 3 ∧
    faceLenOf (Tree.tdxKeyT 15 true) 1 = 9 ∧
    (∀ i < 3, labOf (Tree.tdxKeyT 15 true) 0 i = [0, 1, 5].getD i 0) ∧
    (∀ i < 9, labOf (Tree.tdxKeyT 15 true) 1 i = [1, 2, 6, 7, 8, 9, 10, 11, 5].getD i 0) ∧
    (∀ i < 5, pathLab (Tree.tdxKeyT 15 true) i = [4, 3, 2, 1, 0].getD i 0) := by
  decide +kernel

/-- The positions on `X` (from `E = v3 → v2`) of the new labels other than `0`. -/
theorem npos15t_ok : ∀ a < 13, 6 ≤ sinv19.getD a 6 → a ≠ 0 →
    ([0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0 = 0 ∨ 4 ≤ [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0) ∧
      [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0 < 9 := by
  decide

theorem npos15t_inj : ∀ a < 13, ∀ b < 13, 6 ≤ sinv19.getD a 6 → 6 ≤ sinv19.getD b 6 → a ≠ 0 → b ≠ 0 →
    [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0 = [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD b 0 → a = b := by
  have h : ∀ a < 13, ∀ b < 13, (6 ≤ sinv19.getD a 6 ∧ 6 ≤ sinv19.getD b 6 ∧ 0 < a ∧ 0 < b ∧
      [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0 = [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD b 0) → a = b := by
    decide
  exact fun a ha b hb h1 h2 h3 h4 h5 =>
    h a ha b hb ⟨h1, h2, Nat.pos_of_ne_zero h3, Nat.pos_of_ne_zero h4, h5⟩

/-- **Key 2, mirror: no 9-face after the path with a 3-face after it** (MX1, mirror orientation). -/
theorem k2t_x15 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 2 true)
    (hX9 : H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 9) (hT3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 3) = 3) : False := by
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have hn6 : c.T.n = 6 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 5 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5 := by rw [L72.face_len_tv c 1 m1, L1]
  -- darts of the type faces
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 0 m0 0 1 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hS : H.ρ.fdart (c.dart ⟨1, m1⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 1 m1 0 0 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  -- the rotations at `v2` and at `t`
  have ra : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart c.d₀ 2 := by
    have h := k19_rot_fdart_symm H c.d₀ 1
    rw [← hP] at h
    exact h
  have rb : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    rw [k19_rot_fdart_symm H, p0]
  have rc : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4) = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k19_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [← hQ] at h
    exact h
  have rd : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 4 :=
    k19_rot_fdart_symm H _ 3
  have e0 : H.ρ.rot (H.ρ.fdart c.d₀ 2) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [← ra, ← rb, H.ρ.rot_rot_rot H.cubic]
  -- the walk along `X` from `E = v3 → v2`
  have s0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 2).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e0]
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← rc, ← rd, H.ρ.rot_rot_rot H.cubic]
  have f1 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 2).symm, s0]
  have f2 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s1]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) = 9 := hX9
  have hEn : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the vertices `0..3` of `X`
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 0 = H.ρ.fvert c.d₀ 3 := H.ρ.fvert_symm_zero _ 2
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 1 = H.ρ.fvert (c.dart ⟨0, m0⟩) 0 := by
    rw [H.ρ.fvert_symm_one]
    show H.ρ.fvert c.d₀ 2 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).fst
    rw [hP]
    exact (H.ρ.snd_fdart c.d₀ 1).symm
  have v2 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 2 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 3 = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEne : ∀ m (hm : m < c.T.faces.length), H.ρ.faceLen (H.ρ.face (c.dart ⟨m, hm⟩)) ≠ 9 →
      H.ρ.face (H.ρ.fdart c.d₀ 2).symm ≠ H.ρ.face (c.dart ⟨m, hm⟩) := by
    intro m hm h9 h
    rw [← h, hE9] at h9
    exact h9 rfl
  have hEf : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE9] at h'
    omega
  -- the type vertex 1 (`v1`) is not on `X` (the edge `0 1` lies on `T` and `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have h : (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).snd ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
      not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm
        (by show H.ρ.fvert (c.dart ⟨0, m0⟩) 0 ∈ _; rw [← v1]; exact hmemE 1)
        (by rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]; exact hEf)
        (by rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]; exact hEne 0 m0 (by rw [l0]; norm_num))
    rw [H.ρ.snd_fdart] at h
    exact h
  -- the type vertex 3 (`t`) has the neighbours 1, 0, 5
  have nadj3 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 5 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 3 →
      x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 3 → ¬ G.Adj x (H.ρ.fvert (c.dart ⟨1, m1⟩) 4) := by
    intro x h0 h1 h2
    have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4)) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
      rw [← rd, H.ρ.rot_rot_rot H.cubic]
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 4) x ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact h0
    · rw [rc, H.ρ.snd_fdart]
      exact h1
    · rw [e2]
      exact h2
  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have e : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
      show (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).fst = _
      rw [hQ]
      exact H.ρ.snd_fdart _ 1
    rw [e, ← v2]
    exact hmemE 2
  -- the type vertices 2 (`v0`) and 4 (`q`) are not on `X` (both lie on `F` with `t`, not adjacent to `t`)
  have off2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 1 4 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 1 5 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 1 3 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 1 m1 m1 1 3 (by omega) (by omega) (by rw [hT]; decide)))
  have off4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 2 4 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 2 5 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 3 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 1 m1 m1 2 3 (by omega) (by omega) (by rw [hT]; decide)))
  -- `f`: its vertices
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hmemf : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts (H.ρ.face c.d₀) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have vv0 : H.ρ.fvert (c.dart ⟨0, m0⟩) 0 = H.ρ.fvert c.d₀ 2 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).fst = _
    rw [hP]
    exact H.ρ.snd_fdart c.d₀ 1
  have vv1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 = H.ρ.fvert c.d₀ 1 := by
    have h := H.ρ.snd_fdart (c.dart ⟨0, m0⟩) 0
    rw [hP] at h
    exact h.symm
  have vv2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨1, m1⟩) 0
    rw [hS] at h
    exact h.symm
  have hFn : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.face (H.ρ.fdart c.d₀ 0).symm := by
    rw [← hS, H.ρ.face_fdart]
  -- `T2` and `v4`
  have hT2L : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) = 3 := hT3
  have t0 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 0 = H.ρ.fvert c.d₀ 4 := H.ρ.fvert_symm_zero _ 3
  have t1 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 1 = H.ρ.fvert c.d₀ 3 := H.ρ.fvert_symm_one _ _
  have t2 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 2 = (H.ρ.spoke c.d₀ 3).snd := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 3).symm 1
    rw [tri_dart1] at h
    exact h.symm
  -- the last vertex of `X` is the apex of `T2`
  have hX8 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 8 = (H.ρ.spoke c.d₀ 3).symm := by
    have h1 : H.ρ.facePerm (H.ρ.spoke c.d₀ 3).symm = (H.ρ.fdart c.d₀ 2).symm := by
      rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]
      exact rot_spoke_succP H c.d₀ 2
    have h9' := H.ρ.fdart_faceLen (H.ρ.fdart c.d₀ 2).symm
    rw [hE9, show (9 : ℕ) = 8 + 1 from rfl, H.ρ.fdart_succ] at h9'
    exact H.ρ.facePerm.injective (h9'.trans h1.symm)
  have x8 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 8 = (H.ρ.spoke c.d₀ 3).snd := by
    show (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 8).fst = _
    rw [hX8]
    rfl
  have offv4 : H.ρ.fvert c.d₀ 4 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have h := not_mem_of_edge H _ hEn (H.ρ.fdart c.d₀ 3).symm
      (by show H.ρ.fvert c.d₀ 3 ∈ _; rw [← v0]; exact hmemE 0)
      (fun h => by have h' := congrArg H.ρ.faceLen h; rw [hE9, hT2L] at h'; omega)
      (by rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]; exact hEf)
    have e : ((H.ρ.fdart c.d₀ 3).symm).fst = H.ρ.fvert c.d₀ 4 := H.ρ.snd_fdart c.d₀ 3
    rw [e] at h
    exact h
  -- the old vertices as vertices of the type faces
  have c0 : c.φ ⟨0, by omega⟩ = H.ρ.fvert (c.dart ⟨0, m0⟩) 0 :=
    (fvert_tv_nat c 0 m0 0 ⟨0, by omega⟩ 0 rfl (by rw [hT]; decide)).symm
  have c1 : c.φ ⟨1, by omega⟩ = H.ρ.fvert (c.dart ⟨0, m0⟩) 1 :=
    (fvert_tv_nat c 0 m0 1 ⟨1, by omega⟩ 1 rfl (by rw [hT]; decide)).symm
  have c2 : c.φ ⟨2, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 :=
    (fvert_tv_nat c 1 m1 1 ⟨2, by omega⟩ 2 rfl (by rw [hT]; decide)).symm
  have c3 : c.φ ⟨3, by omega⟩ = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 :=
    (fvert_tv_nat c 0 m0 2 ⟨3, by omega⟩ 3 rfl (by rw [hT]; decide)).symm
  have c4 : c.φ ⟨4, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 2 :=
    (fvert_tv_nat c 1 m1 2 ⟨4, by omega⟩ 4 rfl (by rw [hT]; decide)).symm
  have c5 : c.φ ⟨5, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 :=
    (fvert_tv_nat c 1 m1 3 ⟨5, by omega⟩ 5 rfl (by rw [hT]; decide)).symm
  -- `q` is not `v4` (Lemma 1.3 at the edge `0` of `f`)
  have hq : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ≠ H.ρ.fvert c.d₀ 4 := by
    intro h
    have hxF : H.ρ.fvert c.d₀ 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 0).symm) := by
      rw [← h, ← hFn]
      exact H.ρ.fvert_mem_faceVerts_ex _ 2
    have hxf : H.ρ.fvert c.d₀ 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 0)) := by
      rw [H.ρ.face_fdart]
      exact hmemf _
    have hn' : H.ρ.face (H.ρ.fdart c.d₀ 0) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart c.d₀ 0).symm ∉ H.exc := by
      right
      rw [← hFn]
      exact H.normal_of_faceLen_le (by rw [l1]; norm_num)
    rcases H.common_vertex_two_faces (H.ρ.fdart c.d₀ 0) hn' hxf hxF with h' | h'
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) h'
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) (h'.trans (H.ρ.snd_fdart c.d₀ 0))
  -- `v4` is not an old vertex
  have hw0 : ∀ v : Fin c.T.n, c.φ v ≠ H.ρ.fvert c.d₀ 4 := by
    intro v
    obtain ⟨v, hv⟩ := v
    have hv6 : v < 6 := by omega
    have onE : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j ≠ H.ρ.fvert c.d₀ 4 :=
      fun j h => offv4 (by rw [← h]; exact hmemE j)
    interval_cases v
    · rw [c0, vv0]
      exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega)
    · rw [c1, vv1]
      exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega)
    · rw [c2, vv2]
      exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega)
    · rw [c3, ← v2]
      exact onE 2
    · rw [c4]
      exact hq
    · rw [c5, ← v3]
      exact onE 3
  -- the new vertices on `X` are not old vertices
  have hno : ∀ a < (Tree.tdxKeyT 15 true).n,
      c.T.n ≤ sinv19.getD a c.T.n → a ≠ 0 → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0) := by
    intro a ha hna ha0 v
    have hpos : ([0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0 = 0 ∨
        4 ≤ [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0) ∧
        [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0 < 9 := by
      rw [hn6] at hna
      rw [show (Tree.tdxKeyT 15 true).n = 13 from by decide] at ha
      exact npos15t_ok a ha hna ha0
    obtain ⟨h04, h9⟩ := hpos
    obtain ⟨v, hv⟩ := v
    have hv6 : v < 6 := by omega
    have hpE : ∀ j, 1 ≤ j → j < 4 → ∀ k, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0) := by
      intro j hj1 hj4 k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) h9 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hpE 1 le_rfl (by norm_num) _ (v1.trans c0.symm)
    · exact hoff _ (by rw [c1]; exact off1)
    · exact hoff _ (by rw [c2]; exact off2)
    · exact hpE 2 (by norm_num) (by norm_num) _ (v2.trans c3.symm)
    · exact hoff _ (by rw [c4]; exact off4)
    · exact hpE 3 (by norm_num) (by norm_num) _ (v3.trans c5.symm)
  obtain ⟨s13, s4, s5, s03, s19, sl0, sl1, spath⟩ := x15t_shape
  -- the new vertices and the new darts
  obtain ⟨NEWV, hNEWV⟩ : ∃ g : ℕ → V, g = fun l => if l = 0 then H.ρ.fvert c.d₀ 4
      else H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0].getD l 0) :=
    ⟨_, rfl⟩
  obtain ⟨DNEW, hDNEW⟩ : ∃ g : ℕ → G.Dart, g = fun m' => if m' = 0 then
      (H.ρ.fdart c.d₀ 3).symm else (H.ρ.fdart c.d₀ 2).symm :=
    ⟨_, rfl⟩
  have D0 : DNEW 0 = (H.ρ.fdart c.d₀ 3).symm := by rw [hDNEW]; rfl
  have D1 : DNEW 1 = (H.ρ.fdart c.d₀ 2).symm := by rw [hDNEW]; rfl
  have nw : ∀ l, c.T.n ≤ sinv19.getD l c.T.n ↔ 6 ≤ sinv19.getD l 6 := fun l => by rw [hn6]
  have N0 : phiI c sinv19 NEWV 0 = H.ρ.fvert c.d₀ 4 := by
    rw [phiI_new c sinv19 NEWV 0 ((nw 0).2 (by decide)), hNEWV]
    rfl
  have N1 : phiI c sinv19 NEWV 1 = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 0 := by
    rw [phiI_new c sinv19 NEWV 1 ((nw 1).2 (by decide)), hNEWV]
    rfl
  have N5 : phiI c sinv19 NEWV 5 = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 8 := by
    rw [phiI_new c sinv19 NEWV 5 ((nw 5).2 (by decide)), hNEWV]
    rfl
  have N8 : phiI c sinv19 NEWV 8 = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 4 := by
    rw [phiI_new c sinv19 NEWV 8 ((nw 8).2 (by decide)), hNEWV]
    rfl
  have N9 : phiI c sinv19 NEWV 9 = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 5 := by
    rw [phiI_new c sinv19 NEWV 9 ((nw 9).2 (by decide)), hNEWV]
    rfl
  have N10 : phiI c sinv19 NEWV 10 = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 6 := by
    rw [phiI_new c sinv19 NEWV 10 ((nw 10).2 (by decide)), hNEWV]
    rfl
  have N11 : phiI c sinv19 NEWV 11 = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 7 := by
    rw [phiI_new c sinv19 NEWV 11 ((nw 11).2 (by decide)), hNEWV]
    rfl
  have so : ∀ l k, sinv19.getD l 6 = k → sinv19.getD l c.T.n = k := fun l k h => by rw [hn6]; exact h
  have O2 : phiI c sinv19 NEWV 2 = c.φ ⟨0, by omega⟩ := phiI_old c sinv19 NEWV 2 _ (so 2 0 (by decide))
  have O3 : phiI c sinv19 NEWV 3 = c.φ ⟨1, by omega⟩ := phiI_old c sinv19 NEWV 3 _ (so 3 1 (by decide))
  have O4 : phiI c sinv19 NEWV 4 = c.φ ⟨2, by omega⟩ := phiI_old c sinv19 NEWV 4 _ (so 4 2 (by decide))
  have O6 : phiI c sinv19 NEWV 6 = c.φ ⟨3, by omega⟩ := phiI_old c sinv19 NEWV 6 _ (so 6 3 (by decide))
  have O7 : phiI c sinv19 NEWV 7 = c.φ ⟨5, by omega⟩ := phiI_old c sinv19 NEWV 7 _ (so 7 5 (by decide))
  have hm01 : ∀ m' < (Tree.tdxKeyT 15 true).faces.length,
      c.T.faces.length ≤ pinv19.getD m' c.T.faces.length → m' = 0 ∨ m' = 1 := by
    rw [hT]; decide
  have hinj : ∀ a < (Tree.tdxKeyT 15 true).n, ∀ b < (Tree.tdxKeyT 15 true).n,
      c.T.n ≤ sinv19.getD a c.T.n → phiI c sinv19 NEWV a = phiI c sinv19 NEWV b → a = b := by
    rw [hNEWV]
    refine injN_face1 c sinv19 _ 9 hE9 _ _ 0 _ ?_ ?_ hno offv4 hw0
    · intro a ha hna ha0
      rw [s13] at ha
      exact (npos15t_ok a ha ((nw a).1 hna) ha0).2
    · intro a ha b hb hna hnb ha0 hb0
      rw [s13] at ha hb
      exact npos15t_inj a ha b hb ((nw a).1 hna) ((nw b).1 hnb) ha0 hb0
  refine rel_ext_false H c hc (Tree.tdxKeyT 15 true) x15t_mem sinv19 pinv19 rr19 NEWV DNEW
    c.d₀ c.face_d₀ (by rw [hT]; exact x15t_sinj) hinj ?_ (by rw [hT]; exact x15t_hold) ?_ ?_ ?_
    (by rw [hT]; exact x15t_cov) 1 (by rw [s4]; norm_num) (by rw [hT]; decide) ?_
  · -- the path of `hk15.mirror`: `v0, v1, v2, v3, v4`
    intro i hi
    rw [s5] at hi
    rw [spath i hi]
    interval_cases i
    · show phiI c sinv19 NEWV 4 = _
      rw [O4, c2, vv2]
    · show phiI c sinv19 NEWV 3 = _
      rw [O3, c1, vv1]
    · show phiI c sinv19 NEWV 2 = _
      rw [O2, c0, vv0]
    · show phiI c sinv19 NEWV 1 = _
      rw [N1, v0]
    · show phiI c sinv19 NEWV 0 = _
      rw [N0]
  · -- the new faces are not `f`
    intro m' hm' hn h
    rcases hm01 m' hm' hn with rfl | rfl
    · rw [D0] at h
      have h' := congrArg H.ρ.faceLen h
      rw [hT2L] at h'
      omega
    · rw [D1] at h
      have h' := congrArg H.ρ.faceLen h
      rw [hE9] at h'
      omega
  · -- their lengths
    intro m' hm' hn
    rcases hm01 m' hm' hn with rfl | rfl
    · rw [D0, hT2L, s03]
    · rw [D1, hE9, s19]
  · -- their vertices
    intro m' hm' hn i hi
    rcases hm01 m' hm' hn with rfl | rfl
    · -- `T2 = [0, 1, 5]`
      rw [s03] at hi
      rw [D0]
      interval_cases i
      · rw [show labOf (Tree.tdxKeyT 15 true) 0 0 = 0 from by decide, N0, t0]
      · rw [show labOf (Tree.tdxKeyT 15 true) 0 1 = 1 from by decide, N1, v0, t1]
      · rw [show labOf (Tree.tdxKeyT 15 true) 0 2 = 5 from by decide, N5, x8, t2]
    · -- `X = [1, 2, 6, 7, 8, 9, 10, 11, 5]`
      rw [s19] at hi
      rw [D1]
      interval_cases i
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 0 = 1 from by decide, N1]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 1 = 2 from by decide, O2, c0, ← v1]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 2 = 6 from by decide, O6, c3, ← v2]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 3 = 7 from by decide, O7, c5, ← v3]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 4 = 8 from by decide, N8]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 5 = 9 from by decide, N9]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 6 = 10 from by decide, N10]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 7 = 11 from by decide, N11]
      · rw [show labOf (Tree.tdxKeyT 15 true) 1 8 = 5 from by decide, N5]
  · -- the new 9-face is not a face of the cluster
    rw [D1]
    exact not_mem_faceSet_len c _ (by rw [hE9, hT]; decide)

/-- **Row R1, case I, with MX1** (both orientations proved). -/
theorem r1_caseI_proved (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17)
    (R : Finset (Cluster H (H.ρ.face D))) (hR : R10F.Arr17K.FamOK H D R)
    (h9 : ∀ i < 17, ∀ j < 17, H.ρ.faceLen (H.ρ.nbr D i) = 9 → H.ρ.faceLen (H.ρ.nbr D j) = 9 → i = j) :
    ∑ c ∈ R, (rowIdx c.T 9).card ≤ 1 ∧ ∑ c ∈ R, (wA c + (insIdx c.T).card) ≤ 2 ∧
      ∑ c ∈ R, (wA c + wS c) ≤ 2 :=
  r1_caseI H D hf R hR h9 fun c hc hT h9' h3 => k2t_x15 H c (hR.1 c hc) (by omega) hT h9' h3

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.x15t_hold
#print axioms Erdos64.Planar.Top.T54M.x15t_shape
#print axioms Erdos64.Planar.Top.T54M.k2t_x15
#print axioms Erdos64.Planar.Top.T54M.r1_caseI_proved
