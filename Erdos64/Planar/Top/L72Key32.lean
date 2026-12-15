/-
Erdős Problem 64 for cubic planar graphs: key 32 at faces of length at least 72 (agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.L72Drive

/-!
# Key 32: the two end faces are not 10-faces

Key 32 (`(5^3,3,9,3,5^3)`) has no slack: `tabR = 17/18 |P|`. Its end faces cannot be 10-faces (R10D report 4.3):
the end face before the path runs along the outer boundary of the type from the first path vertex through two type
vertices of degree 3 to a type vertex whose other two faces are a 3-face (a cap) and the 9-row, and
`3 + 9 + 10 = 6 + 16` is excluded by [HK] 2.2(2) (`item22_two`). The same holds at the other end.

* `walk_start`, `walk_end`: the two-step walks in the rotation system (from the facial relations of the darts).
* `tv`, `fvert_tv`, `tdart_symm`, `path_dart_symm`: the darts of the type faces of a cluster, from the vertex lists.
* `walk_start_c`, `walk_end_c`: the walks at a cluster, with the type data as decidable hypotheses.
* `k32f_ends`, `k32t_ends`: the two exclusions for key 32 in both orientations; `l72_i72_k32`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Walks in the rotation system -/

theorem rot_inj (H : HK.HKData G) {a b : G.Dart} (h : H.ρ.rot a = H.ρ.rot b) : a = b := by
  have h2 := congrArg (fun x => H.ρ.rot (H.ρ.rot x)) h
  simp only [H.ρ.rot_rot_rot H.cubic] at h2
  exact h2

/-- The walk at the start of a path: `y` is the reversed spoke, `z1` the next dart of the row after the spoke, `a`
the dart of the face `B` after `z1.symm`, `a'` the next dart of `B`, `w` the dart of `C` after `a'.symm`. The faces
at the head of `a` are the face of `y`, `B` and `C`. -/
theorem walk_start (H : HK.HKData G) (y z1 a a' w : G.Dart)
    (h1 : H.ρ.facePerm y.symm = z1) (h2 : H.ρ.facePerm z1.symm = a) (h3 : H.ρ.facePerm a = a')
    (h4 : H.ρ.facePerm a'.symm = w) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.face y) + H.ρ.faceLen (H.ρ.face a) + H.ρ.faceLen (H.ρ.face a'.symm) ≠ 6 + 2 ^ m := by
  rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm] at h1 h2 h4
  rw [H.ρ.facePerm_apply] at h3
  have e1 : H.ρ.rot a = y := by
    rw [← h2, ← h1]
    exact H.ρ.rot_rot_rot H.cubic y
  have f1 : H.ρ.face a.symm = H.ρ.face y := by
    rw [← H.ρ.face_facePerm a.symm, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e1]
  have f2 : H.ρ.face (H.ρ.rot a.symm) = H.ρ.face a := by
    rw [h3, ← H.ρ.face_facePerm a, H.ρ.facePerm_apply, h3]
  have f3 : H.ρ.face (H.ρ.rot (H.ρ.rot a.symm)) = H.ρ.face a'.symm := by
    rw [h3, h4, ← H.ρ.face_facePerm a'.symm, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, h4]
  have hv := H.item22_two m hm2 hm7 a.symm
  rw [f1, f2, f3] at hv
  exact hv

/-- The walk at the end of a path: `s` is the spoke, `x1` the dart of the row before `s.symm`, `x2` the dart of `B`
before `x1.symm`, `x3` the dart of `B` before `x2`, `x4` the dart of `C` before `x3.symm`. The faces at the tail
of `x2` are the face of `s`, `C` and `B`. -/
theorem walk_end (H : HK.HKData G) (s x1 x2 x3 x4 : G.Dart)
    (h1 : H.ρ.facePerm x1 = s.symm) (h2 : H.ρ.facePerm x2 = x1.symm) (h3 : H.ρ.facePerm x3 = x2)
    (h4 : H.ρ.facePerm x4 = x3.symm) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.face s) + H.ρ.faceLen (H.ρ.face x4) + H.ρ.faceLen (H.ρ.face x2) ≠ 6 + 2 ^ m := by
  rw [H.ρ.facePerm_apply] at h1 h2 h3 h4
  have e1 : H.ρ.rot s.symm = x2.symm := by
    rw [← h1, ← h2]
    exact H.ρ.rot_rot_rot H.cubic x2.symm
  have e2 : H.ρ.rot x2 = x4.symm := by
    rw [← h3, ← h4]
    exact H.ρ.rot_rot_rot H.cubic x4.symm
  have f0 : H.ρ.face x2.symm = H.ρ.face s := by
    rw [← e1, H.ρ.face_rot, SimpleGraph.Dart.symm_symm]
  have f1 : H.ρ.face x4.symm = H.ρ.face s := by
    rw [← e2, H.ρ.face_rot, f0]
  have g1 : H.ρ.face (H.ρ.rot x4.symm) = H.ρ.face x4 := by
    rw [H.ρ.face_rot, SimpleGraph.Dart.symm_symm]
  have g2 : H.ρ.face (H.ρ.rot (H.ρ.rot x4.symm)) = H.ρ.face x2 := by
    rw [h4, h3]
  have hv := H.item22_two m hm2 hm7 x4.symm
  rw [f1, g1, g2] at hv
  exact hv

/-! ### Darts of the type faces of a cluster -/

/-- The vertex at the cyclic position `k` of the type face `m`. -/
def tv (T : ClusterType) (m k : ℕ) : Option (Fin T.n) :=
  (T.faces.getD m [])[k % (T.faces.getD m []).length]?

theorem faces_getD (T : ClusterType) (m : ℕ) (hm : m < T.faces.length) :
    T.faces.getD m [] = T.faces.get ⟨m, hm⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some, List.get_eq_getElem]

theorem tv_some (T : ClusterType) (m k : ℕ) (hL : 0 < (T.faces.getD m []).length) :
    ∃ v, tv T m k = some v :=
  ⟨_, List.getElem?_eq_getElem (Nat.mod_lt k hL)⟩

theorem fvert_tv {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m : ℕ) (hm : m < c.T.faces.length)
    (k : ℕ) (v : Fin c.T.n) (h : tv c.T m k = some v) : H.ρ.fvert (c.dart ⟨m, hm⟩) k = c.φ v := by
  unfold tv at h
  rw [faces_getD c.T m hm] at h
  obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.1 h
  have hlen := c.dart_len ⟨m, hm⟩
  have e : H.ρ.fvert (c.dart ⟨m, hm⟩) k =
      H.ρ.fvert (c.dart ⟨m, hm⟩) (k % (c.T.faces.get ⟨m, hm⟩).length) := by
    apply (fvert_eq_iff_mod H _ _ _).2
    rw [hlen, Nat.mod_mod]
  rw [e]
  exact (c.dart_vert ⟨m, hm⟩ ⟨_, hk⟩).trans (congrArg c.φ hv)

theorem face_len_tv {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m : ℕ) (hm : m < c.T.faces.length) :
    H.ρ.faceLen (H.ρ.face (c.dart ⟨m, hm⟩)) = (c.T.faces.getD m []).length := by
  rw [c.dart_len ⟨m, hm⟩, faces_getD c.T m hm]

/-- Two type faces with the edge `(u, v)` in opposite directions: their darts are reverses. -/
theorem tdart_symm {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m m' : ℕ) (hm : m < c.T.faces.length)
    (hm' : m' < c.T.faces.length) (i j : ℕ) (hL : 0 < (c.T.faces.getD m []).length)
    (h1 : tv c.T m i = tv c.T m' (j + 1)) (h2 : tv c.T m (i + 1) = tv c.T m' j) :
    H.ρ.fdart (c.dart ⟨m, hm⟩) i = (H.ρ.fdart (c.dart ⟨m', hm'⟩) j).symm := by
  obtain ⟨v1, hv1⟩ := tv_some c.T m i hL
  obtain ⟨v2, hv2⟩ := tv_some c.T m (i + 1) hL
  apply SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
  · change H.ρ.fvert (c.dart ⟨m, hm⟩) i = (H.ρ.fdart (c.dart ⟨m', hm'⟩) j).snd
    rw [H.ρ.snd_fdart, fvert_tv c m hm i v1 hv1, fvert_tv c m' hm' (j + 1) v1 (h1.symm.trans hv1)]
  · change (H.ρ.fdart (c.dart ⟨m, hm⟩) i).snd = H.ρ.fvert (c.dart ⟨m', hm'⟩) j
    rw [H.ρ.snd_fdart, fvert_tv c m hm (i + 1) v2 hv2, fvert_tv c m' hm' j v2 (h2.symm.trans hv2)]

/-- A row with the path edge `k` reversed at the positions `i`, `i + 1`. -/
theorem path_dart_symm {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m : ℕ) (hm : m < c.T.faces.length)
    (i k : ℕ) (hk : k + 1 < c.T.path.length)
    (h1 : tv c.T m i = c.T.path[k + 1]?) (h2 : tv c.T m (i + 1) = c.T.path[k]?) :
    H.ρ.fdart (c.dart ⟨m, hm⟩) i = (H.ρ.fdart c.d₀ k).symm := by
  apply SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
  · change H.ρ.fvert (c.dart ⟨m, hm⟩) i = (H.ρ.fdart c.d₀ k).snd
    rw [H.ρ.snd_fdart, fvert_tv c m hm i _ (h1.trans (List.getElem?_eq_getElem hk))]
    exact c.path_eq ⟨k + 1, hk⟩
  · change (H.ρ.fdart (c.dart ⟨m, hm⟩) i).snd = H.ρ.fvert c.d₀ k
    rw [H.ρ.snd_fdart, fvert_tv c m hm (i + 1) _ (h2.trans (List.getElem?_eq_getElem (by omega)))]
    exact c.path_eq ⟨k, by omega⟩

/-! ### The walks at a cluster -/

/-- **The walk at the start of the path.** -/
theorem walk_start_c (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (hp : 2 ≤ c.T.path.length) (ma mb mc : ℕ) (hma : ma < c.T.faces.length) (hmb : mb < c.T.faces.length)
    (hmc : mc < c.T.faces.length) (ia ib ic : ℕ) (hLa : 0 < (c.T.faces.getD ma []).length)
    (hLb : 0 < (c.T.faces.getD mb []).length)
    (hA1 : tv c.T ma ia = c.T.path[0 + 1]?) (hA2 : tv c.T ma (ia + 1) = c.T.path[0]?)
    (hB1 : tv c.T ma (ia + 1 + 1) = tv c.T mb (ib + 1)) (hB2 : tv c.T ma (ia + 1 + 1 + 1) = tv c.T mb ib)
    (hC1 : tv c.T mb (ib + 1 + 1) = tv c.T mc (ic + 1)) (hC2 : tv c.T mb (ib + 1 + 1 + 1) = tv c.T mc ic)
    (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen F - 1)) + (c.T.faces.getD mb []).length +
      (c.T.faces.getD mc []).length ≠ 6 + 2 ^ m := by
  have hrow : H.ρ.fdart (c.dart ⟨ma, hma⟩) ia = (H.ρ.fdart c.d₀ 0).symm :=
    path_dart_symm c ma hma ia 0 (by omega) hA1 hA2
  have hsp : H.ρ.spoke c.d₀ 0 = H.ρ.fdart (c.dart ⟨ma, hma⟩) (ia + 1) := by
    rw [H.ρ.fdart_succ, hrow, H.ρ.facePerm_symm_apply]
    rfl
  have hy : H.ρ.face (H.ρ.spoke c.d₀ 0).symm = H.ρ.nbr c.d₀ (H.ρ.faceLen F - 1) := by
    have e1 : H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ 0)) = (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).symm := by
      have h0 := S12.rot_rot_fdart_succ H (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) 0
      rw [fdart_pre c hn 0] at h0
      exact h0
    rw [← H.ρ.face_facePerm (H.ρ.spoke c.d₀ 0).symm, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]
    show H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ 0))) = _
    rw [e1]
    rfl
  have hz : H.ρ.fdart (c.dart ⟨ma, hma⟩) (ia + 1 + 1) = (H.ρ.fdart (c.dart ⟨mb, hmb⟩) ib).symm :=
    tdart_symm c ma mb hma hmb (ia + 1 + 1) ib hLa hB1 hB2
  have hw : H.ρ.fdart (c.dart ⟨mb, hmb⟩) (ib + 1 + 1) = (H.ρ.fdart (c.dart ⟨mc, hmc⟩) ic).symm :=
    tdart_symm c mb mc hmb hmc (ib + 1 + 1) ic hLb hC1 hC2
  have hv := walk_start H (H.ρ.spoke c.d₀ 0).symm (H.ρ.fdart (c.dart ⟨ma, hma⟩) (ia + 1 + 1))
    (H.ρ.fdart (c.dart ⟨mb, hmb⟩) (ib + 1)) (H.ρ.fdart (c.dart ⟨mb, hmb⟩) (ib + 1 + 1))
    (H.ρ.fdart (c.dart ⟨mc, hmc⟩) (ic + 1))
    (by rw [SimpleGraph.Dart.symm_symm, hsp, ← H.ρ.fdart_succ])
    (by rw [hz, SimpleGraph.Dart.symm_symm, ← H.ρ.fdart_succ])
    (by rw [← H.ρ.fdart_succ])
    (by rw [hw, SimpleGraph.Dart.symm_symm, ← H.ρ.fdart_succ]) m hm2 hm7
  rw [hy, H.ρ.face_fdart (c.dart ⟨mb, hmb⟩) (ib + 1), face_len_tv c mb hmb, hw, SimpleGraph.Dart.symm_symm,
    H.ρ.face_fdart (c.dart ⟨mc, hmc⟩) ic, face_len_tv c mc hmc] at hv
  exact hv

/-- **The walk at the end of the path.** -/
theorem walk_end_c (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hp : 2 ≤ c.T.path.length)
    (ma mb mc : ℕ) (hma : ma < c.T.faces.length) (hmb : mb < c.T.faces.length)
    (hmc : mc < c.T.faces.length) (ia jb ic : ℕ)
    (hLb : 0 < (c.T.faces.getD mb []).length) (hLc : 0 < (c.T.faces.getD mc []).length)
    (hA1 : tv c.T ma (ia + 1 + 1) = c.T.path[c.T.path.length - 2 + 1]?)
    (hA2 : tv c.T ma (ia + 1 + 1 + 1) = c.T.path[c.T.path.length - 2]?)
    (hB1 : tv c.T mb (jb + 1 + 1) = tv c.T ma (ia + 1)) (hB2 : tv c.T mb (jb + 1 + 1 + 1) = tv c.T ma ia)
    (hC1 : tv c.T mc (ic + 1) = tv c.T mb (jb + 1)) (hC2 : tv c.T mc (ic + 1 + 1) = tv c.T mb jb)
    (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) + (c.T.faces.getD mc []).length +
      (c.T.faces.getD mb []).length ≠ 6 + 2 ^ m := by
  have hrow : H.ρ.fdart (c.dart ⟨ma, hma⟩) (ia + 1 + 1) = (H.ρ.fdart c.d₀ (c.T.path.length - 2)).symm :=
    path_dart_symm c ma hma (ia + 1 + 1) (c.T.path.length - 2) (by omega) hA1 hA2
  have hs : H.ρ.spoke c.d₀ (c.T.path.length - 1) = (H.ρ.fdart (c.dart ⟨ma, hma⟩) (ia + 1)).symm := by
    apply rot_inj H
    have e1 : H.ρ.rot (H.ρ.spoke c.d₀ (c.T.path.length - 1)) =
        (H.ρ.fdart c.d₀ (c.T.path.length - 2)).symm := by
      have h0 := S12.rot_rot_fdart_succ H c.d₀ (c.T.path.length - 2)
      rw [show c.T.path.length - 2 + 1 = c.T.path.length - 1 by omega] at h0
      exact h0
    rw [e1, ← H.ρ.facePerm_apply, ← H.ρ.fdart_succ, hrow]
  have hface : H.ρ.face (H.ρ.spoke c.d₀ (c.T.path.length - 1)) = H.ρ.nbr c.d₀ (c.T.path.length - 1) :=
    H.ρ.face_spoke c.d₀ _
  have hx2 : H.ρ.fdart (c.dart ⟨mb, hmb⟩) (jb + 1 + 1) = (H.ρ.fdart (c.dart ⟨ma, hma⟩) ia).symm :=
    tdart_symm c mb ma hmb hma (jb + 1 + 1) ia hLb hB1 hB2
  have hx4 : H.ρ.fdart (c.dart ⟨mc, hmc⟩) (ic + 1) = (H.ρ.fdart (c.dart ⟨mb, hmb⟩) jb).symm :=
    tdart_symm c mc mb hmc hmb (ic + 1) jb hLc hC1 hC2
  have hv := walk_end H (H.ρ.spoke c.d₀ (c.T.path.length - 1)) (H.ρ.fdart (c.dart ⟨ma, hma⟩) ia)
    (H.ρ.fdart (c.dart ⟨mb, hmb⟩) (jb + 1)) (H.ρ.fdart (c.dart ⟨mb, hmb⟩) jb)
    (H.ρ.fdart (c.dart ⟨mc, hmc⟩) ic)
    (by rw [hs, SimpleGraph.Dart.symm_symm, ← H.ρ.fdart_succ])
    (by rw [← H.ρ.fdart_succ, hx2])
    (by rw [← H.ρ.fdart_succ])
    (by rw [← H.ρ.fdart_succ, hx4]) m hm2 hm7
  rw [hface, H.ρ.face_fdart (c.dart ⟨mc, hmc⟩) ic, face_len_tv c mc hmc,
    H.ρ.face_fdart (c.dart ⟨mb, hmb⟩) (jb + 1), face_len_tv c mb hmb] at hv
  exact hv

/-! ### Key 32 -/

/-- **Key 32, orientation `false`: neither end face is a 10-face** (vertex sums `3 + 9 + 10 = 22` at the type
vertices 13 and 11). -/
theorem k32f_ends (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (hT : c.T = Tree.tdxKeyT 32 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen F - 1)) ≠ 10 ∧
      H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 10 := by
  have hl : c.T.faces.length = 7 := by rw [hT]; decide
  have hp : c.T.path.length = 6 := by rw [hT]; decide
  have e5 : (c.T.faces.getD 5 []).length = 3 := by rw [hT]; decide
  have e6 : (c.T.faces.getD 6 []).length = 3 := by rw [hT]; decide
  have e2 : (c.T.faces.getD 2 []).length = 9 := by rw [hT]; decide
  constructor
  · have h := walk_start_c H c hn (by omega) 0 6 2 (by omega) (by omega) (by omega) 3 2 1
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      4 (by norm_num) (by norm_num)
    rw [e6, e2] at h
    norm_num at h
    omega
  · have h := walk_end_c H c (by omega) 4 5 2 (by omega) (by omega) (by omega) 1 0 3
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      4 (by norm_num) (by norm_num)
    rw [e2, e5] at h
    norm_num at h
    omega

/-- **Key 32, orientation `true`.** -/
theorem k32t_ends (H : HK.HKData G) {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (hT : c.T = Tree.tdxKeyT 32 true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen F - 1)) ≠ 10 ∧
      H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 10 := by
  have hl : c.T.faces.length = 7 := by rw [hT]; decide
  have hp : c.T.path.length = 6 := by rw [hT]; decide
  have e5 : (c.T.faces.getD 5 []).length = 3 := by rw [hT]; decide
  have e6 : (c.T.faces.getD 6 []).length = 3 := by rw [hT]; decide
  have e2 : (c.T.faces.getD 2 []).length = 9 := by rw [hT]; decide
  constructor
  · have h := walk_start_c H c hn (by omega) 4 5 2 (by omega) (by omega) (by omega) 0 2 3
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      4 (by norm_num) (by norm_num)
    rw [e5, e2] at h
    norm_num at h
    omega
  · have h := walk_end_c H c (by omega) 0 6 2 (by omega) (by omega) (by omega) 3 0 5
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
      4 (by norm_num) (by norm_num)
    rw [e2, e6] at h
    norm_num at h
    omega

theorem l72dat_32f : DatP (Tree.tdxKeyT 32 false) [5, 3, 9, 3, 5] [false, false, false, false, false, false]
    [true, true, true, true, true] [true, false, true, true, true] [true, false, true, true, true] := by
  decide +kernel

theorem l72fin_32f : FinP [5, 3, 9, 3, 5] [false, false, false, false, false, false]
    [true, true, true, true, true] [true, false, true, true, true] [true, false, true, true, true] := by
  decide +kernel

theorem l72dat_32t : DatP (Tree.tdxKeyT 32 true) [5, 3, 9, 3, 5] [false, false, false, false, false, false]
    [true, true, true, true, true] [true, false, true, true, true] [true, false, true, true, true] := by
  decide +kernel

theorem l72fin_32t : FinP [5, 3, 9, 3, 5] [false, false, false, false, false, false]
    [true, true, true, true, true] [true, false, true, true, true] [true, false, true, true, true] := by
  decide +kernel

/-- **I-72 for key 32** at faces of length at least `72`, given `Exc10`. -/
theorem l72_i72_k32 (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart)
    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀)) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (m : Bool) (hT : c.T = Tree.tdxKeyT 32 m) : CnsI72 H d₀ c := by
  cases m
  · obtain ⟨h0, hk⟩ := k32f_ends H c (by omega) hT
    exact i72_drive H hE d₀ hn c hc 32 false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _
      l72dat_32f l72fin_32f ⟨fun _ => h0, fun _ => hk⟩
  · obtain ⟨h0, hk⟩ := k32t_ends H c (by omega) hT
    exact i72_drive H hE d₀ hn c hc 32 true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _
      l72dat_32t l72fin_32t ⟨fun _ => h0, fun _ => hk⟩

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.walk_start_c
#print axioms Erdos64.Planar.Top.L72.walk_end_c
#print axioms Erdos64.Planar.Top.L72.k32f_ends
#print axioms Erdos64.Planar.Top.L72.k32t_ends
#print axioms Erdos64.Planar.Top.L72.l72_i72_k32
