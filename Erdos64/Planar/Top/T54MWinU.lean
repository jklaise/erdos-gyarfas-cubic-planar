/-
Erdős Problem 64 for cubic planar graphs: the (3,5,3) window at a face of every length at least 11, without the
bound 128 (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54MWinX

/-!
# The `(3,5,3)` window at a face of every length

Copies of the window lemmas of `T54MWin.lean` without the bound `|f| ≤ 128`. There the bound was used only for
Lemma 1.3 at an edge of `f` (the normality of `f` in `S12.sep_core` and in `win_ends9`). Here:
* `sep_coreU`: `S12.sep_core` with the bound on the length of the face across the edge `i` (Lemma 1.3 needs one
  normal face of the two faces of the edge) in place of the bound on `|f|`;
* `r14b_v2U`, `r14b_v3U`: Lemma 1.3 at the edge `1` (the face across it is the 3-face `T1`);
* `r5_T1U`, `r5_T3U`: Lemma 1.3 at the edge `0` (or `4`), where the face is a 9-face;
* `r4b_T1U`, `r4b_T3U`: Lemma 1.3 at the edge `1` for `T1 ≠ T2`; the face across the edge `0` (or `4`) misses `T2`
  (or `T1`) by `win_disj_T2` (or `win_disj_T1`), which use no Lemma 1.3;
* `win_ends9U`: the faces across the edges `0` and `4` are distinct by `win_XY_ne`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Lemma 1.3 with a short face across the edge -/

/-- **Separation** (`S12.sep_core` with the bound on the length of the face across the edge `i` of `D1` in place
of the bound on the length of `f`). -/
theorem sep_coreU (H : HK.HKData G) (D1 D2 : G.Dart) (hface : H.ρ.face D1 = H.ρ.face D2) (i j : ℕ)
    (hn : H.ρ.faceLen (H.ρ.nbr D1 i) ≤ 128)
    (h3 : H.ρ.faceLen (H.ρ.nbr D2 j) = 3)
    (ha : H.ρ.fvert D2 j ≠ H.ρ.fvert D1 i ∧ H.ρ.fvert D2 j ≠ H.ρ.fvert D1 (i + 1))
    (hb : H.ρ.fvert D2 (j + 1) ≠ H.ρ.fvert D1 i ∧ H.ρ.fvert D2 (j + 1) ≠ H.ρ.fvert D1 (i + 1)) :
    H.ρ.nbr D1 i ≠ H.ρ.nbr D2 j ∧ ¬ H.FaceAdj (H.ρ.nbr D1 i) (H.ρ.nbr D2 j) := by
  have L13 : ∀ u, u ∈ H.ρ.faceVerts (H.ρ.face D1) → u ∈ H.ρ.faceVerts (H.ρ.nbr D1 i) →
      u = H.ρ.fvert D1 i ∨ u = H.ρ.fvert D1 (i + 1) := by
    intro u hu1 hu2
    have hn' : H.ρ.face (H.ρ.fdart D1 i) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart D1 i).symm ∉ H.exc :=
      Or.inr (H.normal_of_faceLen_le hn)
    have hx1 : u ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart D1 i)) := by
      rw [H.ρ.face_fdart]
      exact hu1
    rcases H.common_vertex_two_faces (H.ρ.fdart D1 i) hn' hx1 hu2 with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (H.ρ.snd_fdart D1 i))
  have hjf : H.ρ.fvert D2 j ∈ H.ρ.faceVerts (H.ρ.face D1) := by
    rw [hface]
    exact H.ρ.fvert_mem_faceVerts_ex D2 j
  have hj1f : H.ρ.fvert D2 (j + 1) ∈ H.ρ.faceVerts (H.ρ.face D1) := by
    rw [hface]
    exact H.ρ.fvert_mem_faceVerts_ex D2 (j + 1)
  have hE3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D2 j).symm) = 3 := h3
  have hE0 : H.ρ.fvert (H.ρ.fdart D2 j).symm 0 = H.ρ.fvert D2 (j + 1) := H.ρ.fvert_symm_zero D2 j
  have hE1 : H.ρ.fvert (H.ρ.fdart D2 j).symm 1 = H.ρ.fvert D2 j := H.ρ.fvert_symm_one D2 j
  have hE3' : H.ρ.fvert (H.ρ.fdart D2 j).symm 3 = H.ρ.fvert D2 (j + 1) := by
    rw [← hE0]
    exact H.ρ.fvert_add_len _ 3 hE3 0
  have hedge : ∀ e ∈ H.ρ.faceEdges (H.ρ.face (H.ρ.fdart D2 j).symm),
      H.ρ.fvert D2 j ∈ e ∨ H.ρ.fvert D2 (j + 1) ∈ e := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists (H.ρ.fdart D2 j).symm e).1 he
    rw [hE3] at hk
    rw [H.ρ.edge_fdart]
    interval_cases k
    · right
      rw [← hE0]
      exact Sym2.mem_mk_left _ _
    · left
      rw [← hE1]
      exact Sym2.mem_mk_left _ _
    · right
      rw [← hE3']
      exact Sym2.mem_mk_right _ _
  have hjT : H.ρ.fvert D2 j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart D2 j).symm) := by
    rw [← hE1]
    exact H.ρ.fvert_mem_faceVerts_ex _ 1
  refine ⟨fun heq => ?_, fun hadj => ?_⟩
  · have h' : H.ρ.fvert D2 j ∈ H.ρ.faceVerts (H.ρ.nbr D1 i) := by
      rw [heq]
      exact hjT
    rcases L13 _ hjf h' with h | h
    · exact ha.1 h
    · exact ha.2 h
  · obtain ⟨e, he1, he2⟩ := hadj
    rcases hedge e he2 with hu | hu
    · rcases L13 _ hjf (H.mem_faceVerts_of_mem_faceEdges he1 hu) with h | h
      · exact ha.1 h
      · exact ha.2 h
    · rcases L13 _ hj1f (H.mem_faceVerts_of_mem_faceEdges he1 hu) with h | h
      · exact hb.1 h
      · exact hb.2 h

/-! ### Rule 14(b) and Rule 5(b) -/

theorem r14b_v2U (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h5 : 5 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : R14b H (H.ρ.fvert e 2) := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (sep_coreU H e e rfl 1 3 (by rw [h1]; norm_num) h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  refine ⟨⟨H.ρ.nbr e 2, h2, S12.fvert_mem_nbr H e 2, H.ρ.nbr e 1, H.ρ.nbr e 3, hne13, h1, h3,
    S12.faceAdj_spoke H e 1, H.faceAdj_comm (S12.faceAdj_spoke H e 2), S12.pn3 H e h1 h2 h3⟩, ?_⟩
  intro y hy
  rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart e 2) (⟨(H.ρ.fvert e 2, y), hy⟩ : G.Dart) rfl
    with h | h | h
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = H.ρ.fvert e 3 := (congrArg (fun d : G.Dart => d.snd) h).trans (H.ρ.snd_fdart e 2)
    rw [hy']
    exact S12.fvert_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have hy' : y = (H.ρ.spoke e 2).snd := congrArg (fun d : G.Dart => d.snd) h
    rw [hy']
    exact S12.spoke_succ_snd_mem_nbr H e 1
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have h' : (⟨(H.ρ.fvert e 2, y), hy⟩ : G.Dart) = (H.ρ.fdart e 1).symm :=
      h.trans (S12.rot_rot_fdart_succ H e 1)
    have hy' : y = H.ρ.fvert e 1 := congrArg (fun d : G.Dart => d.snd) h'
    rw [hy']
    exact S12.fvert_mem_nbr H e 1

theorem r14b_v3U (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h5 : 5 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : R14b H (H.ρ.fvert e 3) := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (sep_coreU H e e rfl 1 3 (by rw [h1]; norm_num) h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  refine ⟨⟨H.ρ.nbr e 2, h2, S12.fvert_succ_mem_nbr H e 2, H.ρ.nbr e 1, H.ρ.nbr e 3, hne13, h1, h3,
    S12.faceAdj_spoke H e 1, H.faceAdj_comm (S12.faceAdj_spoke H e 2), S12.pn3 H e h1 h2 h3⟩, ?_⟩
  intro y hy
  rcases HK.S3.Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart e 3) (⟨(H.ρ.fvert e 3, y), hy⟩ : G.Dart) rfl
    with h | h | h
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = H.ρ.fvert e 4 := (congrArg (fun d : G.Dart => d.snd) h).trans (H.ρ.snd_fdart e 3)
    rw [hy']
    exact S12.fvert_succ_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 3, h3, ?_⟩
    have hy' : y = (H.ρ.spoke e 3).snd := congrArg (fun d : G.Dart => d.snd) h
    rw [hy']
    exact S12.spoke_snd_mem_nbr H e 3
  · refine ⟨H.ρ.nbr e 1, h1, ?_⟩
    have h' : (⟨(H.ρ.fvert e 3, y), hy⟩ : G.Dart) = (H.ρ.fdart e 2).symm :=
      h.trans (S12.rot_rot_fdart_succ H e 2)
    have hy' : y = H.ρ.fvert e 2 := congrArg (fun d : G.Dart => d.snd) h'
    rw [hy']
    exact S12.fvert_succ_mem_nbr H e 1

theorem r5_T1U (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : ¬ R5bcond H (H.ρ.fdart e 1).symm := by
  rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, ⟨-, hadjP⟩, ⟨-, hadjX⟩⟩
  have n0 : nz H (H.ρ.fdart e 1).symm 0 = n := (S12.nz_symm_zero H e 1).trans hL
  have n1 : nz H (H.ρ.fdart e 1).symm 1 = H.ρ.faceLen (H.ρ.nbr e 0) := S12.nz_symm_one H e 0
  have n2 : nz H (H.ρ.fdart e 1).symm 2 = 5 := (S12.nz_symm_last H e 1 2 h1).trans h2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 1).symm 2 = H.ρ.nbr e 2 := S12.nbr_symm_last H e 1 2 h1
  have nb1 : H.ρ.nbr (H.ρ.fdart e 1).symm 1 = H.ρ.nbr e 0 := S12.nbr_symm_one H e 0
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  interval_cases q
  · omega
  · interval_cases p
    · omega
    · omega
    · rw [nb2] at hadjP
      rw [nb1] at hadjX
      have h9 : H.ρ.faceLen (H.ρ.nbr e 0) = 9 := n1.symm.trans hq9
      rcases S12.pn3 H e h1 h2 h3 g hg3 hadjP with rfl | rfl
      · exact hgT rfl
      · exact (sep_coreU H e e rfl 0 3 (by rw [h9]; norm_num) h3
          ⟨fne 3 0 (by omega) (by omega) (by norm_num), fne 3 1 (by omega) (by omega) (by norm_num)⟩
          ⟨fne 4 0 (by omega) (by omega) (by norm_num), fne 4 1 (by omega) (by omega) (by norm_num)⟩).2 hadjX
  · omega

theorem r5_T3U (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : ¬ R5bcond H (H.ρ.fdart e 3).symm := by
  rintro ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, ⟨-, hadjP⟩, ⟨-, hadjX⟩⟩
  have n0 : nz H (H.ρ.fdart e 3).symm 0 = n := (S12.nz_symm_zero H e 3).trans hL
  have n1 : nz H (H.ρ.fdart e 3).symm 1 = 5 := (S12.nz_symm_one H e 2).trans h2
  have n2 : nz H (H.ρ.fdart e 3).symm 2 = H.ρ.faceLen (H.ρ.nbr e 4) := S12.nz_symm_last H e 3 2 h3
  have nb1 : H.ρ.nbr (H.ρ.fdart e 3).symm 1 = H.ρ.nbr e 2 := S12.nbr_symm_one H e 2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 3).symm 2 = H.ρ.nbr e 4 := S12.nbr_symm_last H e 3 2 h3
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  interval_cases q
  · omega
  · omega
  · interval_cases p
    · omega
    · rw [nb1] at hadjP
      rw [nb2] at hadjX
      have h9 : H.ρ.faceLen (H.ρ.nbr e 4) = 9 := n2.symm.trans hq9
      rcases S12.pn3 H e h1 h2 h3 g hg3 hadjP with rfl | rfl
      · exact (sep_coreU H e e rfl 4 1 (by rw [h9]; norm_num) h1
          ⟨fne 1 4 (by omega) (by omega) (by norm_num), fne 1 5 (by omega) (by omega) (by norm_num)⟩
          ⟨fne 2 4 (by omega) (by omega) (by norm_num), fne 2 5 (by omega) (by omega) (by norm_num)⟩).2 hadjX
      · exact hgT rfl
    · omega

/-! ### Rule 4(b) at the window -/

/-- **Rule 4(b) at the first window 3-face, every length.** If the face across the edge `0` has length at least
`10`, the 3-face `T1` sends `1/6`. -/
theorem r4b_T1U (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) (hY : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 0)) :
    dir H (H.ρ.fdart e 1).symm ≤ 1 / 6 := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (sep_coreU H e e rfl 1 3 (by rw [h1]; norm_num) h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  have n0 : nz H (H.ρ.fdart e 1).symm 0 = n := (S12.nz_symm_zero H e 1).trans hL
  have n1 : nz H (H.ρ.fdart e 1).symm 1 = H.ρ.faceLen (H.ρ.nbr e 0) := S12.nz_symm_one H e 0
  have n2 : nz H (H.ρ.fdart e 1).symm 2 = 5 := (S12.nz_symm_last H e 1 2 h1).trans h2
  have nb0 : H.ρ.nbr (H.ρ.fdart e 1).symm 0 = H.ρ.face e := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 1).symm 0).symm = _
    rw [H.ρ.fdart_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]
  have nb1 : H.ρ.nbr (H.ρ.fdart e 1).symm 1 = H.ρ.nbr e 0 := S12.nbr_symm_one H e 0
  have nb2 : H.ρ.nbr (H.ρ.fdart e 1).symm 2 = H.ρ.nbr e 2 := S12.nbr_symm_last H e 1 2 h1
  have hfd : H.ρ.face (H.ρ.fdart e 1).symm = H.ρ.nbr e 1 := rfl
  have hadj23 : Adjc H (H.ρ.nbr e 2) (H.ρ.nbr e 3) := by
    refine ⟨fun h => ?_, H.faceAdj_comm (S12.faceAdj_spoke H e 2)⟩
    have h' := congrArg H.ρ.faceLen h
    rw [h2, h3] at h'
    norm_num at h'
  have hR4 : R4bcond H (H.ρ.fdart e 1).symm :=
    ⟨2, by norm_num, n2, H.ρ.nbr e 3, h3, fun h => hne13 (h.trans hfd).symm, by rw [nb2]; exact hadj23⟩
  have hdis1 : dis4 H (H.ρ.fdart e 1).symm 1 := by
    refine ⟨H.ρ.nbr e 3, h3, fun h => hne13 (h.trans hfd).symm, ⟨2, by norm_num, n2, by rw [nb2]; exact hadj23⟩, ?_⟩
    rw [nb1, Finset.disjoint_left]
    intro u hu0 hu3
    exact win_disj_T2 H e h1 h2 h3 hY u hu3 hu0
  have hndis0 : ¬ dis4 H (H.ρ.fdart e 1).symm 0 := by
    rintro ⟨g, hg3, hgd, ⟨p, hp, hp5, hadj⟩, hdisj⟩
    have hp2 : p = 2 := by
      interval_cases p
      · rw [n0] at hp5; omega
      · rw [n1] at hp5; omega
      · rfl
    subst hp2
    rw [nb2] at hadj
    rcases S12.pn3 H e h1 h2 h3 g hg3 hadj.2 with rfl | rfl
    · exact hgd rfl
    · rw [nb0] at hdisj
      exact Finset.disjoint_left.1 hdisj (H.ρ.fvert_mem_faceVerts_ex e 3) (S12.fvert_mem_nbr H e 3)
  have hk : nz H (H.ρ.fdart e 1).symm 1 ≠ 5 := by rw [n1]; omega
  have hamt : amt4b H (H.ρ.fdart e 1).symm = 1 / 6 := by
    unfold amt4b
    simp only [hk, ↓reduceIte, hndis0, hdis1, false_and, not_false_eq_true, and_self, true_and]
  rw [S12.dir_of_three H (H.ρ.fdart e 1).symm h1, dir3_eq_T3, if_pos hR4, hamt, n0, n1, n2]
  exact le_of_eq (T3_eq_v4 _ _ _ _ _ h11 (Or.inr ⟨rfl, hY⟩))

/-- **Rule 4(b) at the second window 3-face, every length.** If the face across the edge `4` has length at least
`10`, the 3-face `T2` sends `1/6`. -/
theorem r4b_T3U (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) (hY : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 4)) :
    dir H (H.ρ.fdart e 3).symm ≤ 1 / 6 := by
  have fne : ∀ a b : ℕ, a < n → b < n → a ≠ b → H.ρ.fvert e a ≠ H.ρ.fvert e b :=
    fun a b ha hb hab => ne_fvert (H := H) e n hL ha hb hab
  have hne13 : H.ρ.nbr e 1 ≠ H.ρ.nbr e 3 :=
    (sep_coreU H e e rfl 1 3 (by rw [h1]; norm_num) h3
      ⟨fne 3 1 (by omega) (by omega) (by norm_num), fne 3 2 (by omega) (by omega) (by norm_num)⟩
      ⟨fne 4 1 (by omega) (by omega) (by norm_num), fne 4 2 (by omega) (by omega) (by norm_num)⟩).1
  have n0 : nz H (H.ρ.fdart e 3).symm 0 = n := (S12.nz_symm_zero H e 3).trans hL
  have n1 : nz H (H.ρ.fdart e 3).symm 1 = 5 := (S12.nz_symm_one H e 2).trans h2
  have n2 : nz H (H.ρ.fdart e 3).symm 2 = H.ρ.faceLen (H.ρ.nbr e 4) := S12.nz_symm_last H e 3 2 h3
  have nb0 : H.ρ.nbr (H.ρ.fdart e 3).symm 0 = H.ρ.face e := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 3).symm 0).symm = _
    rw [H.ρ.fdart_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]
  have nb1 : H.ρ.nbr (H.ρ.fdart e 3).symm 1 = H.ρ.nbr e 2 := S12.nbr_symm_one H e 2
  have nb2 : H.ρ.nbr (H.ρ.fdart e 3).symm 2 = H.ρ.nbr e 4 := S12.nbr_symm_last H e 3 2 h3
  have hfd : H.ρ.face (H.ρ.fdart e 3).symm = H.ρ.nbr e 3 := rfl
  have hadj21 : Adjc H (H.ρ.nbr e 2) (H.ρ.nbr e 1) := by
    refine ⟨fun h => ?_, S12.faceAdj_spoke H e 1⟩
    have h' := congrArg H.ρ.faceLen h
    rw [h2, h1] at h'
    norm_num at h'
  have hR4 : R4bcond H (H.ρ.fdart e 3).symm :=
    ⟨1, by norm_num, n1, H.ρ.nbr e 1, h1, fun h => hne13 (h.trans hfd), by rw [nb1]; exact hadj21⟩
  have hdis2 : dis4 H (H.ρ.fdart e 3).symm 2 := by
    refine ⟨H.ρ.nbr e 1, h1, fun h => hne13 (h.trans hfd), ⟨1, by norm_num, n1, by rw [nb1]; exact hadj21⟩, ?_⟩
    rw [nb2, Finset.disjoint_left]
    intro u hu4 hu1
    exact win_disj_T1 H e h1 h2 h3 hY u hu1 hu4
  have hndis0 : ¬ dis4 H (H.ρ.fdart e 3).symm 0 := by
    rintro ⟨g, hg3, hgd, ⟨p, hp, hp5, hadj⟩, hdisj⟩
    have hp1 : p = 1 := by
      interval_cases p
      · rw [n0] at hp5; omega
      · rfl
      · rw [n2] at hp5; omega
    subst hp1
    rw [nb1] at hadj
    rcases S12.pn3 H e h1 h2 h3 g hg3 hadj.2 with rfl | rfl
    · rw [nb0] at hdisj
      exact Finset.disjoint_left.1 hdisj (H.ρ.fvert_mem_faceVerts_ex e 1) (S12.fvert_mem_nbr H e 1)
    · exact hgd rfl
  have hamt : amt4b H (H.ρ.fdart e 3).symm = 1 / 6 := by
    unfold amt4b
    simp only [n1, ↓reduceIte, hndis0, hdis2, false_and, not_false_eq_true, and_self, true_and]
  rw [S12.dir_of_three H (H.ρ.fdart e 3).symm h3, dir3_eq_T3, if_pos hR4, hamt, n0, n1, n2]
  exact le_of_eq (T3_eq_v4 _ _ _ _ _ h11 (Or.inl ⟨rfl, hY⟩))

/-! ### The faces before and after the window -/

/-- **The faces across the edges `0` and `4` are not both 9-faces, every length.** As `win_ends9`; the two faces
are distinct by `win_XY_ne` (no Lemma 1.3 for `f`). -/
theorem win_ends9U (H : HK.HKData G) (e : G.Dart)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) :
    ¬ (H.ρ.faceLen (H.ρ.nbr e 0) = 9 ∧ H.ρ.faceLen (H.ρ.nbr e 4) = 9) := by
  rintro ⟨h90, h94⟩
  -- the apex of `T1`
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
  have hX0 : H.ρ.nbr (H.ρ.fdart e 2).symm 2 = H.ρ.nbr e 0 := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm = _
    rw [← H.ρ.face_rot, hr1]
    exact H.ρ.face_spoke_succ_symm e H.cubic 0
  have ht0 : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 0) := by
    rw [← hX0]
    exact S12.fvert_succ_mem_nbr H _ 2
  -- the apex of `T2`
  have hz2 : (H.ρ.spoke e 4).symm = H.ρ.rot (H.ρ.spoke e 3).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 3).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 3).symm 1) :=
      H.ρ.fdart_succ _ 1
    rw [S12.fdart_symm_last H e 3 2 h3, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
    exact h
  have hz1 : (H.ρ.spoke e 3).symm = H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 2).symm 4 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 3) :=
      H.ρ.fdart_succ _ 3
    rw [S12.fdart_symm_last H e 2 4 h2, H.ρ.facePerm_apply] at h
    exact h
  have hz3 : H.ρ.rot (H.ρ.spoke e 4).symm = (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := by
    rw [hz2, hz1, H.ρ.rot_rot_rot H.cubic]
  have hf4 : H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm = H.ρ.nbr e 4 := by
    rw [← hz3, ← H.ρ.facePerm_apply, H.ρ.face_facePerm, H.ρ.face_spoke]
  have ht4 : H.ρ.fvert (H.ρ.fdart e 2).symm 3 ∈ H.ρ.faceVerts (H.ρ.nbr e 4) := by
    have h := H.ρ.snd_mem_faceVerts (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm
    rw [hf4] at h
    exact h
  -- the two faces are distinct
  have hne : H.ρ.nbr e 0 ≠ H.ρ.nbr e 4 := win_XY_ne H e h1 h2 h3
  obtain ⟨e', he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic hne ht0 ht4
  exact H.item23_five _ _ h90 h94 hne ⟨e', he1, he2⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.sep_coreU
#print axioms Erdos64.Planar.Top.T54M.r14b_v2U
#print axioms Erdos64.Planar.Top.T54M.r14b_v3U
#print axioms Erdos64.Planar.Top.T54M.r5_T1U
#print axioms Erdos64.Planar.Top.T54M.r5_T3U
#print axioms Erdos64.Planar.Top.T54M.r4b_T1U
#print axioms Erdos64.Planar.Top.T54M.r4b_T3U
#print axioms Erdos64.Planar.Top.T54M.win_ends9U
