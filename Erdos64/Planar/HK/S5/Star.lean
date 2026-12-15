/-
Erdős Problem 64 for cubic planar graphs: the star of a `3`-face (a lemma of [HK] Section 5).
-/
module

public import Erdos64.Planar.HK.S2.BaseItems
public import Erdos64.Planar.HK.S2.BaseFace

/-!
# The star of a `3`-face

Let `e` be a dart of a `3`-face `t`, with vertices `t_m = fvert e m` (`m = 0, 1, 2`). Let `N_m` be
the face across the `m`-th edge of `t` (`nbr e m`) and `y_m` the far end of the spoke at `t_m`.
The spoke at `t_{m+1}` lies on `N_m` and `N_{m+1}`. If the three neighbours `N_0, N_1, N_2` are
normal, their vertices other than `t_0, t_1, t_2` form a cycle of length `|N_0| + |N_1| + |N_2| - 9`
(`exists_isCyc_star`). The cycle is the concatenation of three open arcs, the arc of `N_m` running
from `y_m` to `y_{m+1}` along `N_m` without `t_m` and `t_{m+1}`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The dart `(spoke e (m+1)).symm`: its face is the neighbour across the `m`-th edge, and its
walking coordinates are `y_{m+1}, t_{m+1}, t_m, y_m`. -/
noncomputable def rep (H : HK.HKData G) (e : G.Dart) (m : ℕ) : G.Dart := (H.ρ.spoke e (m + 1)).symm

/-- The open arc of the neighbour across the `m`-th edge: the walking coordinates `3 ≤ k < |N_m|`. -/
noncomputable def arc (H : HK.HKData G) (e : G.Dart) (m : ℕ) : List V :=
  (List.range' 3 (H.ρ.faceLen (H.ρ.nbr e m) - 3)).map (H.ρ.fvert (rep H e m))

theorem rot_spoke_succ (H : HK.HKData G) (e : G.Dart) (m : ℕ) :
    H.ρ.rot (H.ρ.spoke e (m + 1)) = (H.ρ.fdart e m).symm := by
  unfold RotationSystem.spoke
  rw [H.ρ.fdart_succ e m, H.ρ.facePerm_apply, H.ρ.rot_rot_rot H.cubic]

theorem fdart_one' (H : HK.HKData G) (d : G.Dart) : H.ρ.fdart d 1 = H.ρ.facePerm d := by
  simpa [RotationSystem.fdart_zero] using H.ρ.fdart_succ d 0

theorem fdart_two' (H : HK.HKData G) (d : G.Dart) :
    H.ρ.fdart d 2 = H.ρ.facePerm (H.ρ.fdart d 1) := by
  simpa using H.ρ.fdart_succ d 1

theorem fdart_three' (H : HK.HKData G) (d : G.Dart) :
    H.ρ.fdart d 3 = H.ρ.facePerm (H.ρ.fdart d 2) := by
  simpa using H.ρ.fdart_succ d 2

theorem rep_face (H : HK.HKData G) (e : G.Dart) (m : ℕ) :
    H.ρ.face (rep H e m) = H.ρ.nbr e m :=
  H.ρ.face_spoke_succ_symm e H.cubic m

/-- The walking coordinates `0, 1, 2, 3` of the neighbour across the `m`-th edge. -/
theorem walk (H : HK.HKData G) (e : G.Dart) (m : ℕ) :
    H.ρ.fvert (rep H e m) 0 = (H.ρ.spoke e (m + 1)).snd ∧
    H.ρ.fvert (rep H e m) 1 = H.ρ.fvert e (m + 1) ∧
    H.ρ.fvert (rep H e m) 2 = H.ρ.fvert e m ∧
    H.ρ.fvert (rep H e m) 3 = (H.ρ.spoke e m).snd := by
  have h1 : H.ρ.fdart (rep H e m) 1 = H.ρ.rot (H.ρ.spoke e (m + 1)) := by
    rw [fdart_one', H.ρ.facePerm_apply]
    rfl
  have h2 : H.ρ.fdart (rep H e m) 2 = H.ρ.spoke e m := by
    rw [fdart_two', h1, rot_spoke_succ H e m, H.ρ.facePerm_symm_apply]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RotationSystem.fvert
    rw [H.ρ.fdart_zero]
    rfl
  · unfold RotationSystem.fvert
    rw [h1, H.ρ.fst_rot, H.ρ.fst_spoke]
    rfl
  · unfold RotationSystem.fvert
    rw [h2, H.ρ.fst_spoke]
    rfl
  · unfold RotationSystem.fvert
    rw [fdart_three', H.ρ.fst_facePerm, h2]

theorem fdart_add_three (H : HK.HKData G) (e : G.Dart)
    (ht : H.ρ.faceLen (H.ρ.face e) = 3) (m : ℕ) : H.ρ.fdart e (m + 3) = H.ρ.fdart e m := by
  have := H.ρ.fdart_add_faceLen e m
  rwa [ht] at this

theorem spoke_add_three (H : HK.HKData G) (e : G.Dart)
    (ht : H.ρ.faceLen (H.ρ.face e) = 3) (m : ℕ) : H.ρ.spoke e (m + 3) = H.ρ.spoke e m := by
  unfold RotationSystem.spoke
  rw [fdart_add_three H e ht m]

theorem fvert_add_three (H : HK.HKData G) (e : G.Dart)
    (ht : H.ρ.faceLen (H.ρ.face e) = 3) (m : ℕ) : H.ρ.fvert e (m + 3) = H.ρ.fvert e m := by
  unfold RotationSystem.fvert
  rw [fdart_add_three H e ht m]

theorem nbr_add_three (H : HK.HKData G) (e : G.Dart)
    (ht : H.ρ.faceLen (H.ρ.face e) = 3) (m : ℕ) : H.ρ.nbr e (m + 3) = H.ρ.nbr e m := by
  unfold RotationSystem.nbr
  rw [fdart_add_three H e ht m]

/-- The three faces at a vertex (the faces of a dart and of its rotations) are distinct. -/
theorem faces_at_distinct (H : HK.HKData G) (d : G.Dart) :
    H.ρ.face d ≠ H.ρ.face (H.ρ.rot d) ∧ H.ρ.face d ≠ H.ρ.face (H.ρ.rot (H.ρ.rot d)) ∧
      H.ρ.face (H.ρ.rot d) ≠ H.ρ.face (H.ρ.rot (H.ρ.rot d)) :=
  ⟨fun h => H.ρ.face_rot_ne H.cubic d (H.faceCycle _) h.symm,
    fun h => H.ρ.face_rot_rot_ne H.cubic d (H.faceCycle _) h.symm,
    fun h => H.ρ.face_rot_rot_ne_face_rot H.cubic d (H.faceCycle _) h.symm⟩

/-- A face containing the vertex `t_{m+1}` of the `3`-face is `t`, `N_{m+1}` or `N_m`. -/
theorem faces_at_succ (H : HK.HKData G) (e : G.Dart) (m : ℕ) {F : H.ρ.Face}
    (hF : H.ρ.fvert e (m + 1) ∈ H.ρ.faceVerts F) :
    F = H.ρ.face e ∨ F = H.ρ.nbr e (m + 1) ∨ F = H.ρ.nbr e m := by
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e (m + 1)) hF with h | h | h
  · left
    rw [h, RotationSystem.face_fdart]
  · right; left
    rw [h]
    exact H.ρ.face_spoke e (m + 1)
  · right; right
    rw [h]
    change H.ρ.face (H.ρ.rot (H.ρ.spoke e (m + 1))) = _
    rw [H.ρ.face_rot]
    exact H.ρ.face_spoke_succ_symm e H.cubic m

theorem rep_inj (H : HK.HKData G) (e : G.Dart) (m : ℕ) {i j : ℕ}
    (hi : i < H.ρ.faceLen (H.ρ.nbr e m)) (hj : j < H.ρ.faceLen (H.ρ.nbr e m))
    (h : H.ρ.fvert (rep H e m) i = H.ρ.fvert (rep H e m) j) : i = j := by
  refine H.ρ.fvert_injOn (rep H e m) (H.faceCycle _) ?_ ?_ h
  · rw [rep_face]; exact hi
  · rw [rep_face]; exact hj

theorem mem_arc (H : HK.HKData G) (e : G.Dart) (m : ℕ) (x : V) :
    x ∈ arc H e m ↔ ∃ k, 3 ≤ k ∧ k < H.ρ.faceLen (H.ρ.nbr e m) ∧
      H.ρ.fvert (rep H e m) k = x := by
  have h3 := H.three_le_faceLen (H.ρ.nbr e m)
  unfold arc
  rw [H.ρ.mem_map_fvert_range' (rep H e m)]
  constructor
  · rintro ⟨j, h1, h2, h4⟩
    exact ⟨j, h1, by omega, h4⟩
  · rintro ⟨j, h1, h2, h4⟩
    exact ⟨j, h1, by omega, h4⟩

theorem length_arc (H : HK.HKData G) (e : G.Dart) (m : ℕ) :
    (arc H e m).length = H.ρ.faceLen (H.ρ.nbr e m) - 3 := by
  unfold arc
  simp

/-- The vertices of the neighbour across the `m`-th edge: the walking coordinates. -/
theorem fvert_rep_mem (H : HK.HKData G) (e : G.Dart) (m k : ℕ) :
    H.ρ.fvert (rep H e m) k ∈ H.ρ.faceVerts (H.ρ.nbr e m) := by
  rw [← rep_face H e m]
  exact H.ρ.fvert_mem_faceVerts _ _

/-- Two faces sharing the spoke `S`: a common vertex other than `S.fst` is `S.snd`. -/
theorem common_eq_snd (H : HK.HKData G) (S : G.Dart)
    (hn : H.Normal (H.ρ.face S) ∨ H.Normal (H.ρ.face S.symm)) {x : V}
    (hxF : x ∈ H.ρ.faceVerts (H.ρ.face S)) (hxG : x ∈ H.ρ.faceVerts (H.ρ.face S.symm))
    (hx : x ≠ S.fst) : x = S.snd := by
  have hS : S.fst ∈ H.ρ.faceVerts (H.ρ.face S) := H.ρ.fst_mem_faceVerts S
  have hS' : S.fst ∈ H.ρ.faceVerts (H.ρ.face S.symm) := H.ρ.snd_mem_faceVerts S.symm
  obtain ⟨hadj, he1, he2⟩ :=
    H.lemma13 (H.ρ.face S) (H.ρ.face S.symm) (H.face_ne_face_symm S) hn x S.fst hx hxF hS hxG hS'
  obtain ⟨d', hd1, hd2⟩ : ∃ d' : G.Dart, d'.fst = S.fst ∧ d'.snd = x :=
    ⟨⟨(S.fst, x), hadj.symm⟩, rfl, rfl⟩
  have hedge : d'.edge = s(x, S.fst) := by
    rw [← hd1, ← hd2]
    exact Sym2.eq_swap
  have h1 : H.ρ.face S = H.ρ.face d' ∨ H.ρ.face S = H.ρ.face d'.symm := by
    rw [← H.ρ.mem_faceEdges_iff d' (H.ρ.face S), hedge]
    exact he1
  have h2 : H.ρ.face S.symm = H.ρ.face d' ∨ H.ρ.face S.symm = H.ρ.face d'.symm := by
    rw [← H.ρ.mem_faceEdges_iff d' (H.ρ.face S.symm), hedge]
    exact he2
  rcases H.ρ.eq_or_eq_rot_or_eq_rot_rot H.cubic S d' hd1 with h | h | h
  · rw [h] at hd2
    exact hd2.symm
  · exfalso
    rw [h] at h1
    rcases h1 with h1 | h1
    · rw [H.ρ.face_rot] at h1
      exact H.face_ne_face_symm S h1
    · rw [← H.ρ.face_rot (H.ρ.rot S)] at h1
      exact H.ρ.face_rot_rot_ne H.cubic S (H.faceCycle _) h1.symm
  · exfalso
    rw [h] at h2
    rcases h2 with h2 | h2
    · rw [← H.ρ.face_rot S] at h2
      exact H.ρ.face_rot_rot_ne_face_rot H.cubic S (H.faceCycle _) h2.symm
    · rw [H.ρ.face_rot_rot_symm H.cubic S] at h2
      exact H.face_ne_face_symm S h2.symm

theorem nbr_adj (H : HK.HKData G) (e : G.Dart) (m : ℕ) :
    H.FaceAdj (H.ρ.face e) (H.ρ.nbr e m) ∧ H.ρ.face e ≠ H.ρ.nbr e m := by
  constructor
  · refine ⟨(H.ρ.fdart e m).edge, ?_, ?_⟩
    · have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart e m)
      rwa [H.ρ.face_fdart] at h
    · exact H.ρ.edge_mem_faceEdges_symm (H.ρ.fdart e m)
  · have h := H.face_ne_face_symm (H.ρ.fdart e m)
    rwa [H.ρ.face_fdart] at h

theorem five_le_nbr (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3) (m : ℕ) :
    5 ≤ H.ρ.faceLen (H.ρ.nbr e m) := by
  have h3 := H.three_le_faceLen (H.ρ.nbr e m)
  have hU := H.faceLen_notMem_U7 (H.ρ.nbr e m)
  have h4 : H.ρ.faceLen (H.ρ.nbr e m) ≠ 4 := fun h => hU (by rw [h]; decide)
  have hne3 : H.ρ.faceLen (H.ρ.nbr e m) ≠ 3 := fun h =>
    H.item23_one (H.ρ.face e) (H.ρ.nbr e m) ht h (nbr_adj H e m).2 (nbr_adj H e m).1
  omega

theorem arc_junction (H : HK.HKData G) (e : G.Dart) (m : ℕ) (hp : 5 ≤ H.ρ.faceLen (H.ρ.nbr e m)) :
    G.Adj (H.ρ.fvert (rep H e m) (H.ρ.faceLen (H.ρ.nbr e m) - 1)) (H.ρ.fvert (rep H e m) 0) := by
  have h := H.ρ.adj_fvert_succ (rep H e m) (H.ρ.faceLen (H.ρ.nbr e m) - 1)
  have hk : H.ρ.faceLen (H.ρ.nbr e m) - 1 + 1 = H.ρ.faceLen (H.ρ.face (rep H e m)) := by
    rw [rep_face]
    omega
  rw [hk, H.ρ.fvert_faceLen] at h
  exact h

theorem isChain_arc (H : HK.HKData G) (e : G.Dart) (m : ℕ) :
    List.IsChain G.Adj (arc H e m) := by
  unfold arc
  exact H.ρ.isChain_map_fvert_range' (rep H e m) 3 _

theorem arc_head (H : HK.HKData G) (e : G.Dart) (m : ℕ) (hp : 5 ≤ H.ρ.faceLen (H.ρ.nbr e m)) :
    (arc H e m).head? = some (H.ρ.fvert (rep H e m) 3) := by
  unfold arc
  rw [RotationSystem.head?_map_range' _ (by omega)]

theorem arc_last (H : HK.HKData G) (e : G.Dart) (m : ℕ) (hp : 5 ≤ H.ρ.faceLen (H.ρ.nbr e m)) :
    (arc H e m).getLast? = some (H.ρ.fvert (rep H e m) (H.ρ.faceLen (H.ρ.nbr e m) - 1)) := by
  unfold arc
  rw [RotationSystem.getLast?_map_range' _ (by omega)]
  congr 2
  omega

theorem arc_nodup (H : HK.HKData G) (e : G.Dart) (m : ℕ) (hp : 5 ≤ H.ρ.faceLen (H.ρ.nbr e m)) :
    (arc H e m).Nodup := by
  unfold arc
  exact H.ρ.nodup_map_fvert_range' (rep H e m) (H.faceCycle _) (s := 3)
    (n := H.ρ.faceLen (H.ρ.nbr e m) - 3) (by rw [rep_face]; omega)

theorem fdart_faces_one (H : HK.HKData G) (e : G.Dart) :
    H.ρ.face (H.ρ.rot (H.ρ.fdart e 1)) = H.ρ.nbr e 1 ∧
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart e 1))) = H.ρ.nbr e 0 := by
  refine ⟨H.ρ.face_spoke e 1, ?_⟩
  rw [H.ρ.face_rot]
  exact H.ρ.face_spoke_succ_symm e H.cubic 0

theorem fdart_faces_two (H : HK.HKData G) (e : G.Dart) :
    H.ρ.face (H.ρ.rot (H.ρ.fdart e 2)) = H.ρ.nbr e 2 ∧
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart e 2))) = H.ρ.nbr e 1 := by
  refine ⟨H.ρ.face_spoke e 2, ?_⟩
  rw [H.ρ.face_rot]
  exact H.ρ.face_spoke_succ_symm e H.cubic 1

theorem fdart_faces_three (H : HK.HKData G) (e : G.Dart) :
    H.ρ.face (H.ρ.rot (H.ρ.fdart e 3)) = H.ρ.nbr e 3 ∧
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart e 3))) = H.ρ.nbr e 2 := by
  refine ⟨H.ρ.face_spoke e 3, ?_⟩
  rw [H.ρ.face_rot]
  exact H.ρ.face_spoke_succ_symm e H.cubic 2

theorem nbr3_eq (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3) :
    H.ρ.nbr e 3 = H.ρ.nbr e 0 :=
  nbr_add_three H e ht 0

theorem t_ne_nbr0 (H : HK.HKData G) (e : G.Dart) : H.ρ.face e ≠ H.ρ.nbr e 0 := by
  have h := (faces_at_distinct H (H.ρ.fdart e 1)).2.1
  rw [H.ρ.face_fdart, (fdart_faces_one H e).2] at h
  exact h

theorem t_ne_nbr1 (H : HK.HKData G) (e : G.Dart) : H.ρ.face e ≠ H.ρ.nbr e 1 := by
  have h := (faces_at_distinct H (H.ρ.fdart e 1)).1
  rw [H.ρ.face_fdart, (fdart_faces_one H e).1] at h
  exact h

theorem t_ne_nbr2 (H : HK.HKData G) (e : G.Dart) : H.ρ.face e ≠ H.ρ.nbr e 2 := by
  have h := (faces_at_distinct H (H.ρ.fdart e 2)).1
  rw [H.ρ.face_fdart, (fdart_faces_two H e).1] at h
  exact h

theorem nbr01_ne (H : HK.HKData G) (e : G.Dart) : H.ρ.nbr e 0 ≠ H.ρ.nbr e 1 := by
  have h := (faces_at_distinct H (H.ρ.fdart e 1)).2.2
  rw [(fdart_faces_one H e).1, (fdart_faces_one H e).2] at h
  exact h.symm

theorem nbr12_ne (H : HK.HKData G) (e : G.Dart) : H.ρ.nbr e 1 ≠ H.ρ.nbr e 2 := by
  have h := (faces_at_distinct H (H.ρ.fdart e 2)).2.2
  rw [(fdart_faces_two H e).1, (fdart_faces_two H e).2] at h
  exact h.symm

theorem nbr02_ne (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3) :
    H.ρ.nbr e 0 ≠ H.ρ.nbr e 2 := by
  have h := (faces_at_distinct H (H.ρ.fdart e 3)).2.2
  rw [(fdart_faces_three H e).1, (fdart_faces_three H e).2, nbr3_eq H e ht] at h
  exact h

/-- The vertex `t_2` is not on the neighbour across the `0`-th edge. -/
theorem t2_notin_nbr0 (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3)
    (h : H.ρ.fvert e 2 ∈ H.ρ.faceVerts (H.ρ.nbr e 0)) : False := by
  rcases faces_at_succ H e 1 h with h' | h' | h'
  · exact t_ne_nbr0 H e h'.symm
  · exact nbr02_ne H e ht h'
  · exact nbr01_ne H e h'

/-- The vertex `t_0` is not on the neighbour across the `1`-st edge. -/
theorem t0_notin_nbr1 (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3)
    (h : H.ρ.fvert e 0 ∈ H.ρ.faceVerts (H.ρ.nbr e 1)) : False := by
  have hF : H.ρ.fvert e (2 + 1) ∈ H.ρ.faceVerts (H.ρ.nbr e 1) := by
    rw [show (2 : ℕ) + 1 = 0 + 3 from rfl, fvert_add_three H e ht 0]
    exact h
  rcases faces_at_succ H e 2 hF with h' | h' | h'
  · exact t_ne_nbr1 H e h'.symm
  · rw [show (2 : ℕ) + 1 = 0 + 3 from rfl, nbr_add_three H e ht 0] at h'
    exact nbr01_ne H e h'.symm
  · exact nbr12_ne H e h'

/-- The vertex `t_1` is not on the neighbour across the `2`-nd edge. -/
theorem t1_notin_nbr2 (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3)
    (h : H.ρ.fvert e 1 ∈ H.ρ.faceVerts (H.ρ.nbr e 2)) : False := by
  rcases faces_at_succ H e 0 h with h' | h' | h'
  · exact t_ne_nbr2 H e h'.symm
  · exact nbr12_ne H e h'.symm
  · exact nbr02_ne H e ht h'.symm

/-- The neighbours across the `0`-th and `1`-st edges share no open arc vertex. -/
theorem disj01 (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3)
    (hn1 : H.Normal (H.ρ.nbr e 1)) (x : V) (hx0 : x ∈ arc H e 0) (hx1 : x ∈ arc H e 1) :
    False := by
  have p0 := five_le_nbr H e ht 0
  obtain ⟨k0, hk0a, hk0b, hk0⟩ := (mem_arc H e 0 x).1 hx0
  obtain ⟨k1, hk1a, hk1b, hk1⟩ := (mem_arc H e 1 x).1 hx1
  have hS1 : H.ρ.face (H.ρ.spoke e 1) = H.ρ.nbr e 1 := H.ρ.face_spoke e 1
  have hS0 : H.ρ.face (H.ρ.spoke e 1).symm = H.ρ.nbr e 0 :=
    H.ρ.face_spoke_succ_symm e H.cubic 0
  have hxF : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 1)) := by
    rw [hS1, ← hk1]
    exact fvert_rep_mem H e 1 k1
  have hxG : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 1).symm) := by
    rw [hS0, ← hk0]
    exact fvert_rep_mem H e 0 k0
  have hn : H.Normal (H.ρ.face (H.ρ.spoke e 1)) ∨ H.Normal (H.ρ.face (H.ρ.spoke e 1).symm) :=
    Or.inl (by rw [hS1]; exact hn1)
  have hb0 : H.ρ.fvert (rep H e 0) 1 = (H.ρ.spoke e 1).fst :=
    ((walk H e 0).2.1).trans (H.ρ.fst_spoke e 1).symm
  have hxS : x ≠ (H.ρ.spoke e 1).fst := by
    intro h
    have h2 : H.ρ.fvert (rep H e 0) k0 = H.ρ.fvert (rep H e 0) 1 := hk0.trans (h.trans hb0.symm)
    have := rep_inj H e 0 hk0b (by omega) h2
    omega
  have hxy := common_eq_snd H (H.ρ.spoke e 1) hn hxF hxG hxS
  have h0 : H.ρ.fvert (rep H e 0) 0 = (H.ρ.spoke e 1).snd := (walk H e 0).1
  have h2 : H.ρ.fvert (rep H e 0) k0 = H.ρ.fvert (rep H e 0) 0 := hk0.trans (hxy.trans h0.symm)
  have := rep_inj H e 0 hk0b (by omega) h2
  omega

/-- The neighbours across the `1`-st and `2`-nd edges share no open arc vertex. -/
theorem disj12 (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3)
    (hn2 : H.Normal (H.ρ.nbr e 2)) (x : V) (hx1 : x ∈ arc H e 1) (hx2 : x ∈ arc H e 2) :
    False := by
  have p1 := five_le_nbr H e ht 1
  obtain ⟨k1, hk1a, hk1b, hk1⟩ := (mem_arc H e 1 x).1 hx1
  obtain ⟨k2, hk2a, hk2b, hk2⟩ := (mem_arc H e 2 x).1 hx2
  have hS2 : H.ρ.face (H.ρ.spoke e 2) = H.ρ.nbr e 2 := H.ρ.face_spoke e 2
  have hS1 : H.ρ.face (H.ρ.spoke e 2).symm = H.ρ.nbr e 1 :=
    H.ρ.face_spoke_succ_symm e H.cubic 1
  have hxF : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 2)) := by
    rw [hS2, ← hk2]
    exact fvert_rep_mem H e 2 k2
  have hxG : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 2).symm) := by
    rw [hS1, ← hk1]
    exact fvert_rep_mem H e 1 k1
  have hn : H.Normal (H.ρ.face (H.ρ.spoke e 2)) ∨ H.Normal (H.ρ.face (H.ρ.spoke e 2).symm) :=
    Or.inl (by rw [hS2]; exact hn2)
  have hb1 : H.ρ.fvert (rep H e 1) 1 = (H.ρ.spoke e 2).fst :=
    ((walk H e 1).2.1).trans (H.ρ.fst_spoke e 2).symm
  have hxS : x ≠ (H.ρ.spoke e 2).fst := by
    intro h
    have h2 : H.ρ.fvert (rep H e 1) k1 = H.ρ.fvert (rep H e 1) 1 := hk1.trans (h.trans hb1.symm)
    have := rep_inj H e 1 hk1b (by omega) h2
    omega
  have hxy := common_eq_snd H (H.ρ.spoke e 2) hn hxF hxG hxS
  have h0 : H.ρ.fvert (rep H e 1) 0 = (H.ρ.spoke e 2).snd := (walk H e 1).1
  have h2 : H.ρ.fvert (rep H e 1) k1 = H.ρ.fvert (rep H e 1) 0 := hk1.trans (hxy.trans h0.symm)
  have := rep_inj H e 1 hk1b (by omega) h2
  omega

/-- The neighbours across the `2`-nd and `0`-th edges share no open arc vertex. -/
theorem disj20 (H : HK.HKData G) (e : G.Dart) (ht : H.ρ.faceLen (H.ρ.face e) = 3)
    (hn0 : H.Normal (H.ρ.nbr e 0)) (x : V) (hx2 : x ∈ arc H e 2) (hx0 : x ∈ arc H e 0) :
    False := by
  have p2 := five_le_nbr H e ht 2
  obtain ⟨k2, hk2a, hk2b, hk2⟩ := (mem_arc H e 2 x).1 hx2
  obtain ⟨k0, hk0a, hk0b, hk0⟩ := (mem_arc H e 0 x).1 hx0
  have hs3 : H.ρ.spoke e 3 = H.ρ.spoke e 0 := spoke_add_three H e ht 0
  have hf3 : H.ρ.fvert e 3 = H.ρ.fvert e 0 := fvert_add_three H e ht 0
  have hS0 : H.ρ.face (H.ρ.spoke e 0) = H.ρ.nbr e 0 := H.ρ.face_spoke e 0
  have hS2 : H.ρ.face (H.ρ.spoke e 0).symm = H.ρ.nbr e 2 := by
    have h := H.ρ.face_spoke_succ_symm e H.cubic 2
    rw [show (2 : ℕ) + 1 = 0 + 3 from rfl, spoke_add_three H e ht 0] at h
    exact h
  have hxF : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 0)) := by
    rw [hS0, ← hk0]
    exact fvert_rep_mem H e 0 k0
  have hxG : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 0).symm) := by
    rw [hS2, ← hk2]
    exact fvert_rep_mem H e 2 k2
  have hn : H.Normal (H.ρ.face (H.ρ.spoke e 0)) ∨ H.Normal (H.ρ.face (H.ρ.spoke e 0).symm) :=
    Or.inl (by rw [hS0]; exact hn0)
  have hb2 : H.ρ.fvert (rep H e 2) 1 = (H.ρ.spoke e 0).fst := by
    rw [H.ρ.fst_spoke]
    exact ((walk H e 2).2.1).trans hf3
  have hxS : x ≠ (H.ρ.spoke e 0).fst := by
    intro h
    have h2 : H.ρ.fvert (rep H e 2) k2 = H.ρ.fvert (rep H e 2) 1 := hk2.trans (h.trans hb2.symm)
    have := rep_inj H e 2 hk2b (by omega) h2
    omega
  have hxy := common_eq_snd H (H.ρ.spoke e 0) hn hxF hxG hxS
  have h0 : H.ρ.fvert (rep H e 2) 0 = (H.ρ.spoke e 0).snd := by
    rw [(walk H e 2).1, hs3]
  have h2 : H.ρ.fvert (rep H e 2) k2 = H.ρ.fvert (rep H e 2) 0 := hk2.trans (hxy.trans h0.symm)
  have := rep_inj H e 2 hk2b (by omega) h2
  omega

theorem head_append_arc (H : HK.HKData G) (e : G.Dart) (m : ℕ)
    (hp : 5 ≤ H.ρ.faceLen (H.ρ.nbr e m)) (R : List V) :
    (arc H e m ++ R).head? = some (H.ρ.fvert (rep H e m) 3) := by
  rw [List.head?_append, arc_head H e m hp]
  rfl

/-- [HK] star lemma (Section 5, used in Lemma 5.6): for a `3`-face `t` with normal neighbours
`N_0, N_1, N_2` (across its three edges), the vertices of `N_0, N_1, N_2` other than the three
vertices of `t` form a cycle of length `|N_0| + |N_1| + |N_2| - 9`. -/
theorem exists_isCyc_star (H : HK.HKData G) (e : G.Dart)
    (ht : H.ρ.faceLen (H.ρ.face e) = 3)
    (hn0 : H.Normal (H.ρ.nbr e 0)) (hn1 : H.Normal (H.ρ.nbr e 1))
    (hn2 : H.Normal (H.ρ.nbr e 2)) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + 9 = H.ρ.faceLen (H.ρ.nbr e 0) + H.ρ.faceLen (H.ρ.nbr e 1) +
        H.ρ.faceLen (H.ρ.nbr e 2) ∧
      ∀ x, x ∈ l ↔ (x ≠ H.ρ.fvert e 0 ∧ x ≠ H.ρ.fvert e 1 ∧ x ≠ H.ρ.fvert e 2) ∧
        (x ∈ H.ρ.faceVerts (H.ρ.nbr e 0) ∨ x ∈ H.ρ.faceVerts (H.ρ.nbr e 1) ∨
          x ∈ H.ρ.faceVerts (H.ρ.nbr e 2)) := by
  have p0 := five_le_nbr H e ht 0
  have p1 := five_le_nbr H e ht 1
  have p2 := five_le_nbr H e ht 2
  have hs3 : H.ρ.spoke e 3 = H.ρ.spoke e 0 := spoke_add_three H e ht 0
  have hf3 : H.ρ.fvert e 3 = H.ρ.fvert e 0 := fvert_add_three H e ht 0
  have a0 : H.ρ.fvert (rep H e 0) 0 = (H.ρ.spoke e 1).snd := (walk H e 0).1
  have b0 : H.ρ.fvert (rep H e 0) 1 = H.ρ.fvert e 1 := (walk H e 0).2.1
  have c0 : H.ρ.fvert (rep H e 0) 2 = H.ρ.fvert e 0 := (walk H e 0).2.2.1
  have d0 : H.ρ.fvert (rep H e 0) 3 = (H.ρ.spoke e 0).snd := (walk H e 0).2.2.2
  have a1 : H.ρ.fvert (rep H e 1) 0 = (H.ρ.spoke e 2).snd := (walk H e 1).1
  have b1 : H.ρ.fvert (rep H e 1) 1 = H.ρ.fvert e 2 := (walk H e 1).2.1
  have c1 : H.ρ.fvert (rep H e 1) 2 = H.ρ.fvert e 1 := (walk H e 1).2.2.1
  have d1 : H.ρ.fvert (rep H e 1) 3 = (H.ρ.spoke e 1).snd := (walk H e 1).2.2.2
  have a2 : H.ρ.fvert (rep H e 2) 0 = (H.ρ.spoke e 0).snd :=
    (walk H e 2).1.trans (congrArg (fun s => s.snd) hs3)
  have b2 : H.ρ.fvert (rep H e 2) 1 = H.ρ.fvert e 0 := (walk H e 2).2.1.trans hf3
  have c2 : H.ρ.fvert (rep H e 2) 2 = H.ρ.fvert e 2 := (walk H e 2).2.2.1
  have d2 : H.ρ.fvert (rep H e 2) 3 = (H.ρ.spoke e 2).snd := (walk H e 2).2.2.2
  have len0 := length_arc H e 0
  have len1 := length_arc H e 1
  have len2 := length_arc H e 2
  have disjA := fun x hx0 hx1 => disj01 H e ht hn1 x hx0 hx1
  have disjB := fun x hx1 hx2 => disj12 H e ht hn2 x hx1 hx2
  have disjC := fun x hx2 hx0 => disj20 H e ht hn0 x hx2 hx0
  refine ⟨arc H e 0 ++ arc H e 1 ++ arc H e 2, ?_, ?_, ?_⟩
  · refine isCyc_of_isChain (x := (H.ρ.spoke e 0).snd) ?_ ?_ ?_ ?_
    · simp only [List.length_append, len0, len1, len2]
      omega
    · refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨arc_nodup H e 0 p0, arc_nodup H e 1 p1, ?_⟩,
        arc_nodup H e 2 p2, ?_⟩
      · intro a ha b hb hab
        subst hab
        exact disjA a ha hb
      · intro a ha b hb hab
        subst hab
        rcases List.mem_append.1 ha with ha | ha
        · exact disjC a hb ha
        · exact disjB a ha hb
    · rw [List.append_assoc, head_append_arc H e 0 p0, d0]
    · simp only [List.append_assoc]
      have j0 : ∀ x ∈ (arc H e 0).getLast?,
          ∀ y ∈ (arc H e 1 ++ (arc H e 2 ++ [(H.ρ.spoke e 0).snd])).head?, G.Adj x y := by
        intro x hx y hy
        rw [arc_last H e 0 p0] at hx
        rw [head_append_arc H e 1 p1] at hy
        have hx' := Option.some.inj (Option.mem_def.1 hx)
        have hy' := Option.some.inj (Option.mem_def.1 hy)
        rw [← hx', ← hy', d1, ← a0]
        exact arc_junction H e 0 p0
      have j1 : ∀ x ∈ (arc H e 1).getLast?,
          ∀ y ∈ (arc H e 2 ++ [(H.ρ.spoke e 0).snd]).head?, G.Adj x y := by
        intro x hx y hy
        rw [arc_last H e 1 p1] at hx
        rw [head_append_arc H e 2 p2] at hy
        have hx' := Option.some.inj (Option.mem_def.1 hx)
        have hy' := Option.some.inj (Option.mem_def.1 hy)
        rw [← hx', ← hy', d2, ← a1]
        exact arc_junction H e 1 p1
      have j2 : ∀ x ∈ (arc H e 2).getLast?, ∀ y ∈ [(H.ρ.spoke e 0).snd].head?, G.Adj x y := by
        intro x hx y hy
        rw [arc_last H e 2 p2] at hx
        have hx' := Option.some.inj (Option.mem_def.1 hx)
        have hy' : y = (H.ρ.spoke e 0).snd := Option.some.inj (Option.mem_def.1 hy).symm
        rw [← hx', hy', ← a2]
        exact arc_junction H e 2 p2
      rw [List.isChain_append]
      refine ⟨isChain_arc H e 0, ?_, j0⟩
      rw [List.isChain_append]
      refine ⟨isChain_arc H e 1, ?_, j1⟩
      rw [List.isChain_append]
      exact ⟨isChain_arc H e 2, List.isChain_singleton _, j2⟩
  · simp only [List.length_append, len0, len1, len2]
    omega
  · intro x
    simp only [List.mem_append]
    constructor
    · rintro ((hx | hx) | hx)
      · obtain ⟨k, hk3, hkp, hk⟩ := (mem_arc H e 0 x).1 hx
        subst hk
        refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, Or.inl (fvert_rep_mem H e 0 k)⟩
        · have h2 : H.ρ.fvert (rep H e 0) k = H.ρ.fvert (rep H e 0) 2 := h.trans c0.symm
          have := rep_inj H e 0 hkp (by omega) h2
          omega
        · have h2 : H.ρ.fvert (rep H e 0) k = H.ρ.fvert (rep H e 0) 1 := h.trans b0.symm
          have := rep_inj H e 0 hkp (by omega) h2
          omega
        · exact t2_notin_nbr0 H e ht (by rw [← h]; exact fvert_rep_mem H e 0 k)
      · obtain ⟨k, hk3, hkp, hk⟩ := (mem_arc H e 1 x).1 hx
        subst hk
        refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, Or.inr (Or.inl (fvert_rep_mem H e 1 k))⟩
        · exact t0_notin_nbr1 H e ht (by rw [← h]; exact fvert_rep_mem H e 1 k)
        · have h2 : H.ρ.fvert (rep H e 1) k = H.ρ.fvert (rep H e 1) 2 := h.trans c1.symm
          have := rep_inj H e 1 hkp (by omega) h2
          omega
        · have h2 : H.ρ.fvert (rep H e 1) k = H.ρ.fvert (rep H e 1) 1 := h.trans b1.symm
          have := rep_inj H e 1 hkp (by omega) h2
          omega
      · obtain ⟨k, hk3, hkp, hk⟩ := (mem_arc H e 2 x).1 hx
        subst hk
        refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, Or.inr (Or.inr (fvert_rep_mem H e 2 k))⟩
        · have h2 : H.ρ.fvert (rep H e 2) k = H.ρ.fvert (rep H e 2) 1 := h.trans b2.symm
          have := rep_inj H e 2 hkp (by omega) h2
          omega
        · exact t1_notin_nbr2 H e ht (by rw [← h]; exact fvert_rep_mem H e 2 k)
        · have h2 : H.ρ.fvert (rep H e 2) k = H.ρ.fvert (rep H e 2) 2 := h.trans c2.symm
          have := rep_inj H e 2 hkp (by omega) h2
          omega
    · rintro ⟨⟨hx0, hx1, hx2⟩, hmem⟩
      rcases hmem with hm | hm | hm
      · have hiff := H.ρ.mem_faceVerts_iff_exists (rep H e 0) x
        rw [rep_face] at hiff
        obtain ⟨j, hj, hjx⟩ := hiff.1 hm
        rcases Nat.lt_or_ge j 3 with hj3 | hj3
        · interval_cases j
          · have hx1' : x ∈ arc H e 1 :=
              (mem_arc H e 1 x).2 ⟨3, by norm_num, by omega, d1.trans (a0.symm.trans hjx)⟩
            exact Or.inl (Or.inr hx1')
          · exact (hx1 (hjx.symm.trans b0)).elim
          · exact (hx0 (hjx.symm.trans c0)).elim
        · exact Or.inl (Or.inl ((mem_arc H e 0 x).2 ⟨j, hj3, hj, hjx⟩))
      · have hiff := H.ρ.mem_faceVerts_iff_exists (rep H e 1) x
        rw [rep_face] at hiff
        obtain ⟨j, hj, hjx⟩ := hiff.1 hm
        rcases Nat.lt_or_ge j 3 with hj3 | hj3
        · interval_cases j
          · have hx2' : x ∈ arc H e 2 :=
              (mem_arc H e 2 x).2 ⟨3, by norm_num, by omega, d2.trans (a1.symm.trans hjx)⟩
            exact Or.inr hx2'
          · exact (hx2 (hjx.symm.trans b1)).elim
          · exact (hx1 (hjx.symm.trans c1)).elim
        · exact Or.inl (Or.inr ((mem_arc H e 1 x).2 ⟨j, hj3, hj, hjx⟩))
      · have hiff := H.ρ.mem_faceVerts_iff_exists (rep H e 2) x
        rw [rep_face] at hiff
        obtain ⟨j, hj, hjx⟩ := hiff.1 hm
        rcases Nat.lt_or_ge j 3 with hj3 | hj3
        · interval_cases j
          · have hx0' : x ∈ arc H e 0 :=
              (mem_arc H e 0 x).2 ⟨3, by norm_num, by omega, d0.trans (a2.symm.trans hjx)⟩
            exact Or.inl (Or.inl hx0')
          · exact (hx0 (hjx.symm.trans b2)).elim
          · exact (hx2 (hjx.symm.trans c2)).elim
        · exact Or.inr ((mem_arc H e 2 x).2 ⟨j, hj3, hj, hjx⟩)

end Erdos64.Planar.HK.S5

end
