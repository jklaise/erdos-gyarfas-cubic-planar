/-
Erdős Problem 64 for cubic planar graphs: Rule 5(b) is off at a 3-row when the cap that would trigger it extends
the cluster (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MSpoke
public import Erdos64.Planar.Top.L72Key32

/-!
# Rule 5(b) and the caps of a cluster

* `r5_far` (local, no cluster): if Rule 5(b) applies to a 3-face `T = face e` next to `f` (`nz e 0 ≥ 11`), then a
  3-face contains the far end of the spoke at the apex of `T`. (The 3-face `g` of the rule is adjacent to the two
  other neighbours of `T`; these two meet only at the ends of the apex spoke, and `g ≠ T`.)
* `r5_off_cap` (cluster): for a 3-row of `c ∈ Π_f` whose two type neighbours `A`, `B` meet at the apex `lu` and at
  `lw`, the 3-face at `lw` would be the cap `[lw, la, lb]` (`la` before `lw` on `A`, `lb` after `lw` on `B`); if the
  type plus this cap is an oriented type with the same labels, `piF_append_false` gives a contradiction. So Rule 5(b)
  is off at the row. All type conditions are read with `L72.tv` and checked per instance by `decide`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Local: Rule 5(b) at a 3-face next to `f` -/

/-- Two different neighbours of a 3-face share a vertex of the 3-face. -/
theorem tri_nbr_common (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3) (i j : ℕ)
    (hi : i < 3) (hj : j < 3) (hij : i ≠ j) :
    ∃ v, v ∈ H.ρ.faceVerts (H.ρ.nbr d i) ∧ v ∈ H.ρ.faceVerts (H.ρ.nbr d j) ∧
      v ∈ H.ρ.faceVerts (H.ρ.face d) := by
  have hw : H.ρ.fvert d (2 + 1) = H.ρ.fvert d 0 := by
    have h := H.ρ.fvert_add_len d 3 h3 0
    rw [Nat.zero_add] at h
    exact h
  have m0 := H.ρ.fvert_mem_faceVerts_ex d 0
  have m1 := H.ρ.fvert_mem_faceVerts_ex d 1
  have m2 := H.ρ.fvert_mem_faceVerts_ex d 2
  have n00 : H.ρ.fvert d 0 ∈ H.ρ.faceVerts (H.ρ.nbr d 0) := S12.fvert_mem_nbr H d 0
  have n01 : H.ρ.fvert d 1 ∈ H.ρ.faceVerts (H.ρ.nbr d 0) := S12.fvert_succ_mem_nbr H d 0
  have n11 : H.ρ.fvert d 1 ∈ H.ρ.faceVerts (H.ρ.nbr d 1) := S12.fvert_mem_nbr H d 1
  have n12 : H.ρ.fvert d 2 ∈ H.ρ.faceVerts (H.ρ.nbr d 1) := S12.fvert_succ_mem_nbr H d 1
  have n22 : H.ρ.fvert d 2 ∈ H.ρ.faceVerts (H.ρ.nbr d 2) := S12.fvert_mem_nbr H d 2
  have n20 : H.ρ.fvert d 0 ∈ H.ρ.faceVerts (H.ρ.nbr d 2) := by
    rw [← hw]
    exact S12.fvert_succ_mem_nbr H d 2
  interval_cases i <;> interval_cases j
  · exact absurd rfl hij
  · exact ⟨_, n01, n11, m1⟩
  · exact ⟨_, n00, n20, m0⟩
  · exact ⟨_, n11, n01, m1⟩
  · exact absurd rfl hij
  · exact ⟨_, n12, n22, m2⟩
  · exact ⟨_, n20, n00, m0⟩
  · exact ⟨_, n22, n12, m2⟩
  · exact absurd rfl hij

/-- Two distinct faces on the two sides of an edge give a dart with that edge (as `HK.S3.exists_dart_of_faceEdges`). -/
theorem dart_of_faceEdges (H : HK.HKData G) {F F' : H.ρ.Face} (hne : F ≠ F')
    {e : Sym2 V} (h₁ : e ∈ H.ρ.faceEdges F) (h₂ : e ∈ H.ρ.faceEdges F') :
    ∃ d : G.Dart, d.edge = e ∧ H.ρ.face d = F ∧ H.ρ.face d.symm = F' := by
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ H.ρ.darts F, d.edge = e := Finset.mem_image.1 h₁
  rw [RotationSystem.mem_darts] at hd
  refine ⟨d, hde, hd, ?_⟩
  rw [← hde, H.ρ.mem_faceEdges_iff] at h₂
  rcases h₂ with h | h
  · exact absurd (hd.symm.trans h.symm) hne
  · exact h.symm

/-- **Rule 5(b) at a 3-face next to `f` forces a 3-face at the far end of the apex spoke.** -/
theorem r5_far (H : HK.HKData G) (e : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face e) = 3) (h0 : 11 ≤ nz H e 0)
    (hR : R5bcond H e) :
    ∃ g : H.ρ.Face, H.ρ.faceLen g = 3 ∧ (H.ρ.spoke e 2).snd ∈ H.ρ.faceVerts g := by
  obtain ⟨p, q, hp, hq, hp5, hq9, g, hg3, hgT, hadjP, hadjQ⟩ := hR
  have hp0 : p ≠ 0 := by rintro rfl; omega
  have hq0 : q ≠ 0 := by rintro rfl; omega
  have hpq : p ≠ q := by rintro rfl; omega
  -- a dart of `g` on its edge with the `p`-th neighbour
  obtain ⟨ed, he1, he2⟩ := hadjP.2
  obtain ⟨dg, -, hdg, hdgs⟩ := dart_of_faceEdges H (Ne.symm hadjP.1) he2 he1
  have hg3' : H.ρ.faceLen (H.ρ.face dg) = 3 := by rw [hdg]; exact hg3
  have hP0 : H.ρ.nbr dg 0 = H.ρ.nbr e p := hdgs
  -- the `q`-th neighbour of `e` is a neighbour of `g`
  have hneQ : H.ρ.face dg ≠ H.ρ.nbr e q := by
    rw [hdg]
    exact fun h => hadjQ.1 h.symm
  have hadjQ' : H.FaceAdj (H.ρ.face dg) (H.ρ.nbr e q) := by
    rw [hdg]
    obtain ⟨ed', h1, h2⟩ := hadjQ.2
    exact ⟨ed', h2, h1⟩
  obtain ⟨j, hj, hjq⟩ := exists_nbr_of_faceAdj H dg _ hneQ hadjQ'
  rw [hg3'] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    have h := congrArg H.ρ.faceLen (hP0.symm.trans hjq)
    unfold nz at hp5 hq9
    omega
  obtain ⟨v, hv0, hvj, hvg⟩ := tri_nbr_common H dg hg3' 0 j (by norm_num) hj (Ne.symm hj0)
  rw [hP0] at hv0
  rw [hjq] at hvj
  rw [hdg] at hvg
  -- `v` lies on the two faces of the apex spoke
  have hsp2 : H.ρ.face (H.ρ.spoke e 2) = H.ρ.nbr e 2 := H.ρ.face_spoke e 2
  have hsp1 : H.ρ.face (H.ρ.spoke e 2).symm = H.ρ.nbr e 1 := H.ρ.face_spoke_succ_symm e H.cubic 1
  have hpq' : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by omega
  have hv12 : v ∈ H.ρ.faceVerts (H.ρ.nbr e 1) ∧ v ∈ H.ρ.faceVerts (H.ρ.nbr e 2) := by
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hv0, hvj⟩
    · exact ⟨hvj, hv0⟩
  have hl2 : H.ρ.faceLen (H.ρ.nbr e 2) ≤ 128 := by
    unfold nz at hp5 hq9
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hn : H.ρ.face (H.ρ.spoke e 2) ∉ H.exc ∨ H.ρ.face (H.ρ.spoke e 2).symm ∉ H.exc := by
    left
    rw [hsp2]
    exact H.normal_of_faceLen_le hl2
  have hA : v ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 2)) := by rw [hsp2]; exact hv12.2
  have hB : v ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke e 2).symm) := by rw [hsp1]; exact hv12.1
  rcases H.common_vertex_two_faces (H.ρ.spoke e 2) hn hA hB with h | h
  · exfalso
    rw [H.ρ.fst_spoke] at h
    rw [h] at hvg
    exact hgT (S12.tri_eq_of_common H g (H.ρ.face e) hg3 h3 _ hvg (H.ρ.fvert_mem_faceVerts_ex e 2))
  · refine ⟨g, hg3, ?_⟩
    rw [← h]
    exact hvg

/-! ### Type vertices read with `tv` -/

theorem tv_get (T : ClusterType) (m : Fin T.faces.length) (j : Fin (T.faces.get m).length) :
    tv T m.val j.val = some ((T.faces.get m).get j) := by
  unfold tv
  rw [L72.faces_getD T m.val m.isLt, Nat.mod_eq_of_lt j.isLt]
  exact List.getElem?_eq_getElem j.isLt

theorem fvert_tv_not_mem {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m mv : ℕ)
    (hm : m < c.T.faces.length) (hmv : mv < c.T.faces.length) (kv : ℕ)
    (hLv : 0 < (c.T.faces.getD mv []).length)
    (h : ∀ j < (c.T.faces.getD m []).length, tv c.T m j ≠ tv c.T mv kv) :
    H.ρ.fvert (c.dart ⟨mv, hmv⟩) kv ∉ H.ρ.faceVerts (H.ρ.face (c.dart ⟨m, hm⟩)) := by
  intro hx
  obtain ⟨j, hj, hje⟩ := (H.ρ.mem_faceVerts_iff_exists _ _).1 hx
  rw [L72.face_len_tv c m hm] at hj
  obtain ⟨v, hv⟩ := L72.tv_some c.T mv kv hLv
  obtain ⟨u, hu⟩ := L72.tv_some c.T m j (by omega)
  rw [L72.fvert_tv c m hm j u hu, L72.fvert_tv c mv hmv kv v hv] at hje
  have huv := c.inj hje
  exact h j hj (by rw [hu, hv, huv])

theorem fvert_tv_ne {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (m m' : ℕ)
    (hm : m < c.T.faces.length) (hm' : m' < c.T.faces.length) (k k' : ℕ)
    (hL : 0 < (c.T.faces.getD m []).length) (hL' : 0 < (c.T.faces.getD m' []).length)
    (h : tv c.T m k ≠ tv c.T m' k') :
    H.ρ.fvert (c.dart ⟨m, hm⟩) k ≠ H.ρ.fvert (c.dart ⟨m', hm'⟩) k' := by
  intro he
  obtain ⟨v, hv⟩ := L72.tv_some c.T m k hL
  obtain ⟨u, hu⟩ := L72.tv_some c.T m' k' hL'
  rw [L72.fvert_tv c m hm k v hv, L72.fvert_tv c m' hm' k' u hu] at he
  exact h (by rw [hv, hu, c.inj he])

theorem phiN_of_tv {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (x : V) (m k l : ℕ)
    (hm : m < c.T.faces.length) (h : (tv c.T m k).map Fin.val = some l) :
    phiN c x l = H.ρ.fvert (c.dart ⟨m, hm⟩) k := by
  cases htv : tv c.T m k with
  | none => rw [htv] at h; exact absurd h (by simp)
  | some v =>
    rw [htv] at h
    have hl : v.val = l := by simpa using h
    rw [L72.fvert_tv c m hm k v htv, ← hl, phiN_old]

/-! ### The cap lemma -/

/-- **Rule 5(b) is off at a 3-row if the cap at the far end of its apex spoke extends the cluster.** The row `k`
is the type face `mT` (positions `iT`, `iT + 1` carry the path vertices `k + 1`, `k`; the apex is at `iT + 2`).
The type face `mA` runs `la, lw, lu, (path k)` at `iA, iA+1, iA+2, iA+3`; the type face `mB` has `lw, lb` at
`iB, iB + 1`. `T'` is the type plus the cap `[lw, la, lb]` rotated by `r`. -/
theorem r5_off_cap (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (k : ℕ) (hk : k + 1 < c.T.path.length)
    (mT mA mB : ℕ) (hmT : mT < c.T.faces.length) (hmA : mA < c.T.faces.length)
    (hmB : mB < c.T.faces.length) (iT iA iB : ℕ)
    (hLT : (c.T.faces.getD mT []).length = 3) (hLA : 0 < (c.T.faces.getD mA []).length)
    (hLB : 0 < (c.T.faces.getD mB []).length)
    (hT1 : tv c.T mT iT = c.T.path[k + 1]?) (hT2 : tv c.T mT (iT + 1) = c.T.path[k]?)
    (hA1 : tv c.T mA (iA + 1 + 1) = tv c.T mT (iT + 1 + 1))
    (hA2 : tv c.T mA (iA + 1 + 1 + 1) = tv c.T mT (iT + 1))
    (hBw : tv c.T mB iB = tv c.T mA (iA + 1))
    (hBa : ∀ j < (c.T.faces.getD mB []).length, tv c.T mB j ≠ tv c.T mA iA)
    (hAb : ∀ j < (c.T.faces.getD mA []).length, tv c.T mA j ≠ tv c.T mB (iB + 1))
    (hwb : tv c.T mA (iA + 1) ≠ tv c.T mB (iB + 1)) (hab : tv c.T mA iA ≠ tv c.T mB (iB + 1))
    (hA3 : (c.T.faces.getD mA []).length ≠ 3) (hB3 : (c.T.faces.getD mB []).length ≠ 3)
    (hnot : ∀ m < c.T.faces.length, (c.T.faces.getD m []).length = 3 →
      ∀ j < 3, tv c.T m j ≠ tv c.T mA (iA + 1))
    (T' : ClusterType) (hmem : T' ∈ orientedTypes) (hn : T'.n = c.T.n)
    (hpl : T'.path.length = c.T.path.length)
    (hpath : ∀ i < c.T.path.length, pathLab T' i = pathLab c.T i)
    (hfl : T'.faces.length = c.T.faces.length + 1)
    (hflen : ∀ m < c.T.faces.length, faceLenOf T' m = faceLenOf c.T m)
    (hlab : ∀ m < c.T.faces.length, ∀ i < faceLenOf c.T m, labOf T' m i = labOf c.T m i)
    (r : ℕ) (hr : r < 3) (hnewlen : faceLenOf T' c.T.faces.length = 3)
    (hnew : ∀ i < 3, (if (i + r) % 3 = 0 then tv c.T mA (iA + 1) else if (i + r) % 3 = 1 then tv c.T mA iA
      else tv c.T mB (iB + 1)).map Fin.val = some (labOf T' c.T.faces.length i)) :
    ¬ R5bcond H (H.ρ.fdart c.d₀ k).symm := by
  intro hR
  have hLT0 : 0 < (c.T.faces.getD mT []).length := by omega
  -- the row dart
  have hrow : H.ρ.fdart (c.dart ⟨mT, hmT⟩) iT = (H.ρ.fdart c.d₀ k).symm :=
    L72.path_dart_symm c mT hmT iT k hk hT1 hT2
  have h3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ k).symm) = 3 := by
    rw [← hrow, H.ρ.face_fdart, L72.face_len_tv c mT hmT, hLT]
  have h0 : 11 ≤ nz H (H.ρ.fdart c.d₀ k).symm 0 := by
    rw [nz_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
    exact h11
  obtain ⟨g, hg3, hgw⟩ := r5_far H _ h3 h0 hR
  -- the apex spoke is the reverse of the dart of `A` from `lw` to `lu`
  have hA2' : H.ρ.fdart (c.dart ⟨mA, hmA⟩) (iA + 1 + 1) = (H.ρ.fdart (c.dart ⟨mT, hmT⟩) (iT + 1)).symm :=
    L72.tdart_symm c mA mT hmA hmT (iA + 1 + 1) (iT + 1) hLA hA1 hA2
  have hsp : H.ρ.spoke (H.ρ.fdart c.d₀ k).symm 2 = (H.ρ.fdart (c.dart ⟨mA, hmA⟩) (iA + 1)).symm := by
    apply L72.rot_inj H
    have e1 : H.ρ.rot (H.ρ.spoke (H.ρ.fdart c.d₀ k).symm 2) =
        (H.ρ.fdart (H.ρ.fdart c.d₀ k).symm 1).symm := S12.rot_rot_fdart_succ H _ 1
    have e2 : H.ρ.rot (H.ρ.fdart (c.dart ⟨mA, hmA⟩) (iA + 1)).symm =
        H.ρ.fdart (c.dart ⟨mA, hmA⟩) (iA + 1 + 1) := by
      rw [← H.ρ.facePerm_apply, ← H.ρ.fdart_succ]
    rw [e1, e2, hA2', ← hrow, HK.S5.fdart_fdart' H]
  have hw : (H.ρ.spoke (H.ρ.fdart c.d₀ k).symm 2).snd = H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) := by
    rw [hsp]
    rfl
  rw [hw] at hgw
  -- the faces at `lw`
  have hvA : H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) ∈ H.ρ.faceVerts (H.ρ.face (c.dart ⟨mA, hmA⟩)) :=
    H.ρ.fvert_mem_faceVerts_ex _ _
  have hBw' : H.ρ.fvert (c.dart ⟨mB, hmB⟩) iB = H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) := by
    obtain ⟨v, hv⟩ := L72.tv_some c.T mA (iA + 1) hLA
    rw [L72.fvert_tv c mA hmA (iA + 1) v hv, L72.fvert_tv c mB hmB iB v (hBw.trans hv)]
  have hvB : H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) ∈ H.ρ.faceVerts (H.ρ.face (c.dart ⟨mB, hmB⟩)) := by
    rw [← hBw']
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hbA := fvert_tv_not_mem c mA mB hmA hmB (iB + 1) hLB hAb
  have haB := fvert_tv_not_mem c mB mA hmB hmA iA hLA hBa
  have hAB : H.ρ.face (c.dart ⟨mA, hmA⟩) ≠ H.ρ.face (c.dart ⟨mB, hmB⟩) := by
    intro h
    apply hbA
    rw [h]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hlenA : H.ρ.faceLen (H.ρ.face (c.dart ⟨mA, hmA⟩)) ≠ 3 := by rw [L72.face_len_tv c mA hmA]; exact hA3
  have hlenB : H.ρ.faceLen (H.ρ.face (c.dart ⟨mB, hmB⟩)) ≠ 3 := by rw [L72.face_len_tv c mB hmB]; exact hB3
  have hgA : g ≠ H.ρ.face (c.dart ⟨mA, hmA⟩) := fun h => hlenA (h ▸ hg3)
  have hgB : g ≠ H.ρ.face (c.dart ⟨mB, hmB⟩) := fun h => hlenB (h ▸ hg3)
  -- the dart `Z` of the cap from `lw` to `la`
  have hZ0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm 0 = H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) :=
    H.ρ.fvert_symm_zero _ iA
  have hZ1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm 1 = H.ρ.fvert (c.dart ⟨mA, hmA⟩) iA :=
    H.ρ.fvert_symm_one _ iA
  have hZw : H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm) := by
    rw [← hZ0]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hZa : H.ρ.fvert (c.dart ⟨mA, hmA⟩) iA ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm) := by
    rw [← hZ1]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hZA : H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm ≠ H.ρ.face (c.dart ⟨mA, hmA⟩) := by
    intro h
    exact H.face_ne_face_symm (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA) (by rw [H.ρ.face_fdart, h])
  have hZB : H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm ≠ H.ρ.face (c.dart ⟨mB, hmB⟩) := by
    intro h
    exact haB (h ▸ hZa)
  have hgZ : g = H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm :=
    H.eq_of_faces_at_vertex hvA hvB hAB hgw hZw hgA hgB hZA hZB
  have hZ3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm) = 3 := by rw [← hgZ]; exact hg3
  -- the dart `Y` from `lb` to `lw` lies on the cap
  have hY0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB).symm 0 = H.ρ.fvert (c.dart ⟨mB, hmB⟩) (iB + 1) :=
    H.ρ.fvert_symm_zero _ iB
  have hY1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB).symm 1 = H.ρ.fvert (c.dart ⟨mB, hmB⟩) iB :=
    H.ρ.fvert_symm_one _ iB
  have hYw : H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB).symm) := by
    rw [← hBw', ← hY1]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hYb : H.ρ.fvert (c.dart ⟨mB, hmB⟩) (iB + 1) ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB).symm) := by
    rw [← hY0]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hYB : H.ρ.face (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB).symm ≠ H.ρ.face (c.dart ⟨mB, hmB⟩) := by
    intro h
    exact H.face_ne_face_symm (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB) (by rw [H.ρ.face_fdart, h])
  have hYA : H.ρ.face (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB).symm ≠ H.ρ.face (c.dart ⟨mA, hmA⟩) := by
    intro h
    exact hbA (h ▸ hYb)
  have hYZ : H.ρ.face (H.ρ.fdart (c.dart ⟨mB, hmB⟩) iB).symm =
      H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm :=
    H.eq_of_faces_at_vertex hvA hvB hAB hYw hZw hYA hYB hZA hZB
  have hZb : H.ρ.fvert (c.dart ⟨mB, hmB⟩) (iB + 1) ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm) := by
    rw [← hYZ]
    exact hYb
  -- the third vertex of the cap is `lb`
  have hZ2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm 2 = H.ρ.fvert (c.dart ⟨mB, hmB⟩) (iB + 1) := by
    obtain ⟨i, hi, hie⟩ := (H.ρ.mem_faceVerts_iff_exists _ _).1 hZb
    rw [hZ3] at hi
    interval_cases i
    · exfalso
      rw [hZ0] at hie
      exact fvert_tv_ne c mA mB hmA hmB (iA + 1) (iB + 1) hLA hLB hwb hie
    · exfalso
      rw [hZ1] at hie
      exact fvert_tv_ne c mA mB hmA hmB iA (iB + 1) hLA hLB hab hie
    · exact hie
  -- the cap is not a face of `c`
  have hcapnew : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm r) ∉ c.faceSet := by
    rw [H.ρ.face_fdart, Cluster.mem_faceSet_iff]
    rintro ⟨m', hm'⟩
    have hw' : H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) ∈ H.ρ.faceVerts (H.ρ.face (c.dart m')) := by
      rw [hm']
      exact hZw
    obtain ⟨t, ht, htw⟩ := S1315.mem_face_dart c m' hw'
    have hl3 : (c.T.faces.get m').length = 3 := by
      rw [← c.dart_len m', hm', hZ3]
    obtain ⟨jt, hjt⟩ := List.mem_iff_get.1 ht
    have htv : tv c.T m'.val jt.val = some t := by
      rw [tv_get c.T m' jt, hjt]
    obtain ⟨v, hv⟩ := L72.tv_some c.T mA (iA + 1) hLA
    rw [L72.fvert_tv c mA hmA (iA + 1) v hv] at htw
    have htv' : t = v := c.inj htw
    have hlen3 : (c.T.faces.getD m'.val []).length = 3 := by
      rw [L72.faces_getD c.T m'.val m'.isLt]
      exact hl3
    exact hnot m'.val m'.isLt hlen3 jt.val (by rw [← hl3]; exact jt.isLt) (by rw [htv, hv, htv'])
  -- the vertices of the cap dart
  have hZv : ∀ s < 3, H.ρ.fvert (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm s =
      (if s = 0 then H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1) else if s = 1 then H.ρ.fvert (c.dart ⟨mA, hmA⟩) iA
        else H.ρ.fvert (c.dart ⟨mB, hmB⟩) (iB + 1)) := by
    intro s hs
    interval_cases s
    · rw [if_pos rfl]; exact hZ0
    · rw [if_neg (by norm_num), if_pos rfl]; exact hZ1
    · rw [if_neg (by norm_num), if_neg (by norm_num)]; exact hZ2
  have hmod : ∀ s < 6, H.ρ.fvert (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm s =
      H.ρ.fvert (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm (s % 3) := by
    intro s hs
    by_cases h3s : s < 3
    · rw [Nat.mod_eq_of_lt h3s]
    · have h1 : s = (s - 3) + 3 := by omega
      rw [h1, H.ρ.fvert_add_len _ 3 hZ3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine piF_append_false H c hc T' hmem (by omega) (by omega) hpl hpath hfl hflen hlab
    (H.ρ.fvert (c.dart ⟨mA, hmA⟩) (iA + 1)) (fun h => absurd h (by omega))
    (H.ρ.fdart (H.ρ.fdart (c.dart ⟨mA, hmA⟩) iA).symm r) ?_ ?_ ?_ hcapnew
  · rw [H.ρ.face_fdart]
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hZ3] at h'
    omega
  · rw [H.ρ.face_fdart, hZ3, hnewlen]
  · intro i hi
    rw [hnewlen] at hi
    have hv := hnew i hi
    rw [H.ρ.fvert_fdart, hmod (i + r) (by omega), hZv _ (Nat.mod_lt _ (by norm_num))]
    split_ifs at hv ⊢ with h1 h2
    · exact (phiN_of_tv c _ mA (iA + 1) _ hmA hv).symm
    · exact (phiN_of_tv c _ mA iA _ hmA hv).symm
    · exact (phiN_of_tv c _ mB (iB + 1) _ hmB hv).symm

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.r5_far
#print axioms Erdos64.Planar.Top.T54M.r5_off_cap
