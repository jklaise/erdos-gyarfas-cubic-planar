/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 8 (agent R3P, 2026-12-10):
the CNA rules (K3, K3t, the pair rule, same slot) are sound.
-/
module

public import Erdos64.Planar.L9.LmBuildFaces

/-!
# Builder soundness, part 8: CNA

`cna_sound`: two different model faces with a CNA rule are not adjacent in G.
* K3 (`k3_sound`): a 3-face across the f-edge `q` is adjacent only to `f`, itself and the faces across `q ± 1`
  (`tri_nbr`); a top is none of these (C4.5), a face at another position is none of them.
* K3t (`k3t_sound`, `k3t_edge_face`): every edge of a qualifying 3-face top lies on another type face of the slot or
  on a forced arc, so the face across it is that type face or the end flank (`gap_arcL`, `gap_arcR`).
* The pair rule (`pair_sound`): `not_faceAdj_of_sum`.
* Same slot without common label (`same_sound`): the faces have no common vertex (the cluster map is injective).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr startOf chainOf getW build gapClass)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A face adjacent to the face of `d0` is that face or the face across one of its edges. -/
theorem adj_cases (H : HK.HKData G) (d0 : G.Dart) {Y : H.ρ.Face} (h : H.FaceAdj (H.ρ.face d0) Y) :
    ∃ k < H.ρ.faceLen (H.ρ.face d0), Y = H.ρ.face d0 ∨ Y = H.ρ.face (H.ρ.fdart d0 k).symm := by
  obtain ⟨e, he1, he2⟩ := h
  obtain ⟨k, hk, hke⟩ := (H.ρ.mem_faceEdges_iff_exists d0 e).1 he1
  rw [← hke] at he2
  refine ⟨k, hk, ?_⟩
  rcases face_of_edge H _ he2 with h | h
  · left
    rw [h, H.ρ.face_fdart]
  · right
    exact h

theorem cl_mem_descs {a : Arr} {W : List ℕ} {s m : ℕ} (hs : s ∈ cinOf a W) (hm : m < (slotT a s).faces.length) :
    FD.cl s m ∈ descs a W := by
  unfold descs
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩⟩)

theorem k3tData_spec {T : ClusterType} {m : ℕ} {es : List ℕ} (h : k3tData T m = some es) :
    ((facesN T).getD m []).length = 3 ∧ ∀ k < 3, ∃ e ∈ es,
      k3tEdge T m (((facesN T).getD m []).getD k 0) (((facesN T).getD m []).getD ((k + 1) % 3) 0) = some e := by
  simp only [k3tData] at h
  generalize (facesN T).getD m [] = F at h ⊢
  by_cases hc : (F.length == 3 && !T.rows.contains m) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨hc.1, ?_⟩
    rcases h0 : k3tEdge T m (F.getD 0 0) (F.getD 1 0) with _ | e0 <;>
    rcases h1 : k3tEdge T m (F.getD 1 0) (F.getD 2 0) with _ | e1 <;>
    rcases h2 : k3tEdge T m (F.getD 2 0) (F.getD 0 0) with _ | e2 <;>
    rw [h0, h1, h2] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact ⟨e0, by simp, h0⟩
    · exact ⟨e1, by simp, h1⟩
    · exact ⟨e2, by simp, h2⟩
  · rw [if_neg hc] at h
    cases h

namespace RCtx

variable {H : HK.HKData G} {D : G.Dart} {a : Arr}

/-- A model face equal to the face across the f-edge `j` has the f-position `j % 17`. -/
theorem pos_of_nbr (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {y : FD} (hy : y ∈ descs a W) {j : ℕ}
    (h : H.ρ.face (X.dfOf y) = H.ρ.nbr D j) : fdPos a y = some (j % 17) := by
  rcases hq : fdPos a y with _ | q
  · exact absurd h (X.fd_top hy hq j)
  · obtain ⟨hy', hq17⟩ := X.fd_pos hok hy hq
    by_contra hne
    have hne' : q ≠ j % 17 := fun h' => hne (by rw [h'])
    apply X.nbr_ne_nbr hq17 (Nat.mod_lt _ (by norm_num)) hne'
    rw [← hy', h]
    exact X.nbr_mod (by rw [Nat.mod_mod])

/-- **K3.** -/
theorem k3_sound (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {x y : FD} (hx : x ∈ descs a W)
    (hy : y ∈ descs a W) (hne : x ≠ y) (hr : k3Rule a x y = true) :
    ¬ H.FaceAdj (H.ρ.face (X.dfOf x)) (H.ρ.face (X.dfOf y)) := by
  unfold k3Rule at hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨h3, hpos⟩ := hr
  rcases hq : fdPos a x with _ | q
  · rw [hq] at hpos
    simp at hpos
  obtain ⟨hX, hq17⟩ := X.fd_pos hok hx hq
  have hlen : H.ρ.faceLen (H.ρ.nbr D q) = 3 := by rw [← hX, (X.fd_layout hok hx).1, h3]
  intro hadj
  rw [hX] at hadj
  have hK := X.hK
  rcases tri_nbr H D q hlen hadj with h | h | h | h
  · exact X.fd_ne_f hok hy h
  · exact X.fd_dist hok hx hy hne (hX.trans h.symm)
  · have hp := X.pos_of_nbr hok hy h
    rw [hq, hp] at hpos
    simp at hpos <;> omega
  · rw [hK] at h
    have hp := X.pos_of_nbr hok hy h
    rw [hq, hp] at hpos
    simp at hpos <;> omega

/-- The face across a K3t-classified edge `u → w` of the type face `m` of slot `s`. -/
theorem k3t_edge_face (X : RCtx H D a) (hslot : ∀ s < a.cls.length, slotOK a s = true) {s m u w e : ℕ}
    (hs : s < a.cls.length) (he : k3tEdge (slotT a s) m u w = some e) {dk : G.Dart}
    (h1 : dk.fst = phiN (X.c s) u) (h2 : dk.snd = phiN (X.c s) w) :
    (3 ≤ e ∧ e - 3 < (slotT a s).faces.length ∧ H.ρ.face dk.symm = H.ρ.face (cdart (X.c s) (e - 3))) ∨
      (e = 1 ∧ H.ρ.face dk.symm = H.ρ.nbr D ((startOf a s + 16) % 17)) ∨
      (e = 2 ∧ H.ρ.face dk.symm = H.ρ.nbr D ((startOf a s + slotL a s) % 17)) := by
  obtain ⟨-, hpl, -, hR, hL⟩ := slotOK_parts (hslot s hs)
  unfold k3tEdge at he
  rcases hf : (List.range (slotT a s).faces.length).find?
      (fun m' => m' != m && (findPair (slotT a s) m' w u).isSome) with _ | m'
  · rw [hf] at he
    simp only at he
    by_cases hA : (List.range ((arcL (slotT a s)).length - 1)).any
        (fun j => (arcL (slotT a s)).getD j 0 == u && (arcL (slotT a s)).getD (j + 1) 0 == w) = true
    · rw [if_pos hA] at he
      cases he
      right; left
      refine ⟨rfl, ?_⟩
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hA
      obtain ⟨j, hj, hju, hjw⟩ := hA
      have hL' : arcOKL (X.c s).T = true := by rw [X.hT s hs]; exact hL
      have hj' : j + 1 < (arcL (X.c s).T).length := by rw [X.hT s hs]; omega
      obtain ⟨d, hd1, hd2, hd3⟩ := gap_arcL (X.c s) hL' j hj'
      have ew : (arcL (X.c s).T).getD (j + 1) 0 = w := by rw [X.hT s hs]; exact hjw
      have eu : (arcL (X.c s).T).getD j 0 = u := by rw [X.hT s hs]; exact hju
      rw [ew] at hd1
      rw [eu] at hd2
      have hdd : d = dk.symm := dart_eq_of (hd1.trans h2.symm) (hd2.trans h1.symm)
      rw [← hdd, ← H.ρ.face_fdart d (j + 1), hd3, X.faceLen_slot s, X.fdart_slot hs]
      unfold RotationSystem.nbr
      rw [X.fdart_mod17 (i := startOf a s + (17 - 1)) (j := (startOf a s + 16) % 17) (by omega)]
    · rw [if_neg hA] at he
      by_cases hB : (List.range ((arcR (slotT a s)).length - 1)).any
          (fun j => (arcR (slotT a s)).getD (j + 1) 0 == u && (arcR (slotT a s)).getD j 0 == w) = true
      · rw [if_pos hB] at he
        cases he
        right; right
        refine ⟨rfl, ?_⟩
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hB
        obtain ⟨j, hj, hju, hjw⟩ := hB
        have hR' : arcOKR (X.c s).T = true := by rw [X.hT s hs]; exact hR
        have hj' : j + 1 < (arcR (X.c s).T).length := by rw [X.hT s hs]; omega
        obtain ⟨g1, g2⟩ := gap_arcR (X.c s) hR' j hj'
        have ew : (arcR (X.c s).T).getD j 0 = w := by rw [X.hT s hs]; exact hjw
        have eu : (arcR (X.c s).T).getD (j + 1) 0 = u := by rw [X.hT s hs]; exact hju
        rw [ew] at g1
        rw [eu] at g2
        have hdd : H.ρ.fdart (H.ρ.fdart (X.c s).d₀ ((X.c s).T.path.length - 1)).symm (j + 1) = dk.symm :=
          dart_eq_of (g1.trans h2.symm) (g2.trans h1.symm)
        rw [← hdd, H.ρ.face_fdart, X.fdart_slot hs, X.hT s hs, hpl]
        unfold RotationSystem.nbr
        rw [X.fdart_mod17 (i := startOf a s + (slotL a s + 1 - 1)) (j := (startOf a s + slotL a s) % 17)
          (by omega)]
      · rw [if_neg hB] at he
        cases he
  · rw [hf] at he
    simp only [Option.some.injEq] at he
    subst he
    left
    have hm'r := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hp
    obtain ⟨-, i, hi⟩ := hp
    refine ⟨by omega, by simpa using hm'r, ?_⟩
    have hpa := findPair_spec hi
    rw [← X.hT s hs] at hpa
    obtain ⟨hm'', hp1, hp2⟩ := pair_fvert (X.c s) hpa
    have hdd : H.ρ.fdart (cdart (X.c s) m') i = dk.symm := by
      unfold cdart
      rw [dif_pos hm'']
      exact dart_eq_of (hp1.trans h2.symm) ((H.ρ.snd_fdart _ i).trans (hp2.trans h1.symm))
    rw [show m' + 3 - 3 = m' by omega, ← hdd, H.ρ.face_fdart]

/-- **K3t.** -/
theorem k3t_sound (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {x y : FD} (hx : x ∈ descs a W)
    (hy : y ∈ descs a W) (hne : x ≠ y) (hr : k3tRule a x y = true) :
    ¬ H.FaceAdj (H.ρ.face (X.dfOf x)) (H.ρ.face (X.dfOf y)) := by
  obtain ⟨-, hslot, -⟩ := lmOK_parts hok
  rcases x with ⟨s, m⟩ | p
  swap
  · simp [k3tRule] at hr
  obtain ⟨hsc, hm⟩ : s ∈ cinOf a W ∧ m < (slotT a s).faces.length := by
    rcases mem_descs hx with ⟨s', m', hs', hm', he⟩ | ⟨p, -, -, he⟩
    · cases he
      exact ⟨hs', hm'⟩
    · cases he
  have hs := mem_cinOf hsc
  simp only [k3tRule] at hr
  rcases hk : k3tData (slotT a s) m with _ | es
  · rw [hk] at hr
    simp at hr
  rw [hk] at hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at hr
  obtain ⟨hF3, hedges⟩ := k3tData_spec hk
  intro hadj
  change H.FaceAdj (H.ρ.face (cdart (X.c s) m)) (H.ρ.face (X.dfOf y)) at hadj
  have hm' : m < (X.c s).T.faces.length := by rw [X.hT s hs]; exact hm
  have hlen3 : H.ρ.faceLen (H.ρ.face (cdart (X.c s) m)) = 3 := by rw [cdart_len _ hm', X.hT s hs, hF3]
  obtain ⟨k, hk3, hY⟩ := adj_cases H (cdart (X.c s) m) hadj
  rw [hlen3] at hk3
  rcases hY with hY | hY
  · exact X.fd_dist hok hx hy hne hY.symm
  obtain ⟨e, hes, he⟩ := hedges k hk3
  have hk' : k < ((facesN (X.c s).T).getD m []).length := by rw [X.hT s hs, hF3]; exact hk3
  have h1 : (H.ρ.fdart (cdart (X.c s) m) k).fst =
      phiN (X.c s) (((facesN (slotT a s)).getD m []).getD k 0) := by
    have := cdart_fvert (X.c s) hm' hk'
    rw [X.hT s hs] at this
    exact this
  have h2 : (H.ρ.fdart (cdart (X.c s) m) k).snd =
      phiN (X.c s) (((facesN (slotT a s)).getD m []).getD ((k + 1) % 3) 0) := by
    rw [H.ρ.snd_fdart]
    have hmod : H.ρ.fvert (cdart (X.c s) m) (k + 1) = H.ρ.fvert (cdart (X.c s) m) ((k + 1) % 3) := by
      rw [HK.S3.fvert_eq_iff_mod H (cdart (X.c s) m), hlen3, Nat.mod_mod]
    have hk1 : (k + 1) % 3 < ((facesN (X.c s).T).getD m []).length := by rw [X.hT s hs, hF3]; omega
    rw [hmod, cdart_fvert (X.c s) hm' hk1, X.hT s hs]
  rcases X.k3t_edge_face hslot hs he h1 h2 with ⟨he3, hem, hface⟩ | ⟨he1, hface⟩ | ⟨he2, hface⟩
  · have hmem := cl_mem_descs hsc hem
    by_cases hyeq : y = FD.cl s (e - 3)
    · apply hr e hes
      subst hyeq
      simp [he3]
    · exact X.fd_dist hok hy hmem hyeq (hY.trans hface)
  · have hp := X.pos_of_nbr hok hy (hY.trans hface)
    apply hr e hes
    simp [he1, hp]
  · have hp := X.pos_of_nbr hok hy (hY.trans hface)
    apply hr e hes
    simp [he2, hp]

/-- **The pair rule.** -/
theorem pair_sound (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {x y : FD} (hx : x ∈ descs a W)
    (hy : y ∈ descs a W) (hne : x ≠ y) (hr : pairRule a x y = true) :
    ¬ H.FaceAdj (H.ρ.face (X.dfOf x)) (H.ρ.face (X.dfOf y)) := by
  unfold pairRule inU7 at hr
  simp only [Bool.or_eq_true, beq_iff_eq] at hr
  have hlx := (X.fd_layout hok hx).1
  have hly := (X.fd_layout hok hy).1
  have hd := X.fd_dist hok hx hy hne
  rcases hr with ((((h | h) | h) | h) | h) | h
  · exact H.not_faceAdj_of_sum 2 (by norm_num) (by norm_num) _ _ hd (by rw [hlx, hly]; norm_num; omega)
  · exact H.not_faceAdj_of_sum 3 (by norm_num) (by norm_num) _ _ hd (by rw [hlx, hly]; norm_num; omega)
  · exact H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _ hd (by rw [hlx, hly]; norm_num; omega)
  · exact H.not_faceAdj_of_sum 5 (by norm_num) (by norm_num) _ _ hd (by rw [hlx, hly]; norm_num; omega)
  · exact H.not_faceAdj_of_sum 6 (by norm_num) (by norm_num) _ _ hd (by rw [hlx, hly]; norm_num; omega)
  · exact H.not_faceAdj_of_sum 7 (by norm_num) (by norm_num) _ _ hd (by rw [hlx, hly]; norm_num; omega)

/-- **Same slot without a common label.** -/
theorem same_sound (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {x y : FD} (hx : x ∈ descs a W)
    (hy : y ∈ descs a W) (hr : sameRule a x y = true) :
    ¬ H.FaceAdj (H.ρ.face (X.dfOf x)) (H.ρ.face (X.dfOf y)) := by
  rcases x with ⟨s, m⟩ | p
  swap
  · simp [sameRule] at hr
  rcases y with ⟨s', m'⟩ | p'
  swap
  · simp [sameRule] at hr
  unfold sameRule at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at hr
  obtain ⟨rfl, hno⟩ := hr
  obtain ⟨hsc, hm⟩ : s ∈ cinOf a W ∧ m < (slotT a s).faces.length := by
    rcases mem_descs hx with ⟨s1, m1, hs1, hm1, he⟩ | ⟨p, -, -, he⟩
    · cases he
      exact ⟨hs1, hm1⟩
    · cases he
  have hm2 : m' < (slotT a s).faces.length := by
    rcases mem_descs hy with ⟨s1, m1, -, hm1, he⟩ | ⟨p, -, -, he⟩
    · cases he
      exact hm1
    · cases he
  have hs := mem_cinOf hsc
  have hmc : m < (X.c s).T.faces.length := by rw [X.hT s hs]; exact hm
  have hmc2 : m' < (X.c s).T.faces.length := by rw [X.hT s hs]; exact hm2
  intro hadj
  change H.FaceAdj (H.ρ.face (cdart (X.c s) m)) (H.ρ.face (cdart (X.c s) m')) at hadj
  obtain ⟨e, he1, he2⟩ := hadj
  obtain ⟨k, hk, hke⟩ := (H.ρ.mem_faceEdges_iff_exists (cdart (X.c s) m) e).1 he1
  have hu1 : H.ρ.fvert (cdart (X.c s) m) k ∈ e := by
    rw [← hke, H.ρ.edge_fdart]
    exact Sym2.mem_mk_left _ _
  have hu2 := H.mem_faceVerts_of_mem_faceEdges he2 hu1
  rw [cdart_len _ hmc] at hk
  rw [cdart_fvert _ hmc hk] at hu2
  obtain ⟨w, hw, hvw⟩ := cdart_mem_verts (X.c s) hmc2 hu2
  have hv := getD_mem_of_lt hk
  have heq := phiN_inj (X.c s) (facesN_lt hv) (facesN_lt hw) hvw
  rw [heq] at hv
  rw [X.hT s hs] at hv hw
  apply hno (labOf a s w)
  · exact List.mem_map_of_mem hv
  · simp only [fdCyc]
    exact List.elem_eq_true_of_mem (List.mem_map_of_mem hw)

/-- **The CNA rules are sound.** -/
theorem cna_sound (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {x y : FD} (hx : x ∈ descs a W)
    (hy : y ∈ descs a W) (hne : x ≠ y) (hr : cnaRule a x y = true) :
    ¬ H.FaceAdj (H.ρ.face (X.dfOf x)) (H.ρ.face (X.dfOf y)) := by
  unfold cnaRule at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with ((((h | h) | h) | h) | h) | h
  · exact X.k3_sound hok hx hy hne h
  · exact fun hadj => X.k3_sound hok hy hx (Ne.symm hne) h (H.faceAdj_comm hadj)
  · exact X.k3t_sound hok hx hy hne h
  · exact fun hadj => X.k3t_sound hok hy hx (Ne.symm hne) h (H.faceAdj_comm hadj)
  · exact X.pair_sound hok hx hy hne h
  · exact X.same_sound hok hx hy h

end RCtx

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.RCtx.k3_sound
#print axioms Erdos64.Planar.L9.RCtx.k3t_sound
#print axioms Erdos64.Planar.L9.RCtx.pair_sound
#print axioms Erdos64.Planar.L9.RCtx.same_sound
#print axioms Erdos64.Planar.L9.RCtx.cna_sound
