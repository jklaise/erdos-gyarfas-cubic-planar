/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 7 (agent R3P, 2026-12-10):
the model faces (layout of every face, positions, distinctness, not `f`, not exceptional).
-/
module

public import Erdos64.Planar.L9.LmBuildGap

/-!
# Builder soundness, part 7: the model faces

* `lmOK_parts`: the side conditions as propositions.
* `mem_descs`: the model faces are the faces of the window slots and the modelled gap faces of `W`.
* `fd_layout`: every model face has the length of its cycle and reads `psiL` of its labels.
* `fd_pos`: a model face with an f-position `q` is the face across the f-edge `q`; `fd_top`: a model face without an
  f-position (a top) is no face across an f-edge (C4.5, from the context).
* `fd_dist`: different model faces are different faces of G; `fd_ne_f`: no model face is `f`;
  `fd_not_exc`: no model face is exceptional.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.R10F.Arr17K (Arr startOf chainOf getW build gapClass)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem lmOK_parts {a : Arr} {W : List ℕ} (h : lmOK a W = true) :
    (∀ p ∈ W, p < 17) ∧ (∀ s < a.cls.length, slotOK a s = true) ∧ topsOK a W = true ∧
      nodupB (descs a W) = true ∧ posDistinct a (descs a W) = true ∧
      (∀ d ∈ descs a W, (fdCyc a d).length < 129) ∧
      (∀ p ∈ W, gapIn a p = true → gapKnown (getW a.word p) = true) ∧
      (∀ p < 17, (isGapPos a p = true ∧ (gapKnown (getW a.word p) = true ∨ getW a.word p = 0)) ∨
        ∃ s < a.cls.length, ∃ k < slotL a s, (startOf a s + k) % 17 = p ∧ k < (slotT a s).rows.length ∧
          getW a.word p = ((facesN (slotT a s)).getD ((slotT a s).rows.getD k 0) []).length) := by
  unfold lmOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.mem_filter,
    and_imp] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h3, h4, h5, h6, h7, h8, ?_⟩
  intro p hp
  have := h9 p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at this
  rcases this with h | ⟨s, hs, k, hk, ⟨⟨hkp, hkr⟩, hw⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, hs, k, hk, hkp, hkr, hw⟩

theorem mem_insKey (key : ℕ → ℕ) (x : ℕ) : ∀ (l : List ℕ) (z : ℕ), z ∈ insKey key x l ↔ z = x ∨ z ∈ l
  | [], z => by simp [insKey]
  | y :: ys, z => by
    unfold insKey
    split_ifs
    · simp
    · rw [List.mem_cons, mem_insKey key x ys z, List.mem_cons]
      tauto

theorem mem_sortKey (key : ℕ → ℕ) : ∀ (l : List ℕ) (z : ℕ), z ∈ sortKey key l ↔ z ∈ l
  | [], z => by simp [sortKey]
  | x :: xs, z => by
    unfold sortKey
    rw [mem_insKey, mem_sortKey key xs z, List.mem_cons]

theorem mem_cinOf {a : Arr} {W : List ℕ} {s : ℕ} (h : s ∈ cinOf a W) : s < a.cls.length := by
  unfold cinOf at h
  rw [mem_sortKey] at h
  exact List.mem_range.1 (List.mem_filter.1 h).1

theorem mem_descs {a : Arr} {W : List ℕ} {d : FD} (h : d ∈ descs a W) :
    (∃ s m, s ∈ cinOf a W ∧ m < (slotT a s).faces.length ∧ d = FD.cl s m) ∨
      (∃ p, p ∈ W ∧ gapIn a p = true ∧ d = FD.gp p) := by
  unfold descs at h
  rcases List.mem_append.1 h with h1 | h1
  · obtain ⟨s, hs, hd⟩ := List.mem_flatMap.1 h1
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
    exact Or.inl ⟨s, m, hs, List.mem_range.1 hm, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
    exact Or.inr ⟨p, (List.mem_filter.1 hp).1, (List.mem_filter.1 hp).2, rfl⟩

theorem facesN_lt {T : ClusterType} {m v : ℕ} (h : v ∈ (facesN T).getD m []) : v < T.n := by
  unfold facesN at h
  rw [List.getD_eq_getElem?_getD] at h
  rcases hm : (T.faces.map (·.map Fin.val))[m]? with _ | F
  · rw [hm] at h
    simp at h
  · rw [hm, Option.getD_some] at h
    rw [List.getElem?_map] at hm
    obtain ⟨F', -, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact x.isLt

theorem phiN_inj {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {v w : ℕ} (hv : v < c.T.n) (hw : w < c.T.n)
    (h : phiN c v = phiN c w) : v = w := by
  unfold phiN at h
  rw [dif_pos hv, dif_pos hw] at h
  have := c.inj h
  simpa using this

theorem eq_of_mem_of_length_le_one {α : Type} {l : List α} (hl : l.length ≤ 1) {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) : x = y := by
  rcases l with _ | ⟨z, _ | ⟨w, t⟩⟩
  · simp at hx
  · simp at hx hy
    rw [hx, hy]
  · simp at hl

namespace RCtx

variable {H : HK.HKData G} {D : G.Dart} {a : Arr}

/-- **The layout of every model face.** -/
theorem fd_layout (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {d : FD} (hd : d ∈ descs a W) :
    H.ρ.faceLen (H.ρ.face (X.dfOf d)) = (fdCyc a d).length ∧
      ∀ k < (fdCyc a d).length, H.ρ.fvert (X.dfOf d) k = X.psiL ((fdCyc a d).getD k default) := by
  obtain ⟨hW, hslot, -, -, -, -, hkn, -⟩ := lmOK_parts hok
  rcases mem_descs hd with ⟨s, m, hs, hm, rfl⟩ | ⟨p, hp, hg, rfl⟩
  · have hsl := mem_cinOf hs
    have hm' : m < (X.c s).T.faces.length := by rw [X.hT s hsl]; exact hm
    show H.ρ.faceLen (H.ρ.face (cdart (X.c s) m)) = (((facesN (slotT a s)).getD m []).map (labOf a s)).length ∧
      ∀ k < (((facesN (slotT a s)).getD m []).map (labOf a s)).length, H.ρ.fvert (cdart (X.c s) m) k =
        X.psiL ((((facesN (slotT a s)).getD m []).map (labOf a s)).getD k default)
    rw [List.length_map]
    refine ⟨by rw [cdart_len (X.c s) hm', X.hT s hsl], ?_⟩
    intro k hk
    have hk' : k < ((facesN (X.c s).T).getD m []).length := by rw [X.hT s hsl]; exact hk
    have hkl : k < (((facesN (slotT a s)).getD m []).map (labOf a s)).length := by simpa using hk
    rw [cdart_fvert (X.c s) hm' hk', getD_eq_getElem' _ _ hkl, List.getElem_map, X.psiL_labOf hsl]
    congr 1
    rw [X.hT s hsl, getD_eq_getElem' _ _ hk]
  · have hp17 := hW p hp
    have hg' := hg
    unfold gapIn at hg'
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isSome_iff_exists] at hg'
    obtain ⟨⟨hgp, -⟩, cyc, hcyc⟩ := hg'
    have hL := X.gap_layout hp17 hslot hcyc hgp (hkn p hp hg)
    show H.ρ.faceLen (H.ρ.face (H.ρ.fdart D p).symm) = ((gapCyc a p).getD []).length ∧
      ∀ k < ((gapCyc a p).getD []).length, H.ρ.fvert (H.ρ.fdart D p).symm k =
        X.psiL (((gapCyc a p).getD []).getD k default)
    rw [hcyc, Option.getD_some]
    exact hL

/-- A model face with an f-position `q` is the face across the f-edge `q`. -/
theorem fd_pos (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {d : FD} (hd : d ∈ descs a W) {q : ℕ}
    (hq : fdPos a d = some q) : H.ρ.face (X.dfOf d) = H.ρ.nbr D q ∧ q < 17 := by
  obtain ⟨hW, hslot, -⟩ := lmOK_parts hok
  rcases mem_descs hd with ⟨s, m, hs, hm, rfl⟩ | ⟨p, hp, hg, rfl⟩
  · have hsl := mem_cinOf hs
    simp only [fdPos, Option.map_eq_some_iff] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    obtain ⟨hk', hkm⟩ := posIn_spec hk
    obtain ⟨-, hrow⟩ := X.row_face_slot hsl (hslot s hsl) hk'
    rw [getD_eq_getElem' _ _ hk', hkm] at hrow
    refine ⟨?_, Nat.mod_lt _ (by norm_num)⟩
    show H.ρ.face (cdart (X.c s) m) = _
    rw [hrow]
    exact X.nbr_mod (by rw [Nat.mod_mod])
  · simp only [fdPos, Option.some.injEq] at hq
    subst hq
    exact ⟨rfl, hW p hp⟩

/-- A model face without an f-position is a top: no face across an f-edge. -/
theorem fd_top (X : RCtx H D a) {W : List ℕ} {d : FD} (hd : d ∈ descs a W) (hq : fdPos a d = none) (j : ℕ) :
    H.ρ.face (X.dfOf d) ≠ H.ρ.nbr D j := by
  rcases mem_descs hd with ⟨s, m, hs, hm, rfl⟩ | ⟨p, -, -, rfl⟩
  · have hsl := mem_cinOf hs
    simp only [fdPos, Option.map_eq_none_iff] at hq
    have hnot := posIn_none hq
    have hm' : m < (X.c s).T.faces.length := by rw [X.hT s hsl]; exact hm
    exact X.htop s hsl m hm' (by rw [X.hT s hsl]; exact hnot) j
  · simp [fdPos] at hq

theorem nbr_ne_nbr (X : RCtx H D a) {q q' : ℕ} (hq : q < 17) (hq' : q' < 17) (hne : q ≠ q') :
    H.ρ.nbr D q ≠ H.ρ.nbr D q' :=
  face_ne_of_fpos H D X.hK (HK.S3.nbr_ne_face H D q) (Or.inr X.not_exc) hq hq' hne
    (fvert_mem_nbr H D q) (fvert_succ_mem_nbr H D q) (fvert_mem_nbr H D q') (fvert_succ_mem_nbr H D q')

/-- **Different model faces are different faces of G.** -/
theorem fd_dist (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {d d' : FD} (hd : d ∈ descs a W)
    (hd' : d' ∈ descs a W) (hne : d ≠ d') : H.ρ.face (X.dfOf d) ≠ H.ρ.face (X.dfOf d') := by
  obtain ⟨-, hslot, htops, -, hpos, -⟩ := lmOK_parts hok
  unfold posDistinct at hpos
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hpos
  rcases hq : fdPos a d with _ | q <;> rcases hq' : fdPos a d' with _ | q'
  · -- two tops: the same slot, different faces with different vertex sets
    rcases mem_descs hd with ⟨s, m, hs, hm, rfl⟩ | ⟨p, -, -, rfl⟩
    swap
    · simp [fdPos] at hq
    rcases mem_descs hd' with ⟨s', m', hs', hm', rfl⟩ | ⟨p, -, -, rfl⟩
    swap
    · simp [fdPos] at hq'
    have hsl := mem_cinOf hs
    simp only [fdPos, Option.map_eq_none_iff] at hq hq'
    have hr := posIn_none hq
    have hr' := posIn_none hq'
    unfold topsOK at htops
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, List.any_eq_true,
      List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, and_imp] at htops
    obtain ⟨hlen1, hall⟩ := htops
    have hss : s = s' := eq_of_mem_of_length_le_one hlen1
      (List.mem_filter.2 ⟨hs, by simpa using ⟨m, hm, hr⟩⟩) (List.mem_filter.2 ⟨hs', by simpa using ⟨m', hm', hr'⟩⟩)
    subst hss
    have hmm : m ≠ m' := fun h => hne (by rw [h])
    have hdiff := hall s hs (⟨m, hm, by simpa using hr⟩) m hm m' hm'
    rcases hdiff with ((hmm' | hrm) | hrm') | hfd
    · exact absurd hmm' hmm
    · exact absurd hrm hr
    · exact absurd hrm' hr'
    · intro heq
      unfold faceSetsDiffer at hfd
      simp only [List.any_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hfd
      obtain ⟨v, hv, hvn⟩ := hfd
      have hm1 : m < (X.c s).T.faces.length := by rw [X.hT s hsl]; exact hm
      have hm2 : m' < (X.c s).T.faces.length := by rw [X.hT s hsl]; exact hm'
      -- the image of `v` lies on the face of `m'`, hence on the face of `m`
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
      have hk' : k < ((facesN (X.c s).T).getD m' []).length := by rw [X.hT s hsl]; exact hk
      have hmemv : phiN (X.c s) v ∈ H.ρ.faceVerts (H.ρ.face (cdart (X.c s) m')) := by
        have := H.ρ.fvert_mem_faceVerts_ex (cdart (X.c s) m') k
        rw [cdart_fvert (X.c s) hm2 hk'] at this
        rwa [X.hT s hsl, getD_eq_getElem' _ _ hk, hkv] at this
      have heq' : H.ρ.face (cdart (X.c s) m) = H.ρ.face (cdart (X.c s) m') := heq
      rw [← heq'] at hmemv
      obtain ⟨w, hw, hvw⟩ := cdart_mem_verts (X.c s) hm1 hmemv
      have hv' : v ∈ (facesN (X.c s).T).getD m' [] := by rw [X.hT s hsl]; exact hv
      have := phiN_inj (X.c s) (facesN_lt hv') (facesN_lt hw) hvw
      subst this
      rw [X.hT s hsl] at hw
      exact hvn hw
  · exact fun h => X.fd_top hd hq q' (h.trans (X.fd_pos hok hd' hq').1)
  · exact fun h => X.fd_top hd' hq' q (h.symm.trans (X.fd_pos hok hd hq).1)
  · have hqq : q ≠ q' := by
      have := hpos d hd d' hd'
      rw [hq, hq'] at this
      simp only [bne_iff_ne, ne_eq] at this
      rcases this with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨h1, hq17⟩ := X.fd_pos hok hd hq
    obtain ⟨h2, hq17'⟩ := X.fd_pos hok hd' hq'
    rw [h1, h2]
    exact X.nbr_ne_nbr hq17 hq17' hqq

/-- No model face is `f`. -/
theorem fd_ne_f (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {d : FD} (hd : d ∈ descs a W) :
    H.ρ.face (X.dfOf d) ≠ H.ρ.face D := by
  rcases hq : fdPos a d with _ | q
  · rcases mem_descs hd with ⟨s, m, hs, hm, rfl⟩ | ⟨p, -, -, rfl⟩
    · have hsl := mem_cinOf hs
      have hm' : m < (X.c s).T.faces.length := by rw [X.hT s hsl]; exact hm
      rw [X.hf]
      exact cdart_face_ne (X.c s) hm'
    · simp [fdPos] at hq
  · rw [(X.fd_pos hok hd hq).1]
    exact HK.S3.nbr_ne_face H D q

/-- No model face is exceptional. -/
theorem fd_not_exc (X : RCtx H D a) {W : List ℕ} (hok : lmOK a W = true) {d : FD} (hd : d ∈ descs a W) :
    H.ρ.face (X.dfOf d) ∉ H.exc := fun h => by
  have h1 := H.exc_len _ h
  rw [(X.fd_layout hok hd).1] at h1
  have h2 := (lmOK_parts hok).2.2.2.2.2.1 d hd
  omega

end RCtx

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.RCtx.fd_layout
#print axioms Erdos64.Planar.L9.RCtx.fd_pos
#print axioms Erdos64.Planar.L9.RCtx.fd_dist
#print axioms Erdos64.Planar.L9.RCtx.fd_ne_f
#print axioms Erdos64.Planar.L9.RCtx.fd_not_exc
