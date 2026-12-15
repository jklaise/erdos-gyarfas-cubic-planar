/-
Erdős Problem 64 for cubic planar graphs: the tops are off `f` (agent R3P, 2026-12-10). The named input `TopsOff` of
`lmReal_of_realises` reduced to the tops of length other than 3 and 5 (`TopsOffBig`): the 3- and 5-tops follow from
C4.7 (`HK.S3.Tree.m2_core`); a big top follows from "no contact" of its cluster.
-/
module

public import Erdos64.Planar.L9.LmBuildMain
public import Erdos64.Planar.HK.S3.M2ChainCore

/-!
# Tops off `f`

* `top_ne_nbr`: a 3- or 5-top of a cluster (`|f| ≥ 4`) whose vertex set differs from every row face is no face across
  an f-edge (`m2_core` makes the f-dart a path dart, so the top would be the row face there).
* `topsSmallOK`, `topsSmallOK_all`: the check for every 3- or 5-top of the 72 oriented types.
* `TopsOffBig` (the reduced named input): the tops of length other than 3 and 5 are off `f`.
* `topsOff_of_big`: `TopsOff` from `TopsOffBig`.
* `bigTops_off_of_noContact`: a big top is off `f` if every vertex of its cluster on `f` is a path vertex (the form of
  `RP27`'s `noContact_of_off`) and the top has no path vertex. For key 26 (tops LT, RT of length 6) this is what is
  needed: no contact at `|f| = 17` for the clusters of key 26 in `Π_f`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3
open Erdos64.Planar.Top.Brg (keyOf keyOf_spec mirOf mirOf_spec)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex of face `m'` of the cluster that face `m` lacks keeps the two faces apart. -/
theorem cdart_face_ne_of_differ {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m m' : ℕ}
    (hm : m < c.T.faces.length) (hm' : m' < c.T.faces.length) (hd : faceSetsDiffer c.T m m' = true) :
    H.ρ.face (cdart c m) ≠ H.ρ.face (cdart c m') := by
  intro heq
  unfold faceSetsDiffer at hd
  simp only [List.any_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
  obtain ⟨v, hv, hvn⟩ := hd
  obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
  have hmemv : phiN c v ∈ H.ρ.faceVerts (H.ρ.face (cdart c m')) := by
    have h1 := H.ρ.fvert_mem_faceVerts_ex (cdart c m') k
    rw [cdart_fvert c hm' hk, getD_eq_getElem' _ _ hk, hkv] at h1
    exact h1
  rw [← heq] at hmemv
  obtain ⟨w, hw, hvw⟩ := cdart_mem_verts c hm hmemv
  have := phiN_inj c (facesN_lt hv) (facesN_lt hw) hvw
  subst this
  exact hvn hw

/-- **A 3- or 5-top is off `f`** (C4.7). -/
theorem top_ne_nbr {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    (hrow : rowOK c.T = true) {m : ℕ} (hm : m < c.T.faces.length)
    (h35 : ((facesN c.T).getD m []).length = 3 ∨ ((facesN c.T).getD m []).length = 5)
    (hdiff : ∀ k < c.T.rows.length, faceSetsDiffer c.T m (c.T.rows.getD k 0) = true)
    {D : G.Dart} (hD : H.ρ.face D = f) (j : ℕ) : H.ρ.face (cdart c m) ≠ H.ρ.nbr D j := by
  intro heq
  have hdf : H.ρ.face (H.ρ.fdart D j) = f := by rw [H.ρ.face_fdart, hD]
  have hg : H.ρ.face (H.ρ.fdart D j).symm ∈ c.faceSet := by
    show H.ρ.nbr D j ∈ c.faceSet
    rw [← heq]
    unfold cdart
    rw [dif_pos hm]
    exact (c.mem_faceSet_iff _).2 ⟨⟨m, hm⟩, rfl⟩
  have hlen : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D j).symm) = ((facesN c.T).getD m []).length := by
    show H.ρ.faceLen (H.ρ.nbr D j) = _
    rw [← heq, cdart_len c hm]
  obtain ⟨i, hi, hdi⟩ := HK.S3.Tree.m2_core c h4 hdf hg (by rw [hlen]; exact h35)
  have hrl : i < c.T.rows.length := by
    have h' := hrow
    unfold rowOK at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    have := h'.1
    omega
  obtain ⟨hmr, hrowf⟩ := row_face c hrow hrl
  have hsame : H.ρ.face (cdart c m) = H.ρ.face (cdart c (c.T.rows.getD i 0)) := by
    rw [hrowf, heq]
    unfold RotationSystem.nbr
    rw [hdi]
  exact cdart_face_ne_of_differ c hm hmr (hdiff i hrl) hsame

/-- The check of the 3- and 5-tops of a type: the rows are well formed and each such top differs from every row. -/
def topsSmallOK (T : ClusterType) : Bool :=
  rowOK T && (List.range T.faces.length).all fun m =>
    T.rows.contains m ||
      !((((facesN T).getD m []).length == 3 || ((facesN T).getD m []).length == 5)) ||
      (List.range T.rows.length).all fun k => faceSetsDiffer T m (T.rows.getD k 0)

theorem topsSmallOK_all : ∀ k < 37, 1 ≤ k →
    topsSmallOK (Tree.tdxKeyT k false) = true ∧ topsSmallOK (Tree.tdxKeyT k true) = true := by
  decide +kernel

theorem topsSmallOK_of {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : topsSmallOK c.T = true := by
  obtain ⟨h1, h36, -⟩ := keyOf_spec c
  rw [mirOf_spec c]
  have := topsSmallOK_all (keyOf c) (by omega) h1
  cases mirOf c
  · exact this.1
  · exact this.2

/-- **The reduced named input**: the tops of length other than 3 and 5 are off `f`. -/
def TopsOffBig (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) : Prop :=
  ∀ c ∈ R, ∀ m : Fin c.T.faces.length, m.val ∉ c.T.rows →
    ((facesN c.T).getD m.val []).length ≠ 3 → ((facesN c.T).getD m.val []).length ≠ 5 →
      ∀ j, H.ρ.face (c.dart m) ≠ H.ρ.nbr D j

/-- **`TopsOff` from `TopsOffBig`** (C4.7 for the 3- and 5-tops). -/
theorem topsOff_of_big {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))}
    (h4 : 4 ≤ H.ρ.faceLen (H.ρ.face D)) (hbig : TopsOffBig H D R) : TopsOff H D R := by
  intro c hc m hmr j
  by_cases h35 : ((facesN c.T).getD m.val []).length = 3 ∨ ((facesN c.T).getD m.val []).length = 5
  · have hok := topsSmallOK_of c
    unfold topsSmallOK at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hok
    obtain ⟨hrow, hall⟩ := hok
    have hcase := hall m.val m.isLt
    have hdiff : ∀ k < c.T.rows.length, faceSetsDiffer c.T m.val (c.T.rows.getD k 0) = true := by
      rcases hcase with (hr | hn) | hd
      · exact absurd hr hmr
      · exfalso
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hn
        rcases h35 with h | h
        · exact hn.1 h
        · exact hn.2 h
      · exact hd
    have h := top_ne_nbr c h4 hrow m.isLt h35 hdiff rfl j
    unfold cdart at h
    rw [dif_pos m.isLt] at h
    exact h
  · rw [not_or] at h35
    exact hbig c hc m hmr h35.1 h35.2 j

/-- **A big top is off `f` under no contact.** If every vertex of the cluster on `f` is a path vertex (RP27's
`noContact_of_off` gives this from an off-tree) and the top face has no path vertex, the top is no face across an
f-edge. -/
theorem bigTop_off_of_noContact {H : HK.HKData G} {D : G.Dart} (c : Cluster H (H.ρ.face D))
    (hnc : ∀ v : Fin c.T.n, c.φ v ∈ H.ρ.faceVerts (H.ρ.face D) → v ∈ c.T.path) {m : ℕ} (hm : m < c.T.faces.length)
    (hnp : ∀ v ∈ (facesN c.T).getD m [], ¬ ∃ w ∈ c.T.path, w.val = v) (j : ℕ) :
    H.ρ.face (cdart c m) ≠ H.ρ.nbr D j := by
  intro heq
  have h1 : H.ρ.fvert D j ∈ H.ρ.faceVerts (H.ρ.face (cdart c m)) := by
    rw [heq]
    exact fvert_mem_nbr H D j
  obtain ⟨t, ht, htv⟩ := cdart_mem_verts c hm h1
  have hf : H.ρ.fvert D j ∈ H.ρ.faceVerts (H.ρ.face D) := by
    have := H.ρ.fvert_mem_faceVerts_ex D j
    exact this
  have htn : t < c.T.n := facesN_lt ht
  have e : c.φ ⟨t, htn⟩ = H.ρ.fvert D j := by
    rw [htv]
    exact (phiN_val c ⟨t, htn⟩).symm
  have hφ : c.φ ⟨t, htn⟩ ∈ H.ρ.faceVerts (H.ρ.face D) := by
    rw [e]
    exact hf
  exact hnp t ht ⟨⟨t, htn⟩, hnc ⟨t, htn⟩ hφ, rfl⟩

/-- The tops of length other than 3 and 5 of key 26 (both orientations) have no path vertex, and they are the only
such tops among the twelve keys of the size-17 points. -/
def bigTopsNoPath (T : ClusterType) : Bool :=
  (List.range T.faces.length).all fun m =>
    T.rows.contains m || (((facesN T).getD m []).length == 3 || ((facesN T).getD m []).length == 5) ||
      ((facesN T).getD m []).all fun v => !(T.path.map Fin.val).contains v

theorem bigTopsNoPath_26 : bigTopsNoPath (Tree.tdxKeyT 26 false) = true ∧ bigTopsNoPath (Tree.tdxKeyT 26 true) = true := by
  decide +kernel

/-- The keys of the size-17 points other than 26 have no tops of length other than 3 and 5. -/
theorem noBigTops_keys17 : ([1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 21].all fun k =>
    ((List.range (Tree.tdxKeyT k false).faces.length).all fun m => (Tree.tdxKeyT k false).rows.contains m ||
      ((facesN (Tree.tdxKeyT k false)).getD m []).length == 3 || ((facesN (Tree.tdxKeyT k false)).getD m []).length == 5) &&
    ((List.range (Tree.tdxKeyT k true).faces.length).all fun m => (Tree.tdxKeyT k true).rows.contains m ||
      ((facesN (Tree.tdxKeyT k true)).getD m []).length == 3 || ((facesN (Tree.tdxKeyT k true)).getD m []).length == 5)) = true := by
  decide +kernel

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.top_ne_nbr
#print axioms Erdos64.Planar.L9.topsSmallOK_all
#print axioms Erdos64.Planar.L9.topsOff_of_big
#print axioms Erdos64.Planar.L9.bigTop_off_of_noContact
#print axioms Erdos64.Planar.L9.bigTopsNoPath_26
#print axioms Erdos64.Planar.L9.noBigTops_keys17
