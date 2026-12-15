/-
Erdős Problem 64 for cubic planar graphs: mirror rigidity for the mirror-symmetric types (Track TDX).
-/
module

public import Erdos64.Planar.HK.S3.TdxRigid

/-!
# Mirror rigidity

For a mirror-symmetric type `T`, a cluster of type `T.mirror` gives a cluster of type `T` with the same start dart
and the same face set (`tdx_mirror_mk`). With `tdx_rigid`, two clusters of the types `T` and `T.mirror` with the
same start dart have the same face set (`tdx_mirror_same`). The data (a vertex map `sg` with left inverse `sgi`, a
face map `pi` with rotations `s` and right inverse `pii`) are checked by `decide +kernel` for the keys
1, 3, 4, 5, 7, 16, 17, 18, 32, 35 (`tdx_mir_table_ok`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertex number at position `i` of a list of type vertices. -/
def tdxNv {n : ℕ} (l : List (Fin n)) (i : ℕ) : ℕ := (l.map Fin.val).getD i 0

theorem tdx_nv_get {n : ℕ} (l : List (Fin n)) (i : Fin l.length) : tdxNv l i = (l.get i).val := by
  unfold tdxNv
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

theorem tdx_getD_fin {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) (d : α) :
    l.getD i d = l.get ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- The check of the mirror data of a type. -/
def tdxMirChk (T : ClusterType) (sg sgi pi s pii : List ℕ) : Bool :=
  (List.range T.n).all (fun v => decide (sg.getD v 0 < T.n) && sgi.getD (sg.getD v 0) 0 == v) &&
  decide (T.mirror.path.length = T.path.length) &&
  (List.range T.path.length).all (fun i => sg.getD (tdxNv T.path i) 0 == tdxNv T.mirror.path i) &&
  decide (T.mirror.faces.length = T.faces.length) &&
  (List.range T.faces.length).all (fun m =>
    decide (pi.getD m 0 < T.faces.length) && decide (pii.getD m 0 < T.faces.length) &&
    pi.getD (pii.getD m 0) 0 == m &&
    decide ((T.mirror.faces.getD (pi.getD m 0) []).length = (T.faces.getD m []).length) &&
    (List.range (T.faces.getD m []).length).all (fun j =>
      sg.getD (tdxNv (T.faces.getD m []) j) 0 ==
        tdxNv (T.mirror.faces.getD (pi.getD m 0) []) ((j + s.getD m 0) % (T.faces.getD m []).length)))

/-- **A cluster of the mirror type gives a cluster of the type** with the same start dart and face set. -/
theorem tdx_mirror_mk {H : HK.HKData G} {f : H.ρ.Face} (T : ClusterType) (hTm : T ∈ orientedTypes)
    (sg sgi pi s pii : List ℕ) (hchk : tdxMirChk T sg sgi pi s pii = true)
    (c' : Cluster H f) (hc' : c'.T = T.mirror) :
    ∃ c'' : Cluster H f, c''.T = T ∧ c''.d₀ = c'.d₀ ∧ c''.faceSet = c'.faceSet := by
  obtain ⟨T2, mem2, d2, fd2, φ2, inj2, pe2, D2, dne2, dl2, dv2⟩ := c'
  simp only at hc'
  subst hc'
  unfold tdxMirChk at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hV, hPl⟩, hP⟩, hFl⟩, hF⟩ := hchk
  let σf : Fin T.n → Fin T.n := fun v => ⟨sg.getD v 0, (hV v v.isLt).1⟩
  have hσinj : Function.Injective σf := by
    intro v w hvw
    have h1 := (hV v v.isLt).2
    have h2 := (hV w w.isLt).2
    have h3 : sg.getD v 0 = sg.getD w 0 := congrArg Fin.val hvw
    apply Fin.ext
    rw [← h1, ← h2, h3]
  have hpi : ∀ m : Fin T.faces.length, pi.getD m 0 < T.mirror.faces.length := by
    intro m
    rw [hFl]
    exact (hF m m.isLt).1.1.1.1
  let D3 : Fin T.faces.length → G.Dart := fun m => H.ρ.fdart (D2 ⟨pi.getD m 0, hpi m⟩) (s.getD m 0)
  have hlen : ∀ m : Fin T.faces.length,
      (T.mirror.faces.get ⟨pi.getD m 0, hpi m⟩).length = (T.faces.get m).length := by
    intro m
    have h := (hF m m.isLt).1.2
    rw [tdx_getD_fin T.mirror.faces (pi.getD m 0) (hpi m), tdx_getD_fin T.faces m m.isLt] at h
    exact h
  have hdl : ∀ m : Fin T.faces.length, H.ρ.faceLen (H.ρ.face (D3 m)) = (T.faces.get m).length := by
    intro m
    show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (D2 ⟨pi.getD m 0, hpi m⟩) (s.getD m 0))) = _
    rw [H.ρ.face_fdart, dl2, hlen m]
  have hdv : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (D3 m) i = φ2 (σf ((T.faces.get m).get i)) := by
    intro m i
    have hpos : 0 < (T.faces.get m).length := by have := i.isLt; omega
    have hj : (i + s.getD m 0) % (T.faces.get m).length < (T.mirror.faces.get ⟨pi.getD m 0, hpi m⟩).length := by
      rw [hlen m]
      exact Nat.mod_lt _ hpos
    have e1 : H.ρ.fvert (H.ρ.fdart (D2 ⟨pi.getD m 0, hpi m⟩) (s.getD m 0)) i =
        H.ρ.fvert (D2 ⟨pi.getD m 0, hpi m⟩) (i + s.getD m 0) :=
      tdx_fvert_fdart_shift H (D2 ⟨pi.getD m 0, hpi m⟩) (s.getD m 0) i
    have e2 : H.ρ.fvert (D2 ⟨pi.getD m 0, hpi m⟩) (i + s.getD m 0) =
        H.ρ.fvert (D2 ⟨pi.getD m 0, hpi m⟩) ((i + s.getD m 0) % (T.faces.get m).length) := by
      have h := fvert_mod_faceLen H (D2 ⟨pi.getD m 0, hpi m⟩) (i + s.getD m 0)
      rw [dl2 ⟨pi.getD m 0, hpi m⟩, hlen m] at h
      exact h
    have e3 := dv2 ⟨pi.getD m 0, hpi m⟩ ⟨_, hj⟩
    show H.ρ.fvert (H.ρ.fdart (D2 ⟨pi.getD m 0, hpi m⟩) (s.getD m 0)) i = _
    rw [e1, e2]
    refine e3.trans ?_
    congr 1
    apply Fin.ext
    have he := (hF m m.isLt).2 i (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem m.isLt]
      exact i.isLt)
    have hTm1 : T.faces.getD m [] = T.faces.get m := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem m.isLt]
      rfl
    have hTm2 : T.mirror.faces.getD (pi.getD m 0) [] = T.mirror.faces.get ⟨pi.getD m 0, hpi m⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hpi m)]
      rfl
    rw [hTm1, hTm2, tdx_nv_get (T.faces.get m) i] at he
    rw [tdx_nv_get (T.mirror.faces.get ⟨pi.getD m 0, hpi m⟩) ⟨_, hj⟩] at he
    exact he.symm
  have hpe : ∀ i : Fin T.path.length, φ2 (σf (T.path.get i)) = H.ρ.fvert d2 i := by
    intro i
    have hi' : (i : ℕ) < T.mirror.path.length := by rw [hPl]; exact i.isLt
    rw [← pe2 ⟨i, hi'⟩]
    congr 1
    apply Fin.ext
    have he := hP i i.isLt
    rw [tdx_nv_get T.path i, tdx_nv_get T.mirror.path ⟨i, hi'⟩] at he
    exact he
  refine ⟨⟨T, hTm, d2, fd2, fun v => φ2 (σf v), inj2.comp hσinj, hpe, D3,
    fun m => by
      show H.ρ.face (H.ρ.fdart (D2 ⟨pi.getD m 0, hpi m⟩) (s.getD m 0)) ≠ f
      rw [H.ρ.face_fdart]
      exact dne2 _, hdl, hdv⟩, rfl, rfl, ?_⟩
  ext g
  rw [Cluster.mem_faceSet_iff, Cluster.mem_faceSet_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨⟨pi.getD m 0, hpi m⟩, ?_⟩
    rw [← hm]
    show H.ρ.face (D2 ⟨pi.getD m 0, hpi m⟩) = H.ρ.face (H.ρ.fdart (D2 ⟨pi.getD m 0, hpi m⟩) (s.getD m 0))
    rw [H.ρ.face_fdart]
  · rintro ⟨m', hm'⟩
    have hm'' : (m' : ℕ) < T.faces.length := by rw [← hFl]; exact m'.isLt
    obtain ⟨⟨⟨⟨-, hpii⟩, hpp⟩, -⟩, -⟩ := hF m' hm''
    refine ⟨⟨pii.getD m' 0, hpii⟩, ?_⟩
    rw [← hm']
    show H.ρ.face (H.ρ.fdart (D2 ⟨pi.getD (pii.getD m' 0) 0, hpi ⟨pii.getD m' 0, hpii⟩⟩) _) = _
    rw [H.ρ.face_fdart]
    congr 2
    apply Fin.ext
    exact hpp

/-- **Mirror rigidity.** Clusters of the types `T` and `T.mirror` with the same start dart have the same face set. -/
theorem tdx_mirror_same {H : HK.HKData G} {f : H.ρ.Face} (T : ClusterType) (hTm : T ∈ orientedTypes)
    (sg sgi pi s pii : List ℕ) (hchk : tdxMirChk T sg sgi pi s pii = true) (c1 c2 : Cluster H f)
    (h1 : c1.T = T) (h2 : c2.T = T.mirror) (hd : c1.d₀ = c2.d₀) : c1.faceSet = c2.faceSet := by
  obtain ⟨c'', hT'', hd'', hF''⟩ := tdx_mirror_mk T hTm sg sgi pi s pii hchk c2 h2
  rw [← hF'', tdx_rigid c1 c'' (h1.trans hT''.symm) (hd.trans hd''.symm)]

/-- The mirror data of the symmetric row-covered keys. -/
def tdxMirTable : List (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) := [
  (1, [1, 0, 2], [1, 0, 2], [0], [2], [0]),
  (3, [1, 0, 4, 3, 2], [1, 0, 4, 3, 2], [0], [2], [0]),
  (4, [3, 2, 1, 0, 5, 4, 6], [3, 2, 1, 0, 5, 4, 6], [2, 1, 0], [2, 2, 2], [2, 1, 0]),
  (5, [3, 2, 1, 0, 4, 5, 9, 8, 7, 6], [3, 2, 1, 0, 4, 5, 9, 8, 7, 6], [2, 1, 0], [2, 2, 2], [2, 1, 0]),
  (7, [4, 3, 2, 1, 0, 9, 6, 11, 10, 5, 8, 7], [4, 3, 2, 1, 0, 9, 6, 11, 10, 5, 8, 7], [3, 2, 1, 0], [2, 2, 2, 2], [3, 2, 1, 0]),
  (16, [5, 4, 3, 2, 1, 0, 9, 10, 14, 6, 7, 13, 12, 11, 8], [5, 4, 3, 2, 1, 0, 9, 10, 14, 6, 7, 13, 12, 11, 8], [4, 3, 2, 1, 0], [2, 2, 2, 2, 2], [4, 3, 2, 1, 0]),
  (17, [7, 6, 5, 4, 3, 2, 1, 0, 17, 15, 19, 18, 12, 13, 16, 9, 14, 8, 11, 10], [7, 6, 5, 4, 3, 2, 1, 0, 17, 15, 19, 18, 12, 13, 16, 9, 14, 8, 11, 10], [6, 5, 4, 3, 2, 1, 0], [2, 2, 2, 2, 2, 2, 2], [6, 5, 4, 3, 2, 1, 0]),
  (18, [5, 4, 3, 2, 1, 0, 12, 10, 14, 13, 7, 11, 6, 9, 8], [5, 4, 3, 2, 1, 0, 12, 10, 14, 13, 7, 11, 6, 9, 8], [4, 3, 2, 1, 0], [2, 2, 2, 2, 2], [4, 3, 2, 1, 0]),
  (32, [5, 4, 3, 2, 1, 0, 9, 10, 14, 6, 7, 13, 12, 11, 8], [5, 4, 3, 2, 1, 0, 9, 10, 14, 6, 7, 13, 12, 11, 8], [4, 3, 2, 1, 0, 6, 5], [2, 2, 2, 2, 2, 0, 0], [4, 3, 2, 1, 0, 6, 5]),
  (35, [7, 6, 5, 4, 3, 2, 1, 0, 18, 19, 24, 16, 23, 22, 21, 20, 11, 17, 8, 9, 15, 14, 13, 12, 10], [7, 6, 5, 4, 3, 2, 1, 0, 18, 19, 24, 16, 23, 22, 21, 20, 11, 17, 8, 9, 15, 14, 13, 12, 10], [6, 5, 4, 3, 2, 1, 0, 8, 7], [2, 2, 2, 2, 2, 2, 2, 1, 1], [6, 5, 4, 3, 2, 1, 0, 8, 7])]

/-- The mirror data of key `k` passes the check. -/
def tdxMirOK (k : ℕ) : Bool :=
  match tdxMirTable.lookup k with
  | some (sg, sgi, pi, s, pii) => decide (1 ≤ k ∧ k ≤ 36) && tdxMirChk (tdxKeyT k false) sg sgi pi s pii
  | none => false

theorem tdx_mir_table_ok : (tdxMirTable.map Prod.fst).all (fun k => tdxMirOK k) = true := by decide +kernel

theorem tdx_keyT_mem {k : ℕ} (h1 : 1 ≤ k) (h36 : k ≤ 36) : tdxKeyT k false ∈ orientedTypes := by
  have hlen : typeList.length = 36 := typeList_length
  have hk : k - 1 < typeList.length := by omega
  show typeList.getD (k - 1) hk01 ∈ orientedTypes
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.mem_append_left _ (List.getElem_mem hk)

/-- **Mirror rigidity by key.** For a key with mirror data, clusters of the plain and the mirrored type with the
same start dart have the same face set. -/
theorem tdx_mirror_key {H : HK.HKData G} {f : H.ρ.Face} (k : ℕ) (hk : tdxMirOK k = true)
    (c1 c2 : Cluster H f) (h1 : c1.T = tdxKeyT k false) (h2 : c2.T = tdxKeyT k true)
    (hd : c1.d₀ = c2.d₀) : c1.faceSet = c2.faceSet := by
  unfold tdxMirOK at hk
  rcases hl : tdxMirTable.lookup k with _ | ⟨sg, sgi, pi, s, pii⟩
  · rw [hl] at hk
    exact absurd hk (by simp)
  · rw [hl] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hk1, hk36⟩, hchk⟩ := hk
    exact tdx_mirror_same (tdxKeyT k false) (tdx_keyT_mem hk1 hk36) sg sgi pi s pii hchk c1 c2 h1
      (h2.trans rfl) hd

#print axioms tdx_mirror_key

end Erdos64.Planar.HK.S3.Tree
