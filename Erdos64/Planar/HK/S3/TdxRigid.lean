/-
Erdős Problem 64 for cubic planar graphs: a cluster is fixed by its oriented type and its start dart (Track TDX,
lemma (c) of the bridge).
-/
module

public import Erdos64.Planar.HK.S3.TdxBridge

/-!
# Rigidity of clusters

`tdx_rigid`: two clusters of `f` with the same oriented type and the same start dart `d₀` are equal.

The proof goes from the path into the faces. The path vertices are fixed by `d₀`. If two consecutive vertices of a
face of the type are fixed, the dart of that face is fixed (`tdx_dart_det`), because a dart of `G` is fixed by its two
ends and the face walk from it is fixed. Then every vertex of that face is fixed. A certificate gives an order of the
faces in which this works (`tdxRigChk`). The greedy function `tdxRigCert` computes it, and `tdx_rig_all` checks it
for all 72 oriented types by `decide +kernel`.

`tdx_diag_same`: (c) for the diagonal pairs at placement `0`. Two clusters of the same oriented type at `a = 0` are
equal, so they have the same face set.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The dart of a face of the type is fixed by two consecutive vertices of the face. -/
theorem tdx_dart_det (H : HK.HKData G) {T : ClusterType} (φ1 φ2 : Fin T.n → V)
    (D1 D2 : Fin T.faces.length → G.Dart)
    (dl1 : ∀ m, H.ρ.faceLen (H.ρ.face (D1 m)) = (T.faces.get m).length)
    (dl2 : ∀ m, H.ρ.faceLen (H.ρ.face (D2 m)) = (T.faces.get m).length)
    (dv1 : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (D1 m) i = φ1 ((T.faces.get m).get i))
    (dv2 : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (D2 m) i = φ2 ((T.faces.get m).get i))
    (m : Fin T.faces.length) (i : ℕ) (hi : i < (T.faces.get m).length)
    (hu : ∀ u, (T.faces.get m)[i]? = some u → φ1 u = φ2 u)
    (hv : ∀ w, (T.faces.get m)[(i + 1) % (T.faces.get m).length]? = some w → φ1 w = φ2 w) :
    D1 m = D2 m := by
  have hpos : 0 < (T.faces.get m).length := by omega
  have hnext : (i + 1) % (T.faces.get m).length < (T.faces.get m).length := Nat.mod_lt _ hpos
  have hu' : φ1 ((T.faces.get m).get ⟨i, hi⟩) = φ2 ((T.faces.get m).get ⟨i, hi⟩) :=
    hu _ (by simp [List.getElem?_eq_getElem hi])
  have hv' : φ1 ((T.faces.get m).get ⟨_, hnext⟩) = φ2 ((T.faces.get m).get ⟨_, hnext⟩) :=
    hv _ (by simp [List.getElem?_eq_getElem hnext])
  have hs1 : H.ρ.fvert (D1 m) (i + 1) = φ1 ((T.faces.get m).get ⟨_, hnext⟩) := by
    rw [fvert_mod_faceLen H (D1 m) (i + 1), dl1 m]
    exact dv1 m ⟨_, hnext⟩
  have hs2 : H.ρ.fvert (D2 m) (i + 1) = φ2 ((T.faces.get m).get ⟨_, hnext⟩) := by
    rw [fvert_mod_faceLen H (D2 m) (i + 1), dl2 m]
    exact dv2 m ⟨_, hnext⟩
  have hdi : H.ρ.fdart (D1 m) i = H.ρ.fdart (D2 m) i := by
    apply Dart.ext _ _ (Prod.ext ?_ ?_)
    · show H.ρ.fvert (D1 m) i = H.ρ.fvert (D2 m) i
      have e1 : H.ρ.fvert (D1 m) i = φ1 ((T.faces.get m).get ⟨i, hi⟩) := dv1 m ⟨i, hi⟩
      have e2 : H.ρ.fvert (D2 m) i = φ2 ((T.faces.get m).get ⟨i, hi⟩) := dv2 m ⟨i, hi⟩
      rw [e1, e2, hu']
    · show (H.ρ.fdart (D1 m) i).snd = (H.ρ.fdart (D2 m) i).snd
      rw [H.ρ.snd_fdart, H.ρ.snd_fdart, hs1, hs2, hv']
  have hback1 : H.ρ.fdart (H.ρ.fdart (D1 m) i) ((T.faces.get m).length - i) = D1 m := by
    rw [fdart_fdart H (D1 m) i,
      show (T.faces.get m).length - i + i = H.ρ.faceLen (H.ρ.face (D1 m)) by rw [dl1 m]; omega]
    exact H.ρ.fdart_faceLen (D1 m)
  have hback2 : H.ρ.fdart (H.ρ.fdart (D2 m) i) ((T.faces.get m).length - i) = D2 m := by
    rw [fdart_fdart H (D2 m) i,
      show (T.faces.get m).length - i + i = H.ρ.faceLen (H.ρ.face (D2 m)) by rw [dl2 m]; omega]
    exact H.ρ.fdart_faceLen (D2 m)
  rw [← hback1, ← hback2, hdi]

/-- A known-vertex test for an optional vertex. -/
def tdxOptIn {n : ℕ} (K : List (Fin n)) : Option (Fin n) → Bool
  | some u => K.contains u
  | none => false

/-- The rigidity certificate check. Each step `(m, i)` names a face `m` whose vertices at the cyclic positions `i`
and `i + 1` are known. Then all vertices of the face become known. At the end every vertex must be known. -/
def tdxRigChk (T : ClusterType) : List (Fin T.n) → List (ℕ × ℕ) → Bool
  | K, [] => (List.finRange T.n).all fun v => K.contains v
  | K, (m, i) :: rest =>
    match T.faces[m]? with
    | none => false
    | some F => tdxOptIn K F[i]? && tdxOptIn K F[(i + 1) % F.length]? && tdxRigChk T (K ++ F) rest

/-- **Soundness of the certificate check.** Two embeddings of the type that agree on the start list `K` agree on
every vertex. -/
theorem tdx_rigChk_sound (H : HK.HKData G) {T : ClusterType} (φ1 φ2 : Fin T.n → V)
    (D1 D2 : Fin T.faces.length → G.Dart)
    (dl1 : ∀ m, H.ρ.faceLen (H.ρ.face (D1 m)) = (T.faces.get m).length)
    (dl2 : ∀ m, H.ρ.faceLen (H.ρ.face (D2 m)) = (T.faces.get m).length)
    (dv1 : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (D1 m) i = φ1 ((T.faces.get m).get i))
    (dv2 : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (D2 m) i = φ2 ((T.faces.get m).get i)) :
    ∀ (steps : List (ℕ × ℕ)) (K : List (Fin T.n)), (∀ v ∈ K, φ1 v = φ2 v) →
      tdxRigChk T K steps = true → ∀ v, φ1 v = φ2 v
  | [], K, hK, h => by
    intro v
    unfold tdxRigChk at h
    rw [List.all_eq_true] at h
    have hv := h v (List.mem_finRange v)
    exact hK v (by simpa using hv)
  | (m, i) :: rest, K, hK, h => by
    unfold tdxRigChk at h
    rcases hm : T.faces[m]? with _ | F
    · simp only [hm, Bool.false_eq_true] at h
    · simp only [hm, Bool.and_eq_true] at h
      obtain ⟨⟨hu, hv⟩, hrest⟩ := h
      obtain ⟨hmlt, hF⟩ := List.getElem?_eq_some_iff.1 hm
      have hFg : T.faces.get ⟨m, hmlt⟩ = F := by
        rw [List.get_eq_getElem]
        exact hF
      have huK : ∀ u, F[i]? = some u → u ∈ K := by
        intro u hfu
        rw [hfu] at hu
        simpa [tdxOptIn] using hu
      have hwK : ∀ w, F[(i + 1) % F.length]? = some w → w ∈ K := by
        intro w hfw
        rw [hfw] at hv
        simpa [tdxOptIn] using hv
      have hiF : i < F.length := by
        rcases hfi : F[i]? with _ | u
        · rw [hfi] at hu
          simp [tdxOptIn] at hu
        · exact (List.getElem?_eq_some_iff.1 hfi).1
      have hD : D1 ⟨m, hmlt⟩ = D2 ⟨m, hmlt⟩ := by
        apply tdx_dart_det H φ1 φ2 D1 D2 dl1 dl2 dv1 dv2 ⟨m, hmlt⟩ i (by rw [hFg]; exact hiF)
        · intro u hu'
          rw [hFg] at hu'
          exact hK u (huK u hu')
        · intro w hw'
          rw [hFg] at hw'
          exact hK w (hwK w hw')
      have hFall : ∀ x ∈ F, φ1 x = φ2 x := by
        intro x hx
        rw [← hFg] at hx
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
        rw [← dv1 ⟨m, hmlt⟩ j, ← dv2 ⟨m, hmlt⟩ j, hD]
      exact tdx_rigChk_sound H φ1 φ2 D1 D2 dl1 dl2 dv1 dv2 rest (K ++ F)
        (fun v hv' => by
          rcases List.mem_append.1 hv' with h1 | h1
          · exact hK v h1
          · exact hFall v h1) hrest

/-- The first cyclic position of `F` whose vertex and next vertex are known. -/
def tdxRigFind {n : ℕ} (K F : List (Fin n)) : Option ℕ :=
  (List.range F.length).find? fun i => tdxOptIn K F[i]? && tdxOptIn K F[(i + 1) % F.length]?

/-- One greedy pass over the faces of the type. -/
def tdxRigPass (T : ClusterType) (st : List (Fin T.n) × List (ℕ × ℕ)) :
    List (Fin T.n) × List (ℕ × ℕ) :=
  (List.range T.faces.length).foldl (fun st m =>
    if st.2.any (fun s => s.1 == m) then st
    else match T.faces[m]? with
      | none => st
      | some F => match tdxRigFind st.1 F with
        | some i => (st.1 ++ F.filter (fun v => !st.1.contains v), st.2 ++ [(m, i)])
        | none => st) st

/-- The greedy certificate: `faces.length` passes, starting from the path. -/
def tdxRigCert (T : ClusterType) : List (ℕ × ℕ) :=
  (Nat.iterate (tdxRigPass T) T.faces.length (T.path, [])).2

/-- The greedy certificate passes the check for all 72 oriented types. -/
theorem tdx_rig_all : ∀ T ∈ orientedTypes, tdxRigChk T T.path (tdxRigCert T) = true := by
  decide +kernel

/-- Rigidity for two clusters written with the same type and the same start dart. -/
theorem tdx_rigid_mk {H : HK.HKData G} {f : H.ρ.Face} (T : ClusterType) (mem1 mem2 : T ∈ orientedTypes)
    (d : G.Dart) (fd1 fd2 : H.ρ.face d = f) (φ1 φ2 : Fin T.n → V)
    (inj1 : Function.Injective φ1) (inj2 : Function.Injective φ2)
    (pe1 : ∀ i : Fin T.path.length, φ1 (T.path.get i) = H.ρ.fvert d i)
    (pe2 : ∀ i : Fin T.path.length, φ2 (T.path.get i) = H.ρ.fvert d i)
    (D1 D2 : Fin T.faces.length → G.Dart)
    (dne1 : ∀ m : Fin T.faces.length, H.ρ.face (D1 m) ≠ f)
    (dne2 : ∀ m : Fin T.faces.length, H.ρ.face (D2 m) ≠ f)
    (dl1 : ∀ m : Fin T.faces.length, H.ρ.faceLen (H.ρ.face (D1 m)) = (T.faces.get m).length)
    (dl2 : ∀ m : Fin T.faces.length, H.ρ.faceLen (H.ρ.face (D2 m)) = (T.faces.get m).length)
    (dv1 : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (D1 m) i = φ1 ((T.faces.get m).get i))
    (dv2 : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (D2 m) i = φ2 ((T.faces.get m).get i)) :
    (⟨T, mem1, d, fd1, φ1, inj1, pe1, D1, dne1, dl1, dv1⟩ : Cluster H f) =
      ⟨T, mem2, d, fd2, φ2, inj2, pe2, D2, dne2, dl2, dv2⟩ := by
  have hK : ∀ v ∈ T.path, φ1 v = φ2 v := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hv
    rw [pe1 i, pe2 i]
  have hφ : ∀ v, φ1 v = φ2 v :=
    tdx_rigChk_sound H φ1 φ2 D1 D2 dl1 dl2 dv1 dv2 (tdxRigCert T) T.path hK (tdx_rig_all T mem1)
  have hD : D1 = D2 := by
    funext m
    have hpos : 0 < (T.faces.get m).length := by
      rw [← dl1 m]
      exact H.ρ.faceLen_pos (D1 m)
    exact tdx_dart_det H φ1 φ2 D1 D2 dl1 dl2 dv1 dv2 m 0 hpos (fun u _ => hφ u) (fun w _ => hφ w)
  have hφ' : φ1 = φ2 := funext hφ
  subst hφ'
  subst hD
  rfl

/-- **Rigidity.** Two clusters of `f` with the same oriented type and the same start dart are equal. -/
theorem tdx_rigid {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (hT : c1.T = c2.T)
    (hd : c1.d₀ = c2.d₀) : c1 = c2 := by
  cases c1
  cases c2
  simp only at hT hd
  subst hT
  subst hd
  apply tdx_rigid_mk

/-- **(c) The diagonal case at placement `0`.** Two clusters of the same oriented type at the placement `a = 0` are
equal. -/
theorem tdx_diag_same {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (hT : c1.T = c2.T)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ 0) : c1 = c2 :=
  tdx_rigid c1 c2 hT (by rw [hd]; rfl)

/-- In the orientations `o = 0` and `o = 3` the two types of a diagonal pair are the same oriented type. -/
theorem tdx_diag_T (k o : ℕ) (ho : o = 0 ∨ o = 3) : tdxT1 k o = tdxT2 k o := by
  rcases ho with rfl | rfl <;> rfl

#print axioms tdx_rig_all
#print axioms tdx_rigid
#print axioms tdx_diag_same

end Erdos64.Planar.HK.S3.Tree
