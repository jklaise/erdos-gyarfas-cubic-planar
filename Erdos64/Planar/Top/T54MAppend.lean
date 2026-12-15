/-
Erdős Problem 64 for cubic planar graphs: a cluster plus one face is a cluster of a larger type (agent T54M,
2026-12-03).
-/
module

public import Erdos64.Planar.HK.S3.ConstructCluster

/-!
# Appending one face to a cluster

Let `c` be a cluster of `f` of type `T`, and let `T'` be a type with the same path and the same faces as `T` (same
labels, same order), followed by one more face, and with at most one more vertex (label `T.n`). If a dart `dW` of
`G` carries that face (its vertices are the vertices of `c` at the old labels and a vertex `x` at the new label),
then `c` extends to a cluster of type `T'` whose face set is `F(c)` plus the face of `dW` (`cluster_append`). If
`c ∈ Π_f` and the face of `dW` is not a face of `c`, this is a contradiction (`piF_append_false`): a cluster of
`Π_f` is inclusion-maximal.

The type data enter through the computable label tables `pathLab`, `faceLenOf`, `labOf`, so that the conditions on
`T` and `T'` are checked by `decide` per instance. Instances: `(3,5) ⊂ (3,5^3)` (key 2 in key 21), and the caps
`(3,9,3,5) ⊂ (3,9,3,5^3)`, `(5,3,9,3,5) ⊂ (5,3,9,3,5^3) ⊂ (5^3,3,9,3,5^3)` (no new vertex).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Label tables -/

/-- The label at position `i` of the path. -/
def pathLab (T : ClusterType) (i : ℕ) : ℕ := (T.path.map Fin.val).getD i 0

/-- The length of the face `m`. -/
def faceLenOf (T : ClusterType) (m : ℕ) : ℕ := (T.faces.getD m []).length

/-- The label at position `i` of the face `m`. -/
def labOf (T : ClusterType) (m i : ℕ) : ℕ := ((T.faces.getD m []).map Fin.val).getD i 0

theorem pathLab_get (T : ClusterType) (i : Fin T.path.length) : pathLab T i.val = (T.path.get i).val := by
  unfold pathLab
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

theorem faces_getD (T : ClusterType) (m : Fin T.faces.length) : T.faces.getD m.val [] = T.faces.get m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem m.isLt]
  rfl

theorem faceLenOf_get (T : ClusterType) (m : Fin T.faces.length) :
    faceLenOf T m.val = (T.faces.get m).length := by
  unfold faceLenOf
  rw [faces_getD]

theorem labOf_get (T : ClusterType) (m : Fin T.faces.length) (i : Fin (T.faces.get m).length) :
    labOf T m.val i.val = ((T.faces.get m).get i).val := by
  unfold labOf
  rw [faces_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

/-! ### The extension -/

/-- The vertex of the label `l` in the extension: the vertex of `c` for an old label, `x` otherwise. -/
noncomputable def phiN {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (x : V) (l : ℕ) : V :=
  if h : l < c.T.n then c.φ ⟨l, h⟩ else x

theorem phiN_old {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (x : V) (v : Fin c.T.n) :
    phiN c x v.val = c.φ v := by
  unfold phiN
  rw [dif_pos v.isLt]

/-- **Append one face.** -/
theorem cluster_append (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (T' : ClusterType)
    (hmem : T' ∈ orientedTypes) (hn : T'.n ≤ c.T.n + 1) (hn' : c.T.n ≤ T'.n)
    (hpl : T'.path.length = c.T.path.length)
    (hpath : ∀ i < c.T.path.length, pathLab T' i = pathLab c.T i)
    (hfl : T'.faces.length = c.T.faces.length + 1)
    (hflen : ∀ m < c.T.faces.length, faceLenOf T' m = faceLenOf c.T m)
    (hlab : ∀ m < c.T.faces.length, ∀ i < faceLenOf c.T m, labOf T' m i = labOf c.T m i)
    (x : V) (hx : c.T.n < T'.n → ∀ v : Fin c.T.n, c.φ v ≠ x)
    (dW : G.Dart) (hWne : H.ρ.face dW ≠ f)
    (hWlen : H.ρ.faceLen (H.ρ.face dW) = faceLenOf T' c.T.faces.length)
    (hWvert : ∀ i < faceLenOf T' c.T.faces.length,
      H.ρ.fvert dW i = phiN c x (labOf T' c.T.faces.length i)) :
    ∃ c' : Cluster H f, c'.T = T' ∧ c'.faceSet = insert (H.ρ.face dW) c.faceSet := by
  refine ⟨{ T := T', mem := hmem, d₀ := c.d₀, face_d₀ := c.face_d₀,
            φ := fun w => phiN c x w.val,
            inj := ?_, path_eq := ?_,
            dart := fun m => if h : m.val < c.T.faces.length then c.dart ⟨m.val, h⟩ else dW,
            dart_face_ne := ?_, dart_len := ?_, dart_vert := ?_ }, rfl, ?_⟩
  · -- injectivity
    intro a b hab
    have ha2 := a.isLt
    have hb2 := b.isLt
    change phiN c x a.val = phiN c x b.val at hab
    unfold phiN at hab
    apply Fin.ext
    by_cases ha : a.val < c.T.n
    · by_cases hb : b.val < c.T.n
      · rw [dif_pos ha, dif_pos hb] at hab
        have h2 := congrArg Fin.val (c.inj hab)
        exact h2
      · rw [dif_pos ha, dif_neg hb] at hab
        exact absurd hab (hx (by omega) ⟨a.val, ha⟩)
    · by_cases hb : b.val < c.T.n
      · rw [dif_neg ha, dif_pos hb] at hab
        exact absurd hab.symm (hx (by omega) ⟨b.val, hb⟩)
      · omega
  · -- the path
    intro i
    have hi : i.val < c.T.path.length := by have := i.isLt; omega
    have hv : (T'.path.get i).val = (c.T.path.get ⟨i.val, hi⟩).val := by
      rw [← pathLab_get T' i, ← pathLab_get c.T ⟨i.val, hi⟩]
      exact hpath i.val hi
    change phiN c x (T'.path.get i).val = H.ρ.fvert c.d₀ i.val
    rw [hv, phiN_old]
    exact c.path_eq ⟨i.val, hi⟩
  · -- no face is `f`
    intro m
    change H.ρ.face (if h : m.val < c.T.faces.length then c.dart ⟨m.val, h⟩ else dW) ≠ f
    by_cases h : m.val < c.T.faces.length
    · rw [dif_pos h]
      exact c.dart_face_ne _
    · rw [dif_neg h]
      exact hWne
  · -- the lengths
    intro m
    change H.ρ.faceLen (H.ρ.face (if h : m.val < c.T.faces.length then c.dart ⟨m.val, h⟩ else dW)) =
      (T'.faces.get m).length
    rw [← faceLenOf_get T' m]
    by_cases h : m.val < c.T.faces.length
    · rw [dif_pos h, c.dart_len, ← faceLenOf_get c.T ⟨m.val, h⟩]
      exact (hflen m.val h).symm
    · rw [dif_neg h, hWlen]
      have hm : m.val = c.T.faces.length := by have := m.isLt; omega
      rw [hm]
  · -- the vertices of the faces
    intro m i
    change H.ρ.fvert (if h : m.val < c.T.faces.length then c.dart ⟨m.val, h⟩ else dW) i.val =
      phiN c x ((T'.faces.get m).get i).val
    rw [← labOf_get T' m i]
    have hiT : i.val < faceLenOf T' m.val := by rw [faceLenOf_get]; exact i.isLt
    by_cases h : m.val < c.T.faces.length
    · rw [dif_pos h]
      have hi' : i.val < (c.T.faces.get ⟨m.val, h⟩).length := by
        rw [← faceLenOf_get c.T ⟨m.val, h⟩, ← hflen m.val h]
        exact hiT
      rw [hlab m.val h i.val (by rw [faceLenOf_get c.T ⟨m.val, h⟩]; exact hi'),
        labOf_get c.T ⟨m.val, h⟩ ⟨i.val, hi'⟩, phiN_old]
      exact c.dart_vert ⟨m.val, h⟩ ⟨i.val, hi'⟩
    · rw [dif_neg h]
      have hm : m.val = c.T.faces.length := by have := m.isLt; omega
      rw [hm] at hiT ⊢
      exact hWvert i.val hiT
  · -- the face set
    ext g
    rw [Finset.mem_insert, Cluster.mem_faceSet_iff, Cluster.mem_faceSet_iff]
    constructor
    · rintro ⟨m, rfl⟩
      by_cases h : m.val < c.T.faces.length
      · refine Or.inr ⟨⟨m.val, h⟩, ?_⟩
        show H.ρ.face (c.dart ⟨m.val, h⟩) =
          H.ρ.face (if h' : m.val < c.T.faces.length then c.dart ⟨m.val, h'⟩ else dW)
        rw [dif_pos h]
      · refine Or.inl ?_
        show H.ρ.face (if h' : m.val < c.T.faces.length then c.dart ⟨m.val, h'⟩ else dW) = H.ρ.face dW
        rw [dif_neg h]
    · rintro (rfl | ⟨m, rfl⟩)
      · refine ⟨⟨c.T.faces.length, show c.T.faces.length < T'.faces.length by omega⟩, ?_⟩
        change H.ρ.face (if h : c.T.faces.length < c.T.faces.length then c.dart ⟨c.T.faces.length, h⟩
          else dW) = _
        rw [dif_neg (lt_irrefl _)]
      · refine ⟨⟨m.val, show m.val < T'.faces.length by have := m.isLt; omega⟩, ?_⟩
        change H.ρ.face (if h : m.val < c.T.faces.length then c.dart ⟨m.val, h⟩ else dW) = _
        rw [dif_pos m.isLt]

/-- **A cluster of `Π_f` plus one face is not a cluster** (inclusion-maximality of `Π_f`). -/
theorem piF_append_false (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (T' : ClusterType)
    (hmem : T' ∈ orientedTypes) (hn : T'.n ≤ c.T.n + 1) (hn' : c.T.n ≤ T'.n)
    (hpl : T'.path.length = c.T.path.length)
    (hpath : ∀ i < c.T.path.length, pathLab T' i = pathLab c.T i)
    (hfl : T'.faces.length = c.T.faces.length + 1)
    (hflen : ∀ m < c.T.faces.length, faceLenOf T' m = faceLenOf c.T m)
    (hlab : ∀ m < c.T.faces.length, ∀ i < faceLenOf c.T m, labOf T' m i = labOf c.T m i)
    (x : V) (hx : c.T.n < T'.n → ∀ v : Fin c.T.n, c.φ v ≠ x)
    (dW : G.Dart) (hWne : H.ρ.face dW ≠ f)
    (hWlen : H.ρ.faceLen (H.ρ.face dW) = faceLenOf T' c.T.faces.length)
    (hWvert : ∀ i < faceLenOf T' c.T.faces.length,
      H.ρ.fvert dW i = phiN c x (labOf T' c.T.faces.length i))
    (hnew : H.ρ.face dW ∉ c.faceSet) : False := by
  obtain ⟨c', -, hfs⟩ := cluster_append H c T' hmem hn hn' hpl hpath hfl hflen hlab x hx dW hWne hWlen hWvert
  refine not_ssubset_of_mem_piF (c' := c') hc ?_
  rw [hfs]
  exact Finset.ssubset_insert hnew

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.cluster_append
#print axioms Erdos64.Planar.Top.T54M.piF_append_false
