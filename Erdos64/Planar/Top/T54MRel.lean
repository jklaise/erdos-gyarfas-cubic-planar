/-
Erdős Problem 64 for cubic planar graphs: clusters from relabelled type data (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MR5

/-!
# Relabelled clusters

Let `c` be a cluster of `f` of type `T` and let `T'` be an oriented type. The data of a cluster of type `T'` are read
from `c` through two tables:
* `sinv`: the label of `T` for each label of `T'` (a value `≥ T.n` marks a new label, with vertex `newv l'`);
* `pinv`, `rr`: the face of `T` and the rotation for each face of `T'` (a value `≥ #faces T` marks a new face, with
  dart `Dnew m'`).
`cluster_rel` builds the cluster `c'` of type `T'` from these tables. The conditions on the old faces are checked by
`decide` (through `tv`). Two uses:
* `rel_iso`: all labels and faces of `T'` are old and every face of `T` occurs; then `c'` has the face set of `c`,
  so `c' ∈ Π_f` if `c ∈ Π_f` (a relabelling of `c`; for example the mirror image of a symmetric type).
* `rel_ext_false`: every face of `T` occurs and one new face is not a face of `c`; then `c ∉ Π_f`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S3 L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertex of the label `l'` of `T'`: the vertex of `c` at the label `sinv[l']` of `T`, or `newv l'`. -/
noncomputable def phiI {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (sinv : List ℕ) (newv : ℕ → V)
    (l' : ℕ) : V :=
  if h : sinv.getD l' c.T.n < c.T.n then c.φ ⟨sinv.getD l' c.T.n, h⟩ else newv l'

/-- The dart of the face `m'` of `T'`: the dart of `c` at the face `pinv[m']` of `T` turned by `rr[m']`, or
`Dnew m'`. -/
noncomputable def dartI {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (pinv rr : List ℕ)
    (Dnew : ℕ → G.Dart) (m' : ℕ) : G.Dart :=
  if h : pinv.getD m' c.T.faces.length < c.T.faces.length then
    H.ρ.fdart (c.dart ⟨pinv.getD m' c.T.faces.length, h⟩) (rr.getD m' 0)
  else Dnew m'

theorem phiI_old {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (sinv : List ℕ) (newv : ℕ → V)
    (l' : ℕ) (v : Fin c.T.n) (h : sinv.getD l' c.T.n = v.val) : phiI c sinv newv l' = c.φ v := by
  unfold phiI
  rw [dif_pos (by rw [h]; exact v.isLt)]
  congr 1
  exact Fin.ext h

theorem phiI_new {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (sinv : List ℕ) (newv : ℕ → V)
    (l' : ℕ) (h : c.T.n ≤ sinv.getD l' c.T.n) : phiI c sinv newv l' = newv l' := by
  unfold phiI
  rw [dif_neg (by omega)]

theorem face_dartI_old {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (pinv rr : List ℕ)
    (Dnew : ℕ → G.Dart) (m' : ℕ) (h : pinv.getD m' c.T.faces.length < c.T.faces.length) :
    H.ρ.face (dartI c pinv rr Dnew m') = H.ρ.face (c.dart ⟨pinv.getD m' c.T.faces.length, h⟩) := by
  unfold dartI
  rw [dif_pos h, H.ρ.face_fdart]

theorem dartI_new {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (pinv rr : List ℕ)
    (Dnew : ℕ → G.Dart) (m' : ℕ) (h : c.T.faces.length ≤ pinv.getD m' c.T.faces.length) :
    dartI c pinv rr Dnew m' = Dnew m' := by
  unfold dartI
  rw [dif_neg (by omega)]

/-- **A cluster of type `T'` from relabelled data of `c`.** -/
theorem cluster_rel (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (T' : ClusterType)
    (hmem : T' ∈ orientedTypes) (sinv pinv rr : List ℕ) (newv : ℕ → V) (Dnew : ℕ → G.Dart)
    (d₀' : G.Dart) (hd₀' : H.ρ.face d₀' = f)
    (hsinj : ∀ a < T'.n, ∀ b < T'.n, sinv.getD a c.T.n < c.T.n →
      sinv.getD a c.T.n = sinv.getD b c.T.n → a = b)
    (hinjN : ∀ a < T'.n, ∀ b < T'.n, c.T.n ≤ sinv.getD a c.T.n →
      phiI c sinv newv a = phiI c sinv newv b → a = b)
    (hpath : ∀ i < T'.path.length, phiI c sinv newv (pathLab T' i) = H.ρ.fvert d₀' i)
    (hold : ∀ m' < T'.faces.length, pinv.getD m' c.T.faces.length < c.T.faces.length →
      faceLenOf T' m' = faceLenOf c.T (pinv.getD m' c.T.faces.length) ∧
      ∀ i < faceLenOf T' m', (tv c.T (pinv.getD m' c.T.faces.length) (i + rr.getD m' 0)).map Fin.val =
        some (sinv.getD (labOf T' m' i) c.T.n))
    (hDne : ∀ m' < T'.faces.length, c.T.faces.length ≤ pinv.getD m' c.T.faces.length →
      H.ρ.face (Dnew m') ≠ f)
    (hDlen : ∀ m' < T'.faces.length, c.T.faces.length ≤ pinv.getD m' c.T.faces.length →
      H.ρ.faceLen (H.ρ.face (Dnew m')) = faceLenOf T' m')
    (hDv : ∀ m' < T'.faces.length, c.T.faces.length ≤ pinv.getD m' c.T.faces.length →
      ∀ i < faceLenOf T' m', H.ρ.fvert (Dnew m') i = phiI c sinv newv (labOf T' m' i)) :
    ∃ c' : Cluster H f, c'.T = T' ∧ c'.d₀ = d₀' ∧
      ∀ g, g ∈ c'.faceSet ↔ ∃ m' < T'.faces.length, H.ρ.face (dartI c pinv rr Dnew m') = g := by
  refine ⟨{ T := T', mem := hmem, d₀ := d₀', face_d₀ := hd₀',
            φ := fun w => phiI c sinv newv w.val,
            inj := ?_, path_eq := ?_,
            dart := fun m => dartI c pinv rr Dnew m.val,
            dart_face_ne := ?_, dart_len := ?_, dart_vert := ?_ }, rfl, rfl, ?_⟩
  · -- injectivity
    intro a b hab
    change phiI c sinv newv a.val = phiI c sinv newv b.val at hab
    apply Fin.ext
    by_cases ha : sinv.getD a.val c.T.n < c.T.n
    · by_cases hb : sinv.getD b.val c.T.n < c.T.n
      · rw [phiI_old c sinv newv a.val ⟨_, ha⟩ rfl, phiI_old c sinv newv b.val ⟨_, hb⟩ rfl] at hab
        have h2 := congrArg Fin.val (c.inj hab)
        exact hsinj a.val a.isLt b.val b.isLt ha h2
      · exact (hinjN b.val b.isLt a.val a.isLt (by omega) hab.symm).symm
    · exact hinjN a.val a.isLt b.val b.isLt (by omega) hab
  · -- the path
    intro i
    change phiI c sinv newv (T'.path.get i).val = H.ρ.fvert d₀' i.val
    rw [← pathLab_get T' i]
    exact hpath i.val i.isLt
  · -- no face is `f`
    intro m
    change H.ρ.face (dartI c pinv rr Dnew m.val) ≠ f
    by_cases h : pinv.getD m.val c.T.faces.length < c.T.faces.length
    · rw [face_dartI_old c pinv rr Dnew m.val h]
      exact c.dart_face_ne _
    · rw [dartI_new c pinv rr Dnew m.val (by omega)]
      exact hDne m.val m.isLt (by omega)
  · -- the lengths
    intro m
    change H.ρ.faceLen (H.ρ.face (dartI c pinv rr Dnew m.val)) = (T'.faces.get m).length
    rw [← faceLenOf_get T' m]
    by_cases h : pinv.getD m.val c.T.faces.length < c.T.faces.length
    · rw [face_dartI_old c pinv rr Dnew m.val h, c.dart_len, ← faceLenOf_get c.T ⟨_, h⟩]
      exact ((hold m.val m.isLt h).1).symm
    · rw [dartI_new c pinv rr Dnew m.val (by omega)]
      exact hDlen m.val m.isLt (by omega)
  · -- the vertices of the faces
    intro m i
    change H.ρ.fvert (dartI c pinv rr Dnew m.val) i.val = phiI c sinv newv ((T'.faces.get m).get i).val
    rw [← labOf_get T' m i]
    have hi : i.val < faceLenOf T' m.val := by rw [faceLenOf_get]; exact i.isLt
    by_cases h : pinv.getD m.val c.T.faces.length < c.T.faces.length
    · have hv := (hold m.val m.isLt h).2 i.val hi
      unfold dartI
      rw [dif_pos h, H.ρ.fvert_fdart]
      cases htv : tv c.T (pinv.getD m.val c.T.faces.length) (i.val + rr.getD m.val 0) with
      | none => rw [htv] at hv; exact absurd hv (by simp)
      | some v =>
        rw [htv] at hv
        have hl : v.val = sinv.getD (labOf T' m.val i.val) c.T.n := by simpa using hv
        rw [L72.fvert_tv c _ h _ v htv, phiI_old c sinv newv _ v hl.symm]
    · rw [dartI_new c pinv rr Dnew m.val (by omega)]
      exact hDv m.val m.isLt (by omega) i.val hi
  · -- the face set
    intro g
    rw [Cluster.mem_faceSet_iff]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m.val, m.isLt, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, hm⟩, rfl⟩

/-- The path of `c` read in `T'`: the same dart `c.d₀` and the same path positions. -/
theorem rel_path_same {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (T' : ClusterType) (sinv : List ℕ)
    (newv : ℕ → V)
    (h : ∀ i < T'.path.length, i < c.T.path.length ∧ sinv.getD (pathLab T' i) c.T.n = pathLab c.T i) :
    ∀ i < T'.path.length, phiI c sinv newv (pathLab T' i) = H.ρ.fvert c.d₀ i := by
  intro i hi
  obtain ⟨hi', he⟩ := h i hi
  rw [phiI_old c sinv newv _ (c.T.path.get ⟨i, hi'⟩) (by rw [he, pathLab_get c.T ⟨i, hi'⟩])]
  exact c.path_eq ⟨i, hi'⟩

/-- The face set of the relabelled cluster contains the faces of `c` if every face of `T` occurs in `pinv`. -/
theorem rel_faceSet_sub {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (c' : Cluster H f) (T' : ClusterType)
    (pinv rr : List ℕ) (Dnew : ℕ → G.Dart)
    (hfs : ∀ g, g ∈ c'.faceSet ↔ ∃ m' < T'.faces.length, H.ρ.face (dartI c pinv rr Dnew m') = g)
    (hcov : ∀ m < c.T.faces.length, ∃ m' < T'.faces.length, pinv.getD m' c.T.faces.length = m) :
    c.faceSet ⊆ c'.faceSet := by
  intro g hg
  obtain ⟨m, rfl⟩ := (Cluster.mem_faceSet_iff c g).1 hg
  obtain ⟨m', hm', he⟩ := hcov m.val m.isLt
  refine (hfs _).2 ⟨m', hm', ?_⟩
  have h : pinv.getD m' c.T.faces.length < c.T.faces.length := by rw [he]; exact m.isLt
  rw [face_dartI_old c pinv rr Dnew m' h]
  have e : (⟨pinv.getD m' c.T.faces.length, h⟩ : Fin c.T.faces.length) = m := Fin.ext he
  rw [e]

/-- **A relabelling of `c` with the same faces lies in `Π_f`.** -/
theorem rel_iso (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f) (T' : ClusterType)
    (hmem : T' ∈ orientedTypes) (sinv pinv rr : List ℕ)
    (hsold : ∀ a < T'.n, sinv.getD a c.T.n < c.T.n)
    (hsinj : ∀ a < T'.n, ∀ b < T'.n, sinv.getD a c.T.n < c.T.n →
      sinv.getD a c.T.n = sinv.getD b c.T.n → a = b)
    (hpath : ∀ i < T'.path.length, i < c.T.path.length ∧ sinv.getD (pathLab T' i) c.T.n = pathLab c.T i)
    (hpold : ∀ m' < T'.faces.length, pinv.getD m' c.T.faces.length < c.T.faces.length)
    (hold : ∀ m' < T'.faces.length, pinv.getD m' c.T.faces.length < c.T.faces.length →
      faceLenOf T' m' = faceLenOf c.T (pinv.getD m' c.T.faces.length) ∧
      ∀ i < faceLenOf T' m', (tv c.T (pinv.getD m' c.T.faces.length) (i + rr.getD m' 0)).map Fin.val =
        some (sinv.getD (labOf T' m' i) c.T.n))
    (hcov : ∀ m < c.T.faces.length, ∃ m' < T'.faces.length, pinv.getD m' c.T.faces.length = m) :
    ∃ c' : Cluster H f, c'.T = T' ∧ c'.d₀ = c.d₀ ∧ c' ∈ PiF H f := by
  obtain ⟨c', hT', hd, hfs⟩ := cluster_rel H c T' hmem sinv pinv rr (fun _ => c.d₀.fst) (fun _ => c.d₀) c.d₀
    c.face_d₀ hsinj (fun a ha b hb hn => absurd (hsold a ha) (by omega))
    (rel_path_same c T' sinv _ hpath) hold
    (fun m' hm' hn => absurd (hpold m' hm') (by omega)) (fun m' hm' hn => absurd (hpold m' hm') (by omega))
    (fun m' hm' hn => absurd (hpold m' hm') (by omega))
  refine ⟨c', hT', hd, ?_⟩
  have hsub := rel_faceSet_sub c c' T' pinv rr (fun _ => c.d₀) hfs hcov
  have hsup : c'.faceSet ⊆ c.faceSet := by
    intro g hg
    obtain ⟨m', hm', rfl⟩ := (hfs g).1 hg
    rw [face_dartI_old c pinv rr _ m' (hpold m' hm')]
    exact c.face_dart_mem_faceSet _
  have heq : c'.faceSet = c.faceSet := Finset.Subset.antisymm hsup hsub
  have hc' : ∀ c'' : Cluster H f, c.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c.faceSet := hc
  show ∀ c'' : Cluster H f, c'.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c'.faceSet
  intro c'' h''
  rw [heq] at h'' ⊢
  exact hc' c'' h''

/-- **A relabelled extension by a face that is not a face of `c` contradicts `c ∈ Π_f`.** -/
theorem rel_ext_false (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f) (T' : ClusterType)
    (hmem : T' ∈ orientedTypes) (sinv pinv rr : List ℕ) (newv : ℕ → V) (Dnew : ℕ → G.Dart)
    (d₀' : G.Dart) (hd₀' : H.ρ.face d₀' = f)
    (hsinj : ∀ a < T'.n, ∀ b < T'.n, sinv.getD a c.T.n < c.T.n →
      sinv.getD a c.T.n = sinv.getD b c.T.n → a = b)
    (hinjN : ∀ a < T'.n, ∀ b < T'.n, c.T.n ≤ sinv.getD a c.T.n →
      phiI c sinv newv a = phiI c sinv newv b → a = b)
    (hpath : ∀ i < T'.path.length, phiI c sinv newv (pathLab T' i) = H.ρ.fvert d₀' i)
    (hold : ∀ m' < T'.faces.length, pinv.getD m' c.T.faces.length < c.T.faces.length →
      faceLenOf T' m' = faceLenOf c.T (pinv.getD m' c.T.faces.length) ∧
      ∀ i < faceLenOf T' m', (tv c.T (pinv.getD m' c.T.faces.length) (i + rr.getD m' 0)).map Fin.val =
        some (sinv.getD (labOf T' m' i) c.T.n))
    (hDne : ∀ m' < T'.faces.length, c.T.faces.length ≤ pinv.getD m' c.T.faces.length →
      H.ρ.face (Dnew m') ≠ f)
    (hDlen : ∀ m' < T'.faces.length, c.T.faces.length ≤ pinv.getD m' c.T.faces.length →
      H.ρ.faceLen (H.ρ.face (Dnew m')) = faceLenOf T' m')
    (hDv : ∀ m' < T'.faces.length, c.T.faces.length ≤ pinv.getD m' c.T.faces.length →
      ∀ i < faceLenOf T' m', H.ρ.fvert (Dnew m') i = phiI c sinv newv (labOf T' m' i))
    (hcov : ∀ m < c.T.faces.length, ∃ m' < T'.faces.length, pinv.getD m' c.T.faces.length = m)
    (m0 : ℕ) (hm0 : m0 < T'.faces.length) (hm0n : c.T.faces.length ≤ pinv.getD m0 c.T.faces.length)
    (hnew : H.ρ.face (Dnew m0) ∉ c.faceSet) : False := by
  obtain ⟨c', -, -, hfs⟩ := cluster_rel H c T' hmem sinv pinv rr newv Dnew d₀' hd₀' hsinj hinjN hpath hold
    hDne hDlen hDv
  have hsub := rel_faceSet_sub c c' T' pinv rr Dnew hfs hcov
  have hin : H.ρ.face (Dnew m0) ∈ c'.faceSet :=
    (hfs _).2 ⟨m0, hm0, by rw [dartI_new c pinv rr Dnew m0 hm0n]⟩
  exact not_ssubset_of_mem_piF (c' := c') hc (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hnew (by rw [h]; exact hin)⟩)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.cluster_rel
#print axioms Erdos64.Planar.Top.T54M.rel_iso
#print axioms Erdos64.Planar.Top.T54M.rel_ext_false
