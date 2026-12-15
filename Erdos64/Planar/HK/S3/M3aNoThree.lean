/-
Erdős Problem 64 for cubic planar graphs: no 3-face at a vertex of `f` off the paths (part (a) of the named input
M-3, agent M2).
-/
module

public import Erdos64.Planar.HK.S3.M2ChainCore
public import Erdos64.Planar.HK.S3.ClusterExample

/-!
# M-3 (a): no 3-face at an off-path vertex

At the vertex `v = d.fst` of `f` (`d` a dart of `f`) the two faces other than `f` are `face (rot d)` (the face across
`d`, `face_rot`) and `face (rot (rot d))` (the face across the dart `(rot (rot d)).symm` of `f`, which ends at `v`,
`face_rot_rot_symm`). A 3-face across a dart `e` of `f` in `F(c)` puts both ends of `e` on `P(c)` (`m3a_ends_on_path`,
from the M-2 core `m2_core`). So:
* `m3a_three_on_path` (cluster form): a 3-face at `v` in `F(c)` puts `v` on `P(c)`, for any cluster `c` of `f`;
* `m3a_no_three` (`Π_f` form, the hypothesis `ha` of `hvs_of_no_three_and_no_link` with `Π_f` in place of `R`):
  a vertex of `f` on no path of a cluster of `Π_f` lies on no 3-face. The 3-face is a cluster of the type `(3)`
  (`exists_cluster_three`) under a cluster of `Π_f` (`exists_mem_piF`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Both ends of a dart `e` of `f` (`|f| ≥ 4`) with a 3-face across it in `F(c)` are path vertices of `c`. -/
theorem m3a_ends_on_path {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    {e : G.Dart} (hef : H.ρ.face e = f) (h3 : H.ρ.faceLen (H.ρ.face e.symm) = 3)
    (hg : H.ρ.face e.symm ∈ c.faceSet) : e.fst ∈ c.pathVerts ∧ e.snd ∈ c.pathVerts := by
  obtain ⟨i, hi, he⟩ := m2_core c h4 hef hg (Or.inl h3)
  have hP : ∀ k (hk : k < c.T.path.length), H.ρ.fvert c.d₀ k ∈ c.pathVerts := by
    intro k hk
    have hm : c.φ (c.T.path.get ⟨k, hk⟩) ∈ c.T.path.map c.φ :=
      List.mem_map.2 ⟨_, List.mem_iff_get.2 ⟨⟨k, hk⟩, rfl⟩, rfl⟩
    rw [c.path_eq ⟨k, hk⟩] at hm
    exact hm
  have h1 : e.fst = H.ρ.fvert c.d₀ i := congrArg (fun x : G.Dart => x.fst) he
  have h2 : e.snd = H.ρ.fvert c.d₀ (i + 1) :=
    (congrArg (fun x : G.Dart => x.snd) he).trans (H.ρ.snd_fdart c.d₀ i)
  rw [h1, h2]
  exact ⟨hP i (by omega), hP (i + 1) hi⟩

/-- **M-3 (a), cluster form.** Let `d` be a dart of `f` (`|f| ≥ 4`) and `c` a cluster of `f`. A 3-face at `d.fst`
other than `f` that lies in `F(c)` puts `d.fst` on the path of `c`. -/
theorem m3a_three_on_path {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    {d : G.Dart} (hd : H.ρ.face d = f) :
    (H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) = 3 → H.ρ.face (H.ρ.rot d) ∈ c.faceSet → d.fst ∈ c.pathVerts) ∧
      (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 3 → H.ρ.face (H.ρ.rot (H.ρ.rot d)) ∈ c.faceSet →
        d.fst ∈ c.pathVerts) := by
  constructor
  · intro h3 hg
    rw [H.ρ.face_rot] at h3 hg
    exact (m3a_ends_on_path c h4 hd h3 hg).1
  · intro h3 hg
    have he : H.ρ.face (H.ρ.rot (H.ρ.rot d)).symm = f := (H.ρ.face_rot_rot_symm H.cubic d).trans hd
    have hs : (H.ρ.rot (H.ρ.rot d)).symm.snd = d.fst := by
      show (H.ρ.rot (H.ρ.rot d)).fst = d.fst
      rw [H.ρ.fst_rot, H.ρ.fst_rot]
    have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d)).symm.symm) = 3 := by
      rw [Dart.symm_symm]
      exact h3
    have hg' : H.ρ.face (H.ρ.rot (H.ρ.rot d)).symm.symm ∈ c.faceSet := by
      rw [Dart.symm_symm]
      exact hg
    have h5 := (m3a_ends_on_path c h4 he h3' hg').2
    rw [hs] at h5
    exact h5

/-- **M-3 (a), `Π_f` form.** A vertex of `f` (`|f| ≥ 4`) on no path of a cluster of `Π_f` lies on no 3-face. -/
theorem m3a_no_three (H : HK.HKData G) (d₀ : G.Dart) (h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀)) (d : G.Dart)
    (hd : H.ρ.face d = H.ρ.face d₀) (hoff : ∀ c ∈ PiF H (H.ρ.face d₀), d.fst ∉ c.pathVerts) :
    H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) ≠ 3 ∧ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 3 := by
  -- a 3-face across a dart `e` of `f` lies in `F(c)` for some `c ∈ Π_f`
  have hcov : ∀ e : G.Dart, H.ρ.face e = H.ρ.face d₀ → H.ρ.faceLen (H.ρ.face e.symm) = 3 →
      ∃ c ∈ PiF H (H.ρ.face d₀), H.ρ.face e.symm ∈ c.faceSet := by
    intro e he h3
    have hnbr : H.ρ.nbr e 0 = H.ρ.face e.symm := by
      unfold RotationSystem.nbr
      rw [H.ρ.fdart_zero]
    obtain ⟨c, -, hfs⟩ := exists_cluster_three H e (by rw [hnbr]; exact h3)
    obtain ⟨c', hc', hsub⟩ := exists_mem_piF H (H.ρ.face e) c
    rw [← he]
    exact ⟨c', hc', hsub (by rw [hfs, hnbr]; exact Finset.mem_singleton_self _)⟩
  constructor
  · intro h3
    have h3' : H.ρ.faceLen (H.ρ.face d.symm) = 3 := by
      rw [← H.ρ.face_rot]
      exact h3
    obtain ⟨c, hc, hg⟩ := hcov d hd h3'
    exact hoff c hc ((m3a_three_on_path c h4 hd).1 h3 (by rw [H.ρ.face_rot]; exact hg))
  · intro h3
    have he : H.ρ.face (H.ρ.rot (H.ρ.rot d)).symm = H.ρ.face d₀ :=
      (H.ρ.face_rot_rot_symm H.cubic d).trans hd
    have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d)).symm.symm) = 3 := by
      rw [Dart.symm_symm]
      exact h3
    obtain ⟨c, hc, hg⟩ := hcov _ he h3'
    rw [Dart.symm_symm] at hg
    exact hoff c hc ((m3a_three_on_path c h4 hd).2 h3 hg)

#print axioms m3a_ends_on_path
#print axioms m3a_three_on_path
#print axioms m3a_no_three

end Erdos64.Planar.HK.S3.Tree
