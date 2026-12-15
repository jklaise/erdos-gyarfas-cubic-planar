/-
Erdős Problem 64 for cubic planar graphs: a single 5-face across an edge of `f` is a cluster of the type `(5)`
(Track LGI).
-/
module

public import Erdos64.Planar.HK.S3.ClusterExample

/-!
# The one-face cluster of type `(5)`

`lgi_exists_cluster_five` is the analogue of `exists_cluster_three` (`ClusterExample.lean`) for a 5-face: if the face
across the first edge of the dart `d₀` has length `5`, it is a cluster of the face of `d₀` of the type `hk03 = (5)`,
with start dart `d₀` and face set `{nbr d₀ 0}`. The type `hk03` has the face `[4, 3, 2, 1, 0]` and the path `[0, 1]`.
With `dm = (fdart d₀ 0).symm` (a dart of the 5-face), the map is `![fvert dm 1, fvert dm 0, fvert dm 4, fvert dm 3,
fvert dm 2]` and the face dart is `fdart dm 2`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **A single 5-face** adjacent to `f` across the first edge of `d₀` is a cluster of the type `(5)`. -/
theorem lgi_exists_cluster_five (H : HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 5) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk03 ∧ c.d₀ = d₀ ∧ c.faceSet = {H.ρ.nbr d₀ 0} := by
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  have hfm : H.ρ.nbr d₀ 0 = H.ρ.face dm := by rw [hdm]; rfl
  rw [hfm] at h5 ⊢
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 5 := h5
  have h0 : H.ρ.fvert dm 0 = H.ρ.fvert d₀ 1 := by
    rw [hdm]; exact H.ρ.fvert_symm_zero d₀ 0
  have h1 : H.ρ.fvert dm 1 = H.ρ.fvert d₀ 0 := by
    rw [hdm]; exact H.ρ.fvert_symm_one d₀ 0
  have hne : H.ρ.face d₀ ≠ H.ρ.face dm := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 0)
    rw [H.ρ.face_fdart] at h
    rw [hdm]
    exact h
  have hd : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → H.ρ.fvert dm i ≠ H.ρ.fvert dm j :=
    fun i j hi hj hij => ne_fvert (H := H) dm 5 hlen hi hj hij
  refine ⟨{ T := hk03
            mem := by simp [orientedTypes, typeList]
            d₀ := d₀
            face_d₀ := rfl
            φ := ![H.ρ.fvert dm 1, H.ρ.fvert dm 0, H.ρ.fvert dm 4, H.ρ.fvert dm 3, H.ρ.fvert dm 2]
            inj := ?_
            path_eq := ?_
            dart := fun _ => H.ρ.fdart dm 2
            dart_face_ne := ?_
            dart_len := ?_
            dart_vert := ?_ }, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij (hd 1 0 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 1 4 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 1 3 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 1 2 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 0 1 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 0 4 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 0 3 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 0 2 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 4 1 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 4 0 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 4 3 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 4 2 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 3 1 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 3 0 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 3 4 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 3 2 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 2 1 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 2 0 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 2 4 (by norm_num) (by norm_num) (by norm_num))
      | exact absurd hij (hd 2 3 (by norm_num) (by norm_num) (by norm_num))
  · intro i
    fin_cases i
    · exact h1
    · exact h0
  · intro m
    rw [H.ρ.face_fdart]
    exact hne.symm
  · intro m
    rw [H.ρ.face_fdart, hlen]
    fin_cases m
    rfl
  · intro m i
    fin_cases m
    fin_cases i
    · exact H.ρ.fvert_fdart dm 2 0
    · exact H.ρ.fvert_fdart dm 2 1
    · exact H.ρ.fvert_fdart dm 2 2
    · change H.ρ.fvert (H.ρ.fdart dm 2) 3 = H.ρ.fvert dm 0
      rw [H.ρ.fvert_fdart]
      exact H.ρ.fvert_add_len dm 5 hlen 0
    · change H.ρ.fvert (H.ρ.fdart dm 2) 4 = H.ρ.fvert dm 1
      rw [H.ρ.fvert_fdart]
      exact H.ρ.fvert_add_len dm 5 hlen 1
  · change Finset.univ.image (fun _ : Fin hk03.faces.length => H.ρ.face (H.ρ.fdart dm 2)) =
      {H.ρ.face dm}
    rw [Finset.image_const ⟨⟨0, by decide⟩, Finset.mem_univ _⟩, H.ρ.face_fdart]

#print axioms lgi_exists_cluster_five

end Erdos64.Planar.HK.S3
