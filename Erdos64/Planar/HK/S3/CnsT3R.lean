/-
Erdős Problem 64 for cubic planar graphs: the one-face cluster `{T3R'}` of the (27,27) replacement
is a cluster of type `(3)` with a prescribed start dart (agent CNS).
-/
module

public import Erdos64.Planar.HK.S3.ClusterExample
public import Erdos64.Planar.HK.S5.BookCluster

/-!
# The replacement cluster `{T3R'}` (M27 report, sections 4 and 10)

The M27 replacement `R' = Π_f - c2 + {T3R'}` uses the 3-face `T3R'` on the first path edge of the
key-27 cluster `c2` as a one-face cluster. This file decides item (a) of the coordinator's task 2:

* `cns_cluster_three_at`: a 3-face across the first edge of a dart `d₀` of `f` is a cluster of `f`
  of the type `hk01 = tdxKeyT 1 false`, with start dart `d₀` and face set `{nbr d₀ 0}` (a copy of
  `exists_cluster_three` that also records the start dart).
* `cns_chf_two`: the charge `chf` of a cluster with a path of two vertices is the two vertex parts at
  `d₀` and the edge part of the first edge. So `chf {T3R'}` only depends on `c2.d₀`.

Such a cluster is not in `Π_f` when `c2` is (its face set is a proper subset of `F(c2)`), so the
family of the face bound is not a subset of `Π_f`. `LargeInputs` and `LargeInputsR` do not ask for
that, so their statements need no change.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Item (a).** A single 3-face across the first edge of the dart `d₀` is a cluster of the face of
`d₀` of the type `(3)`, with start dart `d₀`. -/
theorem cns_cluster_three_at (H : HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 3) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk01 ∧ c.d₀ = d₀ ∧ c.faceSet = {H.ρ.nbr d₀ 0} := by
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  have hfm : H.ρ.nbr d₀ 0 = H.ρ.face dm := by rw [hdm]; rfl
  rw [hfm] at h3 ⊢
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 3 := h3
  have h0 : H.ρ.fvert dm 0 = H.ρ.fvert d₀ 1 := by
    rw [hdm]; exact H.ρ.fvert_symm_zero d₀ 0
  have h1 : H.ρ.fvert dm 1 = H.ρ.fvert d₀ 0 := by
    rw [hdm]; exact H.ρ.fvert_symm_one d₀ 0
  have hne : H.ρ.face d₀ ≠ H.ρ.face dm := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 0)
    rw [H.ρ.face_fdart] at h
    rw [hdm]
    exact h
  have hf3 : 3 ≤ H.ρ.faceLen (H.ρ.face d₀) := H.three_le_faceLen _
  have hA : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 :=
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hz0 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 0 := by
    rw [← h1]
    exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
  have hz1 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 1 := by
    rw [← h0]
    exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num)
  refine ⟨{ T := hk01
            mem := by simp [orientedTypes, typeList]
            d₀ := d₀
            face_d₀ := rfl
            φ := ![H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert dm 2]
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
      | exact absurd hij hA
      | exact absurd hij hA.symm
      | exact absurd hij hz0
      | exact absurd hij hz0.symm
      | exact absurd hij hz1
      | exact absurd hij hz1.symm
  · intro i
    fin_cases i <;> rfl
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
    · change H.ρ.fvert (H.ρ.fdart dm 2) 1 = H.ρ.fvert d₀ 1
      rw [H.ρ.fvert_fdart]
      exact (H.ρ.fvert_add_len dm 3 hlen 0).trans h0
    · change H.ρ.fvert (H.ρ.fdart dm 2) 2 = H.ρ.fvert d₀ 0
      rw [H.ρ.fvert_fdart]
      exact (H.ρ.fvert_add_len dm 3 hlen 1).trans h1
  · change Finset.univ.image (fun _ : Fin hk01.faces.length => H.ρ.face (H.ρ.fdart dm 2)) =
      {H.ρ.face dm}
    rw [Finset.image_const ⟨⟨0, by decide⟩, Finset.mem_univ _⟩, H.ρ.face_fdart]

/-- The path of the type `(3)` has two vertices. -/
theorem cns_hk01_path_length : hk01.path.length = 2 := rfl

/-- The charge of a cluster whose path has two vertices: the two vertex parts at its start dart and
the edge part of its first edge. -/
theorem cns_chf_two (H : HKData G) {f : H.ρ.Face} (c : Cluster H f) (hl : c.T.path.length = 2) :
    HK.S5.chf H c =
      (HK.S5.ownAmt H (H.ρ.fdart c.d₀ 0) + HK.S5.lnk H (H.ρ.spoke c.d₀ 0).symm) +
        (HK.S5.ownAmt H (H.ρ.fdart c.d₀ 1) + HK.S5.lnk H (H.ρ.spoke c.d₀ 1).symm) +
        HK.S5.dir H (H.ρ.fdart c.d₀ 0).symm := by
  unfold HK.S5.chf
  rw [hl]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

#print axioms cns_cluster_three_at
#print axioms cns_chf_two

end Erdos64.Planar.HK.S3
