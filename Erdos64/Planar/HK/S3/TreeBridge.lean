/-
Erdős Problem 64 for cubic planar graphs: the overlap hypothesis of 3.4(1) (Track S3T).
-/
module

public import Erdos64.Planar.HK.S3.TreeAllL
public import Erdos64.Planar.HK.S3.TreeNo1_21

/-!
# The overlap bridge

The hypothesis of Lemma 3.4(1) is that the paths of two clusters share a vertex of `f`. This file
turns that hypothesis into a placement `a` of `c2` relative to `c1`, and then into the explicit list
of placements used by the final theorems.

* `overlap_placement`: a common path vertex gives `i < m2`, `j < m1` with `(a + i) % L = j`.
* `overlap_list_9`: for `L = 9` and paths of lengths `2` and `3`, the placements are `0, 1, 7, 8`.
* `no_pair_1_21_hov`: key 1 against key 21 on a face of length `9`. The overlap hypothesis is the
  only placement input. No explicit placement list is needed.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertex `i` of the dart `fdart d a` is the vertex `i + a` of `d`. -/
theorem fvert_fdart_shift (H : HK.HKData G) (d : G.Dart) (a i : ℕ) :
    H.ρ.fvert (H.ρ.fdart d a) i = H.ρ.fvert d (i + a) := by
  unfold RotationSystem.fvert
  rw [fdart_fdart H d a i]

/-- A common vertex of the paths of two clusters on `f` gives a placement: the path vertex `i` of
`c2` and the path vertex `j` of `c1` satisfy `(a + i) % L = j`. -/
theorem overlap_placement (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hm1 : c1.T.path.length ≤ L)
    (hov : ∃ v, v ∈ c1.pathVerts ∧ v ∈ c2.pathVerts) :
    ∃ i, i < c2.T.path.length ∧ ∃ j, j < c1.T.path.length ∧ (a + i) % L = j := by
  obtain ⟨v, hv1, hv2⟩ := hov
  unfold Cluster.pathVerts at hv1 hv2
  obtain ⟨x, hx, h1⟩ := List.mem_map.1 hv1
  obtain ⟨y, hy, h2⟩ := List.mem_map.1 hv2
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hy
  have hjv : H.ρ.fvert c1.d₀ j = v := by
    rw [← c1.path_eq j]
    exact h1
  have hiv : H.ρ.fvert c1.d₀ (i + a) = v := by
    rw [← fvert_fdart_shift H c1.d₀ a i, ← hd, ← c2.path_eq i]
    exact h2
  have hL0 : H.ρ.faceLen (H.ρ.face c1.d₀) = L := by rw [c1.face_d₀, hL]
  have hjL : (j : ℕ) < H.ρ.faceLen (H.ρ.face c1.d₀) := by
    rw [hL0]
    have : (j : ℕ) < c1.T.path.length := j.isLt
    omega
  have hLpos : 0 < H.ρ.faceLen (H.ρ.face c1.d₀) := by omega
  have hmod : (i + a) % H.ρ.faceLen (H.ρ.face c1.d₀) < H.ρ.faceLen (H.ρ.face c1.d₀) :=
    Nat.mod_lt _ hLpos
  have hfv : H.ρ.fvert c1.d₀ j = H.ρ.fvert c1.d₀ ((i + a) % H.ρ.faceLen (H.ρ.face c1.d₀)) := by
    rw [hjv, ← fvert_mod_faceLen H c1.d₀ (i + a), hiv]
  have heq := H.ρ.fvert_injOn c1.d₀ (H.faceCycle _) hjL hmod hfv
  refine ⟨i, i.isLt, j, j.isLt, ?_⟩
  rw [hL0] at heq
  rw [Nat.add_comm a]
  exact heq.symm

/-- For `L = 9`, the placements of a common path vertex for paths of lengths `2` and `3`. -/
theorem overlap_list_9 : ∀ a : ℕ, a < 9 → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 2 →
    (a + i) % 9 = j → a = 0 ∨ a = 1 ∨ a = 7 ∨ a = 8 := by
  intro a ha i hi j hj h
  interval_cases a <;> interval_cases i <;> interval_cases j <;> simp_all

/-- Key 1 against key 21 on a face of length `9`, with the overlap hypothesis of 3.4(1) in place of
an explicit placement. -/
theorem no_pair_1_21_hov (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (h1 : c1.T = hk01) (h2 : c2.T = hk21) (hL : H.ρ.faceLen f = 9)
    (hov : ∃ v, v ∈ c1.pathVerts ∧ v ∈ c2.pathVerts) (hPi : c1 ∈ PiF H f) : False := by
  have hface : H.ρ.face c2.d₀ = H.ρ.face c1.d₀ := by rw [c2.face_d₀, c1.face_d₀]
  obtain ⟨a, ha, hd⟩ := H.ρ.exists_fdart_eq c1.d₀ hface
  have hL' : H.ρ.faceLen (H.ρ.face c1.d₀) = 9 := by rw [c1.face_d₀, hL]
  rw [hL'] at ha
  have hd' : c2.d₀ = H.ρ.fdart c1.d₀ a := hd.symm
  have hp1 : hk01.path.length = 2 := by decide
  have hp2 : hk21.path.length = 3 := by decide
  have hm1 : c1.T.path.length ≤ 9 := by rw [h1, hp1]; omega
  obtain ⟨i, hi, j, hj, hij⟩ := overlap_placement H c1 c2 9 a hL hd' hm1 hov
  rw [h2, hp2] at hi
  rw [h1, hp1] at hj
  have hA := overlap_list_9 a ha i hi j hj hij
  have hmem : a ∈ [0, 1, 7, 8] := by
    rcases hA with h | h | h | h <;> simp [h]
  exact no_pair_1_21 H c1 c2 h1 h2 hL a ha hmem hPi hd'

end Erdos64.Planar.HK.S3.Tree
