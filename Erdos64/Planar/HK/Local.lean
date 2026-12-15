/-
Erdős Problem 64 for cubic planar graphs: local coordinates around a face.
-/
module

public import Erdos64.Core.Defs
public import Erdos64.Planar.Map.Cubic

/-!
# Local coordinates around a face

Fix a rotation system `ρ` and a dart `d₀`. Walking along the face of `d₀`:

* `ρ.fdart d₀ j = (⇑ρ.facePerm)^[j] d₀`: the `j`-th dart of the face;
* `ρ.fvert d₀ j = (ρ.fdart d₀ j).fst`: the `j`-th vertex; the `j`-th dart goes from the `j`-th
  vertex to the `(j + 1)`-th vertex (`RotationSystem.snd_fdart`);
* `ρ.nbr d₀ j = ρ.face (ρ.fdart d₀ j).symm`: the face on the other side of the `j`-th edge;
* `ρ.spoke d₀ j = ρ.rot (ρ.fdart d₀ j)`: for a cubic graph, the third dart at the `j`-th vertex.
  It lies on the face `ρ.nbr d₀ j` (`RotationSystem.face_spoke`), and its reverse lies on the face
  `ρ.nbr d₀ (j - 1)` (`RotationSystem.face_spoke_succ_symm`).

All these sequences have the period `ρ.faceLen (ρ.face d₀)` (`RotationSystem.fdart_add_faceLen`).
If the tails of the face are distinct, the vertices `ρ.fvert d₀ j` for `j < ρ.faceLen (ρ.face d₀)`
are distinct (`RotationSystem.fvert_injOn`), and the list `ρ.faceList d₀` of these vertices is a
cycle of `G` in the sense of `Erdos64.IsCyc` (`RotationSystem.isCyc_faceList`).
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset Function

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : RotationSystem G)

/-- The `j`-th dart of the face of `d₀`, counted from `d₀` along the face permutation. -/
def fdart (d₀ : G.Dart) (j : ℕ) : G.Dart := (⇑ρ.facePerm)^[j] d₀

/-- The `j`-th vertex of the face of `d₀`: the tail of its `j`-th dart. -/
def fvert (d₀ : G.Dart) (j : ℕ) : V := (ρ.fdart d₀ j).fst

/-- The face on the other side of the `j`-th edge of the face of `d₀`. -/
def nbr (d₀ : G.Dart) (j : ℕ) : ρ.Face := ρ.face (ρ.fdart d₀ j).symm

/-- The rotation of the `j`-th dart of the face of `d₀`. For a cubic graph this is the dart at the
`j`-th vertex that is not on the face (the spoke). -/
def spoke (d₀ : G.Dart) (j : ℕ) : G.Dart := ρ.rot (ρ.fdart d₀ j)

variable (d₀ : G.Dart)

@[simp] theorem fdart_zero : ρ.fdart d₀ 0 = d₀ := rfl

theorem fdart_succ (j : ℕ) : ρ.fdart d₀ (j + 1) = ρ.facePerm (ρ.fdart d₀ j) := by
  simp only [fdart, Function.iterate_succ_apply']

@[simp] theorem face_fdart (j : ℕ) : ρ.face (ρ.fdart d₀ j) = ρ.face d₀ :=
  ρ.face_facePerm_iterate j d₀

/-- The `j`-th dart goes from the `j`-th vertex to the `(j + 1)`-th vertex. -/
theorem snd_fdart (j : ℕ) : (ρ.fdart d₀ j).snd = ρ.fvert d₀ (j + 1) := by
  rw [fvert, fdart_succ, fst_facePerm]

/-- Consecutive vertices of a face are adjacent. -/
theorem adj_fvert_succ (j : ℕ) : G.Adj (ρ.fvert d₀ j) (ρ.fvert d₀ (j + 1)) := by
  rw [← snd_fdart]
  exact (ρ.fdart d₀ j).adj

/-- The edge of the `j`-th dart joins the `j`-th and the `(j + 1)`-th vertex. -/
theorem edge_fdart (j : ℕ) : (ρ.fdart d₀ j).edge = s(ρ.fvert d₀ j, ρ.fvert d₀ (j + 1)) := by
  rw [← snd_fdart]
  rfl

@[simp] theorem fst_spoke (j : ℕ) : (ρ.spoke d₀ j).fst = ρ.fvert d₀ j := ρ.fst_rot _

/-- The spoke at the `j`-th vertex lies on the face on the other side of the `j`-th edge. -/
theorem face_spoke (j : ℕ) : ρ.face (ρ.spoke d₀ j) = ρ.nbr d₀ j := ρ.face_rot _

section Finite

variable [Fintype V] [DecidableRel G.Adj]

/-- The darts of the face of `d₀` have the period `ρ.faceLen (ρ.face d₀)`. -/
theorem fdart_add_faceLen (j : ℕ) :
    ρ.fdart d₀ (j + ρ.faceLen (ρ.face d₀)) = ρ.fdart d₀ j := by
  rw [faceLen_face]
  exact Function.iterate_add_minimalPeriod_eq

theorem fdart_faceLen : ρ.fdart d₀ (ρ.faceLen (ρ.face d₀)) = d₀ := by
  simpa using ρ.fdart_add_faceLen d₀ 0

theorem fvert_add_faceLen (j : ℕ) :
    ρ.fvert d₀ (j + ρ.faceLen (ρ.face d₀)) = ρ.fvert d₀ j := by
  rw [fvert, fdart_add_faceLen, fvert]

theorem fvert_faceLen : ρ.fvert d₀ (ρ.faceLen (ρ.face d₀)) = ρ.fvert d₀ 0 := by
  simpa using ρ.fvert_add_faceLen d₀ 0

theorem faceLen_pos : 0 < ρ.faceLen (ρ.face d₀) := by
  rw [faceLen_face]
  exact minimalPeriod_perm_pos _ _

/-- Every dart of the face of `d₀` is one of the first `ρ.faceLen (ρ.face d₀)` darts. -/
theorem exists_fdart_eq {d : G.Dart} (hd : ρ.face d = ρ.face d₀) :
    ∃ j < ρ.faceLen (ρ.face d₀), ρ.fdart d₀ j = d := by
  have hsc : ρ.facePerm.SameCycle d₀ d := (ρ.face_eq_iff d₀ d).1 hd.symm
  obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
  refine ⟨i % ρ.faceLen (ρ.face d₀), Nat.mod_lt _ (ρ.faceLen_pos d₀), ?_⟩
  rw [fdart, faceLen_face, Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]

/-- Two of the first `ρ.faceLen (ρ.face d₀)` darts of a face are equal only if their indices are
equal. -/
theorem fdart_injOn {i j : ℕ} (hi : i < ρ.faceLen (ρ.face d₀)) (hj : j < ρ.faceLen (ρ.face d₀))
    (h : ρ.fdart d₀ i = ρ.fdart d₀ j) : i = j := by
  rw [faceLen_face] at hi hj
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

/-- If the tails of the face of `d₀` are distinct, its first `ρ.faceLen (ρ.face d₀)` vertices are
distinct. -/
theorem fvert_injOn (htd : ρ.TailsDistinct (ρ.face d₀)) {i j : ℕ}
    (hi : i < ρ.faceLen (ρ.face d₀)) (hj : j < ρ.faceLen (ρ.face d₀))
    (h : ρ.fvert d₀ i = ρ.fvert d₀ j) : i = j := by
  apply ρ.fdart_injOn d₀ hi hj
  exact htd _ (ρ.mem_darts.2 (ρ.face_fdart d₀ i)) _ (ρ.mem_darts.2 (ρ.face_fdart d₀ j)) h

/-- The vertices of the face of `d₀`, in the order of the face. -/
noncomputable def faceList : List V :=
  (List.range (ρ.faceLen (ρ.face d₀))).map (ρ.fvert d₀)

theorem length_faceList : (ρ.faceList d₀).length = ρ.faceLen (ρ.face d₀) := by
  simp [faceList]

theorem mem_faceList {x : V} :
    x ∈ ρ.faceList d₀ ↔ ∃ j < ρ.faceLen (ρ.face d₀), ρ.fvert d₀ j = x := by
  simp [faceList]

/-- The list `g a, g (a + 1), …, g (a + n - 1)` is a path for `r` if each `g j` is related to
`g (j + 1)`. -/
theorem isPath_map_range' {α : Type*} (r : α → α → Prop) (g : ℕ → α)
    (hg : ∀ j, r (g j) (g (j + 1))) : ∀ a n : ℕ, Erdos64.IsPath r ((List.range' a n).map g)
  | _, 0 => by simp [Erdos64.IsPath]
  | _, 1 => by simp [Erdos64.IsPath]
  | a, n + 2 => by
    have ih := isPath_map_range' r g hg (a + 1) (n + 1)
    rw [List.range'_succ, List.map_cons] at ih
    rw [List.range'_succ, List.map_cons, List.range'_succ, List.map_cons]
    exact ⟨hg a, ih⟩

/-- The list `g 0, …, g (n - 1)` is a path for `r` if each `g j` is related to `g (j + 1)`. -/
theorem isPath_map_range {α : Type*} (r : α → α → Prop) (g : ℕ → α)
    (hg : ∀ j, r (g j) (g (j + 1))) (n : ℕ) : Erdos64.IsPath r ((List.range n).map g) := by
  rw [List.range_eq_range']
  exact isPath_map_range' r g hg 0 n

/-- A face whose tails are distinct, of length at least `3`, is a cycle of `G`. -/
theorem isCyc_faceList (htd : ρ.TailsDistinct (ρ.face d₀))
    (h3 : 3 ≤ ρ.faceLen (ρ.face d₀)) : Erdos64.IsCyc G.Adj (ρ.faceList d₀) := by
  refine ⟨by rw [length_faceList]; exact h3, ?_, ?_, ?_⟩
  · rw [faceList, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    exact ρ.fvert_injOn d₀ htd (List.mem_range.1 hi) (List.mem_range.1 hj) hij
  · exact isPath_map_range G.Adj (ρ.fvert d₀) (ρ.adj_fvert_succ d₀) _
  · intro a b ha hb
    obtain ⟨m, hm⟩ : ∃ m, ρ.faceLen (ρ.face d₀) = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (ρ.faceLen_pos d₀)).symm⟩
    have ha' : a = ρ.fvert d₀ 0 := by
      rw [faceList, hm, List.range_succ_eq_map] at ha
      simpa using ha.symm
    have hb' : b = ρ.fvert d₀ m := by
      rw [faceList, hm, List.range_succ] at hb
      simpa using hb.symm
    subst ha' hb'
    have := ρ.adj_fvert_succ d₀ m
    rwa [← hm, fvert_faceLen] at this

end Finite

section Cubic

variable [Fintype V] [DecidableRel G.Adj]

/-- For a cubic graph: the reverse of the spoke at the `(j + 1)`-th vertex lies on the face on the
other side of the `j`-th edge. -/
theorem face_spoke_succ_symm (hreg : G.IsRegularOfDegree 3) (j : ℕ) :
    ρ.face (ρ.spoke d₀ (j + 1)).symm = ρ.nbr d₀ j := by
  have h : ρ.rot (ρ.spoke d₀ (j + 1)) = (ρ.fdart d₀ j).symm := by
    rw [spoke, fdart_succ, facePerm_apply, ρ.rot_rot_rot hreg]
  rw [nbr, ← h, ← facePerm_symm_apply, face_facePerm]

end Cubic

end RotationSystem

end Erdos64.Planar
