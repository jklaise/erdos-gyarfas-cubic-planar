/-
Erdős Problem 64 for cubic planar graphs. Track M, target M1: the local structure of the rotation
of a cubic graph.
-/
module

public import Erdos64.Planar.Map.Basic

/-!
# Cubic rotation systems: the three darts at a vertex

Let `ρ : Erdos64.Planar.RotationSystem G` and `hreg : G.IsRegularOfDegree 3`. The rotation `ρ.rot`
cycles through the darts with a given tail, and there are three of them. So:

* `RotationSystem.rot_iterate_three`: `(⇑ρ.rot)^[3] d = d`, i.e. `ρ.rot (ρ.rot (ρ.rot d)) = d`.
* `RotationSystem.rot_iterate_ne`, `RotationSystem.rot_ne_self`, `RotationSystem.rot_rot_ne_self`,
  `RotationSystem.rot_ne_rot_rot`: the three darts `d`, `ρ.rot d`, `ρ.rot (ρ.rot d)` are distinct.
* `RotationSystem.eq_or_eq_rot_or_eq_rot_rot`: a dart with the tail of `d` is one of these three.
* `RotationSystem.eq_rot_or_eq_rot_of_fst_eq`: two different darts with the same tail: one is the
  rotation of the other.
* `RotationSystem.exists_dart_faces`: two different faces that both contain a dart with tail `x`
  are the two faces of one edge at `x`: there is a dart `d` with tail `x` such that `{ρ.face d,
  ρ.face d.symm}` are the two faces.
* `RotationSystem.three_le_faceLen`: every face of a cubic rotation system has length at least `3`.

The period of the rotation at `d` is the degree of the tail of `d`
(`RotationSystem.minimalPeriod_rot`), which is the cardinality of the orbit of `d`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset Function

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : RotationSystem G)

/-- The rotation keeps the tail of a dart, also after any number of iterations. -/
theorem fst_rot_iterate (n : ℕ) (d : G.Dart) : ((⇑ρ.rot)^[n] d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ρ.fst_rot, ih]

section Finite

variable [Fintype V] [DecidableRel G.Adj]

/-- Darts in one cycle of the rotation have the same tail. -/
theorem fst_of_sameCycle_rot {d e : G.Dart} (h : ρ.rot.SameCycle d e) : e.fst = d.fst := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn, ← Equiv.Perm.iterate_eq_pow]
  exact fst_rot_iterate ρ n d

/-- The minimal period of the rotation at a dart is the degree of its tail: the darts with the same
tail form the orbit of the dart under the rotation. -/
theorem minimalPeriod_rot (d : G.Dart) : minimalPeriod (⇑ρ.rot) d = G.degree d.fst := by
  classical
  rw [← dart_fst_fiber_card_eq_degree]
  symm
  apply card_eq_minimalPeriod_of_mem_iff
  intro e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun he => ρ.sameCycle_of_fst_eq d e he.symm, fun hs => fst_of_sameCycle_rot ρ hs⟩

/-- In a cubic graph the rotation has minimal period `3` at every dart. -/
theorem minimalPeriod_rot_of_cubic (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    minimalPeriod (⇑ρ.rot) d = 3 := by
  rw [minimalPeriod_rot ρ d, hreg d.fst]

/-- In a cubic graph, `(⇑ρ.rot)^[3] d = d`: the rotation has period `3` at every dart. -/
theorem rot_iterate_three (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    (⇑ρ.rot)^[3] d = d := by
  have h : (⇑ρ.rot)^[minimalPeriod (⇑ρ.rot) d] d = d := Function.iterate_minimalPeriod
  rwa [minimalPeriod_rot_of_cubic ρ hreg d] at h

/-- In a cubic graph, `ρ.rot (ρ.rot (ρ.rot d)) = d`. -/
theorem rot_rot_rot (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    ρ.rot (ρ.rot (ρ.rot d)) = d :=
  rot_iterate_three ρ hreg d

/-- The darts `(⇑ρ.rot)^[i] d` for `i < 3` are pairwise distinct in a cubic graph. -/
theorem rot_iterate_injOn (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    Set.InjOn (fun i => (⇑ρ.rot)^[i] d) (Set.Iio 3) := by
  have h := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑ρ.rot) (x := d)
  rwa [minimalPeriod_rot_of_cubic ρ hreg d] at h

/-- In a cubic graph, `(⇑ρ.rot)^[k] d ≠ d` for `0 < k < 3`. -/
theorem rot_iterate_ne (hreg : G.IsRegularOfDegree 3) (d : G.Dart) {k : ℕ} (hk : 0 < k)
    (hk3 : k < 3) : (⇑ρ.rot)^[k] d ≠ d := by
  intro h
  have hper : IsPeriodicPt (⇑ρ.rot) k d := h
  have hle := hper.minimalPeriod_le hk
  rw [minimalPeriod_rot_of_cubic ρ hreg d] at hle
  omega

/-- In a cubic graph, the three darts `d`, `ρ.rot d`, `ρ.rot (ρ.rot d)` with the same tail are
distinct. -/
theorem rot_ne_self (hreg : G.IsRegularOfDegree 3) (d : G.Dart) : ρ.rot d ≠ d := by
  simpa using rot_iterate_ne ρ hreg d (k := 1) one_pos (by norm_num)

/-- In a cubic graph, the rotation of the rotation of `d` is not `d`. -/
theorem rot_rot_ne_self (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    ρ.rot (ρ.rot d) ≠ d :=
  rot_iterate_ne ρ hreg d (k := 2) (by norm_num) (by norm_num)

/-- In a cubic graph, `ρ.rot d` and `ρ.rot (ρ.rot d)` are different darts. -/
theorem rot_ne_rot_rot (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    ρ.rot d ≠ ρ.rot (ρ.rot d) := by
  intro h
  exact rot_ne_self ρ hreg d (ρ.rot.injective h).symm

/-- A dart with the same tail as `d` is `d`, `ρ.rot d` or `ρ.rot (ρ.rot d)`, in a cubic graph. -/
theorem eq_or_eq_rot_or_eq_rot_rot (hreg : G.IsRegularOfDegree 3) (d e : G.Dart)
    (h : e.fst = d.fst) : e = d ∨ e = ρ.rot d ∨ e = ρ.rot (ρ.rot d) := by
  obtain ⟨n, hn⟩ := (ρ.sameCycle_of_fst_eq d e h.symm).exists_nat_pow_eq
  have hper : IsPeriodicPt (⇑ρ.rot) 3 d := rot_iterate_three ρ hreg d
  have hmod : (⇑ρ.rot)^[n % 3] d = e := by
    rw [hper.iterate_mod_apply, Equiv.Perm.iterate_eq_pow]
    exact hn
  obtain h0 | h1 | h2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  · left
    rw [h0] at hmod
    exact hmod.symm
  · right; left
    rw [h1] at hmod
    exact hmod.symm
  · right; right
    rw [h2] at hmod
    exact hmod.symm

/-- Two different darts `e ≠ d` with the same tail in a cubic graph: one of them is the rotation of
the other. -/
theorem eq_rot_or_eq_rot_of_fst_eq (hreg : G.IsRegularOfDegree 3) (d e : G.Dart)
    (h : e.fst = d.fst) (hne : e ≠ d) : e = ρ.rot d ∨ d = ρ.rot e := by
  rcases eq_or_eq_rot_or_eq_rot_rot ρ hreg d e h with h0 | h1 | h2
  · exact absurd h0 hne
  · exact Or.inl h1
  · exact Or.inr (by rw [h2, rot_rot_rot ρ hreg])

/-- Two different faces `ρ.face a ≠ ρ.face b` that contain darts `a` and `b` with the same tail `x`
are the two faces of one dart `d` with tail `x`: `{ρ.face d, ρ.face d.symm} = {ρ.face a, ρ.face b}`
in a cubic graph. -/
theorem exists_dart_faces (hreg : G.IsRegularOfDegree 3) (a b : G.Dart) (hab : a.fst = b.fst)
    (hf : ρ.face a ≠ ρ.face b) :
    ∃ d : G.Dart, d.fst = a.fst ∧
      ((ρ.face d = ρ.face a ∧ ρ.face d.symm = ρ.face b) ∨
        (ρ.face d = ρ.face b ∧ ρ.face d.symm = ρ.face a)) := by
  rcases eq_or_eq_rot_or_eq_rot_rot ρ hreg a b hab.symm with h0 | h1 | h2
  · subst h0
    exact absurd rfl hf
  · subst h1
    exact ⟨a, rfl, Or.inl ⟨rfl, (ρ.face_rot a).symm⟩⟩
  · subst h2
    refine ⟨ρ.rot (ρ.rot a), ?_, Or.inr ⟨rfl, ?_⟩⟩
    · rw [ρ.fst_rot, ρ.fst_rot]
    · rw [← ρ.face_rot (ρ.rot (ρ.rot a)), rot_rot_rot ρ hreg]

/-- In a cubic graph, the face permutation has minimal period at least `3` at every dart: a
period `1` would be a fixed dart, and a period `2` would give a rotation with a fixed dart. -/
theorem three_le_minimalPeriod_facePerm (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    3 ≤ minimalPeriod (⇑ρ.facePerm) d := by
  have hpos : 0 < minimalPeriod (⇑ρ.facePerm) d := minimalPeriod_perm_pos _ _
  by_contra hlt
  push_neg at hlt
  have hit := Function.iterate_minimalPeriod (f := ⇑ρ.facePerm) (x := d)
  obtain h1 | h2 : minimalPeriod (⇑ρ.facePerm) d = 1 ∨ minimalPeriod (⇑ρ.facePerm) d = 2 := by
    omega
  · rw [h1] at hit
    rw [Function.iterate_one] at hit
    have hfst := ρ.fst_facePerm d
    rw [hit] at hfst
    exact d.fst_ne_snd hfst
  · rw [h2] at hit
    have hstep : ρ.facePerm (ρ.facePerm d) = d := hit
    have he : ρ.facePerm d = d.symm := by
      refine Dart.ext _ _ (Prod.ext ?_ ?_)
      · exact ρ.fst_facePerm d
      · have := ρ.fst_facePerm (ρ.facePerm d)
        rw [hstep] at this
        exact this.symm
    have hrot : ρ.rot d.symm = d.symm := by
      rw [← facePerm_apply ρ d]
      exact he
    have hper1 : IsPeriodicPt (⇑ρ.rot) 1 d.symm := by
      change (⇑ρ.rot)^[1] d.symm = d.symm
      rw [Function.iterate_one]
      exact hrot
    have hle := hper1.minimalPeriod_le one_pos
    rw [minimalPeriod_rot_of_cubic ρ hreg d.symm] at hle
    omega

/-- In a cubic graph every face has length at least `3`. -/
theorem three_le_faceLen (hreg : G.IsRegularOfDegree 3) (f : ρ.Face) : 3 ≤ ρ.faceLen f := by
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  have hdf : ρ.face d = f := hd
  rw [← hdf, faceLen_face]
  exact three_le_minimalPeriod_facePerm ρ hreg d

end Finite

end RotationSystem

end Erdos64.Planar
