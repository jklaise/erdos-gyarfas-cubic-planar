/-
Erdős Problem 64 for cubic planar graphs: the coverage input L5 of the size-17 arrangement model, `GapCover`, from
C4.7 (agent R10F, 2026-12-10). C4.7 of the C4 report (`fullproof/lean/C4/CONTACT_2026-11-29.md`: a 3- or 5-face of a
cluster that shares an edge with `f` has that edge on the path) is in Lean as `HK.S3.Tree.m2_core` (agent M2, the
core of the named input M-2). With the single-face clusters of types (3) and (5) (`exists_cluster_three`,
`lgi_exists_cluster_five`), `exists_mem_piF` and the representatives of REPS (`cns_exists_reps2`: same face set and
same path vertices), every `f`-neighbour of length 3 or 5 lies on the path of a member of the family.
-/
module

public import Erdos64.Planar.Top.R10FArrReal
public import Erdos64.Planar.Top.M2ChainPosTop
public import Erdos64.Planar.Top.LgiCoverFaceTop
public import Erdos64.Planar.Top.BrgBridge

/-!
# `GapCover` from C4.7

* `c47_piF`: a 3- or 5-face across a dart `d` of `f` (`|f| ≥ 4`) lies on the path of a cluster of `Π_f`.
* `path_le8`: a cluster path has at most 8 vertices.
* `mem_pathVerts_iff`, `path_transfer`: two clusters with the same path vertices (`|f| ≥ 9`) have the same path darts.
* `gapCover_of_reps`: `GapCover H D R` for every family `R` that represents `Π_f` (REPS).
* `brg_family_reps`: `brg_family` with the REPS property in its conclusion.
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The family of a face of length `n` with REPS**: `brg_family`, and every cluster of `Π_f` has a member of the
family with the same face set and the same path vertices. -/
theorem brg_family_reps (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (hCP : ChainPosAt H n) (hV : VsAt H n)
    (S : Set (ℕ × ℕ)) (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) (d₀ : G.Dart)
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (hU : ∀ R : Finset (Cluster H (H.ρ.face d₀)), (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
      Tree.CnsUncovAbsent S R) :
    ∃ R : Finset (Cluster H (H.ρ.face d₀)), (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) ∧
      (∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
        c'.pathVerts.toFinset = c.pathVerts.toFinset) := by
  obtain ⟨R, hR, hcov, hinj⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  refine ⟨R, hR, ?_, brg_cover_reps H n hCP d₀ hn R hR hcov, brg_vs_reps H n hV d₀ hn R hcov, hcov⟩
  exact brg_disjoint_S2 H n S hS hn R hR hinj
    (cns_sep_of_pathSep H n (lgi_cnsPathSep H n h4) d₀ (le_of_eq hn.symm) R hR) (hU R hR)

end Erdos64.Planar.Top.Brg

namespace Erdos64.Planar.Top.R10F.Arr17K

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **C4.7 at a dart, under `Π_f`.** A 3- or 5-face across a dart `d` of a face `f` with `|f| ≥ 4` lies on the path
of a cluster of `Π_f`. -/
theorem c47_piF (H : HK.HKData G) {f : H.ρ.Face} (h4 : 4 ≤ H.ρ.faceLen f) (d : G.Dart) (hdf : H.ρ.face d = f)
    (h35 : H.ρ.faceLen (H.ρ.face d.symm) = 3 ∨ H.ρ.faceLen (H.ρ.face d.symm) = 5) :
    ∃ c ∈ PiF H f, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i := by
  subst hdf
  have hnbr : H.ρ.nbr d 0 = H.ρ.face d.symm := by
    unfold RotationSystem.nbr
    rw [H.ρ.fdart_zero]
  obtain ⟨c0, hc0⟩ : ∃ c : Cluster H (H.ρ.face d), H.ρ.face d.symm ∈ c.faceSet := by
    rcases h35 with h3 | h5
    · obtain ⟨c, -, hfs⟩ := exists_cluster_three H d (by rw [hnbr]; exact h3)
      exact ⟨c, by rw [hfs, hnbr]; exact Finset.mem_singleton_self _⟩
    · obtain ⟨c, -, -, hfs⟩ := lgi_exists_cluster_five H d (by rw [hnbr]; exact h5)
      exact ⟨c, by rw [hfs, hnbr]; exact Finset.mem_singleton_self _⟩
  obtain ⟨c, hc, hsub⟩ := exists_mem_piF H (H.ρ.face d) c0
  exact ⟨c, hc, Tree.m2_core c h4 rfl (hsub hc0) h35⟩

/-- A cluster path has at most 8 vertices. -/
theorem path_le8 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : c.T.path.length ≤ 8 := by
  rw [pathLen_keyOf c]
  obtain ⟨h1, h36, -⟩ := keyOf_spec c
  have key : ∀ k < 37, Tree.tdxM k ≤ 8 := by decide +kernel
  exact key _ (by omega)

/-- The path vertices of a cluster are the vertices `fvert c.d₀ s`, `s < |P|`. -/
theorem mem_pathVerts_iff {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (x : V) :
    x ∈ c.pathVerts ↔ ∃ s, s < c.T.path.length ∧ x = H.ρ.fvert c.d₀ s := by
  unfold Cluster.pathVerts
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨⟨s, hs⟩, rfl⟩ := List.mem_iff_get.1 hy
    exact ⟨s, hs, c.path_eq ⟨s, hs⟩⟩
  · rintro ⟨s, hs, rfl⟩
    exact List.mem_map.2 ⟨_, List.mem_iff_get.2 ⟨⟨s, hs⟩, rfl⟩, c.path_eq ⟨s, hs⟩⟩

/-- **Path transfer.** On a face with `|f| ≥ 9`, a path dart of a cluster `c` is a path dart of every cluster `c'`
with the same path vertices. -/
theorem path_transfer {H : HK.HKData G} {f : H.ρ.Face} (c c' : Cluster H f) (h9 : 9 ≤ H.ρ.faceLen f)
    (hpv : c'.pathVerts.toFinset = c.pathVerts.toFinset) {i : ℕ} (hi : i + 1 < c.T.path.length) {d : G.Dart}
    (hd : d = H.ρ.fdart c.d₀ i) : ∃ i', i' + 1 < c'.T.path.length ∧ d = H.ρ.fdart c'.d₀ i' := by
  have hf' : H.ρ.face c'.d₀ = f := c'.face_d₀
  have hf : H.ρ.face c.d₀ = f := c.face_d₀
  have hmem : ∀ x, x ∈ c.pathVerts → x ∈ c'.pathVerts := by
    intro x hx
    have h := List.mem_toFinset.2 hx
    rw [← hpv] at h
    exact List.mem_toFinset.1 h
  have h1 : d.fst ∈ c'.pathVerts :=
    hmem _ ((mem_pathVerts_iff c _).2 ⟨i, by omega, by rw [hd]; rfl⟩)
  have h2 : d.snd ∈ c'.pathVerts :=
    hmem _ ((mem_pathVerts_iff c _).2 ⟨i + 1, hi, by rw [hd, H.ρ.snd_fdart]⟩)
  obtain ⟨s1, hs1, he1⟩ := (mem_pathVerts_iff c' _).1 h1
  obtain ⟨s2, hs2, he2⟩ := (mem_pathVerts_iff c' _).1 h2
  have hdf : H.ρ.face d = H.ρ.face c'.d₀ := by rw [hd, H.ρ.face_fdart, hf, hf']
  obtain ⟨t, ht, htd⟩ := H.ρ.exists_fdart_eq c'.d₀ hdf
  have hL : c'.T.path.length ≤ 8 := path_le8 c'
  have hlen : H.ρ.faceLen (H.ρ.face c'.d₀) = H.ρ.faceLen f := by rw [hf']
  have hcyc := H.faceCycle (H.ρ.face c'.d₀)
  have e1 : H.ρ.fvert c'.d₀ t = H.ρ.fvert c'.d₀ s1 := by
    rw [← he1]
    unfold RotationSystem.fvert
    rw [htd]
  have ht1 : t = s1 := H.ρ.fvert_injOn c'.d₀ hcyc ht (by omega) e1
  have e2 : H.ρ.fvert c'.d₀ (t + 1) = H.ρ.fvert c'.d₀ s2 := by
    rw [← he2, ← H.ρ.snd_fdart, htd]
  have ht2 : t + 1 = s2 := H.ρ.fvert_injOn c'.d₀ hcyc (by omega) (by omega) e2
  exact ⟨t, by omega, htd.symm⟩

/-- **`GapCover` from C4.7 and REPS.** For a face of length at least 9 and a family `R` that represents `Π_f` (same
face set and same path vertices), every `f`-neighbour of length 3 or 5 lies on the path of a member of `R`. -/
theorem gapCover_of_reps (H : HK.HKData G) (D : G.Dart) (h9 : 9 ≤ H.ρ.faceLen (H.ρ.face D))
    (R : Finset (Cluster H (H.ρ.face D)))
    (hcov : ∀ c ∈ PiF H (H.ρ.face D), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
      c'.pathVerts.toFinset = c.pathVerts.toFinset) :
    GapCover H D R := by
  intro j hj
  obtain ⟨c, hc, i, hi, hd⟩ := c47_piF H (by omega) (H.ρ.fdart D j) (H.ρ.face_fdart D j) hj
  obtain ⟨c', hc', -, hpv⟩ := hcov c hc
  obtain ⟨i', hi', hd'⟩ := path_transfer c c' h9 hpv hi hd
  exact ⟨c', hc', i', hi', hd'⟩

end Erdos64.Planar.Top.R10F.Arr17K

end

#print axioms Erdos64.Planar.Top.Brg.brg_family_reps
#print axioms Erdos64.Planar.Top.R10F.Arr17K.c47_piF
#print axioms Erdos64.Planar.Top.R10F.Arr17K.path_le8
#print axioms Erdos64.Planar.Top.R10F.Arr17K.path_transfer
#print axioms Erdos64.Planar.Top.R10F.Arr17K.gapCover_of_reps
