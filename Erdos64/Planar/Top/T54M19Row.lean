/-
Erdős Problem 64 for cubic planar graphs: row (23) at length 19, at most one key-2 cluster with a 9-face at the
end next to its 3-face (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M19Cyc
public import Erdos64.Planar.Top.T54M19Ext

/-!
# Row (23) at length 19

`S35a c`: `c` has key 2 and a 9-face at the end of its path next to its 3-face (plain: across the edge `|f| - 1` of
`c.d₀`; mirror: across the edge `2`). `v19 c` is `37` for this class and the key otherwise (the variables of
`ip19_bound`).

`s35a_pair`: two clusters of `Π_f` of the class `S35a` with disjoint paths on a face of length 19 do not exist. Let
`c₂.d₀ = fdart c₁.d₀ b`; the disjoint paths give `3 ≤ b ≤ 16`. By the two orientations:
* one 9-face for both (plain `c₁` with mirror `c₂` at `b = 16`, or mirror `c₁` with plain `c₂` at `b = 3`): the plain
  cluster, the 9-face and the 3-face of the other cluster are a cluster of type `hk15` (`k2f_x15`);
* the two 9-faces next to each other on `f` (`b = 15` or `b = 4`): they are adjacent (`not_faceAdj_of_sum`);
* else the 32-cycle (`cyc32_93`, `cyc32_39`) from the base dart at the 9-face of `c₁`.

`row23_19` is the row `x₃₇ ≤ 1` (`r23R19`) on a path-disjoint family.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The class `S35a`: key 2 with a 9-face at the end of the path next to the 3-face. -/
def S35a {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : Prop :=
  keyOf c = 2 ∧ ((c.T = Tree.tdxKeyT 2 false ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 9) ∨
    (c.T = Tree.tdxKeyT 2 true ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 9))

open scoped Classical in
/-- The variable of a cluster at length 19: `37` for the class `S35a`, else the key. -/
noncomputable def v19 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  if S35a c then 37 else keyOf c

theorem nbr_fdart19 (H : HK.HKData G) (d : G.Dart) (a j : ℕ) :
    H.ρ.nbr (H.ρ.fdart d a) j = H.ρ.nbr d (a + j) := by
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart d a) j).symm = H.ρ.face (H.ρ.fdart d (a + j)).symm
  unfold RotationSystem.fdart
  rw [← Function.iterate_add_apply, Nat.add_comm j a]

/-- **Two clusters of the class `S35a`** with disjoint paths on a face of length 19 do not exist. -/
theorem s35a_pair (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 19) (c1 c2 : Cluster H f)
    (hc1 : c1 ∈ PiF H f) (hc2 : c2 ∈ PiF H f) (hdisj : ∀ x ∈ c1.pathVerts, x ∉ c2.pathVerts)
    (h1 : S35a c1) (h2 : S35a c2) : False := by
  have hl1 : c1.T.path.length = 3 := by
    rcases h1.2 with ⟨hT, -⟩ | ⟨hT, -⟩
    · exact (S12.rows_k2f c1 hT).1
    · exact (S12.rows_k2t c1 hT).1
  have hl2 : c2.T.path.length = 3 := by
    rcases h2.2 with ⟨hT, -⟩ | ⟨hT, -⟩
    · exact (S12.rows_k2f c2 hT).1
    · exact (S12.rows_k2t c2 hT).1
  have hF : H.ρ.faceLen (H.ρ.face c1.d₀) = 19 := by rw [c1.face_d₀]; exact hf
  have hn : H.ρ.face c1.d₀ ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  obtain ⟨b, hb, hbd⟩ := H.ρ.exists_fdart_eq c1.d₀ (d := c2.d₀) (by rw [c1.face_d₀, c2.face_d₀])
  rw [hF] at hb
  have hv : ∀ j, H.ρ.fvert c2.d₀ j = H.ρ.fvert c1.d₀ (j + b) := fun j => by
    rw [← hbd, H.ρ.fvert_fdart]
  have hnb : ∀ j, H.ρ.nbr c2.d₀ j = H.ρ.nbr c1.d₀ (b + j) := fun j => by
    rw [← hbd]
    exact nbr_fdart19 H c1.d₀ b j
  have hper : ∀ j, H.ρ.nbr c1.d₀ (j + 19) = H.ρ.nbr c1.d₀ j := fun j => by
    show H.ρ.face (H.ρ.fdart c1.d₀ (j + 19)).symm = H.ρ.face (H.ρ.fdart c1.d₀ j).symm
    rw [← hF, H.ρ.fdart_add_faceLen]
  have hD : ∀ s, H.ρ.faceLen (H.ρ.face (H.ρ.fdart c1.d₀ s)) = 19 := fun s => by
    rw [H.ρ.face_fdart]
    exact hF
  -- the paths are disjoint: `3 ≤ b ≤ 16`
  have hp : ∀ i, i < 3 → ∀ j, j < 3 → H.ρ.fvert c1.d₀ i ≠ H.ρ.fvert c2.d₀ j := by
    intro i hi j hj e
    refine hdisj _ (S12.fvert_mem_pathVerts c1 i (by rw [hl1]; exact hi)) ?_
    rw [e]
    exact S12.fvert_mem_pathVerts c2 j (by rw [hl2]; exact hj)
  have hb3 : 3 ≤ b := by
    by_contra hlo
    exact hp b (by omega) 0 (by norm_num) (by rw [hv, Nat.zero_add])
  have hb16 : b ≤ 16 := by
    by_contra hhi
    exact hp 0 (by norm_num) (19 - b) (by omega)
      (by rw [hv, show 19 - b + b = 0 + 19 by omega, H.ρ.fvert_add_len _ 19 hF 0])
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  rcases h1 with ⟨hT1, hg1⟩ | ⟨hT1, hg1⟩ <;> rcases h2 with ⟨hT2, hg2⟩ | ⟨hT2, hg2⟩
  · -- plain, plain: `(9,3)` at `b` from the base `18`
    obtain ⟨-, hT20, -⟩ := S12.rows_k2f c2 hT2
    rw [hnb] at hT20
    rw [hf, hnb] at hg2
    refine cyc32_93 H _ (hD 18) (by rw [nbr_fdart19]; rw [hf] at hg1; exact hg1) b (by omega) hb16 ?_ ?_
    · rw [nbr_fdart19, Nat.add_comm]
      exact hg2
    · rw [nbr_fdart19, show 18 + (b + 1) = b + 0 + 19 by omega, hper]
      exact hT20
  · -- plain `c₁`, mirror `c₂`
    obtain ⟨-, -, hT21⟩ := S12.rows_k2t c2 hT2
    rw [hnb] at hT21 hg2
    rcases (show b = 16 ∨ b = 15 ∨ b ≤ 14 by omega) with rfl | rfl | hb14
    · -- one 9-face: `c₁` with the 9-face and `T₂` is a cluster of type `hk15`
      exact k2f_x15 H c1 hc1 (by omega) hT1 hg1 (by rw [hf]; exact hT21)
    · -- the 9-faces `nbr 18` and `nbr 17` are adjacent
      have e1 : H.ρ.faceLen (H.ρ.nbr c1.d₀ 18) = 9 := by rw [hf] at hg1; exact hg1
      have e2 : H.ρ.faceLen (H.ρ.nbr c1.d₀ 17) = 9 := hg2
      exact H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _
        (R10F.nbr_ne_of_lt H c1.d₀ (by omega) hn (show 17 < 18 by norm_num) (by omega)).symm
        (by norm_num [e1, e2]) (S12.faceAdj_spoke H c1.d₀ 17)
    · -- `(3,9)` at `b + 2` from the base `18`
      refine cyc32_39 H _ (hD 18) (by rw [nbr_fdart19]; rw [hf] at hg1; exact hg1) (b + 2) (by omega)
        (by omega) ?_ ?_
      · rw [nbr_fdart19, show 18 + (b + 2) = b + 1 + 19 by omega, hper]
        exact hT21
      · rw [nbr_fdart19, show 18 + (b + 2 + 1) = b + 2 + 19 by omega, hper]
        exact hg2
  · -- mirror `c₁`, plain `c₂`
    obtain ⟨-, -, hT11⟩ := S12.rows_k2t c1 hT1
    rcases (show b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with rfl | rfl | hb5
    · -- one 9-face: `c₂` with the 9-face and `T₁` is a cluster of type `hk15`
      refine k2f_x15 H c2 hc2 (by omega) hT2 hg2 ?_
      rw [hf, hnb, show 3 + (19 - 2) = 1 + 19 by norm_num, hper]
      exact hT11
    · -- the 9-faces `nbr 2` and `nbr 3` are adjacent
      rw [hf, hnb, show 4 + (19 - 1) = 3 + 19 by norm_num, hper] at hg2
      exact H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _
        (R10F.nbr_ne_of_lt H c1.d₀ (by omega) hn (show 2 < 3 by norm_num) (by omega)).symm
        (by norm_num [hg1, hg2]) (S12.faceAdj_spoke H c1.d₀ 2)
    · -- `(9,3)` at `b - 3` from the base `2`
      obtain ⟨-, hT20, -⟩ := S12.rows_k2f c2 hT2
      rw [hnb] at hT20
      rw [hf, hnb, show b + (19 - 1) = b - 1 + 19 by omega, hper] at hg2
      refine cyc32_93 H _ (hD 2) (by rw [nbr_fdart19]; exact hg1) (b - 3) (by omega) (by omega) ?_ ?_
      · rw [nbr_fdart19, show 2 + (b - 3) = b - 1 by omega]
        exact hg2
      · rw [nbr_fdart19, show 2 + (b - 3 + 1) = b + 0 by omega]
        exact hT20
  · -- mirror, mirror: `(3,9)` at `b - 1` from the base `2`
    obtain ⟨-, -, hT21⟩ := S12.rows_k2t c2 hT2
    rw [hnb] at hT21 hg2
    refine cyc32_39 H _ (hD 2) (by rw [nbr_fdart19]; exact hg1) (b - 1) (by omega) (by omega) ?_ ?_
    · rw [nbr_fdart19, show 2 + (b - 1) = b + 1 by omega]
      exact hT21
    · rw [nbr_fdart19, show 2 + (b - 1 + 1) = b + 2 by omega]
      exact hg2

/-- `v19 c = 37` only for the class `S35a`. -/
theorem s35a_of_v19 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : v19 c = 37) : S35a c := by
  unfold v19 at h
  split_ifs at h with h'
  · exact h'
  · have := (keyOf_spec c).2.1
    omega

/-- **Row (23)** at length 19 on a path-disjoint family: `x₃₇ ≤ 1`. -/
theorem row23_19 (H : HK.HKData G) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 19)
    (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :
    r23R19.Holds R v19 := by
  have h : (R.filter fun c => v19 c = 37).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    by_contra hab
    exact s35a_pair H hf a b (hR a ha.1) (hR b hb.1) (hdisj a ha.1 b hb.1 hab) (s35a_of_v19 a ha.2)
      (s35a_of_v19 b hb.2)
  rw [Finset.card_filter] at h
  show ∑ c ∈ R, (((if v19 c = 37 then 1 else 0 : ℕ)) : ℚ) ≤ ((1 : ℕ) : ℚ)
  exact_mod_cast h

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.nbr_fdart19
#print axioms Erdos64.Planar.Top.T54M.s35a_pair
#print axioms Erdos64.Planar.Top.T54M.s35a_of_v19
#print axioms Erdos64.Planar.Top.T54M.row23_19
