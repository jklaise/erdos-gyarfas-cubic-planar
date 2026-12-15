/-
Erdős Problem 64 for cubic planar graphs: the incoming bound for `7`-faces (Lemma 5.2, |f| = 7).
-/
module

public import Erdos64.Planar.HK.S5.Five2

/-!
# `7`-faces: at most two `5`-neighbours, and the last step of the link argument

`no_three_five_nbr`: a `7`-face has at most two distinct `5`-neighbours. Three would form a star
of total length `7 + 5 + 5 + 5 = 22 = 2 · 3 + 2 ^ 4`, with pairwise non-adjacent leaves
(`item23_two`). `HK.HKData.item22_one` with `n = 3`, `m = 4` forbids this total.

`no_cycle13_replace`: the final step of the `δ = 0` argument for a `7`-face that receives a link.
A `13`-cycle through the edge `ab` and a path of length `4` from `a` to `b` through three new
vertices gives a cycle of length `16 ∈ U7`, which `noU7` forbids.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- [HK] 2.2 and 2.3 for a `7`-face: at most two distinct `5`-faces are adjacent to it. -/
theorem no_three_five_nbr (H : HK.HKData G) (F g₁ g₂ g₃ : H.ρ.Face)
    (hF : H.ρ.faceLen F = 7)
    (h1 : H.ρ.faceLen g₁ = 5) (h2 : H.ρ.faceLen g₂ = 5) (h3 : H.ρ.faceLen g₃ = 5)
    (n12 : g₁ ≠ g₂) (n13 : g₁ ≠ g₃) (n23 : g₂ ≠ g₃)
    (a1 : H.FaceAdj F g₁) (a2 : H.FaceAdj F g₂) (a3 : H.FaceAdj F g₃) : False := by
  have hFg1 : F ≠ g₁ := fun h => by rw [h, h1] at hF; omega
  have hFg2 : F ≠ g₂ := fun h => by rw [h, h2] at hF; omega
  have hFg3 : F ≠ g₃ := fun h => by rw [h, h3] at hF; omega
  let f : ℕ → H.ρ.Face := fun i =>
    if i = 0 then F else if i = 1 then g₁ else if i = 2 then g₂ else g₃
  have F0 : f 0 = F := rfl
  have F1 : f 1 = g₁ := rfl
  have F2 : f 2 = g₂ := rfl
  have F3 : f 3 = g₃ := rfl
  have hinj : ∀ i ≤ 3, ∀ j ≤ 3, f i = f j → i = j := by
    intro i hi j hj hij
    interval_cases i <;> interval_cases j <;> simp only [F0, F1, F2, F3] at hij <;> first
      | rfl
      | exact absurd hij hFg1
      | exact absurd hij hFg2
      | exact absurd hij hFg3
      | exact absurd hij.symm hFg1
      | exact absurd hij.symm hFg2
      | exact absurd hij.symm hFg3
      | exact absurd hij n12
      | exact absurd hij n13
      | exact absurd hij n23
      | exact absurd hij.symm n12
      | exact absurd hij.symm n13
      | exact absurd hij.symm n23
  have htree : ∀ i, 1 ≤ i → i ≤ 3 → ∃! j, j < i ∧ H.FaceAdj (f i) (f j) := by
    intro i hi1 hi3
    interval_cases i
    · refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
      · rw [F1, F0]
        exact H.faceAdj_comm a1
      · have hj0 : j < 1 := hj.1
        omega
    · refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
      · rw [F2, F0]
        exact H.faceAdj_comm a2
      · obtain ⟨hj2, hadj⟩ := hj
        interval_cases j
        · rfl
        · rw [F2, F1] at hadj
          exact absurd hadj (H.item23_two g₂ g₁ h2 h1 (Ne.symm n12))
    · refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
      · rw [F3, F0]
        exact H.faceAdj_comm a3
      · obtain ⟨hj3, hadj⟩ := hj
        interval_cases j
        · rfl
        · rw [F3, F1] at hadj
          exact absurd hadj (H.item23_two g₃ g₁ h3 h1 (Ne.symm n13))
        · rw [F3, F2] at hadj
          exact absurd hadj (H.item23_two g₃ g₂ h3 h2 (Ne.symm n23))
  have hsum := H.item22_one 3 4 (by norm_num) (by norm_num) f hinj htree
  apply hsum
  norm_num [Finset.sum_range_succ, F0, F1, F2, F3, hF, h1, h2, h3]

/-- The final step of the `δ = 0` argument (Case 1, [HK] 5.2). A `13`-cycle `l` through the edge
`ab`, and a path `a, p, b` of length `4` whose three new vertices avoid `l`, give a cycle of
length `16`. `noU7` forbids that. The edge `ab ∈ l` is an input here: the three-faces cycle lemma
(`exists_isCyc_three_faces`) does not yet state its edges. -/
theorem no_cycle13_replace (H : HK.HKData G) (l : List V) (hl : Erdos64.IsCyc G.Adj l)
    (hlen : l.length = 13) (a b : V) (he : s(a, b) ∈ Erdos64.Planar.CycleList.cycEdges l)
    (p : List V) (hp : Erdos64.IsPath G.Adj (a :: p ++ [b])) (hpn : p.Nodup)
    (hpl : ∀ x ∈ p, x ∉ l) (hp3 : p.length = 3) : False := by
  obtain ⟨l', hl', hlen', -⟩ :=
    Erdos64.Planar.CycleList.exists_isCyc_replace ⟨fun _ _ h => h.symm⟩ hl he hp hpn hpl
  exact H.noU7 l' hl' (by rw [hlen', hlen, hp3]; simp [U7])

/-- No `3`-face sends a direct amount to a `7`-face: every position predicate in `dir3` excludes
the value `7`. -/
theorem dir3_seven (H : HK.HKData G) (d : G.Dart) (h : nz H d 0 = 7) : dir3 H d = 0 := by
  unfold dir3
  split_ifs <;> first | rfl | (simp only [arr] at *; omega) | norm_num

end Erdos64.Planar.HK.S5

end
