/-
Erdős Problem 64 for cubic planar graphs: the window bounds at a cluster of a face of every length at least 11
(agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54MWinU
public import Erdos64.Planar.Top.T54MGen

/-!
# The window bounds at a cluster, at every length

`dir_T1WU`, `dir_T3WU`, `own_winU`, `win_ends_cU`: copies of `dir_T1W`, `dir_T3W`, `own_win`, `win_ends_c`
(`T54MGen.lean`) with the window lemmas of `T54MWinU.lean`, so without the bound `|f| ≤ 128`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The window 3-faces at a dart -/

theorem dir_T1WU (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) :
    dir H (H.ρ.fdart e 1).symm ≤
      T3W (cl (H.ρ.faceLen (H.ρ.nbr e 0))) (cl (H.ρ.faceLen (H.ρ.nbr e 2))) := by
  by_cases h10 : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 0)
  · have hc : (cl (H.ρ.faceLen (H.ρ.nbr e 0)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 0))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_pos hc]
    exact r4b_T1U H e n hL h11 h1 h2 h3 h10
  · have hc : ¬ ((cl (H.ρ.faceLen (H.ρ.nbr e 0)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 0)))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_neg hc]
    exact (le_of_eq (dir3_atN H e 0 h1)).trans
      (T3_le_W5 _ _ _ _ _ (by rw [hL]; exact h11) (S12.v4_le H _) (r5_T1U H e n hL h11 h1 h2 h3))

theorem dir_T3WU (H : HK.HKData G) (e : G.Dart) (n : ℕ) (hL : H.ρ.faceLen (H.ρ.face e) = n)
    (h11 : 11 ≤ n)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) :
    dir H (H.ρ.fdart e 3).symm ≤
      T3W (cl (H.ρ.faceLen (H.ρ.nbr e 2))) (cl (H.ρ.faceLen (H.ρ.nbr e 4))) := by
  by_cases h10 : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 4)
  · have hc : (cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 4))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 4)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_pos hc]
    exact r4b_T3U H e n hL h11 h1 h2 h3 h10
  · have hc : ¬ ((cl (H.ρ.faceLen (H.ρ.nbr e 2)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 4))) ∨
        (cl (H.ρ.faceLen (H.ρ.nbr e 4)) = 5 ∧ 10 ≤ cl (H.ρ.faceLen (H.ρ.nbr e 2)))) := by
      rw [h2]
      unfold cl
      omega
    unfold T3W
    rw [if_neg hc]
    exact (le_of_eq (dir3_atN H e 2 h3)).trans
      (T3_le_W5 _ _ _ _ _ (by rw [hL]; exact h11) (S12.v4_le H _) (r5_T3U H e n hL h11 h1 h2 h3))

/-! ### Windows at a cluster -/

/-- **Rule 14(b) at a window of a cluster, every length**: the own amounts at the path vertices `s + 1` and
`s + 2`. -/
theorem own_winU (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hrow : S1315.rowChkP c.T)
    (s : ℕ) (hs : s + 3 < c.T.path.length) (h1 : c.T.rowSizes.getD s 0 = 3)
    (h2 : c.T.rowSizes.getD (s + 1) 0 = 5) (h3 : c.T.rowSizes.getD (s + 2) 0 = 3) :
    ownAmt H (H.ρ.fdart c.d₀ (s + 1)) ≤ 2 / 3 ∧ ownAmt H (H.ρ.fdart c.d₀ (s + 2)) ≤ 2 / 3 := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  obtain ⟨e1, e2, e3⟩ := win_lens c hn1 hrow s hs h1 h2 h3
  have hfe : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s)) =
      H.ρ.faceLen (H.ρ.face d₀) := by rw [win_face c s]
  have hr2 := r14b_v2U H _ _ hfe (by omega) e1 e2 e3
  have hr3 := r14b_v3U H _ _ hfe (by omega) e1 e2 e3
  constructor
  · have h : ownAmt H (H.ρ.fdart c.d₀ (s + 1)) =
        ownVal (H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s)))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 2))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 1))
          (R14b H (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 2)) := by
      rw [← win_dart c hn1 s 1]
      exact S12.ownAmt_succ H _ 1
    rw [h, hfe, e2, e1]
    exact le_of_eq (ownVal_53 _ _ hr2 (by omega))
  · have h : ownAmt H (H.ρ.fdart c.d₀ (s + 2)) =
        ownVal (H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s)))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 3))
          (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 2))
          (R14b H (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 3)) := by
      rw [← win_dart c hn1 s 2]
      exact S12.ownAmt_succ H _ 2
    rw [h, hfe, e3, e2]
    exact le_of_eq (ownVal_35 _ _ hr3 (by omega))

/-- **The faces before and after a window of a cluster are not both 9-faces, every length.** -/
theorem win_ends_cU (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hrow : S1315.rowChkP c.T)
    (s : ℕ) (hs : s + 3 < c.T.path.length) (h1 : c.T.rowSizes.getD s 0 = 3)
    (h2 : c.T.rowSizes.getD (s + 1) 0 = 5) (h3 : c.T.rowSizes.getD (s + 2) 0 = 3) :
    ¬ (H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) = 9 ∧
      H.ρ.faceLen (H.ρ.nbr c.d₀ (s + 3)) = 9) := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  obtain ⟨e1, e2, e3⟩ := win_lens c hn1 hrow s hs h1 h2 h3
  have h := win_ends9U H _ e1 e2 e3
  have h4 : H.ρ.nbr (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) s) 4 =
      H.ρ.nbr c.d₀ (s + 3) := win_nbr c hn1 s 3
  rw [h4] at h
  exact h

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.dir_T1WU
#print axioms Erdos64.Planar.Top.T54M.dir_T3WU
#print axioms Erdos64.Planar.Top.T54M.own_winU
#print axioms Erdos64.Planar.Top.T54M.win_ends_cU
