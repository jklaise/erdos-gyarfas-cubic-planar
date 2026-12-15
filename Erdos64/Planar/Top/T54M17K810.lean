/-
Erdős Problem 64 for cubic planar graphs: Table 5.4 values of keys 8 (S3563) and 10 (S63653) at every normal face
length `≥ 11`, from the window lemmas `win9356`, `win3653` (agent T54M, 2026-12-09).
-/
module

public import Erdos64.Planar.Top.T54M17Keys
public import Erdos64.Planar.Top.T54M17Win
public import Erdos64.Planar.Top.T54MK10

/-!
# Keys 8 and 10 without the 9-face ends

* `win_rows`: the faces across the edges of the window that starts one edge before the path of `c` are the rows
  of `c`.
* `t54m_key8C`: key 8 (S3563, rows `3,5,6,3` or `3,6,5,3`): `chf ≤ 4` at `11 ≤ |f| ≤ 128`. The end beside the
  `3`-row next to the `5`-row is not a `9`-face (`win9356`, `win3653`), so `t54m_key8E` / `t54m_key8Et` apply.
* `t54m_key10C`: key 10 (S63653, rows `6,3,6,5,3` or `3,5,6,3,6`): `chf ≤ 16/3` at `11 ≤ |f| ≤ 128`. The face beyond
  the end `3`-row is not a `9`-face (`win3653` on the plain window `T1, C, F, T2`, `win9356` on the mirror), so
  `t54m_key10f_cls` / `t54m_key10t_cls` apply. This is R10F's K10-9, here without a pocket lemma.
* `t54m17_key8`, `t54m17_key10`: the same at length `17`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The faces across the edges `j + 1` of the dart before the path are the rows `j` of the cluster. -/
theorem win_rows {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (hrow : S1315.rowChkP c.T) (j : ℕ) (hj : j + 1 < c.T.path.length) :
    H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) (j + 1)) = c.T.rowSizes.getD j 0 := by
  rw [nbr_pre c hn j, S1315.nbr_len_row c hrow j hj]

/-- **Key 8 (S3563)**: `chf ≤ 4` at every length `11 ≤ |f| ≤ 128`. -/
theorem t54m_key8C (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (m : Bool) (hT : c.T = Tree.tdxKeyT 8 m) : chf H c ≤ 4 := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hfe : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ∉ H.exc := by
    rw [face_pre c]
    exact H.normal_of_faceLen_le h128
  have h6 : 6 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) := by
    rw [face_pre c]
    omega
  have hpl : c.T.path.length = 5 := by rw [hT]; cases m <;> decide
  cases m
  · have hrow : S1315.rowChkP c.T := by rw [hT]; exact t54mdat_8f.1.2.2.2.1
    have hrs : c.T.rowSizes = [3, 5, 6, 3] := by rw [hT]; decide
    have r : ∀ j, j < 4 → H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (j + 1)) =
        [3, 5, 6, 3].getD j 0 := fun j hj => by
      rw [win_rows c hn1 hrow j (by omega), hrs]
    exact t54m_key8E H d₀ hn c hc hT
      (win9356 H _ hfe h6 (r 0 (by norm_num)) (r 1 (by norm_num)) (r 2 (by norm_num)) (r 3 (by norm_num)))
  · have hrow : S1315.rowChkP c.T := by rw [hT]; exact t54mdat_8t.1.2.2.2.1
    have hrs : c.T.rowSizes = [3, 6, 5, 3] := by rw [hT]; decide
    have r : ∀ j, j < 4 → H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (j + 1)) =
        [3, 6, 5, 3].getD j 0 := fun j hj => by
      rw [win_rows c hn1 hrow j (by omega), hrs]
    have h := win3653 H _ hfe h6 (r 0 (by norm_num)) (r 1 (by norm_num)) (r 2 (by norm_num)) (r 3 (by norm_num))
    have h5 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) 5 = H.ρ.nbr c.d₀ 4 := nbr_pre c hn1 4
    rw [h5] at h
    refine t54m_key8Et H d₀ hn c hc hT ?_
    rw [hpl]
    exact h

/-- **Key 10 (S63653)**: `chf ≤ 16/3` at every length `11 ≤ |f| ≤ 128`. -/
theorem t54m_key10C (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (m : Bool) (hT : c.T = Tree.tdxKeyT 10 m) : chf H c ≤ 16 / 3 := by
  have hn1 : 1 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hfn : H.ρ.face d₀ ∉ H.exc := H.normal_of_faceLen_le h128
  have hpl : c.T.path.length = 6 := by rw [hT]; cases m <;> decide
  cases m
  · have hrow : S1315.rowChkP c.T := by rw [hT]; exact t54mdat_10f.1.2.2.2.1
    have hrs : c.T.rowSizes = [6, 3, 6, 5, 3] := by rw [hT]; decide
    have r : ∀ j, j < 5 → H.ρ.faceLen (H.ρ.nbr c.d₀ j) = [6, 3, 6, 5, 3].getD j 0 := fun j hj => by
      rw [S1315.nbr_len_row c hrow j (by omega), hrs]
    have hfe : H.ρ.face c.d₀ ∉ H.exc := by
      rw [c.face_d₀]
      exact hfn
    have h6 : 6 ≤ H.ρ.faceLen (H.ρ.face c.d₀) := by
      rw [c.face_d₀]
      omega
    refine t54m_key10f_cls H d₀ hn c hc hT ?_
    rw [hpl]
    exact win3653 H c.d₀ hfe h6 (r 1 (by norm_num)) (r 2 (by norm_num)) (r 3 (by norm_num)) (r 4 (by norm_num))
  · have hrow : S1315.rowChkP c.T := by rw [hT]; exact t54mdat_10t.1.2.2.2.1
    have hrs : c.T.rowSizes = [3, 5, 6, 3, 6] := by rw [hT]; decide
    have hfe : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ∉ H.exc := by
      rw [face_pre c]
      exact hfn
    have h6 : 6 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) := by
      rw [face_pre c]
      omega
    have r : ∀ j, j < 5 → H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) (j + 1)) =
        [3, 5, 6, 3, 6].getD j 0 := fun j hj => by
      rw [win_rows c hn1 hrow j (by omega), hrs]
    exact t54m_key10t_cls H d₀ hn c hc hT
      (win9356 H _ hfe h6 (r 0 (by norm_num)) (r 1 (by norm_num)) (r 2 (by norm_num)) (r 3 (by norm_num)))

/-- **Key 8 (S3563) at length 17**: `chf ≤ 4`. -/
theorem t54m17_key8 (H : HK.HKData G) (d₀ : G.Dart) (h17 : H.ρ.faceLen (H.ρ.face d₀) = 17)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 8 m) : chf H c ≤ 4 :=
  t54m_key8C H d₀ (by omega) (by omega) c hc m hT

/-- **Key 10 (S63653) at length 17**: `chf ≤ 16/3`. -/
theorem t54m17_key10 (H : HK.HKData G) (d₀ : G.Dart) (h17 : H.ρ.faceLen (H.ρ.face d₀) = 17)
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 10 m) : chf H c ≤ 16 / 3 :=
  t54m_key10C H d₀ (by omega) (by omega) c hc m hT

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_key8C
#print axioms Erdos64.Planar.Top.T54M.t54m_key10C
#print axioms Erdos64.Planar.Top.T54M.t54m17_key8
#print axioms Erdos64.Planar.Top.T54M.t54m17_key10
