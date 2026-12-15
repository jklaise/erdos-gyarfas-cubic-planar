/-
Erdős Problem 64 for cubic planar graphs: the named input M-3 (`CnsVsPiF`) is proved (agent M3).
-/
module

public import Erdos64.Planar.Top.M3VsGlue
public import Erdos64.Planar.HK.S3.M3bClose22
public import Erdos64.Planar.HK.S3.M3bClose36
public import Erdos64.Planar.HK.S3.M3bClose25
public import Erdos64.Planar.HK.S5.Five

/-!
# M-3: at most `1/3` off the paths

`m3b_noLink` (part (b)): let `d` be a dart of `f` (`|f| ≥ 4`) whose tail `u` is on no path of a cluster of `Π_f`.
Then no link enters `f` at `u`: `lnk H (rot d).symm = 0`. A nonzero link has a sender `s = face (m3bD H d)` that is
semi-adjacent to `f` (so vertex-disjoint from `f`) and one of three kinds (`m3b_lnk_cases`):
* Rule 7(b), neighbours `6, 9, 6`: the closure of type 36 (`m3b_link36`);
* Rule 8, neighbours `6, 6, 6`: the closure of type 22 (`m3b_link22`);
* Rule 11, a `5`-face with five `6`-neighbours: the closure of type 25 (`m3b_link25`).
Each closure puts `u` on the path of a cluster of `Π_f`, against the hypothesis.

`m3b_piF`: the named part (b) `M3bPiF H n0` for every `n0 ≥ 4`. With part (a) (`m3a_no_three`) the glue
`m3_cnsVsPiF_of_b` gives **`m3_cnsVsPiF : CnsVsPiF H n0`** for every `n0 ≥ 4`, with no condition.
-/

@[expose] public section

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The three kinds of a nonzero link (Remark 1 with Rules 7(b), 8, 11), without the length of the receiver. -/
theorem m3b_lnk_cases (H : HK.HKData G) (x : G.Dart) (hx : lnk H x ≠ 0) :
    Semi H (H.ρ.face (H.ρ.rot (H.ρ.rot x))) (H.ρ.face (H.ρ.rot (H.ρ.rot x.symm))) ∧
    ((H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot x))) = 3 ∧ nz H (H.ρ.rot (H.ρ.rot x)) 0 = 6 ∧
        nz H (H.ρ.rot (H.ρ.rot x)) 1 = 9 ∧ nz H (H.ρ.rot (H.ρ.rot x)) 2 = 6) ∨
      (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot x))) = 3 ∧ nz H (H.ρ.rot (H.ρ.rot x)) 0 = 6 ∧
        nz H (H.ρ.rot (H.ρ.rot x)) 1 = 6 ∧ nz H (H.ρ.rot (H.ρ.rot x)) 2 = 6) ∨
      (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot x))) = 5 ∧
        ∀ k < 5, nz H (H.ρ.rot (H.ρ.rot x)) k = 6)) := by
  by_contra hc
  apply hx
  unfold lnk
  split_ifs <;> simp_all

/-- **M-3 (b): no link at a vertex of `f` off the paths.** -/
theorem m3b_noLink (H : HK.HKData G) (d₀ : G.Dart) (h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀)) (d : G.Dart)
    (hd : H.ρ.face d = H.ρ.face d₀) (hoff : ∀ c ∈ PiF H (H.ρ.face d₀), d.fst ∉ c.pathVerts) :
    lnk H (H.ρ.rot d).symm = 0 := by
  by_contra hx
  obtain ⟨hsemi, hcase⟩ := m3b_lnk_cases H _ hx
  have hrecv : H.ρ.rot (H.ρ.rot (H.ρ.rot d).symm.symm) = d := by
    rw [SimpleGraph.Dart.symm_symm]
    exact H.ρ.rot_rot_rot H.cubic d
  rw [hrecv] at hsemi
  have hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (HK.S3.Tree.m3bD H d))) (H.ρ.faceVerts (H.ρ.face d₀)) := by
    rw [← hd]
    obtain ⟨hne, hna⟩ := hsemi
    exact H.disjoint_faceVerts_of_not_faceAdj hne hna
  rcases hcase with ⟨h3, h0, h1, h2⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h5, hall⟩
  · -- Rule 7(b): the closure of type 36, read at `E = fdart D 2`
    have h3' : H.ρ.faceLen (H.ρ.face (HK.S3.Tree.m3bD H d)) = 3 := h3
    have hS : HK.S2.S669.Conf9 H (H.ρ.fdart (HK.S3.Tree.m3bD H d) 2) := by
      refine ⟨?_, h2, ?_, ?_⟩
      · rw [H.ρ.face_fdart]
        exact h3'
      · show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (HK.S3.Tree.m3bD H d) 2) 1).symm) = 6
        rw [HK.S3.Tree.m3b_fdart21 H _ h3']
        exact h0
      · show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (HK.S3.Tree.m3bD H d) 2) 2).symm) = 9
        rw [HK.S3.Tree.m3b_fdart22 H _ h3']
        exact h1
    obtain ⟨c, hc, hu⟩ := HK.S3.Tree.m3b_link36 H d hd h4 h3' hS hdisj
    exact hoff c hc hu
  · -- Rule 8: the closure of type 22
    have hS : HK.S2.Conf H (HK.S3.Tree.m3bD H d) := ⟨h3, h0, h1, h2⟩
    obtain ⟨c, hc, hu⟩ := HK.S3.Tree.m3b_link22 H d hd h4 hS hdisj
    exact hoff c hc hu
  · -- Rule 11: the closure of type 25
    have h5' : H.ρ.faceLen (H.ρ.face (HK.S3.Tree.m3bD H d)) = 5 := h5
    have hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr (HK.S3.Tree.m3bD H d) k) = 6 :=
      fun k hk => hall k (by omega)
    have hP : HK.S2.Setup5.Pent H (HK.S3.Tree.m3bD H d) := by
      refine ⟨h5', fun i => ?_⟩
      have hm := nz_mod H (HK.S3.Tree.m3bD H d) h5' i
      have h6 : nz H (HK.S3.Tree.m3bD H d) (i % 5) = 6 := hall (i % 5) (Nat.mod_lt _ (by norm_num))
      show nz H (HK.S3.Tree.m3bD H d) i ≠ 3
      omega
    obtain ⟨c, hc, hu⟩ := HK.S3.Tree.m3b_link25 H d hd h4 hP hL hdisj
    exact hoff c hc hu

/-- **M-3 (b), named form, PROVED** for every `n0 ≥ 4`. -/
theorem m3b_piF (H : HK.HKData G) (n0 : ℕ) (h4 : 4 ≤ n0) : M3bPiF H n0 :=
  fun d₀ hn d hd hoff => m3b_noLink H d₀ (le_trans h4 hn) d hd hoff

/-- **Named input M-3 (`CnsVsPiF`) is PROVED** for every `n0 ≥ 4`: a vertex of `f` on no path of a cluster of
`Π_f` sends at most `1/3`, counting the link it forwards. -/
theorem m3_cnsVsPiF (H : HK.HKData G) (n0 : ℕ) (h4 : 4 ≤ n0) : CnsVsPiF H n0 :=
  m3_cnsVsPiF_of_b H n0 h4 (m3b_piF H n0 h4)

#print axioms m3b_lnk_cases
#print axioms m3b_noLink
#print axioms m3_cnsVsPiF

end Erdos64.Planar.Top
