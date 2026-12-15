/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 3 (agent R3P, 2026-12-10): the
forced arc at the start of a cluster's path (S17B's arc L), in the face-permutation chain form.
-/
module

public import Erdos64.Planar.L9.LmArc
public import Erdos64.Planar.HK.S3.TdxBridge

/-!
# Builder soundness, part 3: the forced arc L

* `arcL` (S17B's arc L: the outer path read backwards from the first path vertex, through type degree 3, up to the
  first type degree 2) and `arcOKL` (the first row face carries `P[1], arc[0], arc[1]`; at every inner arc vertex
  the two type faces carry `u, w, x` and `x, w, w'`).
* `gap_arcL`: for every `j + 1 < |arcL|` there is a dart from `arc[j+1]` to `arc[j]` from which `j + 1` steps of the
  face permutation reach the dart from the first path vertex to its predecessor on `f`: the face before the path
  start runs along the arc L (its darts end with `arc[j+1] → arc[j] → … → arc[0] → f`).
* `arcOKL_keys17`: the check holds for both orientations of the 12 keys of the size-17 points.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- S17B's forced arc L. -/
def arcL (T : ClusterType) : List ℕ :=
  match (T.outer.map Fin.val).reverse with
  | [] => []
  | v :: vs => v :: takeArc T vs

/-- The arc L data check. -/
def arcOKL (T : ClusterType) : Bool :=
  let a := arcL T
  let P := T.path.map Fin.val
  decide (2 ≤ a.length) && decide (2 ≤ P.length) && a.all (fun v => decide (v < T.n)) &&
    a.getD 0 0 == P.getD 0 0 && decide (P.getD 1 0 < T.n) &&
    (findTri T (P.getD 1 0) (a.getD 0 0) (a.getD 1 0)).isSome &&
    (List.range (a.length - 2)).all fun j =>
      match innerNbr T (a.getD j 0) (a.getD (j + 1) 0) (a.getD (j + 2) 0) with
      | none => false
      | some x => decide (x < T.n) && (findTri T (a.getD j 0) (a.getD (j + 1) 0) x).isSome &&
          (findTri T x (a.getD (j + 1) 0) (a.getD (j + 2) 0)).isSome

theorem fdart_succ_left (H : HK.HKData G) (d : G.Dart) (n : ℕ) :
    H.ρ.fdart d (n + 1) = H.ρ.fdart (H.ρ.facePerm d) n := by
  first
  | rfl
  | simp only [RotationSystem.fdart, Function.iterate_succ_apply]

/-- **The forced arc at the path start** (face-permutation chain form). -/
theorem gap_arcL {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hok : arcOKL c.T = true) :
    ∀ j, j + 1 < (arcL c.T).length → ∃ d : G.Dart,
      d.fst = phiN c ((arcL c.T).getD (j + 1) 0) ∧ d.snd = phiN c ((arcL c.T).getD j 0) ∧
      H.ρ.fdart d (j + 1) = (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face c.d₀) - 1)).symm := by
  unfold arcOKL at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    Option.isSome_iff_exists] at hok
  obtain ⟨⟨⟨⟨⟨⟨hA2, hP2⟩, hAn⟩, hA0⟩, hPn⟩, ⟨⟨mY, kY⟩, hY⟩⟩, hsteps⟩ := hok
  have hlenP : (c.T.path.map Fin.val).length = c.T.path.length := by simp
  have hP2' : 2 ≤ c.T.path.length := by rw [← hlenP]; exact hP2
  set A := arcL c.T with hAdef
  set K := H.ρ.faceLen (H.ρ.face c.d₀) with hKdef
  have hKpos : 0 < K := H.ρ.faceLen_pos c.d₀
  have hpath : ∀ i, i < c.T.path.length →
      phiN c ((c.T.path.map Fin.val).getD i 0) = H.ρ.fvert c.d₀ i := by
    intro i hi
    have e1 : (c.T.path.map Fin.val).getD i 0 = (c.T.path.get ⟨i, hi⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [e1, phiN_val]
    exact c.path_eq ⟨i, hi⟩
  have hv0 : phiN c (A.getD 0 0) = H.ρ.fvert c.d₀ 0 := by
    rw [hA0, hpath 0 (by omega)]
  have hv1 : phiN c ((c.T.path.map Fin.val).getD 1 0) = H.ρ.fvert c.d₀ 1 := hpath 1 (by omega)
  have hK0 : H.ρ.fvert c.d₀ K = H.ρ.fvert c.d₀ 0 := H.ρ.fvert_faceLen c.d₀
  have hK1 : H.ρ.fvert c.d₀ (K + 1) = H.ρ.fvert c.d₀ 1 := by
    rw [HK.S3.fvert_eq_iff_mod H c.d₀]
    show (K + 1) % K = 1 % K
    exact Nat.add_mod_left K 1
  have hKs : K - 1 + 1 = K := by omega
  have hKs2 : K - 1 + 2 = K + 1 := by omega
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hmY, hY0, hY1, hY2⟩ := tri_fvert c (findTri_spec hY)
    -- A' := (fdart c.d₀ (K - 1)).symm (v_a → v_{a-1}), B := (fdart DY kY).symm (v_a → v_{a+1}),
    -- C := fdart DY (kY + 1) (v_a → arc[1])
    have hAB : H.ρ.rot (H.ρ.fdart c.d₀ (K - 1)).symm = (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).symm := by
      apply rot_fstep H c.d₀ (K - 1)
      · show (H.ρ.fdart c.d₀ (K - 1)).snd = _
        exact H.ρ.snd_fdart c.d₀ (K - 1)
      · show (H.ρ.fdart c.d₀ (K - 1)).fst = _
        rfl
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).snd = _
        rw [H.ρ.snd_fdart, hY1, hv0, hKs, hK0]
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).fst = _
        rw [hKs2, hK1, ← hv1]
        exact hY0
    have hBC : H.ρ.rot (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).symm = H.ρ.fdart (c.dart ⟨mY, hmY⟩) (kY + 1) := by
      apply rot_fstep H (c.dart ⟨mY, hmY⟩) kY
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).snd = _
        exact H.ρ.snd_fdart _ kY
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).fst = _
        rfl
      · rfl
      · exact H.ρ.snd_fdart _ (kY + 1)
    have hCA := rot_three H hBC hAB
    refine ⟨(H.ρ.fdart (c.dart ⟨mY, hmY⟩) (kY + 1)).symm, ?_, ?_, ?_⟩
    · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) (kY + 1)).snd = phiN c (A.getD 1 0)
      exact (H.ρ.snd_fdart (c.dart ⟨mY, hmY⟩) (kY + 1)).trans hY2
    · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) (kY + 1)).fst = _
      exact hY1
    · rw [fdart_succ_left, H.ρ.fdart_zero, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, hCA]
  | succ j ih =>
    intro hj
    obtain ⟨d, hd1, hd2, hdT⟩ := ih (by omega)
    have hst := hsteps j (by omega)
    rcases hx : innerNbr c.T (A.getD j 0) (A.getD (j + 1) 0) (A.getD (j + 2) 0) with _ | x
    · rw [hx] at hst
      simp at hst
    rw [hx] at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hst
    obtain ⟨⟨hxn, ⟨⟨mY, kY⟩, hY⟩⟩, ⟨⟨mZ, kZ⟩, hZ⟩⟩ := hst
    obtain ⟨hmY, hY0, hY1, hY2⟩ := tri_fvert c (findTri_spec hY)
    obtain ⟨hmZ, hZ0, hZ1, hZ2⟩ := tri_fvert c (findTri_spec hZ)
    -- d : w → u; B1 := fdart DY (kY + 1) : w → x; C1 := fdart DZ (kZ + 1) : w → w'
    have hdB : H.ρ.rot d = H.ρ.fdart (c.dart ⟨mY, hmY⟩) (kY + 1) := by
      apply rot_fstep H (c.dart ⟨mY, hmY⟩) kY
      · rw [hd1, hY1]
      · rw [hd2, hY0]
      · rfl
      · exact H.ρ.snd_fdart _ (kY + 1)
    have hBC : H.ρ.rot (H.ρ.fdart (c.dart ⟨mY, hmY⟩) (kY + 1)) = H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) (kZ + 1) := by
      apply rot_fstep H (c.dart ⟨mZ, hmZ⟩) kZ
      · show H.ρ.fvert (c.dart ⟨mY, hmY⟩) (kY + 1) = _
        rw [hY1, hZ1]
      · exact (H.ρ.snd_fdart (c.dart ⟨mY, hmY⟩) (kY + 1)).trans (hY2.trans hZ0.symm)
      · rfl
      · exact H.ρ.snd_fdart _ (kZ + 1)
    have hCd := rot_three H hBC hdB
    refine ⟨(H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) (kZ + 1)).symm, ?_, ?_, ?_⟩
    · show (H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) (kZ + 1)).snd = phiN c (A.getD (j + 2) 0)
      exact (H.ρ.snd_fdart (c.dart ⟨mZ, hmZ⟩) (kZ + 1)).trans hZ2
    · show (H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) (kZ + 1)).fst = _
      exact hZ1
    · rw [fdart_succ_left, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, hCd]
      exact hdT

/-- The arc L check passes for both orientations of the twelve cluster keys of the size-17 points. -/
theorem arcOKL_keys17 : ([1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 21, 26].all fun k =>
    arcOKL (Tree.tdxKeyT k false) && arcOKL (Tree.tdxKeyT k true)) = true := by
  decide +kernel

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.fdart_succ_left
#print axioms Erdos64.Planar.L9.gap_arcL
#print axioms Erdos64.Planar.L9.arcOKL_keys17
