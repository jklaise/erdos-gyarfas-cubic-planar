/-
Erdős Problem 64 for cubic planar graphs: faces of length 15 from the pairs at 15 (agent S1315, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S1315Spoke
public import Erdos64.Planar.Top.Brg15
public import Erdos64.Planar.Top.M3Use

/-!
# Faces of length 15 (`BoundMidLowAt H 15`) from the 19 pairs of `pairs15Open`

At length 15 no face next to `f` is a `3`-face (`15 + 3 = 2 + 16`), so every vertex of `f` sends `1/3` to `f`
(`own_third15`). With link attribution at 15 (`link_attr`, the pairs at 15 and the T-list), the charge of a cluster
is at most `tab` of its type (`chf_le_tab`): the keys `3, 22, 23, 25, 26, 36` give `4/3, 2, 3, 2, 2, 2` (`u15`).
The table closes the bridge at 15 with a split on the number of key-23 clusters (`cert15s`): at most `3`
(dual `(cap, x23 ≤ 3) = (1/3, 1/3)`), or at least `4` (dual `(cap, x23 ≥ 4) = (2/3, 1)`). Both leaves are tight.
M-2 (`m2_chainPosAt`) and M-3 (`m3_vsAt`) are PROVED.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S1315

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Local facts at length 15 -/

/-- At a face of length 15 no neighbour face has length 3 (`15 + 3 = 2 + 16`). -/
theorem nbr_ne_three15 (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 15) (j : ℕ) :
    H.ρ.faceLen (H.ρ.nbr d j) ≠ 3 := by
  intro h3
  refine H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _ (S12.nbr_ne_face' H d j) ?_
    (H.faceAdj_comm (S12.faceAdj_nbr H d j))
  rw [hL, h3] <;> norm_num

/-- Rules 12-15 with no `3`-face at the vertex: `1/3`. -/
theorem ownVal_third (a b c : ℕ) (r : Prop) (ha : a ≠ 3) (hb : b ≠ 3) (hc : c ≠ 3) :
    ownVal a b c r = 1 / 3 := by
  have h12 : ¬ P12 a b c := by unfold P12; omega
  have h13 : ¬ P13 a b c := by unfold P13; omega
  have h14 : ¬ P14 a b c := by unfold P14; omega
  unfold ownVal
  rw [if_neg h12, if_neg h13, if_neg h14]

/-- **Every vertex of a face of length 15 sends `1/3` to it.** -/
theorem own_third15 (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 15) (j : ℕ) :
    ownAmt H (H.ρ.fdart d j) = 1 / 3 := by
  have key : ∀ j', ownAmt H (H.ρ.fdart d (j' + 1)) = 1 / 3 := by
    intro j'
    rw [S12.ownAmt_succ, hL]
    exact ownVal_third _ _ _ _ (by norm_num) (nbr_ne_three15 H d hL _) (nbr_ne_three15 H d hL _)
  cases j with
  | zero =>
    have e : H.ρ.fdart d 0 = H.ρ.fdart d (14 + 1) := by
      rw [show (14 + 1 : ℕ) = 0 + H.ρ.faceLen (H.ρ.face d) by omega, H.ρ.fdart_add_faceLen]
    rw [e]
    exact key 14
  | succ j => exact key j

/-- Two clusters of a face of length 15 have a key pair of `pairs15` (the T-list). -/
theorem hcov15 (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 15) :
    ∀ (c c' : Cluster H f) (k k' : ℕ) (m m' : Bool), c.T = Tree.tdxKeyT k m →
      c'.T = Tree.tdxKeyT k' m' → 1 ≤ k → k ≤ 36 → 1 ≤ k' → k' ≤ 36 →
        Tree.cnsSort k k' ∈ {p : ℕ × ℕ | p ∈ pairs15} := by
  intro c c' k k' m m' hT hT' hk1 hk36 hk1' hk36'
  rcases keys15_cover k (by omega) hk1 with ha | he
  · rcases keys15_cover k' (by omega) hk1' with ha' | he'
    · exact pairs15_complete k ha k' ha'
    · exact (excl15_absurd H hf c' k' m' he' hT').elim
  · exact (excl15_absurd H hf c k m he hT).elim

/-! ### The table at length 15 -/

/-- The per-key bounds at length 15 (keys `3, 22, 23, 25, 26, 36`). -/
def u15 (k : ℕ) : ℚ := if k = 3 then 4 / 3 else if k = 23 then 3 else 2

theorem rowChk15 : ∀ k ∈ allowed15, ∀ m : Bool, rowChkP (Tree.tdxKeyT k m) := by
  decide +kernel

theorem tab15_le : ∀ k ∈ allowed15, ∀ m : Bool, tab (Tree.tdxKeyT k m) ≤ u15 k := by
  decide +kernel

/-- **Table 5.4 at length 15, in the weak form `u15`**, from the pairs at 15. -/
theorem s1315_chfTable15 (H : HK.HKData G) (hP : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2) :
    ChfTableAt H 15 allowed15 u15 := by
  intro d₀ hf c hc k m hk hT
  have hS : ∀ p ∈ {p : ℕ × ℕ | p ∈ pairs15}, TdxPairAt H 15 p.1 p.2 :=
    fun p hp => pairs15_ok H hP p hp
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = 15 := by rw [c.face_d₀]; exact hf
  have hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤ 1 / 3 :=
    fun i _ => le_of_eq (own_third15 H c.d₀ hL i)
  have hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet :=
    fun i hi => link_attr H 15 (by norm_num) {p : ℕ × ℕ | p ∈ pairs15} hS hf (hcov15 H hf) c hc i hi
  have hrow : rowChkP c.T := by
    rw [hT]
    exact rowChk15 k hk m
  have hno3 : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 ≠ 3 := by
    intro j hj
    rw [← nbr_len_row c hrow j hj]
    exact nbr_ne_three15 H c.d₀ hL j
  calc chf H c ≤ tab c.T := chf_le_tab H c hown hA hrow hno3
    _ = tab (Tree.tdxKeyT k m) := by rw [hT]
    _ ≤ u15 k := tab15_le k hk m

/-! ### The certificate and the faces of length 15 -/

/-- The split on the number of key-23 clusters: at most `3`, or at least `4`. -/
def cert15s : Cert :=
  .split (fun j => if j = 23 then 1 else 0) 3 (.dual [1 / 3, 1 / 3]) (.dual [2 / 3, 1])

theorem cert15s_ok : cert15s.ok allowed15 (fun j => u15 j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((15 : ℕ) : ℚ) - 4 - 1 / 3 * ((15 : ℕ) : ℚ)) [capRow Tree.tdxM 15] = true := by
  decide +kernel

/-- **Faces of length 15** from the 19 pairs of `pairs15Open` at length 15 (no other input). -/
theorem s1315_face15_of (H : HK.HKData G) (hP : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2) :
    BoundMidLowAt H 15 :=
  brg_face15_of H hP (m2_chainPosAt H 15 (by norm_num)) (m3_vsAt H 15 (by norm_num)) u15 cert15s cert15s_ok
    (s1315_chfTable15 H hP)

end Erdos64.Planar.Top.S1315

end

#print axioms Erdos64.Planar.Top.S1315.own_third15
#print axioms Erdos64.Planar.Top.S1315.rowChk15
#print axioms Erdos64.Planar.Top.S1315.tab15_le
#print axioms Erdos64.Planar.Top.S1315.s1315_chfTable15
#print axioms Erdos64.Planar.Top.S1315.cert15s_ok
#print axioms Erdos64.Planar.Top.S1315.s1315_face15_of
