/-
Erdős Problem 64 for cubic planar graphs: I-72 for the keys 3, 22, 23, 25, 26, 36 at faces of length at least 72
(agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.L72Link

/-!
# I-72 for the six keys without a 3-row

For a cluster `c ∈ Π_f` of one of the keys 3, 22, 23, 25, 26, 36 at a face `f` of length at least `72`:
* the end faces `X0`, `Xk` are not 3-faces (`endX3_start`, `endX3_end`, pairs of the key at `|f|`), and no row is a
  3-row, so every path vertex sends `1/3` (`S1315.ownVal_third`);
* links are attributed (`link_attr_k`), so `chf ≤ tab2` (`S14.chf_le_tab2`, with Lemma OT4-C);
* the R10 weight of the block is at most `wv |X0| + wv |Xk| ≤ 1/3` (`block_le`, given `Exc10`);
* `tab2 + 1/3 ≤ 17/18 |P|` (checked by `decide +kernel`, `tab2_keys_chk`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The type facts for a key without a 3-row: path of length at least 2, the rows as in the type, no row of
length 3 or 10, no type 3-face through an end vertex, and `tab2 + 1/3 ≤ 17/18 |P|`. -/
def tab2ChkB (T : ClusterType) : Bool :=
  decide (2 ≤ T.path.length) && decide (S1315.rowChkP T) &&
    (List.range (T.path.length - 1)).all (fun k =>
      decide (T.rowSizes.getD k 0 ≠ 3) && decide (T.rowSizes.getD k 0 ≠ 10)) &&
    S14.endNoB T 3 0 && S14.endNoB T 3 (T.path.length - 1) &&
    decide (S14.tab2 T + 1 / 3 ≤ 17 / 18 * (T.path.length : ℚ))

theorem wv_le (x : ℕ) : wv x ≤ 1 / 6 := by
  unfold wv
  split_ifs <;> norm_num

/-- **I-72 for a key without a 3-row** (given `Exc10` and the type facts). -/
theorem i72_of_tab2 (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (k : ℕ) (m : Bool)
    (hT : c.T = Tree.tdxKeyT k m) (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (hk27 : k ≠ 27)
    (hchk : tab2ChkB c.T = true) : CnsI72 H d₀ c := by
  simp only [tab2ChkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨⟨⟨⟨hp, hrow⟩, hrows⟩, he0⟩, he1⟩, htab⟩ := hchk
  have hS := pairsB H (H.ρ.faceLen (H.ρ.face d₀))
  have hcov : ∀ (c' : Cluster H (H.ρ.face d₀)) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' →
      1 ≤ k' → k' ≤ 36 → Tree.cnsSort k k' ∈ Tree.cnsSetB := hcovB k hk1 hk36 hk27
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hX0 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 3 :=
    endX3_start H _ h4 _ hS rfl c hc k m hT hcov (by omega) (S14.endNoB_spec he0 ⟨0, by omega⟩ rfl)
  have hXk : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 3 :=
    endX3_end H _ h4 _ hS rfl c hc k m hT hcov (by omega)
      (S14.endNoB_spec he1 ⟨c.T.path.length - 1, by omega⟩ rfl)
  have hrowlen : ∀ j, j + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ j) = c.T.rowSizes.getD j 0 :=
    fun j hj => S1315.nbr_len_row c hrow j hj
  have hown : ∀ i < c.T.path.length, ownAmt H (H.ρ.fdart c.d₀ i) ≤ 1 / 3 := by
    intro i hi
    rcases i with _ | j
    · obtain ⟨r, hr⟩ := own_zero c (by omega)
      rw [hr]
      refine le_of_eq (S1315.ownVal_third _ _ _ _ (by omega) ?_ hX0)
      rw [hrowlen 0 (by omega)]
      exact (hrows 0 (by omega)).1
    · obtain ⟨r, hr⟩ := own_succ c j
      rw [hr]
      refine le_of_eq (S1315.ownVal_third _ _ _ _ (by omega) ?_ ?_)
      · by_cases hj : j + 1 + 1 < c.T.path.length
        · rw [hrowlen (j + 1) hj]
          exact (hrows (j + 1) (by omega)).1
        · have e : j + 1 = c.T.path.length - 1 := by omega
          rw [e]
          exact hXk
      · rw [hrowlen j (by omega)]
        exact (hrows j (by omega)).1
  have hA : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0 →
      H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet :=
    fun i hi hx => link_attr_k H _ h4 _ hS rfl c hc k m hT hcov i hi hx
  have hno3 : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 ≠ 3 :=
    fun j hj => (hrows j (by omega)).1
  have hchf := S14.chf_le_tab2 H _ (by omega) _ hS rfl c hc k m hT hcov hown hA hrow hno3
  have hblk := block_le H hE d₀ c (by omega) (by omega)
    (fun j hj => by rw [hrowlen j hj]; exact (hrows j (by omega)).2)
  have h1 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)))
  have h2 := wv_le (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)))
  unfold CnsI72
  linarith

/-- The type facts of the six keys, both orientations (`decide +kernel`). -/
theorem tab2_keys_chk : ∀ m : Bool, tab2ChkB (Tree.tdxKeyT 3 m) = true ∧ tab2ChkB (Tree.tdxKeyT 22 m) = true ∧
    tab2ChkB (Tree.tdxKeyT 23 m) = true ∧ tab2ChkB (Tree.tdxKeyT 25 m) = true ∧
    tab2ChkB (Tree.tdxKeyT 26 m) = true ∧ tab2ChkB (Tree.tdxKeyT 36 m) = true := by
  decide +kernel

/-- **I-72 for the keys 3, 22, 23, 25, 26, 36** at faces of length at least `72`, given `Exc10`. -/
theorem l72_i72_tab2 (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (k : ℕ)
    (hk : k = 3 ∨ k = 22 ∨ k = 23 ∨ k = 25 ∨ k = 26 ∨ k = 36) (m : Bool) (hT : c.T = Tree.tdxKeyT k m) :
    CnsI72 H d₀ c := by
  have hchk : tab2ChkB (Tree.tdxKeyT k m) = true := by
    obtain ⟨h3, h22, h23, h25, h26, h36⟩ := tab2_keys_chk m
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact i72_of_tab2 H hE d₀ hn c hc k m hT (by omega) (by omega) (by omega) (by rw [hT]; exact hchk)

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.i72_of_tab2
#print axioms Erdos64.Planar.Top.L72.tab2_keys_chk
#print axioms Erdos64.Planar.Top.L72.l72_i72_tab2
