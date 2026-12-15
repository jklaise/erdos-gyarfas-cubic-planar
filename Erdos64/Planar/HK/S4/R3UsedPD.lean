/-
Erdős Problem 64 for cubic planar graphs: the two-gap (P-disjoint) used set and its shortened lengths (agent R3P).
-/
module

public import Erdos64.Planar.HK.S3.CtcUsed

/-!
# The P-disjoint used set

For two clusters with P-disjoint paths (side 1 at `[0, m1)`, side 2 at `[a, a + m2)`, `m1 ≤ a`, `a + m2 ≤ L`):

* `pdE L m1 a m2`: both paths and every position `≥ L` (the base used set);
* `pdU vr n1 n2 L m1 a m2`: `pdE` and every position `j < L` whose vertex is a cluster vertex (the contacts).

Results: the shortened placement and length of the base set (`pdE_sig_a`, `pdE_sig_L`: each gap keeps
`min g 2` positions, `sig_gap`); the contact hypotheses `CtcHypW` for `pdU` (`pd_ctcHypW`); monotonicity
(`sig E ≤ sig U`, and on the interval `[a, L)`: `sig_interval_mono`); the upper bound
`sig U q ≤ sig E q + 4 (|tf1| + |tf2|)` for every `q` (`pd_sig_upper`, the two-gap version of `ctc_sig_upper`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The P-disjoint base used set: both paths and every position `≥ L`. -/
def pdE (L m1 a m2 : ℕ) (j : ℕ) : Bool :=
  decide (j < m1) || decide (a ≤ j ∧ j < a + m2) || decide (L ≤ j)

open Classical in
/-- The P-disjoint used set with the contacts: `pdE` and every position `j < L` with a cluster vertex. -/
noncomputable def pdU (vr : ℕ → ℕ → V) (n1 n2 L m1 a m2 : ℕ) (j : ℕ) : Bool :=
  pdE L m1 a m2 j || decide (j < L ∧ ∃ s v : ℕ, (s = 1 ∧ v < n1 ∨ s = 2 ∧ v < n2) ∧ vr s v = vr 0 j)

theorem pdE_iff {L m1 a m2 j : ℕ} :
    pdE L m1 a m2 j = true ↔ (j < m1 ∨ (a ≤ j ∧ j < a + m2)) ∨ L ≤ j := by
  unfold pdE
  simp only [Bool.or_eq_true, decide_eq_true_eq]

theorem pdE_false {L m1 a m2 j : ℕ} (h : ¬ ((j < m1 ∨ (a ≤ j ∧ j < a + m2)) ∨ L ≤ j)) :
    pdE L m1 a m2 j = false := by
  rw [← Bool.not_eq_true, pdE_iff]
  exact h

theorem pdU_of_E {vr : ℕ → ℕ → V} {n1 n2 L m1 a m2 j : ℕ} (h : pdE L m1 a m2 j = true) :
    pdU vr n1 n2 L m1 a m2 j = true := by
  simp [pdU, h]

theorem pdU_cases {vr : ℕ → ℕ → V} {n1 n2 L m1 a m2 j : ℕ} (h : pdU vr n1 n2 L m1 a m2 j = true) :
    pdE L m1 a m2 j = true ∨ (j < L ∧ ∃ s v : ℕ, (s = 1 ∧ v < n1 ∨ s = 2 ∧ v < n2) ∧ vr s v = vr 0 j) := by
  unfold pdU at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

/-! ### Gaps -/

/-- An unused position strictly inside a gap (both neighbours unused) has weight `0`. -/
theorem wt_zero_of_gap {U : ℕ → Bool} {x : ℕ} (h1 : 2 ≤ x) (hm : U (x - 1) = false) (hx : U x = false)
    (hp : U (x + 1) = false) : wt U x = 0 := by
  rw [ctc_wt_eq]
  have : ctcNb U x = false := by
    unfold ctcNb
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨by omega, hm⟩, hx⟩, hp⟩
  simp [this]

/-- **A gap.** After the used position `p`, `g` unused positions closed by the used position `p + g + 1` keep
`min g 2` positions. -/
theorem sig_gap {U : ℕ → Bool} {p g : ℕ} (hp : U p = true)
    (hgap : ∀ i, 1 ≤ i → i ≤ g → U (p + i) = false) (hq : U (p + g + 1) = true) :
    sig U (p + g + 1) = sig U p + 1 + min g 2 := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · rw [show p + 0 + 1 = p + 1 by omega, sig_succ, wt_of_used hp]
      omega
    · rw [show p + 1 + 1 = p + 2 by omega, sig_add_two hp]
      omega
  · -- the positions `p + 2 … p + g - 1` have weight `0`
    have hmid : ∀ k, k + 2 ≤ g → sig U (p + 2 + k) = sig U p + 2 := by
      intro k
      induction k with
      | zero => intro _; simpa using sig_add_two hp
      | succ k ih =>
        intro hk
        rw [show p + 2 + (k + 1) = (p + 2 + k) + 1 by omega, sig_succ, ih (by omega)]
        have hw : wt U (p + 2 + k) = 0 := by
          apply wt_zero_of_gap (by omega)
          · have := hgap (k + 1) (by omega) (by omega)
            rw [show p + 2 + k - 1 = p + (k + 1) by omega]
            exact this
          · have := hgap (k + 2) (by omega) (by omega)
            rw [show p + 2 + k = p + (k + 2) by omega]
            exact this
          · have := hgap (k + 3) (by omega) (by omega)
            rw [show p + 2 + k + 1 = p + (k + 3) by omega]
            exact this
        omega
    have h1 := hmid (g - 2) (by omega)
    rw [show p + 2 + (g - 2) = p + g by omega] at h1
    have hw : wt U (p + g) = 1 := by
      rw [ctc_wt_eq]
      have : ctcNb U (p + g) = true := by
        unfold ctcNb
        simp only [Bool.or_eq_true]
        exact Or.inr hq
      simp [this]
    rw [sig_succ, h1, hw]
    omega

/-- A run of used positions starting at `0`. -/
theorem sig_run0 {U : ℕ → Bool} {m : ℕ} (h : ∀ i, i < m → U i = true) : sig U m = m := by
  have := ctc_sig_tail (U := U) 0 m (fun i hi => by simpa using h i hi)
  simpa [sig_zero] using this

/-- **The shortened placement of the base set.** -/
theorem pdE_sig_a {L m1 a m2 : ℕ} (hm1 : 1 ≤ m1) (ha : m1 ≤ a) (hm2 : 1 ≤ m2) (haL : a + m2 ≤ L) :
    sig (pdE L m1 a m2) a = m1 + min (a - m1) 2 := by
  have hrun : ∀ i, i < m1 → pdE L m1 a m2 i = true := fun i hi => pdE_iff.2 (Or.inl (Or.inl hi))
  rcases Nat.eq_or_lt_of_le ha with he | hlt
  · subst he
    rw [sig_run0 hrun]
    omega
  · have hgap := sig_gap (U := pdE L m1 a m2) (p := m1 - 1) (g := a - m1)
      (pdE_iff.2 (by omega))
      (fun i hi1 hi2 => pdE_false (by omega))
      (by rw [show m1 - 1 + (a - m1) + 1 = a by omega]; exact pdE_iff.2 (by omega))
    rw [show m1 - 1 + (a - m1) + 1 = a by omega] at hgap
    rw [hgap, sig_run0 (m := m1 - 1) (fun i hi => hrun i (by omega))]
    omega

/-- **The shortened length of the base set.** -/
theorem pdE_sig_L {L m1 a m2 : ℕ} (hm1 : 1 ≤ m1) (ha : m1 ≤ a) (hm2 : 1 ≤ m2) (haL : a + m2 ≤ L) :
    sig (pdE L m1 a m2) L = m1 + min (a - m1) 2 + m2 + min (L - a - m2) 2 := by
  have hA := pdE_sig_a hm1 ha hm2 haL
  have htail : ∀ d, d ≤ m2 → sig (pdE L m1 a m2) (a + d) = sig (pdE L m1 a m2) a + d := fun d hd =>
    ctc_sig_tail (U := pdE L m1 a m2) a d (fun i hi => pdE_iff.2 (by omega))
  rcases Nat.eq_or_lt_of_le haL with he | hlt
  · have h1 : sig (pdE L m1 a m2) L = sig (pdE L m1 a m2) (a + m2) := by rw [he]
    rw [h1, htail m2 le_rfl, hA]
    omega
  · have hgap := sig_gap (U := pdE L m1 a m2) (p := a + m2 - 1) (g := L - a - m2)
      (pdE_iff.2 (by omega))
      (fun i hi1 hi2 => pdE_false (by omega))
      (by rw [show a + m2 - 1 + (L - a - m2) + 1 = L by omega]; exact pdE_iff.2 (Or.inr le_rfl))
    rw [show a + m2 - 1 + (L - a - m2) + 1 = L by omega] at hgap
    have h2 := htail (m2 - 1) (by omega)
    rw [show a + (m2 - 1) = a + m2 - 1 by omega] at h2
    rw [hgap, h2, hA]
    omega

/-! ### Monotonicity -/

/-- The weights are monotone in the used set. -/
theorem wt_mono {E U : ℕ → Bool} (hEU : ∀ x, E x = true → U x = true) (x : ℕ) : wt E x ≤ wt U x := by
  rw [ctc_wt_eq, ctc_wt_eq]
  by_cases hE : ctcNb E x = true
  · rw [if_pos hE, if_pos (ctcNb_mono hEU x hE)]
  · rw [if_neg hE]
    exact Nat.zero_le _

/-- **Monotonicity on an interval.** -/
theorem sig_interval_mono {E U : ℕ → Bool} (hEU : ∀ x, E x = true → U x = true) (a : ℕ) :
    ∀ d, sig E (a + d) + sig U a ≤ sig U (a + d) + sig E a
  | 0 => by
    show sig E a + sig U a ≤ sig U a + sig E a
    omega
  | d + 1 => by
    have ih := sig_interval_mono hEU a d
    rw [show a + (d + 1) = a + d + 1 by omega, sig_succ, sig_succ]
    have := wt_mono hEU (a + d)
    omega

theorem pdE_le_pdU {vr : ℕ → ℕ → V} {n1 n2 L m1 a m2 : ℕ} :
    ∀ x, pdE L m1 a m2 x = true → pdU vr n1 n2 L m1 a m2 x = true := fun _ h => pdU_of_E h

/-! ### The contact hypotheses and the upper bound (W realization) -/

/-- The contact hypotheses for `pdU`. -/
theorem pd_ctcHypW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : RealizationW H P f) {m1 a m2 : ℕ}
    (hm1 : 1 ≤ m1) (hL : 0 < P.L) : CtcHypW Rl (pdU Rl.Vr P.n1 P.n2 P.L m1 a m2) where
  h0 := pdU_of_E (pdE_iff.2 (Or.inl (Or.inl (by omega))))
  hUL := pdU_of_E (pdE_iff.2 (Or.inr le_rfl))
  hL := hL
  ctc := fun s v j hv hR => by
    by_cases hj : j < P.L
    · unfold pdU
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨hj, s, v, hv, hR.trans (Rl.hR0 j hj)⟩
    · exact pdU_of_E (pdE_iff.2 (Or.inr (by omega)))

section W

variable {H : HK.HKData G} {f : H.ρ.Face}

/-- A path vertex on `f` is at a position of `E`, when the path positions are in `E`. -/
theorem pd_path_pos {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)}
    (Rl : RealizationW H (pairOf T1 T2 L a order) f) {E : ℕ → Bool}
    (hpos1 : ∀ i, i < T1.path.length → E i = true)
    (hpos2 : ∀ i, i < T2.path.length → E ((a + i) % L) = true) {s v j : ℕ}
    (hs : s = 1 ∨ s = 2) (hj : j < L) (hvj : Rl.Vr s v = Rl.R j)
    (hp : v ∈ (ctcTOf T1 T2 s).path.map Fin.val) : E j = true := by
  have hRinj : ∀ p q, p < L → q < L → Rl.R p = Rl.R q → p = q := by
    intro p q hp hq hpq
    by_contra hne
    have h1 := Rl.hV0inj p q hp hq hne
    rw [← Rl.hR0 p hp, ← Rl.hR0 q hq] at h1
    exact h1 hpq
  rcases hs with rfl | rfl
  · have hp' : v ∈ T1.path.map Fin.val := by simpa [ctcTOf] using hp
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hp'
    have hi' : i < (pairOf T1 T2 L a order).path1.length := by simpa [pairOf] using hi
    have hr := Rl.hpath1 i hi'
    have hgi : (pairOf T1 T2 L a order).path1.getD i 0 = v := by
      show (T1.path.map Fin.val).getD i 0 = v
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simpa using hvi
    rw [hgi] at hr
    have hil : i < T1.path.length := by simpa using hi
    have hm : T1.path.length ≤ L := by
      have := Rl.hm1
      simpa [pairOf] using this
    have hji : j = i := hRinj j i hj (by omega) (hvj.symm.trans hr)
    rw [hji]
    exact hpos1 i hil
  · have hp' : v ∈ T2.path.map Fin.val := by simpa [ctcTOf] using hp
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hp'
    have hi' : i < (pairOf T1 T2 L a order).path2.length := by simpa [pairOf] using hi
    have hr := Rl.hpath2 i hi'
    have hgi : (pairOf T1 T2 L a order).path2.getD i 0 = v := by
      show (T2.path.map Fin.val).getD i 0 = v
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simpa using hvi
    rw [hgi] at hr
    have hil : i < T2.path.length := by simpa using hi
    have hmod : (a + i) % L < L := Nat.mod_lt _ (by omega)
    have hji : j = (a + i) % L := hRinj j _ hj hmod (hvj.symm.trans hr)
    rw [hji]
    exact hpos2 i hil

/-- **The upper bound** (two-gap version of `ctc_sig_upper`), at every `q`. -/
theorem pd_sig_upper {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)}
    (Rl : RealizationW H (pairOf T1 T2 L a order) f) (h4 : 4 ≤ L) {tf1 tf2 : List ℕ}
    (hc1 : ctcCovT T1 tf1 = true) (hc2 : ctcCovT T2 tf2 = true) {m1 m2 : ℕ}
    (hpos1 : ∀ i, i < T1.path.length → pdE L m1 a m2 i = true)
    (hpos2 : ∀ i, i < T2.path.length → pdE L m1 a m2 ((a + i) % L) = true) (q : ℕ) :
    sig (pdU Rl.Vr T1.n T2.n L m1 a m2) q ≤ sig (pdE L m1 a m2) q + 4 * (tf1.length + tf2.length) := by
  obtain ⟨ks1, hl1, hks1⟩ := ctc_blocks Rl h4 1 (Or.inl rfl) tf1
  obtain ⟨ks2, hl2, hks2⟩ := ctc_blocks Rl h4 2 (Or.inr rfl) tf2
  have hR0 : ∀ j, j < L → Rl.R j = Rl.Vr 0 j := fun j hj => Rl.hR0 j hj
  have claim1 : ∀ y, pdU Rl.Vr T1.n T2.n L m1 a m2 y = true →
      pdE L m1 a m2 y = true ∨ ∃ kt ∈ ks1 ++ ks2, kt < L ∧ (y = kt ∨ y = (kt + 1) % L) := by
    intro y hy
    rcases pdU_cases hy with hE | ⟨hyL, s, v, hsv, hvy⟩
    · exact Or.inl hE
    · have hvy' : Rl.Vr s v = Rl.R y := hvy.trans (hR0 y hyL).symm
      have hs12 : s = 1 ∨ s = 2 := by omega
      rcases ctc_vertex_casesW Rl h4 hc1 hc2 hsv hyL hvy' with hp | ⟨k, hk, hon⟩
      · exact Or.inl (pd_path_pos Rl hpos1 hpos2 hs12 hyL hvy' hp)
      · right
        rcases hs12 with rfl | rfl
        · obtain ⟨kt, hkt, h⟩ := hks1 k (by simpa using hk) y hyL v hon hvy'
          exact ⟨kt, List.mem_append_left _ hkt, h⟩
        · obtain ⟨kt, hkt, h⟩ := hks2 k (by simpa using hk) y hyL v hon hvy'
          exact ⟨kt, List.mem_append_right _ hkt, h⟩
  have hwin : ∀ x, x < q → ctcNb (pdU Rl.Vr T1.n T2.n L m1 a m2) x = true →
      ctcNb (pdE L m1 a m2) x = true ∨ ∃ k ∈ ks1 ++ ks2, k ≤ x + 1 ∧ x ≤ k + 2 := by
    intro x _ hnb
    by_cases hx1 : x ≤ 1
    · left
      simp [ctcNb, hx1]
    · unfold ctcNb at hnb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnb
      have key : ∀ y, (y = x - 1 ∨ y = x ∨ y = x + 1) → pdU Rl.Vr T1.n T2.n L m1 a m2 y = true →
          ctcNb (pdE L m1 a m2) x = true ∨ ∃ k ∈ ks1 ++ ks2, k ≤ x + 1 ∧ x ≤ k + 2 := by
        intro y hy hU
        rcases claim1 y hU with hE | ⟨kt, hkt, hktL, hyk⟩
        · left
          unfold ctcNb
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rcases hy with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr hE))
          · exact Or.inl (Or.inr hE)
          · exact Or.inr hE
        · rcases hyk with hyk | hyk
          · right
            exact ⟨kt, hkt, by omega, by omega⟩
          · rcases tdx_succ_mod hktL with ⟨e1, _⟩ | ⟨e1, _⟩
            · rw [e1] at hyk
              right
              exact ⟨kt, hkt, by omega, by omega⟩
            · rw [e1] at hyk
              exfalso
              omega
      rcases hnb with ((h1 | h1) | h1) | h1
      · exact absurd h1 hx1
      · exact key (x - 1) (Or.inl rfl) h1
      · exact key x (Or.inr (Or.inl rfl)) h1
      · exact key (x + 1) (Or.inr (Or.inr rfl)) h1
  have hb := ctc_sig_window (U := pdU Rl.Vr T1.n T2.n L m1 a m2) (E := pdE L m1 a m2) q (ks1 ++ ks2) hwin
  rw [List.length_append, hl1, hl2] at hb
  exact hb

end W

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.pdE_sig_L
#print axioms Erdos64.Planar.HK.S3.Tree.pd_sig_upper
#print axioms Erdos64.Planar.HK.S3.Tree.sig_interval_mono
