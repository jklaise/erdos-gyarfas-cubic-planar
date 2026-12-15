/-
Erdős Problem 64 for cubic planar graphs: faces of length 17 without the pair (27, 27) as an input (agent RP27,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.R10FGlue17
public import Erdos64.Planar.Top.RP27K27Tab
public import Erdos64.Planar.Top.RP27Repl
public import Erdos64.Planar.Top.BR10Key
public import Erdos64.Planar.Top.N2S.N2S17

/-!
# Faces of length 17 without the pair (27, 27)

The representatives `R0` of `Π_f` (`cns_exists_reps2`) split by `D = p27D R0`, the mirror key-27 members of `R0` in a
survivor relation `Surv27` with a member of `R0` (`RP27Repl.lean`).
* `D = ∅`: `R0` is path-disjoint (`brg_disjoint_S2` with `cnsSetB`: by the field (hit) of `p27_fam_of`, two key-27
  members of `R0 \ D` never overlap), and the route of T54M and R10F applies to `R0`: the BOOK bound, Table 5.4
  (`table17B` with `p27_key27Tab17`), Form C, the point list (`pts17_of`) and R10F's engine input `Arr17ClosedR`
  (REPS, `FamOK`, `FamRest17`, `GapCover`).
* `D ≠ ∅`: the replaced family `(R0 \ D) ∪ A`, `A = D.image t3rOf` (`p27_fam_of`), with `chf ≤ 5/3` on `A`
  (`p27_t3r_chf`: T54M's general bound `chf_genW` and the windows of the removed member, no `Exc10`) and the linear
  certificate `cert17`: with Form C at most one kept key-27 member, so the total gain is at most `43/6` (two or more
  `=F` members) or `19/3` (at most one), both below `22/3`. No point list and no engine.
`boundMidLowAt17_R1`: `BoundMidLowAt H 17` from `N1RestAt H 17` and `Arr17ClosedR H` only.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The bound of `T3R'` without `Exc10` -/

/-- The finite check of the `T3R'` bound (T54M's `tabW`, no R10 weights): rows `[3]`, the end face after the path a
6-face, the end face before it not a 6- or 9-face. -/
theorem t3r_tabW_fin : ∀ a < 9, a + 3 ≠ 6 → a + 3 ≠ 9 → T54M.tabW [3] 2 [] [] [] (a + 3) 6 ≤ 5 / 3 := by
  decide +kernel

theorem t3r_tabW (X : ℕ) (h3 : 3 ≤ X) (h6 : X ≠ 6) (h9 : X ≠ 9) :
    T54M.tabW [3] 2 [] [] [] (L72.cl X) (L72.cl 6) ≤ 5 / 3 := by
  have hc : L72.cl 6 = 6 := rfl
  rw [hc]
  have hcl : L72.cl X - 3 < 9 := by unfold L72.cl; omega
  have hcl3 : L72.cl X - 3 + 3 = L72.cl X := by unfold L72.cl; omega
  have h1 := t3r_tabW_fin (L72.cl X - 3) hcl (by rw [hcl3]; unfold L72.cl; omega)
    (by rw [hcl3]; unfold L72.cl; omega)
  rwa [hcl3] at h1

/-- **The bound of `T3R'` without `Exc10`**: the `T3R'` cluster `a` of a mirror key-27 cluster `e` (type `(3)`, the
start dart of `e`) has `chf ≤ 5/3` when the face before the path of `e` is not a 6- or 9-face. -/
theorem p27_t3r_chf (H : HK.HKData G) (d₀ : G.Dart) (h12 : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (e a : Cluster H (H.ρ.face d₀)) (hT : e.T = Tree.tdxKeyT 27 true)
    (ha : a.T = hk01) (had : a.d₀ = e.d₀)
    (h6 : H.ρ.faceLen (H.ρ.nbr e.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 6)
    (h9 : H.ρ.faceLen (H.ρ.nbr e.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9) :
    chf H a ≤ 5 / 3 := by
  have hp : a.T.path.length = 2 := by rw [ha]; exact hk01_len
  have hrs : a.T.rowSizes = [3] := by rw [ha]; decide +kernel
  have hrow : S1315.rowChkP a.T := by rw [ha]; decide +kernel
  have hg := T54M.chf_genW H d₀ (by omega) h128 a [] [] [] (by omega) hrow
    (fun i _ h => by simp at h) (fun k _ _ h => by simp at h) (fun s h => by simp at h)
  refine le_trans hg ?_
  have h6' : H.ρ.faceLen (H.ρ.nbr e.d₀ 1) = 6 := by
    rw [row27 e hT 1 (by norm_num), keyT27_rows_true]
    rfl
  rw [hrs, hp, had, show (2 : ℕ) - 1 = 1 from rfl, h6']
  exact t3r_tabW _ (H.three_le_faceLen _) h6 h9

/-! ### The values of the kept members by key -/

/-- The largest class value of a key at length 17 (`u17` over the classes of the key). -/
def umax17 (k : ℕ) : ℚ :=
  ([0, 3 / 2, 8 / 3, 1, 8 / 3, 10 / 3, 4, 11 / 3, 4, 5, 16 / 3, 2, 8 / 3, 11 / 3, 29 / 6, 25 / 6, 16 / 3, 20 / 3,
    13 / 3, 8 / 3, 23 / 6, 8 / 3, 2, 8 / 3, 9 / 2, 7 / 6, 2, 11 / 3, 19 / 6, 13 / 3, 23 / 6, 11 / 2, 17 / 3, 19 / 6,
    13 / 3, 20 / 3, 2] : List ℚ).getD k 0

theorem umax17_k1 : ∀ v ∈ [0, 1, 2], u17 v ≤ umax17 1 := by decide +kernel

theorem umax17_k2 : ∀ v ∈ [3, 4], u17 v ≤ umax17 2 := by decide +kernel

theorem umax17_code : ∀ k ∈ allKeys, k ≠ 1 → k ≠ 2 →
    (R10F.Arr17K.codeOfKey k < 23 → u17 (R10F.Arr17K.codeOfKey k) ≤ umax17 k) ∧
      (¬ R10F.Arr17K.codeOfKey k < 23 → uW k ≤ umax17 k) := by
  decide +kernel

/-- The class value of a cluster at length 17 is at most `umax17` of its key. -/
theorem u17_le_umax17 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : u17 (v17 c) ≤ umax17 (keyOf c) := by
  have hk := keyOf_mem_allKeys c
  by_cases h1 : keyOf c = 1
  · have hlt : R10F.Arr17K.classOf c < 23 := by
      rw [cls_k1 c h1]
      split_ifs <;> norm_num
    rw [v17_lt c hlt, cls_k1 c h1, h1]
    split_ifs <;> exact umax17_k1 _ (by simp)
  · by_cases h2 : keyOf c = 2
    · have hlt : R10F.Arr17K.classOf c < 23 := by
        rw [cls_k2 c h2]
        split_ifs <;> norm_num
      rw [v17_lt c hlt, cls_k2 c h2, h2]
      split_ifs <;> exact umax17_k2 _ (by simp)
    · have hco : R10F.Arr17K.classOf c = R10F.Arr17K.codeOfKey (keyOf c) := by
        simp only [R10F.Arr17K.classOf]
        rw [if_neg h1, if_neg h2]
      obtain ⟨hA, hB⟩ := umax17_code (keyOf c) hk h1 h2
      by_cases hlt : R10F.Arr17K.classOf c < 23
      · rw [v17_lt c hlt, hco]
        exact hA (by rw [← hco]; exact hlt)
      · rw [v17_ge c hlt, u17_big]
        exact hB (by rw [← hco]; exact hlt)

/-! ### The linear certificate -/

/-- Per key, with Form C (no six-type, at most one key-27 member). -/
theorem pcF2 : ∀ k ∈ allKeys, umax17 k - (Tree.tdxM k : ℚ) / 3 ≤
    (Tree.tdxM k : ℚ) / 4 + (keyMF k : ℚ) / 3 - 9 / 4 * (if k = 27 then (1 : ℚ) else 0) +
      1 / 3 * (keySix k : ℚ) := by
  decide +kernel

/-- Per key, without Form C (only one `=F` member). -/
theorem pcF1 : ∀ k ∈ allKeys, umax17 k - (Tree.tdxM k : ℚ) / 3 ≤
    (Tree.tdxM k : ℚ) / 3 + 1 / 3 * (if k = 27 then (1 : ℚ) else 0) +
      2 * ((keyFN k : ℚ) - (if k = 27 then (1 : ℚ) else 0)) := by
  decide +kernel

/-- Per key: `keyMF 27 = 9`, `keyFN 27 = 1`. -/
theorem pcM9 : ∀ k ∈ allKeys, 9 * (if k = 27 then (1 : ℚ) else 0) ≤ (keyMF k : ℚ) ∧
    (if k = 27 then (1 : ℚ) else 0) ≤ (keyFN k : ℚ) := by
  decide +kernel

/-- **The linear certificate at 17** for a kept family `K` and `nA ≥ 1` replacement clusters of path length 2 and value
`5/3` (each paired with a kept key-27 member): the total gain is at most `22/3`. -/
theorem cert17 {H : HK.HKData G} {f : H.ρ.Face} (K : Finset (Cluster H f)) (nA : ℕ) (hA1 : 1 ≤ nA)
    (hpair : nA ≤ (K.filter (fun c => keyOf c = 27)).card)
    (hcap : ∑ c ∈ K, (c.T.path.length : ℚ) + 2 * (nA : ℚ) ≤ 17)
    (hC : 2 ≤ ∑ c ∈ K, keyFN (keyOf c) →
      ∑ c ∈ K, (keyMF (keyOf c) : ℚ) + 6 * min (∑ c ∈ K, (keySix (keyOf c) : ℚ)) 2 ≤ 14) :
    ∑ c ∈ K, (umax17 (keyOf c) - (c.T.path.length : ℚ) / 3) + nA ≤ 22 / 3 := by
  have hlenk : ∀ c : Cluster H f, (c.T.path.length : ℚ) = (Tree.tdxM (keyOf c) : ℚ) := fun c => by
    rw [pathLen_keyOf c]
  have hI : ∑ c ∈ K, (if keyOf c = 27 then (1 : ℚ) else 0) = ((K.filter (fun c => keyOf c = 27)).card : ℚ) := by
    rw [Finset.sum_boole]
  have hpairQ : (nA : ℚ) ≤ ((K.filter (fun c => keyOf c = 27)).card : ℚ) := by exact_mod_cast hpair
  have hA1Q : (1 : ℚ) ≤ nA := by exact_mod_cast hA1
  have hM9 : 9 * ∑ c ∈ K, (if keyOf c = 27 then (1 : ℚ) else 0) ≤ ∑ c ∈ K, (keyMF (keyOf c) : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => (pcM9 (keyOf c) (keyOf_mem_allKeys c)).1)
  have hF1 : ∑ c ∈ K, (if keyOf c = 27 then (1 : ℚ) else 0) ≤ ∑ c ∈ K, (keyFN (keyOf c) : ℚ) :=
    Finset.sum_le_sum (fun c _ => (pcM9 (keyOf c) (keyOf_mem_allKeys c)).2)
  by_cases h2 : 2 ≤ ∑ c ∈ K, keyFN (keyOf c)
  · have hC' := hC h2
    have hσ : ∑ c ∈ K, (keySix (keyOf c) : ℚ) = 0 := by
      by_contra hne
      have hN : (∑ c ∈ K, keySix (keyOf c)) ≠ 0 := by
        intro h0
        apply hne
        rw [← Nat.cast_sum, h0, Nat.cast_zero]
      have hge : (1 : ℚ) ≤ ∑ c ∈ K, (keySix (keyOf c) : ℚ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
      have hmin : (1 : ℚ) ≤ min (∑ c ∈ K, (keySix (keyOf c) : ℚ)) 2 := le_min hge (by norm_num)
      linarith
    have hmin0 : min (∑ c ∈ K, (keySix (keyOf c) : ℚ)) 2 = 0 := by rw [hσ]; norm_num
    have hper : ∀ c ∈ K, umax17 (keyOf c) - (c.T.path.length : ℚ) / 3 ≤
        (c.T.path.length : ℚ) / 4 + (keyMF (keyOf c) : ℚ) / 3 - 9 / 4 * (if keyOf c = 27 then (1 : ℚ) else 0) +
          1 / 3 * (keySix (keyOf c) : ℚ) := by
      intro c _
      rw [hlenk c]
      exact pcF2 (keyOf c) (keyOf_mem_allKeys c)
    have hs := Finset.sum_le_sum hper
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hs ⊢
    linarith
  · have h1 : ∑ c ∈ K, (keyFN (keyOf c) : ℚ) ≤ 1 := by
      rw [← Nat.cast_sum]
      exact_mod_cast (by omega : ∑ c ∈ K, keyFN (keyOf c) ≤ 1)
    have hper : ∀ c ∈ K, umax17 (keyOf c) - (c.T.path.length : ℚ) / 3 ≤
        (c.T.path.length : ℚ) / 3 + 1 / 3 * (if keyOf c = 27 then (1 : ℚ) else 0) +
          2 * ((keyFN (keyOf c) : ℚ) - (if keyOf c = 27 then (1 : ℚ) else 0)) := by
      intro c _
      rw [hlenk c]
      exact pcF1 (keyOf c) (keyOf_mem_allKeys c)
    have hs := Finset.sum_le_sum hper
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hs ⊢
    linarith

/-! ### Faces of length 17 -/

/-- **Faces of length 17 without the pair (27, 27)**: `BoundMidLowAt H 17` from `N1RestAt H 17` and R10F's engine
input `Arr17ClosedR H` (REPS, `FamOK`, `FamRest17`, `GapCover`; reached only by faces whose `R0` has no survivor
pair). -/
theorem boundMidLowAt17_R1 (H : HK.HKData G) (hRest : N1RestAt H 17) (hA : R10FGlue.Arr17ClosedR H) :
    BoundMidLowAt H 17 := by
  classical
  have hN1 : N1F H 17 := n1F_of H 17 (r3_pairsNS_all H 17 (by norm_num) (by norm_num)) hRest
  have hN2 : N2S H 17 := n2S_17 H
  have hK27 : Key27Tab17 H := p27_key27Tab17 H
  have hP : Pts17At H := pts17_of H ip17_proved (rows17At_proved H)
  intro d₀ hf
  have h12 : 12 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128 := by omega
  have hoff : Tree.Pair27Off H (H.ρ.faceLen (H.ρ.face d₀)) := Tree.p27_off_all H _
  obtain ⟨R0, hR, hcov, hinj⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  have hcover0 := brg_cover_reps H 17 (m2_chainPosAt H 17 (by norm_num)) d₀ hf R0 hR hcov
  have hvs0 := brg_vs_reps H 17 (m3_vsAt H 17 (by norm_num)) d₀ hf R0 hcov
  obtain ⟨hhit, hdisjA, hvert, hdart⟩ := p27_fam_of H d₀ h12 R0 hR hinj
  -- Form C for a path-disjoint family of `Π_f`
  have hFC : ∀ R : Finset (Cluster H (H.ρ.face d₀)), (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) →
      2 ≤ ∑ c ∈ R, keyFN (keyOf c) →
      ∑ c ∈ R, (keyMF (keyOf c) : ℚ) + 6 * min (∑ c ∈ R, (keySix (keyOf c) : ℚ)) 2 ≤ 14 := by
    intro R hRR hdR h2
    have h := mrowFAt17 H hN1 hN2 d₀ hf R hRR hdR h2
    have ha := alpha17_rhs
    linarith
  -- the kept members are path-disjoint
  have hKR : ∀ c ∈ R0 \ p27D R0, c ∈ PiF H (H.ρ.face d₀) := fun c hc => hR c (Finset.mem_sdiff.1 hc).1
  have hdisjK : ∀ c ∈ R0 \ p27D R0, ∀ c' ∈ R0 \ p27D R0, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
    refine brg_disjoint_S2 H 17 Tree.cnsSetB (L72.pairsB H 17) hf (R0 \ p27D R0) hKR
      (fun c hc c' hc' => hinj c (Finset.mem_sdiff.1 hc).1 c' (Finset.mem_sdiff.1 hc').1)
      (cns_sep_of_pathSep H 17 (lgi_cnsPathSep H 17 (by norm_num)) d₀ (le_of_eq hf.symm) (R0 \ p27D R0) hKR)
      ?_
    intro c hc c' hc' hne hov k k' m m' hk1 hk36 hk1' hk36' hT hT' hns
    have hk : k = 27 := by
      by_contra h
      exact hns (L72.sortB k k' hk1 hk36 h hk1' hk36')
    subst hk
    have hk' : k' = 27 := by
      by_contra h
      exact hns (sortB27 k' hk1' hk36' h)
    subst hk'
    rcases hhit c (Finset.mem_sdiff.1 hc).1 c' (Finset.mem_sdiff.1 hc').1 hne hov m m' hT hT' with h | h
    · exact (Finset.mem_sdiff.1 hc).2 h
    · exact (Finset.mem_sdiff.1 hc').2 h
  by_cases hD : p27D R0 = ∅
  · -- no survivor pair: the route of T54M and R10F with `R0`
    have hK0 : R0 \ p27D R0 = R0 := by rw [hD, Finset.sdiff_empty]
    have hdisj0 : ∀ c ∈ R0, ∀ c' ∈ R0, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
      intro c hc c' hc' hne
      exact hdisjK c (by rw [hK0]; exact hc) c' (by rw [hK0]; exact hc') hne
    have hbook := chStar_le_clusters H d₀ (by omega) R0 hdisj0 hcover0 hvs0
    have hu : ∀ c ∈ R0, chf H c ≤ u17 (v17 c) := fun c hc => table17B H hK27 d₀ hf c (hR c hc)
    have hfam : R10F.Arr17K.FamOK H d₀ R0 := ⟨hR, hdisj0⟩
    have hrest : FamRest17 H d₀ R0 := ⟨hcover0, hvs0⟩
    have hgap : R10F.Arr17K.GapCover H d₀ R0 := R10F.Arr17K.gapCover_of_reps H d₀ (by omega) R0 hcov
    have hM := hFC R0 hR hdisj0
    by_cases hg : ∑ c ∈ R0, (u17 (v17 c) - (c.T.path.length : ℚ) / 3) ≤ 22 / 3
    · have hchf : ∑ c ∈ R0, chf H c ≤ ∑ c ∈ R0, u17 (v17 c) := Finset.sum_le_sum hu
      have hsplit : ∑ c ∈ R0, (u17 (v17 c) - (c.T.path.length : ℚ) / 3) =
          ∑ c ∈ R0, u17 (v17 c) - (∑ c ∈ R0, (c.T.path.length : ℚ)) / 3 := by
        rw [Finset.sum_sub_distrib, Finset.sum_div]
      rw [hf] at hbook
      push_cast at hbook
      linarith
    · obtain ⟨p, hp, hcv⟩ := hP d₀ hf R0 hfam hrest hM (lt_of_not_ge hg)
      exact (hA d₀ hf R0 hfam hrest hcov hgap p hp hcv).elim
  · -- survivor pairs: the replaced family `(R0 \ D) ∪ A`, no engine
    have hAmem : ∀ a ∈ (p27D R0).image t3rOf, ∃ e, e ∈ p27D R0 ∧ a = t3rOf e ∧ e ∈ R0 ∧
        e.T = Tree.tdxKeyT 27 true := by
      intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨heR, heT, -⟩ := mem_p27D.1 he
      exact ⟨e, he, rfl, heR, heT⟩
    have hApath : ∀ a ∈ (p27D R0).image t3rOf, a.T.path.length = 2 := by
      intro a ha
      obtain ⟨e, -, rfl, -, heT⟩ := hAmem a ha
      rw [(t3rOf_spec e heT).1]
      exact hk01_len
    have hAchf : ∀ a ∈ (p27D R0).image t3rOf, chf H a ≤ 5 / 3 := by
      intro a ha
      obtain ⟨e, -, rfl, heR, heT⟩ := hAmem a ha
      obtain ⟨haT, had, -⟩ := t3rOf_spec e heT
      exact p27_t3r_chf H d₀ h12 h128 e (t3rOf e) heT haT had
        (p27_start_ne6 H h12 hoff e (hR e heR) heT) (p27_start_ne9 H h12 hoff e (hR e heR) heT)
    -- the kept members and the replacement clusters are different clusters
    have hKA : Disjoint (R0 \ p27D R0) ((p27D R0).image t3rOf) := by
      rw [Finset.disjoint_left]
      intro a haK haA
      obtain ⟨e, -, rfl, heR, heT⟩ := hAmem a haA
      obtain ⟨haT, had, -⟩ := t3rOf_spec e heT
      have haR : t3rOf e ∈ R0 := (Finset.mem_sdiff.1 haK).1
      have hx : H.ρ.fvert e.d₀ 0 ∈ (t3rOf e).pathVerts := by
        rw [← had]
        exact S12.fvert_mem_pathVerts _ 0 (by rw [haT, hk01_len]; norm_num)
      have hxe : H.ρ.fvert e.d₀ 0 ∈ e.pathVerts :=
        S12.fvert_mem_pathVerts e 0 (by rw [path_len27 e heT]; norm_num)
      have hT1 : (t3rOf e).T = Tree.tdxKeyT 1 false := haT.trans rfl
      have hfs := brg_bridge_S H 17 Tree.cnsSetB (L72.pairsB H 17) hf (t3rOf e) e (hR _ haR) (hR e heR) _ hx hxe
        1 27 false true hT1 heT (L72.sortB 1 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
      have heq := rep_eq (by omega) R0 hR hinj haR heR hfs ⟨_, hx, hxe⟩
      have hl := congrArg (fun c : Cluster H (H.ρ.face d₀) => c.T.path.length) heq
      rw [haT, hk01_len, path_len27 e heT] at hl
      omega
    have hdisj' : ∀ c ∈ (R0 \ p27D R0) ∪ (p27D R0).image t3rOf, ∀ c' ∈ (R0 \ p27D R0) ∪ (p27D R0).image t3rOf,
        c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
      intro c hc c' hc' hne x hx hx'
      rcases Finset.mem_union.1 hc with hcK | hcA
      · rcases Finset.mem_union.1 hc' with hc'K | hc'A
        · exact hdisjK c hcK c' hc'K hne x hx hx'
        · exact hdisjA c' hc'A c (Or.inr (Finset.mem_sdiff.1 hcK)) (Ne.symm hne) x hx' hx
      · rcases Finset.mem_union.1 hc' with hc'K | hc'A
        · exact hdisjA c hcA c' (Or.inr (Finset.mem_sdiff.1 hc'K)) hne x hx hx'
        · exact hdisjA c hcA c' (Or.inl hc'A) hne x hx hx'
    have hcover' : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ (R0 \ p27D R0) ∪ (p27D R0).image t3rOf, ∃ i, i + 1 < c.T.path.length ∧
          d = H.ρ.fdart c.d₀ i := by
      intro d hd hdir
      obtain ⟨c, hc, i, hi, rfl⟩ := hcover0 d hd hdir
      by_cases hcD : c ∈ p27D R0
      · obtain ⟨c'', hc'', j, hj, hdj⟩ := hdart c hc hcD i hi hdir
        refine ⟨c'', ?_, j, hj, hdj⟩
        rcases hc'' with h | h
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 h)
      · exact ⟨c, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hc, hcD⟩), i, hi, rfl⟩
    have hvs' : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ →
        (∀ c ∈ (R0 \ p27D R0) ∪ (p27D R0).image t3rOf, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3 := by
      intro d hd hno
      apply hvs0 d hd
      intro c hc hx
      by_cases hcD : c ∈ p27D R0
      · obtain ⟨c'', hc'', hx''⟩ := hvert c hc hcD d.fst hx
        rcases hc'' with h | h
        · exact hno c'' (Finset.mem_union_right _ h) hx''
        · exact hno c'' (Finset.mem_union_left _ (Finset.mem_sdiff.2 h)) hx''
      · exact hno c (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hc, hcD⟩)) hx
    have hbook := chStar_le_clusters H d₀ (by omega) _ hdisj' hcover' hvs'
    have hcapR := blockV_sum_length_le H d₀ (by omega) _ hdisj'
    simp only [Finset.sum_union hKA] at hbook hcapR
    have hAp2 : ∀ a ∈ (p27D R0).image t3rOf, (a.T.path.length : ℚ) = 2 := fun a ha => by
      rw [hApath a ha]
      norm_num
    have hAp : ∑ a ∈ (p27D R0).image t3rOf, (a.T.path.length : ℚ) = 2 * ((p27D R0).image t3rOf).card := by
      rw [Finset.sum_congr rfl hAp2, Finset.sum_const, nsmul_eq_mul]
      ring
    have hAc : ∑ a ∈ (p27D R0).image t3rOf, chf H a ≤ 5 / 3 * ((p27D R0).image t3rOf).card := by
      calc ∑ a ∈ (p27D R0).image t3rOf, chf H a ≤ ∑ a ∈ (p27D R0).image t3rOf, (5 / 3 : ℚ) :=
            Finset.sum_le_sum hAchf
        _ = 5 / 3 * ((p27D R0).image t3rOf).card := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    have hKc : ∑ c ∈ R0 \ p27D R0, chf H c ≤ ∑ c ∈ R0 \ p27D R0, umax17 (keyOf c) :=
      Finset.sum_le_sum (fun c hc => (table17B H hK27 d₀ hf c (hKR c hc)).trans (u17_le_umax17 c))
    have hA1 : 1 ≤ ((p27D R0).image t3rOf).card :=
      Finset.card_pos.2 ((Finset.nonempty_iff_ne_empty.2 hD).image t3rOf)
    have hpair : ((p27D R0).image t3rOf).card ≤ ((R0 \ p27D R0).filter (fun c => keyOf c = 27)).card := by
      refine (p27_card R0).trans (Finset.card_le_card ?_)
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      obtain ⟨hcR, hcD, hcT⟩ := hc
      exact ⟨Finset.mem_sdiff.2 ⟨hcR, hcD⟩, keyOf_eq_of_T c (by norm_num) (by norm_num) hcT⟩
    rw [hAp, hf] at hcapR
    push_cast at hcapR
    have hcert := cert17 (R0 \ p27D R0) ((p27D R0).image t3rOf).card hA1 hpair (by linarith)
      (hFC (R0 \ p27D R0) hKR hdisjK)
    have hsplitK : ∑ c ∈ R0 \ p27D R0, (umax17 (keyOf c) - (c.T.path.length : ℚ) / 3) =
        ∑ c ∈ R0 \ p27D R0, umax17 (keyOf c) - (∑ c ∈ R0 \ p27D R0, (c.T.path.length : ℚ)) / 3 := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    rw [hAp, hf] at hbook
    push_cast at hbook
    linarith

/-- The same with T54M's engine input `Arr17Closed` (R10F: `Arr17Closed → Arr17ClosedR`). -/
theorem boundMidLowAt17_R1' (H : HK.HKData G) (hRest : N1RestAt H 17) (hA : T54M.Arr17Closed H) :
    BoundMidLowAt H 17 :=
  boundMidLowAt17_R1 H hRest (R10FGlue.arr17ClosedR_of H hA)

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_t3r_chf
#print axioms Erdos64.Planar.Top.RP27.u17_le_umax17
#print axioms Erdos64.Planar.Top.RP27.cert17
#print axioms Erdos64.Planar.Top.RP27.boundMidLowAt17_R1
#print axioms Erdos64.Planar.Top.RP27.boundMidLowAt17_R1'
