/-
Erdős Problem 64 for cubic planar graphs: the =F M-row (18) with the six-step term (`MRowFAt H 18`, Form C) from the
named inputs N1 (3.4(2)) and N2 with N3 (3.4(4)) (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54M18FCData
public import Erdos64.Planar.Top.T54M18Bound
public import Erdos64.Planar.Top.BR10FormB

/-!
# Form C: `MRowFAt H 18`

Named inputs (C1718 section 10, MROW2 1.4):
* `N1F H n` (N1 = 3.4(2)): two distinct path-disjoint `=F` members of `Π_f` have no common vertex off `f`; for key 30
  only the vertices of its sub-cluster `(9,3,5³)` count (labels other than 6, 7).
* `N2S H n` (N2 = 3.4(4) with N3): the value-6 route of a six-type member (keys 22, 23, 36; the route lies in its
  chain and path, N3) has no vertex off `f` in common with another path-disjoint member of `Π_f`.
The interior of every route avoids `f` except at path vertices (`routeOK`, `Cluster.routePath`, PROVED).

Proof of `mrowFAt18`: if `∑ MF + 6 min(σ, 2) > 13`, take `s = min(σ, 2)` six-type members at the value 6 and values of
the `=F` members in their text sets with the sum `14 - 6s` (Lemma 4.2' on the shapes `fIdxF`, at least two `=F`
members). The routes (`fcRoute`: the table `rtabFC`, else the `=P` table) are disjoint off `f` by N1, N2. The values
sum to `14 = α(18) - 18`, and `compose_routes_false` (R2, `noU7`) gives a contradiction.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The value-6 route of a six type (MROW's table). -/
def sixRoute (k : ℕ) (m : Bool) : List ℕ := (fcLookup k m 6).getD []

/-- **Named input N1 = 3.4(2) at `n`.** -/
def N1F (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c1 c2 : Cluster H (H.ρ.face d₀),
    c1 ∈ PiF H (H.ρ.face d₀) → c2 ∈ PiF H (H.ρ.face d₀) → c1 ≠ c2 →
    (∀ x ∈ c1.pathVerts, x ∉ c2.pathVerts) → keyFN (keyOf c1) = 1 → keyFN (keyOf c2) = 1 →
    ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), (keyOf c1 = 30 → v.1 ≠ 6 ∧ v.1 ≠ 7) →
      (keyOf c2 = 30 → w.1 ≠ 6 ∧ w.1 ≠ 7) → c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts (H.ρ.face d₀)

/-- **Named input N2 = 3.4(4) at `n`, with N3** (the value-6 route of a six-type member). -/
def N2S (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c1 c2 : Cluster H (H.ρ.face d₀),
    c1 ∈ PiF H (H.ρ.face d₀) → c2 ∈ PiF H (H.ρ.face d₀) → c1 ≠ c2 →
    (∀ x ∈ c1.pathVerts, x ∉ c2.pathVerts) → keySix (keyOf c1) = 1 →
    ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), v.1 ∈ sixRoute (keyOf c1) (mirOf c1) →
      c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts (H.ρ.face d₀)

/-- The route of the wrapper: the table `rtabFC`, else the `=P` table. -/
noncomputable def fcRoute {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (ω : ℕ) : List ℕ :=
  (fcLookup (keyOf c) (mirOf c) ω).getD (tabRoute c ω)

theorem mem_toFin_val' {X : ClusterType} {l : List ℕ} {v : Fin X.n} (h : v ∈ ClusterType.toFin X l) :
    v.val ∈ l := by
  unfold ClusterType.toFin at h
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.1 h
  split at he
  · rename_i hlt
    have hv : v = ⟨i, hlt⟩ := (Option.some.inj he).symm
    rw [hv]
    exact hi
  · simp at he

theorem six_mem : ∀ k < 37, keySix k = 1 → k ∈ [11, 12, 30, 22, 23, 36] := by
  decide +kernel

theorem extM_le : ∀ i : Fin 30, HK.S4.extM i ≤ 14 := by
  decide +kernel

theorem fcRoute_six {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : keySix (keyOf c) = 1) :
    fcRoute c 6 = sixRoute (keyOf c) (mirOf c) := by
  obtain ⟨hk1, hk36, -⟩ := keyOf_spec c
  have hs := fcLookup_cover (keyOf c) (six_mem _ (by omega) h) (mirOf c) 6 (by norm_num) (Or.inr ⟨h, rfl⟩)
    (by norm_num)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  simp only [fcRoute, sixRoute, hr, Option.getD_some]

/-- The routes of the wrapper: a route of the value for an `=F` member at a text value or a six-type member at 6;
for key 30 inside the sub-cluster. -/
theorem fcRoute_spec {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (ω : ℕ) (h0 : 0 < ω)
    (hω : (keyFN (keyOf c) = 1 ∧ ω ∈ HK.S4.extSet (fIdxF (keyOf c))) ∨ (keySix (keyOf c) = 1 ∧ ω = 6)) :
    EntOK (c, ω, fcRoute c ω) ∧ (keyOf c = 30 → ∀ v ∈ fcRoute c ω, v ≠ 6 ∧ v ≠ 7) := by
  obtain ⟨hk1, hk36, -⟩ := keyOf_spec c
  have hF := keyF_facts (keyOf c) (by omega)
  by_cases hk : keyOf c ∈ [11, 12, 30, 22, 23, 36]
  · have hω' : (keyFN (keyOf c) = 1 ∧ ω ≤ HK.S4.extM (fIdxF (keyOf c)) ∧
        ω ∉ (HK.S4.shape (fIdxF (keyOf c))).2) ∨ (keySix (keyOf c) = 1 ∧ ω = 6) := by
      rcases hω with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h
    have hω14 : ω ≤ 14 := by
      rcases hω' with ⟨-, h2, -⟩ | ⟨-, h2⟩
      · exact h2.trans (extM_le _)
      · omega
    have hs := fcLookup_cover (keyOf c) hk (mirOf c) ω hω14 hω' h0
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
    have hfc : fcRoute c ω = r := by
      simp only [fcRoute, hr, Option.getD_some]
    obtain ⟨hok, hlen, h30⟩ := fcLookup_ok _ _ _ r hr
    rw [hfc]
    refine ⟨⟨h0, ?_⟩, h30⟩
    rw [mirOf_spec c]
    exact ⟨hok, hlen⟩
  · have hnone := fcLookup_none (keyOf c) (mirOf c) ω hk
    have hfc : fcRoute c ω = tabRoute c ω := by
      simp only [fcRoute, hnone, Option.getD_none]
    rcases hω with ⟨h1, h2⟩ | ⟨h1, -⟩
    · obtain ⟨-, hcase⟩ := hF.2.2.2.2 h1
      rcases hcase with h11 | h12 | ⟨hP, hfi⟩
      · exact absurd (by rw [h11]; decide) hk
      · exact absurd (by rw [h12]; decide) hk
      · rw [hfc]
        rw [hfi] at h2
        exact ⟨⟨h0, tabRoute_spec c ω hP h2 h0⟩, fun h30 => absurd (by rw [h30]; decide) hk⟩
    · exact absurd (six_mem _ (by omega) h1) hk

/-- **Form C: the =F M-row (18) with the six-step term at 18** from N1 and N2 (with N3). -/
theorem mrowFAt18 (H : HK.HKData G) (hN1 : N1F H 18) (hN2 : N2S H 18) : MRowFAt H 18 := by
  intro d₀ hf R hR hdisj h2
  have ha := alpha18_rhs
  have hα : HK.S4.alpha 18 = 32 := by
    have h : (HK.S4.alpha 18 : ℚ) = 32 := by
      push_cast at ha
      linarith
    exact_mod_cast h
  have hkf : ∀ c : Cluster H (H.ρ.face d₀), keyFN (keyOf c) ≤ 1 ∧ keySix (keyOf c) ≤ 1 ∧
      (keySix (keyOf c) = 1 → keyFN (keyOf c) = 0) ∧ (keyFN (keyOf c) = 0 → keyMF (keyOf c) = 0) ∧
      (keyFN (keyOf c) = 1 → keyMF (keyOf c) ≤ HK.S4.extM (fIdxF (keyOf c)) ∧
        (keyOf c = 11 ∨ keyOf c = 12 ∨ (keyIsP (keyOf c) = true ∧ fIdxF (keyOf c) = HK.S4.fIdx (keyOf c)))) :=
    fun c => keyF_facts (keyOf c) (by have := (keyOf_spec c).2.1; omega)
  set F := R.filter fun c => keyFN (keyOf c) = 1 with hFdef
  set S6 := R.filter fun c => keySix (keyOf c) = 1 with hSdef
  have hFc : ∑ c ∈ R, keyFN (keyOf c) = F.card := by
    rw [hFdef, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (hkf c).1
    split_ifs with h <;> omega
  have hSc : ∑ c ∈ R, keySix (keyOf c) = S6.card := by
    rw [hSdef, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (hkf c).2.1
    split_ifs with h <;> omega
  have hMF : ∑ c ∈ R, keyMF (keyOf c) = ∑ c ∈ F, keyMF (keyOf c) := by
    rw [hFdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rfl
    · have h0 : keyFN (keyOf c) = 0 := by
        have := (hkf c).1
        omega
      exact (hkf c).2.2.2.1 h0
  have hF2 : 2 ≤ F.card := by
    rw [← hFc]
    exact h2
  by_contra hcon
  push_neg at hcon
  set s := min S6.card 2 with hs
  have hs2 : s ≤ 2 := min_le_right _ _
  have hsS : s ≤ S6.card := min_le_left _ _
  obtain ⟨MFn, hMFn⟩ : ∃ m, m = ∑ c ∈ F, keyMF (keyOf c) := ⟨_, rfl⟩
  have hcon' : 14 ≤ MFn + 6 * s := by
    have e1 : ∑ c ∈ R, (keyMF (keyOf c) : ℚ) = ((MFn : ℕ) : ℚ) := by
      rw [hMFn, ← hMF, Nat.cast_sum]
    have e2 : ∑ c ∈ R, (keySix (keyOf c) : ℚ) = ((S6.card : ℕ) : ℚ) := by
      rw [← hSc, Nat.cast_sum]
    have e3 : min ((S6.card : ℕ) : ℚ) 2 = ((s : ℕ) : ℚ) := by
      rw [hs, Nat.cast_min, Nat.cast_ofNat]
    rw [e1, e2, e3] at hcon
    have h13 : (13 : ℚ) < ((MFn + 6 * s : ℕ) : ℚ) := by
      push_cast
      linarith
    have h13' : 13 < MFn + 6 * s := by exact_mod_cast h13
    omega
  -- the `=F` members and their values
  set L := F.toList with hL
  have hLnd : L.Nodup := Finset.nodup_toList F
  have hLmem : ∀ c ∈ L, c ∈ R ∧ keyFN (keyOf c) = 1 := fun c hc =>
    Finset.mem_filter.1 (Finset.mem_toList.1 hc)
  have hLlen : L.length = F.card := Finset.length_toList F
  have htops : MFn ≤ (L.map fun c => HK.S4.extM (fIdxF (keyOf c))).sum := by
    rw [hMFn, hL, Finset.sum_map_toList]
    exact Finset.sum_le_sum fun c hc => ((hkf c).2.2.2.2 (Finset.mem_filter.1 hc).2).1
  have hIcc := HK.S4.sum_eq_Icc_of_admissible
    (Ω := fun c : Cluster H (H.ρ.face d₀) => HK.S4.extSet (fIdxF (keyOf c)))
    (M := fun c => HK.S4.extM (fIdxF (keyOf c))) (fun c => HK.S4.admissible_extSet _)
    (fun c c' => HK.S4.pair_extSet _ _) L (by omega)
  have ht : 14 - 6 * s ∈ (L.map fun c => HK.S4.extSet (fIdxF (keyOf c))).sum := by
    rw [hIcc]
    exact Set.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
  obtain ⟨w, hw, hwsum⟩ := (HK.S4.mem_list_sum_iff _ _).1 ht
  have hw' := List.forall₂_map_left_iff.1 hw
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hw'
  -- the six-type members at the value 6
  set X := S6.toList.take s with hX
  have hXnd : X.Nodup := (Finset.nodup_toList S6).sublist (List.take_sublist _ _)
  have hXmem : ∀ c ∈ X, c ∈ R ∧ keySix (keyOf c) = 1 := fun c hc =>
    Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_mem_take hc))
  have hXlen : X.length = s := by
    rw [hX, List.length_take, Finset.length_toList]
    omega
  -- the entries
  set A : List (Cluster H (H.ρ.face d₀) × ℕ) := L.zip w ++ X.map fun c => (c, 6) with hA
  have hcls : ∀ a ∈ A, a.1 ∈ R ∧ ((keyFN (keyOf a.1) = 1 ∧ a.2 ∈ HK.S4.extSet (fIdxF (keyOf a.1))) ∨
      (keySix (keyOf a.1) = 1 ∧ a.2 = 6)) := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · have h1 := (hLmem a.1 (List.of_mem_zip h).1)
      exact ⟨h1.1, Or.inl ⟨h1.2, hzip h⟩⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact ⟨(hXmem c hc).1, Or.inr ⟨(hXmem c hc).2, rfl⟩⟩
  have hfst : A.map Prod.fst = L ++ X := by
    rw [hA, List.map_append, List.map_fst_zip (le_of_eq hlen), List.map_map]
    exact congrArg (L ++ ·) (List.map_id' X)
  have hnd : (A.map Prod.fst).Nodup := by
    rw [hfst]
    refine hLnd.append hXnd ?_
    intro c hc hc'
    have h1 := (hLmem c hc).2
    have h2' := (hkf c).2.2.1 (hXmem c hc').2
    omega
  set Z := (A.filter fun a => decide (0 < a.2)).map fun a => (a.1, a.2, fcRoute a.1 a.2) with hZ
  have hZmem : ∀ e ∈ Z, ∃ a ∈ A, 0 < a.2 ∧ e = (a.1, a.2, fcRoute a.1 a.2) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    rw [List.mem_filter] at ha
    exact ⟨a, ha.1, by simpa using ha.2, rfl⟩
  have hZR : ∀ e ∈ Z, e.1 ∈ R := by
    intro e he
    obtain ⟨a, ha, -, rfl⟩ := hZmem e he
    exact (hcls a ha).1
  have hZok : ∀ e ∈ Z, EntOK e := by
    intro e he
    obtain ⟨a, ha, hpos, rfl⟩ := hZmem e he
    exact (fcRoute_spec a.1 a.2 hpos (hcls a ha).2).1
  have hApw : A.Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.1 hnd
  have hZd : Z.Pairwise EntRel := by
    rw [hZ, List.pairwise_map]
    refine (hApw.filter _).imp_of_mem fun {a b} ha hb hne => ⟨hne, ?_⟩
    rw [List.mem_filter] at ha hb
    have hpa : 0 < a.2 := by simpa using ha.2
    have hpb : 0 < b.2 := by simpa using hb.2
    obtain ⟨haR, hac⟩ := hcls a ha.1
    obtain ⟨hbR, hbc⟩ := hcls b hb.1
    intro v hv v' hv' heq
    rcases hac with ⟨haF, haω⟩ | ⟨haS, haω⟩
    · rcases hbc with ⟨hbF, hbω⟩ | ⟨hbS, hbω⟩
      · exact hN1 d₀ hf a.1 b.1 (hR _ haR) (hR _ hbR) hne (hdisj _ haR _ hbR hne) haF hbF v v'
          (fun h30 => (fcRoute_spec a.1 a.2 hpa (Or.inl ⟨haF, haω⟩)).2 h30 _ (mem_toFin_val' hv))
          (fun h30 => (fcRoute_spec b.1 b.2 hpb (Or.inl ⟨hbF, hbω⟩)).2 h30 _ (mem_toFin_val' hv')) heq
      · have hv'' : v'.1 ∈ sixRoute (keyOf b.1) (mirOf b.1) := by
          rw [← fcRoute_six b.1 hbS, ← hbω]
          exact mem_toFin_val' hv'
        have h := hN2 d₀ hf b.1 a.1 (hR _ hbR) (hR _ haR) (Ne.symm hne) (hdisj _ hbR _ haR (Ne.symm hne)) hbS
          v' v hv'' heq.symm
        rw [heq]
        exact h
    · have hv'' : v.1 ∈ sixRoute (keyOf a.1) (mirOf a.1) := by
        rw [← fcRoute_six a.1 haS, ← haω]
        exact mem_toFin_val' hv
      exact hN2 d₀ hf a.1 b.1 (hR _ haR) (hR _ hbR) hne (hdisj _ haR _ hbR hne) haS v v' hv'' heq
  have hsum : (Z.map fun a => a.2.1).sum = HK.S4.alpha 18 - 18 := by
    have h1 : (Z.map fun a => a.2.1) = (A.filter fun a => decide (0 < a.2)).map Prod.snd := by
      rw [hZ, List.map_map]
      rfl
    have h3 : (A.map Prod.snd).sum = w.sum + 6 * s := by
      rw [hA, List.map_append, List.sum_append, List.map_snd_zip (le_of_eq hlen.symm), List.map_map]
      have h4 : ∀ Y : List (Cluster H (H.ρ.face d₀)), (Y.map (Prod.snd ∘ fun c => (c, 6))).sum = 6 * Y.length := by
        intro Y
        induction Y with
        | nil => rfl
        | cons y Y ih =>
          rw [List.map_cons, List.sum_cons, ih, List.length_cons]
          show 6 + 6 * Y.length = 6 * (Y.length + 1)
          omega
      rw [h4 X, hXlen]
    rw [h1, sum_snd_filter_pos A, h3, hwsum, hα]
    omega
  obtain ⟨c₀, hc₀⟩ : ∃ c, c ∈ F := Finset.card_pos.1 (by omega)
  exact compose_routes_false H d₀ 18 hf (by norm_num) (by norm_num) R hdisj c₀ (Finset.mem_filter.1 hc₀).1 Z
    hZR hZok hZd hsum

/-- **Faces of length 18 from N1 and N2 (with N3)**: `boundMidLowAt18` with `mrowFAt18`. -/
theorem boundMidLowAt18_n12 (H : HK.HKData G) (hN1 : N1F H 18) (hN2 : N2S H 18) : BoundMidLowAt H 18 :=
  boundMidLowAt18 H (mrowFAt18 H hN1 hN2)

/-! ### N1 from R3P's production -/

/-- `R3PairAt` with the key-30 mask: for a key-30 cluster only the labels other than 6, 7 count (the sub-cluster
`(9,3,5³)`). `R3PairAt` implies it (`r3PairAtM_of`). -/
def R3PairAtM (H : HK.HKData G) (n k1 k2 : ℕ) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = Tree.tdxT1 k1 o →
    c2.T = Tree.tdxT2 k2 o → H.ρ.faceLen f = n → Tree.tdxM k1 ≤ a → a + Tree.tdxM k2 ≤ n →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
    ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), (k1 = 30 → v.1 ≠ 6 ∧ v.1 ≠ 7) → (k2 = 30 → w.1 ≠ 6 ∧ w.1 ≠ 7) →
      c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f

theorem r3PairAtM_of {H : HK.HKData G} {n k1 k2 : ℕ} (h : R3PairAt H n k1 k2) : R3PairAtM H n k1 k2 :=
  fun f c1 c2 o a ho h1 h2 hL ha1 ha2 hd hp1 hp2 v w _ _ heq =>
    h f c1 c2 o a ho h1 h2 hL ha1 ha2 hd hp1 hp2 v w heq

/-- **Named input: N1 at `n` for the pairs that R3P's production does not give**: the sorted `=F` pairs with key 11
or 12 (59 pairs) and the 4 survivor pairs (2,5), (2,8), (5,5), (28,30), in the masked form. -/
def N1RestAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ k1 k2, keyFN k1 = 1 → keyFN k2 = 1 → k1 ≤ k2 →
    (k1 = 11 ∨ k1 = 12 ∨ k2 = 11 ∨ k2 = 12 ∨ survS k1 k2 = true) → R3PairAtM H n k1 k2

theorem keyFN_P : ∀ k < 37, keyFN k = 1 → k ≠ 11 → k ≠ 12 → keyIsP k = true := by
  decide +kernel

/-- **N1 from R3P's production** (`R3PairsNSAt`, the 402 non-survivor `=P` pairs) and the rest (`N1RestAt`). -/
theorem n1F_of (H : HK.HKData G) (n : ℕ) (hNS : R3PairsNSAt H n) (hRest : N1RestAt H n) : N1F H n := by
  intro d₀ hn c1 c2 hc1 hc2 hne hd hF1 hF2 v w hm1 hm2 heq
  have hpair : ∀ k1 k2, k1 < 37 → k2 < 37 → keyFN k1 = 1 → keyFN k2 = 1 → k1 ≤ k2 → R3PairAtM H n k1 k2 := by
    intro k1 k2 hk1 hk2 h1 h2 hle
    by_cases hr : k1 = 11 ∨ k1 = 12 ∨ k2 = 11 ∨ k2 = 12 ∨ survS k1 k2 = true
    · exact hRest k1 k2 h1 h2 hle hr
    · simp only [not_or, Bool.not_eq_true] at hr
      obtain ⟨r1, r2, r3, r4, r5⟩ := hr
      exact r3PairAtM_of (hNS k1 k2 (keyFN_P k1 hk1 h1 r1 r2) (keyFN_P k2 hk2 h2 r3 r4) hle r5)
  have hk1 := (keyOf_spec c1).2.1
  have hk2 := (keyOf_spec c2).2.1
  have hd' : ∀ x ∈ c2.pathVerts, x ∉ c1.pathVerts := fun x hx hx1 => hd x hx1 hx
  rcases le_total (keyOf c1) (keyOf c2) with hle | hle
  · obtain ⟨o, a, ho, hT1, hT2, ha1, ha2, hfd⟩ := exists_place hn c1 c2 hd hd'
    exact hpair _ _ (by omega) (by omega) hF1 hF2 hle (H.ρ.face d₀) c1 c2 o a ho hT1 hT2 hn ha1 ha2 hfd hc1 hc2
      v w hm1 hm2 heq
  · obtain ⟨o, a, ho, hT1, hT2, ha1, ha2, hfd⟩ := exists_place hn c2 c1 hd' hd
    have h := hpair _ _ (by omega) (by omega) hF2 hF1 hle (H.ρ.face d₀) c2 c1 o a ho hT1 hT2 hn ha1 ha2 hfd hc2
      hc1 w v hm2 hm1 heq.symm
    rw [heq]
    exact h

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.mem_toFin_val'
#print axioms Erdos64.Planar.Top.T54M.six_mem
#print axioms Erdos64.Planar.Top.T54M.extM_le
#print axioms Erdos64.Planar.Top.T54M.fcRoute_six
#print axioms Erdos64.Planar.Top.T54M.fcRoute_spec
#print axioms Erdos64.Planar.Top.T54M.mrowFAt18
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt18_n12
#print axioms Erdos64.Planar.Top.T54M.r3PairAtM_of
#print axioms Erdos64.Planar.Top.T54M.keyFN_P
#print axioms Erdos64.Planar.Top.T54M.n1F_of
