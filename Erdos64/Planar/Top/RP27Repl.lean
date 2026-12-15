/-
Erdős Problem 64 for cubic planar graphs: the (27,27) replacement family and `CnsRepl27` (agent RP27).
-/
module

public import Erdos64.Planar.Top.RP27Bridge
public import Erdos64.Planar.Top.LgiPathSepTop
public import Erdos64.Planar.HK.S3.CnsT3R

/-!
# The (27,27) replacement (M27's `R' = Π_f - c2 + {T3R'}`)

For a face `f` of length `n ≥ 12`: `R0` = representatives of `Π_f` (one for each face set and path,
`cns_exists_reps2`); `D` = the mirror key-27 members of `R0` in a survivor relation `Surv27 e p` with a member `p` of
`R0`; `A` = the `T3R'` clusters of the members of `D` (`t3rOf`: the one-face cluster of the first row, a 3-face).
`p27_fam_of` proves the four replacement fields of `CnsRepl27` (and of BR10's `Repl27FamAt`), from `Pair27Off`
(through `p27_bridge`) and the pairs `(27, k')` (`L72.pairsB`). `p27_t3r_bnd`: a `T3R'` cluster has
`chf + R10 block weight ≤ 11/6`, given `Exc10` and the windows `F ≠ 6, 9` of `RP27Bridge.lean`.
`p27_cnsRepl27`: the named input `CnsRepl27 H` of `CnsLarge.lean`, from `Exc10 H` alone.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree HK.S5 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Small facts -/

/-- The path vertices of a cluster are the vertices `fvert d₀ i`, `i < |P|`. -/
theorem mem_pathVerts_iff' {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {x : V} :
    x ∈ c.pathVerts ↔ ∃ i, i < c.T.path.length ∧ x = H.ρ.fvert c.d₀ i := by
  constructor
  · intro hx
    unfold Cluster.pathVerts at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hv
    exact ⟨i, i.isLt, c.path_eq i⟩
  · rintro ⟨i, hi, rfl⟩
    exact S12.fvert_mem_pathVerts c i hi

/-- Two representatives with the same face set and a common path vertex are equal (path separation). -/
theorem rep_eq {H : HK.HKData G} {d₀ : G.Dart} (h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R0 : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R0, c ∈ PiF H (H.ρ.face d₀))
    (hinj : ∀ c ∈ R0, ∀ c' ∈ R0, c.faceSet = c'.faceSet →
      c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c')
    {c c' : Cluster H (H.ρ.face d₀)} (hc : c ∈ R0) (hc' : c' ∈ R0) (hfs : c.faceSet = c'.faceSet)
    (hov : ∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) : c = c' := by
  have hPS := lgi_cnsPathSep H 4 le_rfl
  apply hinj c hc c' hc' hfs
  ext y
  simp only [List.mem_toFinset]
  obtain ⟨x, hx, hx'⟩ := hov
  exact ⟨hPS d₀ h4 c (hR c hc) c' (hR c' hc') hfs ⟨x, hx, hx'⟩ y,
    hPS d₀ h4 c' (hR c' hc') c (hR c hc) hfs.symm ⟨x, hx', hx⟩ y⟩

/-- Transport of a cluster along an equality of faces, keeping its type, start dart, face set and path. -/
theorem cluster_transport' {H : HK.HKData G} {f g : H.ρ.Face} (e : f = g) (c : Cluster H f) :
    ∃ c' : Cluster H g, c'.T = c.T ∧ c'.d₀ = c.d₀ ∧ c'.faceSet = c.faceSet ∧ c'.pathVerts = c.pathVerts := by
  subst e
  exact ⟨c, rfl, rfl, rfl, rfl⟩

theorem hk01_len : hk01.path.length = 2 := by decide

/-! ### `T3R'` -/

/-- **`T3R'`**: the one-face cluster of the first row (a 3-face) of a mirror key-27 cluster. -/
theorem p27_t3r (H : HK.HKData G) {f : H.ρ.Face} (e : Cluster H f) (hT : e.T = tdxKeyT 27 true) :
    ∃ a : Cluster H f, a.T = hk01 ∧ a.d₀ = e.d₀ ∧ a.faceSet = {H.ρ.nbr e.d₀ 0} := by
  have h3 : H.ρ.faceLen (H.ρ.nbr e.d₀ 0) = 3 := by
    rw [row27 e hT 0 (by norm_num), keyT27_rows_true]
    rfl
  obtain ⟨c, hcT, hcd, hcf⟩ := cns_cluster_three_at H e.d₀ h3
  obtain ⟨a, haT, had, haf, -⟩ := cluster_transport' e.face_d₀ c
  exact ⟨a, haT.trans hcT, had.trans hcd, haf.trans hcf⟩

open scoped Classical in
/-- The `T3R'` cluster of a cluster (the cluster itself when it is not a mirror key-27 cluster). -/
noncomputable def t3rOf {H : HK.HKData G} {f : H.ρ.Face} (e : Cluster H f) : Cluster H f :=
  if h : e.T = tdxKeyT 27 true then Classical.choose (p27_t3r H e h) else e

open scoped Classical in
theorem t3rOf_spec {H : HK.HKData G} {f : H.ρ.Face} (e : Cluster H f) (h : e.T = tdxKeyT 27 true) :
    (t3rOf e).T = hk01 ∧ (t3rOf e).d₀ = e.d₀ ∧ (t3rOf e).faceSet = {H.ρ.nbr e.d₀ 0} := by
  unfold t3rOf
  rw [dif_pos h]
  exact Classical.choose_spec (p27_t3r H e h)

/-- The finite check of the `T3R'` bound: rows `[3]`, end face after the path a 6-face, end face before it not a
6- or 9-face. -/
theorem t3r_tab_fin : ∀ a < 9, a + 3 ≠ 6 → a + 3 ≠ 9 →
    L72.tabR [3] 2 [false, false] [false] (a + 3) 6 ≤ 11 / 6 := by
  decide +kernel

theorem t3r_tab (X : ℕ) (h3 : 3 ≤ X) (h6 : X ≠ 6) (h9 : X ≠ 9) :
    L72.tabR [3] 2 [false, false] [false] (L72.cl X) (L72.cl 6) ≤ 11 / 6 := by
  have hc : L72.cl 6 = 6 := rfl
  rw [hc]
  have hcl : L72.cl X - 3 < 9 := by unfold L72.cl; omega
  have hcl3 : L72.cl X - 3 + 3 = L72.cl X := by unfold L72.cl; omega
  have h1 := t3r_tab_fin (L72.cl X - 3) hcl (by rw [hcl3]; unfold L72.cl; omega)
    (by rw [hcl3]; unfold L72.cl; omega)
  rwa [hcl3] at h1

/-- **The bound of `T3R'`**: `chf + R10 block weight ≤ 11/6`, given `Exc10` and the face `F` before the path of
the mirror key-27 cluster `e` not of length 6 or 9. -/
theorem p27_t3r_bnd (H : HK.HKData G) (hE : L72.Exc10 H) (d₀ : G.Dart) (h12 : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (e a : Cluster H (H.ρ.face d₀)) (hT : e.T = tdxKeyT 27 true) (ha : a.T = hk01) (had : a.d₀ = e.d₀)
    (h6 : H.ρ.faceLen (H.ρ.nbr e.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 6)
    (h9 : H.ρ.faceLen (H.ρ.nbr e.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) ≠ 9) :
    chf H a + ∑ v ∈ blockV (startOf H d₀ a) a.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      11 / 6 := by
  have hp : a.T.path.length = 2 := by rw [ha]; exact hk01_len
  have hrs : a.T.rowSizes = [3] := by rw [ha]; decide +kernel
  have hrow : S1315.rowChkP a.T := by rw [ha]; decide +kernel
  have hg := L72.i72_gen H hE d₀ (by omega) a [false, false] [false] (by omega) hrow
    (fun j hj => by
      rw [hrs]
      rw [hp] at hj
      obtain rfl : j = 0 := by omega
      decide)
    (fun i hi h => by
      rw [hp] at hi
      exfalso
      interval_cases i <;> simp at h)
    (fun k hk _ h => by
      rw [hp] at hk
      exfalso
      obtain rfl : k = 0 := by omega
      simp at h)
  refine le_trans hg ?_
  have h6' : H.ρ.faceLen (H.ρ.nbr e.d₀ 1) = 6 := by
    rw [row27 e hT 1 (by norm_num), keyT27_rows_true]
    rfl
  rw [hrs, hp, had, show (2 : ℕ) - 1 = 1 from rfl, h6']
  exact t3r_tab _ (H.three_le_faceLen _) h6 h9

/-! ### The family -/

open scoped Classical in
/-- The removed members: mirror key-27 members of `R0` in a survivor relation with a member of `R0`. -/
noncomputable def p27D {H : HK.HKData G} {f : H.ρ.Face} (R0 : Finset (Cluster H f)) : Finset (Cluster H f) :=
  R0.filter (fun e => e.T = tdxKeyT 27 true ∧ ∃ p ∈ R0, Surv27 e p)

open scoped Classical in
theorem mem_p27D {H : HK.HKData G} {f : H.ρ.Face} {R0 : Finset (Cluster H f)} {e : Cluster H f} :
    e ∈ p27D R0 ↔ e ∈ R0 ∧ e.T = tdxKeyT 27 true ∧ ∃ p ∈ R0, Surv27 e p := by
  unfold p27D
  rw [Finset.mem_filter]

open scoped Classical in
/-- **The (27,27) family** for given representatives `R0` (`D = p27D R0`, `A = (p27D R0).image t3rOf`), on a face of
length at least `12`: the four replacement fields of `CnsRepl27` (hit, disj, vert, dart). -/
theorem p27_fam_of (H : HK.HKData G) (d₀ : G.Dart) (h12 : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R0 : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R0, c ∈ PiF H (H.ρ.face d₀))
    (hinj : ∀ c ∈ R0, ∀ c' ∈ R0, c.faceSet = c'.faceSet →
      c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c') :
    (∀ c ∈ R0, ∀ c' ∈ R0, c ≠ c' → (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) →
        ∀ m m' : Bool, c.T = tdxKeyT 27 m → c'.T = tdxKeyT 27 m' → c ∈ p27D R0 ∨ c' ∈ p27D R0) ∧
      (∀ a ∈ (p27D R0).image t3rOf, ∀ c, (c ∈ (p27D R0).image t3rOf ∨ (c ∈ R0 ∧ c ∉ p27D R0)) → a ≠ c →
        ∀ x ∈ a.pathVerts, x ∉ c.pathVerts) ∧
      (∀ e ∈ R0, e ∈ p27D R0 → ∀ x ∈ e.pathVerts,
        ∃ c, (c ∈ (p27D R0).image t3rOf ∨ (c ∈ R0 ∧ c ∉ p27D R0)) ∧ x ∈ c.pathVerts) ∧
      (∀ e ∈ R0, e ∈ p27D R0 → ∀ i, i + 1 < e.T.path.length → dir H (H.ρ.fdart e.d₀ i).symm ≠ 0 →
        ∃ c, (c ∈ (p27D R0).image t3rOf ∨ (c ∈ R0 ∧ c ∉ p27D R0)) ∧ ∃ j, j + 1 < c.T.path.length ∧
          H.ρ.fdart e.d₀ i = H.ρ.fdart c.d₀ j) := by
  have h4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hoff : Pair27Off H (H.ρ.faceLen (H.ρ.face d₀)) := Tree.p27_off_all H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (hit)
    intro c hc c' hc' hne hov m m' hT hT'
    rcases p27_bridge H hoff c c' (hR c hc) (hR c' hc') m m' hT hT' hov with hfs | hs | hs
    · exact absurd (rep_eq h4 R0 hR hinj hc hc' hfs hov) hne
    · exact Or.inl (mem_p27D.2 ⟨hc, hs.1, c', hc', hs⟩)
    · exact Or.inr (mem_p27D.2 ⟨hc', hs.1, c, hc, hs⟩)
  · -- (disj)
    intro a ha c hcA hne x hxa hxc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨heR, heT, -⟩ := mem_p27D.1 he
    obtain ⟨haT, had, -⟩ := t3rOf_spec e heT
    obtain ⟨i, hi, rfl⟩ := (mem_pathVerts_iff' _).1 hxa
    have hi2 : i < 2 := by rw [haT, hk01_len] at hi; exact hi
    rw [had] at hxc
    have hel := path_len27 e heT
    have hxe : H.ρ.fvert e.d₀ i ∈ e.pathVerts := S12.fvert_mem_pathVerts e i (by omega)
    rcases hcA with hcA | ⟨hcR, hcD⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hcA
      obtain ⟨he'R, he'T, -⟩ := mem_p27D.1 he'
      obtain ⟨ha'T, ha'd, -⟩ := t3rOf_spec e' he'T
      obtain ⟨i', hi', hx'⟩ := (mem_pathVerts_iff' _).1 hxc
      have hi'2 : i' < 2 := by rw [ha'T, hk01_len] at hi'; exact hi'
      rw [ha'd] at hx'
      have he'l := path_len27 e' he'T
      have hxe' : H.ρ.fvert e.d₀ i ∈ e'.pathVerts := by
        rw [hx']
        exact S12.fvert_mem_pathVerts e' i' (by omega)
      rcases p27_bridge H hoff e e' (hR e heR) (hR e' he'R) true true heT he'T ⟨_, hxe, hxe'⟩ with
        hfs | hs | hs
      · exact hne (congrArg t3rOf (rep_eq h4 R0 hR hinj heR he'R hfs ⟨_, hxe, hxe'⟩))
      · exact keyT27_ne (he'T.symm.trans hs.2.1)
      · exact keyT27_ne (heT.symm.trans hs.2.1)
    · obtain ⟨kc, hk1, hk36, mc, hTc⟩ := Tree.tdx_type_cases c.T c.mem
      have hce : c ≠ e := fun h => hcD (by rw [h]; exact he)
      by_cases hk : kc = 27
      · subst hk
        rcases p27_bridge H hoff e c (hR e heR) (hR c hcR) true mc heT hTc ⟨_, hxe, hxc⟩ with hfs | hs | hs
        · exact hce (rep_eq h4 R0 hR hinj heR hcR hfs ⟨_, hxe, hxc⟩).symm
        · obtain ⟨j, hj, hxj⟩ := (mem_pathVerts_iff' c).1 hxc
          rw [hs.2.2] at hxj
          have hcl := path_len27 c hTc
          have e2 : H.ρ.fvert e.d₀ i = H.ρ.fvert e.d₀ (j + 2) := by
            rw [hxj]
            show (H.ρ.fdart (H.ρ.fdart e.d₀ 2) j).fst = (H.ρ.fdart e.d₀ (j + 2)).fst
            rw [S12.fdart_fdart']
          have := H.ρ.fvert_injOn e.d₀ (H.faceCycle _) (by rw [e.face_d₀]; omega) (by rw [e.face_d₀]; omega) e2
          omega
        · exact keyT27_ne (heT.symm.trans hs.2.1)
      · have hfs := brg_bridge_S H _ Tree.cnsSetB (L72.pairsB H _) rfl e c (hR e heR) (hR c hcR) _ hxe hxc 27 kc
          true mc heT hTc (sortB27 kc hk1 hk36 hk)
        exact hce (rep_eq h4 R0 hR hinj heR hcR hfs ⟨_, hxe, hxc⟩).symm
  · -- (vert)
    intro e heR he x hx
    obtain ⟨-, heT, p, hpR, hp⟩ := mem_p27D.1 he
    obtain ⟨i, hi, rfl⟩ := (mem_pathVerts_iff' e).1 hx
    have hl := path_len27 e heT
    by_cases hi2 : i < 2
    · refine ⟨t3rOf e, Or.inl (Finset.mem_image.2 ⟨e, he, rfl⟩), ?_⟩
      obtain ⟨haT, had, -⟩ := t3rOf_spec e heT
      rw [← had]
      exact S12.fvert_mem_pathVerts _ i (by rw [haT, hk01_len]; exact hi2)
    · refine ⟨p, Or.inr ⟨hpR, fun hpD => keyT27_ne ((mem_p27D.1 hpD).2.1.symm.trans hp.2.1)⟩, ?_⟩
      have e1 : H.ρ.fvert p.d₀ (i - 2) = H.ρ.fvert e.d₀ i := by
        show (H.ρ.fdart p.d₀ (i - 2)).fst = (H.ρ.fdart e.d₀ i).fst
        rw [hp.2.2, S12.fdart_fdart', show i - 2 + 2 = i by omega]
      rw [← e1]
      exact S12.fvert_mem_pathVerts p (i - 2) (by rw [path_len27 p hp.2.1]; omega)
  · -- (dart)
    intro e heR he i hi hdir
    obtain ⟨-, heT, p, hpR, hp⟩ := mem_p27D.1 he
    have hl := path_len27 e heT
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi2
    · obtain ⟨haT, had, -⟩ := t3rOf_spec e heT
      refine ⟨t3rOf e, Or.inl (Finset.mem_image.2 ⟨e, he, rfl⟩), 0, ?_, ?_⟩
      · rw [haT, hk01_len]
        norm_num
      · rw [had]
    · exfalso
      apply hdir
      have h6 : H.ρ.faceLen (H.ρ.nbr e.d₀ 1) = 6 := by
        rw [row27 e heT 1 (by norm_num), keyT27_rows_true]
        rfl
      have hle := S1315.dir_le_row H e.d₀ 1 h6 (by norm_num)
      have hnn := dir_nonneg H (H.ρ.fdart e.d₀ 1).symm
      have h0 : S1315.dirB 6 = 0 := by unfold S1315.dirB; norm_num
      rw [h0] at hle
      exact le_antisymm hle hnn
    · refine ⟨p, Or.inr ⟨hpR, fun hpD => keyT27_ne ((mem_p27D.1 hpD).2.1.symm.trans hp.2.1)⟩, i - 2, ?_, ?_⟩
      · rw [path_len27 p hp.2.1]
        omega
      · rw [hp.2.2, S12.fdart_fdart', show i - 2 + 2 = i by omega]

open scoped Classical in
/-- The plain partner of a removed member (the member itself when there is none). -/
noncomputable def partnerOf {H : HK.HKData G} {f : H.ρ.Face} (R0 : Finset (Cluster H f)) (e : Cluster H f) :
    Cluster H f :=
  if h : ∃ p ∈ R0, Surv27 e p then Classical.choose h else e

open scoped Classical in
theorem partnerOf_spec {H : HK.HKData G} {f : H.ρ.Face} {R0 : Finset (Cluster H f)} {e : Cluster H f}
    (h : ∃ p ∈ R0, Surv27 e p) : partnerOf R0 e ∈ R0 ∧ Surv27 e (partnerOf R0 e) := by
  unfold partnerOf
  rw [dif_pos h]
  exact Classical.choose_spec h

open scoped Classical in
/-- **At most as many replacement clusters as kept plain key-27 members** (the partner map is injective). -/
theorem p27_card {H : HK.HKData G} {f : H.ρ.Face} (R0 : Finset (Cluster H f)) :
    ((p27D R0).image t3rOf).card ≤ (R0.filter (fun c => c ∉ p27D R0 ∧ c.T = tdxKeyT 27 false)).card := by
  refine Finset.card_image_le.trans ?_
  refine Finset.card_le_card_of_injOn (partnerOf R0) (fun e he => ?_) (fun e he e' he' heq => ?_)
  · obtain ⟨hpR, hs⟩ := partnerOf_spec (mem_p27D.1 (Finset.mem_coe.1 he)).2.2
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hpR, fun hpD => keyT27_ne ((mem_p27D.1 hpD).2.1.symm.trans hs.2.1), hs.2.1⟩
  · obtain ⟨-, hs⟩ := partnerOf_spec (mem_p27D.1 (Finset.mem_coe.1 he)).2.2
    obtain ⟨-, hs'⟩ := partnerOf_spec (mem_p27D.1 (Finset.mem_coe.1 he')).2.2
    have hd : H.ρ.fdart e.d₀ 2 = H.ρ.fdart e'.d₀ 2 := by
      rw [← hs.2.2, ← hs'.2.2, heq]
    have hd0 : e.d₀ = e'.d₀ := by
      unfold RotationSystem.fdart at hd
      exact (H.ρ.facePerm.injective.iterate 2) hd
    exact tdx_diag_same e e' (hs.1.trans hs'.1.symm) hd0.symm

/-! ### `CnsRepl27` -/

open scoped Classical in
/-- **The named input `CnsRepl27 H`** (`CnsLarge.lean`, route B for faces of length at least 72), from `Exc10 H`. -/
theorem p27_cnsRepl27 (H : HK.HKData G) (hE : L72.Exc10 H) : CnsRepl27 H := by
  intro d₀ h72
  have h12 : 12 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hoff : Pair27Off H (H.ρ.faceLen (H.ρ.face d₀)) := Tree.p27_off_all H _
  obtain ⟨R0, h1, h2, h3⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  obtain ⟨h4, h5, h6, h7⟩ := p27_fam_of H d₀ h12 R0 h1 h3
  refine ⟨R0, p27D R0, (p27D R0).image t3rOf, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨heR, heT, -⟩ := mem_p27D.1 he
  obtain ⟨haT, had, -⟩ := t3rOf_spec e heT
  have heP := h1 e heR
  have hb := p27_t3r_bnd H hE d₀ h12 e (t3rOf e) heT haT had
    (p27_start_ne6 H h12 hoff e heP heT) (p27_start_ne9 H h12 hoff e heP heT)
  have hp : (t3rOf e).T.path.length = 2 := by rw [haT]; exact hk01_len
  show chf H (t3rOf e) + ∑ v ∈ blockV (startOf H d₀ (t3rOf e)) (t3rOf e).T.path.length
    (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤ 17 / 18 * ((t3rOf e).T.path.length : ℚ)
  have hq : (17 : ℚ) / 18 * ((t3rOf e).T.path.length : ℚ) = 17 / 9 := by
    rw [hp]
    norm_num
  rw [hq]
  linarith

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_t3r_bnd
#print axioms Erdos64.Planar.Top.RP27.p27_fam_of
#print axioms Erdos64.Planar.Top.RP27.p27_card
#print axioms Erdos64.Planar.Top.RP27.p27_cnsRepl27
