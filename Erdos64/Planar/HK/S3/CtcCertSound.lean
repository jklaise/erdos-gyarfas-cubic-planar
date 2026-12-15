/-
Erdős Problem 64 for cubic planar graphs: soundness of the `CCert` check on both realizations (Track CTC).
-/
module

public import Erdos64.Planar.HK.S3.CtcCert
public import Erdos64.Planar.HK.S3.CtcFace
public import Erdos64.Planar.HK.S3.CtcSig
public import Erdos64.Planar.HK.S3.LgiYSound

/-!
# Soundness of `chkC`

* `ctc_rowWit_noContact`, `ctc_rowWit_noContactW`: a vertex with a row witness is never on `f` (`L ≥ 4`).
* `ctc_nodeR_real`, `ctc_nodeR_realW`: at a valid restricted node, an f-label of the decided vertex is adjacent to an
  f-label of a decided vertex of the face (Lemma 1.3 `ctc_adj0`, or the partner lemma `ctc_partner`).
* `chkC_sound`, `chkTopC_sound_pi2`: on a `Realization` (direct runs).
* `Shorten.chkC_short_soundW`, `Shorten.chkTopC_short_soundW`: on a `RealizationW`, for the shortened check.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem ctc_lkp_mem : ∀ (st : State) {key : ℕ × ℕ} {x : ℕ}, lkp st key = some x → (key, x) ∈ st
  | [], _, _, h => by simp [lkp] at h
  | (k, y) :: st, key, x, h => by
    unfold lkp at h
    by_cases hk : k = key
    · rw [if_pos hk] at h
      have hy : y = x := Option.some.inj h
      subst hk
      subst hy
      exact List.mem_cons_self
    · rw [if_neg hk] at h
      exact List.mem_cons_of_mem _ (ctc_lkp_mem st h)

theorem ctc_rng2 {P : Pair} {s v u : ℕ} (hv : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2)
    (hu : s = 1 ∧ u < P.n1 ∨ s = 2 ∧ u < P.n2) :
    (s = 1 ∧ v < P.n1 ∧ u < P.n1) ∨ (s = 2 ∧ v < P.n2 ∧ u < P.n2) := by
  omega

theorem ctc_ncMem_spec {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} {sv : ℕ × ℕ} (h : ctcNcMem nc sv = true) :
    ∃ e ∈ nc, e.1 = sv := by
  unfold ctcNcMem at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, by simpa using hb⟩

theorem ctc_ncOK_spec {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : ctcNcOK P nc = true) :
    ∀ e ∈ nc, ctcRowWit P e.1.1 e.1.2 e.2.1 e.2.2 = true := by
  unfold ctcNcOK at h
  exact List.all_eq_true.1 h

theorem ctc_rowWit_spec {P : Pair} {s v i t : ℕ} (h : ctcRowWit P s v i t = true) :
    ∃ F, (faceList P)[i]? = some (s, F) ∧ s ≠ 0 ∧ v ∉ ctcPathOf P s ∧ v ∈ F ∧
      (ctcPathOf P s).getD t 0 ∈ F ∧ (ctcPathOf P s).getD (t + 1) 0 ∈ F ∧
      t + 1 < (ctcPathOf P s).length := by
  unfold ctcRowWit at h
  rcases hF : (faceList P)[i]? with _ | ⟨s', F⟩
  · rw [hF] at h
    simp at h
  · rw [hF] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hs', hs0⟩, hnp⟩, hv⟩, h1⟩, h2⟩, ht⟩ := h
    subst hs'
    refine ⟨F, rfl, hs0, ?_, by simpa using hv, by simpa using h1, by simpa using h2, ht⟩
    intro hm
    have : (ctcPathOf P s').contains v = true := by simpa using hm
    rw [this] at hnp
    exact absurd hnp (by decide)

/-! ### The original realization -/

section R

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- **Row no-contact** (original realization): a vertex with a row witness is never on `f`. -/
theorem ctc_rowWit_noContact (Rl : Realization H P f) (h4 : 4 ≤ P.L) {s v i t : ℕ}
    (hw : ctcRowWit P s v i t = true) (hsv : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2) {j : ℕ}
    (hj : j < P.L) : Rl.Vr s v ≠ Rl.R j := by
  obtain ⟨F, hi, hs0, hnp, hv, hu1, hu2, ht⟩ := ctc_rowWit_spec hw
  rcases hsv with ⟨rfl, hvn⟩ | ⟨rfl, hvn⟩
  · have hp : ctcPathOf P 1 = P.path1 := by simp [ctcPathOf]
    rw [hp] at hnp hu1 hu2 ht
    have hm : P.path1.length ≤ P.L := Rl.hm1
    have hr1 := Rl.hpath1 t (by omega)
    have hr2 := Rl.hpath1 (t + 1) ht
    have hk2 : t + 1 = (t + 1) % P.L := (Nat.mod_eq_of_lt (by omega)).symm
    have hne : ∀ k, k < P.path1.length → j = k → Rl.Vr 1 v = Rl.R j → False := by
      intro k hk hjk hvj
      rw [hjk] at hvj
      have hu : P.path1.getD k 0 < P.n1 := Rl.hrange1 _ (getD_mem_list _ hk)
      have hvu : v ≠ P.path1.getD k 0 := fun he => hnp (he ▸ getD_mem_list _ hk)
      exact Rl.hVinj 1 v _ (Or.inl ⟨rfl, hvn, hu⟩) hvu (hvj.trans (Rl.hpath1 k hk).symm)
    intro hvj
    exact tdx_noContact_face Rl h4 hi hs0 hv hu1 hu2 (by omega) hk2 hr1 hr2 hj
      (fun h => hne t (by omega) h hvj) (fun h => hne (t + 1) ht h hvj) hvj
  · have hp : ctcPathOf P 2 = P.path2 := by simp [ctcPathOf]
    rw [hp] at hnp hu1 hu2 ht
    have hL0 : 0 < P.L := by omega
    have hr1 := Rl.hpath2 t (by omega)
    have hr2 := Rl.hpath2 (t + 1) ht
    have hk1 : (P.a + t) % P.L < P.L := Nat.mod_lt _ hL0
    have hk2 : (P.a + (t + 1)) % P.L = ((P.a + t) % P.L + 1) % P.L := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hne : ∀ k, k < P.path2.length → j = (P.a + k) % P.L → Rl.Vr 2 v = Rl.R j → False := by
      intro k hk hjk hvj
      have hu : P.path2.getD k 0 < P.n2 := Rl.hrange2 _ (getD_mem_list _ hk)
      have hvu : v ≠ P.path2.getD k 0 := fun he => hnp (he ▸ getD_mem_list _ hk)
      apply Rl.hVinj 2 v _ (Or.inr ⟨rfl, hvn, hu⟩) hvu
      rw [hvj, hjk]
      exact (Rl.hpath2 k hk).symm
    intro hvj
    exact tdx_noContact_face Rl h4 hi hs0 hv hu1 hu2 hk1 hk2 hr1 hr2 hj
      (fun h => hne t (by omega) h hvj) (fun h => hne (t + 1) ht h hvj) hvj

/-- **Restricted node** (original realization). -/
theorem ctc_nodeR_real (Rl : Realization H P f) {st : State} (hG : Good Rl st) {s v i s' : ℕ}
    {F : List ℕ} (hFi : (faceList P)[i]? = some (s', F)) (hok : ctcROK P st (s, v) i = true)
    (hnot : (s, v) ∉ st.map Prod.fst) (hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2)
    {ℓ : ℕ} (hR : Rl.R ℓ = Rl.Vr s v) (hℓL : ℓ < P.L) : ctcAdjF P st (s', F) ℓ = true := by
  unfold ctcROK at hok
  rw [hFi] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hss, hs0⟩, hvF⟩, hcase⟩ := hok
  have hss' : s' = s := hss
  subst hss'
  have hvF' : v ∈ F := by simpa using hvF
  obtain ⟨hC, hRg, hI⟩ := hG
  suffices hsuf : ∃ u ∈ F, ∃ m, lkp st (s', u) = some m ∧ m < P.L ∧
      (ℓ = (m + 1) % P.L ∨ m = (ℓ + 1) % P.L) by
    obtain ⟨u, hu, m, hm, hmL, hadj⟩ := hsuf
    unfold ctcAdjF
    rw [List.any_eq_true]
    refine ⟨some m, ?_, ?_⟩
    · unfold labFace
      apply List.mem_map.2
      refine ⟨u, hu, ?_⟩
      simp [labOfVert, hs0, hm]
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hmL, hadj⟩
  rcases hcase with hA | hB
  · unfold ctcHasF at hA
    rw [List.any_eq_true] at hA
    obtain ⟨o, ho, hom⟩ := hA
    rcases o with _ | m
    · simp at hom
    · have hmL : m < P.L := by simpa using hom
      unfold labFace at ho
      obtain ⟨u, hu, hum⟩ := List.mem_map.1 ho
      have hlk : lkp st (s', u) = some m := by simpa [labOfVert, hs0] using hum
      have hmem := ctc_lkp_mem st hlk
      have hVu : Rl.Vr s' u = Rl.R m := hC (s', u) m hmem
      have hurg : s' = 1 ∧ u < P.n1 ∨ s' = 2 ∧ u < P.n2 := hRg (s', u) m hmem
      have huv : u ≠ v := by
        rintro rfl
        exact hnot (List.mem_map.2 ⟨((s', u), m), hmem, rfl⟩)
      have hℓm : ℓ ≠ m := by
        intro h
        subst h
        exact Rl.hVinj s' v u (ctc_rng2 hs hurg) (Ne.symm huv) (hR.symm.trans hVu.symm)
      have hvf : Rl.R ℓ ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
        rw [hR]
        exact ctc_memF Rl hFi v hvF'
      have huf : Rl.R m ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
        rw [← hVu]
        exact ctc_memF Rl hFi u hu
      exact ⟨u, hu, m, hlk, hmL, (ctc_adj0 Rl hFi hs0 hℓL hmL hℓm hvf huf).symm⟩
  · rw [List.all_eq_true] at hB
    obtain ⟨u, hu, huv, j', hj', hVu, hadj⟩ := ctc_partner Rl hFi hs0 hvF' hℓL hR.symm
    have hdec := hB u hu
    simp only [Bool.or_eq_true, beq_iff_eq] at hdec
    rcases hdec with h | h
    · exact absurd h huv
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
      have hmem := ctc_lkp_mem st hm
      have hVm : Rl.Vr s' u = Rl.R m := hC _ _ hmem
      have hmj : m = j' := hI m j' (Or.inr (List.mem_map.2 ⟨_, hmem, rfl⟩)) (Or.inl hj')
        (hVm.symm.trans hVu)
      subst hmj
      exact ⟨u, hu, m, hm, hj', hadj.symm⟩

theorem ctc_candsN_mem (Rl : Realization H P f) {nc : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hnc : ctcNcOK P nc = true) {st : State} {s v d ℓ : ℕ}
    (hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2) (hℓ : ℓ ∈ cands P st s d)
    (hR : Rl.R ℓ = Rl.Vr s v) : ℓ ∈ ctcCandsN P st nc (s, v) d := by
  unfold ctcCandsN
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hmem, h4⟩ := hc
    obtain ⟨e, he, he1⟩ := ctc_ncMem_spec hmem
    have hw := ctc_ncOK_spec hnc e he
    rw [he1] at hw
    apply List.mem_filter.2
    refine ⟨hℓ, decide_eq_true ?_⟩
    by_contra hlt
    push_neg at hlt
    exact ctc_rowWit_noContact Rl h4 hw hs hlt hR.symm
  · exact hℓ

mutual
/-- Soundness of the `CCert` check on a `Realization`. -/
theorem chkC_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) :
    ∀ (c : CCert) (d : ℕ) (st : State), Good Rl st → chkC P nc d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chkC] at h
    rcases hsv : P.order[d]? with _ | ⟨s, v⟩
    · rw [hsv] at h
      simp at h
    · rw [hsv] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hs', hnot⟩, hkids⟩ := h
      have hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2 := by simpa using hs'
      have hnot' : (s, v) ∉ st.map Prod.fst := by
        intro hm
        have hc : (st.map Prod.fst).contains (s, v) = true := by simpa using hm
        rw [hc] at hnot
        exact absurd hnot (by decide)
      obtain ⟨ℓ, hℓ, hR, hi⟩ := exhaust Rl hG d hsv hs hnot'
      have hgood := good_child Rl hG (s, v) ℓ hs hR.symm hi
      exact kidsC_sound Rl hI hT4 hSub hSub1 hnc d st (s, v) _ ch hkids ℓ
        (ctc_candsN_mem Rl hnc hs hℓ hR) hgood
  | .nodeR i ch, d, st, hG, h => by
    rw [chkC] at h
    rcases hsv : P.order[d]? with _ | ⟨s, v⟩
    · rw [hsv] at h
      simp at h
    · rcases hFi : (faceList P)[i]? with _ | ⟨s', F⟩
      · rw [hsv, hFi] at h
        simp at h
      · rw [hsv, hFi] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs', hnot⟩, hok⟩, hkids⟩ := h
        have hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2 := by simpa using hs'
        have hnot' : (s, v) ∉ st.map Prod.fst := by
          intro hm
          have hc : (st.map Prod.fst).contains (s, v) = true := by simpa using hm
          rw [hc] at hnot
          exact absurd hnot (by decide)
        obtain ⟨ℓ, hℓ, hR, hi⟩ := exhaust Rl hG d hsv hs hnot'
        have hgood := good_child Rl hG (s, v) ℓ hs hR.symm hi
        have hℓ' : ℓ ∈ ctcCandsR P st s d (s', F) := by
          apply List.mem_filter.2
          refine ⟨hℓ, ?_⟩
          by_cases hlt : ℓ < P.L
          · rw [ctc_nodeR_real Rl hG hFi hok hnot' hs hR hlt, Bool.or_true]
          · simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl (by omega)
        exact kidsC_sound Rl hI hT4 hSub hSub1 hnc d st (s, v) _ ch hkids ℓ hℓ' hgood
  | .x c, d, st, hG, h => chkX_sound Rl hI hT4 hSub hSub1 c d st hG (by simpa [chkC] using h)
  | .dl i px py j qx qy k, _, st, hG, h => dl_sound Rl hG (by simpa [chkC] using h)

/-- The children of a node of a `CCert`: each child at a candidate label passes. -/
theorem kidsC_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List CCert),
      chkKidsC P nc d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsC] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkC_sound Rl hI hT4 hSub hSub1 hnc c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsC_sound Rl hI hT4 hSub hSub1 hnc d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsC] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsC] at h
end

end R

/-- **The two-cluster top form for `CCert`** (direct runs, `L ≤ 128`). -/
theorem chkTopC_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (hI : HKItems H)
    (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : CCert)
    (h : chkTopC (pairOf c1.T c2.T L a order) nc c = true) : False := by
  unfold chkTopC at h
  rw [Bool.and_eq_true] at h
  exact chkC_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hI
    (fun st w hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi1)
    (fun st cov i0 hG ht => sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    h.1 c 0 (initState (pairOf c1.T c2.T L a order))
    (good_init (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) h.2

/-! ### The W realization -/

section W

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- **Row no-contact** (W realization). -/
theorem ctc_rowWit_noContactW (Rl : RealizationW H P f) (h4 : 4 ≤ P.L) {s v i t : ℕ}
    (hw : ctcRowWit P s v i t = true) (hsv : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2) {j : ℕ}
    (hj : j < P.L) : Rl.Vr s v ≠ Rl.R j := by
  obtain ⟨F, hi, hs0, hnp, hv, hu1, hu2, ht⟩ := ctc_rowWit_spec hw
  rcases hsv with ⟨rfl, hvn⟩ | ⟨rfl, hvn⟩
  · have hp : ctcPathOf P 1 = P.path1 := by simp [ctcPathOf]
    rw [hp] at hnp hu1 hu2 ht
    have hm : P.path1.length ≤ P.L := Rl.hm1
    have hr1 := Rl.hpath1 t (by omega)
    have hr2 := Rl.hpath1 (t + 1) ht
    have hk2 : t + 1 = (t + 1) % P.L := (Nat.mod_eq_of_lt (by omega)).symm
    have hne : ∀ k, k < P.path1.length → j = k → Rl.Vr 1 v = Rl.R j → False := by
      intro k hk hjk hvj
      rw [hjk] at hvj
      have hu : P.path1.getD k 0 < P.n1 := Rl.hrange1 _ (getD_mem_list _ hk)
      have hvu : v ≠ P.path1.getD k 0 := fun he => hnp (he ▸ getD_mem_list _ hk)
      exact Rl.hVinj 1 v _ (Or.inl ⟨rfl, hvn, hu⟩) hvu (hvj.trans (Rl.hpath1 k hk).symm)
    intro hvj
    exact tdx_noContact_faceW Rl h4 hi hs0 hv hu1 hu2 (by omega) hk2 hr1 hr2 hj
      (fun h => hne t (by omega) h hvj) (fun h => hne (t + 1) ht h hvj) hvj
  · have hp : ctcPathOf P 2 = P.path2 := by simp [ctcPathOf]
    rw [hp] at hnp hu1 hu2 ht
    have hL0 : 0 < P.L := by omega
    have hr1 := Rl.hpath2 t (by omega)
    have hr2 := Rl.hpath2 (t + 1) ht
    have hk1 : (P.a + t) % P.L < P.L := Nat.mod_lt _ hL0
    have hk2 : (P.a + (t + 1)) % P.L = ((P.a + t) % P.L + 1) % P.L := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hne : ∀ k, k < P.path2.length → j = (P.a + k) % P.L → Rl.Vr 2 v = Rl.R j → False := by
      intro k hk hjk hvj
      have hu : P.path2.getD k 0 < P.n2 := Rl.hrange2 _ (getD_mem_list _ hk)
      have hvu : v ≠ P.path2.getD k 0 := fun he => hnp (he ▸ getD_mem_list _ hk)
      apply Rl.hVinj 2 v _ (Or.inr ⟨rfl, hvn, hu⟩) hvu
      rw [hvj, hjk]
      exact (Rl.hpath2 k hk).symm
    intro hvj
    exact tdx_noContact_faceW Rl h4 hi hs0 hv hu1 hu2 hk1 hk2 hr1 hr2 hj
      (fun h => hne t (by omega) h hvj) (fun h => hne (t + 1) ht h hvj) hvj

/-- **Restricted node** (W realization). -/
theorem ctc_nodeR_realW (Rl : RealizationW H P f) {st : State} (hG : GoodW Rl st) {s v i s' : ℕ}
    {F : List ℕ} (hFi : (faceList P)[i]? = some (s', F)) (hok : ctcROK P st (s, v) i = true)
    (hnot : (s, v) ∉ st.map Prod.fst) (hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2)
    {ℓ : ℕ} (hR : Rl.R ℓ = Rl.Vr s v) (hℓL : ℓ < P.L) : ctcAdjF P st (s', F) ℓ = true := by
  unfold ctcROK at hok
  rw [hFi] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hss, hs0⟩, hvF⟩, hcase⟩ := hok
  have hss' : s' = s := hss
  subst hss'
  have hvF' : v ∈ F := by simpa using hvF
  obtain ⟨hC, hRg, hI⟩ := hG
  suffices hsuf : ∃ u ∈ F, ∃ m, lkp st (s', u) = some m ∧ m < P.L ∧
      (ℓ = (m + 1) % P.L ∨ m = (ℓ + 1) % P.L) by
    obtain ⟨u, hu, m, hm, hmL, hadj⟩ := hsuf
    unfold ctcAdjF
    rw [List.any_eq_true]
    refine ⟨some m, ?_, ?_⟩
    · unfold labFace
      apply List.mem_map.2
      refine ⟨u, hu, ?_⟩
      simp [labOfVert, hs0, hm]
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hmL, hadj⟩
  rcases hcase with hA | hB
  · unfold ctcHasF at hA
    rw [List.any_eq_true] at hA
    obtain ⟨o, ho, hom⟩ := hA
    rcases o with _ | m
    · simp at hom
    · have hmL : m < P.L := by simpa using hom
      unfold labFace at ho
      obtain ⟨u, hu, hum⟩ := List.mem_map.1 ho
      have hlk : lkp st (s', u) = some m := by simpa [labOfVert, hs0] using hum
      have hmem := ctc_lkp_mem st hlk
      have hVu : Rl.Vr s' u = Rl.R m := hC (s', u) m hmem
      have hurg : s' = 1 ∧ u < P.n1 ∨ s' = 2 ∧ u < P.n2 := hRg (s', u) m hmem
      have huv : u ≠ v := by
        rintro rfl
        exact hnot (List.mem_map.2 ⟨((s', u), m), hmem, rfl⟩)
      have hℓm : ℓ ≠ m := by
        intro h
        subst h
        exact Rl.hVinj s' v u (ctc_rng2 hs hurg) (Ne.symm huv) (hR.symm.trans hVu.symm)
      have hvf : Rl.R ℓ ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
        rw [hR]
        exact ctc_memFW Rl hFi v hvF'
      have huf : Rl.R m ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
        rw [← hVu]
        exact ctc_memFW Rl hFi u hu
      exact ⟨u, hu, m, hlk, hmL, (ctc_adj0W Rl hFi hs0 hℓL hmL hℓm hvf huf).symm⟩
  · rw [List.all_eq_true] at hB
    obtain ⟨u, hu, huv, j', hj', hVu, hadj⟩ := ctc_partnerW Rl hFi hs0 hvF' hℓL hR.symm
    have hdec := hB u hu
    simp only [Bool.or_eq_true, beq_iff_eq] at hdec
    rcases hdec with h | h
    · exact absurd h huv
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
      have hmem := ctc_lkp_mem st hm
      have hVm : Rl.Vr s' u = Rl.R m := hC _ _ hmem
      have hmj : m = j' := hI m j' (Or.inr (List.mem_map.2 ⟨_, hmem, rfl⟩)) (Or.inl hj')
        (hVm.symm.trans hVu)
      subst hmj
      exact ⟨u, hu, m, hm, hj', hadj.symm⟩

end W

namespace Shorten

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

theorem ctc_sig_le_self (U : ℕ → Bool) (q : ℕ) : sig U q ≤ q := by
  rw [ctc_sig_card]
  calc ((Finset.range q).filter (fun x => ctcNb U x = true)).card ≤ (Finset.range q).card :=
        Finset.card_filter_le _ _
    _ = q := Finset.card_range q

theorem ctc_rowWit_short {used : ℕ → Bool} {P : Pair} {s v i t : ℕ}
    (h : ctcRowWit (shortPair used P) s v i t = true) : ctcRowWit P s v i t = true := by
  cases i with
  | zero =>
    exfalso
    have h0 : (faceList (shortPair used P))[0]? = some (0, List.range (shortPair used P).L) := by
      simp [faceList]
    unfold ctcRowWit at h
    rw [h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    omega
  | succ n =>
    unfold ctcRowWit at h ⊢
    rw [faceList_short_succ] at h
    exact h

theorem ctc_ncOK_short {used : ℕ → Bool} {P : Pair} {nc : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : ctcNcOK (shortPair used P) nc = true) : ctcNcOK P nc = true := by
  unfold ctcNcOK at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro e he
  exact ctc_rowWit_short (h e he)

/-- The shortened restriction check gives the real one. -/
theorem ctc_ROK_short {used : ℕ → Bool} {P : Pair} {st : State} {sv : ℕ × ℕ} {i : ℕ}
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    (h : ctcROK (shortPair used P) (shortState used P.L st) sv i = true) : ctcROK P st sv i = true := by
  cases i with
  | zero =>
    exfalso
    have h0 : (faceList (shortPair used P))[0]? = some (0, List.range (shortPair used P).L) := by
      simp [faceList]
    unfold ctcROK at h
    rw [h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
    exact h2 rfl
  | succ n =>
    unfold ctcROK at h ⊢
    rw [faceList_short_succ] at h
    rcases hF : (faceList P)[n + 1]? with _ | ⟨s', F⟩
    · rw [hF] at h
      simp at h
    · rw [hF] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
      rcases h4 with h4 | h4
      · left
        unfold ctcHasF at h4 ⊢
        rw [labFace_shortState P.L st h2 F, List.any_eq_true] at h4
        rw [List.any_eq_true]
        obtain ⟨o', ho', hom'⟩ := h4
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ho'
        refine ⟨o, ho, ?_⟩
        rcases o with _ | m
        · simp at hom'
        · have hm0 : shortLab used P.L m < (shortPair used P).L := by simpa using hom'
          have hm' : shortLab used P.L m < sig used P.L := hm0
          have hmst : m < P.L → used m = true := by
            intro hmL
            unfold labFace at ho
            obtain ⟨u, -, hum⟩ := List.mem_map.1 ho
            have hlk : lkp st (s', u) = some m := by simpa [labOfVert, h2] using hum
            exact hD _ (ctc_lkp_mem st hlk) hmL
          have := (lab_lt_iff hmst).1 hm'
          simpa using this
      · right
        rw [List.all_eq_true] at h4 ⊢
        intro u hu
        have := h4 u hu
        simp only [Bool.or_eq_true, beq_iff_eq] at this ⊢
        rcases this with h5 | h5
        · exact Or.inl h5
        · right
          rw [lkp_shortState] at h5
          simpa using h5

/-- An f-label adjacency of the real configuration is one of the shortened configuration. -/
theorem ctc_adjF_short {used : ℕ → Bool} {P : Pair} {st : State} {s : ℕ} {F : List ℕ} (hs : s ≠ 0)
    (h0 : used 0 = true) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {ℓ : ℕ} (hℓL : ℓ < P.L)
    (hℓu : used ℓ = true) (h : ctcAdjF P st (s, F) ℓ = true) :
    ctcAdjF (shortPair used P) (shortState used P.L st) (s, F) (shortLab used P.L ℓ) = true := by
  unfold ctcAdjF at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨o, ho, hom⟩ := h
  rcases o with _ | m
  · simp at hom
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hom
    obtain ⟨hmL, hadj⟩ := hom
    have hmu : used m = true := by
      unfold labFace at ho
      obtain ⟨u, -, hum⟩ := List.mem_map.1 ho
      have hlk : lkp st (s, u) = some m := by simpa [labOfVert, hs] using hum
      exact hD _ (ctc_lkp_mem st hlk) hmL
    refine ⟨some (shortLab used P.L m), ?_, ?_⟩
    · rw [labFace_shortState P.L st hs F]
      exact List.mem_map.2 ⟨some m, ho, rfl⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      have hK : (shortPair used P).L = sig used P.L := rfl
      rw [hK, shortLab_of_lt hmL, shortLab_of_lt hℓL]
      refine ⟨sig_strict hmu hmL, ?_⟩
      rcases hadj with ha | ha
      · left
        have hcase : ℓ = m + 1 ∨ (m + 1 = P.L ∧ ℓ = 0) := by
          rcases tdx_succ_mod hmL with ⟨e1, _⟩ | ⟨e1, e2⟩
          · rw [e1] at ha
            exact Or.inl ha
          · rw [e1] at ha
            exact Or.inr ⟨e2, ha⟩
        exact ((cyc_adj_iff h0 hmu hmL hℓu hℓL).2 hcase).symm
      · right
        have hcase : m = ℓ + 1 ∨ (ℓ + 1 = P.L ∧ m = 0) := by
          rcases tdx_succ_mod hℓL with ⟨e1, _⟩ | ⟨e1, e2⟩
          · rw [e1] at ha
            exact Or.inl ha
          · rw [e1] at ha
            exact Or.inr ⟨e2, ha⟩
        exact ((cyc_adj_iff h0 hℓu hℓL hmu hmL).2 hcase).symm

mutual
/-- **Composition for `CCert`** on the W path, for the shortened configuration. -/
theorem chkC_short_soundW {used : ℕ → Bool} (Rl : RealizationW H P f) (hc : CtcHypW Rl used)
    (hX : XLeafTransfersR3W Rl used) {nc : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hnc : ctcNcOK (shortPair used P) nc = true) :
    ∀ (c : CCert) (d : ℕ) (st : State), GoodW Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      cOK c = true → chkC (shortPair used P) nc d (shortState used P.L st) c = true → False
  | .node ch, d, st, hG, hD, h0, h => by
    rw [chkC] at h
    rcases hsv : (shortPair used P).order[d]? with _ | ⟨s, v⟩
    · rw [hsv] at h
      simp at h
    · rw [hsv] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hs', hnot⟩, hkids⟩ := h
      have hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2 := of_decide_eq_true hs'
      have hsv0 : P.order[d]? = some (s, v) := hsv
      have hnot' : (s, v) ∉ st.map Prod.fst := by
        intro hm
        have hc0 : ((shortState used P.L st).map Prod.fst).contains (s, v) = true := by
          rw [shortState_map_fst]
          simpa using hm
        rw [hc0] at hnot
        exact absurd hnot (by decide)
      obtain ⟨ℓ, hℓ, hR, hi⟩ := exhaustW Rl hG d hsv0 hs hnot'
      have hgood := good_childW Rl hG (s, v) ℓ hs hR.symm hi
      have hmem := cands_short_mem hc.hUL hc.hL hD hℓ
      have hℓu : used ℓ = true := hc.ctc s v ℓ hs hR.symm
      have hD' : ∀ e ∈ ((s, v), ℓ) :: st, e.2 < P.L → used e.2 = true := by
        intro e he hlt
        rcases List.mem_cons.1 he with h1 | h1
        · rw [h1]
          exact hℓu
        · exact hD e h1 hlt
      have h0' : cOKs ch = true := by
        simp only [cOK] at h0
        exact h0
      have hmem' : shortLab used P.L ℓ ∈
          ctcCandsN (shortPair used P) (shortState used P.L st) nc (s, v) d := by
        unfold ctcCandsN
        split_ifs with hcnd
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
          obtain ⟨hncm, h4⟩ := hcnd
          have hK : (shortPair used P).L = sig used P.L := rfl
          rw [hK] at h4
          have h4L : 4 ≤ P.L := le_trans h4 (ctc_sig_le_self used P.L)
          obtain ⟨e, he, he1⟩ := ctc_ncMem_spec hncm
          have hw := ctc_rowWit_short (ctc_ncOK_spec hnc e he)
          rw [he1] at hw
          have hge : P.L ≤ ℓ := by
            by_contra hlt
            push_neg at hlt
            exact ctc_rowWit_noContactW Rl h4L hw hs hlt hR.symm
          apply List.mem_filter.2
          refine ⟨hmem, decide_eq_true ?_⟩
          rw [hK, shortLab_of_ge hge]
          omega
        · exact hmem
      exact kidsC_short_soundW Rl hc hX hnc d st (s, v) _ ch h0' hkids ℓ (shortLab used P.L ℓ) hmem'
        rfl hgood hD'
  | .nodeR i ch, d, st, hG, hD, h0, h => by
    rw [chkC] at h
    rcases hsv : (shortPair used P).order[d]? with _ | ⟨s, v⟩
    · rw [hsv] at h
      simp at h
    · rcases hFi : (faceList (shortPair used P))[i]? with _ | ⟨s', F⟩
      · rw [hsv, hFi] at h
        simp at h
      · rw [hsv, hFi] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs', hnot⟩, hok⟩, hkids⟩ := h
        have hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2 := of_decide_eq_true hs'
        have hsv0 : P.order[d]? = some (s, v) := hsv
        have hnot' : (s, v) ∉ st.map Prod.fst := by
          intro hm
          have hc0 : ((shortState used P.L st).map Prod.fst).contains (s, v) = true := by
            rw [shortState_map_fst]
            simpa using hm
          rw [hc0] at hnot
          exact absurd hnot (by decide)
        have hokR : ctcROK P st (s, v) i = true := ctc_ROK_short hD hok
        have hi0 : i ≠ 0 := by
          rintro rfl
          have h00 : (faceList (shortPair used P))[0]? = some (0, List.range (shortPair used P).L) := by
            simp [faceList]
          rw [h00] at hFi
          have hs0 : s' = 0 := by
            have := Option.some.inj hFi
            exact (congrArg Prod.fst this).symm
          unfold ctcROK at hok
          rw [h00] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact hok.1.1.2 rfl
        obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
        have hFiR : (faceList P)[n + 1]? = some (s', F) := by
          rw [← faceList_short_succ (used := used)]
          exact hFi
        have hs'0 : s' ≠ 0 := by
          unfold ctcROK at hok
          rw [hFi] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact hok.1.1.2
        obtain ⟨ℓ, hℓ, hR, hi⟩ := exhaustW Rl hG d hsv0 hs hnot'
        have hgood := good_childW Rl hG (s, v) ℓ hs hR.symm hi
        have hmem := cands_short_mem hc.hUL hc.hL hD hℓ
        have hℓu : used ℓ = true := hc.ctc s v ℓ hs hR.symm
        have hD' : ∀ e ∈ ((s, v), ℓ) :: st, e.2 < P.L → used e.2 = true := by
          intro e he hlt
          rcases List.mem_cons.1 he with h1 | h1
          · rw [h1]
            exact hℓu
          · exact hD e h1 hlt
        have h0' : cOKs ch = true := by
          simp only [cOK] at h0
          exact h0
        have hmem' : shortLab used P.L ℓ ∈
            ctcCandsR (shortPair used P) (shortState used P.L st) s d (s', F) := by
          apply List.mem_filter.2
          refine ⟨hmem, ?_⟩
          by_cases hlt : ℓ < P.L
          · have hadj := ctc_nodeR_realW Rl hG hFiR hokR hnot' hs hR hlt
            rw [ctc_adjF_short hs'0 hc.h0 hD hlt hℓu hadj, Bool.or_true]
          · simp only [Bool.or_eq_true, decide_eq_true_eq]
            left
            have hK : (shortPair used P).L = sig used P.L := rfl
            rw [hK, shortLab_of_ge (by omega)]
            omega
        exact kidsC_short_soundW Rl hc hX hnc d st (s, v) _ ch h0' hkids ℓ (shortLab used P.L ℓ)
          hmem' rfl hgood hD'
  | .x c, d, st, hG, hD, h0, h =>
    chkX_short_soundR3W Rl hc hX c d st hG hD (by simpa [cOK] using h0) (by simpa [chkC] using h)
  | .dl i px py j qx qy k, _, st, hG, hD, _, h =>
    dl_soundW Rl hG (chkDL_transfer P st hD (by simpa [chkC] using h))

/-- The children of a node of a `CCert` on the W path. -/
theorem kidsC_short_soundW {used : ℕ → Bool} (Rl : RealizationW H P f) (hc : CtcHypW Rl used)
    (hX : XLeafTransfersR3W Rl used) {nc : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hnc : ctcNcOK (shortPair used P) nc = true) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List CCert), cOKs cs = true →
      chkKidsC (shortPair used P) nc d (shortState used P.L st) sv ls cs = true →
      ∀ (ℓ lam : ℕ), lam ∈ ls → shortLab used P.L ℓ = lam → GoodW Rl ((sv, ℓ) :: st) →
        (∀ e ∈ (sv, ℓ) :: st, e.2 < P.L → used e.2 = true) → False
  | _, _, _, [], [], _, _, _, _, hl, _, _, _ => by simp at hl
  | d, st, sv, ℓ0 :: ls, c :: cs, h0, h, ℓ, lam, hl, hsl, hG, hD => by
    rw [chkKidsC] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcap, hrest⟩ := h
    simp only [cOKs, Bool.and_eq_true] at h0
    obtain ⟨h0c, h0s⟩ := h0
    rcases List.mem_cons.1 hl with h1 | hl'
    · rw [h1] at hsl
      rw [← hsl] at hcap
      exact chkC_short_soundW Rl hc hX hnc c (d + 1) ((sv, ℓ) :: st) hG hD h0c hcap
    · exact kidsC_short_soundW Rl hc hX hnc d st sv ls cs h0s hrest ℓ lam hl' hsl hG hD
  | _, _, _, [], _ :: _, _, h, _, _, _, _, _, _ => by simp [chkKidsC] at h
  | _, _, _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [chkKidsC] at h
end

/-- **Top-level composition for `CCert`** on the W path. -/
theorem chkTopC_short_soundW {used : ℕ → Bool} (Rl : RealizationW H P f) (hc : CtcHypW Rl used)
    (hX : XLeafTransfersR3W Rl used) (ha : P.a < P.L) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : CCert)
    (h0 : cOK c = true) (h : chkTopC (shortPair used P) nc c = true) : False := by
  unfold chkTopC at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hnc, h⟩ := h
  rw [initState_shortW Rl hc ha] at h
  exact chkC_short_soundW Rl hc hX hnc c 0 (initState P) (good_initW Rl) (hD_initW Rl hc) h0 h

end Shorten

#print axioms chkTopC_sound_pi2
#print axioms Shorten.chkTopC_short_soundW

end Erdos64.Planar.HK.S3.Tree
