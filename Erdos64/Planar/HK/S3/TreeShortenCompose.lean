/-
Erdős Problem 64 for cubic planar graphs: tree composition under shortening (Track S3T).

A capped certificate, checked for the shortened pair, refutes every real realization. The used
positions are the positions `0` and `L` and the face-zero positions that carry a cluster vertex.
-/
module

public import Erdos64.Planar.HK.S3.TreeShortenL13
public import Erdos64.Planar.HK.S3.TreeSound

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## The used positions -/

open Classical in
/-- The used positions: `0`, the length `L`, and the face-zero positions whose real vertex is a
cluster vertex. -/
noncomputable def contactUsed {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}
    (Rl : Realization H P f) (j : ℕ) : Bool :=
  decide (j = 0 ∨ j = P.L ∨
    ∃ s v : ℕ, ((s = 1 ∧ v < P.n1) ∨ (s = 2 ∧ v < P.n2)) ∧ Rl.Vr s v = Rl.R j)

/-- The hypotheses on the used positions that the composition needs. -/
structure CtcHyp {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (used : ℕ → Bool) : Prop where
  h0 : used 0 = true
  hUL : used P.L = true
  hL : 0 < P.L
  ctc : ∀ (s v j : ℕ), ((s = 1 ∧ v < P.n1) ∨ (s = 2 ∧ v < P.n2)) → Rl.Vr s v = Rl.R j →
    used j = true

theorem contactUsed_iff {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (j : ℕ) : contactUsed Rl j = true ↔
      (j = 0 ∨ j = P.L ∨ ∃ s v : ℕ, ((s = 1 ∧ v < P.n1) ∨ (s = 2 ∧ v < P.n2)) ∧
        Rl.Vr s v = Rl.R j) := by
  unfold contactUsed
  simp only [decide_eq_true_eq]

theorem ctcHyp_contact {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hL : 0 < P.L) : CtcHyp Rl (contactUsed Rl) where
  h0 := (contactUsed_iff Rl 0).2 (Or.inl rfl)
  hUL := (contactUsed_iff Rl P.L).2 (Or.inr (Or.inl rfl))
  hL := hL
  ctc := fun s v j hv hR => (contactUsed_iff Rl j).2 (Or.inr (Or.inr ⟨s, v, hv, hR⟩))

/-! ## Shortened states and the shortened labels -/

theorem shortState_map_fst {used : ℕ → Bool} (L : ℕ) (st : State) :
    (shortState used L st).map Prod.fst = st.map Prod.fst := by
  simp [shortState, List.map_map, Function.comp_def]

theorem usedBy_shortState {used : ℕ → Bool} (L : ℕ) (st : State) (s : ℕ) :
    usedBy (shortState used L st) s = (usedBy st s).map (shortLab used L) := by
  simp [usedBy, shortState, List.filter_map, List.map_map, Function.comp_def]

/-- A used real label is the only real label with its shortened value. -/
theorem shortLab_eq_used {used : ℕ → Bool} {L a b : ℕ} (hUL : used L = true)
    (hb : used b = true) (hbL : b < L)
    (h : shortLab used L a = shortLab used L b) : a = b := by
  rw [shortLab_of_lt hbL] at h
  by_cases haL : a < L
  · rw [shortLab_of_lt haL] at h
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · exfalso
      have hb0 : 0 < b := by omega
      have h1 : sig used a ≤ sig used (b - 1) := sig_mono (by omega)
      have h2 : sig used b = sig used (b - 1) + 1 := by
        have h3 := sig_succ (used := used) (b - 1)
        rw [show b - 1 + 1 = b by omega, wt_pred_of_used hb hb0] at h3
        exact h3
      omega
    · exact hab
    · exfalso
      have h1 : sig used (b + 1) ≤ sig used a := sig_mono (by omega)
      have h2 : sig used (b + 1) = sig used b + 1 := by
        rw [sig_succ, wt_of_used hb]
      omega
  · exfalso
    rw [shortLab_of_ge (show L ≤ a by omega)] at h
    have h4 : sig used b < sig used L := sig_lt_last hUL (by omega) hbL
    omega

/-- The candidates of a real node are shortened to candidates of the shortened node. -/
theorem cands_short_mem {P : Pair} {st : State} {used : ℕ → Bool}
    (hUL : used P.L = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {s d ℓ : ℕ}
    (hℓ : ℓ ∈ cands P st s d) :
    shortLab used P.L ℓ ∈ cands (shortPair used P) (shortState used P.L st) s d := by
  unfold cands at hℓ ⊢
  -- a shortened label of a vertex of side `s` is never the shortened value of a new label
  have key : ∀ x ∈ usedBy st s, (ℓ < P.L ∨ P.L ≤ ℓ) →
      shortLab used P.L x = shortLab used P.L ℓ → x = ℓ := by
    intro x hx hℓcase heq
    unfold usedBy at hx
    obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
    obtain ⟨hpst, -⟩ := List.mem_filter.1 hp
    rw [← hpx] at heq ⊢
    by_cases hxL : p.2 < P.L
    · have hxu : used p.2 = true := hD p hpst hxL
      exact (shortLab_eq_used hUL hxu hxL heq.symm).symm
    · rw [shortLab_of_ge (show P.L ≤ p.2 by omega)] at heq
      rcases hℓcase with hlt | hge
      · have h4 : shortLab used P.L ℓ < sig used P.L := by
          rw [shortLab_of_lt hlt]
          exact sig_lt_last hUL hL hlt
        exfalso
        omega
      · rw [shortLab_of_ge hge] at heq
        omega
  rcases List.mem_append.1 hℓ with h1 | h1
  · rcases List.mem_append.1 h1 with h2 | h2
    · -- a face-zero label that no vertex of side `s` carries
      obtain ⟨hr, hu⟩ := List.mem_filter.1 h2
      have hlt : ℓ < P.L := List.mem_range.1 hr
      have hℓnot : ℓ ∉ usedBy st s := by simpa using hu
      have hsl : shortLab used P.L ℓ < sig used P.L := by
        rw [shortLab_of_lt hlt]
        exact sig_lt_last hUL hL hlt
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_filter.2
      refine ⟨List.mem_range.2 hsl, ?_⟩
      rw [usedBy_shortState]
      have hnotmem : shortLab used P.L ℓ ∉ (usedBy st s).map (shortLab used P.L) := by
        intro hmem
        obtain ⟨x, hx, hxeq⟩ := List.mem_map.1 hmem
        have hxℓ : x = ℓ := key x hx (Or.inl hlt) hxeq
        rw [hxℓ] at hx
        exact hℓnot hx
      simpa using hnotmem
    · -- a label `≥ L` of the other side
      obtain ⟨hm, hu⟩ := List.mem_filter.1 h2
      have hu2 := hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2
      obtain ⟨hge, hℓc⟩ := hu2
      have hℓnot : ℓ ∉ usedBy st s := by simpa using hℓc
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_filter.2
      refine ⟨?_, ?_⟩
      · obtain ⟨p, hp, hpℓ⟩ := List.mem_map.1 hm
        obtain ⟨hpst, hpred⟩ := List.mem_filter.1 hp
        apply List.mem_map.2
        refine ⟨(p.1, shortLab used P.L p.2), ?_, ?_⟩
        · apply List.mem_filter.2
          exact ⟨List.mem_map.2 ⟨p, hpst, rfl⟩, hpred⟩
        · rw [← hpℓ]
      · rw [Bool.and_eq_true]
        refine ⟨decide_eq_true ?_, ?_⟩
        · rw [shortLab_of_ge hge]
          show sig used P.L ≤ ℓ - P.L + sig used P.L
          omega
        · rw [usedBy_shortState]
          have hnotmem : shortLab used P.L ℓ ∉ (usedBy st s).map (shortLab used P.L) := by
            intro hmem
            obtain ⟨x, hx, hxeq⟩ := List.mem_map.1 hmem
            have hxℓ : x = ℓ := key x hx (Or.inr hge) hxeq
            rw [hxℓ] at hx
            exact hℓnot hx
          simpa using hnotmem
  · -- the fresh label
    apply List.mem_append_right
    rw [List.mem_singleton] at h1 ⊢
    rw [h1, shortLab_of_ge (show P.L ≤ P.L + d by omega)]
    simp only [shortPair]
    omega

/-! ## The initial state -/

theorem sig_id_of_used {used : ℕ → Bool} :
    ∀ (i : ℕ), (∀ j, j < i → used j = true) → sig used i = i
  | 0, _ => sig_zero
  | i + 1, h => by
    rw [sig_succ, wt_of_used (h i (Nat.lt_succ_self i)),
      sig_id_of_used i (fun j hj => h j (by omega))]

/-- The shortened labels of consecutive used positions advance by one, modulo the shortened
length. -/
theorem shortLab_wrap {used : ℕ → Bool} {L a : ℕ} (hU : used L = true) (hL : 0 < L)
    (ha : a < L) :
    ∀ i, (∀ j, j ≤ i → used ((a + j) % L) = true) →
      shortLab used L ((a + i) % L) = (sig used a + i) % sig used L
  | 0, _ => by
    simp only [Nat.add_zero]
    rw [Nat.mod_eq_of_lt ha, shortLab_of_lt ha, Nat.mod_eq_of_lt (sig_lt_last hU hL ha)]
  | i + 1, h => by
    have ih := shortLab_wrap hU hL ha i (fun j hj => h j (by omega))
    have hu : used ((a + i) % L) = true := h i (by omega)
    have hwu : wt used ((a + i) % L) = 1 := wt_of_used hu
    have hulL : (a + i) % L < L := Nat.mod_lt _ hL
    have hnext : (a + (i + 1)) % L = ((a + i) % L + 1) % L := by
      rw [Nat.mod_add_mod, show a + (i + 1) = a + i + 1 by omega]
    rw [hnext, shortLab_of_lt (Nat.mod_lt _ hL), sig_succ_mod_w hU hL hwu hulL,
      ← shortLab_of_lt hulL, ih, Nat.mod_add_mod]
    congr 1

theorem path1_used {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) {i : ℕ} (hi : i < P.path1.length) :
    used i = true :=
  hc.ctc 1 (P.path1.getD i 0) i (Or.inl ⟨rfl, Rl.hrange1 _ (getD_mem_list P.path1 hi)⟩)
    (Rl.hpath1 i hi)

theorem path2_used {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) {i : ℕ} (hi : i < P.path2.length) :
    used ((P.a + i) % P.L) = true :=
  hc.ctc 2 (P.path2.getD i 0) ((P.a + i) % P.L)
    (Or.inr ⟨rfl, Rl.hrange2 _ (getD_mem_list P.path2 hi)⟩) (Rl.hpath2 i hi)

/-- The shortened initial state is the initial state of the shortened pair. -/
theorem initState_short {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (ha : P.a < P.L) :
    initState (shortPair used P) = shortState used P.L (initState P) := by
  have hs1 : ∀ i, i < P.path1.length → shortLab used P.L i = i := by
    intro i hi
    rw [shortLab_of_lt (lt_of_lt_of_le hi Rl.hm1)]
    exact sig_id_of_used i (fun j hj => path1_used Rl hc (by omega))
  have hs2 : ∀ i, i < P.path2.length →
      shortLab used P.L ((P.a + i) % P.L) = (sig used P.a + i) % sig used P.L := fun i hi =>
    shortLab_wrap hc.hUL hc.hL ha i (fun j hj => path2_used Rl hc (by omega))
  unfold initState shortState
  simp only [shortPair, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp [hs1 i (List.mem_range.1 hi)]
  · apply List.map_congr_left
    intro i hi
    simp [hs2 i (List.mem_range.1 hi)]

theorem hD_init {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) :
    ∀ e ∈ initState P, e.2 < P.L → used e.2 = true := by
  intro e he _
  unfold initState at he
  rcases List.mem_append.1 he with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact path1_used Rl hc (List.mem_range.1 hi)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact path2_used Rl hc (List.mem_range.1 hi)

/-! ## Composition: a capped certificate refutes every real realization -/

mutual

theorem chk_short_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) :
    ∀ (c : Cert) (d : ℕ) (st : State), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      chk (shortPair used P) d (shortState used P.L st) c = true → False
  | .node ch, d, st, hG, hD, h => by
    rw [chk] at h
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
      obtain ⟨ℓ, hℓ, hR, hi⟩ := exhaust Rl hG d hsv0 hs hnot'
      have hgood := good_child Rl hG (s, v) ℓ hs hR.symm hi
      have hmem := cands_short_mem hc.hUL hc.hL hD hℓ
      have hℓu : used ℓ = true := hc.ctc s v ℓ hs hR.symm
      have hD' : ∀ e ∈ ((s, v), ℓ) :: st, e.2 < P.L → used e.2 = true := by
        intro e he hlt
        rcases List.mem_cons.1 he with h1 | h1
        · rw [h1]
          exact hℓu
        · exact hD e h1 hlt
      exact kids_short_sound Rl hc d st (s, v)
        (cands (shortPair used P) (shortState used P.L st) s d) ch hkids ℓ
        (shortLab used P.L ℓ) hmem rfl hgood hD'
  | .m2 i p j q k r, d, st, hG, hD, h => by
    have h' : chkM2 (shortPair used P) (shortState used P.L st) i p j q k r = true := by
      simpa [chk, leafOK] using h
    obtain ⟨p', q', r', h''⟩ := chkM2_transfer P st hc.h0 hc.hL hD i p j q k r h'
    exact m2_sound Rl hG h''
  | .t3 x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4, d, st, hG, hD, h => by
    have h' : chkT3 (shortPair used P) (shortState used P.L st) x y1 i1 p1 y2 i2 p2 y3 i3 p3
        y4 i4 p4 = true := by
      simpa [chk, leafOK] using h
    obtain ⟨w0, z1, j1, q1, z2, j2, q2, z3, j3, q3, z4, j4, q4, h''⟩ :=
      chkT3_transfer P st hc.h0 hc.hUL hc.hL hD x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 h'
    exact t3_sound Rl hG h''
  | .l13 i px py j qx qy, d, st, hG, hD, h => by
    have h' : chkL13 (shortPair used P) (shortState used P.L st) i px py j qx qy = true := by
      simpa [chk, leafOK] using h
    obtain ⟨px', py', qx', qy', h''⟩ :=
      chkL13_transfer P st hc.h0 hc.hUL hc.hL hD i px py j qx qy h'
    exact l13_sound Rl hG h''

theorem kids_short_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List Cert),
      chkKids (shortPair used P) d (shortState used P.L st) sv ls cs = true →
      ∀ (ℓ lam : ℕ), lam ∈ ls → shortLab used P.L ℓ = lam → Good Rl ((sv, ℓ) :: st) →
        (∀ e ∈ (sv, ℓ) :: st, e.2 < P.L → used e.2 = true) → False
  | _, _, _, [], [], _, _, _, hl, _, _, _ => by simp at hl
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, lam, hl, hsl, hG, hD => by
    rw [chkKids] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcap, hrest⟩ := h
    rcases List.mem_cons.1 hl with h1 | hl'
    · rw [h1] at hsl
      rw [← hsl] at hcap
      exact chk_short_sound Rl hc c (d + 1) ((sv, ℓ) :: st) hG hD hcap
    · exact kids_short_sound Rl hc d st sv ls cs hrest ℓ lam hl' hsl hG hD
  | _, _, _, [], _ :: _, h, _, _, _, _, _, _ => by simp [chkKids] at h
  | _, _, _, _ :: _, [], h, _, _, _, _, _, _ => by simp [chkKids] at h

end

/-- **Composition.** A certificate that passes the check of the shortened pair refutes every real
realization, once the used positions satisfy the contact hypotheses. -/
theorem chkTop_short_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (ha : P.a < P.L) (c : Cert)
    (h : chkTop (shortPair used P) c = true) : False := by
  unfold chkTop at h
  rw [initState_short Rl hc ha] at h
  exact chk_short_sound Rl hc c 0 (initState P) (good_init Rl) (hD_init Rl hc) h

/-- The composition with the contact predicate as the used positions. -/
theorem chkTop_contact_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}
    (Rl : Realization H P f) (hL : 0 < P.L) (ha : P.a < P.L) (c : Cert)
    (h : chkTop (shortPair (contactUsed Rl) P) c = true) : False :=
  chkTop_short_sound Rl (ctcHyp_contact Rl hL) ha c h

end Erdos64.Planar.HK.S3.Tree.Shorten
