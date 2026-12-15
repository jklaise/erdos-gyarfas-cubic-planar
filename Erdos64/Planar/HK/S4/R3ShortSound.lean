/-
Erdős Problem 64 for cubic planar graphs: soundness of the shortened R3 runs (agent R3P).
-/
module

public import Erdos64.Planar.HK.S4.R3CertS
public import Erdos64.Planar.HK.S4.R3Sound

/-!
# Shortened R3 runs: soundness on the W path

The CTC composition `Shorten.chkC_short_soundW` for `RCert` trees with `rOK`:

* the nodes and the `XCert` / `dl` leaves exactly as for `CCert`;
* `acc`: a shortened accepting state is a real accepting state (`accChk_short`): the shortening keeps the decided
  vertices and maps the labels `≥ L` injectively to labels `≥ sig L`;
* `wl2`: the two edges lie on cluster faces (a label `≥ sig L` is not on the face `f`); the real labels of the two
  f-neighbours are used positions, and used positions that are consecutive on `f` stay consecutive after the
  shortening (`cyc_adj_iff`), so a shortened non-consecutive pair is a real non-consecutive pair
  (`wl2Chk_short`); then `wl2_soundW` (needs `L ≤ 128`, so that `f` is normal).

`chkTopR_short_soundW`: a shortened tree that passes for the shortened pair gives `False` on the real
configuration, where an accepting state is refuted by the hypothesis `hAcc` on real states.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section W

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- The f-labels are the vertices of `f` at their positions (W realization). -/
theorem r3_R_fvertW (Rl : RealizationW H P f) {j : ℕ} (hj : j < P.L) :
    Rl.R j = H.ρ.fvert (Rl.Dr 0) j := by
  have hf0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  have h := Rl.hface 0 0 (List.range P.L) hf0 j (by simpa using hj)
  rw [Rl.hR0 j hj, h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-- **The WL leaf, two-chord form** (W realization, `f` of length at most `128`). -/
theorem wl2_soundW (Rl : RealizationW H P f) (hL128 : P.L ≤ 128) {st : State} (hG : GoodW Rl st)
    {u x i1 p1 y i2 p2 : ℕ} (h : wl2Chk P st u x i1 p1 y i2 p2 = true) : False := by
  unfold wl2Chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨huL, hxL⟩, hyL⟩, hxy⟩, hnadj⟩, h1⟩, h2⟩ := h
  obtain ⟨a1, b1, e1, o1⟩ := edgeHas_spec h1
  obtain ⟨a2, b2, e2, o2⟩ := edgeHas_spec h2
  have hux : G.Adj (Rl.R u) (Rl.R x) := (nbr_factsW Rl hG e1 o1).2
  have huy : G.Adj (Rl.R u) (Rl.R y) := (nbr_factsW Rl hG e2 o2).2
  have humem : u < P.L ∨ u ∈ st.map Prod.snd := (nbr_factsW Rl hG e1 o1.symm).1
  have hust : u ∈ st.map Prod.snd := by
    rcases humem with h | h
    · omega
    · exact h
  have hlenF : H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) = P.L := by rw [Rl.face0, Rl.len0]
  have hnormF : H.Normal (H.ρ.face (Rl.Dr 0)) := by
    apply H.normal_of_faceLen_le
    rw [hlenF]
    exact hL128
  have hxF : Rl.R x ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    rw [r3_R_fvertW Rl hxL]
    exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) x
  have hyF : Rl.R y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    rw [r3_R_fvertW Rl hyL]
    exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) y
  have huF : Rl.R u ∉ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    intro hm
    obtain ⟨j, hj, hjv⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr 0) (Rl.R u)).1 hm
    rw [hlenF] at hj
    have hju : u = j := hG.2.2 u j (Or.inr hust) (Or.inl hj) (by rw [r3_R_fvertW Rl hj, hjv])
    omega
  have hRxy : Rl.R x ≠ Rl.R y := fun he => hxy (hG.2.2 x y (Or.inl hxL) (Or.inl hyL) he)
  obtain ⟨W, hxW, huW, hyW⟩ := r3_corner H hux huy hRxy
  have hWF : H.ρ.face (Rl.Dr 0) ≠ W := by
    intro he
    apply huF
    rw [he]
    exact huW
  obtain ⟨-, heF, -⟩ := H.lemma13 _ _ hWF (Or.inl hnormF) (Rl.R x) (Rl.R y) hRxy hxF hyF hxW hyW
  have hp : x < H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) := by rw [hlenF]; exact hxL
  have hq : y < H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) := by rw [hlenF]; exact hyL
  have hadj := adj_pos_of_edge H (Rl.Dr 0) hp hq
    (by rw [← r3_R_fvertW Rl hxL, ← r3_R_fvertW Rl hyL]; exact heF)
  rw [hlenF] at hadj
  have hpa : posAdj P.L x y = true := posAdj_iff.2 hadj
  rw [hpa] at hnadj
  exact absurd hnadj (by decide)

/-- **The accepting leaf** (W realization). -/
theorem acc_soundW (Rl : RealizationW H P f) {st : State} (hG : GoodW Rl st) (h : accChk P st = true)
    {v w : ℕ} (hv : v < P.n1) (hw : w < P.n2) (hvw : Rl.Vr 1 v = Rl.Vr 2 w) :
    ∃ j, j < P.L ∧ Rl.Vr 1 v = Rl.R j := by
  unfold accChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isSome_iff_exists] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨ℓ1, hl1⟩ := h1 v hv
  obtain ⟨ℓ2, hl2⟩ := h2 w hw
  have m1 := Tree.lkp_mem st (1, v) ℓ1 hl1
  have m2 := Tree.lkp_mem st (2, w) ℓ2 hl2
  have e1 : Rl.Vr 1 v = Rl.R ℓ1 := hG.1 _ _ m1
  have e2 : Rl.Vr 2 w = Rl.R ℓ2 := hG.1 _ _ m2
  have hl : ℓ1 = ℓ2 := hG.2.2 ℓ1 ℓ2 (Or.inr (List.mem_map.2 ⟨_, m1, rfl⟩))
    (Or.inr (List.mem_map.2 ⟨_, m2, rfl⟩)) (by rw [← e1, ← e2, hvw])
  subst hl
  by_cases hlt : ℓ1 < P.L
  · exact ⟨ℓ1, hlt, e1⟩
  · exfalso
    have hu1 : ℓ1 ∈ usedBy st 1 := (mem_usedBy st 1 ℓ1).2 ⟨v, m1⟩
    have hu2 : ℓ1 ∈ usedBy st 2 := (mem_usedBy st 2 ℓ1).2 ⟨w, m2⟩
    have h4 := h3 ℓ1 hu1
    rw [Bool.or_eq_true] at h4
    rcases h4 with h4 | h4
    · exact hlt (of_decide_eq_true h4)
    · have hc : (usedBy st 2).contains ℓ1 = true := by simpa using hu2
      rw [hc] at h4
      exact absurd h4 (by decide)

end W

/-! ### Leaf transfers -/

/-- A shortened accepting state is a real accepting state. -/
theorem accChk_short {used : ℕ → Bool} {P : Pair} {st : State}
    (h : accChk (shortPair used P) (shortState used P.L st) = true) : accChk P st = true := by
  unfold accChk at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun v hv => ?_, fun w hw => ?_⟩, fun ℓ hℓ => ?_⟩
  · have := h1 v hv
    rw [lkp_shortState] at this
    simpa using this
  · have := h2 w hw
    rw [lkp_shortState] at this
    simpa using this
  · have hmem : shortLab used P.L ℓ ∈ usedBy (shortState used P.L st) 1 := by
      rw [usedBy_shortState]
      exact List.mem_map.2 ⟨ℓ, hℓ, rfl⟩
    have h4 := h3 _ hmem
    rw [Bool.or_eq_true] at h4 ⊢
    by_cases hlt : ℓ < P.L
    · exact Or.inl (decide_eq_true hlt)
    · right
      have hge : sig used P.L ≤ shortLab used P.L ℓ := by
        rw [shortLab_of_ge (by omega)]
        omega
      rcases h4 with h4 | h4
      · have h5 : shortLab used P.L ℓ < (shortPair used P).L := of_decide_eq_true h4
        have h6 : shortLab used P.L ℓ < sig used P.L := h5
        omega
      · rw [Bool.not_eq_true'] at h4 ⊢
        rw [Bool.eq_false_iff]
        intro hc
        have hc' : ℓ ∈ usedBy st 2 := List.contains_iff_mem.1 hc
        have hc2 : (usedBy (shortState used P.L st) 2).contains (shortLab used P.L ℓ) = true := by
          rw [usedBy_shortState]
          exact List.contains_iff_mem.2 (List.mem_map.2 ⟨ℓ, hc', rfl⟩)
        rw [hc2] at h4
        exact absurd h4 (by decide)

/-- A union edge `u z` of the shortened state with `u ≥ sig L` is a union edge of the real state, on the same
face and position, with labels that shorten to `u`, `z`. -/
theorem edgeHas_short_real {used : ℕ → Bool} {P : Pair} {st : State} (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {u z i p : ℕ} (hu : sig used P.L ≤ u)
    (h : edgeHas (shortPair used P) (shortState used P.L st) u z i p = true) :
    ∃ u0 z0, shortLab used P.L u0 = u ∧ shortLab used P.L z0 = z ∧ (u0 < P.L → used u0 = true) ∧
      (z0 < P.L → used z0 = true) ∧ edgeHas P st u0 z0 i p = true := by
  obtain ⟨a', b', e, o⟩ := edgeHas_spec h
  have hKpos : 0 < (shortPair used P).L := sig_pos_of_len hL h0
  by_cases hi : i = 0
  · exfalso
    subst hi
    rw [edgeAt_zero_eq _ _ p hKpos] at e
    by_cases hp : p < (shortPair used P).L
    · rw [if_pos hp] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hmod : (p + 1) % (shortPair used P).L < (shortPair used P).L := Nat.mod_lt _ hKpos
      have hK : (shortPair used P).L = sig used P.L := rfl
      rcases o with ⟨h1, -⟩ | ⟨-, h1⟩ <;> omega
    · rw [if_neg hp] at e
      simp at e
  · obtain ⟨a, b, e', ha, hb⟩ := edgeAt_cluster_some P st hi e
    obtain ⟨Da, Db⟩ := cluster_label_D hD hi e'
    rcases o with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨a, b, ha.trans h1, hb.trans h2, Da, Db, ?_⟩
      unfold edgeHas
      rw [e']
      simp
    · refine ⟨b, a, hb.trans h2, ha.trans h1, Db, Da, ?_⟩
      unfold edgeHas
      rw [e']
      simp

/-- **A shortened WL leaf gives a real WL leaf.** -/
theorem wl2Chk_short {used : ℕ → Bool} {P : Pair} {st : State} (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {u x i1 p1 y i2 p2 : ℕ}
    (h : wl2Chk (shortPair used P) (shortState used P.L st) u x i1 p1 y i2 p2 = true) :
    ∃ u0 x0 y0, wl2Chk P st u0 x0 i1 p1 y0 i2 p2 = true := by
  unfold wl2Chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨huL, hxL⟩, hyL⟩, hxy⟩, hnadj⟩, h1⟩, h2⟩ := h
  have hK : (shortPair used P).L = sig used P.L := rfl
  rw [hK] at huL hxL hyL hnadj
  obtain ⟨u0, x0, hu0, hx0, Du0, Dx0, e1⟩ := edgeHas_short_real h0 hL hD huL h1
  obtain ⟨u1, y0, hu1, hy0, Du1, Dy0, e2⟩ := edgeHas_short_real h0 hL hD huL h2
  have hu10 : u1 = u0 := shortLab_inj_D Du1 Du0 (hu1.trans hu0.symm)
  subst hu10
  have hu0L : ¬ u1 < P.L := by
    intro hlt
    have := (lab_lt_iff Du1).2 hlt
    omega
  have hx0L : x0 < P.L := (lab_lt_iff Dx0).1 (by omega)
  have hy0L : y0 < P.L := (lab_lt_iff Dy0).1 (by omega)
  have hxs : sig used x0 = x := by rw [← shortLab_of_lt hx0L]; exact hx0
  have hys : sig used y0 = y := by rw [← shortLab_of_lt hy0L]; exact hy0
  have hxu : used x0 = true := Dx0 hx0L
  have hyu : used y0 = true := Dy0 hy0L
  have hxy0 : x0 ≠ y0 := by
    intro he
    apply hxy
    rw [← hxs, ← hys, he]
  have hnadj0 : posAdj P.L x0 y0 = false := by
    rw [Bool.eq_false_iff]
    intro hpa
    rcases posAdj_iff.1 hpa with ha | ha
    · have hcase : y0 = x0 + 1 ∨ (x0 + 1 = P.L ∧ y0 = 0) := by
        rcases tdx_succ_mod hx0L with ⟨e1', _⟩ | ⟨e1', e2'⟩
        · rw [e1'] at ha
          exact Or.inl ha
        · rw [e1'] at ha
          exact Or.inr ⟨e2', ha⟩
      have := (cyc_adj_iff h0 hxu hx0L hyu hy0L).2 hcase
      rw [hxs, hys] at this
      have : posAdj (sig used P.L) x y = true := posAdj_iff.2 (Or.inl this.symm)
      rw [this] at hnadj
      exact absurd hnadj (by decide)
    · have hcase : x0 = y0 + 1 ∨ (y0 + 1 = P.L ∧ x0 = 0) := by
        rcases tdx_succ_mod hy0L with ⟨e1', _⟩ | ⟨e1', e2'⟩
        · rw [e1'] at ha
          exact Or.inl ha
        · rw [e1'] at ha
          exact Or.inr ⟨e2', ha⟩
      have := (cyc_adj_iff h0 hyu hy0L hxu hx0L).2 hcase
      rw [hxs, hys] at this
      have : posAdj (sig used P.L) x y = true := posAdj_iff.2 (Or.inr this.symm)
      rw [this] at hnadj
      exact absurd hnadj (by decide)
  refine ⟨u1, x0, y0, ?_⟩
  unfold wl2Chk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨⟨by omega, hx0L⟩, hy0L⟩, hxy0⟩, hnadj0⟩, e1⟩, e2⟩

/-! ### The composition -/

section S

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

mutual
/-- **Composition for `RCert`** on the W path, for the shortened configuration. -/
theorem chkR_short_soundW {used : ℕ → Bool} (Rl : RealizationW H P f) (hc : CtcHypW Rl used)
    (hX : XLeafTransfersR3W Rl used) (hL128 : P.L ≤ 128) {nc : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hnc : ctcNcOK (shortPair used P) nc = true) {ac : Bool}
    (hAcc : ∀ st : State, GoodW Rl st → accChk P st = true → ac = true → False) :
    ∀ (c : RCert) (d : ℕ) (st : State), GoodW Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      rOK c = true → chkR ac (shortPair used P) nc d (shortState used P.L st) c = true → False
  | .node ch, d, st, hG, hD, h0, h => by
    rw [chkR] at h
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
      have h0' : rOKs ch = true := by
        simp only [rOK] at h0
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
      exact kidsR_short_soundW Rl hc hX hL128 hnc hAcc d st (s, v) _ ch h0' hkids ℓ
        (shortLab used P.L ℓ) hmem' rfl hgood hD'
  | .nodeR i ch, d, st, hG, hD, h0, h => by
    rw [chkR] at h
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
          have h00 : (faceList (shortPair used P))[0]? =
              some (0, List.range (shortPair used P).L) := by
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
        have h0' : rOKs ch = true := by
          simp only [rOK] at h0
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
        exact kidsR_short_soundW Rl hc hX hL128 hnc hAcc d st (s, v) _ ch h0' hkids ℓ
          (shortLab used P.L ℓ) hmem' rfl hgood hD'
  | .x c, d, st, hG, hD, h0, h => by
    have h' : chkX (shortPair used P) d (shortState used P.L st) c = true := by simpa [chkR] using h
    have h0' : xOK3 c = true := by simpa [rOK] using h0
    exact chkX_short_soundR3W Rl hc hX c d st hG hD h0' h'
  | .dl i px py j qx qy k, _, st, hG, hD, _, h => by
    have h' : chkDL (shortPair used P) (shortState used P.L st) i px py j qx qy k = true := by
      simpa [chkR] using h
    exact dl_soundW Rl hG (chkDL_transfer P st hD h')
  | .acc, _, st, hG, _, _, h => by
    simp only [chkR, Bool.and_eq_true] at h
    exact hAcc st hG (accChk_short h.2) h.1
  | .t1f w, _, _, _, _, h0, _ => by
    simp [rOK] at h0
  | .wl2 u x i1 p1 y i2 p2, _, st, hG, hD, _, h => by
    have h' : wl2Chk (shortPair used P) (shortState used P.L st) u x i1 p1 y i2 p2 = true := by
      simpa [chkR] using h
    obtain ⟨u0, x0, y0, h''⟩ := wl2Chk_short hc.h0 hc.hL hD h'
    exact wl2_soundW Rl hL128 hG h''
  | .h235 i j p q, _, _, _, _, h0, _ => by
    simp [rOK] at h0

/-- The children of a node of an `RCert` on the W path. -/
theorem kidsR_short_soundW {used : ℕ → Bool} (Rl : RealizationW H P f) (hc : CtcHypW Rl used)
    (hX : XLeafTransfersR3W Rl used) (hL128 : P.L ≤ 128) {nc : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hnc : ctcNcOK (shortPair used P) nc = true) {ac : Bool}
    (hAcc : ∀ st : State, GoodW Rl st → accChk P st = true → ac = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List RCert), rOKs cs = true →
      chkKidsR ac (shortPair used P) nc d (shortState used P.L st) sv ls cs = true →
      ∀ (ℓ lam : ℕ), lam ∈ ls → shortLab used P.L ℓ = lam → GoodW Rl ((sv, ℓ) :: st) →
        (∀ e ∈ (sv, ℓ) :: st, e.2 < P.L → used e.2 = true) → False
  | _, _, _, [], [], _, _, _, _, hl, _, _, _ => by simp at hl
  | d, st, sv, ℓ0 :: ls, c :: cs, h0, h, ℓ, lam, hl, hsl, hG, hD => by
    rw [chkKidsR] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcap, hrest⟩ := h
    simp only [rOKs, Bool.and_eq_true] at h0
    obtain ⟨h0c, h0s⟩ := h0
    rcases List.mem_cons.1 hl with h1 | hl'
    · rw [h1] at hsl
      rw [← hsl] at hcap
      exact chkR_short_soundW Rl hc hX hL128 hnc hAcc c (d + 1) ((sv, ℓ) :: st) hG hD h0c hcap
    · exact kidsR_short_soundW Rl hc hX hL128 hnc hAcc d st sv ls cs h0s hrest ℓ lam hl' hsl hG hD
  | _, _, _, [], _ :: _, _, h, _, _, _, _, _, _ => by simp [chkKidsR] at h
  | _, _, _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [chkKidsR] at h
end

/-- **Top-level composition for `RCert`** on the W path. -/
theorem chkTopR_short_soundW {used : ℕ → Bool} (Rl : RealizationW H P f) (hc : CtcHypW Rl used)
    (hX : XLeafTransfersR3W Rl used) (hL128 : P.L ≤ 128) (ha : P.a < P.L)
    (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : RCert) {ac : Bool}
    (hAcc : ∀ st : State, GoodW Rl st → accChk P st = true → ac = true → False)
    (h0 : rOK c = true) (h : chkTopR ac (shortPair used P) nc c = true) : False := by
  unfold chkTopR at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hnc, h⟩ := h
  rw [initState_shortW Rl hc ha] at h
  exact chkR_short_soundW Rl hc hX hL128 hnc hAcc c 0 (initState P) (good_initW Rl) (hD_initW Rl hc) h0 h

end S

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.wl2_soundW
#print axioms Erdos64.Planar.HK.S3.Tree.wl2Chk_short
#print axioms Erdos64.Planar.HK.S3.Tree.accChk_short
#print axioms Erdos64.Planar.HK.S3.Tree.chkTopR_short_soundW
