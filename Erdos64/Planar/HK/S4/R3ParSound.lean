/-
Erdős Problem 64 for cubic planar graphs: soundness of the R3 certificates with the PAR leaf (agent R3P).
-/
module

public import Erdos64.Planar.HK.S4.R3ParCert
public import Erdos64.Planar.HK.S4.R3Sound
public import Erdos64.Planar.HK.S3.RefutePar
public import Erdos64.Planar.HK.S3.LgiDL
public import Erdos64.Planar.HK.S3.CtcCertSound

/-!
# R3 certificates with PAR: soundness

* `parDist_real`: two faces named by `parDist` are different real faces (`distinct_real`, `dlDist_real`).
* `edgeHas_real`: a bond edge read on a face is an edge of the real face, and its labels are good.
* `parCyc_real`: a cycle that passes `parCycChk` is a cycle of `G` (as in `t1f_sound`, length at least `3`).
* `par_sound`: the PAR leaf gives `False` (`par_false_of_isCyc_exactly_one`): the cycle contains the bond edge of the
  faces `a`, `b` (its first edge), and it misses an end of each of the two other bond edges.
* `chkRP_sound`: the tree induction (the nodes as in `chkR_sound`; `r` subtrees by `chkR_sound`).
* `chkTopRP_sound_pi2`, `r3_pairAt_of_runsP`: the R3 form and the statement of `R3PairAt H n k1 k2` (unfolded) from
  `RRun` and `RPRun` runs and the cover `r3CoverAtP`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The Boolean form of "an end of the edge is not on the cycle". -/
theorem par_not_contains_or {l : List ℕ} {x y : ℕ} (h : (!l.contains x || !l.contains y) = true) :
    x ∉ l ∨ y ∉ l := by
  by_cases hx : x ∈ l
  · right
    intro hy
    have hcx : l.contains x = true := List.contains_iff_mem.2 hx
    have hcy : l.contains y = true := List.contains_iff_mem.2 hy
    rw [hcx, hcy] at h
    exact absurd h (by decide)
  · exact Or.inl hx

section R

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- Two faces named by `parDist` are different real faces. -/
theorem parDist_real (Rl : Realization H P f) {st : State} (hG : Good Rl st) {i j k : ℕ}
    (h : parDist P st i j k = true) : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr j) := by
  unfold parDist at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact distinct_real Rl h
  · exact dlDist_real Rl hG h
  · exact fun heq => dlDist_real Rl hG h heq.symm

/-- A bond edge read on a face is an edge of the real face, and its two labels are good. -/
theorem edgeHas_real (Rl : Realization H P f) {st : State} (hG : Good Rl st) {x y i p : ℕ}
    (h : edgeHas P st x y i p = true) :
    s(Rl.R x, Rl.R y) ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr i)) ∧ (x < P.L ∨ x ∈ st.map Prod.snd) ∧
      (y < P.L ∨ y ∈ st.map Prod.snd) := by
  obtain ⟨a, b, hE, hab⟩ := edgeHas_spec h
  obtain ⟨s, cyc, hi, hx, hy⟩ := edgeAt_spec P st i p a b hE
  have he := edge_at_real Rl hG hi hx hy
  have ha := lab_mem Rl hi hx
  have hb := lab_mem Rl hi hy
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨he, ha, hb⟩
  · exact ⟨by rw [Sym2.eq_swap]; exact he, hb, ha⟩

/-- A cycle that passes `parCycChk` is a cycle of `G`, and its labels are good. -/
theorem parCyc_real (Rl : Realization H P f) {st : State} (hG : Good Rl st) (w : T1Witness)
    (h : parCycChk P st w = true) :
    Erdos64.IsCyc G.Adj (w.cyc.map Rl.R) ∧ ∀ x ∈ w.cyc, x < P.L ∨ x ∈ st.map Prod.snd := by
  unfold parCycChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h3, hnd⟩, hlenE⟩, hedges⟩ := h
  have hE : ∀ q, q < w.cyc.length →
      G.Adj (Rl.R (w.cyc.getD q 0)) (Rl.R (w.cyc.getD ((q + 1) % w.cyc.length) 0)) ∧
      (w.cyc.getD q 0 < P.L ∨ w.cyc.getD q 0 ∈ st.map Prod.snd) ∧
      (w.cyc.getD ((q + 1) % w.cyc.length) 0 < P.L ∨
        w.cyc.getD ((q + 1) % w.cyc.length) 0 ∈ st.map Prod.snd) :=
    fun q hq => edgeOKf_adj Rl hG (hedges q hq)
  have hdec : ∀ x ∈ w.cyc, x < P.L ∨ x ∈ st.map Prod.snd := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := List.mem_iff_getElem.1 hx
    have h1 := (hE q hq).2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at h1
    rw [← hqx]
    simpa using h1
  have hinj : ∀ a ∈ w.cyc, ∀ b ∈ w.cyc, Rl.R a = Rl.R b → a = b := fun a ha b hb hab =>
    hG.2.2 a b (hdec a ha) (hdec b hb) hab
  have hnodupR : (w.cyc.map Rl.R).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab => hinj a ha b hb hab) hnd
  have hcons : ∀ q (hq : q + 1 < (w.cyc.map Rl.R).length),
      G.Adj ((w.cyc.map Rl.R)[q]) ((w.cyc.map Rl.R)[q + 1]) := by
    intro q hq
    have hq' : q + 1 < w.cyc.length := by simpa using hq
    have h1 := (hE q (by omega)).1
    rw [Nat.mod_eq_of_lt hq'] at h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q < w.cyc.length by omega),
      List.getElem?_eq_getElem hq'] using h1
  have hpath : Erdos64.IsPath G.Adj (w.cyc.map Rl.R) := isPath_of_consec _ _ hcons
  have hn0 : 0 < w.cyc.length := by omega
  have hh : w.cyc.head? = some (w.cyc.getD 0 0) := by
    rcases hcase : w.cyc with _ | ⟨a, t⟩
    · simp [hcase] at hn0
    · simp
  have hl : w.cyc.getLast? = some (w.cyc.getD (w.cyc.length - 1) 0) := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
    simp [show w.cyc.length - 1 < w.cyc.length by omega]
  have hclose : ∀ a b, (w.cyc.map Rl.R).head? = some a → (w.cyc.map Rl.R).getLast? = some b →
      G.Adj b a := by
    intro a b ha hb
    rw [List.head?_map, hh, Option.map_some, Option.some.injEq] at ha
    rw [List.getLast?_map, hl, Option.map_some, Option.some.injEq] at hb
    subst ha
    subst hb
    have h1 := (hE (w.cyc.length - 1) (by omega)).1
    have h0 : (w.cyc.length - 1 + 1) % w.cyc.length = 0 := by
      rw [Nat.sub_add_cancel hn0, Nat.mod_self]
    rw [h0] at h1
    exact h1
  exact ⟨⟨by simp; omega, hnodupR, hpath, hclose⟩, hdec⟩

/-- **The PAR leaf** (direct realization): a passing check gives `False`. -/
theorem par_sound (Rl : Realization H P f) {st : State} (hG : Good Rl st) {a b c kab kac kbc : ℕ}
    {eab eac ebc : ℕ × ℕ × ℕ × ℕ} {w : T1Witness}
    (h : parChk P st a b c kab kac kbc eab eac ebc w = true) : False := by
  obtain ⟨x1, y1, p1, q1⟩ := eab
  obtain ⟨x2, y2, p2, q2⟩ := eac
  obtain ⟨x3, y3, p3, q3⟩ := ebc
  unfold parChk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hcy⟩, htk⟩, hn2⟩, hn3⟩ := h
  have hd12 := parDist_real Rl hG hab
  have hd13 := parDist_real Rl hG hac
  have hd23 := parDist_real Rl hG hbc
  obtain ⟨e1a, -, -⟩ := edgeHas_real Rl hG h1
  obtain ⟨e1b, -, -⟩ := edgeHas_real Rl hG h2
  obtain ⟨e2a, gx2, gy2⟩ := edgeHas_real Rl hG h3
  obtain ⟨e2c, -, -⟩ := edgeHas_real Rl hG h4
  obtain ⟨e3b, gx3, gy3⟩ := edgeHas_real Rl hG h5
  obtain ⟨e3c, -, -⟩ := edgeHas_real Rl hG h6
  obtain ⟨hcyc, hgood⟩ := parCyc_real Rl hG w hcy
  have hrest : w.cyc = x1 :: y1 :: w.cyc.drop 2 := by
    have h := List.take_append_drop 2 w.cyc
    rw [htk] at h
    exact h.symm
  have hin : s(Rl.R x1, Rl.R y1) ∈ CycleList.cycEdges (w.cyc.map Rl.R) := by
    rw [hrest, List.map_cons, List.map_cons, CycleList.cycEdges_cons_cons]
    exact List.Mem.head _
  have hout : ∀ {x y : ℕ}, (x < P.L ∨ x ∈ st.map Prod.snd) → (y < P.L ∨ y ∈ st.map Prod.snd) →
      (x ∉ w.cyc ∨ y ∉ w.cyc) → s(Rl.R x, Rl.R y) ∉ CycleList.cycEdges (w.cyc.map Rl.R) := by
    intro x y gx gy hxy hm
    obtain ⟨hmx, hmy⟩ := CycleList.mem_of_mem_cycEdges hm
    obtain ⟨cx, hcx, hRx⟩ := List.mem_map.1 hmx
    obtain ⟨cy, hcy, hRy⟩ := List.mem_map.1 hmy
    have ex : cx = x := hG.2.2 cx x (hgood cx hcx) gx hRx
    have ey : cy = y := hG.2.2 cy y (hgood cy hcy) gy hRy
    rcases hxy with hx | hy
    · exact hx (ex ▸ hcx)
    · exact hy (ey ▸ hcy)
  exact par_false_of_isCyc_exactly_one H hd12 hd13 hd23 e1a e1b e2a e2c e3b e3c hcyc
    (Or.inl ⟨hin, hout gx2 gy2 (par_not_contains_or hn2), hout gx3 gy3 (par_not_contains_or hn3)⟩)

mutual
/-- Soundness of the `RPCert` check on a `Realization`. The `acc` leaves of the `RCert` subtrees are refuted by
`hAcc`. -/
theorem chkRP_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {ac : Bool}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → ac = true → False) :
    ∀ (c : RPCert) (d : ℕ) (st : State), Good Rl st → chkRP ac P nc d st c = true → False
  | .r c, d, st, hG, h => by
    have h' : chkR ac P nc d st c = true := by simpa [chkRP] using h
    exact chkR_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc c d st hG h'
  | .node ch, d, st, hG, h => by
    rw [chkRP] at h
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
      exact kidsRP_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st (s, v) _ ch hkids ℓ
        (ctc_candsN_mem Rl hnc hs hℓ hR) hgood
  | .nodeR i ch, d, st, hG, h => by
    rw [chkRP] at h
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
        exact kidsRP_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st (s, v) _ ch hkids ℓ hℓ' hgood
  | .par a b c kab kac kbc eab eac ebc w, _, st, hG, h => by
    have h' : parChk P st a b c kab kac kbc eab eac ebc w = true := by simpa [chkRP] using h
    exact par_sound Rl hG h'

/-- The children of a node of an `RPCert`: each child at a candidate label passes. -/
theorem kidsRP_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {ac : Bool}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → ac = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List RPCert),
      chkKidsRP ac P nc d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsRP] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkRP_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsRP_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsRP] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsRP] at h
end

end R

/-- **The two-cluster R3 form with PAR.** A tree that passes with `ac = true` shows that every common vertex of the
two clusters is on `f`. -/
theorem chkTopRP_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : RPCert)
    (h : chkTopRP true (pairOf c1.T c2.T L a order) nc c = true)
    (v : Fin c1.T.n) (w : Fin c2.T.n) (hvw : c1.φ v = c2.φ w) : c1.φ v ∈ H.ρ.faceVerts f := by
  by_contra hoff
  unfold chkTopRP at h
  rw [Bool.and_eq_true] at h
  have hV1 : (realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Vr 1 v.val = c1.φ v := by
    show vrOf H c1 c2 1 v.val = c1.φ v
    simp [vrOf, vtxOf_val]
  have hV2 : (realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Vr 2 w.val = c2.φ w := by
    show vrOf H c1 c2 2 w.val = c2.φ w
    simp [vrOf, vtxOf_val]
  have hRj : ∀ j, j < L → (realOf H c1 c2 L a order hL hd hm1 hm2 hL128).R j = H.ρ.fvert c1.d₀ j := by
    intro j hj
    show rOf H c1 c2 L order j = _
    simp [rOf, hj]
  refine chkRP_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) (hkItemsOf H)
    (fun st tw hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi1)
    (fun st cov i0 hG ht => sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun g k hg hk hgk => H.item23_five g k hg hk hgk) h.1 ?_ c 0
    (initState (pairOf c1.T c2.T L a order)) (good_init (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) h.2
  intro st hG hacc _
  obtain ⟨j, hj, hjv⟩ := acc_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hacc
    (v := v.val) (w := w.val) v.isLt w.isLt (by rw [hV1, hV2, hvw])
  apply hoff
  have hj' : j < L := hj
  rw [← hV1, hjv, hRj j hj']
  have hm := H.ρ.fvert_mem_faceVerts_ex c1.d₀ j
  rwa [c1.face_d₀] at hm

/-- **R3 at one face length from `RRun` and `RPRun` runs.** The statement is `R3PairAt H n k1 k2` of
`Top/MRowCompat.lean` (unfolded). -/
theorem r3_pairAt_of_runsP (H : HK.HKData G) (n k1 k2 : ℕ) (runs : List RRun) (runsP : List RPRun)
    (hok : runs.all (r3RunChk k1 k2 n) = true) (hokP : runsP.all (rpRunChk k1 k2 n) = true)
    (hcov : r3CoverAtP k1 k2 n runs runsP = true) (h2 : 1 ≤ tdxM k2) (h128 : n ≤ 128) :
    ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
      c2.T = tdxT2 k2 o → H.ρ.faceLen f = n → tdxM k1 ≤ a → a + tdxM k2 ≤ n →
      c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
      ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f := by
  intro f c1 c2 o a ho hc1 hc2 hL ha1 ha2 hd hPi1 hPi2 v w hvw
  have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
  rcases r3CoverAtP_spec hcov o ho a ha1 ha2 (by omega) with ⟨rr, hrr, hro, hra⟩ | ⟨rr, hrr, hro, hra⟩
  · have hck := List.all_eq_true.1 hok rr hrr
    unfold r3RunChk at hck
    rw [hro, hra] at hck
    exact chkTopR_sound_pi2 c1 c2 n a rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc rr.tree
      (by rw [hc1, hc2]; exact hck) v w hvw
  · have hck := List.all_eq_true.1 hokP rr hrr
    unfold rpRunChk at hck
    rw [hro, hra] at hck
    exact chkTopRP_sound_pi2 c1 c2 n a rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc rr.tree
      (by rw [hc1, hc2]; exact hck) v w hvw

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.parDist_real
#print axioms Erdos64.Planar.HK.S3.Tree.parCyc_real
#print axioms Erdos64.Planar.HK.S3.Tree.par_sound
#print axioms Erdos64.Planar.HK.S3.Tree.chkRP_sound
#print axioms Erdos64.Planar.HK.S3.Tree.chkTopRP_sound_pi2
#print axioms Erdos64.Planar.HK.S3.Tree.r3_pairAt_of_runsP
