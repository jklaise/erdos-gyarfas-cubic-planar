/-
Erdős Problem 64 for cubic planar graphs: soundness of the R3 certificates (agent R3P).
-/
module

public import Erdos64.Planar.HK.S4.R3Cert
public import Erdos64.Planar.HK.S3.CtcCore

/-!
# R3 certificates: soundness

* `r3_corner`: two distinct neighbours `x`, `y` of a vertex `u` of a cubic graph lie on one face with `u` (the
  corner face of `x u y`, from `rot_star3`).
* `edgeOKf_adj`, `t1f_sound`: the T1 leaf with free f-positions on the direct realization. The anchoring of
  `edgeOK` is not needed there: `Good` makes all f-labels `j < L` and all state labels distinct vertices.
* `wl2_sound`: a label `u ≥ L` (a vertex off `f`) with two f-neighbours at non-consecutive f-positions. The corner
  face `W` of `x u y` is not `f` (it contains `u`), and Lemma 1.3 for `f`, `W` makes `x y` an edge of `f`.
* `acc_sound`: at an accepting state, a common vertex of the two sides has an f-label.
* `chkR_sound`: the tree induction (copy of `chkC_sound` with the new leaves). The `acc` leaf is refuted by the
  hypothesis `hAcc`.
* `chkTopR_sound_pi2` (R3 form: a common vertex of the clusters is on `f`), `chkTopR_false_pi2` (a tree checked with
  `ac = false` gives `False`, for overlap pairs such as `(27,27)` at `21`), and `r3_pairAt_of_runs` (the statement of
  `R3PairAt H n k1 k2` from runs and the P-disjoint cover).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Corner face.** Two distinct neighbours `x`, `y` of `u` lie on one face together with `u`. -/
theorem r3_corner (H : HK.HKData G) {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y) (hxy : x ≠ y) :
    ∃ W : H.ρ.Face, x ∈ H.ρ.faceVerts W ∧ u ∈ H.ρ.faceVerts W ∧ y ∈ H.ρ.faceVerts W := by
  have key : ∀ D : G.Dart, D.fst ∈ H.ρ.faceVerts (H.ρ.face D) ∧ D.snd ∈ H.ρ.faceVerts (H.ρ.face D) ∧
      (H.ρ.facePerm D).snd ∈ H.ρ.faceVerts (H.ρ.face D) := fun D =>
    ⟨H.ρ.fst_mem_faceVerts D, H.ρ.snd_mem_faceVerts D, by
      have h := H.ρ.snd_mem_faceVerts (H.ρ.facePerm D)
      rwa [H.ρ.face_facePerm] at h⟩
  rcases rot_star3 H.ρ H.cubic (⟨(u, x), hx⟩ : G.Dart) (⟨(u, y), hy⟩ : G.Dart) rfl with h | h | h
  · exact absurd (congrArg (fun d : G.Dart => d.toProd.2) h).symm hxy
  · obtain ⟨h1, h2, h3⟩ := key (SimpleGraph.Dart.symm (⟨(u, x), hx⟩ : G.Dart))
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← h] at h3
    exact ⟨_, h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := key (SimpleGraph.Dart.symm (⟨(u, y), hy⟩ : G.Dart))
    have hr : H.ρ.rot (⟨(u, y), hy⟩ : G.Dart) = ⟨(u, x), hx⟩ := by
      rw [h]; exact H.ρ.rot_rot_rot H.cubic _
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, hr] at h3
    exact ⟨_, h3, h2, h1⟩

section R

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- An edge witness with free f-positions gives an adjacency of the realized labels; both labels are f-labels or
state labels. -/
theorem edgeOKf_adj (Rl : Realization H P f) {st : State} (hG : Good Rl st) {x y : ℕ} {w : ℕ × ℕ}
    (h : edgeOKf P st x y w = true) :
    G.Adj (Rl.R x) (Rl.R y) ∧ (x < P.L ∨ x ∈ st.map Prod.snd) ∧ (y < P.L ∨ y ∈ st.map Prod.snd) := by
  unfold edgeOKf at h
  split at h
  · simp at h
  · rename_i s cyc hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hk, hor⟩ := h
    have hn : (w.2 + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    have hlen : H.ρ.faceLen (H.ρ.face (Rl.Dr w.1)) = cyc.length := Rl.hlen w.1 s cyc hi
    have key : ∀ {a b : ℕ}, (labFace st (s, cyc))[w.2]? = some (some a) →
        (labFace st (s, cyc))[(w.2 + 1) % cyc.length]? = some (some b) → G.Adj (Rl.R a) (Rl.R b) := by
      intro a b ha hb
      have h1 := labAt_real Rl hG hi hk ha
      have h2 := labAt_real Rl hG hi hn hb
      have hmod : H.ρ.fvert (Rl.Dr w.1) ((w.2 + 1) % cyc.length) =
          H.ρ.fvert (Rl.Dr w.1) (w.2 + 1) := by
        rw [fvert_mod_faceLen H (Rl.Dr w.1) (w.2 + 1), hlen]
      rw [← h1, ← h2, hmod]
      exact H.ρ.adj_fvert_succ (Rl.Dr w.1) w.2
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨key ha hb, lab_mem Rl hi ha, lab_mem Rl hi hb⟩
    · exact ⟨(key ha hb).symm, lab_mem Rl hi hb, lab_mem Rl hi ha⟩

/-- **The T1 leaf with free f-positions** (direct realization): a passing check gives `False`. -/
theorem t1f_sound (Rl : Realization H P f) {st : State} (hG : Good Rl st) (w : T1Witness)
    (h : t1fCheck P st w = true) : False := by
  unfold t1fCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hU, hnd⟩, hlenE⟩, hedges⟩ := h
  have hU' : w.cyc.length = 4 ∨ w.cyc.length = 8 ∨ w.cyc.length = 16 ∨ w.cyc.length = 32 ∨
      w.cyc.length = 64 ∨ w.cyc.length = 128 := by
    simpa using hU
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
  have hn0 : 0 < w.cyc.length := by rcases hU' with h | h | h | h | h | h <;> omega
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
  have hcyc : Erdos64.IsCyc G.Adj (w.cyc.map Rl.R) :=
    ⟨by simp; omega, hnodupR, hpath, hclose⟩
  apply H.noU7 _ hcyc
  simp only [List.length_map]
  rcases hU' with h | h | h | h | h | h <;> rw [h] <;> decide

/-- The f-labels are the vertices of `f` at their positions (direct realization). -/
theorem r3_R_fvert (Rl : Realization H P f) {j : ℕ} (hj : j < P.L) : Rl.R j = H.ρ.fvert (Rl.Dr 0) j := by
  have hf0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  have h := Rl.hface 0 0 (List.range P.L) hf0 j (by simpa using hj)
  rw [Rl.hR0 j hj, h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-- **The WL leaf, two-chord form.** -/
theorem wl2_sound (Rl : Realization H P f) {st : State} (hG : Good Rl st) {u x i1 p1 y i2 p2 : ℕ}
    (h : wl2Chk P st u x i1 p1 y i2 p2 = true) : False := by
  unfold wl2Chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨huL, hxL⟩, hyL⟩, hxy⟩, hnadj⟩, h1⟩, h2⟩ := h
  obtain ⟨a1, b1, e1, o1⟩ := edgeHas_spec h1
  obtain ⟨a2, b2, e2, o2⟩ := edgeHas_spec h2
  have hux : G.Adj (Rl.R u) (Rl.R x) := (nbr_facts Rl hG e1 o1).2
  have huy : G.Adj (Rl.R u) (Rl.R y) := (nbr_facts Rl hG e2 o2).2
  have humem : u < P.L ∨ u ∈ st.map Prod.snd := (nbr_facts Rl hG e1 o1.symm).1
  have hust : u ∈ st.map Prod.snd := by
    rcases humem with h | h
    · omega
    · exact h
  have hf0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  have hlenF : H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) = P.L := by rw [Rl.face0, Rl.len0]
  have hnormF : H.Normal (H.ρ.face (Rl.Dr 0)) := by
    apply H.normal_of_faceLen_le
    rw [hlenF]
    have := Rl.hnorm 0 0 (List.range P.L) hf0
    simpa using this
  have hxF : Rl.R x ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    rw [r3_R_fvert Rl hxL]
    exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) x
  have hyF : Rl.R y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    rw [r3_R_fvert Rl hyL]
    exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) y
  have huF : Rl.R u ∉ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    intro hm
    obtain ⟨j, hj, hjv⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr 0) (Rl.R u)).1 hm
    rw [hlenF] at hj
    have hju : u = j := hG.2.2 u j (Or.inr hust) (Or.inl hj) (by rw [r3_R_fvert Rl hj, hjv])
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
  have hadj := adj_pos_of_edge H (Rl.Dr 0) hp hq (by rw [← r3_R_fvert Rl hxL, ← r3_R_fvert Rl hyL]; exact heF)
  rw [hlenF] at hadj
  have hpa : posAdj P.L x y = true := posAdj_iff.2 hadj
  rw [hpa] at hnadj
  exact absurd hnadj (by decide)

/-- **The accepting leaf.** At a state that passes `accChk`, a common vertex of the two sides has an f-label. -/
theorem acc_sound (Rl : Realization H P f) {st : State} (hG : Good Rl st) (h : accChk P st = true)
    {v w : ℕ} (hv : v < P.n1) (hw : w < P.n2) (hvw : Rl.Vr 1 v = Rl.Vr 2 w) :
    ∃ j, j < P.L ∧ Rl.Vr 1 v = Rl.R j := by
  unfold accChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isSome_iff_exists] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨ℓ1, hl1⟩ := h1 v hv
  obtain ⟨ℓ2, hl2⟩ := h2 w hw
  have m1 := lkp_mem st (1, v) ℓ1 hl1
  have m2 := lkp_mem st (2, w) ℓ2 hl2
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

mutual
/-- Soundness of the `RCert` check on a `Realization`. The `acc` leaf is refuted by `hAcc`. -/
theorem chkR_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {ac : Bool}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → ac = true → False) :
    ∀ (c : RCert) (d : ℕ) (st : State), Good Rl st → chkR ac P nc d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chkR] at h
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
      exact kidsR_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st (s, v) _ ch hkids ℓ
        (ctc_candsN_mem Rl hnc hs hℓ hR) hgood
  | .nodeR i ch, d, st, hG, h => by
    rw [chkR] at h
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
        exact kidsR_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st (s, v) _ ch hkids ℓ hℓ' hgood
  | .x c, d, st, hG, h => by
    have h' : chkX P d st c = true := by simpa [chkR] using h
    exact chkX_sound Rl hI hT4 hSub hSub1 c d st hG h'
  | .dl i px py j qx qy k, _, st, hG, h => by
    have h' : chkDL P st i px py j qx qy k = true := by simpa [chkR] using h
    exact dl_sound Rl hG h'
  | .acc, _, st, hG, h => by
    simp only [chkR, Bool.and_eq_true] at h
    exact hAcc st hG h.2 h.1
  | .t1f w, _, st, hG, h => by
    have h' : t1fCheck P st w = true := by simpa [chkR] using h
    exact t1f_sound Rl hG w h'
  | .wl2 u x i1 p1 y i2 p2, _, st, hG, h => by
    have h' : wl2Chk P st u x i1 p1 y i2 p2 = true := by simpa [chkR] using h
    exact wl2_sound Rl hG h'
  | .h235 i j p q, _, st, hG, h => by
    have h' : t23Chk P st 9 i j p q = true := by simpa [chkR] using h
    exact t23_sound Rl hG (by norm_num) h9 h'

/-- The children of a node of an `RCert`: each child at a candidate label passes. -/
theorem kidsR_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {ac : Bool}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → ac = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List RCert),
      chkKidsR ac P nc d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsR] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkR_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsR_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsR] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsR] at h
end

end R

/-- **The two-cluster R3 form.** A tree that passes with `ac = true` shows that every common vertex of the two
clusters is on `f`. -/
theorem chkTopR_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : RCert)
    (h : chkTopR true (pairOf c1.T c2.T L a order) nc c = true)
    (v : Fin c1.T.n) (w : Fin c2.T.n) (hvw : c1.φ v = c2.φ w) : c1.φ v ∈ H.ρ.faceVerts f := by
  by_contra hoff
  unfold chkTopR at h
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
  refine chkR_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) (hkItemsOf H)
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

/-- **A tree with no accepting leaf.** A tree that passes with `ac = false` gives `False` (overlap pairs). -/
theorem chkTopR_false_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : RCert)
    (h : chkTopR false (pairOf c1.T c2.T L a order) nc c = true) : False := by
  unfold chkTopR at h
  rw [Bool.and_eq_true] at h
  exact chkR_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) (hkItemsOf H)
    (fun st tw hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi1)
    (fun st cov i0 hG ht => sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun g k hg hk hgk => H.item23_five g k hg hk hgk) h.1
    (fun _ _ _ hac => absurd hac (by decide)) c 0
    (initState (pairOf c1.T c2.T L a order)) (good_init (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) h.2

/-- **R3 at one face length from runs.** The statement is `R3PairAt H n k1 k2` of `Top/MRowCompat.lean`
(unfolded, so that this file does not import the M-row chain). -/
theorem r3_pairAt_of_runs (H : HK.HKData G) (n k1 k2 : ℕ) (runs : List RRun)
    (hok : runs.all (r3RunChk k1 k2 n) = true) (hcov : r3CoverAt k1 k2 n runs = true)
    (h2 : 1 ≤ tdxM k2) (h128 : n ≤ 128) :
    ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
      c2.T = tdxT2 k2 o → H.ρ.faceLen f = n → tdxM k1 ≤ a → a + tdxM k2 ≤ n →
      c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
      ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f := by
  intro f c1 c2 o a ho hc1 hc2 hL ha1 ha2 hd hPi1 hPi2 v w hvw
  obtain ⟨rr, hrr, hro, hra⟩ := r3CoverAt_spec hcov o ho a ha1 ha2 (by omega)
  have hck := List.all_eq_true.1 hok rr hrr
  unfold r3RunChk at hck
  rw [hro, hra] at hck
  have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
  exact chkTopR_sound_pi2 c1 c2 n a rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc rr.tree
    (by rw [hc1, hc2]; exact hck) v w hvw

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.r3_corner
#print axioms Erdos64.Planar.HK.S3.Tree.t1f_sound
#print axioms Erdos64.Planar.HK.S3.Tree.wl2_sound
#print axioms Erdos64.Planar.HK.S3.Tree.chkTopR_sound_pi2
#print axioms Erdos64.Planar.HK.S3.Tree.chkTopR_false_pi2
#print axioms Erdos64.Planar.HK.S3.Tree.r3_pairAt_of_runs
