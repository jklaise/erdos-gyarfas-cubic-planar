/-
Erdős Problem 64 for cubic planar graphs: class certificates, soundness and class completeness (agent RP27).
-/
module

public import Erdos64.Planar.HK.S4.RP27CCert
public import Erdos64.Planar.HK.S4.R3Sound

/-!
# Class completeness for the survivor pairs

* `clsChk_sound`: at a good state that passes the class check, every vertex has its class label, realised by its
  real vertex.
* `chkCls_sound`: the tree induction (copy of `chkR_sound` for `ClsCert`); an `r` subtree is `chkR_sound`; the accepting
  leaves and the class leaves are refuted by the hypotheses `hAcc` and `hCls`.
* `LabMatch c1 c2 n κ`: the two clusters carry the labels of the class state `κ`: a label `ℓ < n` is the vertex
  `fvert c1.d₀ ℓ` of `f`, a label `ℓ ≥ n` is a vertex off `f`, and two vertices of the two clusters are equal iff their
  labels are equal. This is the identification map of the class (on and off `f`).
* `R3PairAtCls H n k1 k2 cl` (class completeness at the length `n`): in every placement of `R3PairAt H n k1 k2`, the
  two clusters share no vertex off `f`, or they match a class state `κ` with `(o, a, κ) ∈ cl`.
* `chkTopCls_sound_pi2` (one run) and `r3_pairAtCls_of_runs` (runs and the P-disjoint cover).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section C

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- **The class leaf on a realization.** At a good state that passes `clsChk`, every vertex of both sides has a
label in `κ`; that label is a state label and is realised by the real vertex. -/
theorem clsChk_sound (Rl : Realization H P f) {st κ : State} (hG : Good Rl st) (h : clsChk P st κ = true) :
    (∀ v, v < P.n1 → ∃ ℓ, lkp κ (1, v) = some ℓ ∧ Rl.Vr 1 v = Rl.R ℓ ∧ ℓ ∈ st.map Prod.snd) ∧
    (∀ w, w < P.n2 → ∃ ℓ, lkp κ (2, w) = some ℓ ∧ Rl.Vr 2 w = Rl.R ℓ ∧ ℓ ∈ st.map Prod.snd) := by
  unfold clsChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · obtain ⟨hs, he⟩ := h1 v hv
    obtain ⟨ℓ, hl⟩ := Option.isSome_iff_exists.1 hs
    have m := lkp_mem st (1, v) ℓ hl
    refine ⟨ℓ, ?_, hG.1 _ _ m, List.mem_map.2 ⟨_, m, rfl⟩⟩
    rw [← he]
    exact hl
  · obtain ⟨hs, he⟩ := h2 w hw
    obtain ⟨ℓ, hl⟩ := Option.isSome_iff_exists.1 hs
    have m := lkp_mem st (2, w) ℓ hl
    refine ⟨ℓ, ?_, hG.1 _ _ m, List.mem_map.2 ⟨_, m, rfl⟩⟩
    rw [← he]
    exact hl

mutual
/-- Soundness of the `ClsCert` check on a `Realization`. The accepting leaves (inside `r` subtrees) and the class
leaves are refuted by `hAcc` and `hCls`. -/
theorem chkCls_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {cl : List (ℕ × ℕ × State)} {o a : ℕ}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → False)
    (hCls : ∀ (st : State) (i : ℕ), Good Rl st → clsLeafChk P cl o a i st = true → False) :
    ∀ (c : ClsCert) (d : ℕ) (st : State), Good Rl st → chkCls P nc cl o a d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chkCls] at h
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
      exact kidsCls_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc hCls d st (s, v) _ ch hkids ℓ
        (ctc_candsN_mem Rl hnc hs hℓ hR) hgood
  | .nodeR i ch, d, st, hG, h => by
    rw [chkCls] at h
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
        exact kidsCls_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc hCls d st (s, v) _ ch hkids ℓ hℓ' hgood
  | .r c, d, st, hG, h => by
    have h' : chkR true P nc d st c = true := by simpa [chkCls] using h
    exact chkR_sound Rl hI hT4 hSub hSub1 h9 hnc (fun st hG hacc _ => hAcc st hG hacc) c d st hG h'
  | .cls i, _, st, hG, h => by
    have h' : clsLeafChk P cl o a i st = true := by simpa [chkCls] using h
    exact hCls st i hG h'

/-- The children of a node of an `ClsCert`: each child at a candidate label passes. -/
theorem kidsCls_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {cl : List (ℕ × ℕ × State)} {o a : ℕ}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → False)
    (hCls : ∀ (st : State) (i : ℕ), Good Rl st → clsLeafChk P cl o a i st = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List ClsCert),
      chkKidsCls P nc cl o a d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsCls] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkCls_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc hCls c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsCls_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc hCls d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsCls] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsCls] at h
end

end C

/-- **The identification map of a class.** The pair `(c1, c2)` on the face `f` of length `n` carries the labels of
the class state `κ`: every vertex has a label in `κ`; a label `ℓ < n` is the vertex `fvert c1.d₀ ℓ` of `f`; a label
`ℓ ≥ n` is a vertex off `f`; a vertex of `c1` and a vertex of `c2` are equal iff their labels are equal. -/
def LabMatch {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (n : ℕ) (κ : State) : Prop :=
  (∀ v : Fin c1.T.n, ∃ ℓ, lkp κ (1, v.val) = some ℓ ∧ (ℓ < n → c1.φ v = H.ρ.fvert c1.d₀ ℓ) ∧
    (n ≤ ℓ → c1.φ v ∉ H.ρ.faceVerts f)) ∧
  (∀ w : Fin c2.T.n, ∃ ℓ, lkp κ (2, w.val) = some ℓ ∧ (ℓ < n → c2.φ w = H.ρ.fvert c1.d₀ ℓ) ∧
    (n ≤ ℓ → c2.φ w ∉ H.ρ.faceVerts f)) ∧
  (∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w ↔ lkp κ (1, v.val) = lkp κ (2, w.val))

/-- **Class completeness at one length.** In every placement of `R3PairAt H n k1 k2` (types `tdxT1 k1 o`,
`tdxT2 k2 o`, `c2` at offset `a`, both clusters in `Π_f`), the two clusters share no vertex off `f`, or they carry
the labels of a class state `κ` of the placement: `(o, a, κ) ∈ cl` and `LabMatch c1 c2 n κ`. -/
def R3PairAtCls (H : HK.HKData G) (n k1 k2 : ℕ) (cl : List (ℕ × ℕ × State)) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
    c2.T = tdxT2 k2 o → H.ρ.faceLen f = n → tdxM k1 ≤ a → a + tdxM k2 ≤ n →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
    (∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f) ∨
      ∃ κ, (o, a, κ) ∈ cl ∧ LabMatch c1 c2 n κ

/-- **One class run.** A tree that passes for the run `(o, a)` shows: no common vertex of the two clusters off `f`,
or the clusters carry the labels of a class state `κ` with `(o, a, κ) ∈ cl`. -/
theorem chkTopCls_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a o : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (nc : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (cl : List (ℕ × ℕ × State)) (c : ClsCert)
    (h : chkTopCls (pairOf c1.T c2.T L a order) nc cl o a c = true) :
    (∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f) ∨
      ∃ κ, (o, a, κ) ∈ cl ∧ LabMatch c1 c2 L κ := by
  by_contra hneg
  rw [not_or] at hneg
  obtain ⟨hn1, hn2⟩ := hneg
  push_neg at hn1
  obtain ⟨v, w, hvw, hoff⟩ := hn1
  unfold chkTopCls at h
  rw [Bool.and_eq_true] at h
  set Rl := realOf H c1 c2 L a order hL hd hm1 hm2 hL128 with hRl
  have hV1 : ∀ x : Fin c1.T.n, Rl.Vr 1 x.val = c1.φ x := by
    intro x
    show vrOf H c1 c2 1 x.val = c1.φ x
    simp [vrOf, vtxOf_val]
  have hV2 : ∀ x : Fin c2.T.n, Rl.Vr 2 x.val = c2.φ x := by
    intro x
    show vrOf H c1 c2 2 x.val = c2.φ x
    simp [vrOf, vtxOf_val]
  have hRj : ∀ j, j < L → Rl.R j = H.ρ.fvert c1.d₀ j := by
    intro j hj
    show rOf H c1 c2 L order j = _
    simp [rOf, hj]
  refine chkCls_sound Rl (hkItemsOf H)
    (fun st tw hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi1)
    (fun st cov i0 hG ht => sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun g k hg hk hgk => H.item23_five g k hg hk hgk) h.1 ?_ ?_ c 0
    (initState (pairOf c1.T c2.T L a order)) (good_init Rl) h.2
  · -- an accepting leaf: the common vertex is on `f`
    intro st hG hacc
    obtain ⟨j, hj, hjv⟩ := acc_sound Rl hG hacc (v := v.val) (w := w.val) v.isLt w.isLt
      (by rw [hV1, hV2, hvw])
    apply hoff
    have hj' : j < L := hj
    rw [← hV1, hjv, hRj j hj']
    have hm := H.ρ.fvert_mem_faceVerts_ex c1.d₀ j
    rwa [c1.face_d₀] at hm
  · -- a class leaf: the clusters match the class state
    intro st i hG hcl
    unfold clsLeafChk at hcl
    rcases he : cl[i]? with _ | ⟨o', a', κ⟩
    · rw [he] at hcl
      simp at hcl
    · rw [he] at hcl
      simp only [Bool.and_eq_true, beq_iff_eq] at hcl
      obtain ⟨⟨ho, ha⟩, hc⟩ := hcl
      have hmem : (o, a, κ) ∈ cl := by
        have hm := List.mem_of_getElem? he
        rw [ho, ha] at hm
        exact hm
      refine hn2 ⟨κ, hmem, ?_⟩
      obtain ⟨hc1, hc2⟩ := clsChk_sound Rl hG hc
      have hinj := hG.2.2
      have honf : ∀ ℓ, ℓ ∈ st.map Prod.snd → ∀ x, Rl.R ℓ = x → x ∈ H.ρ.faceVerts f → ℓ < L := by
        intro ℓ hℓ x hx hxf
        have hxf' : x ∈ H.ρ.faceVerts (H.ρ.face c1.d₀) := by
          rw [c1.face_d₀]
          exact hxf
        obtain ⟨j, hj, hjx⟩ := (H.ρ.mem_faceVerts_iff_exists c1.d₀ x).1 hxf'
        have hjL : j < L := by
          rw [c1.face_d₀, hL] at hj
          exact hj
        have hRR : Rl.R j = Rl.R ℓ := by rw [hRj j hjL, hjx, hx]
        have hjl := hinj j ℓ (Or.inl hjL) (Or.inr hℓ) hRR
        omega
      refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
      · obtain ⟨ℓ, hl, hR, hd'⟩ := hc1 x.val x.isLt
        refine ⟨ℓ, hl, fun hlt => ?_, fun hge hmf => ?_⟩
        · rw [← hV1 x, hR, hRj ℓ hlt]
        · have hlt := honf ℓ hd' (c1.φ x) (by rw [← hR, hV1 x]) hmf
          omega
      · obtain ⟨ℓ, hl, hR, hd'⟩ := hc2 x.val x.isLt
        refine ⟨ℓ, hl, fun hlt => ?_, fun hge hmf => ?_⟩
        · rw [← hV2 x, hR, hRj ℓ hlt]
        · have hlt := honf ℓ hd' (c2.φ x) (by rw [← hR, hV2 x]) hmf
          omega
      · obtain ⟨ℓ1, hl1, hR1, hd1⟩ := hc1 x.val x.isLt
        obtain ⟨ℓ2, hl2, hR2, hd2⟩ := hc2 y.val y.isLt
        rw [hl1, hl2]
        constructor
        · intro hxy
          have hRR : Rl.R ℓ1 = Rl.R ℓ2 := by rw [← hR1, ← hR2, hV1 x, hV2 y, hxy]
          rw [hinj ℓ1 ℓ2 (Or.inr hd1) (Or.inr hd2) hRR]
        · intro hl
          have hl' : ℓ1 = ℓ2 := Option.some.inj hl
          rw [← hV1 x, ← hV2 y, hR1, hR2, hl']

/-- **Class completeness at one length from runs** (`R3PairAtCls H n k1 k2 cl`): a class run for every orientation
and every P-disjoint placement (`clsCoverAt`), each passing `clsRunChk` with the class list `cl`. -/
theorem r3_pairAtCls_of_runs (H : HK.HKData G) (n k1 k2 : ℕ) (cl : List (ℕ × ℕ × State)) (runs : List ClsRun)
    (hok : runs.all (clsRunChk k1 k2 n cl) = true) (hcov : clsCoverAt k1 k2 n runs = true)
    (h2 : 1 ≤ tdxM k2) (h128 : n ≤ 128) : R3PairAtCls H n k1 k2 cl := by
  intro f c1 c2 o a ho hc1 hc2 hL ha1 ha2 hd hPi1 hPi2
  obtain ⟨rr, hrr, hro, hra⟩ := clsCoverAt_spec hcov o ho a ha1 ha2 (by omega)
  have hck := List.all_eq_true.1 hok rr hrr
  unfold clsRunChk at hck
  rw [hro, hra] at hck
  have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
  exact chkTopCls_sound_pi2 c1 c2 n a o rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc cl rr.tree
    (by rw [hc1, hc2]; exact hck)

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.clsChk_sound
#print axioms Erdos64.Planar.HK.S3.Tree.chkTopCls_sound_pi2
#print axioms Erdos64.Planar.HK.S3.Tree.r3_pairAtCls_of_runs
