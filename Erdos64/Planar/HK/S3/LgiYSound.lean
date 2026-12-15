/-
Erdős Problem 64 for cubic planar graphs: soundness of the `YCert` check on both realizations (Track LGI).
-/
module

public import Erdos64.Planar.HK.S3.LgiDL

/-!
# Soundness of `chkY`

* `chkY_sound`: on a `Realization`. A node is checked as in `chkX_sound`, an `XCert` subtree by `chkX_sound`, a DL
  leaf by `dl_sound`. `chkTopY_sound_pi2` is the two-cluster top form (as `chkTopX_sound_pi2`).
* `Shorten.chkY_short_soundW`: on a `RealizationW`, for the shortened configuration. A node is checked as in
  `chkX_short_soundR3W`, an `XCert` subtree by `chkX_short_soundR3W` (it needs `xOK3`, which `yOK` gives), a DL leaf
  by `chkDL_transfer` and `dl_soundW`. `chkTopY_short_soundW` is the top form.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

mutual
/-- Soundness of the `YCert` check on a `Realization`. -/
theorem chkY_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False) :
    ∀ (c : YCert) (d : ℕ) (st : State), Good Rl st → chkY P d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chkY] at h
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
      exact kidsY_sound Rl hI hT4 hSub hSub1 d st (s, v) (cands P st s d) ch hkids ℓ hℓ hgood
  | .x c, d, st, hG, h => chkX_sound Rl hI hT4 hSub hSub1 c d st hG (by simpa [chkY] using h)
  | .dl i px py j qx qy k, _, st, hG, h => dl_sound Rl hG (by simpa [chkY] using h)

/-- The children of a node of a `YCert`: each child at a candidate label passes. -/
theorem kidsY_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List YCert),
      chkKidsY P d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsY] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkY_sound Rl hI hT4 hSub hSub1 c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsY_sound Rl hI hT4 hSub hSub1 d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsY] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsY] at h
end

/-- The two-cluster top form for `YCert`: both clusters are maximal, and a passing tree gives `False`. -/
theorem chkTopY_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (hI : HKItems H) (c : YCert)
    (h : chkTopY (pairOf c1.T c2.T L a order) c = true) : False :=
  chkY_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hI
    (fun st w hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi1)
    (fun st cov i0 hG ht => sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    c 0 (initState (pairOf c1.T c2.T L a order))
    (good_init (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) h

namespace Shorten

mutual
/-- **Composition for `YCert`** on the W path, for the shortened configuration. -/
theorem chkY_short_soundW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : RealizationW H P f) (hc : CtcHypW Rl used) (hX : XLeafTransfersR3W Rl used) :
    ∀ (c : YCert) (d : ℕ) (st : State), GoodW Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      yOK c = true → chkY (shortPair used P) d (shortState used P.L st) c = true → False
  | .node ch, d, st, hG, hD, h0, h => by
    rw [chkY] at h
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
      have h0' : yOKs ch = true := by
        simp only [yOK] at h0
        exact h0
      exact kidsY_short_soundW Rl hc hX d st (s, v)
        (cands (shortPair used P) (shortState used P.L st) s d) ch h0' hkids ℓ
        (shortLab used P.L ℓ) hmem rfl hgood hD'
  | .x c, d, st, hG, hD, h0, h =>
    chkX_short_soundR3W Rl hc hX c d st hG hD (by simpa [yOK] using h0) (by simpa [chkY] using h)
  | .dl i px py j qx qy k, _, st, hG, hD, _, h =>
    dl_soundW Rl hG (chkDL_transfer P st hD (by simpa [chkY] using h))

/-- The children of a node of a `YCert` on the W path. -/
theorem kidsY_short_soundW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : RealizationW H P f) (hc : CtcHypW Rl used) (hX : XLeafTransfersR3W Rl used) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List YCert), yOKs cs = true →
      chkKidsY (shortPair used P) d (shortState used P.L st) sv ls cs = true →
      ∀ (ℓ lam : ℕ), lam ∈ ls → shortLab used P.L ℓ = lam → GoodW Rl ((sv, ℓ) :: st) →
        (∀ e ∈ (sv, ℓ) :: st, e.2 < P.L → used e.2 = true) → False
  | _, _, _, [], [], _, _, _, _, hl, _, _, _ => by simp at hl
  | d, st, sv, ℓ0 :: ls, c :: cs, h0, h, ℓ, lam, hl, hsl, hG, hD => by
    rw [chkKidsY] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcap, hrest⟩ := h
    simp only [yOKs, Bool.and_eq_true] at h0
    obtain ⟨h0c, h0s⟩ := h0
    rcases List.mem_cons.1 hl with h1 | hl'
    · rw [h1] at hsl
      rw [← hsl] at hcap
      exact chkY_short_soundW Rl hc hX c (d + 1) ((sv, ℓ) :: st) hG hD h0c hcap
    · exact kidsY_short_soundW Rl hc hX d st sv ls cs h0s hrest ℓ lam hl' hsl hG hD
  | _, _, _, [], _ :: _, _, h, _, _, _, _, _, _ => by simp [chkKidsY] at h
  | _, _, _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [chkKidsY] at h
end

/-- **Top-level composition for `YCert`** on the W path. -/
theorem chkTopY_short_soundW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : RealizationW H P f) (hc : CtcHypW Rl used) (hX : XLeafTransfersR3W Rl used)
    (ha : P.a < P.L) (c : YCert) (h0 : yOK c = true)
    (h : chkTopY (shortPair used P) c = true) : False := by
  unfold chkTopY at h
  rw [initState_shortW Rl hc ha] at h
  exact chkY_short_soundW Rl hc hX c 0 (initState P) (good_initW Rl) (hD_initW Rl hc) h0 h

end Shorten

#print axioms chkTopY_sound_pi2
#print axioms Shorten.chkTopY_short_soundW

end Erdos64.Planar.HK.S3.Tree
