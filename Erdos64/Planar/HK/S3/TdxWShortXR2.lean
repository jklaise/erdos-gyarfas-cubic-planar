/-
Erdős Problem 64 for cubic planar graphs: the shortened XCert composition on the W path with the SUB1 and h22
leaves (Track TDX, pilot).
-/
module

public import Erdos64.Planar.HK.S3.TdxWUsedER
public import Erdos64.Planar.HK.S3.TdxShortSub1H22

/-!
# The composition with SUB1 and h22

`xOK2` is `xOK` plus the leaf kinds `sub1` and `h22` (an `h22` witness without face `0`). The leaf transfers are
`XLeafTransfersR2W` (the fields of `XLeafTransfersRW` plus `sub1` and `h22`), and the composition is
`chkTopX_short_soundR2W`. `tdx_xLeafTransfersR2_realOfW` gives the transfers for the realization `realOfW` of two
clusters of `Πf`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

mutual
/-- The side condition with SUB1 and h22: the h22 and h23x leaves avoid face `0`. -/
def xOK2 : XCert → Bool
  | .node ch => xOK2s ch
  | .leaf _ => true
  | .t1 _ => true
  | .sub _ _ => true
  | .sub1 _ _ => true
  | .h22 _ idx => idx.all (fun i => i != 0)
  | .h231 i j _ _ => i != 0 && j != 0
  | .h232 i j _ _ => i != 0 && j != 0
  | .h234 _ i1 _ i2 _ i3 _ => i1 != 0 && i2 != 0 && i3 != 0
  | _ => false

/-- The side condition for a list of children. -/
def xOK2s : List XCert → Bool
  | [] => true
  | c :: cs => xOK2 c && xOK2s cs
end

/-- The leaf transfers with SUB1 and h22. -/
structure XLeafTransfersR2W {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : RealizationW H P f)
    (used : ℕ → Bool) : Prop where
  base : XLeafTransfersRW Rl used
  sub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), GoodW Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    subChk1 (shortPair used P) (shortState used P.L st) cov i0 = true → False
  h22 : ∀ (st : State) (m : ℕ) (idx : List ℕ), GoodW Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) → (idx.all (fun i => i != 0)) = true →
    h22Chk (shortPair used P) (shortState used P.L st) m idx = true → False

mutual

/-- **Composition for `XCert` with SUB1 and h22.** -/
theorem chkX_short_soundR2W {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : RealizationW H P f) (hc : CtcHypW Rl used) (hX : XLeafTransfersR2W Rl used) :
    ∀ (c : XCert) (d : ℕ) (st : State), GoodW Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      xOK2 c = true → chkX (shortPair used P) d (shortState used P.L st) c = true → False
  | .node ch, d, st, hG, hD, h0, h => by
    rw [chkX] at h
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
      have h0' : xOK2s ch = true := by
        simp only [xOK2] at h0
        exact h0
      exact kidsX_short_soundR2W Rl hc hX d st (s, v)
        (cands (shortPair used P) (shortState used P.L st) s d) ch h0' hkids ℓ
        (shortLab used P.L ℓ) hmem rfl hgood hD'
  | .leaf c, d, st, hG, hD, _, h => chk_short_soundW Rl hc c d st hG hD (by simpa [chkX] using h)
  | .t4 w, _, st, _, _, h0, _ => by simp [xOK2] at h0
  | .t1 w, _, st, hG, hD, _, h => hX.base.t1 st w hG hD (by simpa [chkX] using h)
  | .sub cov i0, _, st, hG, hD, _, h => hX.base.sub st cov i0 hG hD (by simpa [chkX] using h)
  | .sub1 cov i0, _, st, hG, hD, _, h => hX.sub1 st cov i0 hG hD (by simpa [chkX] using h)
  | .h22 m idx, _, st, hG, hD, h0, h =>
    hX.h22 st m idx hG hD (by simp only [xOK2] at h0; exact h0) (by simpa [chkX] using h)
  | .h231 i j p q, _, st, hG, hD, h0, h =>
    hX.base.h231 st i j p q hG hD (by simp only [xOK2] at h0; exact h0) (by simpa [chkX] using h)
  | .h232 i j p q, _, st, hG, hD, h0, h =>
    hX.base.h232 st i j p q hG hD (by simp only [xOK2] at h0; exact h0) (by simpa [chkX] using h)
  | .h233 fi gi hi p q p' s, _, st, _, _, h0, _ => by simp [xOK2] at h0
  | .h234 x i1 p1 i2 p2 i3 p3, _, st, hG, hD, h0, h =>
    hX.base.h234 st x i1 p1 i2 p2 i3 p3 hG hD (by simp only [xOK2] at h0; exact h0)
      (by simpa [chkX] using h)

theorem kidsX_short_soundR2W {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : RealizationW H P f) (hc : CtcHypW Rl used) (hX : XLeafTransfersR2W Rl used) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List XCert), xOK2s cs = true →
      chkKidsX (shortPair used P) d (shortState used P.L st) sv ls cs = true →
      ∀ (ℓ lam : ℕ), lam ∈ ls → shortLab used P.L ℓ = lam → GoodW Rl ((sv, ℓ) :: st) →
        (∀ e ∈ (sv, ℓ) :: st, e.2 < P.L → used e.2 = true) → False
  | _, _, _, [], [], _, _, _, _, hl, _, _, _ => by simp at hl
  | d, st, sv, ℓ0 :: ls, c :: cs, h0, h, ℓ, lam, hl, hsl, hG, hD => by
    rw [chkKidsX] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcap, hrest⟩ := h
    simp only [xOK2s, Bool.and_eq_true] at h0
    obtain ⟨h0c, h0s⟩ := h0
    rcases List.mem_cons.1 hl with h1 | hl'
    · rw [h1] at hsl
      rw [← hsl] at hcap
      exact chkX_short_soundR2W Rl hc hX c (d + 1) ((sv, ℓ) :: st) hG hD h0c hcap
    · exact kidsX_short_soundR2W Rl hc hX d st sv ls cs h0s hrest ℓ lam hl' hsl hG hD
  | _, _, _, [], _ :: _, _, h, _, _, _, _, _, _ => by simp [chkKidsX] at h
  | _, _, _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [chkKidsX] at h

end

/-- **Top-level composition with SUB1 and h22.** -/
theorem chkTopX_short_soundR2W {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : RealizationW H P f) (hc : CtcHypW Rl used) (hX : XLeafTransfersR2W Rl used)
    (ha : P.a < P.L) (c : XCert) (h0 : xOK2 c = true)
    (h : chkTopX (shortPair used P) c = true) : False := by
  unfold chkTopX at h
  rw [initState_shortW Rl hc ha] at h
  exact chkX_short_soundR2W Rl hc hX c 0 (initState P) (good_initW Rl) (hD_initW Rl hc) h0 h

/-- The transfers with SUB1 and h22 for the realization of two clusters of `Πf`. -/
theorem tdx_xLeafTransfersR2_realOfW {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (L a : ℕ) (order : List (ℕ × ℕ))
    (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hm1 : c1.T.path.length ≤ L)
    (hm2 : c2.T.path.length ≤ L) (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f)
    (hI : HKItems H) {used : ℕ → Bool} (h0 : used 0 = true) (hLpos : 0 < L) :
    XLeafTransfersR2W (realOfW H c1 c2 L a order hL hd hm1 hm2) used where
  base := tdx_xLeafTransfersR_realOfW c1 c2 L a order hL hd hm1 hm2 hPi1 hPi2 hI h0 hLpos
  sub1 := fun st cov i0 hG hD h =>
    sub_leaf_c1W c1 c2 L a order hL hd hm1 hm2 hPi1 hPi2 hG
      (tdx_subChk1_transfer _ st h0 hLpos hD h)
  h22 := fun st m idx hG hD hidx h =>
    h22_soundW (realOfW H c1 c2 L a order hL hd hm1 hm2) hI hG
      (tdx_h22Chk_transfer _ st hD (fun i hi => by
        have := List.all_eq_true.1 hidx i hi
        simpa using this) h)

#print axioms chkTopX_short_soundR2W
#print axioms tdx_xLeafTransfersR2_realOfW

end Erdos64.Planar.HK.S3.Tree.Shorten
