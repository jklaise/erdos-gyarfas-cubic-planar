/-
Erdős Problem 64 for cubic planar graphs: the XCert composition under shortening for the proved leaf kinds
(Track TDX, Tier A).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortH234
public import Erdos64.Planar.HK.S3.TdxShortSub

/-!
# The restricted XCert composition

`TdxShortX.lean` composes a shortened `XCert` with a real realization, given transfers for every leaf kind. This
file does the same for the leaf kinds whose transfers are proved: the `Cert` leaves, T1, SUB, h231, h232 and h234.
The side condition `xOK` says that the certificate uses only these kinds, and that the h23x leaves avoid face `0`.
The (6,12) certificates of `TdxRun612S.lean` satisfy it.

`tdx_xLeafTransfersR_realOf` provides the transfers for the realization `realOf` of two maximal clusters, for any
used set with `used 0 = true`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

mutual
/-- The side condition: only the leaf kinds with a proved transfer, and the h23x leaves avoid face `0`. -/
def xOK : XCert → Bool
  | .node ch => xOKs ch
  | .leaf _ => true
  | .t1 _ => true
  | .sub _ _ => true
  | .h231 i j _ _ => i != 0 && j != 0
  | .h232 i j _ _ => i != 0 && j != 0
  | .h234 _ i1 _ i2 _ i3 _ => i1 != 0 && i2 != 0 && i3 != 0
  | _ => false

/-- The side condition for a list of children. -/
def xOKs : List XCert → Bool
  | [] => true
  | c :: cs => xOK c && xOKs cs
end

/-- The leaf transfers for the proved leaf kinds. -/
structure XLeafTransfersR {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (used : ℕ → Bool) : Prop where
  t1 : ∀ (st : State) (w : T1Witness), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    t1Check (shortPair used P) (shortState used P.L st) w = true → False
  sub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    subChk (shortPair used P) (shortState used P.L st) cov i0 = true → False
  h231 : ∀ (st : State) (i j p q : ℕ), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    (i != 0 && j != 0) = true →
    t23Chk (shortPair used P) (shortState used P.L st) 3 i j p q = true → False
  h232 : ∀ (st : State) (i j p q : ℕ), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    (i != 0 && j != 0) = true →
    t23Chk (shortPair used P) (shortState used P.L st) 5 i j p q = true → False
  h234 : ∀ (st : State) (x i1 p1 i2 p2 i3 p3 : ℕ), Good Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) → (i1 != 0 && i2 != 0 && i3 != 0) = true →
    t234Chk (shortPair used P) (shortState used P.L st) x i1 p1 i2 p2 i3 p3 = true → False

mutual

/-- **Composition for `XCert`, proved leaf kinds.** -/
theorem chkX_short_soundR {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (hX : XLeafTransfersR Rl used) :
    ∀ (c : XCert) (d : ℕ) (st : State), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      xOK c = true → chkX (shortPair used P) d (shortState used P.L st) c = true → False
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
      have h0' : xOKs ch = true := by
        simp only [xOK] at h0
        exact h0
      exact kidsX_short_soundR Rl hc hX d st (s, v)
        (cands (shortPair used P) (shortState used P.L st) s d) ch h0' hkids ℓ
        (shortLab used P.L ℓ) hmem rfl hgood hD'
  | .leaf c, d, st, hG, hD, _, h => chk_short_sound Rl hc c d st hG hD (by simpa [chkX] using h)
  | .t4 w, _, st, _, _, h0, _ => by simp [xOK] at h0
  | .t1 w, _, st, hG, hD, _, h => hX.t1 st w hG hD (by simpa [chkX] using h)
  | .sub cov i0, _, st, hG, hD, _, h => hX.sub st cov i0 hG hD (by simpa [chkX] using h)
  | .sub1 cov i0, _, st, _, _, h0, _ => by simp [xOK] at h0
  | .h22 m idx, _, st, _, _, h0, _ => by simp [xOK] at h0
  | .h231 i j p q, _, st, hG, hD, h0, h =>
    hX.h231 st i j p q hG hD (by simp only [xOK] at h0; exact h0) (by simpa [chkX] using h)
  | .h232 i j p q, _, st, hG, hD, h0, h =>
    hX.h232 st i j p q hG hD (by simp only [xOK] at h0; exact h0) (by simpa [chkX] using h)
  | .h233 fi gi hi p q p' s, _, st, _, _, h0, _ => by simp [xOK] at h0
  | .h234 x i1 p1 i2 p2 i3 p3, _, st, hG, hD, h0, h =>
    hX.h234 st x i1 p1 i2 p2 i3 p3 hG hD (by simp only [xOK] at h0; exact h0)
      (by simpa [chkX] using h)

theorem kidsX_short_soundR {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (hX : XLeafTransfersR Rl used) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List XCert), xOKs cs = true →
      chkKidsX (shortPair used P) d (shortState used P.L st) sv ls cs = true →
      ∀ (ℓ lam : ℕ), lam ∈ ls → shortLab used P.L ℓ = lam → Good Rl ((sv, ℓ) :: st) →
        (∀ e ∈ (sv, ℓ) :: st, e.2 < P.L → used e.2 = true) → False
  | _, _, _, [], [], _, _, _, _, hl, _, _, _ => by simp at hl
  | d, st, sv, ℓ0 :: ls, c :: cs, h0, h, ℓ, lam, hl, hsl, hG, hD => by
    rw [chkKidsX] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcap, hrest⟩ := h
    simp only [xOKs, Bool.and_eq_true] at h0
    obtain ⟨h0c, h0s⟩ := h0
    rcases List.mem_cons.1 hl with h1 | hl'
    · rw [h1] at hsl
      rw [← hsl] at hcap
      exact chkX_short_soundR Rl hc hX c (d + 1) ((sv, ℓ) :: st) hG hD h0c hcap
    · exact kidsX_short_soundR Rl hc hX d st sv ls cs h0s hrest ℓ lam hl' hsl hG hD
  | _, _, _, [], _ :: _, _, h, _, _, _, _, _, _ => by simp [chkKidsX] at h
  | _, _, _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [chkKidsX] at h

end

/-- **Top-level composition, proved leaf kinds.** -/
theorem chkTopX_short_soundR {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (hX : XLeafTransfersR Rl used)
    (ha : P.a < P.L) (c : XCert) (h0 : xOK c = true)
    (h : chkTopX (shortPair used P) c = true) : False := by
  unfold chkTopX at h
  rw [initState_short Rl hc ha] at h
  exact chkX_short_soundR Rl hc hX c 0 (initState P) (good_init Rl) (hD_init Rl hc) h0 h

/-- The transfers for the realization of two maximal clusters. -/
theorem tdx_xLeafTransfersR_realOf {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ))
    (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hm1 : c1.T.path.length ≤ L)
    (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128) (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f)
    (hI : HKItems H) {used : ℕ → Bool} (h0 : used 0 = true) (hLpos : 0 < L) :
    XLeafTransfersR (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) used where
  t1 := fun st w hG hD h =>
    tdx_t1_short_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) h0 hLpos hG hD w h
  sub := fun st cov i0 hG hD h =>
    sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG
      (tdx_subChk_transfer _ st h0 hLpos hD h)
  h231 := tdx_h231_field _ hI
  h232 := tdx_h232_field _ hI
  h234 := tdx_h234_field _ hI

#print axioms chkTopX_short_soundR
#print axioms tdx_xLeafTransfersR_realOf

end Erdos64.Planar.HK.S3.Tree.Shorten
