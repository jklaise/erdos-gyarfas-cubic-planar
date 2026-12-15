/-
Erdős Problem 64 for cubic planar graphs: the `XCert` composition under shortening (Track TDX, third
experiment).
-/
module

public import Erdos64.Planar.HK.S3.TreeShortenCompose
public import Erdos64.Planar.HK.S3.TreeX

/-!
# A shortened `XCert` refutes every real realization

`chk_short_sound` (`TreeShortenCompose.lean`) composes a shortened `Cert` tree with a real realization.
This file does the same for `XCert` (`TreeX.lean`). The `Cert` leaves (`XCert.leaf`) use
`chk_short_sound` itself. The other leaves use *leaf transfers*: each one turns a shortened leaf check
into a refutation of the real state. The transfers are bundled as the hypothesis `XLeafTransfers`, in the
style of the hypotheses `hT4`, `hSub`, `hSub1` of `chkX_sound`.

The leaves h22 and h231 … h234 read face lengths (h22 sums them, h23x selects lengths 3, 5, 6). Face `0` has
the shortened length on the shortened pair and the real length on the real pair. So these leaves transfer
only when they avoid face `0`. The Boolean side condition `xNoF0` says so, and the transfers of these
leaves receive it.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

mutual
/-- The side condition: the h22 leaves do not list face `0`, and the h23x leaves do not use face `0`. -/
def xNoF0 : XCert → Bool
  | .node ch => xNoF0s ch
  | .h22 _ idx => !idx.contains 0
  | .h231 i j _ _ => i != 0 && j != 0
  | .h232 i j _ _ => i != 0 && j != 0
  | .h233 f g h _ _ _ _ => f != 0 && g != 0 && h != 0
  | .h234 _ i1 _ i2 _ i3 _ => i1 != 0 && i2 != 0 && i3 != 0
  | _ => true

/-- The side condition for a list of children. -/
def xNoF0s : List XCert → Bool
  | [] => true
  | c :: cs => xNoF0 c && xNoF0s cs
end

/-- The leaf transfers for the used positions `used` and the real realization `Rl`: a leaf check on the
shortened pair and the shortened state, on a good real state whose decided f-labels are used, gives
`False`. -/
structure XLeafTransfers {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (used : ℕ → Bool) : Prop where
  t4 : ∀ (st : State) (w : T4Witness), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    t4Check (shortPair used P) (shortState used P.L st) w = true → False
  t1 : ∀ (st : State) (w : T1Witness), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    t1Check (shortPair used P) (shortState used P.L st) w = true → False
  sub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    subChk (shortPair used P) (shortState used P.L st) cov i0 = true → False
  sub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    subChk1 (shortPair used P) (shortState used P.L st) cov i0 = true → False
  h22 : ∀ (st : State) (m : ℕ) (idx : List ℕ), Good Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) → (!idx.contains 0) = true →
    h22Chk (shortPair used P) (shortState used P.L st) m idx = true → False
  h231 : ∀ (st : State) (i j p q : ℕ), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    (i != 0 && j != 0) = true →
    t23Chk (shortPair used P) (shortState used P.L st) 3 i j p q = true → False
  h232 : ∀ (st : State) (i j p q : ℕ), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
    (i != 0 && j != 0) = true →
    t23Chk (shortPair used P) (shortState used P.L st) 5 i j p q = true → False
  h233 : ∀ (st : State) (f' g h p q p' s : ℕ), Good Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) → (f' != 0 && g != 0 && h != 0) = true →
    t233Chk (shortPair used P) (shortState used P.L st) f' g h p q p' s = true → False
  h234 : ∀ (st : State) (x i1 p1 i2 p2 i3 p3 : ℕ), Good Rl st →
    (∀ e ∈ st, e.2 < P.L → used e.2 = true) → (i1 != 0 && i2 != 0 && i3 != 0) = true →
    t234Chk (shortPair used P) (shortState used P.L st) x i1 p1 i2 p2 i3 p3 = true → False

mutual

/-- **Composition for `XCert`.** A shortened `XCert` check that passes, with the side condition, refutes
every good real state whose decided f-labels are used. -/
theorem chkX_short_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (hX : XLeafTransfers Rl used) :
    ∀ (c : XCert) (d : ℕ) (st : State), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      xNoF0 c = true → chkX (shortPair used P) d (shortState used P.L st) c = true → False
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
      have h0' : xNoF0s ch = true := by
        simp only [xNoF0] at h0
        exact h0
      exact kidsX_short_sound Rl hc hX d st (s, v)
        (cands (shortPair used P) (shortState used P.L st) s d) ch h0' hkids ℓ
        (shortLab used P.L ℓ) hmem rfl hgood hD'
  | .leaf c, d, st, hG, hD, _, h => chk_short_sound Rl hc c d st hG hD (by simpa [chkX] using h)
  | .t4 w, _, st, hG, hD, _, h => hX.t4 st w hG hD (by simpa [chkX] using h)
  | .t1 w, _, st, hG, hD, _, h => hX.t1 st w hG hD (by simpa [chkX] using h)
  | .sub cov i0, _, st, hG, hD, _, h => hX.sub st cov i0 hG hD (by simpa [chkX] using h)
  | .sub1 cov i0, _, st, hG, hD, _, h => hX.sub1 st cov i0 hG hD (by simpa [chkX] using h)
  | .h22 m idx, _, st, hG, hD, h0, h =>
    hX.h22 st m idx hG hD (by simp only [xNoF0] at h0; exact h0) (by simpa [chkX] using h)
  | .h231 i j p q, _, st, hG, hD, h0, h =>
    hX.h231 st i j p q hG hD (by simp only [xNoF0] at h0; exact h0) (by simpa [chkX] using h)
  | .h232 i j p q, _, st, hG, hD, h0, h =>
    hX.h232 st i j p q hG hD (by simp only [xNoF0] at h0; exact h0) (by simpa [chkX] using h)
  | .h233 fi gi hi p q p' s, _, st, hG, hD, h0, h =>
    hX.h233 st fi gi hi p q p' s hG hD (by simp only [xNoF0] at h0; exact h0)
      (by simpa [chkX] using h)
  | .h234 x i1 p1 i2 p2 i3 p3, _, st, hG, hD, h0, h =>
    hX.h234 st x i1 p1 i2 p2 i3 p3 hG hD (by simp only [xNoF0] at h0; exact h0)
      (by simpa [chkX] using h)

/-- The children of a shortened node: the child at the shortened label of the real decision refutes it. -/
theorem kidsX_short_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (hX : XLeafTransfers Rl used) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List XCert), xNoF0s cs = true →
      chkKidsX (shortPair used P) d (shortState used P.L st) sv ls cs = true →
      ∀ (ℓ lam : ℕ), lam ∈ ls → shortLab used P.L ℓ = lam → Good Rl ((sv, ℓ) :: st) →
        (∀ e ∈ (sv, ℓ) :: st, e.2 < P.L → used e.2 = true) → False
  | _, _, _, [], [], _, _, _, _, hl, _, _, _ => by simp at hl
  | d, st, sv, ℓ0 :: ls, c :: cs, h0, h, ℓ, lam, hl, hsl, hG, hD => by
    rw [chkKidsX] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcap, hrest⟩ := h
    simp only [xNoF0s, Bool.and_eq_true] at h0
    obtain ⟨h0c, h0s⟩ := h0
    rcases List.mem_cons.1 hl with h1 | hl'
    · rw [h1] at hsl
      rw [← hsl] at hcap
      exact chkX_short_sound Rl hc hX c (d + 1) ((sv, ℓ) :: st) hG hD h0c hcap
    · exact kidsX_short_sound Rl hc hX d st sv ls cs h0s hrest ℓ lam hl' hsl hG hD
  | _, _, _, [], _ :: _, _, h, _, _, _, _, _, _ => by simp [chkKidsX] at h
  | _, _, _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [chkKidsX] at h

end

/-- **Top-level composition for `XCert`.** A shortened `XCert` certificate that passes, with the side
condition, refutes every real realization. -/
theorem chkTopX_short_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} {used : ℕ → Bool}
    (Rl : Realization H P f) (hc : CtcHyp Rl used) (hX : XLeafTransfers Rl used)
    (ha : P.a < P.L) (c : XCert) (h0 : xNoF0 c = true)
    (h : chkTopX (shortPair used P) c = true) : False := by
  unfold chkTopX at h
  rw [initState_short Rl hc ha] at h
  exact chkX_short_sound Rl hc hX c 0 (initState P) (good_init Rl) (hD_init Rl hc) h0 h

#print axioms chkTopX_short_sound

end Erdos64.Planar.HK.S3.Tree.Shorten
