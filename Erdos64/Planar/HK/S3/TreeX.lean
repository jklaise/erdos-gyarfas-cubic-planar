/-
Erdős Problem 64 for cubic planar graphs: certificates with the leaves of Track S3L.

`XCert` has the leaves of `TCert` (`leaf` with an old `Cert`, `t4` with a T4 witness) and the new leaves:
`t1` (a T1 cycle witness, checked by `t1Check`), `sub` (the SUB leaf for the smaller side 2, `subChk`),
`sub1` (the SUB leaf for the smaller side 1, `subChk1`), `h22` (HK 2.2 (1), `h22Chk`), `h231`, `h232` and
`h233` (HK 2.3 (1), (2), (3), `t23Chk` and `t233Chk`), and `h234` (HK 2.3 (4), `t234Chk`).
The types `Cert` and `TCert`, the checkers `chk`, `chk4`, `chkTopB4`, and the theorems
`chk_sound`, `chk4_sound`, `chkTop4_sound_pi` are not changed. The new family `chkX` has its own
soundness theorem `chkX_sound`, which takes the refutations of the T4 leaves and of the two SUB
directions as hypotheses, and the HK items `HKItems H` (LeafItems.lean). The two-cluster top form
`chkTopX_sound_pi2` supplies the refutations from the maximality of the clusters.
-/
module

public import Erdos64.Planar.HK.S3.TreeT1
public import Erdos64.Planar.HK.S3.TreeT4Build
public import Erdos64.Planar.HK.S3.LeafSub
public import Erdos64.Planar.HK.S3.LeafItems

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A certificate with the leaves of Track S3L. A `node` and its children are as in `TCert`. -/
inductive XCert where
  | node (ch : List XCert) : XCert
  | leaf (c : Cert) : XCert
  | t4 (w : T4Witness) : XCert
  | t1 (w : T1Witness) : XCert
  | sub (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ) : XCert
  | sub1 (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ) : XCert
  | h22 (m : ℕ) (idx : List ℕ) : XCert
  | h231 (i j p q : ℕ) : XCert
  | h232 (i j p q : ℕ) : XCert
  | h233 (f g h p q p' s : ℕ) : XCert
  | h234 (x i1 p1 i2 p2 i3 p3 : ℕ) : XCert

mutual
/-- The tree check with the leaves of `XCert`. -/
def chkX (P : Pair) (depth : ℕ) (st : State) : XCert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsX P depth st sv (cands P st sv.1 depth) ch
  | .leaf c => chk P depth st c
  | .t4 w => t4Check P st w
  | .t1 w => t1Check P st w
  | .sub cov i0 => subChk P st cov i0
  | .sub1 cov i0 => subChk1 P st cov i0
  | .h22 m idx => h22Chk P st m idx
  | .h231 i j p q => t23Chk P st 3 i j p q
  | .h232 i j p q => t23Chk P st 5 i j p q
  | .h233 f g h p q p' s => t233Chk P st f g h p q p' s
  | .h234 x i1 p1 i2 p2 i3 p3 => t234Chk P st x i1 p1 i2 p2 i3 p3

/-- The children of a node with the leaves of `XCert`: one per candidate label, in order. -/
def chkKidsX (P : Pair) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List XCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chkX P (depth + 1) ((sv, ℓ) :: st) c && chkKidsX P depth st sv ls cs
  | _, _ => false
end

mutual
/-- Soundness of the tree check with the leaves of `XCert`. The refutations `hT4` of the T4 leaves and
`hSub`, `hSub1` of the two SUB directions are hypotheses for the realization `Rl`; the HK items `hI` are
hypotheses. -/
theorem chkX_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False) :
    ∀ (c : XCert) (d : ℕ) (st : State), Good Rl st → chkX P d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chkX] at h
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
      exact kidsX_sound Rl hI hT4 hSub hSub1 d st (s, v) (cands P st s d) ch hkids ℓ hℓ hgood
  | .leaf c, d, st, hG, h => chk_sound Rl c d st hG (by simpa [chkX] using h)
  | .t4 w, _, st, hG, h => hT4 st w hG (by simpa [chkX] using h)
  | .t1 w, _, st, hG, h => t1_sound Rl hG w (by simpa [chkX] using h)
  | .sub cov i0, _, st, hG, h => hSub st cov i0 hG (by simpa [chkX] using h)
  | .sub1 cov i0, _, st, hG, h => hSub1 st cov i0 hG (by simpa [chkX] using h)
  | .h22 m idx, _, st, hG, h => h22_sound Rl hI hG (by simpa [chkX] using h)
  | .h231 i j p q, _, st, hG, h => t231_sound Rl hI hG (by simpa [chkX] using h)
  | .h232 i j p q, _, st, hG, h => t232_sound Rl hI hG (by simpa [chkX] using h)
  | .h233 fi gi hi p q p' s, _, st, hG, h => t233_sound Rl hI hG (by simpa [chkX] using h)
  | .h234 x i1 p1 i2 p2 i3 p3, _, st, hG, h => t234_sound Rl hI hG (by simpa [chkX] using h)

/-- The children of a node with the leaves of `XCert`: each child at a candidate label passes. -/
theorem kidsX_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List XCert),
      chkKidsX P d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsX] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkX_sound Rl hI hT4 hSub hSub1 c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsX_sound Rl hI hT4 hSub hSub1 d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsX] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsX] at h
end

/-- The check of a whole certificate with the leaves of `XCert`, for the placement of `P`. -/
def chkTopX (P : Pair) (c : XCert) : Bool :=
  chkX P 0 (initState P) c

/-- The two-cluster top form for `XCert`: both clusters are maximal, and a passing tree gives `False`.
The T4 leaves use `t4_sound`, the SUB leaves use `sub_leaf_c2` and `sub_leaf_c1`, and the HK leaves use
the items `hI`. -/
theorem chkTopX_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (hI : HKItems H) (c : XCert)
    (h : chkTopX (pairOf c1.T c2.T L a order) c = true) : False :=
  chkX_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hI
    (fun st w hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi1)
    (fun st cov i0 hG ht => sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    c 0 (initState (pairOf c1.T c2.T L a order))
    (good_init (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) h

#print axioms chkTopX_sound_pi2

end Erdos64.Planar.HK.S3.Tree
