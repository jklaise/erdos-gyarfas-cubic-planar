/-
Erdős Problem 64 for cubic planar graphs: tree certificates with T4 leaves (Track S3T, round 9).

`TCert` is a certificate with a T4 leaf. A `node` and its children are as in `Cert`. A `leaf` holds an
old `Cert`, which `chk` checks unchanged. A `t4` leaf holds a T4 witness, which `t4Check` checks on the
state. The soundness theorem takes the T4 refutation `hT4` for the realization as a hypothesis. For two
clusters, `chkTop4_sound_pi` supplies `hT4` from `t4_sound` and the maximality hypothesis `c1 ∈ PiF`.
The old `Cert` and its theorems are not changed, so the modules that use them are not rebuilt.
-/
module

public import Erdos64.Planar.HK.S3.TreeT4Build

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A certificate with T4 leaves. -/
inductive TCert where
  | node (ch : List TCert) : TCert
  | leaf (c : Cert) : TCert
  | t4 (w : T4Witness) : TCert

mutual
/-- The tree check with T4 leaves. An old subtree is checked by `chk`, and a T4 leaf by `t4Check`. -/
def chk4 (P : Pair) (depth : ℕ) (st : State) : TCert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKids4 P depth st sv (cands P st sv.1 depth) ch
  | .leaf c => chk P depth st c
  | .t4 w => t4Check P st w

/-- The children of a node: one per candidate label, in order. -/
def chkKids4 (P : Pair) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List TCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chk4 P (depth + 1) ((sv, ℓ) :: st) c && chkKids4 P depth st sv ls cs
  | _, _ => false
end

mutual
/-- Soundness of the tree check with T4 leaves, given the T4 refutation `hT4` for the realization. -/
theorem chk4_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False) :
    ∀ (c : TCert) (d : ℕ) (st : State), Good Rl st → chk4 P d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chk4] at h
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
      exact kids4_sound Rl hT4 d st (s, v) (cands P st s d) ch hkids ℓ hℓ hgood
  | .leaf c, d, st, hG, h => chk_sound Rl c d st hG (by simpa [chk4] using h)
  | .t4 w, _, st, hG, h => hT4 st w hG (by simpa [chk4] using h)

/-- The children of a node with T4 leaves: each child at a candidate label passes. -/
theorem kids4_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List TCert),
      chkKids4 P d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKids4] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chk4_sound Rl hT4 c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kids4_sound Rl hT4 d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKids4] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKids4] at h
end

/-- The check of a whole tree with T4 leaves, for the placement of `P`. -/
def chkTop4 (P : Pair) (c : TCert) : Bool :=
  chk4 P 0 (initState P) c

/-- The main theorem with T4 leaves: a passing tree on a realization gives `False`, provided the
T4 refutation `hT4` holds for that realization. -/
theorem chkTop4_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (c : TCert) (h : chkTop4 P c = true) : False :=
  chk4_sound Rl hT4 c 0 (initState P) (good_init Rl) h

/-- The main theorem for two clusters. A tree with T4 leaves that passes `chkTop4` for the placement of
`c1` and `c2` gives `False`, when `c1` is maximal. -/
theorem chkTop4_sound_pi {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi : c1 ∈ PiF H f) (c : TCert) (h : chkTop4 (pairOf c1.T c2.T L a order) c = true) : False :=
  chkTop4_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)
    (fun st w hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi) c h

end Erdos64.Planar.HK.S3.Tree
