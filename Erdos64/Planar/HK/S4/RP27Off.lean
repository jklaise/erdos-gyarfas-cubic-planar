/-
Erdős Problem 64 for cubic planar graphs: single-cluster no-contact certificates (agent RP27).
-/
module

public import Erdos64.Planar.HK.S4.R3Sound

/-!
# No contact of one cluster from a tree

A cluster `c` on the face `f` is realized as the pair `(c, c)` at the offset `0` (`realOf H c c L 0 order`): both
sides are the same cluster, and the decisions (`order`) are vertices of side 1 only. A tree `OffCert` has

* `node`, `nodeR`: the nodes of `RCert` (same candidate lists `ctcCandsN`, `ctcCandsR`);
* `r c`: an `RCert` refutation subtree (checked with `ac = false`, so it has no accepting leaf);
* `off`: every non-path vertex of side 1 is decided with a label `≥ L` (`offChk`).

`noContact_of_off`: if the tree passes, every vertex of `c` on `f` is a path vertex. Proof: suppose a non-path vertex
`v` of `c` is on `f`; the tree soundness (copy of `chkR_sound` with the `off` leaf) refutes every good state, because
at an `off` leaf the real label of `v` is `≥ L`, so the vertex is off `f`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The off check: every non-path vertex of side 1 is decided with a label `≥ L`. -/
def offChk (P : Pair) (st : State) : Bool :=
  (List.range P.n1).all fun v =>
    P.path1.contains v || (match lkp st (1, v) with
      | some ℓ => decide (P.L ≤ ℓ)
      | none => false)

/-- Single-cluster certificates. -/
inductive OffCert where
  | node (ch : List OffCert) : OffCert
  | nodeR (i : ℕ) (ch : List OffCert) : OffCert
  | r (c : RCert) : OffCert
  | off : OffCert

mutual
/-- The tree check of an `OffCert`. -/
def chkOff (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) : OffCert → Bool
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsOff P nc depth st sv (ctcCandsN P st nc sv depth) ch
  | .nodeR i ch =>
    match P.order[depth]?, (faceList P)[i]? with
    | some sv, some F =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
        chkKidsOff P nc depth st sv (ctcCandsR P st sv.1 depth F) ch
    | _, _ => false
  | .r c => chkR false P nc depth st c
  | .off => offChk P st

/-- The children of a node: one per candidate label, in order. -/
def chkKidsOff (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List OffCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chkOff P nc (depth + 1) ((sv, ℓ) :: st) c && chkKidsOff P nc depth st sv ls cs
  | _, _ => false
end

/-- The check of a whole `OffCert`: the no-contact list and the tree. -/
def chkTopOff (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : OffCert) : Bool :=
  ctcNcOK P nc && chkOff P nc 0 (initState P) c

section O

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- **The off leaf.** At a good state that passes `offChk`, every non-path vertex of side 1 has a state label
`≥ L`, realised by its real vertex. -/
theorem offChk_sound (Rl : Realization H P f) {st : State} (hG : Good Rl st) (h : offChk P st = true) :
    ∀ v, v < P.n1 → v ∉ P.path1 → ∃ ℓ, P.L ≤ ℓ ∧ Rl.Vr 1 v = Rl.R ℓ ∧ ℓ ∈ st.map Prod.snd := by
  intro v hv hnp
  unfold offChk at h
  rw [List.all_eq_true] at h
  have h1 := h v (List.mem_range.2 hv)
  have hc : P.path1.contains v = false := by
    rw [Bool.eq_false_iff]
    intro hc
    exact hnp (List.contains_iff_mem.1 hc)
  rw [hc, Bool.false_or] at h1
  rcases hl : lkp st (1, v) with _ | ℓ
  · rw [hl] at h1
    simp at h1
  · rw [hl] at h1
    have m := lkp_mem st (1, v) ℓ hl
    exact ⟨ℓ, of_decide_eq_true h1, hG.1 _ _ m, List.mem_map.2 ⟨_, m, rfl⟩⟩

mutual
/-- Soundness of the `OffCert` check: the `off` leaves are refuted by `hOff`. -/
theorem chkOff_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true)
    (hOff : ∀ st : State, Good Rl st → offChk P st = true → False) :
    ∀ (c : OffCert) (d : ℕ) (st : State), Good Rl st → chkOff P nc d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chkOff] at h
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
      exact kidsOff_sound Rl hI hT4 hSub hSub1 h9 hnc hOff d st (s, v) _ ch hkids ℓ
        (ctc_candsN_mem Rl hnc hs hℓ hR) hgood
  | .nodeR i ch, d, st, hG, h => by
    rw [chkOff] at h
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
        exact kidsOff_sound Rl hI hT4 hSub hSub1 h9 hnc hOff d st (s, v) _ ch hkids ℓ hℓ' hgood
  | .r c, d, st, hG, h => by
    have h' : chkR false P nc d st c = true := by simpa [chkOff] using h
    exact chkR_sound Rl hI hT4 hSub hSub1 h9 hnc (fun _ _ _ hac => absurd hac (by decide)) c d st hG h'
  | .off, _, st, hG, h => by
    have h' : offChk P st = true := by simpa [chkOff] using h
    exact hOff st hG h'

/-- The children of a node of an `OffCert`: each child at a candidate label passes. -/
theorem kidsOff_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true)
    (hOff : ∀ st : State, Good Rl st → offChk P st = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List OffCert),
      chkKidsOff P nc d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsOff] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkOff_sound Rl hI hT4 hSub hSub1 h9 hnc hOff c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsOff_sound Rl hI hT4 hSub hSub1 h9 hnc hOff d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsOff] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsOff] at h
end

end O

/-- **No contact of one cluster from a tree.** If the `OffCert` tree passes for the pair `(c, c)` at the offset `0`
on the face `f` of length `L`, then every vertex of `c` on `f` is a path vertex. -/
theorem noContact_of_off {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (L : ℕ) (order : List (ℕ × ℕ))
    (hL : H.ρ.faceLen f = L) (hm : c.T.path.length ≤ L) (hL128 : L ≤ 128) (hPi : c ∈ PiF H f)
    (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (cert : OffCert)
    (h : chkTopOff (pairOf c.T c.T L 0 order) nc cert = true) :
    ∀ v : Fin c.T.n, c.φ v ∈ H.ρ.faceVerts f → v ∈ c.T.path := by
  intro v hvf
  by_contra hnp
  have hd : c.d₀ = H.ρ.fdart c.d₀ 0 := (H.ρ.fdart_zero c.d₀).symm
  unfold chkTopOff at h
  rw [Bool.and_eq_true] at h
  set Rl := realOf H c c L 0 order hL hd hm hm hL128 with hRl
  have hV1 : ∀ x : Fin c.T.n, Rl.Vr 1 x.val = c.φ x := by
    intro x
    show vrOf H c c 1 x.val = c.φ x
    simp [vrOf, vtxOf_val]
  have hRj : ∀ j, j < L → Rl.R j = H.ρ.fvert c.d₀ j := by
    intro j hj
    show rOf H c c L order j = _
    simp [rOf, hj]
  refine chkOff_sound Rl (hkItemsOf H)
    (fun st tw hG ht => t4_sound c c L 0 order hL hd hm hm hL128 hG ht hPi)
    (fun st cov i0 hG ht => sub_leaf_c2 c c L 0 order hL hd hm hm hL128 hPi hPi hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c c L 0 order hL hd hm hm hL128 hPi hPi hG ht)
    (fun g k hg hk hgk => H.item23_five g k hg hk hgk) h.1 ?_ cert 0
    (initState (pairOf c.T c.T L 0 order)) (good_init Rl) h.2
  intro st hG hoff
  have hnp' : v.val ∉ (pairOf c.T c.T L 0 order).path1 := by
    intro hm'
    obtain ⟨x, hx, hxv⟩ := List.mem_map.1 hm'
    apply hnp
    have : x = v := Fin.ext hxv
    rw [← this]
    exact hx
  obtain ⟨ℓ, hℓ, hR, hd'⟩ := offChk_sound Rl hG hoff v.val v.isLt hnp'
  have hvf' : c.φ v ∈ H.ρ.faceVerts (H.ρ.face c.d₀) := by
    rw [c.face_d₀]
    exact hvf
  obtain ⟨j, hj, hjx⟩ := (H.ρ.mem_faceVerts_iff_exists c.d₀ (c.φ v)).1 hvf'
  have hjL : j < L := by
    rw [c.face_d₀, hL] at hj
    exact hj
  have hRR : Rl.R j = Rl.R ℓ := by rw [hRj j hjL, hjx, ← hV1 v, hR]
  have hjl := hG.2.2 j ℓ (Or.inl hjL) (Or.inr hd') hRR
  have hLℓ : (pairOf c.T c.T L 0 order).L = L := rfl
  rw [hLℓ] at hℓ
  omega

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.offChk_sound
#print axioms Erdos64.Planar.HK.S3.Tree.noContact_of_off
