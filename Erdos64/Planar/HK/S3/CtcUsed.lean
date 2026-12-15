/-
Erdős Problem 64 for cubic planar graphs: the contact used set on the W path and its shortened length (Track CTC).
-/
module

public import Erdos64.Planar.HK.S3.CtcCov
public import Erdos64.Planar.HK.S3.TdxWUsedER

/-!
# The contact used set

`ctcUsedV vr n1 n2 L e r` is the block `usedER L e r` together with every position `j < L` whose vertex `vr 0 j` is a
cluster vertex `vr s v`. For a W realization `Rl` it is `ctcUsedV Rl.Vr P.n1 P.n2 P.L e r`; for `realOfW` the map
`Rl.Vr` is `vrOf H c1 c2` for every decision order, so the used set does not depend on the order.

* `ctc_ctcHypW`: the contact hypotheses `CtcHypW` of the shortening hold for it.
* `ctc_sig_lower`: `sig (usedER L e r) L ≤ sig (ctcUsedV …) L` (monotonicity).
* `ctc_sig_upper`: for a pair of types with contact faces `tf1`, `tf2` and the paths inside the block,
  `sig (ctcUsedV …) L ≤ sig (usedER L e r) L + 4 (|tf1| + |tf2|)` (each contact face meets `f` in a block
  `{k, k + 1}`, whose window adds at most `4`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The contact used set: the block `usedER L e r` and every position `j < L` with a cluster vertex. -/
noncomputable def ctcUsedV (vr : ℕ → ℕ → V) (n1 n2 L e r : ℕ) (j : ℕ) : Bool :=
  usedER L e r j || decide (j < L ∧ ∃ s v : ℕ, (s = 1 ∧ v < n1 ∨ s = 2 ∧ v < n2) ∧ vr s v = vr 0 j)

theorem ctcUsedV_of_ER {vr : ℕ → ℕ → V} {n1 n2 L e r j : ℕ} (h : usedER L e r j = true) :
    ctcUsedV vr n1 n2 L e r j = true := by
  simp [ctcUsedV, h]

theorem ctcUsedV_cases {vr : ℕ → ℕ → V} {n1 n2 L e r j : ℕ} (h : ctcUsedV vr n1 n2 L e r j = true) :
    usedER L e r j = true ∨ (j < L ∧ ∃ s v : ℕ, (s = 1 ∧ v < n1 ∨ s = 2 ∧ v < n2) ∧ vr s v = vr 0 j) := by
  unfold ctcUsedV at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

/-- The contact hypotheses for the contact used set. -/
theorem ctc_ctcHypW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : RealizationW H P f) {e r : ℕ}
    (hL : 0 < P.L) : CtcHypW Rl (ctcUsedV Rl.Vr P.n1 P.n2 P.L e r) where
  h0 := ctcUsedV_of_ER (usedER_le (Nat.zero_le e))
  hUL := ctcUsedV_of_ER (usedER_ge (Nat.sub_le P.L r))
  hL := hL
  ctc := fun s v j hv hR => by
    by_cases hj : j < P.L
    · unfold ctcUsedV
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨hj, s, v, hv, hR.trans (Rl.hR0 j hj)⟩
    · exact ctcUsedV_of_ER (usedER_ge (by omega))

/-- The lower bound: the block is a subset of the contact used set. -/
theorem ctc_sig_lower (vr : ℕ → ℕ → V) (n1 n2 L e r q : ℕ) :
    sig (usedER L e r) q ≤ sig (ctcUsedV vr n1 n2 L e r) q :=
  ctc_sig_mono (fun _ h => ctcUsedV_of_ER h) q

/-- Positions below `a` in the block keep their value. -/
theorem ctc_sig_id (vr : ℕ → ℕ → V) {n1 n2 L e r a : ℕ} (h : ∀ j, j < a → usedER L e r j = true) :
    sig (ctcUsedV vr n1 n2 L e r) a = a :=
  sig_id_of_used a (fun j hj => ctcUsedV_of_ER (h j hj))

/-- The last `r` positions are in the block. -/
theorem ctc_sig_wrap (vr : ℕ → ℕ → V) {n1 n2 L e r : ℕ} (hr : r ≤ L) :
    sig (ctcUsedV vr n1 n2 L e r) L = sig (ctcUsedV vr n1 n2 L e r) (L - r) + r := by
  have h := ctc_sig_tail (U := ctcUsedV vr n1 n2 L e r) (L - r) r
    (fun i hi => ctcUsedV_of_ER (usedER_ge (by omega)))
  rw [show L - r + r = L by omega] at h
  exact h

section W

variable {H : HK.HKData G} {f : H.ρ.Face}

/-- The blocks of the contact faces of side `s`: one start `kt < L` per face of `tf`. -/
theorem ctc_blocks {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)}
    (Rl : RealizationW H (pairOf T1 T2 L a order) f) (h4 : 4 ≤ L) (s : ℕ) (hs : s = 1 ∨ s = 2) :
    ∀ tf : List ℕ, ∃ ks : List ℕ, ks.length = tf.length ∧
      ∀ k ∈ tf, ∀ j, j < L → ∀ v, ctcOnFace (ctcTOf T1 T2 s) k v = true → Rl.Vr s v = Rl.R j →
        ∃ kt ∈ ks, kt < L ∧ (j = kt ∨ j = (kt + 1) % L)
  | [] => ⟨[], rfl, by simp⟩
  | k :: tf => by
    obtain ⟨ks, hlen, hks⟩ := ctc_blocks Rl h4 s hs tf
    rcases hF : (ctcTOf T1 T2 s).faces[k]? with _ | F
    · refine ⟨0 :: ks, by simp [hlen], ?_⟩
      intro k' hk' j hj v hv hvj
      rcases List.mem_cons.1 hk' with rfl | hk'
      · simp [ctcOnFace, hF] at hv
      · obtain ⟨kt, hkt, h⟩ := hks k' hk' j hj v hv hvj
        exact ⟨kt, List.mem_cons_of_mem _ hkt, h⟩
    · have hFi := ctc_faceList_side (L := L) (a := a) (order := order) hs hF
      have hs0 : s ≠ 0 := by omega
      have h4' : 4 ≤ (pairOf T1 T2 L a order).L := h4
      obtain ⟨kt, hktL, hblk⟩ := ctc_face_blockW Rl h4' hFi hs0
      refine ⟨kt :: ks, by simp [hlen], ?_⟩
      intro k' hk' j hj v hv hvj
      rcases List.mem_cons.1 hk' with rfl | hk'
      · have hvF : v ∈ F.map Fin.val := by simpa [ctcOnFace, hF] using hv
        exact ⟨kt, List.mem_cons_self, hktL, hblk j hj ⟨v, hvF, hvj⟩⟩
      · obtain ⟨kt', hkt', h⟩ := hks k' hk' j hj v hv hvj
        exact ⟨kt', List.mem_cons_of_mem _ hkt', h⟩

/-- A path vertex on `f` is at a position of the block. -/
theorem ctc_path_pos {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)}
    (Rl : RealizationW H (pairOf T1 T2 L a order) f) {e r : ℕ}
    (hpos1 : ∀ i, i < T1.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < T2.path.length → usedER L e r ((a + i) % L) = true) {s v j : ℕ}
    (hs : s = 1 ∨ s = 2) (hj : j < L) (hvj : Rl.Vr s v = Rl.R j)
    (hp : v ∈ (ctcTOf T1 T2 s).path.map Fin.val) : usedER L e r j = true := by
  have hRinj : ∀ p q, p < L → q < L → Rl.R p = Rl.R q → p = q := by
    intro p q hp hq hpq
    by_contra hne
    have h1 := Rl.hV0inj p q hp hq hne
    rw [← Rl.hR0 p hp, ← Rl.hR0 q hq] at h1
    exact h1 hpq
  rcases hs with rfl | rfl
  · have hp' : v ∈ T1.path.map Fin.val := by simpa [ctcTOf] using hp
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hp'
    have hi' : i < (pairOf T1 T2 L a order).path1.length := by simpa [pairOf] using hi
    have hr := Rl.hpath1 i hi'
    have hgi : (pairOf T1 T2 L a order).path1.getD i 0 = v := by
      show (T1.path.map Fin.val).getD i 0 = v
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simpa using hvi
    rw [hgi] at hr
    have hil : i < T1.path.length := by simpa using hi
    have hm : T1.path.length ≤ L := by
      have := Rl.hm1
      simpa [pairOf] using this
    have hji : j = i := hRinj j i hj (by omega) (hvj.symm.trans hr)
    rw [hji]
    exact hpos1 i hil
  · have hp' : v ∈ T2.path.map Fin.val := by simpa [ctcTOf] using hp
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hp'
    have hi' : i < (pairOf T1 T2 L a order).path2.length := by simpa [pairOf] using hi
    have hr := Rl.hpath2 i hi'
    have hgi : (pairOf T1 T2 L a order).path2.getD i 0 = v := by
      show (T2.path.map Fin.val).getD i 0 = v
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simpa using hvi
    rw [hgi] at hr
    have hil : i < T2.path.length := by simpa using hi
    have hmod : (a + i) % L < L := Nat.mod_lt _ (by omega)
    have hji : j = (a + i) % L := hRinj j _ hj hmod (hvj.symm.trans hr)
    rw [hji]
    exact hpos2 i hil

/-- **The upper bound on the shortened length.** -/
theorem ctc_sig_upper {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)}
    (Rl : RealizationW H (pairOf T1 T2 L a order) f) (h4 : 4 ≤ L) {tf1 tf2 : List ℕ}
    (hc1 : ctcCovT T1 tf1 = true) (hc2 : ctcCovT T2 tf2 = true) {e r : ℕ}
    (hpos1 : ∀ i, i < T1.path.length → usedER L e r i = true)
    (hpos2 : ∀ i, i < T2.path.length → usedER L e r ((a + i) % L) = true) :
    sig (ctcUsedV Rl.Vr T1.n T2.n L e r) L ≤ sig (usedER L e r) L + 4 * (tf1.length + tf2.length) := by
  obtain ⟨ks1, hl1, hks1⟩ := ctc_blocks Rl h4 1 (Or.inl rfl) tf1
  obtain ⟨ks2, hl2, hks2⟩ := ctc_blocks Rl h4 2 (Or.inr rfl) tf2
  have hR0 : ∀ j, j < L → Rl.R j = Rl.Vr 0 j := fun j hj => Rl.hR0 j hj
  -- every used position is in the block or in a contact block
  have claim1 : ∀ y, ctcUsedV Rl.Vr T1.n T2.n L e r y = true →
      usedER L e r y = true ∨ ∃ kt ∈ ks1 ++ ks2, kt < L ∧ (y = kt ∨ y = (kt + 1) % L) := by
    intro y hy
    rcases ctcUsedV_cases hy with hE | ⟨hyL, s, v, hsv, hvy⟩
    · exact Or.inl hE
    · have hvy' : Rl.Vr s v = Rl.R y := hvy.trans (hR0 y hyL).symm
      have hs12 : s = 1 ∨ s = 2 := by omega
      rcases ctc_vertex_casesW Rl h4 hc1 hc2 hsv hyL hvy' with hp | ⟨k, hk, hon⟩
      · exact Or.inl (ctc_path_pos Rl hpos1 hpos2 hs12 hyL hvy' hp)
      · right
        rcases hs12 with rfl | rfl
        · obtain ⟨kt, hkt, h⟩ := hks1 k (by simpa using hk) y hyL v hon hvy'
          exact ⟨kt, List.mem_append_left _ hkt, h⟩
        · obtain ⟨kt, hkt, h⟩ := hks2 k (by simpa using hk) y hyL v hon hvy'
          exact ⟨kt, List.mem_append_right _ hkt, h⟩
  have hE0 : usedER L e r 0 = true := usedER_le (Nat.zero_le e)
  have hwin : ∀ x, x < L → ctcNb (ctcUsedV Rl.Vr T1.n T2.n L e r) x = true →
      ctcNb (usedER L e r) x = true ∨ ∃ k ∈ ks1 ++ ks2, k ≤ x + 1 ∧ x ≤ k + 2 := by
    intro x hx hnb
    by_cases hx1 : x ≤ 1
    · left
      simp [ctcNb, hx1]
    · unfold ctcNb at hnb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnb
      have key : ∀ y, (y = x - 1 ∨ y = x ∨ y = x + 1) → ctcUsedV Rl.Vr T1.n T2.n L e r y = true →
          ctcNb (usedER L e r) x = true ∨ ∃ k ∈ ks1 ++ ks2, k ≤ x + 1 ∧ x ≤ k + 2 := by
        intro y hy hU
        rcases claim1 y hU with hE | ⟨kt, hkt, hktL, hyk⟩
        · left
          unfold ctcNb
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rcases hy with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr hE))
          · exact Or.inl (Or.inr hE)
          · exact Or.inr hE
        · rcases hyk with hyk | hyk
          · right
            exact ⟨kt, hkt, by omega, by omega⟩
          · rcases tdx_succ_mod hktL with ⟨e1, _⟩ | ⟨e1, _⟩
            · rw [e1] at hyk
              right
              exact ⟨kt, hkt, by omega, by omega⟩
            · rw [e1] at hyk
              exfalso
              omega
      rcases hnb with ((h1 | h1) | h1) | h1
      · exact absurd h1 hx1
      · exact key (x - 1) (Or.inl rfl) h1
      · exact key x (Or.inr (Or.inl rfl)) h1
      · exact key (x + 1) (Or.inr (Or.inr rfl)) h1
  have hb := ctc_sig_window (U := ctcUsedV Rl.Vr T1.n T2.n L e r) (E := usedER L e r) L (ks1 ++ ks2) hwin
  rw [List.length_append, hl1, hl2] at hb
  exact hb

end W

#print axioms ctc_ctcHypW
#print axioms ctc_sig_lower
#print axioms ctc_sig_wrap
#print axioms ctc_sig_upper

end Erdos64.Planar.HK.S3.Tree
