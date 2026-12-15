/-
Erdős Problem 64 for cubic planar graphs: soundness of the decision-tree checker (Track S3T).
-/
module

public import Erdos64.Planar.HK.S3.TreeCore
public import Erdos64.Planar.HK.S3.RefuteGeneric
public import Erdos64.Planar.HK.S3.CheckThree

/-!
# Soundness of the tree checker

A `Realization` links a pair `P` to a graph: the darts of the faces `Dr i`, the real vertices
`Vr s v` of the decisions, and the real vertex `R ℓ` of each label `ℓ`. The field `hface` says
that the face `i` has the real vertex `Vr s (cyc[p])` at position `p`. The field `hRF` says that
the fresh label `L + t` names the real vertex of the `t`-th decision.

`Good Rl st` says that the decided labels are realised and that distinct labels are distinct
vertices. The theorem `chk_sound` says that a tree check that passes on a good state gives `False`.
The leaves are refuted by `edge_not_three_faces`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A decided label is found in the state. -/
theorem lkp_mem (st : State) (key : ℕ × ℕ) (x : ℕ) (h : lkp st key = some x) :
    (key, x) ∈ st := by
  induction st with
  | nil => simp [lkp] at h
  | cons p st ih =>
    obtain ⟨k, y⟩ := p
    unfold lkp at h
    by_cases hk : k = key
    · rw [if_pos hk] at h
      cases h
      subst hk
      simp
    · rw [if_neg hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The fvert of a dart at the successor position, reduced modulo the face length. -/
theorem fvert_succ_mod (H : HK.HKData G) (D : G.Dart) {p : ℕ}
    (hp : p < H.ρ.faceLen (H.ρ.face D)) :
    H.ρ.fvert D ((p + 1) % H.ρ.faceLen (H.ρ.face D)) = H.ρ.fvert D (p + 1) := by
  rcases Nat.lt_or_ge (p + 1) (H.ρ.faceLen (H.ρ.face D)) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have h' : p + 1 = H.ρ.faceLen (H.ρ.face D) := by omega
    rw [h', Nat.mod_self, H.ρ.fvert_faceLen D]

/-- The realization of a pair in a graph: the data that link the certificate to the real faces. -/
structure Realization (H : HK.HKData G) (P : Pair) (f : H.ρ.Face) where
  /-- The dart of the face with index `i` of `faceList P`. -/
  Dr : ℕ → G.Dart
  /-- The real vertex of decision `(side, vertex)`; side `0` gives the position on `f`. -/
  Vr : ℕ → ℕ → V
  /-- The real vertex of a label. -/
  R : ℕ → V
  face0 : H.ρ.face (Dr 0) = f
  len0 : H.ρ.faceLen f = P.L
  hR0 : ∀ (j : ℕ), j < P.L → R j = Vr 0 j
  hV0inj : ∀ (j k : ℕ), j < P.L → k < P.L → j ≠ k → Vr 0 j ≠ Vr 0 k
  hRF : ∀ (t : ℕ), R (P.L + t) = Vr (P.order.getD t (0, 0)).1 (P.order.getD t (0, 0)).2
  hVinj : ∀ (s v w : ℕ), ((s = 1 ∧ v < P.n1 ∧ w < P.n1) ∨ (s = 2 ∧ v < P.n2 ∧ w < P.n2)) →
    v ≠ w → Vr s v ≠ Vr s w
  hface : ∀ (i s : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (s, cyc) →
    ∀ (p : ℕ) (hp : p < cyc.length), H.ρ.fvert (Dr i) p = Vr s (cyc.getD p 0)
  hlen : ∀ (i s : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (s, cyc) →
    H.ρ.faceLen (H.ρ.face (Dr i)) = cyc.length
  hside0 : ∀ (i : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (0, cyc) → cyc = List.range P.L
  hdistF : ∀ (j s : ℕ) (cyc : List ℕ), (faceList P)[j]? = some (s, cyc) → s ≠ 0 →
    H.ρ.face (Dr j) ≠ f
  hdistS : ∀ (i j s : ℕ) (ci cj : List ℕ), (faceList P)[i]? = some (s, ci) →
    (faceList P)[j]? = some (s, cj) → s ≠ 0 → i ≠ j → H.ρ.face (Dr i) ≠ H.ρ.face (Dr j)
  hnorm : ∀ (i s : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (s, cyc) → cyc.length ≤ 128
  hm1 : P.path1.length ≤ P.L
  hm2 : P.path2.length ≤ P.L
  hpath1 : ∀ (i : ℕ), i < P.path1.length → Vr 1 (P.path1.getD i 0) = R i
  hpath2 : ∀ (i : ℕ), i < P.path2.length → Vr 2 (P.path2.getD i 0) = R ((P.a + i) % P.L)
  hrange1 : ∀ v ∈ P.path1, v < P.n1
  hrange2 : ∀ v ∈ P.path2, v < P.n2

/-- A state is good: its labels are realised, and distinct labels are distinct vertices. -/
def Good {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) (st : State) :
    Prop :=
  (∀ sv ℓ, (sv, ℓ) ∈ st → Rl.Vr sv.1 sv.2 = Rl.R ℓ) ∧
  (∀ sv ℓ, (sv, ℓ) ∈ st → (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2)) ∧
  (∀ ℓ ℓ', (ℓ < P.L ∨ ℓ ∈ st.map Prod.snd) → (ℓ' < P.L ∨ ℓ' ∈ st.map Prod.snd) →
    Rl.R ℓ = Rl.R ℓ' → ℓ = ℓ')

/-- The label of a position of face `i` is realised by the real vertex at that position. -/
theorem labAt_real {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i : ℕ} {s : ℕ} {cyc : List ℕ}
    (hi : (faceList P)[i]? = some (s, cyc)) {p x : ℕ} (hp : p < cyc.length)
    (hx : (labFace st (s, cyc))[p]? = some (some x)) :
    H.ρ.fvert (Rl.Dr i) p = Rl.R x := by
  have hv : cyc.getD p 0 = cyc[p] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  have hlab : labOfVert st s (cyc.getD p 0) = some x := by
    have h1 : (labFace st (s, cyc))[p]? = some (labOfVert st s (cyc[p])) := by
      simp [labFace, List.getElem?_eq_getElem hp]
    rw [h1] at hx
    rw [hv]
    exact Option.some.inj hx
  rw [Rl.hface i s cyc hi p hp]
  by_cases hs : s = 0
  · subst hs
    unfold labOfVert at hlab
    rw [if_pos rfl] at hlab
    have hxv : x = cyc.getD p 0 := (Option.some.inj hlab).symm
    have hcyc := Rl.hside0 i cyc hi
    have hlt : cyc.getD p 0 < P.L := by
      subst hcyc
      simp only [List.length_range] at hp
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hp]
      exact hp
    rw [hxv, Rl.hR0 _ hlt]
  · unfold labOfVert at hlab
    rw [if_neg hs] at hlab
    have hmem := lkp_mem st (s, cyc.getD p 0) x hlab
    have hc := hG.1 _ _ hmem
    rw [hc]

/-- An edge read at positions `p` and `(p+1) mod n` of a face is an edge of the real face. -/
theorem edge_at_real {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i : ℕ} {s : ℕ} {cyc : List ℕ}
    (hi : (faceList P)[i]? = some (s, cyc)) {p x y : ℕ}
    (hx : (labFace st (s, cyc))[p]? = some (some x))
    (hy : (labFace st (s, cyc))[(p + 1) % cyc.length]? = some (some y)) :
    s(Rl.R x, Rl.R y) ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr i)) := by
  have hp : p < cyc.length := by
    by_contra hc
    have : (labFace st (s, cyc))[p]? = none := by
      apply List.getElem?_eq_none
      simp [labFace]
      omega
    rw [this] at hx
    simp at hx
  have hn : 0 < cyc.length := by omega
  have hq : (p + 1) % cyc.length < cyc.length := Nat.mod_lt _ hn
  have hL := Rl.hlen i s cyc hi
  have hfx := labAt_real Rl hG hi hp hx
  have hfy := labAt_real Rl hG hi hq hy
  have hp' : p < H.ρ.faceLen (H.ρ.face (Rl.Dr i)) := by rw [hL]; exact hp
  have hsucc := fvert_succ_mod H (Rl.Dr i) hp'
  rw [hL] at hsucc
  rw [H.ρ.mem_faceEdges_iff_exists]
  refine ⟨p, hp', ?_⟩
  rw [H.ρ.edge_fdart, ← hsucc, hfx, hfy]

/-- The two labels read by `edgeAtL` are decided labels at the two positions. -/
theorem edgeAtL_spec (l : List (Option ℕ)) (p x y : ℕ) (h : edgeAtL l p = some (x, y)) :
    l[p]? = some (some x) ∧ l[(p + 1) % l.length]? = some (some y) := by
  unfold edgeAtL at h
  split at h
  · rename_i x' y' h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h1, h2⟩
  · simp at h


/-- The two ranges give the condition of `hVinj`: the vertices `u` and `v` of side `s` are in
range. -/
theorem vinj_cond {s u v n1 n2 : ℕ} (hu : (s = 1 ∧ u < n1 ∨ s = 2 ∧ u < n2))
    (hv : (s = 1 ∧ v < n1 ∨ s = 2 ∧ v < n2)) :
    (s = 1 ∧ u < n1 ∧ v < n1) ∨ (s = 2 ∧ u < n2 ∧ v < n2) := by
  rcases hu with ⟨h1, hu⟩ | ⟨h1, hu⟩ <;> rcases hv with ⟨h2, hv⟩ | ⟨h2, hv⟩
  · exact Or.inl ⟨h1, hu, hv⟩
  · exact absurd (h1.symm.trans h2) (by norm_num)
  · exact absurd (h1.symm.trans h2) (by norm_num)
  · exact Or.inr ⟨h1, hu, hv⟩

/-- A label of `usedBy st s` is the label of a decided vertex of side `s`. -/
theorem mem_usedBy (st : State) (s j : ℕ) :
    j ∈ usedBy st s ↔ ∃ u, ((s, u), j) ∈ st := by
  unfold usedBy
  constructor
  · intro h
    obtain ⟨⟨⟨a, u⟩, l⟩, hmem, hl⟩ := List.mem_map.1 h
    simp only [List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨hmem, has⟩ := hmem
    simp only at has hl
    subst has
    subst hl
    exact ⟨u, hmem⟩
  · rintro ⟨u, hmem⟩
    exact List.mem_map.2 ⟨((s, u), j), List.mem_filter.2 ⟨hmem, by simp⟩, rfl⟩

/-- A label that is not in a list gives a true negated `contains`. -/
theorem contains_false_of_not_mem {l : List ℕ} {x : ℕ} (h : x ∉ l) :
    (!l.contains x) = true := by
  simpa using h

/-- Two faces named by `distinctChk` are different real faces. -/
theorem distinct_real {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {i j : ℕ} (h : distinctChk P i j = true) : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr j) := by
  unfold distinctChk at h
  split at h
  · rename_i si Fi sj Fj hi hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq] at h
    obtain ⟨hij, h⟩ := h
    intro heq
    rcases h with ((⟨hi0, hsj⟩ | ⟨hj0, hsi⟩) | ⟨hsi', hsame⟩) | hlen'
    · subst hi0
      exact Rl.hdistF j sj Fj hj hsj (heq.symm.trans Rl.face0)
    · subst hj0
      exact Rl.hdistF i si Fi hi hsi (heq.trans Rl.face0)
    · exact Rl.hdistS i j si Fi Fj hi (by rw [hsame]; exact hj) hsi' hij heq
    · exact hlen' ((Rl.hlen i si Fi hi).symm.trans
        ((congrArg H.ρ.faceLen heq).trans (Rl.hlen j sj Fj hj)))
  · simp at h

/-- A good state extended by a new decision, with a label that is new or identified. -/
theorem good_child {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) (sv : ℕ × ℕ) (ℓ : ℕ)
    (hr : sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2)
    (hc : Rl.Vr sv.1 sv.2 = Rl.R ℓ)
    (hi : ∀ ℓ', (ℓ' < P.L ∨ ℓ' ∈ st.map Prod.snd) → Rl.R ℓ' = Rl.R ℓ → ℓ' = ℓ) :
    Good Rl ((sv, ℓ) :: st) := by
  obtain ⟨hC, hRg, hI⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · intro sv' ℓ' hmem
    rcases List.mem_cons.1 hmem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hc
    · exact hC sv' ℓ' h
  · intro sv' ℓ' hmem
    rcases List.mem_cons.1 hmem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hr
    · exact hRg sv' ℓ' h
  · intro ℓ1 ℓ2 h1 h2 hR
    by_cases hn1 : ℓ1 < P.L ∨ ℓ1 ∈ st.map Prod.snd
    · by_cases hn2 : ℓ2 < P.L ∨ ℓ2 ∈ st.map Prod.snd
      · exact hI ℓ1 ℓ2 hn1 hn2 hR
      · have hℓ2 : ℓ2 = ℓ := by
          rcases h2 with h2 | h2
          · exact absurd (Or.inl h2) hn2
          · rcases List.mem_map.1 h2 with ⟨p, hp, hpv⟩
            rcases List.mem_cons.1 hp with hp' | hp'
            · subst hp'
              exact hpv.symm.trans rfl
            · exact absurd (Or.inr (List.mem_map.2 ⟨p, hp', hpv⟩)) hn2
        subst hℓ2
        exact hi ℓ1 hn1 hR
    · have hℓ1 : ℓ1 = ℓ := by
        rcases h1 with h1 | h1
        · exact absurd (Or.inl h1) hn1
        · rcases List.mem_map.1 h1 with ⟨p, hp, hpv⟩
          rcases List.mem_cons.1 hp with hp' | hp'
          · subst hp'
            exact hpv.symm.trans rfl
          · exact absurd (Or.inr (List.mem_map.2 ⟨p, hp', hpv⟩)) hn1
      subst hℓ1
      by_cases hn2 : ℓ2 < P.L ∨ ℓ2 ∈ st.map Prod.snd
      · exact (hi ℓ2 hn2 hR.symm).symm
      · have hℓ2 : ℓ2 = ℓ1 := by
          rcases h2 with h2 | h2
          · exact absurd (Or.inl h2) hn2
          · rcases List.mem_map.1 h2 with ⟨p, hp, hpv⟩
            rcases List.mem_cons.1 hp with hp' | hp'
            · subst hp'
              exact hpv.symm.trans rfl
            · exact absurd (Or.inr (List.mem_map.2 ⟨p, hp', hpv⟩)) hn2
        exact hℓ2.symm

/-- The exhaustiveness of the candidate labels: the real vertex of the next decision is the real
vertex of a candidate label, which is new or identified with a unique label. -/
theorem exhaust {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) (d : ℕ) {s v : ℕ} (hsv : P.order[d]? = some (s, v))
    (hs : s = 1 ∧ v < P.n1 ∨ s = 2 ∧ v < P.n2) (hnot : (s, v) ∉ st.map Prod.fst) :
    ∃ ℓ ∈ cands P st s d, Rl.R ℓ = Rl.Vr s v ∧
      (∀ ℓ', (ℓ' < P.L ∨ ℓ' ∈ st.map Prod.snd) → Rl.R ℓ' = Rl.R ℓ → ℓ' = ℓ) := by
  obtain ⟨hC, hRg, hI⟩ := hG
  have hR_fresh : Rl.R (P.L + d) = Rl.Vr s v := by
    rw [Rl.hRF d]
    simp [hsv]
  have same_side : ∀ u ℓ, ((s, u), ℓ) ∈ st → Rl.Vr s u = Rl.Vr s v → False := by
    intro u ℓ hmem hVu
    have hu := hRg (s, u) ℓ hmem
    by_cases huv : u = v
    · subst huv
      exact hnot (List.mem_map.2 ⟨((s, u), ℓ), hmem, rfl⟩)
    · exact Rl.hVinj s u v (vinj_cond (by simpa using hu) hs) huv hVu
  by_cases hA : ∃ j, j < P.L ∧ Rl.R j = Rl.Vr s v
  · obtain ⟨j, hj, hRj⟩ := hA
    refine ⟨j, ?_, hRj, ?_⟩
    · apply List.mem_append.2
      left
      apply List.mem_append.2
      left
      refine List.mem_filter.2 ⟨List.mem_range.2 hj, ?_⟩
      apply contains_false_of_not_mem
      intro hmem
      obtain ⟨u, hu⟩ := (mem_usedBy st s j).1 hmem
      have hVu : Rl.Vr s u = Rl.Vr s v := by
        rw [← hRj, hC _ _ hu]
      exact same_side u j hu hVu
    · intro ℓ' hℓ' hR'
      exact hI ℓ' j hℓ' (Or.inl hj) hR'
  by_cases hB : ∃ sv' ℓ', (sv', ℓ') ∈ st ∧ Rl.Vr sv'.1 sv'.2 = Rl.Vr s v
  · obtain ⟨⟨s', u⟩, ℓ', hmem, hVr⟩ := hB
    have hRℓ' : Rl.R ℓ' = Rl.Vr s v := (hC _ _ hmem).symm.trans hVr
    have hLℓ' : P.L ≤ ℓ' := by
      by_contra hlt
      exact hA ⟨ℓ', Nat.lt_of_not_le hlt, hRℓ'⟩
    have hs' : s' ≠ s := by
      intro hss
      subst hss
      exact same_side u ℓ' hmem hVr
    refine ⟨ℓ', ?_, hRℓ', ?_⟩
    · apply List.mem_append.2
      left
      apply List.mem_append.2
      right
      refine List.mem_filter.2 ⟨List.mem_map.2 ⟨((s', u), ℓ'), ?_, rfl⟩, ?_⟩
      · exact List.mem_filter.2 ⟨hmem, by simpa using hs'⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hLℓ', ?_⟩
        apply contains_false_of_not_mem
        intro hmem2
        obtain ⟨u2, hu2⟩ := (mem_usedBy st s ℓ').1 hmem2
        exact same_side u2 ℓ' hu2 (by rw [← hRℓ', hC _ _ hu2])
    · intro ℓ'' hℓ'' hR''
      exact hI ℓ'' ℓ' hℓ'' (Or.inr (List.mem_map.2 ⟨((s', u), ℓ'), hmem, rfl⟩)) hR''
  · refine ⟨P.L + d, ?_, hR_fresh, ?_⟩
    · apply List.mem_append.2
      right
      exact List.mem_singleton.2 rfl
    · intro ℓ'' hℓ'' hR''
      exfalso
      rcases hℓ'' with hlt | hmem
      · exact hA ⟨ℓ'', hlt, hR''.trans hR_fresh⟩
      · obtain ⟨p, hp, hpv⟩ := List.mem_map.1 hmem
        apply hB
        refine ⟨p.1, p.2, by simpa using hp, ?_⟩
        rw [hC p.1 p.2 (by simpa using hp), hpv]
        exact hR''.trans hR_fresh

/-- The two labels of an edge of a face are realised, as in `edge_at_real`, and the `edgeAt` data
gives them. -/
theorem edgeAt_spec (P : Pair) (st : State) (i p x y : ℕ) (h : edgeAt P st i p = some (x, y)) :
    ∃ s cyc, (faceList P)[i]? = some (s, cyc) ∧
      (labFace st (s, cyc))[p]? = some (some x) ∧
      (labFace st (s, cyc))[(p + 1) % cyc.length]? = some (some y) := by
  unfold edgeAt at h
  split at h
  · rename_i fc hF
    obtain ⟨s, cyc⟩ := fc
    obtain ⟨h1, h2⟩ := edgeAtL_spec _ p x y h
    refine ⟨s, cyc, hF, h1, ?_⟩
    simpa [labFace] using h2
  · simp at h

/-- An entry of a list at a valid index is a member of the list. -/
theorem getD_mem_list (l : List ℕ) {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  have h1 : l.getD i 0 = l[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [h1]
  exact List.getElem_mem hi

/-- The initial state is good. -/
theorem good_init {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) :
    Good Rl (initState P) := by
  have hlab : ∀ ℓ, (ℓ < P.L ∨ ℓ ∈ (initState P).map Prod.snd) → ℓ < P.L := by
    rintro ℓ (h | h)
    · exact h
    · obtain ⟨p, hp, hpv⟩ := List.mem_map.1 h
      unfold initState at hp
      have hm1 := Rl.hm1
      have hm2 := Rl.hm2
      rcases List.mem_append.1 hp with h' | h'
      · obtain ⟨i, hi, he⟩ := List.mem_map.1 h'
        have hi' := List.mem_range.1 hi
        rw [← hpv, ← he]
        simp only
        omega
      · obtain ⟨i, hi, he⟩ := List.mem_map.1 h'
        have hi' := List.mem_range.1 hi
        rw [← hpv, ← he]
        simp only
        exact Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro sv ℓ hmem
    unfold initState at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 h
      obtain ⟨hsv, hℓ⟩ := Prod.mk.inj he
      subst hsv
      subst hℓ
      exact Rl.hpath1 i (List.mem_range.1 hi)
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 h
      obtain ⟨hsv, hℓ⟩ := Prod.mk.inj he
      subst hsv
      subst hℓ
      exact Rl.hpath2 i (List.mem_range.1 hi)
  · intro sv ℓ hmem
    unfold initState at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 h
      obtain ⟨hsv, -⟩ := Prod.mk.inj he
      subst hsv
      left
      exact ⟨rfl, Rl.hrange1 _ (getD_mem_list P.path1 (List.mem_range.1 hi))⟩
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 h
      obtain ⟨hsv, -⟩ := Prod.mk.inj he
      subst hsv
      right
      exact ⟨rfl, Rl.hrange2 _ (getD_mem_list P.path2 (List.mem_range.1 hi))⟩
  · intro ℓ1 ℓ2 h1 h2 hR
    have a1 := hlab ℓ1 h1
    have a2 := hlab ℓ2 h2
    by_contra hne
    exact Rl.hV0inj ℓ1 ℓ2 a1 a2 hne (by rw [← Rl.hR0 ℓ1 a1, ← Rl.hR0 ℓ2 a2]; exact hR)

/-- The M2 leaf: an edge of three pairwise distinct faces gives `False`. -/
theorem m2_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i p j q k r : ℕ} (h : chkM2 P st i p j q k r = true) :
    False := by
  unfold chkM2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hij, hik⟩, hjk⟩, hm⟩ := h
  rcases hE1 : edgeAt P st i p with _ | ⟨x1, y1⟩
  · simp [hE1] at hm
  rcases hE2 : edgeAt P st j q with _ | ⟨x2, y2⟩
  · simp [hE1, hE2] at hm
  rcases hE3 : edgeAt P st k r with _ | ⟨x3, y3⟩
  · simp [hE1, hE2, hE3] at hm
  simp only [hE1, hE2, hE3, decide_eq_true_eq] at hm
  obtain ⟨d2, d3⟩ := hm
  obtain ⟨s1, c1, hi, hx1, hy1⟩ := edgeAt_spec P st i p x1 y1 hE1
  obtain ⟨s2, c2, hj, hx2, hy2⟩ := edgeAt_spec P st j q x2 y2 hE2
  obtain ⟨s3, c3, hk, hx3, hy3⟩ := edgeAt_spec P st k r x3 y3 hE3
  have ea := edge_at_real Rl hG hi hx1 hy1
  have eb := edge_at_real Rl hG hj hx2 hy2
  have ec := edge_at_real Rl hG hk hx3 hy3
  have e2 : s(Rl.R x2, Rl.R y2) = s(Rl.R x1, Rl.R y1) := by
    rcases d2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  have e3 : s(Rl.R x3, Rl.R y3) = s(Rl.R x1, Rl.R y1) := by
    rcases d3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  exact edge_not_three_faces H (distinct_real Rl hij) (distinct_real Rl hik)
    (distinct_real Rl hjk) ea (by rw [← e2]; exact eb) (by rw [← e3]; exact ec)

/-- A decided label of a face position is in the label set of `Good`. -/
theorem lab_mem {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} {i s : ℕ} {cyc : List ℕ} (hi : (faceList P)[i]? = some (s, cyc)) {p ℓ : ℕ}
    (hx : (labFace st (s, cyc))[p]? = some (some ℓ)) :
    ℓ < P.L ∨ ℓ ∈ st.map Prod.snd := by
  have hp : p < cyc.length := by
    by_contra hc
    have : (labFace st (s, cyc))[p]? = none := by
      apply List.getElem?_eq_none
      simp [labFace]
      omega
    rw [this] at hx
    simp at hx
  have hv : cyc.getD p 0 = cyc[p] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  have hlab : labOfVert st s (cyc.getD p 0) = some ℓ := by
    have h1 : (labFace st (s, cyc))[p]? = some (labOfVert st s (cyc[p])) := by
      simp [labFace, List.getElem?_eq_getElem hp]
    rw [h1] at hx
    rw [hv]
    exact Option.some.inj hx
  by_cases hs : s = 0
  · subst hs
    unfold labOfVert at hlab
    rw [if_pos rfl] at hlab
    have hcyc := Rl.hside0 i cyc hi
    have hlt : cyc.getD p 0 < P.L := by
      subst hcyc
      simp only [List.length_range] at hp
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hp]
      exact hp
    left
    have hℓ : ℓ = cyc.getD p 0 := (Option.some.inj hlab).symm
    omega
  · right
    unfold labOfVert at hlab
    rw [if_neg hs] at hlab
    exact List.mem_map.2 ⟨((s, cyc.getD p 0), ℓ), lkp_mem st _ ℓ hlab, rfl⟩

/-- Two positions `p`, `q` of a face whose vertices are the ends of an edge of the face are
cyclically consecutive. -/
theorem adj_pos_of_edge (H : HK.HKData G) (D : G.Dart) {p q : ℕ}
    (hp : p < H.ρ.faceLen (H.ρ.face D)) (hq : q < H.ρ.faceLen (H.ρ.face D))
    (he : s(H.ρ.fvert D p, H.ρ.fvert D q) ∈ H.ρ.faceEdges (H.ρ.face D)) :
    q = (p + 1) % H.ρ.faceLen (H.ρ.face D) ∨ p = (q + 1) % H.ρ.faceLen (H.ρ.face D) := by
  have hinj : ∀ i j : ℕ, i < H.ρ.faceLen (H.ρ.face D) → j < H.ρ.faceLen (H.ρ.face D) →
      H.ρ.fvert D i = H.ρ.fvert D j → i = j :=
    fun i j hi hj h => H.ρ.fvert_injOn D (H.faceCycle _) hi hj h
  obtain ⟨k, hk, hke⟩ := (H.ρ.mem_faceEdges_iff_exists D _).1 he
  rw [H.ρ.edge_fdart] at hke
  have hmod : ∀ m, m < H.ρ.faceLen (H.ρ.face D) →
      H.ρ.fvert D ((m + 1) % H.ρ.faceLen (H.ρ.face D)) = H.ρ.fvert D (m + 1) :=
    fun m hm => fvert_succ_mod H D hm
  have hnpos : 0 < H.ρ.faceLen (H.ρ.face D) := by omega
  rcases Sym2.eq_iff.1 hke with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hkp : k = p := hinj k p hk hp h1
    subst hkp
    have h3 : H.ρ.fvert D ((k + 1) % H.ρ.faceLen (H.ρ.face D)) = H.ρ.fvert D q := by
      rw [hmod k hk]
      exact h2
    have h4 := hinj _ q (Nat.mod_lt _ hnpos) hq h3
    exact Or.inl h4.symm
  · have hkq : k = q := hinj k q hk hq h1
    subst hkq
    have h3 : H.ρ.fvert D ((k + 1) % H.ρ.faceLen (H.ρ.face D)) = H.ρ.fvert D p := by
      rw [hmod k hk]
      exact h2
    have h4 := hinj _ p (Nat.mod_lt _ hnpos) hp h3
    exact Or.inr h4.symm

theorem posAdj_iff {n p q : ℕ} : posAdj n p q = true ↔ q = (p + 1) % n ∨ p = (q + 1) % n := by
  unfold posAdj
  simp [Bool.or_eq_true, decide_eq_true_eq]

theorem edgeHas_spec {P : Pair} {st : State} {x y i p : ℕ} (h : edgeHas P st x y i p = true) :
    ∃ a b, edgeAt P st i p = some (a, b) ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
  unfold edgeHas at h
  rcases hE : edgeAt P st i p with _ | ⟨a, b⟩
  · rw [hE] at h
    simp at h
  · rw [hE] at h
    refine ⟨a, b, rfl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h

/-- An edge of a face read at two positions: both labels are in `Good`, and the labels are
adjacent in `G`. -/
theorem nbr_facts {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i p a b x y : ℕ} (e : edgeAt P st i p = some (a, b))
    (o : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    (y < P.L ∨ y ∈ st.map Prod.snd) ∧ G.Adj (Rl.R x) (Rl.R y) := by
  obtain ⟨s, cyc, hi, hx, hy⟩ := edgeAt_spec P st i p a b e
  have la := lab_mem Rl hi hx
  have lb := lab_mem Rl hi hy
  have adj : G.Adj (Rl.R a) (Rl.R b) :=
    adj_of_mem_faceEdges H (edge_at_real Rl hG hi hx hy)
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨lb, adj⟩
  · exact ⟨la, adj.symm⟩

/-- The T3 leaf: four distinct decided neighbours of a label give `False`. -/
theorem t3_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 : ℕ}
    (h : chkT3 P st x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 = true) : False := by
  unfold chkT3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hnd, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, b1, e1, o1⟩ := edgeHas_spec h1
  obtain ⟨a2, b2, e2, o2⟩ := edgeHas_spec h2
  obtain ⟨a3, b3, e3, o3⟩ := edgeHas_spec h3
  obtain ⟨a4, b4, e4, o4⟩ := edgeHas_spec h4
  obtain ⟨n1, adj1⟩ := nbr_facts Rl hG e1 o1
  obtain ⟨n2, adj2⟩ := nbr_facts Rl hG e2 o2
  obtain ⟨n3, adj3⟩ := nbr_facts Rl hG e3 o3
  obtain ⟨n4, adj4⟩ := nbr_facts Rl hG e4 o4
  have hLab : ∀ z ∈ [y1, y2, y3, y4], z < P.L ∨ z ∈ st.map Prod.snd := by
    intro z hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact n3
    · exact n4
  have hRnd : [Rl.R y1, Rl.R y2, Rl.R y3, Rl.R y4].Nodup := by
    have := List.Nodup.map_on (f := Rl.R) (l := [y1, y2, y3, y4])
      (fun z hz z' hz' heq => hG.2.2 z z' (hLab z hz) (hLab z' hz') heq) hnd
    simpa using this
  have hadj : ∀ z ∈ [Rl.R y1, Rl.R y2, Rl.R y3, Rl.R y4], G.Adj (Rl.R x) z := by
    intro z hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact adj1
    · exact adj2
    · exact adj3
    · exact adj4
  exact four_nbrs_list_false H.cubic (Rl.R x) _ hRnd hadj (by simp)

theorem pos2_spec {st : State} {fc : ℕ × List ℕ} {p q x y : ℕ} (h : pos2 st fc p q = some (x, y)) :
    (labFace st fc)[p]? = some (some x) ∧ (labFace st fc)[q]? = some (some y) := by
  unfold pos2 at h
  split at h
  · rename_i x' y' h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h1, h2⟩
  · simp at h

theorem lt_of_labFace {st : State} {fc : ℕ × List ℕ} {p x : ℕ}
    (h : (labFace st fc)[p]? = some (some x)) : p < fc.2.length := by
  by_contra hc
  have : (labFace st fc)[p]? = none := by
    apply List.getElem?_eq_none
    simp [labFace]
    omega
  rw [this] at h
  simp at h

/-- The L13 leaf: two distinct faces with two common labels, not consecutive in one of them. -/
theorem l13_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i px py j qx qy : ℕ}
    (h : chkL13 P st i px py j qx qy = true) : False := by
  unfold chkL13 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hd, hm⟩ := h
  rcases hfi : faceEntry P i with _ | ⟨si, Fi⟩
  · rw [hfi] at hm
    simp at hm
  rcases hfj : faceEntry P j with _ | ⟨sj, Fj⟩
  · rw [hfi, hfj] at hm
    simp at hm
  rw [hfi, hfj] at hm
  dsimp only at hm
  rcases hpi : pos2 st (si, Fi) px py with _ | ⟨x, y⟩
  · rw [hpi] at hm
    simp at hm
  rcases hpj : pos2 st (sj, Fj) qx qy with _ | ⟨x', y'⟩
  · rw [hpi, hpj] at hm
    simp at hm
  rw [hpi, hpj] at hm
  dsimp only at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hm
  obtain ⟨⟨hxx, hyy, hxy⟩, hnot⟩ := hm
  subst hxx
  subst hyy
  have hfi' : (faceList P)[i]? = some (si, Fi) := hfi
  have hfj' : (faceList P)[j]? = some (sj, Fj) := hfj
  obtain ⟨hx1, hy1⟩ := pos2_spec hpi
  obtain ⟨hx2, hy2⟩ := pos2_spec hpj
  have hpx : px < Fi.length := lt_of_labFace hx1
  have hpy : py < Fi.length := lt_of_labFace hy1
  have hqx : qx < Fj.length := lt_of_labFace hx2
  have hqy : qy < Fj.length := lt_of_labFace hy2
  have hfx := labAt_real Rl hG hfi' hpx hx1
  have hfy := labAt_real Rl hG hfi' hpy hy1
  have hgx := labAt_real Rl hG hfj' hqx hx2
  have hgy := labAt_real Rl hG hfj' hqy hy2
  have hxL := lab_mem Rl hfi' hx1
  have hyL := lab_mem Rl hfi' hy1
  have hne : Rl.R x ≠ Rl.R y := fun he => hxy (hG.2.2 x y hxL hyL he)
  have hFG := distinct_real Rl hd
  have hnj : H.Normal (H.ρ.face (Rl.Dr j)) := by
    apply H.normal_of_faceLen_le
    rw [Rl.hlen j sj Fj hfj']
    exact Rl.hnorm j sj Fj hfj'
  have hxF : Rl.R x ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
    have := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr i) px
    rwa [hfx] at this
  have hyF : Rl.R y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
    have := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr i) py
    rwa [hfy] at this
  have hxG : Rl.R x ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr j)) := by
    have := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr j) qx
    rwa [hgx] at this
  have hyG : Rl.R y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr j)) := by
    have := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr j) qy
    rwa [hgy] at this
  obtain ⟨-, he1, he2⟩ := H.lemma13 _ _ hFG (Or.inr hnj) (Rl.R x) (Rl.R y) hne hxF hyF hxG hyG
  have hli := Rl.hlen i si Fi hfi'
  have hlj := Rl.hlen j sj Fj hfj'
  have hA : posAdj Fi.length px py = true := by
    apply posAdj_iff.2
    have := adj_pos_of_edge H (Rl.Dr i) (p := px) (q := py)
      (by rw [hli]; exact hpx) (by rw [hli]; exact hpy)
      (by rw [hfx, hfy]; exact he1)
    rw [hli] at this
    exact this
  have hB : posAdj Fj.length qx qy = true := by
    apply posAdj_iff.2
    have := adj_pos_of_edge H (Rl.Dr j) (p := qx) (q := qy)
      (by rw [hlj]; exact hqx) (by rw [hlj]; exact hqy)
      (by rw [hgx, hgy]; exact he2)
    rw [hlj] at this
    exact this
  simp [hA, hB] at hnot

/-- The index cases of a labelled face of a generic pair: face `0` is `f`, the faces of side `1`
have indices `1 … faces1.length`, and the others have side `2`. -/
theorem faceList_side (P : Pair) {i s : ℕ} {cyc : List ℕ}
    (h : (faceList P)[i]? = some (s, cyc)) :
    (i = 0 ∧ s = 0) ∨ (1 ≤ i ∧ i ≤ P.faces1.length ∧ s = 1) ∨ (P.faces1.length < i ∧ s = 2) := by
  cases i with
  | zero =>
    left
    simp only [faceList, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.1.symm⟩
  | succ j =>
    simp only [faceList, List.getElem?_cons_succ] at h
    rcases Nat.lt_or_ge j P.faces1.length with hj | hj
    · right
      left
      rw [List.getElem?_append_left (by simpa using hj)] at h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, by omega, h.1.symm⟩
    · right
      right
      rw [List.getElem?_append_right (by simpa using hj)] at h
      simp only [List.length_map, List.getElem?_map] at h
      rcases Nat.lt_or_ge (j - P.faces1.length) P.faces2.length with hk | hk
      · rw [List.getElem?_eq_getElem hk] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨by omega, h.1.symm⟩
      · rw [List.getElem?_eq_none (by simpa using hk)] at h
        simp at h

/-- The f-edge `{k, k+1}` is the edge of the dart `fdart (Dr 0) k`. -/
theorem f_edge_eq {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {k : ℕ} (hk : k < P.L) :
    (H.ρ.fdart (Rl.Dr 0) k).edge = s(Rl.R k, Rl.R ((k + 1) % P.L)) := by
  have hk' : k < H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) := by
    rw [Rl.face0, Rl.len0]
    exact hk
  have hsucc := fvert_succ_mod H (Rl.Dr 0) hk'
  rw [Rl.face0, Rl.len0] at hsucc
  have hl0 : (faceList P)[0]? = some (0, List.range P.L) := by
    simp [faceList]
  have hv : ∀ j, j < P.L → Rl.Vr 0 j = H.ρ.fvert (Rl.Dr 0) j := by
    intro j hj
    have := Rl.hface 0 0 (List.range P.L) hl0 j (by simpa using hj)
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
  have h1 : Rl.R k = H.ρ.fvert (Rl.Dr 0) k := by
    rw [Rl.hR0 k hk, hv k hk]
  have h2 : Rl.R ((k + 1) % P.L) = H.ρ.fvert (Rl.Dr 0) ((k + 1) % P.L) := by
    rw [Rl.hR0 _ (Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos P.L with h0 | h0
      · omega
      · exact h0)), hv _ (Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos P.L with h0 | h0
      · omega
      · exact h0))]
  rw [H.ρ.edge_fdart, ← hsucc, h1, h2]

/-- The premises of the maximality argument: each cluster-1 face equals a cluster-2 face, and some
cluster-2 face differs from every cluster-1 face. -/
def MaxPremises {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) : Prop :=
  (∀ (i s : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (s, cyc) → s = 1 →
    ∃ (j s' : ℕ) (cyc' : List ℕ), (faceList P)[j]? = some (s', cyc') ∧ s' = 2 ∧
      H.ρ.face (Rl.Dr i) = H.ρ.face (Rl.Dr j)) ∧
  (∃ (e s : ℕ) (cyc : List ℕ), (faceList P)[e]? = some (s, cyc) ∧ s = 2 ∧
    ∀ (i s' : ℕ) (cyc' : List ℕ), (faceList P)[i]? = some (s', cyc') → s' = 1 →
      H.ρ.face (Rl.Dr e) ≠ H.ρ.face (Rl.Dr i))

/-- A value of `fEdgeAt` is an f-label, and the edge at the two positions is that f-edge. -/
theorem fedge_spec {P : Pair} {st : State} {i p k : ℕ} (h : fEdgeAt P st i p = some k) :
    k < P.L ∧ ∃ x y, edgeAt P st i p = some (x, y) ∧
      ((x = k ∧ y = (k + 1) % P.L) ∨ (y = k ∧ x = (k + 1) % P.L)) := by
  unfold fEdgeAt at h
  rcases hE : edgeAt P st i p with _ | ⟨x, y⟩
  · rw [hE] at h
    simp at h
  · rw [hE] at h
    simp only at h
    split_ifs at h with h1 h2
    · injection h with hk
      subst hk
      exact ⟨h1.1, x, y, rfl, Or.inl ⟨rfl, h1.2⟩⟩
    · injection h with hk
      subst hk
      exact ⟨h2.1, x, y, rfl, Or.inr ⟨rfl, h2.2⟩⟩

/-- Two `fEdgeAt` values that agree in the match of `chkMaxRoot` give one f-label. -/
theorem fedge_pair_of (P : Pair) (st : State) (i p j q : ℕ)
    (h : (match fEdgeAt P st i p, fEdgeAt P st j q with
      | some k, some k' => decide (k = k')
      | _, _ => false) = true) :
    ∃ k, fEdgeAt P st i p = some k ∧ fEdgeAt P st j q = some k := by
  rcases h1 : fEdgeAt P st i p with _ | k1
  · rw [h1] at h
    simp at h
  rcases h2 : fEdgeAt P st j q with _ | k2
  · rw [h1, h2] at h
    simp at h
  rw [h1, h2] at h
  have hk : k1 = k2 := by simpa using h
  exact ⟨k1, rfl, by rw [hk]⟩

/-- The root maximality check gives the premises of `MaxPremises`. -/
theorem maxroot_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hG : Good Rl (initState P)) (ms : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ)
    (h : chkMaxRoot P (initState P) ms e = true) : MaxPremises Rl := by
  unfold chkMaxRoot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hcov, hall⟩, he2⟩, hdist⟩ := h
  have cover : ∀ i, 1 ≤ i → i ≤ P.faces1.length → ∃ t ∈ ms, t.1 = i := by
    intro i hi1 hi2
    have hmem : i ∈ (List.range P.faces1.length).map (· + 1) :=
      List.mem_map.2 ⟨i - 1, List.mem_range.2 (by omega), by show i - 1 + 1 = i; omega⟩
    rw [← hcov] at hmem
    obtain ⟨t, ht, htv⟩ := List.mem_map.1 hmem
    exact ⟨t, ht, htv⟩
  constructor
  · intro i s cyc hi hs1
    subst hs1
    have hr : 1 ≤ i ∧ i ≤ P.faces1.length := by
      rcases faceList_side P hi with ⟨-, h0⟩ | ⟨h1, h2, -⟩ | ⟨-, h2⟩
      · exact absurd h0 (by norm_num)
      · exact ⟨h1, h2⟩
      · exact absurd h2 (by norm_num)
    obtain ⟨t, ht, htv⟩ := cover i hr.1 hr.2
    subst htv
    obtain ⟨⟨hsi, hsj⟩, hk⟩ := hall t ht
    obtain ⟨k, hk1, hk2⟩ := fedge_pair_of P (initState P) t.1 t.2.2.1 t.2.1 t.2.2.2 hk
    obtain ⟨hkL, x, y, hE1, hxy1⟩ := fedge_spec hk1
    obtain ⟨hkL', x', y', hE2, hxy2⟩ := fedge_spec hk2
    have hsj' : ∃ s' c', (faceList P)[t.2.1]? = some (s', c') ∧ s' = 2 := by
      unfold faceEntry at hsj
      rcases hJ : (faceList P)[t.2.1]? with _ | ⟨s', c'⟩
      · rw [hJ] at hsj
        simp at hsj
      · rw [hJ] at hsj
        simp only [Option.map_some, Option.some.injEq] at hsj
        exact ⟨s', c', rfl, hsj⟩
    obtain ⟨s2, c2, hj2, hs2⟩ := hsj'
    rw [hs2] at hj2
    obtain ⟨s1, c1, hi1, hx1, hy1⟩ := edgeAt_spec P (initState P) t.1 t.2.2.1 x y hE1
    obtain ⟨s2', c2', hi2, hx2, hy2⟩ := edgeAt_spec P (initState P) t.2.1 t.2.2.2 x' y' hE2
    have hedge1 := edge_at_real Rl hG hi1 hx1 hy1
    have hedge2 := edge_at_real Rl hG hi2 hx2 hy2
    have hfe1 : (H.ρ.fdart (Rl.Dr 0) k).edge ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr t.1)) := by
      rw [f_edge_eq Rl hkL]
      rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hedge1
      · rw [Sym2.eq_swap]
        exact hedge1
    have hfe2 : (H.ρ.fdart (Rl.Dr 0) k).edge ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr t.2.1)) := by
      rw [f_edge_eq Rl hkL']
      rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hedge2
      · rw [Sym2.eq_swap]
        exact hedge2
    have hne1 : H.ρ.face (Rl.Dr t.1) ≠ H.ρ.face (H.ρ.fdart (Rl.Dr 0) k) := by
      rw [H.ρ.face_fdart, Rl.face0]
      exact Rl.hdistF t.1 1 cyc hi (by norm_num)
    have hne2 : H.ρ.face (Rl.Dr t.2.1) ≠ H.ρ.face (H.ρ.fdart (Rl.Dr 0) k) := by
      rw [H.ρ.face_fdart, Rl.face0]
      exact Rl.hdistF t.2.1 2 c2 hj2 (by norm_num)
    have hn1 := face_eq_nbr H (H.ρ.fdart (Rl.Dr 0) k) (Rl.Dr t.1) hne1 hfe1
    have hn2 := face_eq_nbr H (H.ρ.fdart (Rl.Dr 0) k) (Rl.Dr t.2.1) hne2 hfe2
    exact ⟨t.2.1, 2, c2, hj2, rfl, hn1.trans hn2.symm⟩
  · have he2' : (faceEntry P e).map Prod.fst = some 2 := he2
    unfold faceEntry at he2'
    rcases hE : (faceList P)[e]? with _ | ⟨se, ce⟩
    · rw [hE] at he2'
      simp at he2'
    · rw [hE] at he2'
      simp only [Option.map_some, Option.some.injEq] at he2'
      subst he2'
      refine ⟨e, 2, ce, hE, rfl, ?_⟩
      intro i s' cyc' hi' hs'
      subst hs'
      have hr : 1 ≤ i ∧ i ≤ P.faces1.length := by
        rcases faceList_side P hi' with ⟨-, h0⟩ | ⟨h1, h2, -⟩ | ⟨-, h2⟩
        · exact absurd h0 (by norm_num)
        · exact ⟨h1, h2⟩
        · exact absurd h2 (by norm_num)
      obtain ⟨t, ht, htv⟩ := cover i hr.1 hr.2
      rw [← htv]
      exact distinct_real Rl (hdist t ht)

/-- The side-2 faces of `faceList` have indices in `(faces1.length, faces1.length + faces2.length]`. -/
theorem faceList_side2 (P : Pair) {i s : ℕ} {cyc : List ℕ}
    (h : (faceList P)[i]? = some (s, cyc)) (hs : s = 2) :
    P.faces1.length < i ∧ i ≤ P.faces1.length + P.faces2.length := by
  cases i with
  | zero =>
    simp only [faceList, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, -⟩ := h
    omega
  | succ j =>
    simp only [faceList, List.getElem?_cons_succ] at h
    rcases Nat.lt_or_ge j P.faces1.length with hj | hj
    · rw [List.getElem?_append_left (by simpa using hj)] at h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, -⟩ := h
      omega
    · rw [List.getElem?_append_right (by simpa using hj)] at h
      simp only [List.length_map, List.getElem?_map] at h
      rcases Nat.lt_or_ge (j - P.faces1.length) P.faces2.length with hk | hk
      · exact ⟨by omega, by omega⟩
      · rw [List.getElem?_eq_none (by simpa using hk)] at h
        simp at h

/-- A cluster-1 entry and a cluster-2 entry that share one f-edge give equal faces. -/
theorem entry_face_eq {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hG : Good Rl (initState P)) {i j si sj : ℕ} {ci cj : List ℕ} {p q k : ℕ}
    (hi : (faceList P)[i]? = some (si, ci)) (hj : (faceList P)[j]? = some (sj, cj))
    (hsi : si ≠ 0) (hsj : sj ≠ 0)
    (hk1 : fEdgeAt P (initState P) i p = some k) (hk2 : fEdgeAt P (initState P) j q = some k) :
    H.ρ.face (Rl.Dr i) = H.ρ.face (Rl.Dr j) := by
  obtain ⟨hkL, x, y, hE1, hxy1⟩ := fedge_spec hk1
  obtain ⟨hkL', x', y', hE2, hxy2⟩ := fedge_spec hk2
  obtain ⟨s1, c1, hi1, hx1, hy1⟩ := edgeAt_spec P (initState P) i p x y hE1
  obtain ⟨s2, c2, hj2, hx2, hy2⟩ := edgeAt_spec P (initState P) j q x' y' hE2
  have hedge1 := edge_at_real Rl hG hi1 hx1 hy1
  have hedge2 := edge_at_real Rl hG hj2 hx2 hy2
  have hfe1 : (H.ρ.fdart (Rl.Dr 0) k).edge ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr i)) := by
    rw [f_edge_eq Rl hkL]
    rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedge1
    · rw [Sym2.eq_swap]
      exact hedge1
  have hfe2 : (H.ρ.fdart (Rl.Dr 0) k).edge ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr j)) := by
    rw [f_edge_eq Rl hkL']
    rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedge2
    · rw [Sym2.eq_swap]
      exact hedge2
  have hne_i : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (H.ρ.fdart (Rl.Dr 0) k) := by
    rw [H.ρ.face_fdart, Rl.face0]
    exact Rl.hdistF i si ci hi hsi
  have hne_j : H.ρ.face (Rl.Dr j) ≠ H.ρ.face (H.ρ.fdart (Rl.Dr 0) k) := by
    rw [H.ρ.face_fdart, Rl.face0]
    exact Rl.hdistF j sj cj hj hsj
  have hn1 := face_eq_nbr H (H.ρ.fdart (Rl.Dr 0) k) (Rl.Dr i) hne_i hfe1
  have hn2 := face_eq_nbr H (H.ρ.fdart (Rl.Dr 0) k) (Rl.Dr j) hne_j hfe2
  exact hn1.trans hn2.symm

/-- The premises of the root same check: each cluster-1 face equals a cluster-2 face, and each
cluster-2 face equals a cluster-1 face. -/
def SamePremises {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) : Prop :=
  (∀ (i s : ℕ) (cyc : List ℕ), (faceList P)[i]? = some (s, cyc) → s = 1 →
    ∃ (j s' : ℕ) (cyc' : List ℕ), (faceList P)[j]? = some (s', cyc') ∧ s' = 2 ∧
      H.ρ.face (Rl.Dr i) = H.ρ.face (Rl.Dr j)) ∧
  (∀ (j s : ℕ) (cyc : List ℕ), (faceList P)[j]? = some (s, cyc) → s = 2 →
    ∃ (i s' : ℕ) (cyc' : List ℕ), (faceList P)[i]? = some (s', cyc') ∧ s' = 1 ∧
      H.ρ.face (Rl.Dr j) = H.ρ.face (Rl.Dr i))

/-- The root same check gives the premises of `SamePremises`. -/
theorem sameroot_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hG : Good Rl (initState P)) (ms ms' : List (ℕ × ℕ × ℕ × ℕ))
    (h : chkSameRoot P (initState P) ms ms' = true) : SamePremises Rl := by
  unfold chkSameRoot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hcov, hall⟩, hcov'⟩, hall'⟩ := h
  have cover1 : ∀ i, 1 ≤ i → i ≤ P.faces1.length → ∃ t ∈ ms, t.1 = i := by
    intro i hi1 hi2
    have hmem : i ∈ (List.range P.faces1.length).map (· + 1) :=
      List.mem_map.2 ⟨i - 1, List.mem_range.2 (by omega), by show i - 1 + 1 = i; omega⟩
    rw [← hcov] at hmem
    obtain ⟨t, ht, htv⟩ := List.mem_map.1 hmem
    exact ⟨t, ht, htv⟩
  have cover2 : ∀ j, P.faces1.length < j → j ≤ P.faces1.length + P.faces2.length →
      ∃ t ∈ ms', t.1 = j := by
    intro j hj1 hj2
    have hmem : j ∈ (List.range P.faces2.length).map (· + P.faces1.length + 1) :=
      List.mem_map.2 ⟨j - P.faces1.length - 1, List.mem_range.2 (by omega),
        by show j - P.faces1.length - 1 + P.faces1.length + 1 = j; omega⟩
    rw [← hcov'] at hmem
    obtain ⟨t, ht, htv⟩ := List.mem_map.1 hmem
    exact ⟨t, ht, htv⟩
  constructor
  · intro i s cyc hi hs1
    subst hs1
    have hr : 1 ≤ i ∧ i ≤ P.faces1.length := by
      rcases faceList_side P hi with ⟨-, h0⟩ | ⟨h1, h2, -⟩ | ⟨-, h2⟩
      · exact absurd h0 (by norm_num)
      · exact ⟨h1, h2⟩
      · exact absurd h2 (by norm_num)
    obtain ⟨t, ht, htv⟩ := cover1 i hr.1 hr.2
    subst htv
    obtain ⟨⟨hsi, hsj⟩, hm⟩ := hall t ht
    obtain ⟨k, hk1, hk2⟩ := fedge_pair_of P (initState P) t.1 t.2.2.1 t.2.1 t.2.2.2
      (by unfold fMatch at hm; exact hm)
    have hsj' : ∃ s' c', (faceList P)[t.2.1]? = some (s', c') ∧ s' = 2 := by
      unfold faceEntry at hsj
      rcases hJ : (faceList P)[t.2.1]? with _ | ⟨s', c'⟩
      · rw [hJ] at hsj
        simp at hsj
      · rw [hJ] at hsj
        simp only [Option.map_some, Option.some.injEq] at hsj
        exact ⟨s', c', rfl, hsj⟩
    obtain ⟨s2, c2, hj2, hs2⟩ := hsj'
    rw [hs2] at hj2
    have hi' : (faceList P)[t.1]? = some (1, cyc) := hi
    exact ⟨t.2.1, 2, c2, hj2, rfl,
      entry_face_eq Rl hG hi' hj2 (by norm_num) (by norm_num) hk1 hk2⟩
  · intro j s cyc hj hs2
    subst hs2
    have hr := faceList_side2 P hj rfl
    obtain ⟨t, ht, htv⟩ := cover2 j hr.1 hr.2
    subst htv
    obtain ⟨⟨hsj, hsi⟩, hm⟩ := hall' t ht
    obtain ⟨k, hk1, hk2⟩ := fedge_pair_of P (initState P) t.1 t.2.2.1 t.2.1 t.2.2.2
      (by unfold fMatch at hm; exact hm)
    have hsi' : ∃ s' c', (faceList P)[t.2.1]? = some (s', c') ∧ s' = 1 := by
      unfold faceEntry at hsi
      rcases hI : (faceList P)[t.2.1]? with _ | ⟨s', c'⟩
      · rw [hI] at hsi
        simp at hsi
      · rw [hI] at hsi
        simp only [Option.map_some, Option.some.injEq] at hsi
        exact ⟨s', c', rfl, hsi⟩
    obtain ⟨s1, c1, hi1, hs1⟩ := hsi'
    rw [hs1] at hi1
    have hj' : (faceList P)[t.1]? = some (2, cyc) := hj
    exact ⟨t.2.1, 1, c1, hi1, rfl,
      entry_face_eq Rl hG hj' hi1 (by norm_num) (by norm_num) hk1 hk2⟩

mutual
/-- Soundness of the tree check: a passing tree on a good state gives `False`. -/
theorem chk_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) :
    ∀ (c : Cert) (d : ℕ) (st : State), Good Rl st → chk P d st c = true → False
  | .node ch, d, st, hG, h => by
    rw [chk] at h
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
      exact kids_sound Rl d st (s, v) (cands P st s d) ch hkids ℓ hℓ hgood
  | .m2 i p j q k r, d, st, hG, h =>
    m2_sound Rl hG (by simpa [chk, leafOK] using h)
  | .t3 x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4, d, st, hG, h =>
    t3_sound Rl hG (by simpa [chk, leafOK] using h)
  | .l13 i px py j qx qy, d, st, hG, h =>
    l13_sound Rl hG (by simpa [chk, leafOK] using h)

/-- The children of a node: each child that is a candidate label passes. -/
theorem kids_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List Cert),
      chkKids P d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKids] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chk_sound Rl c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kids_sound Rl d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKids] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKids] at h
end

/-- The main theorem: a certificate that passes `chkTop` for the placement of `P` in the graph gives
`False`. -/
theorem chkTop_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (c : Cert) (h : chkTop P c = true) : False :=
  chk_sound Rl c 0 (initState P) (good_init Rl) h

end Erdos64.Planar.HK.S3.Tree
