/-
Erdős Problem 64 for cubic planar graphs: the gap-walk leaf for R3 trees (agent RP27).
-/
module

public import Erdos64.Planar.HK.S4.R3ParSound

/-!
# R3 trees with the gap-walk leaf

A gap walk at a state of a pair is a list of labels `v₀, v₁, …, v_m`:

* `v₀` and `v_m` are f-labels (`< L`), not equal and not consecutive on `f`;
* the edge `t` (from `v_t` to `v_{t+1}`) is read on the face `i_t` of the pair (`edgeHas` at a given position);
* at each interior label `v_t`: the faces `i_{t-1}` and `i_t` are different (`parDist`), the face `i_t` is complete
  and does not have the label `v_{t-1}`, and the face `i_{t-1}` is complete and does not have the label `v_{t+1}`
  (`gwNoLab`);
* the face `0` (that is `f`) does not have the label `v₁`.

Soundness (`gw_sound`). Let `E` be the face across the edge `0` from the face `i₀` (`gw_other_face`). At the
interior label `v_t`, the real vertex is on the four faces `i_{t-1}`, `i_t`, `E` (across the edge `t-1`) and `E'`
(across the edge `t`). The faces `i_{t-1}`, `i_t` are different, and `E`, `E'` are different from both (by
construction, or by a label that the complete face does not have). A cubic vertex is on three faces, so `E = E'`
(`gw_third_face`). Thus `E` has the real vertices of `v₀` and `v_m`, and `E ≠ f` (it has the vertex of `v₁`). Lemma
1.3 for `f` and `E` makes `s(v₀, v_m)` an edge of `f`, so `v₀` and `v_m` are consecutive on `f` (`adj_pos_of_edge`),
which the check excludes.

`GwCert` is `RPCert` (R3P, `R3ParCert.lean`) with the leaf `gw` in place of `par`. `chkGw_sound`, `chkTopGw_sound_pi2`
and `r3_pairAt_of_runsGw` are copies of `chkRP_sound`, `chkTopRP_sound_pi2` and `r3_pairAt_of_runsP` (R3P,
`R3ParSound.lean`) for one run list.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.RP27

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Two graph facts -/

/-- An edge of a face lies on one other face. -/
theorem gw_other_face (H : HK.HKData G) {A : H.ρ.Face} {x y : V} (h : s(x, y) ∈ H.ρ.faceEdges A) :
    ∃ E : H.ρ.Face, E ≠ A ∧ s(x, y) ∈ H.ρ.faceEdges E := by
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ H.ρ.darts A, d.edge = s(x, y) := Finset.mem_image.1 h
  rw [RotationSystem.mem_darts] at hd
  refine ⟨H.ρ.face d.symm, ?_, ?_⟩
  · rw [← hd]
    exact (H.face_ne_face_symm d).symm
  · rw [← hde]
    exact H.ρ.edge_mem_faceEdges_symm d

/-- A vertex of a cubic graph is on three faces: if `A ≠ B`, and `E`, `E'` are faces at the vertex that are different
from `A` and from `B`, then `E = E'`. -/
theorem gw_third_face (H : HK.HKData G) {u : V} {A B E E' : H.ρ.Face}
    (hA : u ∈ H.ρ.faceVerts A) (hB : u ∈ H.ρ.faceVerts B) (hE : u ∈ H.ρ.faceVerts E)
    (hE' : u ∈ H.ρ.faceVerts E') (hAB : A ≠ B) (hEA : E ≠ A) (hEB : E ≠ B) (hE'A : E' ≠ A)
    (hE'B : E' ≠ B) : E = E' := by
  obtain ⟨d, -, rfl⟩ : ∃ d ∈ H.ρ.darts A, d.fst = u := Finset.mem_image.1 hA
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d hA with rfl | rfl | rfl <;>
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d hB with rfl | rfl | rfl <;>
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d hE with rfl | rfl | rfl <;>
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d hE' with rfl | rfl | rfl <;>
  first
  | rfl
  | exact absurd rfl hAB
  | exact absurd rfl hEA
  | exact absurd rfl hEB
  | exact absurd rfl hE'A
  | exact absurd rfl hE'B

/-! ### The Boolean check -/

/-- The face `j` of the pair is complete and does not have the label `z`. -/
def gwNoLab (P : Pair) (st : State) (j z : ℕ) : Bool :=
  match faceEntry P j with
  | some fj => (labFace st fj).all (fun o => o.isSome) && !((labFace st fj).contains (some z))
  | none => false

/-- The steps of a gap walk. The arguments are the first label `v₀`, the previous label `w`, the current label `u`, the
face `i` of the edge from `w` to `u`, and the steps `(v, j, p, k)`: the next label `v`, read with `u` on the face `j`
at the position `p`; `k` is the position for `parDist` of the faces `i` and `j`. -/
def gwGo (P : Pair) (st : State) (v0 : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, u, _, [] => decide (v0 < P.L ∧ u < P.L ∧ v0 ≠ u) && !posAdj P.L v0 u
  | w, u, i, (v, j, p, k) :: rest =>
    edgeHas P st u v j p && parDist P st i j k && gwNoLab P st j w && gwNoLab P st i v &&
      gwGo P st v0 u v j rest

/-- **The gap-walk leaf check**: the first edge `(v₀, v₁)` on the face `i₀` at the position `p₀`, the face `0` without
the label `v₁`, and the steps. -/
def gwChk (P : Pair) (st : State) (v0 v1 i0 p0 : ℕ) (rest : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  edgeHas P st v0 v1 i0 p0 && gwNoLab P st 0 v1 && gwGo P st v0 v0 v1 i0 rest

/-! ### Soundness of the leaf -/

section S

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

/-- An f-label is realised by the vertex of `f` at its position. -/
theorem gw_R_lt (Rl : Realization H P f) {p : ℕ} (hp : p < P.L) : Rl.R p = H.ρ.fvert (Rl.Dr 0) p := by
  have h0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  have hp' : p < (List.range P.L).length := by simpa using hp
  rw [Rl.hR0 p hp, Rl.hface 0 0 (List.range P.L) h0 p hp']
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hp]

/-- `gwNoLab`: the real vertex of a good label `z` is not on the face `j`. -/
theorem gw_noLab_real (Rl : Realization H P f) {st : State} (hG : Good Rl st) {j z : ℕ}
    (hz : z < P.L ∨ z ∈ st.map Prod.snd) (h : gwNoLab P st j z = true) :
    Rl.R z ∉ H.ρ.faceVerts (H.ρ.face (Rl.Dr j)) := by
  unfold gwNoLab at h
  rcases hfj : faceEntry P j with _ | ⟨sj, Fj⟩
  · rw [hfj] at h
    simp at h
  rw [hfj] at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hall, hnot⟩ := h
  have hfj' : (faceList P)[j]? = some (sj, Fj) := hfj
  intro hm
  obtain ⟨q, hq, hqz⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr j) (Rl.R z)).1 hm
  rw [Rl.hlen j sj Fj hfj'] at hq
  obtain ⟨y, hy⟩ := complete_getElem hall (fc := (sj, Fj)) hq
  have hfy := labAt_real Rl hG hfj' hq hy
  have hyL := lab_mem Rl hfj' hy
  have hzy : z = y := hG.2.2 z y hz hyL (hqz.symm.trans hfy)
  subst hzy
  have hc : (labFace st (sj, Fj)).contains (some z) = true :=
    List.contains_iff_mem.2 (List.mem_of_getElem? hy)
  rw [hc] at hnot
  exact absurd hnot (by decide)

/-- The end of a gap walk: two f-labels that are not equal and not consecutive on `f`, with both real vertices on a
face `E ≠ f`, contradict Lemma 1.3. -/
theorem gw_end (Rl : Realization H P f) {st : State} (hG : Good Rl st) {E : H.ρ.Face} (hEf : E ≠ f)
    {v0 u : ℕ} (hv0 : v0 < P.L) (hu : u < P.L) (hne : v0 ≠ u) (hpa : posAdj P.L v0 u = false)
    (h0E : Rl.R v0 ∈ H.ρ.faceVerts E) (huE : Rl.R u ∈ H.ρ.faceVerts E) : False := by
  have hL : H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) = P.L := by
    rw [Rl.face0]
    exact Rl.len0
  have hL128 : P.L ≤ 128 := by
    have h0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
    have := Rl.hnorm 0 0 (List.range P.L) h0
    simpa using this
  have hnf : H.Normal f := H.normal_of_faceLen_le (by rw [Rl.len0]; exact hL128)
  have h0f : Rl.R v0 ∈ H.ρ.faceVerts f := by
    have hm := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) v0
    rw [Rl.face0, ← gw_R_lt Rl hv0] at hm
    exact hm
  have huf : Rl.R u ∈ H.ρ.faceVerts f := by
    have hm := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) u
    rw [Rl.face0, ← gw_R_lt Rl hu] at hm
    exact hm
  have hRne : Rl.R v0 ≠ Rl.R u := fun h => hne (hG.2.2 v0 u (Or.inl hv0) (Or.inl hu) h)
  obtain ⟨-, he, -⟩ := H.lemma13 f E hEf.symm (Or.inl hnf) (Rl.R v0) (Rl.R u) hRne h0f huf h0E huE
  have he' : s(H.ρ.fvert (Rl.Dr 0) v0, H.ρ.fvert (Rl.Dr 0) u) ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr 0)) := by
    rw [Rl.face0, ← gw_R_lt Rl hv0, ← gw_R_lt Rl hu]
    exact he
  have hpos := adj_pos_of_edge H (Rl.Dr 0) (p := v0) (q := u) (by rw [hL]; exact hv0) (by rw [hL]; exact hu) he'
  rw [hL] at hpos
  have hpt : posAdj P.L v0 u = true := posAdj_iff.2 hpos
  rw [hpt] at hpa
  exact absurd hpa (by decide)

/-- The steps of a gap walk: the face `E` across the current edge stays the same, so the walk ends in `gw_end`. -/
theorem gw_go_sound (Rl : Realization H P f) {st : State} (hG : Good Rl st) {v0 : ℕ} {E : H.ρ.Face}
    (hEf : E ≠ f) (h0E : Rl.R v0 ∈ H.ρ.faceVerts E) :
    ∀ (rest : List (ℕ × ℕ × ℕ × ℕ)) (w u i : ℕ),
      s(Rl.R w, Rl.R u) ∈ H.ρ.faceEdges (H.ρ.face (Rl.Dr i)) → s(Rl.R w, Rl.R u) ∈ H.ρ.faceEdges E →
      E ≠ H.ρ.face (Rl.Dr i) → (w < P.L ∨ w ∈ st.map Prod.snd) → (u < P.L ∨ u ∈ st.map Prod.snd) →
      gwGo P st v0 w u i rest = true → False
  | [], w, u, i, _, hE, _, _, _, h => by
    simp only [gwGo, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hv0, huL, hne⟩, hpa⟩ := h
    exact gw_end Rl hG hEf hv0 huL hne hpa h0E (mem_faceVerts_of_mem_faceEdges H hE).2
  | (v, j, p, k) :: rest, w, u, i, hA, hE, hEA, hw, _, h => by
    simp only [gwGo, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨he, hpd⟩, hnj⟩, hni⟩, hrest⟩ := h
    obtain ⟨hB, hu, hv⟩ := edgeHas_real Rl hG he
    obtain ⟨E', hE'B, hE'⟩ := gw_other_face H hB
    have hAB := parDist_real Rl hG hpd
    have hwB := gw_noLab_real Rl hG hw hnj
    have hvA := gw_noLab_real Rl hG hv hni
    have huA := (mem_faceVerts_of_mem_faceEdges H hA).2
    have huB := (mem_faceVerts_of_mem_faceEdges H hB).1
    have huE := (mem_faceVerts_of_mem_faceEdges H hE).2
    have huE' := (mem_faceVerts_of_mem_faceEdges H hE').1
    have hwE := (mem_faceVerts_of_mem_faceEdges H hE).1
    have hvE' := (mem_faceVerts_of_mem_faceEdges H hE').2
    have hEB : E ≠ H.ρ.face (Rl.Dr j) := fun hh => hwB (by rw [← hh]; exact hwE)
    have hE'A : E' ≠ H.ρ.face (Rl.Dr i) := fun hh => hvA (by rw [← hh]; exact hvE')
    have hEE' : E = E' := gw_third_face H huA huB huE huE' hAB hEA hEB hE'A hE'B
    rw [← hEE'] at hE'
    exact gw_go_sound Rl hG hEf h0E rest u v j hB hE' hEB hu hv hrest

/-- **The gap-walk leaf**: a passing check gives `False`. -/
theorem gw_sound (Rl : Realization H P f) {st : State} (hG : Good Rl st) {v0 v1 i0 p0 : ℕ}
    {rest : List (ℕ × ℕ × ℕ × ℕ)} (h : gwChk P st v0 v1 i0 p0 rest = true) : False := by
  simp only [gwChk, Bool.and_eq_true] at h
  obtain ⟨⟨he, hn0⟩, hgo⟩ := h
  obtain ⟨hA, hv0, hv1⟩ := edgeHas_real Rl hG he
  obtain ⟨E, hEA, hE⟩ := gw_other_face H hA
  have h1f : Rl.R v1 ∉ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := gw_noLab_real Rl hG hv1 hn0
  rw [Rl.face0] at h1f
  have hEf : E ≠ f := by
    intro hh
    have hEm : Rl.R v1 ∈ H.ρ.faceVerts E := (mem_faceVerts_of_mem_faceEdges H hE).2
    rw [hh] at hEm
    exact h1f hEm
  exact gw_go_sound Rl hG hEf (mem_faceVerts_of_mem_faceEdges H hE).1 rest v0 v1 i0 hA hE hEA hv0 hv1 hgo

end S

/-! ### Trees with the gap-walk leaf -/

/-- R3 certificates with the gap-walk leaf: `RCert` subtrees, the two node kinds, and `gw`. -/
inductive GwCert where
  | r (c : RCert) : GwCert
  | node (ch : List GwCert) : GwCert
  | nodeR (i : ℕ) (ch : List GwCert) : GwCert
  | gw (v0 v1 i0 p0 : ℕ) (rest : List (ℕ × ℕ × ℕ × ℕ)) : GwCert

mutual
/-- The tree check of a `GwCert` (the nodes as in `chkR`). -/
def chkGw (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) : GwCert → Bool
  | .r c => chkR ac P nc depth st c
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsGw ac P nc depth st sv (ctcCandsN P st nc sv depth) ch
  | .nodeR i ch =>
    match P.order[depth]?, (faceList P)[i]? with
    | some sv, some F =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
        chkKidsGw ac P nc depth st sv (ctcCandsR P st sv.1 depth F) ch
    | _, _ => false
  | .gw v0 v1 i0 p0 rest => gwChk P st v0 v1 i0 p0 rest

/-- The children of a node: one per candidate label, in order. -/
def chkKidsGw (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List GwCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chkGw ac P nc (depth + 1) ((sv, ℓ) :: st) c && chkKidsGw ac P nc depth st sv ls cs
  | _, _ => false
end

/-- The check of a whole `GwCert` for the placement of `P`: the no-contact list and the tree. -/
def chkTopGw (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : GwCert) : Bool :=
  ctcNcOK P nc && chkGw ac P nc 0 (initState P) c

/-- One R3 run with a `GwCert` tree. -/
structure GwRun where
  o : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  nc : List ((ℕ × ℕ) × (ℕ × ℕ))
  tree : GwCert

/-- The check of one `GwRun` of the ordered key pair `(k1, k2)` at the face length `n`. -/
def gwRunChk (k1 k2 n : ℕ) (r : GwRun) : Bool :=
  chkTopGw true (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) n r.a r.order) r.nc r.tree

/-- The P-disjoint cover at the length `n` by one run list. -/
def gwCoverAt (k1 k2 n : ℕ) (runs : List GwRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range n).all fun a =>
      !(decide (tdxM k1 ≤ a) && decide (a + tdxM k2 ≤ n)) || runs.any (fun r => r.o == o && r.a == a)

theorem gwCoverAt_spec {k1 k2 n : ℕ} {runs : List GwRun} (h : gwCoverAt k1 k2 n runs = true) (o : ℕ)
    (ho : o < 4) (a : ℕ) (ha1 : tdxM k1 ≤ a) (ha2 : a + tdxM k2 ≤ n) (han : a < n) :
    ∃ r ∈ runs, r.o = o ∧ r.a = a := by
  unfold gwCoverAt at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 a (List.mem_range.2 han)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with (h2 | h2) | ⟨r, hr, hro, hra⟩
  · omega
  · omega
  · exact ⟨r, hr, hro, hra⟩

section R

variable {H : HK.HKData G} {P : Pair} {f : H.ρ.Face}

mutual
/-- Soundness of the `GwCert` check on a `Realization`. The `acc` leaves of the `RCert` subtrees are refuted by
`hAcc`. -/
theorem chkGw_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {ac : Bool}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → ac = true → False) :
    ∀ (c : GwCert) (d : ℕ) (st : State), Good Rl st → chkGw ac P nc d st c = true → False
  | .r c, d, st, hG, h => by
    have h' : chkR ac P nc d st c = true := by simpa [chkGw] using h
    exact chkR_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc c d st hG h'
  | .node ch, d, st, hG, h => by
    rw [chkGw] at h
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
      exact kidsGw_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st (s, v) _ ch hkids ℓ
        (ctc_candsN_mem Rl hnc hs hℓ hR) hgood
  | .nodeR i ch, d, st, hG, h => by
    rw [chkGw] at h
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
        exact kidsGw_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st (s, v) _ ch hkids ℓ hℓ' hgood
  | .gw v0 v1 i0 p0 rest, _, st, hG, h => by
    have h' : gwChk P st v0 v1 i0 p0 rest = true := by simpa [chkGw] using h
    exact gw_sound Rl hG h'

/-- The children of a node of a `GwCert`: each child at a candidate label passes. -/
theorem kidsGw_sound (Rl : Realization H P f) (hI : HKItems H)
    (hT4 : ∀ (st : State) (w : T4Witness), Good Rl st → t4Check P st w = true → False)
    (hSub : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk P st cov i0 = true → False)
    (hSub1 : ∀ (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), Good Rl st →
      subChk1 P st cov i0 = true → False)
    (h9 : ∀ g k : H.ρ.Face, H.ρ.faceLen g = 9 → H.ρ.faceLen k = 9 → g ≠ k → ¬ FaceAdjS H g k)
    {nc : List ((ℕ × ℕ) × (ℕ × ℕ))} (hnc : ctcNcOK P nc = true) {ac : Bool}
    (hAcc : ∀ st : State, Good Rl st → accChk P st = true → ac = true → False) :
    ∀ (d : ℕ) (st : State) (sv : ℕ × ℕ) (ls : List ℕ) (cs : List GwCert),
      chkKidsGw ac P nc d st sv ls cs = true → ∀ ℓ ∈ ls, Good Rl ((sv, ℓ) :: st) → False
  | _, _, _, [], [], _, ℓ, hℓ, _ => by simp at hℓ
  | d, st, sv, ℓ0 :: ls, c :: cs, h, ℓ, hℓ, hG => by
    rw [chkKidsGw] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    rcases List.mem_cons.1 hℓ with rfl | hℓ'
    · exact chkGw_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc c (d + 1) ((sv, ℓ) :: st) hG hc
    · exact kidsGw_sound Rl hI hT4 hSub hSub1 h9 hnc hAcc d st sv ls cs hrest ℓ hℓ' hG
  | _, _, _, [], _ :: _, h, _, _, _ => by simp [chkKidsGw] at h
  | _, _, _, _ :: _, [], h, _, _, _ => by simp [chkKidsGw] at h
end

end R

/-- **The two-cluster R3 form with the gap-walk leaf.** A tree that passes with `ac = true` shows that every common
vertex of the two clusters is on `f`. -/
theorem chkTopGw_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : GwCert)
    (h : chkTopGw true (pairOf c1.T c2.T L a order) nc c = true)
    (v : Fin c1.T.n) (w : Fin c2.T.n) (hvw : c1.φ v = c2.φ w) : c1.φ v ∈ H.ρ.faceVerts f := by
  by_contra hoff
  unfold chkTopGw at h
  rw [Bool.and_eq_true] at h
  have hV1 : (realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Vr 1 v.val = c1.φ v := by
    show vrOf H c1 c2 1 v.val = c1.φ v
    simp [vrOf, vtxOf_val]
  have hV2 : (realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Vr 2 w.val = c2.φ w := by
    show vrOf H c1 c2 2 w.val = c2.φ w
    simp [vrOf, vtxOf_val]
  have hRj : ∀ j, j < L → (realOf H c1 c2 L a order hL hd hm1 hm2 hL128).R j = H.ρ.fvert c1.d₀ j := by
    intro j hj
    show rOf H c1 c2 L order j = _
    simp [rOf, hj]
  refine chkGw_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) (hkItemsOf H)
    (fun st tw hG ht => t4_sound c1 c2 L a order hL hd hm1 hm2 hL128 hG ht hPi1)
    (fun st cov i0 hG ht => sub_leaf_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun st cov i0 hG ht => sub_leaf_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 hPi2 hG ht)
    (fun g k hg hk hgk => H.item23_five g k hg hk hgk) h.1 ?_ c 0
    (initState (pairOf c1.T c2.T L a order)) (good_init (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) h.2
  intro st hG hacc _
  obtain ⟨j, hj, hjv⟩ := acc_sound (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hacc
    (v := v.val) (w := w.val) v.isLt w.isLt (by rw [hV1, hV2, hvw])
  apply hoff
  have hj' : j < L := hj
  rw [← hV1, hjv, hRj j hj']
  have hm := H.ρ.fvert_mem_faceVerts_ex c1.d₀ j
  rwa [c1.face_d₀] at hm

/-- **R3 at one face length from `GwRun` runs.** The statement is `R3PairAt H n k1 k2` of `Top/MRowCompat.lean`
(unfolded). -/
theorem r3_pairAt_of_runsGw (H : HK.HKData G) (n k1 k2 : ℕ) (runs : List GwRun)
    (hok : runs.all (gwRunChk k1 k2 n) = true) (hcov : gwCoverAt k1 k2 n runs = true) (h2 : 1 ≤ tdxM k2)
    (h128 : n ≤ 128) :
    ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
      c2.T = tdxT2 k2 o → H.ρ.faceLen f = n → tdxM k1 ≤ a → a + tdxM k2 ≤ n →
      c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
      ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f := by
  intro f c1 c2 o a ho hc1 hc2 hL ha1 ha2 hd hPi1 hPi2 v w hvw
  have hm1 : c1.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c1
  have hm2 : c2.T.path.length ≤ n := by rw [← hL]; exact tdx_path_le c2
  obtain ⟨rr, hrr, hro, hra⟩ := gwCoverAt_spec hcov o ho a ha1 ha2 (by omega)
  have hck := List.all_eq_true.1 hok rr hrr
  unfold gwRunChk at hck
  rw [hro, hra] at hck
  exact chkTopGw_sound_pi2 c1 c2 n a rr.order hL hd hm1 hm2 h128 hPi1 hPi2 rr.nc rr.tree
    (by rw [hc1, hc2]; exact hck) v w hvw

end Erdos64.Planar.HK.S3.Tree.RP27

end

#print axioms Erdos64.Planar.HK.S3.Tree.RP27.gw_third_face
#print axioms Erdos64.Planar.HK.S3.Tree.RP27.gw_sound
#print axioms Erdos64.Planar.HK.S3.Tree.RP27.chkGw_sound
#print axioms Erdos64.Planar.HK.S3.Tree.RP27.r3_pairAt_of_runsGw
