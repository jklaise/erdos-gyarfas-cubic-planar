/-
Erdős Problem 64 for cubic planar graphs: the T1 leaf under shortening, complete (Track TDX, Tier A).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortT1

/-!
# The T1 leaf under shortening

`tdx_t1_short_sound`: a T1 check (`t1Check`, `TreeT1.lean`) that passes on the shortened pair and the shortened
state refutes the real state.

Every edge witness of the shortened cycle transfers to a real edge witness (`tdx_edgeOK_transfer`): on face `0`
by `tdx_edgeOK_zero_transfer` (`TdxShortT1.lean`), on a cluster face with the same witness
(`tdx_edgeOK_cluster_transfer`). The real labels are the decided preimages of the shortened labels
(`tdx_preLab`), which are unique (`shortLab_inj_D`). So the real labels form a cycle of `G` of the same length,
and the argument of `t1_sound` (`tdx_t1_core`, a copy of its second half) gives `False`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {used : ℕ → Bool}

/-- A label read on a cluster face is a label of the state. -/
theorem tdx_entry_mem {st : State} {s : ℕ} (hs : s ≠ 0) {F : List ℕ} {q x : ℕ}
    (h : (labFace st (s, F))[q]? = some (some x)) : x ∈ st.map Prod.snd := by
  simp only [labFace, List.getElem?_map] at h
  cases hv : F[q]? with
  | none => simp [hv] at h
  | some v =>
    rw [hv] at h
    have hlab : labOfVert st s v = some x := by simpa using h
    unfold labOfVert at hlab
    rw [if_neg hs] at hlab
    obtain ⟨e, he, hx⟩ := Shorten.lkp_mem st hlab
    exact List.mem_map.2 ⟨e, he, hx⟩

/-- **Cluster-face edge transfer for T1.** An edge witness on a cluster face of the shortened pair is an edge
witness, at the same position, of the real pair, for the decided real labels. -/
theorem tdx_edgeOK_cluster_transfer (P : Pair) (st : State) {x' y' n k : ℕ}
    (h : edgeOK (shortPair used P) (shortState used P.L st) x' y' (n + 1, k) = true) :
    ∃ x y, shortLab used P.L x = x' ∧ shortLab used P.L y = y' ∧ x ∈ st.map Prod.snd ∧
      y ∈ st.map Prod.snd ∧ edgeOK P st x y (n + 1, k) = true := by
  cases hfc : (faceList P)[n + 1]? with
  | none =>
    simp [edgeOK, faceList_short_succ, hfc] at h
  | some fc =>
    obtain ⟨s, F⟩ := fc
    have hs : s ≠ 0 := faceList_side_ne0 hfc
    have hl : ∀ q : ℕ, (labFace (shortState used P.L st) (s, F))[q]? =
        ((labFace st (s, F))[q]?).map (Option.map (shortLab used P.L)) := by
      intro q
      rw [labFace_shortState P.L st hs F, List.getElem?_map]
    simp only [edgeOK, faceList_short_succ, hfc, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq] at h
    obtain ⟨⟨hk, hor⟩, -⟩ := h
    rw [hl, hl] at hor
    cases hA : (labFace st (s, F))[k]? with
    | none => simp [hA] at hor
    | some oa =>
      cases oa with
      | none => simp [hA] at hor
      | some a =>
        cases hB : (labFace st (s, F))[(k + 1) % F.length]? with
        | none => simp [hA, hB] at hor
        | some ob =>
          cases ob with
          | none => simp [hA, hB] at hor
          | some b =>
            simp [hA, hB] at hor
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine ⟨a, b, h1, h2, tdx_entry_mem hs hA, tdx_entry_mem hs hB, ?_⟩
              simp [edgeOK, hfc, hA, hB, hk, hs]
            · refine ⟨b, a, h2, h1, tdx_entry_mem hs hB, tdx_entry_mem hs hA, ?_⟩
              simp [edgeOK, hfc, hA, hB, hk, hs]

/-- **Edge transfer for T1**, on any face. -/
theorem tdx_edgeOK_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {x' y' : ℕ} {w : ℕ × ℕ}
    (h : edgeOK (shortPair used P) (shortState used P.L st) x' y' w = true) :
    ∃ x y w0, shortLab used P.L x = x' ∧ shortLab used P.L y = y' ∧ x ∈ st.map Prod.snd ∧
      y ∈ st.map Prod.snd ∧ edgeOK P st x y w0 = true := by
  obtain ⟨i, k⟩ := w
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨x, y, k0, hx, hy, hxm, hym, he⟩ := tdx_edgeOK_zero_transfer P st h0 hL hD h
    exact ⟨x, y, (0, k0), hx, hy, hxm, hym, he⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    obtain ⟨x, y, hx, hy, hxm, hym, he⟩ := tdx_edgeOK_cluster_transfer P st h
    exact ⟨x, y, (n + 1, k), hx, hy, hxm, hym, he⟩

/-- The decided preimage of a shortened label: the first label of the state with that shortened label. -/
def tdx_preLab (used : ℕ → Bool) (L : ℕ) (st : State) (x' : ℕ) : ℕ :=
  ((st.map Prod.snd).find? (fun x => shortLab used L x == x')).getD 0

theorem tdx_preLab_spec {L : ℕ} {st : State} {x' x : ℕ} (hx : x ∈ st.map Prod.snd)
    (hxs : shortLab used L x = x') :
    tdx_preLab used L st x' ∈ st.map Prod.snd ∧ shortLab used L (tdx_preLab used L st x') = x' := by
  unfold tdx_preLab
  have hsome : ((st.map Prod.snd).find? (fun x => shortLab used L x == x')).isSome :=
    List.find?_isSome.2 ⟨x, hx, by simpa using hxs⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  rw [hy, Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some hy, by simpa using List.find?_some hy⟩

theorem tdx_preLab_eq {L : ℕ} {st : State} (hD : ∀ e ∈ st, e.2 < L → used e.2 = true) {x : ℕ}
    (hx : x ∈ st.map Prod.snd) : tdx_preLab used L st (shortLab used L x) = x := by
  obtain ⟨hm, hs⟩ := tdx_preLab_spec (used := used) hx rfl
  exact shortLab_inj_D (tdx_used_of_mem hD hm) (tdx_used_of_mem hD hx) hs

theorem tdx_getD_map (l : List ℕ) (g : ℕ → ℕ) {q : ℕ} (hq : q < l.length) :
    (l.map g).getD q 0 = g (l.getD q 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]

/-- The second half of `t1_sound` (`TreeT1.lean`): a list of distinct labels whose consecutive entries are
adjacent decided vertices, of a length in `U7`, gives `False`. -/
theorem tdx_t1_core {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) (cyc : List ℕ)
    (hU' : cyc.length = 4 ∨ cyc.length = 8 ∨ cyc.length = 16 ∨ cyc.length = 32 ∨
      cyc.length = 64 ∨ cyc.length = 128)
    (hnd : cyc.Nodup)
    (hE : ∀ q, q < cyc.length →
      G.Adj (Rl.R (cyc.getD q 0)) (Rl.R (cyc.getD ((q + 1) % cyc.length) 0)) ∧
      (cyc.getD q 0 < P.L ∨ cyc.getD q 0 ∈ st.map Prod.snd) ∧
      (cyc.getD ((q + 1) % cyc.length) 0 < P.L ∨
        cyc.getD ((q + 1) % cyc.length) 0 ∈ st.map Prod.snd)) : False := by
  have hdec : ∀ x ∈ cyc, x < P.L ∨ x ∈ st.map Prod.snd := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := List.mem_iff_getElem.1 hx
    have h1 := (hE q hq).2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at h1
    rw [← hqx]
    simpa using h1
  have hinj : ∀ a ∈ cyc, ∀ b ∈ cyc, Rl.R a = Rl.R b → a = b := fun a ha b hb hab =>
    hG.2.2 a b (hdec a ha) (hdec b hb) hab
  have hnodupR : (cyc.map Rl.R).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab => hinj a ha b hb hab) hnd
  have hcons : ∀ q (hq : q + 1 < (cyc.map Rl.R).length),
      G.Adj ((cyc.map Rl.R)[q]) ((cyc.map Rl.R)[q + 1]) := by
    intro q hq
    have hq' : q + 1 < cyc.length := by simpa using hq
    have h1 := (hE q (by omega)).1
    rw [Nat.mod_eq_of_lt hq'] at h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q < cyc.length by omega),
      List.getElem?_eq_getElem hq'] using h1
  have hpath : Erdos64.IsPath G.Adj (cyc.map Rl.R) := isPath_of_consec _ _ hcons
  have hn0 : 0 < cyc.length := by rcases hU' with h | h | h | h | h | h <;> omega
  have hh : cyc.head? = some (cyc.getD 0 0) := by
    rcases hcase : cyc with _ | ⟨a, t⟩
    · simp [hcase] at hn0
    · simp
  have hl : cyc.getLast? = some (cyc.getD (cyc.length - 1) 0) := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
    simp [show cyc.length - 1 < cyc.length by omega]
  have hclose : ∀ a b, (cyc.map Rl.R).head? = some a → (cyc.map Rl.R).getLast? = some b →
      G.Adj b a := by
    intro a b ha hb
    rw [List.head?_map, hh, Option.map_some, Option.some.injEq] at ha
    rw [List.getLast?_map, hl, Option.map_some, Option.some.injEq] at hb
    subst ha
    subst hb
    have h1 := (hE (cyc.length - 1) (by omega)).1
    have h0 : (cyc.length - 1 + 1) % cyc.length = 0 := by
      rw [Nat.sub_add_cancel hn0, Nat.mod_self]
    rw [h0] at h1
    exact h1
  have hcyc : Erdos64.IsCyc G.Adj (cyc.map Rl.R) :=
    ⟨by simp; omega, hnodupR, hpath, hclose⟩
  apply H.noU7 _ hcyc
  simp only [List.length_map]
  rcases hU' with h | h | h | h | h | h <;> rw [h] <;> decide

/-- **T1 under shortening.** A T1 check on the shortened pair and the shortened state refutes a good real state
whose decided f-labels are used. -/
theorem tdx_t1_short_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (h0 : used 0 = true) (hL : 0 < P.L) {st : State} (hG : Good Rl st)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) (w : T1Witness)
    (h : t1Check (shortPair used P) (shortState used P.L st) w = true) : False := by
  unfold t1Check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hU, hnd⟩, -⟩, hedges⟩ := h
  have hU' : w.cyc.length = 4 ∨ w.cyc.length = 8 ∨ w.cyc.length = 16 ∨ w.cyc.length = 32 ∨
      w.cyc.length = 64 ∨ w.cyc.length = 128 := by
    simpa using hU
  have hq : ∀ q, q < w.cyc.length →
      ∃ x y w0, shortLab used P.L x = w.cyc.getD q 0 ∧
        shortLab used P.L y = w.cyc.getD ((q + 1) % w.cyc.length) 0 ∧
        x ∈ st.map Prod.snd ∧ y ∈ st.map Prod.snd ∧ edgeOK P st x y w0 = true :=
    fun q hq => tdx_edgeOK_transfer P st h0 hL hD (hedges q hq)
  -- every label of the shortened cycle has a decided preimage
  have hpre : ∀ a ∈ w.cyc, tdx_preLab used P.L st a ∈ st.map Prod.snd ∧
      shortLab used P.L (tdx_preLab used P.L st a) = a := by
    intro a ha
    obtain ⟨q, hql, hqa⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨x, -, -, hx, -, hxm, -, -⟩ := hq q hql
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hql] at hx
    simp only [Option.getD_some] at hx
    rw [hqa] at hx
    exact tdx_preLab_spec hxm hx
  have hlen : (w.cyc.map (tdx_preLab used P.L st)).length = w.cyc.length := List.length_map _
  have hnd' : (w.cyc.map (tdx_preLab used P.L st)).Nodup := by
    apply List.Nodup.map_on _ hnd
    intro a ha b hb hab
    rw [← (hpre a ha).2, ← (hpre b hb).2, hab]
  have hE : ∀ q, q < (w.cyc.map (tdx_preLab used P.L st)).length →
      G.Adj (Rl.R ((w.cyc.map (tdx_preLab used P.L st)).getD q 0))
        (Rl.R ((w.cyc.map (tdx_preLab used P.L st)).getD
          ((q + 1) % (w.cyc.map (tdx_preLab used P.L st)).length) 0)) ∧
      ((w.cyc.map (tdx_preLab used P.L st)).getD q 0 < P.L ∨
        (w.cyc.map (tdx_preLab used P.L st)).getD q 0 ∈ st.map Prod.snd) ∧
      ((w.cyc.map (tdx_preLab used P.L st)).getD
          ((q + 1) % (w.cyc.map (tdx_preLab used P.L st)).length) 0 < P.L ∨
        (w.cyc.map (tdx_preLab used P.L st)).getD
          ((q + 1) % (w.cyc.map (tdx_preLab used P.L st)).length) 0 ∈ st.map Prod.snd) := by
    intro q hqc
    rw [hlen] at hqc ⊢
    have hq1 : (q + 1) % w.cyc.length < w.cyc.length := Nat.mod_lt _ (by omega)
    obtain ⟨x, y, w0, hx, hy, hxm, hym, he⟩ := hq q hqc
    have ex : (w.cyc.map (tdx_preLab used P.L st)).getD q 0 = x := by
      rw [tdx_getD_map w.cyc _ hqc, ← hx]
      exact tdx_preLab_eq hD hxm
    have ey : (w.cyc.map (tdx_preLab used P.L st)).getD ((q + 1) % w.cyc.length) 0 = y := by
      rw [tdx_getD_map w.cyc _ hq1, ← hy]
      exact tdx_preLab_eq hD hym
    rw [ex, ey]
    exact edgeOK_adj Rl hG he
  exact tdx_t1_core Rl hG (w.cyc.map (tdx_preLab used P.L st)) (by rw [hlen]; exact hU') hnd' hE

#print axioms tdx_t1_short_sound

end Erdos64.Planar.HK.S3.Tree.Shorten
