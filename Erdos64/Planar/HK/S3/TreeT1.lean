/-
Erdős Problem 64 for cubic planar graphs: the T1 leaf (Track S3T, round 10).

A T1 witness is a cycle of labels `cyc` and, for each edge `(cyc[q], cyc[q+1])`, an edge witness: a face index
`i` and a position `k` such that the labels of face `i` at `k` and `k+1` (modulo the length) are the two labels,
in some order. On the face `f` (index `0`), both labels must be anchored, that is decided and below `L`.
The check `t1Check` reads only the state. Its soundness: the labels are realized by distinct vertices of `G`,
consecutive ones are adjacent, so the realized vertices form a cycle whose length is in `U7`. `HKData.noU7`
forbids that.
-/
module

public import Erdos64.Planar.HK.S3.TreeT4
public import Erdos64.Planar.HK.S3.TreeReal

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A T1 witness: the labels of a cycle, and one edge witness `(face index, position)` per edge. -/
structure T1Witness where
  cyc : List ℕ
  edges : List (ℕ × ℕ)

/-- A label `x` is anchored: it is below `K` and it is a label of the state. -/
def anchoredB (st : State) (K x : ℕ) : Bool :=
  decide (x < K) && st.any (fun e => e.2 == x)

/-- An edge witness `(i, k)` for the labels `x` and `y`: on face `i` of `faceList`, the labels at `k` and
`k + 1` (modulo the length) are `x` and `y` in some order. On face `0`, both labels are anchored. -/
def edgeOK (P : Pair) (st : State) (x y : ℕ) (w : ℕ × ℕ) : Bool :=
  match (faceList P)[w.1]? with
  | none => false
  | some (s, cyc) =>
    decide (w.2 < cyc.length) &&
      ((((labFace st (s, cyc))[w.2]? == some (some x)) &&
          ((labFace st (s, cyc))[(w.2 + 1) % cyc.length]? == some (some y))) ||
        (((labFace st (s, cyc))[w.2]? == some (some y)) &&
          ((labFace st (s, cyc))[(w.2 + 1) % cyc.length]? == some (some x)))) &&
      (s != 0 || (anchoredB st P.L x && anchoredB st P.L y))

/-- The T1 check on the state: the cycle has a length in `U7`, its labels are distinct, and each of its
edges has an edge witness. -/
def t1Check (P : Pair) (st : State) (w : T1Witness) : Bool :=
  decide (w.cyc.length ∈ [4, 8, 16, 32, 64, 128]) && decide w.cyc.Nodup &&
    (w.edges.length == w.cyc.length) &&
    (List.range w.cyc.length).all (fun q =>
      edgeOK P st (w.cyc.getD q 0) (w.cyc.getD ((q + 1) % w.cyc.length) 0) (w.edges.getD q (0, 0)))

/-- A list whose consecutive entries are related is a path. -/
theorem isPath_of_consec {α : Type*} (r : α → α → Prop) :
    ∀ (l : List α), (∀ (q : ℕ) (h : q + 1 < l.length), r (l[q]) (l[q + 1])) → Erdos64.IsPath r l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    refine ⟨h 0 (by simp), isPath_of_consec r (b :: l) (fun q hq => ?_)⟩
    have := h (q + 1) (by simpa using hq)
    simpa using this


/-- An anchored label is a label of the state. -/
theorem mem_of_anchoredB {st : State} {K x : ℕ} (h : anchoredB st K x = true) :
    x ∈ st.map Prod.snd := by
  unfold anchoredB at h
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨_, e, he, hx⟩ := h
  exact List.mem_map.2 ⟨e, he, hx⟩

/-- A label of a vertex of side `s ≠ 0` is a label of the state. -/
theorem mem_of_labOfVert {st : State} {s v x : ℕ} (hs : s ≠ 0) (h : labOfVert st s v = some x) :
    x ∈ st.map Prod.snd := by
  unfold labOfVert at h
  rw [if_neg hs] at h
  exact List.mem_map.2 ⟨_, lkp_mem' _ _ _ h, rfl⟩

/-- The label of a position of a face is a vertex label: `labFace` at `k` is `labOfVert` at some vertex. -/
theorem labOfVert_of_labFace {st : State} {s : ℕ} {cyc : List ℕ} {k x : ℕ}
    (h : (labFace st (s, cyc))[k]? = some (some x)) : ∃ v, labOfVert st s v = some x := by
  simp only [labFace, List.getElem?_map] at h
  obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.1 h
  exact ⟨v, hv⟩

/-- An edge witness gives an adjacency of the realized labels. Both labels are decided. -/
theorem edgeOK_adj {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {x y : ℕ} {w : ℕ × ℕ} (h : edgeOK P st x y w = true) :
    G.Adj (Rl.R x) (Rl.R y) ∧ (x < P.L ∨ x ∈ st.map Prod.snd) ∧ (y < P.L ∨ y ∈ st.map Prod.snd) := by
  unfold edgeOK at h
  split at h
  · simp at h
  · rename_i s cyc hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hk, hor⟩, hanch⟩ := h
    have hn : (w.2 + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    have hlen : H.ρ.faceLen (H.ρ.face (Rl.Dr w.1)) = cyc.length := Rl.hlen w.1 s cyc hi
    have key : ∀ {a b : ℕ}, (labFace st (s, cyc))[w.2]? = some (some a) →
        (labFace st (s, cyc))[(w.2 + 1) % cyc.length]? = some (some b) → G.Adj (Rl.R a) (Rl.R b) := by
      intro a b ha hb
      have h1 := labAt_real Rl hG hi hk ha
      have h2 := labAt_real Rl hG hi hn hb
      have hmod : H.ρ.fvert (Rl.Dr w.1) ((w.2 + 1) % cyc.length) = H.ρ.fvert (Rl.Dr w.1) (w.2 + 1) := by
        rw [fvert_mod_faceLen H (Rl.Dr w.1) (w.2 + 1), hlen]
      rw [← h1, ← h2, hmod]
      exact H.ρ.adj_fvert_succ (Rl.Dr w.1) w.2
    have decided : ∀ {p a : ℕ}, (labFace st (s, cyc))[p]? = some (some a) → (s = 0 → a < P.L) →
        a < P.L ∨ a ∈ st.map Prod.snd := by
      intro p a hp hs0
      by_cases hs : s = 0
      · exact Or.inl (hs0 hs)
      · obtain ⟨v, hv⟩ := labOfVert_of_labFace hp
        exact Or.inr (mem_of_labOfVert hs hv)
    have hanch' : s = 0 → ∀ a, anchoredB st P.L a = true → a < P.L := by
      intro _ a ha
      unfold anchoredB at ha
      simpa using (Bool.and_eq_true_iff.1 ha).1
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · -- the first label is at position k and the second at k + 1
      refine ⟨key ha hb, decided ha ?_, decided hb ?_⟩
      · intro hs0
        rcases hanch with hs | ⟨hax, _⟩
        · exact absurd hs0 hs
        · exact hanch' hs0 _ hax
      · intro hs0
        rcases hanch with hs | ⟨_, hby⟩
        · exact absurd hs0 hs
        · exact hanch' hs0 _ hby
    · -- the first label is at position k + 1 and the second at k
      refine ⟨(key ha hb).symm, decided hb ?_, decided ha ?_⟩
      · intro hs0
        rcases hanch with hs | ⟨hax, _⟩
        · exact absurd hs0 hs
        · exact hanch' hs0 _ hax
      · intro hs0
        rcases hanch with hs | ⟨_, hay⟩
        · exact absurd hs0 hs
        · exact hanch' hs0 _ hay

/-- Soundness of the T1 leaf: a passing check gives `False`, by `HKData.noU7`. -/
theorem t1_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) (w : T1Witness) (h : t1Check P st w = true) : False := by
  unfold t1Check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hU, hnd⟩, hlenE⟩, hedges⟩ := h
  have hU' : w.cyc.length = 4 ∨ w.cyc.length = 8 ∨ w.cyc.length = 16 ∨ w.cyc.length = 32 ∨
      w.cyc.length = 64 ∨ w.cyc.length = 128 := by
    simpa using hU
  have hE : ∀ q, q < w.cyc.length →
      G.Adj (Rl.R (w.cyc.getD q 0)) (Rl.R (w.cyc.getD ((q + 1) % w.cyc.length) 0)) ∧
      (w.cyc.getD q 0 < P.L ∨ w.cyc.getD q 0 ∈ st.map Prod.snd) ∧
      (w.cyc.getD ((q + 1) % w.cyc.length) 0 < P.L ∨ w.cyc.getD ((q + 1) % w.cyc.length) 0 ∈ st.map Prod.snd) :=
    fun q hq => edgeOK_adj Rl hG (hedges q hq)
  have hdec : ∀ x ∈ w.cyc, x < P.L ∨ x ∈ st.map Prod.snd := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := List.mem_iff_getElem.1 hx
    have h1 := (hE q hq).2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at h1
    rw [← hqx]
    simpa using h1
  have hinj : ∀ a ∈ w.cyc, ∀ b ∈ w.cyc, Rl.R a = Rl.R b → a = b := fun a ha b hb hab =>
    hG.2.2 a b (hdec a ha) (hdec b hb) hab
  have hnodupR : (w.cyc.map Rl.R).Nodup := List.Nodup.map_on (fun a ha b hb hab => hinj a ha b hb hab) hnd
  have hcons : ∀ q (hq : q + 1 < (w.cyc.map Rl.R).length),
      G.Adj ((w.cyc.map Rl.R)[q]) ((w.cyc.map Rl.R)[q + 1]) := by
    intro q hq
    have hq' : q + 1 < w.cyc.length := by simpa using hq
    have h1 := (hE q (by omega)).1
    rw [Nat.mod_eq_of_lt hq'] at h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q < w.cyc.length by omega),
      List.getElem?_eq_getElem hq'] using h1
  have hpath : Erdos64.IsPath G.Adj (w.cyc.map Rl.R) := isPath_of_consec _ _ hcons
  have hn0 : 0 < w.cyc.length := by rcases hU' with h | h | h | h | h | h <;> omega
  have hh : w.cyc.head? = some (w.cyc.getD 0 0) := by
    rcases hcase : w.cyc with _ | ⟨a, t⟩
    · simp [hcase] at hn0
    · simp
  have hl : w.cyc.getLast? = some (w.cyc.getD (w.cyc.length - 1) 0) := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
    simp [show w.cyc.length - 1 < w.cyc.length by omega]
  have hclose : ∀ a b, (w.cyc.map Rl.R).head? = some a → (w.cyc.map Rl.R).getLast? = some b → G.Adj b a := by
    intro a b ha hb
    rw [List.head?_map, hh, Option.map_some, Option.some.injEq] at ha
    rw [List.getLast?_map, hl, Option.map_some, Option.some.injEq] at hb
    subst ha
    subst hb
    have h1 := (hE (w.cyc.length - 1) (by omega)).1
    have h0 : (w.cyc.length - 1 + 1) % w.cyc.length = 0 := by
      rw [Nat.sub_add_cancel hn0, Nat.mod_self]
    rw [h0] at h1
    exact h1
  have hcyc : Erdos64.IsCyc G.Adj (w.cyc.map Rl.R) :=
    ⟨by simp; omega, hnodupR, hpath, hclose⟩
  apply H.noU7 _ hcyc
  simp only [List.length_map]
  rcases hU' with h | h | h | h | h | h <;> rw [h] <;> decide

end Erdos64.Planar.HK.S3.Tree
