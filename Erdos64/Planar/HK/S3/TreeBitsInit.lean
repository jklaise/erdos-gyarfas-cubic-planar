/-
Erdős Problem 64 for cubic planar graphs: the initial state of the bitmask checker (Track S3T).

Layer three, part one, of the equality proof of `chkTopB`. The initial state word `initB` is a fold
of `setFld` over the two paths. Its fields and label sets agree with `initState` under the
hypotheses of `PairOK`.
-/
module

public import Erdos64.Planar.HK.S3.TreeBitsEq

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- The hypotheses of the equality theorem, on one pair. -/
structure PairOK (P : Pair) : Prop where
  Lpos : 0 < P.L
  m1le : P.path1.length ≤ P.L
  m2le : P.path2.length ≤ P.L
  nd1 : P.path1.Nodup
  nd2 : P.path2.Nodup
  v1 : ∀ v ∈ P.path1, v < P.n1
  v2 : ∀ v ∈ P.path2, v < P.n2
  f1 : ∀ F ∈ P.faces1, ∀ v ∈ F, v < P.n1
  f2 : ∀ F ∈ P.faces2, ∀ v ∈ F, v < P.n2
  small : P.L + P.order.length ≤ 255

theorem fv_of {P : Pair} (h : PairOK P) :
    ∀ fc ∈ clusterFaces P, ∀ v ∈ fc.2, ValidV P fc.1 v := by
  intro fc hfc v hv
  unfold clusterFaces at hfc
  rcases List.mem_append.1 hfc with h1 | h2
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.1 h1
    exact Or.inl ⟨rfl, h.f1 F hF v hv⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.1 h2
    exact Or.inr ⟨rfl, h.f2 F hF v hv⟩

theorem fld_zero (k : ℕ) : fld 0 k = 0 := by
  unfold fld dig
  simp

/-- Fold `setFld` over the entries `g 0, …, g (m-1)`. -/
def foldG (P : Pair) (g : ℕ → (ℕ × ℕ) × ℕ) (S0 m : ℕ) : ℕ :=
  (List.range m).foldl (fun S i => setFld S (kid P (g i).1.1 (g i).1.2) (g i).2) S0

theorem foldG_succ (P : Pair) (g : ℕ → (ℕ × ℕ) × ℕ) (S0 m : ℕ) :
    foldG P g S0 (m + 1) = setFld (foldG P g S0 m) (kid P (g m).1.1 (g m).1.2) (g m).2 := by
  unfold foldG
  rw [List.range_succ, List.foldl_append]
  rfl

theorem fold_props (P : Pair) (g : ℕ → (ℕ × ℕ) × ℕ) (S0 : ℕ) (m : ℕ)
    (hv : ∀ i, i < m → ValidV P (g i).1.1 (g i).1.2)
    (hz : ∀ i, i < m → fld S0 (kid P (g i).1.1 (g i).1.2) = 0)
    (hl : ∀ i, i < m → (g i).2 < 255)
    (hd : ∀ i, i < m → ∀ j, j < i → (g j).1 ≠ (g i).1) :
    (∀ i, i < m → fld (foldG P g S0 m) (kid P (g i).1.1 (g i).1.2) = (g i).2 + 1) ∧
    (∀ key : ℕ × ℕ, ValidV P key.1 key.2 → (∀ i, i < m → (g i).1 ≠ key) →
      fld (foldG P g S0 m) (kid P key.1 key.2) = fld S0 (kid P key.1 key.2)) := by
  induction m with
  | zero =>
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun key _ _ => rfl⟩
  | succ m ih =>
    have ih' := ih (fun i hi => hv i (by omega)) (fun i hi => hz i (by omega))
      (fun i hi => hl i (by omega)) (fun i hi => hd i (by omega))
    have hvm : ValidV P (g m).1.1 (g m).1.2 := hv m (Nat.lt_succ_self m)
    have hdist : ∀ i, i < m → kid P (g i).1.1 (g i).1.2 ≠ kid P (g m).1.1 (g m).1.2 := by
      intro i hi heq
      obtain ⟨h1, h2⟩ := kid_inj (hv i (by omega)) hvm heq
      exact hd m (Nat.lt_succ_self m) i hi (Prod.ext h1 h2)
    have hK0 : fld (foldG P g S0 m) (kid P (g m).1.1 (g m).1.2) = 0 := by
      rw [ih'.2 (g m).1 hvm (fun i hi => hd m (Nat.lt_succ_self m) i hi)]
      exact hz m (Nat.lt_succ_self m)
    refine ⟨fun i hi => ?_, fun key hk hne => ?_⟩
    · rw [foldG_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
      · rw [fld_setFld_ne (hdist i hlt) hK0 (hl m (Nat.lt_succ_self m))]
        exact ih'.1 i hlt
      · subst heq
        exact fld_setFld_self hK0 (hl _ (Nat.lt_succ_self _))
    · rw [foldG_succ]
      have hkK : kid P key.1 key.2 ≠ kid P (g m).1.1 (g m).1.2 := by
        intro heq
        obtain ⟨h1, h2⟩ := kid_inj hk hvm heq
        exact hne m (Nat.lt_succ_self m) (Prod.ext h1.symm h2.symm)
      rw [fld_setFld_ne hkK hK0 (hl m (Nat.lt_succ_self m))]
      exact ih'.2 key hk (fun i hi => hne i (by omega))

/-- The entries of the first path: vertex `path1[i]` of cluster 1 with label `i`. -/
def gA (P : Pair) (i : ℕ) : (ℕ × ℕ) × ℕ := ((1, P.path1.getD i 0), i)

/-- The entries of the second path: vertex `path2[i]` of cluster 2 with label `(a + i) mod L`. -/
def gB (P : Pair) (i : ℕ) : (ℕ × ℕ) × ℕ := ((2, P.path2.getD i 0), (P.a + i) % P.L)

theorem initState_eq (P : Pair) :
    initState P = (List.range P.path1.length).map (gA P) ++
      (List.range P.path2.length).map (gB P) := rfl

theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_inj_of_nodup {l : List ℕ} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i 0 = l.getD j 0) : i = j := by
  have h' : l[i] = l[j] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj] using h
  exact (List.Nodup.getElem_inj hnd).1 h'

/-- A map of `range m` is injective when the values at distinct indices differ. -/
theorem nodup_map_range {α : Type} (g : ℕ → α) (m : ℕ)
    (h : ∀ i, i < m → ∀ j, j < i → g j ≠ g i) : ((List.range m).map g).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨ih (fun i hi j hj => h i (by omega) j hj), by simp, ?_⟩
    intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton] at hb
    subst hb
    exact h m (Nat.lt_succ_self m) j (List.mem_range.1 hj)

theorem S1_props {P : Pair} (h : PairOK P) :
    (∀ i, i < P.path1.length →
      fld (foldG P (gA P) 0 P.path1.length) (kid P 1 (P.path1.getD i 0)) = i + 1) ∧
    (∀ key : ℕ × ℕ, ValidV P key.1 key.2 → (∀ i, i < P.path1.length → (gA P i).1 ≠ key) →
      fld (foldG P (gA P) 0 P.path1.length) (kid P key.1 key.2) = 0) := by
  have hL : ∀ i, i < P.path1.length → i < 255 := fun i hi => by
    have := h.m1le
    have := h.small
    omega
  have hres := fold_props P (gA P) 0 P.path1.length
    (fun i hi => Or.inl ⟨rfl, h.v1 _ (getD_mem_of_lt hi)⟩)
    (fun i _ => fld_zero _)
    (fun i hi => hL i hi)
    (fun i hi j hj heq => by
      have := getD_inj_of_nodup h.nd1 (by omega : j < P.path1.length)
        (by omega : i < P.path1.length) (congrArg Prod.snd heq)
      omega)
  refine ⟨fun i hi => hres.1 i hi, fun key hk hne => ?_⟩
  rw [hres.2 key hk hne, fld_zero]

theorem S2_props {P : Pair} (h : PairOK P) :
    (∀ i, i < P.path2.length →
      fld (foldG P (gB P) (foldG P (gA P) 0 P.path1.length) P.path2.length)
        (kid P 2 (P.path2.getD i 0)) = (P.a + i) % P.L + 1) ∧
    (∀ key : ℕ × ℕ, ValidV P key.1 key.2 → (∀ i, i < P.path2.length → (gB P i).1 ≠ key) →
      fld (foldG P (gB P) (foldG P (gA P) 0 P.path1.length) P.path2.length)
        (kid P key.1 key.2) = fld (foldG P (gA P) 0 P.path1.length) (kid P key.1 key.2)) := by
  obtain ⟨A1, B1⟩ := S1_props h
  have hLm : ∀ i, (P.a + i) % P.L < 255 := fun i => by
    have := Nat.mod_lt (P.a + i) h.Lpos
    have := h.small
    omega
  have hres := fold_props P (gB P) (foldG P (gA P) 0 P.path1.length) P.path2.length
    (fun i hi => Or.inr ⟨rfl, h.v2 _ (getD_mem_of_lt hi)⟩)
    (fun i hi => B1 (2, P.path2.getD i 0) (Or.inr ⟨rfl, h.v2 _ (getD_mem_of_lt hi)⟩)
      (fun i' _ heq => by
        have := congrArg (fun p : ℕ × ℕ => p.1) heq
        simp [gA, gB] at this))
    (fun i _ => hLm i)
    (fun i hi j hj heq => by
      have := getD_inj_of_nodup h.nd2 (by omega : j < P.path2.length)
        (by omega : i < P.path2.length) (congrArg Prod.snd heq)
      omega)
  exact ⟨fun i hi => hres.1 i hi, fun key hk hne => hres.2 key hk hne⟩

theorem mem_init_of {P : Pair} {e : (ℕ × ℕ) × ℕ} (h : e ∈ initState P) :
    (∃ i, i < P.path1.length ∧ gA P i = e) ∨ (∃ i, i < P.path2.length ∧ gB P i = e) := by
  rw [initState_eq] at h
  rcases List.mem_append.1 h with h1 | h2
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 h1
    exact Or.inl ⟨i, List.mem_range.1 hi, he⟩
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 h2
    exact Or.inr ⟨i, List.mem_range.1 hi, he⟩

theorem mem_initA {P : Pair} {i : ℕ} (hi : i < P.path1.length) : gA P i ∈ initState P := by
  rw [initState_eq]
  exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

theorem mem_initB {P : Pair} {i : ℕ} (hi : i < P.path2.length) : gB P i ∈ initState P := by
  rw [initState_eq]
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

theorem lkp_mem' : ∀ (st : State) (key : ℕ × ℕ) (x : ℕ), lkp st key = some x → (key, x) ∈ st := by
  intro st
  induction st with
  | nil => intro key x h; simp [lkp] at h
  | cons p st ih =>
    intro key x h
    obtain ⟨k, y⟩ := p
    unfold lkp at h
    by_cases hk : k = key
    · rw [if_pos hk] at h
      cases h
      subst hk
      simp
    · rw [if_neg hk] at h
      exact List.mem_cons_of_mem _ (ih key x h)

theorem enc_some (x : ℕ) : enc (some x) = x + 1 := rfl

theorem init_fld {P : Pair} (h : PairOK P) (s v : ℕ) (hv : ValidV P s v) :
    fld (foldG P (gB P) (foldG P (gA P) 0 P.path1.length) P.path2.length) (kid P s v) =
      enc (lkp (initState P) (s, v)) := by
  obtain ⟨A1, B1⟩ := S1_props h
  obtain ⟨A2, B2⟩ := S2_props h
  cases hl : lkp (initState P) (s, v) with
  | none =>
    have hnot : (s, v) ∉ (initState P).map Prod.fst := (lkp_none_iff _ _).1 hl
    have hA' : ∀ i, i < P.path1.length → (gA P i).1 ≠ (s, v) := fun i hi heq =>
      hnot (List.mem_map.2 ⟨gA P i, mem_initA hi, heq⟩)
    have hB' : ∀ i, i < P.path2.length → (gB P i).1 ≠ (s, v) := fun i hi heq =>
      hnot (List.mem_map.2 ⟨gB P i, mem_initB hi, heq⟩)
    rw [B2 (s, v) hv hB', B1 (s, v) hv hA']
    rfl
  | some x =>
    rcases mem_init_of (lkp_mem' _ _ _ hl) with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · have hk : (1, P.path1.getD i 0) = (s, v) := congrArg Prod.fst he
      have hx : i = x := congrArg Prod.snd he
      obtain ⟨hs, hv'⟩ := Prod.mk.inj hk
      subst hs
      subst hv'
      have hB' : ∀ i', i' < P.path2.length → (gB P i').1 ≠ (1, P.path1.getD i 0) := fun i' _ heq => by
        have := congrArg (fun p : ℕ × ℕ => p.1) heq
        simp [gB] at this
      rw [B2 (1, P.path1.getD i 0) hv hB', A1 i hi, hx]
      rfl
    · have hk : (2, P.path2.getD i 0) = (s, v) := congrArg Prod.fst he
      have hx : (P.a + i) % P.L = x := congrArg Prod.snd he
      obtain ⟨hs, hv'⟩ := Prod.mk.inj hk
      subst hs
      subst hv'
      rw [A2 i hi, hx]
      rfl

theorem mem_usedBy_iff (st : State) (s x : ℕ) :
    x ∈ usedBy st s ↔ ∃ e ∈ st, e.1.1 = s ∧ e.2 = x := by
  unfold usedBy
  simp [List.mem_map, List.mem_filter, and_assoc]

/-- Membership in the label list of side `1`, for the initial state. -/
theorem usedBy_init1 (P : Pair) (j : ℕ) :
    j ∈ usedBy (initState P) 1 ↔ j ∈ (List.range P.path1.length).map (fun i => i) := by
  rw [mem_usedBy_iff]
  constructor
  · rintro ⟨e, he, hs, hx⟩
    rcases mem_init_of he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact List.mem_map.2 ⟨i, List.mem_range.2 hi, hx⟩
    · exact absurd hs (by simp [gB])
  · intro hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact ⟨gA P i, mem_initA (List.mem_range.1 hi), by simp [gA], rfl⟩

/-- Membership in the label list of side `2`, for the initial state. -/
theorem usedBy_init2 (P : Pair) (j : ℕ) :
    j ∈ usedBy (initState P) 2 ↔
      j ∈ (List.range P.path2.length).map (fun i => (P.a + i) % P.L) := by
  rw [mem_usedBy_iff]
  constructor
  · rintro ⟨e, he, hs, hx⟩
    rcases mem_init_of he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact absurd hs (by simp [gA])
    · exact List.mem_map.2 ⟨i, List.mem_range.2 hi, hx⟩
  · intro hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact ⟨gB P i, mem_initB (List.mem_range.1 hi), by simp [gB], rfl⟩

/-- The keys of the initial state are distinct. -/
theorem nd_init {P : Pair} (h : PairOK P) : ((initState P).map Prod.fst).Nodup := by
  rw [initState_eq, List.map_append, List.map_map, List.map_map, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_map_range (Prod.fst ∘ gA P) _ (fun i hi j hj heq => ?_)
    have := getD_inj_of_nodup h.nd1 (by omega : j < P.path1.length)
      (by omega : i < P.path1.length) (congrArg Prod.snd heq)
    omega
  · refine nodup_map_range (Prod.fst ∘ gB P) _ (fun i hi j hj heq => ?_)
    have := getD_inj_of_nodup h.nd2 (by omega : j < P.path2.length)
      (by omega : i < P.path2.length) (congrArg Prod.snd heq)
    omega
  · intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
    simp [gA, gB]

/-- The labels of the initial state are below `L`. -/
theorem bnd_init {P : Pair} (h : PairOK P) : ∀ e ∈ initState P, e.2 < P.L + 0 := by
  intro e he
  rcases mem_init_of he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · show i < P.L + 0
    have := h.m1le
    omega
  · show (P.a + i) % P.L < P.L + 0
    have := Nat.mod_lt (P.a + i) h.Lpos
    omega

theorem mod_add_ne (x d L : ℕ) (hL : 0 < L) (hd0 : 0 < d) (hdL : d < L) :
    (x + d) % L ≠ x % L := by
  intro h
  have e1 : (x + d) % L = (x % L + d) % L := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdL]
  have hr : x % L < L := Nat.mod_lt _ hL
  rw [e1] at h
  by_cases hc : x % L + d < L
  · rw [Nat.mod_eq_of_lt hc] at h
    omega
  · have hsplit : x % L + d = L + (x % L + d - L) := by omega
    have ht : x % L + d - L < L := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt ht] at h
    omega

theorem modL_inj {a i j L : ℕ} (hL : 0 < L) (hi : i < L) (hj : j < L)
    (h : (a + i) % L = (a + j) % L) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    apply mod_add_ne (a + i) (j - i) L hL (by omega) (by omega)
    have e : a + i + (j - i) = a + j := by omega
    rw [e]
    exact h.symm
  · exact heq
  · exfalso
    apply mod_add_ne (a + j) (i - j) L hL (by omega) (by omega)
    have e : a + j + (i - j) = a + i := by omega
    rw [e]
    exact h

theorem hasBit_addBit_iff {U ℓ x : ℕ} (h : hasBit U ℓ = false) :
    hasBit (addBit U ℓ) x = true ↔ x = ℓ ∨ hasBit U x = true := by
  by_cases hx : x = ℓ
  · subst hx
    simp [hasBit_addBit_self h]
  · rw [hasBit_addBit_ne h hx]
    simp [hx]

/-- Adding the labels `f 0, …, f (m-1)` one at a time: bit `x` is set exactly for the labels. -/
theorem hasBit_foldU (f : ℕ → ℕ) (m : ℕ) (hinj : ∀ i, i < m → ∀ j, j < i → f j ≠ f i) (x : ℕ) :
    hasBit ((List.range m).foldl (fun U i => addBit U (f i)) 0) x = true ↔
      x ∈ (List.range m).map f := by
  induction m generalizing x with
  | zero => simp [hasBit, dig]
  | succ m ih =>
    have hinj' : ∀ i, i < m → ∀ j, j < i → f j ≠ f i := fun i hi j hj => hinj i (by omega) j hj
    have hbit := ih hinj'
    have hnot : hasBit ((List.range m).foldl (fun U i => addBit U (f i)) 0) (f m) = false := by
      cases hb : hasBit ((List.range m).foldl (fun U i => addBit U (f i)) 0) (f m)
      · rfl
      · exfalso
        obtain ⟨i, hi, hfi⟩ := List.mem_map.1 ((hbit (f m)).1 hb)
        exact hinj m (Nat.lt_succ_self m) i (List.mem_range.1 hi) hfi
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil]
    rw [hasBit_addBit_iff hnot, hbit x]
    simp [or_comm]

theorem U1_init (P : Pair) (j : ℕ) :
    hasBit ((List.range P.path1.length).foldl (fun U i => addBit U i) 0) j = true ↔
      j ∈ usedBy (initState P) 1 := by
  have h := hasBit_foldU (fun i => i) P.path1.length
    (fun i _ j hj => by show j ≠ i; omega) j
  rw [usedBy_init1]
  exact h

theorem U2_init {P : Pair} (h : PairOK P) (j : ℕ) :
    hasBit ((List.range P.path2.length).foldl (fun U i => addBit U ((P.a + i) % P.L)) 0) j = true ↔
      j ∈ usedBy (initState P) 2 := by
  have hinj : ∀ i, i < P.path2.length → ∀ j, j < i →
      (fun i => (P.a + i) % P.L) j ≠ (fun i => (P.a + i) % P.L) i := by
    intro i hi j hj heq
    have := modL_inj h.Lpos (by have := h.m2le; omega : j < P.L)
      (by have := h.m2le; omega : i < P.L) heq
    omega
  rw [usedBy_init2]
  exact hasBit_foldU (fun i => (P.a + i) % P.L) P.path2.length hinj j

end Erdos64.Planar.HK.S3.Tree
