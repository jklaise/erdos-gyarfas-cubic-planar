/-
Erdős Problem 64 for cubic planar graphs: shortening of the f-face (Track S3T, symbolic gap step).
-/
module

public import Erdos64.Planar.HK.S3.TreeCore

/-!
# Shortening the f-face

The face `f` has positions `0, …, L-1`, and the used positions are given by `used`. Position `0` is
used, because cluster 1 starts there. An unused position has weight `1` when it is at offset `1` or
`2` after its last used position, and weight `0` otherwise. The shortened position of `p` is the sum
of the weights of the positions below `p`. The shortened face has length `sig used L`. That is the
number of used positions plus the gaps shortened to `min(gap, 2)`.

Proved here:
* shortened positions of used positions are strictly increasing;
* consecutive used positions stay consecutive, and non-consecutive used positions stay non-consecutive
  (also cyclically, modulo the shortened length);
* the shortened state has the same decided structure, with labels mapped by `shortLab`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

/-- The last used position at or before `x`. -/
def lastUsed (used : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | x + 1 => if used (x + 1) then x + 1 else lastUsed used x

/-- The weight of position `x`: `1` if used; for an unused position, `1` if it is the first unused
position after its last used position, or the last unused position before the next used position
(`used (x + 1)`, with `used L = true` for the wrap-around). Each gap of length `g` thus keeps
`min(g, 2)` positions, and both of its ends stay next to the used labels they touch. -/
def wt (used : ℕ → Bool) (x : ℕ) : ℕ :=
  if used x then 1 else if x - lastUsed used x ≤ 1 ∨ used (x + 1) = true then 1 else 0

/-- The shortened position of `p`: the sum of the weights of the positions below `p`. -/
def sig (used : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 => sig used p + wt used p

/-- The shortened label of `ℓ`: an f-label `ℓ < L` goes to `sig ℓ`, and a fresh label `L + d` goes
to `K + d`, where `K = sig used L` is the shortened length. -/
def shortLab (used : ℕ → Bool) (L ℓ : ℕ) : ℕ :=
  if ℓ < L then sig used ℓ else ℓ - L + sig used L

/-- The shortened pair: the same data with the f-face of length `sig used L`. -/
def shortPair (used : ℕ → Bool) (P : Pair) : Pair :=
  { P with L := sig used P.L, a := sig used P.a }

variable {used : ℕ → Bool}

theorem lastUsed_le (x : ℕ) : lastUsed used x ≤ x := by
  induction x with
  | zero => simp [lastUsed]
  | succ x ih =>
    unfold lastUsed
    split <;> omega

theorem lastUsed_of_used {x : ℕ} (hx : used x = true) : lastUsed used x = x := by
  cases x with
  | zero => rfl
  | succ x => simp [lastUsed, hx]

theorem lastUsed_succ_of_unused {x : ℕ} (hx : used (x + 1) = false) :
    lastUsed used (x + 1) = lastUsed used x := by
  simp [lastUsed, hx]

theorem wt_of_used {x : ℕ} (hx : used x = true) : wt used x = 1 := by
  simp [wt, hx]

theorem wt_succ_of_used {p : ℕ} (hp : used p = true) : wt used (p + 1) = 1 := by
  unfold wt
  by_cases h1 : used (p + 1) = true
  · simp [h1]
  · have h2 : used (p + 1) = false := by simpa using h1
    have hl : lastUsed used (p + 1) = p := by
      rw [lastUsed_succ_of_unused h2]
      exact lastUsed_of_used hp
    simp [h1, hl]

theorem sig_succ (p : ℕ) : sig used (p + 1) = sig used p + wt used p := rfl

theorem sig_zero : sig used 0 = 0 := rfl

theorem sig_one (h0 : used 0 = true) : sig used 1 = 1 := by
  rw [sig_succ, sig_zero, wt_of_used h0]

theorem sig_mono {p q : ℕ} (h : p ≤ q) : sig used p ≤ sig used q := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [sig_succ]; omega

theorem sig_pos_of_used {p : ℕ} (hp : used p = true) : sig used p + 1 ≤ sig used (p + 1) := by
  rw [sig_succ, wt_of_used hp]

theorem sig_strict {p q : ℕ} (hp : used p = true) (h : p < q) : sig used p < sig used q := by
  have h1 : sig used p + 1 ≤ sig used (p + 1) := sig_pos_of_used hp
  have h2 : sig used (p + 1) ≤ sig used q := sig_mono (Nat.succ_le_of_lt h : p + 1 ≤ q)
  omega

theorem sig_add_two {p : ℕ} (hp : used p = true) : sig used (p + 2) = sig used p + 2 := by
  rw [sig_succ, sig_succ, wt_of_used hp, wt_succ_of_used hp]

theorem sig_ge_two {p q : ℕ} (hp : used p = true) (h : p + 2 ≤ q) :
    sig used p + 2 ≤ sig used q := by
  have h1 := sig_add_two (used := used) hp
  have h2 := sig_mono (used := used) h
  omega

theorem cyc_adj_iff {L p q : ℕ} (h0 : used 0 = true) (hp : used p = true) (hpL : p < L)
    (hq : used q = true) (hqL : q < L) :
    (sig used p + 1) % sig used L = sig used q ↔ (q = p + 1 ∨ (p + 1 = L ∧ q = 0)) := by
  have hK1 : sig used p + 1 ≤ sig used L := by
    have h1 : sig used p + 1 ≤ sig used (p + 1) := sig_pos_of_used hp
    have h2 : sig used (p + 1) ≤ sig used L := sig_mono (show p + 1 ≤ L from hpL)
    omega
  have hqK : sig used q < sig used L := by
    have h1 : sig used q + 1 ≤ sig used (q + 1) := sig_pos_of_used hq
    have h2 : sig used (q + 1) ≤ sig used L := sig_mono (show q + 1 ≤ L from hqL)
    omega
  constructor
  · intro h
    rcases Nat.lt_or_ge (sig used p + 1) (sig used L) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h
      have hpq : p < q := by
        by_contra hc
        have hqp : q ≤ p := by omega
        have := sig_mono (used := used) hqp
        omega
      by_cases hq2 : q = p + 1
      · exact Or.inl hq2
      · exfalso
        have h3 := sig_ge_two (used := used) hp (show p + 2 ≤ q by omega)
        omega
    · have heq : sig used p + 1 = sig used L := le_antisymm hK1 hge
      rw [heq, Nat.mod_self] at h
      have hq0 : q = 0 := by
        by_contra hc
        have h4 := sig_mono (used := used) (show 1 ≤ q by omega)
        rw [sig_one h0] at h4
        omega
      have hpL' : p + 1 = L := by
        by_contra hc
        have h5 := sig_ge_two (used := used) hp (show p + 2 ≤ L by omega)
        omega
      exact Or.inr ⟨hpL', hq0⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · have hs : sig used (p + 1) = sig used p + 1 := by rw [sig_succ, wt_of_used hp]
      rw [hs, Nat.mod_eq_of_lt (by omega)]
    · rw [sig_succ, wt_of_used hp, Nat.mod_self, sig_zero]

theorem shortLab_of_lt {L ℓ : ℕ} (h : ℓ < L) : shortLab used L ℓ = sig used ℓ := by
  simp [shortLab, h]

theorem shortLab_of_ge {L ℓ : ℕ} (h : L ≤ ℓ) :
    shortLab used L ℓ = ℓ - L + sig used L := by
  have : ¬ ℓ < L := by omega
  simp [shortLab, this]

theorem sig_inj_used {a b : ℕ} (hua : used a = true) (hub : used b = true)
    (hab : sig used a = sig used b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := sig_strict (used := used) hua h
    omega
  · exact h
  · have := sig_strict (used := used) hub h
    omega

/-- The shortened state: every label of the state is mapped by `shortLab`. -/
def shortState (used : ℕ → Bool) (L : ℕ) (st : List ((ℕ × ℕ) × ℕ)) :
    List ((ℕ × ℕ) × ℕ) :=
  st.map (fun e => (e.1, shortLab used L e.2))

theorem lkp_shortState (L : ℕ) (st : List ((ℕ × ℕ) × ℕ)) (key : ℕ × ℕ) :
    lkp (shortState used L st) key = (lkp st key).map (shortLab used L) := by
  induction st with
  | nil => simp [shortState, lkp]
  | cons e st ih =>
    obtain ⟨k, x⟩ := e
    simp only [shortState, List.map_cons] at ih ⊢
    unfold lkp
    by_cases hk : k = key
    · simp [hk]
    · simp only [hk, if_false]
      exact ih

theorem labOfVert_shortState (L : ℕ) (st : List ((ℕ × ℕ) × ℕ)) {s v : ℕ} (hs : s ≠ 0) :
    labOfVert (shortState used L st) s v = (labOfVert st s v).map (shortLab used L) := by
  unfold labOfVert
  simp [hs, lkp_shortState]

theorem labFace_shortState (L : ℕ) (st : List ((ℕ × ℕ) × ℕ)) {s : ℕ} (hs : s ≠ 0)
    (F : List ℕ) :
    labFace (shortState used L st) (s, F) = (labFace st (s, F)).map (Option.map (shortLab used L)) := by
  unfold labFace
  simp only [List.map_map]
  congr 1
  funext v
  simp only [Function.comp]
  exact labOfVert_shortState L st hs

theorem edgeAtL_map (f : ℕ → ℕ) (l : List (Option ℕ)) (p : ℕ) :
    edgeAtL (l.map (Option.map f)) p = (edgeAtL l p).map (Prod.map f f) := by
  unfold edgeAtL
  simp only [List.getElem?_map, List.length_map]
  rcases hA : l[p]? with _ | a <;> rcases hB : l[(p + 1) % l.length]? with _ | b <;> simp [hA, hB]
  rcases a with _ | a <;> rcases b with _ | b <;> simp


/-! ## The leaf M2 under shortening -/

/-- Unordered equality of the pairs `(a, b)` and `(c, d)`. -/
def UEq (a b c d : ℕ) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem mod_succ_eq {L u v : ℕ} (hu : u < L) (hv : v < L)
    (h : v = u + 1 ∨ (u + 1 = L ∧ v = 0)) : v = (u + 1) % L := by
  rcases h with h | ⟨h1, h2⟩
  · rw [Nat.mod_eq_of_lt (show u + 1 < L by omega)]
    exact h
  · rw [h1, Nat.mod_self]
    exact h2

theorem lab_lt_iff {L a : ℕ} (ha : a < L → used a = true) :
    shortLab used L a < sig used L ↔ a < L := by
  constructor
  · intro h
    by_contra hc
    rw [shortLab_of_ge (by omega)] at h
    omega
  · intro h
    rw [shortLab_of_lt h]
    exact sig_strict (ha h) h

theorem shortLab_inj_D {L a b : ℕ} (ha : a < L → used a = true) (hb : b < L → used b = true)
    (h : shortLab used L a = shortLab used L b) : a = b := by
  by_cases hal : a < L <;> by_cases hbl : b < L
  · rw [shortLab_of_lt hal, shortLab_of_lt hbl] at h
    exact sig_inj_used (ha hal) (hb hbl) h
  · exfalso
    have h1 : shortLab used L a < sig used L := (lab_lt_iff ha).mpr hal
    rw [shortLab_of_ge (by omega : L ≤ b)] at h
    omega
  · exfalso
    have h1 : shortLab used L b < sig used L := (lab_lt_iff hb).mpr hbl
    rw [shortLab_of_ge (by omega : L ≤ a)] at h
    omega
  · rw [shortLab_of_ge (by omega : L ≤ a), shortLab_of_ge (by omega : L ≤ b)] at h
    omega

theorem sig_pos_of_len {L : ℕ} (hL : 0 < L) (h0 : used 0 = true) : 0 < sig used L := by
  have h1 : sig used 1 ≤ sig used L := sig_mono (show 1 ≤ L by omega)
  rw [sig_one h0] at h1
  omega

/-- The shortened f-position of a real f-edge: a face-0 witness pinned at a used position. -/
theorem face0_match {L c a b : ℕ} (h0 : used 0 = true) (hL : 0 < L)
    (ha : a < L → used a = true) (hb : b < L → used b = true) (hc : c < sig used L)
    (hR : (c = shortLab used L a ∧ (c + 1) % sig used L = shortLab used L b) ∨
          (c = shortLab used L b ∧ (c + 1) % sig used L = shortLab used L a)) :
    ∃ u, u < L ∧ used u = true ∧ sig used u = c ∧ UEq a b u ((u + 1) % L) := by
  have hK : 0 < sig used L := sig_pos_of_len hL h0
  rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hal : a < L := (lab_lt_iff ha).mp (by rw [← h1]; exact hc)
    have hb_lt : shortLab used L b < sig used L := by
      rw [← h2]; exact Nat.mod_lt _ hK
    have hbl : b < L := (lab_lt_iff hb).mp hb_lt
    have hua := ha hal
    have hub := hb hbl
    rw [shortLab_of_lt hal] at h1
    rw [shortLab_of_lt hbl] at h2
    have h2' : (sig used a + 1) % sig used L = sig used b := by
      rw [← h1]; exact h2
    have hcyc := (cyc_adj_iff (used := used) h0 hua hal hub hbl).mp h2'
    exact ⟨a, hal, hua, h1.symm, Or.inl ⟨rfl, mod_succ_eq hal hbl hcyc⟩⟩
  · have hbl : b < L := (lab_lt_iff hb).mp (by rw [← h1]; exact hc)
    have ha_lt : shortLab used L a < sig used L := by
      rw [← h2]; exact Nat.mod_lt _ hK
    have hal : a < L := (lab_lt_iff ha).mp ha_lt
    have hua := ha hal
    have hub := hb hbl
    rw [shortLab_of_lt hbl] at h1
    rw [shortLab_of_lt hal] at h2
    have h2' : (sig used b + 1) % sig used L = sig used a := by
      rw [← h1]; exact h2
    have hcyc := (cyc_adj_iff (used := used) h0 hub hbl hua hal).mp h2'
    exact ⟨b, hbl, hub, h1.symm, Or.inr ⟨mod_succ_eq hbl hal hcyc, rfl⟩⟩


/-! ## Edge facts for the leaf M2 -/

theorem faceList_zero (P : Pair) : (faceList P)[0]? = some (0, List.range P.L) := by
  simp [faceList]

theorem faceList_short_succ (P : Pair) (n : ℕ) :
    (faceList (shortPair used P))[n + 1]? = (faceList P)[n + 1]? := by
  simp [faceList, shortPair]

theorem faceList_side_ne0 {P : Pair} {n : ℕ} {fc : ℕ × List ℕ}
    (h : (faceList P)[n + 1]? = some fc) : fc.1 ≠ 0 := by
  simp only [faceList, List.getElem?_cons_succ] at h
  have hm := List.mem_of_getElem? h
  simp only [List.mem_append, List.mem_map] at hm
  rcases hm with ⟨F, -, rfl⟩ | ⟨F, -, rfl⟩ <;> simp

theorem edgeAt_zero_eq (P : Pair) (st : State) (p : ℕ) (hL : 0 < P.L) :
    edgeAt P st 0 p = if p < P.L then some (p, (p + 1) % P.L) else none := by
  have hlab : labFace st (0, List.range P.L) = (List.range P.L).map some := by
    simp [labFace, labOfVert]
  unfold edgeAt
  simp only [faceList_zero, hlab]
  unfold edgeAtL
  by_cases hp : p < P.L
  · simp [hp, List.getElem?_map, List.getElem?_range, Nat.mod_lt _ hL]
  · simp [hp, List.getElem?_map, List.getElem?_range]

theorem lkp_mem {key : ℕ × ℕ} {x : ℕ} : ∀ (st : State), lkp st key = some x → ∃ e ∈ st, e.2 = x
  | [], h => by simp [lkp] at h
  | (k, y) :: st, h => by
    unfold lkp at h
    split_ifs at h with hk
    · exact ⟨(k, y), List.mem_cons_self, by simpa using h⟩
    · obtain ⟨e, he, hx⟩ := lkp_mem st h
      exact ⟨e, List.mem_cons_of_mem _ he, hx⟩

theorem edgeAtL_some {l : List (Option ℕ)} {p x y : ℕ} (h : edgeAtL l p = some (x, y)) :
    l[p]? = some (some x) ∧ l[(p + 1) % l.length]? = some (some y) := by
  unfold edgeAtL at h
  split at h
  · rename_i a b ha hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact ⟨ha, hb⟩
  · exact absurd h (by simp)

theorem entry_label {P : Pair} {st : State}
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {s : ℕ} (hs : s ≠ 0) {F : List ℕ} {q x : ℕ}
    (h : (labFace st (s, F))[q]? = some (some x)) : x < P.L → used x = true := by
  simp only [labFace, List.getElem?_map] at h
  cases hv : F[q]? with
  | none => simp [hv] at h
  | some v =>
    rw [hv] at h
    have hlab : labOfVert st s v = some x := by simpa using h
    unfold labOfVert at hlab
    rw [if_neg hs] at hlab
    obtain ⟨e, he, hx⟩ := lkp_mem st hlab
    intro hxL
    have := hD e he (by rw [hx]; exact hxL)
    rw [hx] at this
    exact this

theorem cluster_label_D {P : Pair} {st : State}
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {i p x y : ℕ} (hi : i ≠ 0)
    (h : edgeAt P st i p = some (x, y)) :
    (x < P.L → used x = true) ∧ (y < P.L → used y = true) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  unfold edgeAt at h
  cases hfc : (faceList P)[n + 1]? with
  | none => simp [hfc] at h
  | some fc =>
    obtain ⟨s, F⟩ := fc
    have hs : s ≠ 0 := faceList_side_ne0 hfc
    rw [hfc] at h
    simp only at h
    obtain ⟨hA, hB⟩ := edgeAtL_some h
    exact ⟨entry_label hD hs hA, entry_label hD hs hB⟩

theorem edgeAt_cluster_short (P : Pair) (st : State) {i p : ℕ} (hi : i ≠ 0) :
    edgeAt (shortPair used P) (shortState used P.L st) i p =
      (edgeAt P st i p).map (Prod.map (shortLab used P.L) (shortLab used P.L)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  unfold edgeAt
  rw [faceList_short_succ]
  cases hfc : (faceList P)[n + 1]? with
  | none => simp
  | some fc =>
    obtain ⟨s, F⟩ := fc
    have hs : s ≠ 0 := faceList_side_ne0 hfc
    simp only
    rw [labFace_shortState (used := used) P.L st hs F, edgeAtL_map]

theorem edgeAt_cluster_some (P : Pair) (st : State) {i p x' y' : ℕ} (hi : i ≠ 0)
    (h : edgeAt (shortPair used P) (shortState used P.L st) i p = some (x', y')) :
    ∃ x y, edgeAt P st i p = some (x, y) ∧ shortLab used P.L x = x' ∧ shortLab used P.L y = y' := by
  rw [edgeAt_cluster_short P st hi] at h
  cases hE : edgeAt P st i p with
  | none => simp [hE] at h
  | some e =>
    obtain ⟨x, y⟩ := e
    simp only [hE, Option.map_some, Option.some.injEq, Prod.map, Prod.mk.injEq] at h
    exact ⟨x, y, rfl, h.1, h.2⟩

theorem distinctChk_self (P : Pair) (i : ℕ) : distinctChk P i i = false := by
  unfold distinctChk
  split
  · simp
  · rfl

theorem distinctChk_short (P : Pair) (i j : ℕ) :
    distinctChk (shortPair used P) i j = distinctChk P i j := by
  rcases i with _ | n <;> rcases j with _ | m
  · simp only [distinctChk, faceList_zero]
    simp
  · cases hj : (faceList P)[m + 1]? with
    | none => simp [distinctChk, faceList_zero, faceList_short_succ, hj]
    | some fc =>
      obtain ⟨sj, Fj⟩ := fc
      have hsj : sj ≠ 0 := faceList_side_ne0 hj
      simp [distinctChk, faceList_zero, faceList_short_succ, hj, hsj]
  · cases hi : (faceList P)[n + 1]? with
    | none => simp [distinctChk, faceList_zero, faceList_short_succ, hi]
    | some fc =>
      obtain ⟨si, Fi⟩ := fc
      have hsi : si ≠ 0 := faceList_side_ne0 hi
      simp [distinctChk, faceList_zero, faceList_short_succ, hi, hsi]
  · simp [distinctChk, faceList_short_succ]

/-- Unordered equality of the pairs `(a, b)` and `(c, d)`, as used by the leaf M2. -/
theorem UEq_symm {a b c d : ℕ} (h : UEq a b c d) : UEq c d a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem UEq_inj_D {L a b c d : ℕ} (ha : a < L → used a = true) (hb : b < L → used b = true)
    (hc : c < L → used c = true) (hd : d < L → used d = true)
    (h : UEq (shortLab used L a) (shortLab used L b) (shortLab used L c) (shortLab used L d)) :
    UEq a b c d := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨shortLab_inj_D ha hc h1, shortLab_inj_D hb hd h2⟩
  · exact Or.inr ⟨shortLab_inj_D ha hd h1, shortLab_inj_D hb hc h2⟩

theorem cyc_succ {L u : ℕ} (h0 : used 0 = true) (hu : used u = true) (hul : u < L)
    (hv : used ((u + 1) % L) = true) (hL : 0 < L) :
    (sig used u + 1) % sig used L = sig used ((u + 1) % L) := by
  have hvL : (u + 1) % L < L := Nat.mod_lt _ hL
  apply (cyc_adj_iff (used := used) h0 hu hul hv hvL).mpr
  by_cases h : u + 1 < L
  · left
    exact Nat.mod_eq_of_lt h
  · right
    have h1 : u + 1 = L := by omega
    refine ⟨h1, ?_⟩
    rw [h1, Nat.mod_self]

/-- The f-edge at a real face-zero position of a second cluster edge. -/
theorem face0_other {L u a2 b2 a3 b3 : ℕ} (h0 : used 0 = true) (hL : 0 < L) (hu : u < L)
    (hus : used u = true) (hA2 : a2 < L → used a2 = true) (hB2 : b2 < L → used b2 = true)
    (hA3 : a3 < L → used a3 = true) (hB3 : b3 < L → used b3 = true)
    (hab : UEq a2 b2 u ((u + 1) % L))
    (h3 : UEq (shortLab used L a3) (shortLab used L b3) (sig used u)
      ((sig used u + 1) % sig used L)) :
    UEq a3 b3 u ((u + 1) % L) := by
  have hvL : (u + 1) % L < L := Nat.mod_lt _ hL
  have hvu : used ((u + 1) % L) = true := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hB2 (by rw [h2]; exact hvL)
      rw [h2] at this
      exact this
    · have := hA2 (by rw [h1]; exact hvL)
      rw [h1] at this
      exact this
  have hcyc := cyc_succ (L := L) (used := used) h0 hus hu hvu hL
  rw [hcyc] at h3
  rw [← shortLab_of_lt hu, ← shortLab_of_lt hvL] at h3
  exact UEq_inj_D hA3 hB3 (fun _ => hus) (fun _ => hvu) h3

/-- The leaf M2 is true when three distinct faces carry three edges, the second and the third equal to
the first as unordered pairs. -/
theorem chkM2_of (P : Pair) (st : State) (i p j q k r x1 y1 x2 y2 x3 y3 : ℕ)
    (hd : distinctChk P i j = true ∧ distinctChk P i k = true ∧ distinctChk P j k = true)
    (e1 : edgeAt P st i p = some (x1, y1)) (e2 : edgeAt P st j q = some (x2, y2))
    (e3 : edgeAt P st k r = some (x3, y3)) (u2 : UEq x2 y2 x1 y1) (u3 : UEq x3 y3 x1 y1) :
    chkM2 P st i p j q k r = true := by
  obtain ⟨d1, d2, d3⟩ := hd
  unfold chkM2
  rw [e1, e2, e3, d1, d2, d3]
  rcases u2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases u3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp [h1, h2, h3, h4]

/-- The leaf M2 gives its three distinct faces and its three decided edges. -/
theorem chkM2_elim (P : Pair) (st : State) (i p j q k r : ℕ)
    (h : chkM2 P st i p j q k r = true) :
    (distinctChk P i j = true ∧ distinctChk P i k = true ∧ distinctChk P j k = true) ∧
      ∃ x1 y1 x2 y2 x3 y3 : ℕ, edgeAt P st i p = some (x1, y1) ∧
        edgeAt P st j q = some (x2, y2) ∧ edgeAt P st k r = some (x3, y3) ∧
        UEq x2 y2 x1 y1 ∧ UEq x3 y3 x1 y1 := by
  unfold chkM2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, hM⟩ := h
  refine ⟨⟨d1, d2, d3⟩, ?_⟩
  split at hM
  all_goals first
    | (simp only [decide_eq_true_eq] at hM
       exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, hM.1, hM.2⟩)
    | (simp at hM)

/-! ## The leaf M2 transfers from the shortened face to the real face -/

/-- A shortened face-zero edge sits at a position `p` below the shortened length. -/
theorem face0_edge_capped {P : Pair} {st : State} (hL : 0 < sig used P.L) {p x y : ℕ}
    (h : edgeAt (shortPair used P) st 0 p = some (x, y)) :
    p < sig used P.L ∧ x = p ∧ y = (p + 1) % sig used P.L := by
  rw [edgeAt_zero_eq (shortPair used P) st p hL] at h
  by_cases hp : p < (shortPair used P).L
  · rw [if_pos hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hp, h.1.symm, h.2.symm⟩
  · rw [if_neg hp] at h
    simp at h

/-- A real face-zero edge. -/
theorem face0_edge_real {P : Pair} {st : State} (hL : 0 < P.L) {u : ℕ} (hu : u < P.L) :
    edgeAt P st 0 u = some (u, (u + 1) % P.L) := by
  rw [edgeAt_zero_eq P st u hL, if_pos hu]

/-- **Leaf transfer for M2.** If the M2 leaf refutes the shortened configuration, then the real
configuration carries an M2 witness, with the same three faces. -/
theorem chkM2_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) (i p j q k r : ℕ)
    (h : chkM2 (shortPair used P) (shortState used P.L st) i p j q k r = true) :
    ∃ p' q' r', chkM2 P st i p' j q' k r' = true := by
  obtain ⟨⟨d1, d2, d3⟩, x1, y1, x2, y2, x3, y3, e1, e2, e3, u2, u3⟩ :=
    chkM2_elim _ _ _ _ _ _ _ _ h
  rw [distinctChk_short] at d1
  rw [distinctChk_short] at d2
  rw [distinctChk_short] at d3
  have hK : 0 < sig used P.L := sig_pos_of_len hL h0
  by_cases hi0 : i = 0
  · -- face zero is the first edge: the real witness has face-zero position `u`
    subst hi0
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp [distinctChk_self] at d1
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp [distinctChk_self] at d2
    obtain ⟨a2, b2, e2', hx2, hy2⟩ := edgeAt_cluster_some P st hj0 e2
    obtain ⟨a3, b3, e3', hx3, hy3⟩ := edgeAt_cluster_some P st hk0 e3
    obtain ⟨hpK, hx1', hy1'⟩ := face0_edge_capped hK e1
    rw [hx1', hy1'] at u2
    rw [hx1', hy1'] at u3
    obtain ⟨hA2, hB2⟩ := cluster_label_D hD hj0 e2'
    obtain ⟨hA3, hB3⟩ := cluster_label_D hD hk0 e3'
    have hR : (p = shortLab used P.L a2 ∧ (p + 1) % sig used P.L = shortLab used P.L b2) ∨
        (p = shortLab used P.L b2 ∧ (p + 1) % sig used P.L = shortLab used P.L a2) := by
      rcases u2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨by rw [hx2]; exact h1.symm, by rw [hy2]; exact h2.symm⟩
      · right
        exact ⟨by rw [hy2]; exact h2.symm, by rw [hx2]; exact h1.symm⟩
    obtain ⟨u, hul, hus, hsu, hUE⟩ := face0_match h0 hL hA2 hB2 hpK hR
    have hu3 : UEq (shortLab used P.L a3) (shortLab used P.L b3) (sig used u)
        ((sig used u + 1) % sig used P.L) := by
      rw [hsu, hx3, hy3]
      exact u3
    have hUE3 := face0_other h0 hL hul hus hA2 hB2 hA3 hB3 hUE hu3
    exact ⟨u, q, r, chkM2_of P st 0 u j q k r u ((u + 1) % P.L) a2 b2 a3 b3 ⟨d1, d2, d3⟩
      (face0_edge_real hL hul) e2' e3' hUE hUE3⟩
  · by_cases hj0 : j = 0
    · -- face zero is the second edge
      subst hj0
      have hi0' : i ≠ 0 := by
        rintro rfl
        simp [distinctChk_self] at d1
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp [distinctChk_self] at d3
      obtain ⟨a1, b1, e1', hx1, hy1⟩ := edgeAt_cluster_some P st hi0' e1
      obtain ⟨a3, b3, e3', hx3, hy3⟩ := edgeAt_cluster_some P st hk0 e3
      obtain ⟨hqK, hx2', hy2'⟩ := face0_edge_capped hK e2
      rw [hx2', hy2'] at u2
      obtain ⟨hA1, hB1⟩ := cluster_label_D hD hi0' e1'
      obtain ⟨hA3, hB3⟩ := cluster_label_D hD hk0 e3'
      have hR : (q = shortLab used P.L a1 ∧ (q + 1) % sig used P.L = shortLab used P.L b1) ∨
          (q = shortLab used P.L b1 ∧ (q + 1) % sig used P.L = shortLab used P.L a1) := by
        rcases u2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨by rw [hx1]; exact h1, by rw [hy1]; exact h2⟩
        · right
          exact ⟨by rw [hy1]; exact h1, by rw [hx1]; exact h2⟩
      obtain ⟨u, hul, hus, hsu, hUE⟩ := face0_match h0 hL hA1 hB1 hqK hR
      have hUE' : UEq u ((u + 1) % P.L) a1 b1 := UEq_symm hUE
      have u3' : UEq (shortLab used P.L a3) (shortLab used P.L b3)
          (shortLab used P.L a1) (shortLab used P.L b1) := by
        rw [hx3, hy3, hx1, hy1]
        exact u3
      have hU3 := UEq_inj_D hA3 hB3 hA1 hB1 u3'
      exact ⟨p, u, r, chkM2_of P st i p 0 u k r a1 b1 u ((u + 1) % P.L) a3 b3 ⟨d1, d2, d3⟩
        e1' (face0_edge_real hL hul) e3' hUE' hU3⟩
    · by_cases hk0 : k = 0
      · -- face zero is the third edge
        subst hk0
        have hi0' : i ≠ 0 := by
          rintro rfl
          simp [distinctChk_self] at d2
        have hj0' : j ≠ 0 := by
          rintro rfl
          simp [distinctChk_self] at d3
        obtain ⟨a1, b1, e1', hx1, hy1⟩ := edgeAt_cluster_some P st hi0' e1
        obtain ⟨a2, b2, e2', hx2, hy2⟩ := edgeAt_cluster_some P st hj0' e2
        obtain ⟨hrK, hx3', hy3'⟩ := face0_edge_capped hK e3
        rw [hx3', hy3'] at u3
        obtain ⟨hA1, hB1⟩ := cluster_label_D hD hi0' e1'
        obtain ⟨hA2, hB2⟩ := cluster_label_D hD hj0' e2'
        have hR : (r = shortLab used P.L a1 ∧ (r + 1) % sig used P.L = shortLab used P.L b1) ∨
            (r = shortLab used P.L b1 ∧ (r + 1) % sig used P.L = shortLab used P.L a1) := by
          rcases u3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨by rw [hx1]; exact h1, by rw [hy1]; exact h2⟩
          · right
            exact ⟨by rw [hy1]; exact h1, by rw [hx1]; exact h2⟩
        obtain ⟨u, hul, hus, hsu, hUE⟩ := face0_match h0 hL hA1 hB1 hrK hR
        have hUE' : UEq u ((u + 1) % P.L) a1 b1 := UEq_symm hUE
        have u2' : UEq (shortLab used P.L a2) (shortLab used P.L b2)
            (shortLab used P.L a1) (shortLab used P.L b1) := by
          rw [hx2, hy2, hx1, hy1]
          exact u2
        have hU2 := UEq_inj_D hA2 hB2 hA1 hB1 u2'
        exact ⟨p, q, u, chkM2_of P st i p j q 0 u a1 b1 a2 b2 u ((u + 1) % P.L) ⟨d1, d2, d3⟩
          e1' e2' (face0_edge_real hL hul) hU2 hUE'⟩
      · -- no face zero: all three edges are cluster edges
        obtain ⟨a1, b1, e1', hx1, hy1⟩ := edgeAt_cluster_some P st hi0 e1
        obtain ⟨a2, b2, e2', hx2, hy2⟩ := edgeAt_cluster_some P st hj0 e2
        obtain ⟨a3, b3, e3', hx3, hy3⟩ := edgeAt_cluster_some P st hk0 e3
        obtain ⟨hA1, hB1⟩ := cluster_label_D hD hi0 e1'
        obtain ⟨hA2, hB2⟩ := cluster_label_D hD hj0 e2'
        obtain ⟨hA3, hB3⟩ := cluster_label_D hD hk0 e3'
        have u2' : UEq (shortLab used P.L a2) (shortLab used P.L b2)
            (shortLab used P.L a1) (shortLab used P.L b1) := by
          rw [hx2, hy2, hx1, hy1]
          exact u2
        have u3' : UEq (shortLab used P.L a3) (shortLab used P.L b3)
            (shortLab used P.L a1) (shortLab used P.L b1) := by
          rw [hx3, hy3, hx1, hy1]
          exact u3
        exact ⟨p, q, r, chkM2_of P st i p j q k r a1 b1 a2 b2 a3 b3 ⟨d1, d2, d3⟩
          e1' e2' e3' (UEq_inj_D hA2 hB2 hA1 hB1 u2') (UEq_inj_D hA3 hB3 hA1 hB1 u3')⟩

end Erdos64.Planar.HK.S3.Tree.Shorten
