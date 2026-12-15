/-
Erdős Problem 64 for cubic planar graphs: leaf transfer for L13 under shortening (Track S3T).
-/
module

public import Erdos64.Planar.HK.S3.TreeShortenLeaves

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

variable {used : ℕ → Bool}

theorem wt_le_one (x : ℕ) : wt used x ≤ 1 := by
  unfold wt
  split_ifs <;> omega

/-- Every shortened position below `sig used n` has a weight-one real preimage below `n`. -/
theorem exists_pre (n : ℕ) :
    ∀ p, p < sig used n → ∃ r, r < n ∧ wt used r = 1 ∧ sig used r = p := by
  induction n with
  | zero =>
    intro p hp
    rw [sig_zero] at hp
    omega
  | succ n ih =>
    intro p hp
    rw [sig_succ] at hp
    by_cases hpn : p < sig used n
    · obtain ⟨r, hr, hw, hs⟩ := ih p hpn
      exact ⟨r, by omega, hw, hs⟩
    · have hw1 := wt_le_one (used := used) n
      exact ⟨n, by omega, by omega, by omega⟩

/-- Adjacency of two weight-one real positions passes to their shortened positions. -/
theorem posAdj_short_of_real {L r s : ℕ} (hU : used L = true) (hL : 0 < L)
    (hr : r < L) (hs : s < L) (hwr : wt used r = 1) (hws : wt used s = 1)
    (h : posAdj L r s = true) : posAdj (sig used L) (sig used r) (sig used s) = true := by
  unfold posAdj at h ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | h
  · left
    rw [h]
    exact sig_succ_mod_w hU hL hwr hr
  · right
    rw [h]
    exact sig_succ_mod_w hU hL hws hs

theorem and_not_of {a b : Bool} (h : (!(a && b)) = true) : ¬(a = true ∧ b = true) := by
  rintro ⟨ha, hb⟩
  rw [ha, hb] at h
  simp at h

theorem not_of_and_not {a b : Bool} (h : ¬(a = true ∧ b = true)) : (!(a && b)) = true := by
  cases a <;> cases b <;> simp_all

/-! ## Positions of a labelled face -/

theorem labFace0_getElem (st : State) (n p : ℕ) :
    (labFace st (0, List.range n))[p]? = if p < n then some (some p) else none := by
  have hlab : labFace st (0, List.range n) = (List.range n).map some := by
    simp [labFace, labOfVert]
  rw [hlab, List.getElem?_map]
  by_cases hp : p < n
  · rw [if_pos hp]
    simp [hp]
  · rw [if_neg hp]
    simp [hp]

theorem pos2_some_iff {st : State} {fc : ℕ × List ℕ} {p q x y : ℕ} :
    pos2 st fc p q = some (x, y) ↔
      (labFace st fc)[p]? = some (some x) ∧ (labFace st fc)[q]? = some (some y) := by
  unfold pos2
  rcases hA : (labFace st fc)[p]? with _ | ⟨_ | a⟩ <;>
    rcases hB : (labFace st fc)[q]? with _ | ⟨_ | b⟩ <;> simp

theorem pos2_face0_of (st : State) {n p q : ℕ} (hp : p < n) (hq : q < n) :
    pos2 st (0, List.range n) p q = some (p, q) := by
  rw [pos2_some_iff, labFace0_getElem, labFace0_getElem, if_pos hp, if_pos hq]
  exact ⟨rfl, rfl⟩

/-- A face-zero pair of labels is a pair of positions. -/
theorem pos2_face0 (st : State) {n p q x y : ℕ}
    (h : pos2 st (0, List.range n) p q = some (x, y)) : x = p ∧ y = q ∧ p < n ∧ q < n := by
  obtain ⟨h1, h2⟩ := pos2_some_iff.mp h
  rw [labFace0_getElem] at h1 h2
  by_cases hp : p < n
  · by_cases hq : q < n
    · rw [if_pos hp] at h1
      rw [if_pos hq] at h2
      simp only [Option.some.injEq] at h1 h2
      exact ⟨h1.symm, h2.symm, hp, hq⟩
    · rw [if_neg hq] at h2
      simp at h2
  · rw [if_neg hp] at h1
    simp at h1

theorem map_getElem_inv (l : List (Option ℕ)) (f : ℕ → ℕ) {p x : ℕ}
    (h : (l.map (Option.map f))[p]? = some (some x)) :
    ∃ a, l[p]? = some (some a) ∧ f a = x := by
  rw [List.getElem?_map] at h
  cases hA : l[p]? with
  | none =>
    rw [hA] at h
    simp at h
  | some o =>
    rw [hA] at h
    cases o with
    | none => simp at h
    | some a =>
      refine ⟨a, rfl, ?_⟩
      simpa using h

/-- A cluster face of the shortened configuration reads the shortened labels of the real face. -/
theorem pos2_short_inv (P : Pair) (st : State) {fc : ℕ × List ℕ} (hs : fc.1 ≠ 0) {p q x y : ℕ}
    (h : pos2 (shortState used P.L st) fc p q = some (x, y)) :
    ∃ a b, pos2 st fc p q = some (a, b) ∧ shortLab used P.L a = x ∧ shortLab used P.L b = y := by
  obtain ⟨s, F⟩ := fc
  obtain ⟨h1, h2⟩ := pos2_some_iff.mp h
  rw [labFace_shortState (used := used) P.L st hs F] at h1 h2
  obtain ⟨a, ha, hax⟩ := map_getElem_inv _ _ h1
  obtain ⟨b, hb, hby⟩ := map_getElem_inv _ _ h2
  exact ⟨a, b, pos2_some_iff.mpr ⟨ha, hb⟩, hax, hby⟩

/-- The labels of a cluster face are used labels of the real state. -/
theorem pos2_D {P : Pair} {st : State} (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {fc : ℕ × List ℕ} (hs : fc.1 ≠ 0) {p q a b : ℕ} (h : pos2 st fc p q = some (a, b)) :
    (a < P.L → used a = true) ∧ (b < P.L → used b = true) := by
  obtain ⟨s, F⟩ := fc
  obtain ⟨h1, h2⟩ := pos2_some_iff.mp h
  exact ⟨entry_label hD hs h1, entry_label hD hs h2⟩

/-! ## Faces -/

theorem faceEntry_zero (P : Pair) : faceEntry P 0 = some (0, List.range P.L) :=
  faceList_zero P

theorem faceEntry_zero_short (P : Pair) :
    faceEntry (shortPair used P) 0 = some (0, List.range (sig used P.L)) :=
  faceList_zero (shortPair used P)

theorem faceEntry_short_succ (P : Pair) (m : ℕ) :
    faceEntry (shortPair used P) (m + 1) = faceEntry P (m + 1) :=
  faceList_short_succ P m

/-! ## The leaf L13 as a predicate on its data -/

/-- Build a true L13 leaf from its two faces and its two common labels. -/
theorem chkL13_of (P : Pair) (st : State) (i px py j qx qy : ℕ) (fi fj : ℕ × List ℕ)
    (x y : ℕ)
    (hd : distinctChk P i j = true) (hfi : faceEntry P i = some fi)
    (hfj : faceEntry P j = some fj)
    (hp1 : pos2 st fi px py = some (x, y)) (hp2 : pos2 st fj qx qy = some (x, y))
    (hne : x ≠ y)
    (hadj : ¬ (posAdj fi.2.length px py = true ∧ posAdj fj.2.length qx qy = true)) :
    chkL13 P st i px py j qx qy = true := by
  have hn : (!(posAdj fi.2.length px py && posAdj fj.2.length qx qy)) = true :=
    not_of_and_not hadj
  unfold chkL13
  rw [hd, Bool.true_and, hfi, hfj]
  dsimp only
  rw [hp1, hp2]
  dsimp only
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨rfl, rfl, hne⟩, hn⟩

/-- The data of a true L13 leaf. -/
theorem chkL13_elim (P : Pair) (st : State) (i px py j qx qy : ℕ)
    (h : chkL13 P st i px py j qx qy = true) :
    distinctChk P i j = true ∧ ∃ fi fj : ℕ × List ℕ, ∃ x y : ℕ,
      faceEntry P i = some fi ∧ faceEntry P j = some fj ∧
      pos2 st fi px py = some (x, y) ∧ pos2 st fj qx qy = some (x, y) ∧ x ≠ y ∧
      ¬ (posAdj fi.2.length px py = true ∧ posAdj fj.2.length qx qy = true) := by
  unfold chkL13 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hd, h⟩ := h
  refine ⟨hd, ?_⟩
  cases hfi : faceEntry P i with
  | none =>
    rw [hfi] at h
    simp at h
  | some fi =>
    cases hfj : faceEntry P j with
    | none =>
      rw [hfi, hfj] at h
      simp at h
    | some fj =>
      rw [hfi, hfj] at h
      dsimp only at h
      cases hp1 : pos2 st fi px py with
      | none =>
        rw [hp1] at h
        simp at h
      | some xy =>
        obtain ⟨x, y⟩ := xy
        cases hp2 : pos2 st fj qx qy with
        | none =>
          rw [hp1, hp2] at h
          simp at h
        | some xy' =>
          obtain ⟨x', y'⟩ := xy'
          rw [hp1, hp2] at h
          dsimp only at h
          rw [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hxx, hyy, hne⟩, hb⟩ := h
          rw [← hxx, ← hyy] at hp2
          exact ⟨fi, fj, x, y, rfl, rfl, hp1, hp2, hne, and_not_of hb⟩

/-! ## Leaf transfer for L13 -/

/-- **Leaf transfer for L13.** If the L13 leaf refutes the shortened configuration, then the real
configuration carries an L13 witness with the same two faces. A face-zero position of the
shortened configuration is replaced by its weight-one real preimage. -/
theorem chkL13_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hUL : used P.L = true)
    (hL : 0 < P.L) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) (i px py j qx qy : ℕ)
    (h : chkL13 (shortPair used P) (shortState used P.L st) i px py j qx qy = true) :
    ∃ px' py' qx' qy', chkL13 P st i px' py' j qx' qy' = true := by
  obtain ⟨hd, fi, fj, x, y, hfi, hfj, hp1, hp2, hne, hadj⟩ :=
    chkL13_elim _ _ _ _ _ _ _ _ h
  rw [distinctChk_short] at hd
  have hK : 0 < sig used P.L := sig_pos_of_len hL h0
  by_cases hi0 : i = 0
  · -- face zero is the first face; its positions are the real preimages of `px` and `py`
    subst hi0
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp [distinctChk_self] at hd
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hfi0 : fi = (0, List.range (sig used P.L)) := by
      rw [faceEntry_zero_short] at hfi
      exact (Option.some.inj hfi).symm
    subst hfi0
    obtain ⟨hx, hy, hpxK, hpyK⟩ := pos2_face0 _ hp1
    rw [hx, hy] at hp2 hne
    have hfjS : fj.1 ≠ 0 := by
      have hfj' : (faceList (shortPair used P))[m + 1]? = some fj := hfj
      exact faceList_side_ne0 hfj'
    have hfjR : faceEntry P (m + 1) = some fj := by
      rw [faceEntry_short_succ] at hfj
      exact hfj
    obtain ⟨u1, u2, hpr, hu1, hu2⟩ := pos2_short_inv P st hfjS hp2
    obtain ⟨hDu1, hDu2⟩ := pos2_D hD hfjS hpr
    obtain ⟨rx, hrxL, hwrx, hsrx⟩ := exists_pre P.L px hpxK
    obtain ⟨ry, hryL, hwry, hsry⟩ := exists_pre P.L py hpyK
    have e1 : rx = u1 := shortLab_inj_w (fun _ => hwrx) (fun hh => wt_of_used (hDu1 hh))
      (by rw [shortLab_of_lt hrxL, hsrx, hu1])
    have e2 : ry = u2 := shortLab_inj_w (fun _ => hwry) (fun hh => wt_of_used (hDu2 hh))
      (by rw [shortLab_of_lt hryL, hsry, hu2])
    rw [← e1, ← e2] at hpr
    refine ⟨rx, ry, qx, qy, chkL13_of P st 0 rx ry (m + 1) qx qy (0, List.range P.L) fj rx ry
      hd (faceEntry_zero P) hfjR (pos2_face0_of st hrxL hryL) hpr ?_ ?_⟩
    · intro hrr
      apply hne
      rw [← hsrx, ← hsry, hrr]
    · rintro ⟨h1, h2⟩
      apply hadj
      refine ⟨?_, h2⟩
      have h1' : posAdj P.L rx ry = true := by simpa using h1
      have h3 := posAdj_short_of_real hUL hL hrxL hryL hwrx hwry h1'
      rw [hsrx, hsry] at h3
      simpa using h3
  · by_cases hj0 : j = 0
    · -- face zero is the second face; its positions are the real preimages of `qx` and `qy`
      subst hj0
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      have hfj0 : fj = (0, List.range (sig used P.L)) := by
        rw [faceEntry_zero_short] at hfj
        exact (Option.some.inj hfj).symm
      subst hfj0
      obtain ⟨hx, hy, hqxK, hqyK⟩ := pos2_face0 _ hp2
      rw [hx, hy] at hp1 hne
      have hfiS : fi.1 ≠ 0 := by
        have hfi' : (faceList (shortPair used P))[n + 1]? = some fi := hfi
        exact faceList_side_ne0 hfi'
      have hfiR : faceEntry P (n + 1) = some fi := by
        rw [faceEntry_short_succ] at hfi
        exact hfi
      obtain ⟨u1, u2, hpr, hu1, hu2⟩ := pos2_short_inv P st hfiS hp1
      obtain ⟨hDu1, hDu2⟩ := pos2_D hD hfiS hpr
      obtain ⟨rx, hrxL, hwrx, hsrx⟩ := exists_pre P.L qx hqxK
      obtain ⟨ry, hryL, hwry, hsry⟩ := exists_pre P.L qy hqyK
      have e1 : rx = u1 := shortLab_inj_w (fun _ => hwrx) (fun hh => wt_of_used (hDu1 hh))
        (by rw [shortLab_of_lt hrxL, hsrx, hu1])
      have e2 : ry = u2 := shortLab_inj_w (fun _ => hwry) (fun hh => wt_of_used (hDu2 hh))
        (by rw [shortLab_of_lt hryL, hsry, hu2])
      rw [← e1, ← e2] at hpr
      refine ⟨px, py, rx, ry, chkL13_of P st (n + 1) px py 0 rx ry fi (0, List.range P.L) rx ry
        hd hfiR (faceEntry_zero P) hpr (pos2_face0_of st hrxL hryL) ?_ ?_⟩
      · intro hrr
        apply hne
        rw [← hsrx, ← hsry, hrr]
      · rintro ⟨h1, h2⟩
        apply hadj
        refine ⟨h1, ?_⟩
        have h2' : posAdj P.L rx ry = true := by simpa using h2
        have h3 := posAdj_short_of_real hUL hL hrxL hryL hwrx hwry h2'
        rw [hsrx, hsry] at h3
        simpa using h3
    · -- both faces are cluster faces: the positions and the labels are the shortened ones
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hfiS : fi.1 ≠ 0 := by
        have hfi' : (faceList (shortPair used P))[n + 1]? = some fi := hfi
        exact faceList_side_ne0 hfi'
      have hfjS : fj.1 ≠ 0 := by
        have hfj' : (faceList (shortPair used P))[m + 1]? = some fj := hfj
        exact faceList_side_ne0 hfj'
      have hfiR : faceEntry P (n + 1) = some fi := by
        rw [faceEntry_short_succ] at hfi
        exact hfi
      have hfjR : faceEntry P (m + 1) = some fj := by
        rw [faceEntry_short_succ] at hfj
        exact hfj
      obtain ⟨u1, u2, hpr1, hu1, hu2⟩ := pos2_short_inv P st hfiS hp1
      obtain ⟨v1, v2, hpr2, hv1, hv2⟩ := pos2_short_inv P st hfjS hp2
      obtain ⟨hDu1, hDu2⟩ := pos2_D hD hfiS hpr1
      obtain ⟨hDv1, hDv2⟩ := pos2_D hD hfjS hpr2
      have e1 : v1 = u1 := shortLab_inj_D hDv1 hDu1 (by rw [hv1, hu1])
      have e2 : v2 = u2 := shortLab_inj_D hDv2 hDu2 (by rw [hv2, hu2])
      rw [e1, e2] at hpr2
      refine ⟨px, py, qx, qy, chkL13_of P st (n + 1) px py (m + 1) qx qy fi fj u1 u2 hd hfiR
        hfjR hpr1 hpr2 ?_ hadj⟩
      intro hu
      apply hne
      rw [← hu1, ← hu2, hu]
