/-
Erdős Problem 64 for cubic planar graphs: soundness of the DL leaf and its transfer under shortening (Track LGI).
-/
module

public import Erdos64.Planar.HK.S3.LgiYDefs
public import Erdos64.Planar.HK.S3.TreeShortenL13

/-!
# The DL leaf

`chkDL P st i px py j qx qy k` (LgiYDefs.lean) is Lemma 1.3 for two cluster faces `i`, `j` whose real faces differ
because of their labels.

* `dlDist_real`, `dlDist_realW`: face `j` is complete and the label `z` at position `k` of face `i` is not a label of
  face `j`. If the two real faces were equal, the real vertex of `z` would be at some position `q` of face `j`. That
  position has a label `y` (face `j` is complete), so the real vertices of `z` and `y` are equal, and `z = y` by the
  injectivity part of `Good`. Then `z` is a label of face `j`, a contradiction.
* `lgi_l13_core`, `lgi_l13_coreW`: the L13 argument of `l13_sound` from the distinctness of the two real faces.
* `dl_sound`, `dl_soundW`: the DL leaf on the two kinds of realization.
* `Shorten.chkDL_transfer`: a DL leaf of the shortened configuration is a DL leaf of the real configuration, with the
  same witness (both faces are cluster faces).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## The L13 part as a predicate on its data -/

/-- Build a true L13 part from its two faces and its two common labels. -/
theorem l13Part_of (P : Pair) (st : State) (i px py j qx qy : ℕ) (fi fj : ℕ × List ℕ) (x y : ℕ)
    (hfi : faceEntry P i = some fi) (hfj : faceEntry P j = some fj)
    (hp1 : pos2 st fi px py = some (x, y)) (hp2 : pos2 st fj qx qy = some (x, y)) (hne : x ≠ y)
    (hadj : ¬ (posAdj fi.2.length px py = true ∧ posAdj fj.2.length qx qy = true)) :
    l13Part P st i px py j qx qy = true := by
  have hn : (!(posAdj fi.2.length px py && posAdj fj.2.length qx qy)) = true :=
    not_of_and_not hadj
  unfold l13Part
  rw [hfi, hfj]
  dsimp only
  rw [hp1, hp2]
  dsimp only
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨rfl, rfl, hne⟩, hn⟩

/-- The data of a true L13 part. -/
theorem l13Part_elim (P : Pair) (st : State) (i px py j qx qy : ℕ)
    (h : l13Part P st i px py j qx qy = true) :
    ∃ fi fj : ℕ × List ℕ, ∃ x y : ℕ,
      faceEntry P i = some fi ∧ faceEntry P j = some fj ∧
      pos2 st fi px py = some (x, y) ∧ pos2 st fj qx qy = some (x, y) ∧ x ≠ y ∧
      ¬ (posAdj fi.2.length px py = true ∧ posAdj fj.2.length qx qy = true) := by
  unfold l13Part at h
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

/-- The two face indices of a true `dlDist` are not `0`. -/
theorem dlDist_ne {P : Pair} {st : State} {i j k : ℕ} (h : dlDist P st i j k = true) :
    i ≠ 0 ∧ j ≠ 0 := by
  unfold dlDist at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2⟩

/-- The data of a true `dlDist`: face `j` is complete, and the label `z` at position `k` of face `i` is not a label
of face `j`. -/
theorem dlDist_elim {P : Pair} {st : State} {i j k : ℕ} (h : dlDist P st i j k = true) :
    ∃ si Fi sj Fj z, faceEntry P i = some (si, Fi) ∧ faceEntry P j = some (sj, Fj) ∧
      (labFace st (sj, Fj)).all (fun o => o.isSome) = true ∧
      (labFace st (si, Fi))[k]? = some (some z) ∧ some z ∉ labFace st (sj, Fj) := by
  unfold dlDist at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  rcases hfi : faceEntry P i with _ | ⟨si, Fi⟩
  · rw [hfi] at h
    simp at h
  rcases hfj : faceEntry P j with _ | ⟨sj, Fj⟩
  · rw [hfi, hfj] at h
    simp at h
  rw [hfi, hfj] at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hall, hz⟩ := h
  rcases hzk : (labFace st (si, Fi))[k]? with _ | ⟨_ | z⟩
  · rw [hzk] at hz
    simp at hz
  · rw [hzk] at hz
    simp at hz
  rw [hzk] at hz
  dsimp only at hz
  refine ⟨si, Fi, sj, Fj, z, by first | rfl | exact hfi, by first | rfl | exact hfj, hall,
    by first | rfl | exact hzk, ?_⟩
  intro hm
  have hc : (labFace st (sj, Fj)).contains (some z) = true := List.contains_iff_mem.2 hm
  rw [hc] at hz
  exact absurd hz (by decide)

/-- A position of a complete labelled face has a label. -/
theorem complete_getElem {st : State} {fc : ℕ × List ℕ}
    (hall : (labFace st fc).all (fun o => o.isSome) = true) {q : ℕ} (hq : q < fc.2.length) :
    ∃ y, (labFace st fc)[q]? = some (some y) := by
  have hlen : q < (labFace st fc).length := by
    simp only [labFace, List.length_map]
    exact hq
  obtain ⟨o, ho⟩ : ∃ o, (labFace st fc)[q]? = some o := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hos : o.isSome = true := List.all_eq_true.1 hall o (List.mem_of_getElem? ho)
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hos
  exact ⟨y, ho⟩

/-! ## Soundness on `Realization` -/

/-- **Distinct by labels.** -/
theorem dlDist_real {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i j k : ℕ} (h : dlDist P st i j k = true) :
    H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr j) := by
  obtain ⟨si, Fi, sj, Fj, z, hfi, hfj, hall, hzk, hnz⟩ := dlDist_elim h
  intro heq
  have hfi' : (faceList P)[i]? = some (si, Fi) := hfi
  have hfj' : (faceList P)[j]? = some (sj, Fj) := hfj
  have hk : k < Fi.length := lt_of_labFace hzk
  have hfz := labAt_real Rl hG hfi' hk hzk
  have hzL := lab_mem Rl hfi' hzk
  have hmem : Rl.R z ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr j)) := by
    have := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr i) k
    rw [hfz, heq] at this
    exact this
  obtain ⟨q, hq, hqz⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr j) (Rl.R z)).1 hmem
  rw [Rl.hlen j sj Fj hfj'] at hq
  obtain ⟨y, hy⟩ := complete_getElem hall (fc := (sj, Fj)) hq
  have hfy := labAt_real Rl hG hfj' hq hy
  have hyL := lab_mem Rl hfj' hy
  have hzy : z = y := hG.2.2 z y hzL hyL (hqz.symm.trans hfy)
  subst hzy
  exact hnz (List.mem_of_getElem? hy)

/-- The L13 argument from the distinctness of the two real faces. -/
theorem lgi_l13_core {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i px py j qx qy : ℕ}
    (hFG : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr j))
    (h : l13Part P st i px py j qx qy = true) : False := by
  obtain ⟨⟨si, Fi⟩, ⟨sj, Fj⟩, x, y, hfi, hfj, hpi, hpj, hxy, hnot⟩ :=
    l13Part_elim _ _ _ _ _ _ _ _ h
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
  exact hnot ⟨hA, hB⟩

/-- **The DL leaf on `Realization`.** -/
theorem dl_sound {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {i px py j qx qy k : ℕ}
    (h : chkDL P st i px py j qx qy k = true) : False := by
  unfold chkDL at h
  rw [Bool.and_eq_true] at h
  exact lgi_l13_core Rl hG (dlDist_real Rl hG h.1) h.2

/-! ## Soundness on `RealizationW` -/

/-- **Distinct by labels**, on the W path. -/
theorem dlDist_realW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : RealizationW H P f)
    {st : State} (hG : GoodW Rl st) {i j k : ℕ} (h : dlDist P st i j k = true) :
    H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr j) := by
  obtain ⟨si, Fi, sj, Fj, z, hfi, hfj, hall, hzk, hnz⟩ := dlDist_elim h
  intro heq
  have hfi' : (faceList P)[i]? = some (si, Fi) := hfi
  have hfj' : (faceList P)[j]? = some (sj, Fj) := hfj
  have hk : k < Fi.length := lt_of_labFace hzk
  have hfz := labAt_realW Rl hG hfi' hk hzk
  have hzL := lab_memW Rl hfi' hzk
  have hmem : Rl.R z ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr j)) := by
    have := H.ρ.fvert_mem_faceVerts_ex (Rl.Dr i) k
    rw [hfz, heq] at this
    exact this
  obtain ⟨q, hq, hqz⟩ := (H.ρ.mem_faceVerts_iff_exists (Rl.Dr j) (Rl.R z)).1 hmem
  rw [Rl.hlen j sj Fj hfj'] at hq
  obtain ⟨y, hy⟩ := complete_getElem hall (fc := (sj, Fj)) hq
  have hfy := labAt_realW Rl hG hfj' hq hy
  have hyL := lab_memW Rl hfj' hy
  have hzy : z = y := hG.2.2 z y hzL hyL (hqz.symm.trans hfy)
  subst hzy
  exact hnz (List.mem_of_getElem? hy)

/-- The L13 argument from the distinctness of the two real faces, on the W path. Face `j` is a cluster face, so it
is normal. -/
theorem lgi_l13_coreW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : RealizationW H P f)
    {st : State} (hG : GoodW Rl st) {i px py j qx qy : ℕ} (hj0 : j ≠ 0)
    (hFG : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr j))
    (h : l13Part P st i px py j qx qy = true) : False := by
  obtain ⟨⟨si, Fi⟩, ⟨sj, Fj⟩, x, y, hfi, hfj, hpi, hpj, hxy, hnot⟩ :=
    l13Part_elim _ _ _ _ _ _ _ _ h
  have hfi' : (faceList P)[i]? = some (si, Fi) := hfi
  have hfj' : (faceList P)[j]? = some (sj, Fj) := hfj
  have hsj : sj ≠ 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact faceList_side_ne0 hfj'
  obtain ⟨hx1, hy1⟩ := pos2_spec hpi
  obtain ⟨hx2, hy2⟩ := pos2_spec hpj
  have hpx : px < Fi.length := lt_of_labFace hx1
  have hpy : py < Fi.length := lt_of_labFace hy1
  have hqx : qx < Fj.length := lt_of_labFace hx2
  have hqy : qy < Fj.length := lt_of_labFace hy2
  have hfx := labAt_realW Rl hG hfi' hpx hx1
  have hfy := labAt_realW Rl hG hfi' hpy hy1
  have hgx := labAt_realW Rl hG hfj' hqx hx2
  have hgy := labAt_realW Rl hG hfj' hqy hy2
  have hxL := lab_memW Rl hfi' hx1
  have hyL := lab_memW Rl hfi' hy1
  have hne : Rl.R x ≠ Rl.R y := fun he => hxy (hG.2.2 x y hxL hyL he)
  have hnj : H.Normal (H.ρ.face (Rl.Dr j)) := by
    apply H.normal_of_faceLen_le
    rw [Rl.hlen j sj Fj hfj']
    exact Rl.hnormS j sj Fj hfj' hsj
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
  exact hnot ⟨hA, hB⟩

/-- **The DL leaf on `RealizationW`.** -/
theorem dl_soundW {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : RealizationW H P f)
    {st : State} (hG : GoodW Rl st) {i px py j qx qy k : ℕ}
    (h : chkDL P st i px py j qx qy k = true) : False := by
  unfold chkDL at h
  rw [Bool.and_eq_true] at h
  exact lgi_l13_coreW Rl hG (dlDist_ne h.1).2 (dlDist_realW Rl hG h.1) h.2

/-! ## Transfer under shortening -/

namespace Shorten

variable {used : ℕ → Bool}

/-- `dlDist` transfers from the shortened configuration to the real one, with the same witness. -/
theorem dlDist_transfer (P : Pair) (st : State) {i j k : ℕ}
    (h : dlDist (shortPair used P) (shortState used P.L st) i j k = true) :
    dlDist P st i j k = true := by
  obtain ⟨hi0, hj0⟩ := dlDist_ne h
  obtain ⟨si, Fi, sj, Fj, z', hfi, hfj, hall, hzk, hnz⟩ := dlDist_elim h
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hsi : si ≠ 0 := by
    have hfi' : (faceList (shortPair used P))[n + 1]? = some (si, Fi) := hfi
    exact faceList_side_ne0 hfi'
  have hsj : sj ≠ 0 := by
    have hfj' : (faceList (shortPair used P))[m + 1]? = some (sj, Fj) := hfj
    exact faceList_side_ne0 hfj'
  have hfiR : faceEntry P (n + 1) = some (si, Fi) := by
    rw [faceEntry_short_succ] at hfi
    exact hfi
  have hfjR : faceEntry P (m + 1) = some (sj, Fj) := by
    rw [faceEntry_short_succ] at hfj
    exact hfj
  rw [labFace_shortState (used := used) P.L st hsj Fj] at hall hnz
  rw [labFace_shortState (used := used) P.L st hsi Fi] at hzk
  obtain ⟨z, hz, hzz⟩ := map_getElem_inv _ _ hzk
  have hall' : (labFace st (sj, Fj)).all (fun o => o.isSome) = true := by
    rw [List.all_map] at hall
    have hfun : ((fun o : Option ℕ => o.isSome) ∘ Option.map (shortLab used P.L)) =
        (fun o : Option ℕ => o.isSome) := by
      funext o
      cases o <;> rfl
    rw [hfun] at hall
    exact hall
  have hnz' : some z ∉ labFace st (sj, Fj) := by
    intro hm
    apply hnz
    rw [← hzz]
    exact List.mem_map.2 ⟨some z, hm, rfl⟩
  have hc : (labFace st (sj, Fj)).contains (some z) = false := by
    cases hc : (labFace st (sj, Fj)).contains (some z) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.1 hc) hnz'
  unfold dlDist
  rw [hfiR, hfjR]
  dsimp only
  rw [hz]
  dsimp only
  simp [hall', hnz']

/-- The L13 part transfers for two cluster faces, with the same positions. -/
theorem l13Part_transfer (P : Pair) (st : State) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {i px py j qx qy : ℕ} (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (h : l13Part (shortPair used P) (shortState used P.L st) i px py j qx qy = true) :
    l13Part P st i px py j qx qy = true := by
  obtain ⟨fi, fj, x, y, hfi, hfj, hp1, hp2, hne, hadj⟩ := l13Part_elim _ _ _ _ _ _ _ _ h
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
  refine l13Part_of P st (n + 1) px py (m + 1) qx qy fi fj u1 u2 hfiR hfjR hpr1 hpr2 ?_ hadj
  intro hu
  apply hne
  rw [← hu1, ← hu2, hu]

/-- **Leaf transfer for DL**, with the same witness. -/
theorem chkDL_transfer (P : Pair) (st : State) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {i px py j qx qy k : ℕ}
    (h : chkDL (shortPair used P) (shortState used P.L st) i px py j qx qy k = true) :
    chkDL P st i px py j qx qy k = true := by
  unfold chkDL at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hd := dlDist_transfer P st h1
  obtain ⟨hi0, hj0⟩ := dlDist_ne hd
  exact ⟨hd, l13Part_transfer P st hD hi0 hj0 h2⟩

end Shorten

#print axioms dl_sound
#print axioms dl_soundW
#print axioms Shorten.chkDL_transfer

end Erdos64.Planar.HK.S3.Tree
