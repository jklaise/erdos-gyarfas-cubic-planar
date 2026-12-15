/-
Erdős Problem 64 for cubic planar graphs: LcSound, the true chord of an adjacent UNC pair is one of the chord
options (agent R3P, 2026-12-11): its two edges are free in the base model.
-/
module

public import Erdos64.Planar.L9.LcFreeT1

/-!
# The true chord is a chord option

* `prep_facts`: the base state of `lmPrep` is sound, the UNC pairs have no common class, and `pre.free = freeOf`.
* `no_common`: an empty `commonC` means no common class.
* `mem_freeOf`: the membership test of `freeOf`.
* `true_free`: for two faces without common class whose real faces share the edge at positions `kk` (face `i`) and
  `mm` (face `j`), the edge of face `i` at `kk` is free.
* `true_chord_mem`: the true chord is in `chordsOf`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **What `lmPrep` gives for the chords.** -/
theorem prep_facts (Rl : LmReal H m) (hwx : lmWX m = true) (hwb : lmWB m = true) {pre : Prep}
    (hp : lmPrep m = some pre) :
    LSInv Rl pre.st ∧ (∀ q ∈ m.order, commonC m pre.st q.1 q.2 = []) ∧ pre.free = freeOf m pre.st := by
  obtain ⟨st0, unc, hst0, hfold, -, horder⟩ := prep_spec hp
  have h0 : LSInv Rl st0 :=
    mergeAll_inv Rl hwb m.forced (initLS m) st0 (fun p hp => hp) (initLS_inv Rl hwx) hst0
  have hrel0 : st0.rel = [] := mergeAll_rel m.forced (initLS m) st0 hst0
  have hsame := foldl_st_same (stepF m) ?_ (prsOf m) (some (st0, [])) pre.st unc hfold
  · obtain ⟨st, u, hacc, e1, e2, e3⟩ := hsame
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨-, R2, -, -, -⟩ := fold_cls (m := m) st0 (prsOf m) st0 [] pre.st unc (fun q hq => hq) rfl
      (by rw [hrel0]; simp) (by simp) hfold
    refine ⟨h0.of_eq e1 e2 e3, fun q hq => ?_, prep_free hp⟩
    rw [commonC_eq e1]
    exact R2 q (horder q hq)
  · intro acc q
    rcases acc with _ | ⟨st, u⟩
    · exact Or.inl rfl
    · rcases hs : stepF m (some (st, u)) q with _ | ⟨st', u'⟩
      · exact Or.inl rfl
      · rcases stepF_cases hs with ⟨_, _, _, _, _, hst, -⟩ | ⟨_, _, hst, -⟩ | ⟨_, hst, -⟩
        all_goals (right; exact ⟨st, u, st', u', rfl, rfl, by rw [hst], by rw [hst], by rw [hst]⟩)

theorem no_common {st : LS} {i j : ℕ} (h : commonC m st i j = []) (c : ℕ) (hi : c ∈ classesOf m st i)
    (hj : c ∈ classesOf m st j) : False := by
  have hc : c ∈ commonC m st i j := by
    unfold commonC
    dsimp only
    exact List.mem_filter.2 ⟨mem_dedupN.2 hj, List.contains_iff_mem.2 hi⟩
  rw [h] at hc
  exact List.not_mem_nil hc

theorem mem_classesOf_of {st : LS} {i x : ℕ} (hx : x ∈ m.faces.getD i []) : gR st x ∈ classesOf m st i :=
  List.mem_map.2 ⟨x, hx, rfl⟩

theorem classesOf_length (st : LS) (i : ℕ) : (classesOf m st i).length = (m.faces.getD i []).length := by
  unfold classesOf faceAt
  rw [List.length_map]

theorem classesOf_getD (st : LS) {i k : ℕ} (hk : k < (m.faces.getD i []).length) :
    (classesOf m st i).getD k 0 = gR st ((m.faces.getD i []).getD k 0) := by
  unfold classesOf faceAt
  exact getD_map_lt hk

/-- The class edge at position `k` of face `i`. -/
theorem edgesOf_classes (st : LS) (i : ℕ) :
    edgesOf (classesOf m st i) = (List.range (m.faces.getD i []).length).map fun k =>
      ordP ((classesOf m st i).getD k 0)
        ((classesOf m st i).getD ((k + 1) % (m.faces.getD i []).length) 0) := by
  unfold edgesOf
  rw [classesOf_length]

/-- **The true edge of face `i` is free.** -/
theorem true_free (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) {st : LS} (hst : LSInv Rl st)
    {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length) (hij : i ≠ j)
    (hnc : ∀ c, c ∈ classesOf m st i → c ∈ classesOf m st j → False)
    {kk mm : ℕ} (hk : kk < (m.faces.getD i []).length) (hm : mm < (m.faces.getD j []).length)
    (e1 : Rl.psi ((m.faces.getD i []).getD kk 0) =
      Rl.psi ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0))
    (e2 : Rl.psi ((m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0) =
      Rl.psi ((m.faces.getD j []).getD mm 0)) :
    ((m.faces.getD i []).getD kk 0, (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0) ∈
      (freeOf m st).getD i [] := by
  have hl := Rl.hlen i hi
  have hk1 : (kk + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  have ha0 := lab_lt hwb (getD_mem_of_lt hk)
  have ha1 := lab_lt hwb (getD_mem_of_lt hk1)
  -- the real edge and its two faces
  have hεi := face_edge Rl hi hk
  have hεj : s(Rl.psi ((m.faces.getD i []).getD kk 0),
      Rl.psi ((m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0)) ∈
      H.ρ.faceEdges (H.ρ.face (Rl.Df j)) := by
    rw [e1, e2, Sym2.eq_swap]
    exact face_edge Rl hj hm
  have hne := face_ne Rl hi hj hij
  have three : ∀ C : H.ρ.Face, s(Rl.psi ((m.faces.getD i []).getD kk 0),
      Rl.psi ((m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0)) ∈ H.ρ.faceEdges C →
      C = H.ρ.face (Rl.Df i) ∨ C = H.ρ.face (Rl.Df j) := fun C hC => edge_two_faces hεi hεj hC hne
  unfold freeOf
  dsimp only
  rw [getD_range_map _ hi]
  try dsimp only
  rw [List.mem_filter]
  refine ⟨List.mem_map.2 ⟨kk, List.mem_range.2 hk, rfl⟩, ?_⟩
  try dsimp only
  rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · -- the class edge occurs once
    apply len_filter_flat_one (fun i' => edgesOf (classesOf m st i')) _ m.faces.length hi
    · try dsimp only
      rw [edgesOf_classes]
      apply len_filter_map_one _ _ _ hk
      · try dsimp only
        rw [beq_iff_eq, classesOf_getD st hk, classesOf_getD st hk1]
      · intro k' hk' hq
        try dsimp only at hq
        rw [beq_iff_eq] at hq
        have hk'1 : (k' + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
        rw [classesOf_getD st hk', classesOf_getD st hk'1] at hq
        have hs := sym2_of_ordP hst (lab_lt hwb (getD_mem_of_lt hk')) (lab_lt hwb (getD_mem_of_lt hk'1)) ha0 ha1 hq
        exact face_pos_eq Rl hi hk' hk hs
    · intro i' hi' hne'
      try dsimp only
      rw [edgesOf_classes]
      apply len_filter_map_zero
      intro k' hk'
      try dsimp only
      rw [Bool.eq_false_iff]
      intro hq
      rw [beq_iff_eq] at hq
      have hk'1 : (k' + 1) % (m.faces.getD i' []).length < (m.faces.getD i' []).length :=
        Nat.mod_lt _ (by omega)
      rw [classesOf_getD st hk', classesOf_getD st hk'1] at hq
      have hx := getD_mem_of_lt hk'
      have hy := getD_mem_of_lt hk'1
      by_cases hij' : i' = j
      · have hxj : (m.faces.getD i' []).getD k' 0 ∈ m.faces.getD j [] := hij' ▸ hx
        refine hnc (gR st ((m.faces.getD i' []).getD k' 0)) ?_ (mem_classesOf_of hxj)
        rcases ordP_eq hq with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]
          exact mem_classesOf_of (getD_mem_of_lt hk)
        · rw [h1]
          exact mem_classesOf_of (getD_mem_of_lt hk1)
      · have hs := sym2_of_ordP hst (lab_lt hwb hx) (lab_lt hwb hy) ha0 ha1 hq
        have hC := face_edge Rl hi' hk'
        rw [hs] at hC
        rcases three _ hC with h | h
        · exact face_ne Rl hi' hi hne' h
        · exact face_ne Rl hi' hj hij' h
  · -- not an f-edge
    rw [Bool.eq_false_iff]
    intro hc
    rw [List.contains_iff_mem, List.mem_map] at hc
    obtain ⟨⟨f1, f2⟩, hf, hfe⟩ := hc
    obtain ⟨hf1, hf2⟩ := fedge_lt hwf hwb hf
    have hs := sym2_of_ordP hst hf1 hf2 ha0 ha1 hfe
    have hC := fedge_edge Rl hwf hf
    rw [hs] at hC
    rcases three _ hC with h | h
    · exact Rl.hdistf i hi h.symm
    · exact Rl.hdistf j hj h.symm

/-- **The true chord is a chord option.** -/
theorem true_chord_mem (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) {pre : Prep}
    (hst : LSInv Rl pre.st) (hfree : pre.free = freeOf m pre.st)
    {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length) (hij : i ≠ j)
    (hcom : commonC m pre.st i j = [])
    {kk mm : ℕ} (hk : kk < (m.faces.getD i []).length) (hm : mm < (m.faces.getD j []).length)
    (e1 : Rl.psi ((m.faces.getD i []).getD kk 0) =
      Rl.psi ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0))
    (e2 : Rl.psi ((m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0) =
      Rl.psi ((m.faces.getD j []).getD mm 0)) :
    (((m.faces.getD i []).getD kk 0, (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0),
      ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0, (m.faces.getD j []).getD mm 0)) ∈
      chordsOf pre i j := by
  have ha := true_free Rl hwf hwb hst hi hj hij (no_common hcom) hk hm e1 e2
  have hb := true_free Rl hwf hwb hst hj hi (Ne.symm hij) (fun c hcj hci => no_common hcom c hci hcj) hm hk
    e2.symm e1.symm
  rw [← hfree] at ha hb
  simp only [chordsOf, List.mem_flatMap]
  exact ⟨_, ha, _, hb, by simp⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.prep_facts
#print axioms Erdos64.Planar.L9.true_chord_mem
