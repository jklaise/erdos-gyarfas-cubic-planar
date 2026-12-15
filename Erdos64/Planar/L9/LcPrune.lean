/-
Erdős Problem 64 for cubic planar graphs: LcSound, the witness prune (agent R3P, 2026-12-11): the witness cycle of
the model is a cycle of class edges of the base model; if its classes are distinct and at most one of them holds a
candidate label, its images are distinct, so it is a cycle of `G` with its length in U7.
-/
module

public import Erdos64.Planar.L9.LcLeaf1

/-!
# The witness prune

* `prep_wit`, `prep_cand`: the witness check and the candidate lists of `lmPrep`.
* `tagEdge_real`: a tagged class edge of the base model is an edge of `G` between face-label classes.
* `two_le_filter`: two distinct elements with the property give a filter of length at least 2.
* `prune_false`: property (C) of the tree induction.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem prep_wit {pre : Prep} (hp : lmPrep m = some pre) :
    m.wit.isEmpty = true ∨ ∀ k < m.wit.length, ∃ t ∈ tagEdges m pre.st,
      t.1 = ordP (gR pre.st (m.wit.getD k 0)) (gR pre.st (m.wit.getD ((k + 1) % m.wit.length) 0)) := by
  unfold lmPrep at hp
  split at hp
  · cases hp
  · dsimp only at hp
    split at hp
    · cases hp
    · split_ifs at hp with hc
      cases hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
        beq_iff_eq] at hc
      exact hc.2

theorem prep_cand {pre : Prep} (hp : lmPrep m = some pre) :
    pre.cand = (List.range (m.order.length + 1)).map fun k =>
      (m.order.drop k).flatMap fun p =>
        ((pre.free.getD p.1 []) ++ (pre.free.getD p.2 [])).flatMap fun ab => [ab.1, ab.2] := by
  unfold lmPrep at hp
  split at hp
  · cases hp
  · dsimp only at hp
    split at hp
    · cases hp
    · split_ifs at hp
      cases hp
      rfl

theorem cand_getD {pre : Prep} (hp : lmPrep m = some pre) (k : ℕ) :
    pre.cand.getD k [] = (m.order.drop k).flatMap fun p =>
      ((pre.free.getD p.1 []) ++ (pre.free.getD p.2 [])).flatMap fun ab => [ab.1, ab.2] := by
  rw [prep_cand hp]
  rcases Nat.lt_or_ge k (m.order.length + 1) with h | h
  · exact getD_range_map _ h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.drop_eq_nil_of_le (by omega)]
    rfl

/-- **A tagged class edge of the base model is an edge of `G` between classes with face labels.** -/
theorem tagEdge_real (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {st : LS} (hst : LSInv Rl st) {a b : ℕ} (ha : a < m.nl) (hb : b < m.nl) {t : (ℕ × ℕ) × ℕ}
    (ht : t ∈ tagEdges m st) (he : t.1 = ordP (gR st a) (gR st b)) :
    (∃ i < m.faces.length, ∃ x ∈ m.faces.getD i [], gR st x = gR st a) ∧
      (∃ i < m.faces.length, ∃ y ∈ m.faces.getD i [], gR st y = gR st b) ∧ G.Adj (Rl.psi a) (Rl.psi b) := by
  unfold tagEdges at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.1 ht
    have hi' := List.mem_range.1 hi
    obtain ⟨e, hee, rfl⟩ := List.mem_map.1 ht
    rw [edgesOf_classes] at hee
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hee
    have hq' := List.mem_range.1 hq
    have hq1 : (q + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
    rw [classesOf_getD st hq', classesOf_getD st hq1] at he
    have hx := getD_mem_of_lt hq'
    have hy := getD_mem_of_lt hq1
    have hs := sym2_of_ordP hst (lab_lt hwb hx) (lab_lt hwb hy) ha hb he
    have hedge := face_edge Rl hi' hq'
    rw [hs] at hedge
    refine ⟨?_, ?_, adj_of_faceEdge hedge⟩
    · rcases ordP_eq he with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ⟨i, hi', _, hx, h1⟩
      · exact ⟨i, hi', _, hy, h2⟩
    · rcases ordP_eq he with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact ⟨i, hi', _, hy, h2⟩
      · exact ⟨i, hi', _, hx, h1⟩
  · obtain ⟨⟨f1, f2⟩, hf, rfl⟩ := List.mem_map.1 ht
    obtain ⟨l1, l2⟩ := fedge_lt hwf hwb hf
    have hs := sym2_of_ordP hst l1 l2 ha hb he
    have hedge := fedge_edge Rl hwf hf
    rw [hs] at hedge
    obtain ⟨p, hp, hp1, q, hq, hq1, -⟩ := (lmWF_parts hwf).2.2 _ hf
    have hp1' : p.1 = f1 := hp1
    have hq1' : q.1 = f2 := hq1
    obtain ⟨i1, hi1, hm1⟩ := lmWC_face hwc (x := f1) (p := p.2) (by rw [← hp1']; exact hp)
    obtain ⟨i2, hi2, hm2⟩ := lmWC_face hwc (x := f2) (p := q.2) (by rw [← hq1']; exact hq)
    refine ⟨?_, ?_, adj_of_faceEdge hedge⟩
    · rcases ordP_eq he with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ⟨i1, hi1, _, hm1, h1⟩
      · exact ⟨i2, hi2, _, hm2, h2⟩
    · rcases ordP_eq he with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact ⟨i2, hi2, _, hm2, h2⟩
      · exact ⟨i1, hi1, _, hm1, h1⟩

theorem two_le_filter {l : List ℕ} {p : ℕ → Bool} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hpa : p a = true) (hpb : p b = true) : 2 ≤ (l.filter p).length := by
  have ha' : a ∈ l.filter p := List.mem_filter.2 ⟨ha, hpa⟩
  have hb' : b ∈ l.filter p := List.mem_filter.2 ⟨hb, hpb⟩
  rcases hl : l.filter p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · rw [hl] at ha'
    exact absurd ha' List.not_mem_nil
  · rw [hl, List.mem_singleton] at ha' hb'
    exact absurd (ha'.trans hb'.symm) hab
  · simp

/-- A label of face `i` at a common vertex of the faces of a pending pair is a candidate. -/
theorem cand_of_common (Rl : LmReal H m) (hwf : lmWF m = true) (hwx : lmWX m = true) (hwb : lmWB m = true)
    {pre : Prep} (hp : lmPrep m = some pre) {k : ℕ} {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length)
    (hij : i ≠ j) (hpend : (min i j, max i j) ∈ m.order.drop k) {x y : ℕ} (hx : x ∈ m.faces.getD i [])
    (hy : y ∈ m.faces.getD j []) (hxy : Rl.psi x = Rl.psi y) : x ∈ pre.cand.getD k [] := by
  obtain ⟨hst, hcomAll, hfree⟩ := prep_facts Rl hwx hwb hp
  have hmo : (min i j, max i j) ∈ m.order := List.mem_of_mem_drop hpend
  have hcom := hcomAll _ hmo
  have hnc : ∀ c, c ∈ classesOf m pre.st i → c ∈ classesOf m pre.st j → False := by
    intro c h1 h2
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hcom
      exact no_common hcom c h1 h2
    · rw [min_eq_right h.le, max_eq_left h.le] at hcom
      exact no_common hcom c h2 h1
  have hadj := adj_of_common Rl hi hj hij hx hy hxy
  obtain ⟨kk, mm, hk, hm, e1, e2, hcv⟩ := true_chord Rl hi hj hij hadj
  have hfr := true_free Rl hwf hwb hst hi hj hij hnc hk hm e1 e2
  rw [← hfree] at hfr
  have hk1 : (kk + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  have hxe : x = (m.faces.getD i []).getD kk 0 ∨
      x = (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0 := by
    rcases hcv _ (psi_mem_face Rl hi hx) (by rw [hxy]; exact psi_mem_face Rl hj hy) with e | e
    · exact Or.inl (same_face Rl hi hx (getD_mem_of_lt hk) e)
    · exact Or.inr (same_face Rl hi hx (getD_mem_of_lt hk1) e)
  rw [cand_getD hp, List.mem_flatMap]
  refine ⟨_, hpend, ?_⟩
  try dsimp only
  rw [List.mem_flatMap]
  refine ⟨((m.faces.getD i []).getD kk 0, (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0),
    ?_, ?_⟩
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · rw [min_eq_left h.le]
      exact List.mem_append_left _ hfr
    · rw [max_eq_left h.le]
      exact List.mem_append_right _ hfr
  · rcases hxe with rfl | rfl <;> simp

/-- **Property (C): the witness prune fails.** -/
theorem prune_false (Rl : LmReal H m) (hwf : lmWF m = true) (hwx : lmWX m = true) (hwb : lmWB m = true)
    (hwc : lmWC m = true) {pre : Prep} (hp : lmPrep m = some pre) {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hX : XInv m pre s) : witPruneP m pre s k = false := by
  rw [Bool.eq_false_iff]
  intro hw
  unfold witPruneP at hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hne, hu7⟩, hnd⟩, hlt⟩ := hw
  obtain ⟨hst, -, -⟩ := prep_facts Rl hwx hwb hp
  have hwit : ∀ q < m.wit.length, ∃ t ∈ tagEdges m pre.st,
      t.1 = ordP (gR pre.st (m.wit.getD q 0)) (gR pre.st (m.wit.getD ((q + 1) % m.wit.length) 0)) := by
    rcases prep_wit hp with he | hw
    · rw [he] at hne
      cases hne
    · exact hw
  have hwl : ∀ q < m.wit.length, m.wit.getD q 0 < m.nl := by
    intro q hq
    unfold lmWB at hwb
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwb
    exact hwb.2 _ (getD_mem_of_lt hq)
  have hL7 := inU7_mem hu7
  have hL4 : 4 ≤ m.wit.length := by
    unfold HK.U7 at hL7
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL7
    omega
  have hL0 : 0 < m.wit.length := by omega
  have hmod : ∀ q < m.wit.length, (q + 1) % m.wit.length < m.wit.length := fun q _ => Nat.mod_lt _ hL0
  -- each witness label: a face label in its base class, and the edge to the next one
  have hreal : ∀ q < m.wit.length,
      (∃ i < m.faces.length, ∃ x ∈ m.faces.getD i [], gR pre.st x = gR pre.st (m.wit.getD q 0)) ∧
        G.Adj (Rl.psi (m.wit.getD q 0)) (Rl.psi (m.wit.getD ((q + 1) % m.wit.length) 0)) := by
    intro q hq
    obtain ⟨t, ht, he⟩ := hwit q hq
    obtain ⟨h1, -, h3⟩ := tagEdge_real Rl hwf hwb hwc hst (hwl q hq) (hwl _ (hmod q hq)) ht he
    exact ⟨h1, h3⟩
  -- distinct images
  have hRn := nodupN_nodup hnd
  have hR : (m.wit.map (fnd s)).length = m.wit.length := List.length_map _
  have hinj : ∀ a < m.wit.length, ∀ b < m.wit.length, Rl.psi (m.wit.getD a 0) = Rl.psi (m.wit.getD b 0) → a = b := by
    intro a ha b hb hab
    by_contra hne'
    have hcne : fnd s (m.wit.getD a 0) ≠ fnd s (m.wit.getD b 0) := by
      intro e
      apply hne'
      refine getD_inj_of_nodup hRn (by rw [hR]; exact ha) (by rw [hR]; exact hb) ?_
      rw [getD_map_lt ha, getD_map_lt hb]
      exact e
    obtain ⟨⟨i, hi, x, hx, hxg⟩, -⟩ := hreal a ha
    obtain ⟨⟨j, hj, y, hy, hyg⟩, -⟩ := hreal b hb
    have hxl := lab_lt hwb hx
    have hyl := lab_lt hwb hy
    have fx : fnd s x = fnd s (m.wit.getD a 0) := hX.base _ hxl _ (hwl a ha) hxg
    have fy : fnd s y = fnd s (m.wit.getD b 0) := hX.base _ hyl _ (hwl b hb) hyg
    have px : Rl.psi x = Rl.psi (m.wit.getD a 0) := psi_of_gR hst hxl (hwl a ha) hxg
    have py : Rl.psi y = Rl.psi (m.wit.getD b 0) := psi_of_gR hst hyl (hwl b hb) hyg
    have hxy : Rl.psi x = Rl.psi y := by rw [px, py, hab]
    by_cases hij : i = j
    · subst hij
      have := same_face Rl hi hx hy hxy
      rw [this, fy] at fx
      exact hcne fx.symm
    · by_cases hpend : (min i j, max i j) ∈ m.order.drop k
      · have cx := cand_of_common Rl hwf hwx hwb hp hi hj hij hpend hx hy hxy
        have cy := cand_of_common Rl hwf hwx hwb hp hj hi (Ne.symm hij) (by rw [min_comm, max_comm]; exact hpend)
          hy hx hxy.symm
        have h2 := two_le_filter (p := fun c => ((pre.cand.getD k []).map (fnd s)).contains c)
          (List.mem_map.2 ⟨_, getD_mem_of_lt ha, rfl⟩) (List.mem_map.2 ⟨_, getD_mem_of_lt hb, rfl⟩) hcne
          (by rw [← fx]; exact List.contains_iff_mem.2 (List.mem_map.2 ⟨x, cx, rfl⟩))
          (by rw [← fy]; exact List.contains_iff_mem.2 (List.mem_map.2 ⟨y, cy, rfl⟩))
        exact (Nat.not_lt.2 h2) hlt
      · have hd : fnd s x = fnd s y := by
          rcases Nat.lt_or_gt_of_ne hij with hlt' | hlt'
          · rw [min_eq_left hlt'.le, max_eq_right hlt'.le] at hpend
            exact h.dec i j hlt' hj hpend x hx y hy hxy
          · rw [min_eq_right hlt'.le, max_eq_left hlt'.le] at hpend
            exact (h.dec j i hlt' hi hpend y hy x hx hxy.symm).symm
        rw [fx, fy] at hd
        exact hcne hd
  -- the witness cycle in G
  let g : ℕ → V := fun q => Rl.psi (m.wit.getD (q % m.wit.length) 0)
  have hg : ∀ q, G.Adj (g q) (g (q + 1)) := by
    intro q
    have hq := (hreal (q % m.wit.length) (Nat.mod_lt _ hL0)).2
    have he : (q % m.wit.length + 1) % m.wit.length = (q + 1) % m.wit.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [he] at hq
    exact hq
  have hcyc : Erdos64.IsCyc G.Adj ((List.range m.wit.length).map g) := by
    refine ⟨by rw [List.length_map, List.length_range]; omega, ?_, RotationSystem.isPath_map_range G.Adj g hg _, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      have ha' := List.mem_range.1 ha
      have hb' := List.mem_range.1 hb
      simp only [g, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
      exact hinj a ha' b hb' hab
    · intro a b ha hb
      obtain ⟨n, hn⟩ : ∃ n, m.wit.length = n + 1 := ⟨m.wit.length - 1, by omega⟩
      have ha' : a = g 0 := by
        rw [hn, List.range_succ_eq_map] at ha
        simpa using ha.symm
      have hb' : b = g n := by
        rw [hn, List.range_succ] at hb
        simpa using hb.symm
      rw [ha', hb']
      have := hg n
      have hg0 : g (n + 1) = g 0 := by
        simp only [g]
        rw [← hn, Nat.mod_self, Nat.zero_mod]
      rwa [hg0] at this
  have hlen := H.noU7 _ hcyc
  rw [List.length_map, List.length_range] at hlen
  exact hlen hL7

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.prune_false
