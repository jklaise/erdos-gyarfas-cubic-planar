/-
Erdős Problem 64 for cubic planar graphs: the SUB leaf with label-level witnesses (Track S3L).

`subChk P st cov i0` checks a SUB leaf for the smaller side `2` (the face set of cluster 2 is strictly
inside that of cluster 1). It needs no cluster data. The witness `cov` gives, for each side-2 face, a
side-1 face with a shared f-edge (the f-edge equality of `entry_face_eq_st` gives the real equality).
The witness `i0` is a side-1 face with a label edge that is a label edge of no side-2 face.
`sub_faceSet_c2` turns the check into the two set facts of `sub_top_c2` (TreeTop2.lean).
-/
module

public import Erdos64.Planar.HK.S3.LeafFaces
public import Erdos64.Planar.HK.S3.TreeReal
public import Erdos64.Planar.HK.S3.TreeTop2

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The SUB leaf for the smaller side `2`. `cov` has one entry `(j, i, p, q)` per side-2 face `j`, in
order: `i` is a side-1 face, and the f-edge is at position `p` of `i` and `q` of `j`. `i0` is a side-1
face. Every side-2 face is complete, and its label edges include no label edge of `i0`. -/
def subChk (P : Pair) (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ) : Bool :=
  decide (cov.map (fun t => t.1) =
      (List.range P.faces2.length).map (fun x => x + P.faces1.length + 1)) &&
  cov.all (fun t => (faceEntry P t.1).map Prod.fst == some 2 &&
    (faceEntry P t.2.1).map Prod.fst == some 1 && fMatch P st t.2.1 t.2.2.1 t.1 t.2.2.2) &&
  (faceEntry P i0).map Prod.fst == some 1 &&
  (List.range P.faces2.length).all (fun k =>
    faceDone P st (k + P.faces1.length + 1) && notSub P st i0 (k + P.faces1.length + 1))

/-- A face of `faceList` with a given side has that side and some cycle. -/
theorem side_of_map {P : Pair} {i s : ℕ} (h : (faceEntry P i).map Prod.fst = some s) :
    ∃ c, (faceList P)[i]? = some (s, c) := by
  unfold faceEntry at h
  obtain ⟨fc, hfc, hs⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨s', c⟩ := fc
  simp only at hs
  subst hs
  exact ⟨c, hfc⟩

/-- The cover part of `subChk`: every side-2 face has an entry. -/
theorem subChk_cover {P : Pair} {st : State} {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk P st cov i0 = true) {k : ℕ} (hk : k < P.faces2.length) :
    ∃ t ∈ cov, t.1 = k + P.faces1.length + 1 ∧ (faceEntry P t.1).map Prod.fst = some 2 ∧
      (faceEntry P t.2.1).map Prod.fst = some 1 ∧
      fMatch P st t.2.1 t.2.2.1 t.1 t.2.2.2 = true := by
  unfold subChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hcov, hall⟩, -⟩, -⟩ := h
  have hmem : k + P.faces1.length + 1 ∈ cov.map (fun t => t.1) := by
    rw [hcov]
    exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  obtain ⟨t, ht, htj⟩ := List.mem_map.1 hmem
  obtain ⟨⟨h1, h2⟩, h3⟩ := hall t ht
  exact ⟨t, ht, htj, h1, h2, h3⟩

/-- The side-1 face `i0` of `subChk`. -/
theorem subChk_i0 {P : Pair} {st : State} {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk P st cov i0 = true) : (faceEntry P i0).map Prod.fst = some 1 := by
  unfold subChk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- The last part of `subChk`: each side-2 face is complete and has no label edge of `i0` missing. -/
theorem subChk_nots {P : Pair} {st : State} {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk P st cov i0 = true) {k : ℕ} (hk : k < P.faces2.length) :
    faceDone P st (k + P.faces1.length + 1) = true ∧
      notSub P st i0 (k + P.faces1.length + 1) = true := by
  unfold subChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.2 k hk

/-- The SUB check for the smaller side `2` gives the two set facts of `sub_top_c2`: the face set of
cluster 2 is inside that of cluster 1, and some face of cluster 1 is not in cluster 2. -/
theorem sub_faceSet_c2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128) {st : State}
    (hG : Good (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) st)
    {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk (pairOf c1.T c2.T L a order) st cov i0 = true) :
    c2.faceSet ⊆ c1.faceSet ∧ ∃ x ∈ c1.faceSet, x ∉ c2.faceSet := by
  have hn1 : (pairOf c1.T c2.T L a order).faces1.length = c1.T.faces.length := by
    simp [pairOf]
  have hn2 : (pairOf c1.T c2.T L a order).faces2.length = c2.T.faces.length := by
    simp [pairOf]
  obtain ⟨c0, hc0⟩ := side_of_map (subChk_i0 h)
  rcases faceList_cases c1.T c2.T L a order i0 1 c0 hc0 with
    ⟨-, h0, -⟩ | ⟨m0, hm0, hi0eq, -, -⟩ | ⟨k0, hk0, -, h2, -⟩
  · exact absurd h0 (by norm_num)
  · have hA : c2.faceSet ⊆ c1.faceSet := by
      intro g hg
      obtain ⟨⟨k, hk⟩, rfl⟩ := (c2.mem_faceSet_iff _).1 hg
      have hk' : k < (pairOf c1.T c2.T L a order).faces2.length := by
        rw [hn2]
        exact hk
      obtain ⟨t, ht, htj, hs2, hs1, hm⟩ := subChk_cover h hk'
      obtain ⟨cj, hcj⟩ := side_of_map hs2
      obtain ⟨ci, hci⟩ := side_of_map hs1
      obtain ⟨kk, hk1, hk2⟩ := fedge_pair_of (pairOf c1.T c2.T L a order) st t.2.1 t.2.2.1 t.1
        t.2.2.2 (by unfold fMatch at hm; exact hm)
      have heq := entry_face_eq_st (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hci hcj
        (by norm_num) (by norm_num) hk1 hk2
      rcases faceList_cases c1.T c2.T L a order t.2.1 1 ci hci with
        ⟨-, h0', -⟩ | ⟨m1, hm1', hti, -, -⟩ | ⟨k1, hk1', -, h2', -⟩
      · exact absurd h0' (by norm_num)
      · have ht1 : t.1 = k + 1 + c1.T.faces.length := by
          rw [htj, hn1]
          omega
        have e1 : H.ρ.face (drOf H c1 c2 (m1 + 1)) = H.ρ.face (c1.dart ⟨m1, hm1'⟩) := by
          rw [drOf_one H c1 c2 m1 hm1']
        have e2 : H.ρ.face (drOf H c1 c2 (k + 1 + c1.T.faces.length)) =
            H.ρ.face (c2.dart ⟨k, hk⟩) := by
          rw [drOf_two H c1 c2 k hk]
        have heq' : H.ρ.face (drOf H c1 c2 t.2.1) = H.ρ.face (drOf H c1 c2 t.1) := heq
        rw [hti, ht1, e1, e2] at heq'
        exact (c1.mem_faceSet_iff _).2 ⟨⟨m1, hm1'⟩, heq'⟩
      · exact absurd h2' (by norm_num)
    refine ⟨hA, H.ρ.face (c1.dart ⟨m0, hm0⟩), (c1.mem_faceSet_iff _).2 ⟨⟨m0, hm0⟩, rfl⟩, ?_⟩
    intro hx
    obtain ⟨⟨k, hk⟩, hkx⟩ := (c2.mem_faceSet_iff _).1 hx
    have hk' : k < (pairOf c1.T c2.T L a order).faces2.length := by
      rw [hn2]
      exact hk
    have hj := faceList_side2_index c1.T c2.T L a order k hk
    have hnots := subChk_nots h hk'
    have hjeq : k + (pairOf c1.T c2.T L a order).faces1.length + 1 =
        k + 1 + c1.T.faces.length := by
      rw [hn1]
      omega
    rw [hjeq] at hnots
    have hdone := faceDone_spec hj hnots.1
    have hne := face_ne_of_notSub (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hj hdone
      hnots.2
    apply hne
    have e0 : H.ρ.face (drOf H c1 c2 i0) = H.ρ.face (c1.dart ⟨m0, hm0⟩) := by
      rw [hi0eq, drOf_one H c1 c2 m0 hm0]
    have e2 : H.ρ.face (drOf H c1 c2 (k + 1 + c1.T.faces.length)) =
        H.ρ.face (c2.dart ⟨k, hk⟩) := by
      rw [drOf_two H c1 c2 k hk]
    show H.ρ.face (drOf H c1 c2 i0) = H.ρ.face (drOf H c1 c2 (k + 1 + c1.T.faces.length))
    rw [e0, e2, hkx]
  · exact absurd h2 (by norm_num)

/-- The SUB leaf with the smaller side `2`: both clusters maximal, a passing check gives `False`. -/
theorem sub_leaf_c2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) {st : State}
    (hG : Good (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) st)
    {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk (pairOf c1.T c2.T L a order) st cov i0 = true) : False := by
  obtain ⟨h2, h3⟩ := sub_faceSet_c2 c1 c2 L a order hL hd hm1 hm2 hL128 hG h
  exact sub_top_c2 hPi1 hPi2 h2 h3

/-- The SUB leaf for the smaller side `1`. `cov` has one entry `(j, i, p, q)` per side-1 face `j`, in order:
`i` is a side-2 face, and the f-edge is at position `p` of `i` and `q` of `j`. `i0` is a side-2 face.
Every side-1 face is complete, and no side-1 face has all its label edges in `i0`'s edges. -/
def subChk1 (P : Pair) (st : State) (cov : List (ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ) : Bool :=
  decide (cov.map (fun t => t.1) = (List.range P.faces1.length).map (fun x => x + 1)) &&
  cov.all (fun t => (faceEntry P t.1).map Prod.fst == some 1 &&
    (faceEntry P t.2.1).map Prod.fst == some 2 && fMatch P st t.2.1 t.2.2.1 t.1 t.2.2.2) &&
  (faceEntry P i0).map Prod.fst == some 2 &&
  (List.range P.faces1.length).all (fun k =>
    faceDone P st (k + 1) && notSub P st i0 (k + 1))

/-- The cover part of `subChk1`: every side-1 face has an entry. -/
theorem subChk1_cover {P : Pair} {st : State} {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk1 P st cov i0 = true) {k : ℕ} (hk : k < P.faces1.length) :
    ∃ t ∈ cov, t.1 = k + 1 ∧ (faceEntry P t.1).map Prod.fst = some 1 ∧
      (faceEntry P t.2.1).map Prod.fst = some 2 ∧
      fMatch P st t.2.1 t.2.2.1 t.1 t.2.2.2 = true := by
  unfold subChk1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hcov, hall⟩, -⟩, -⟩ := h
  have hmem : k + 1 ∈ cov.map (fun t => t.1) := by
    rw [hcov]
    exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  obtain ⟨t, ht, htj⟩ := List.mem_map.1 hmem
  obtain ⟨⟨h1, h2⟩, h3⟩ := hall t ht
  exact ⟨t, ht, htj, h1, h2, h3⟩

/-- The side-2 face `i0` of `subChk1`. -/
theorem subChk1_i0 {P : Pair} {st : State} {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk1 P st cov i0 = true) : (faceEntry P i0).map Prod.fst = some 2 := by
  unfold subChk1 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- The last part of `subChk1`: each side-1 face is complete and has a label edge of `i0` missing. -/
theorem subChk1_nots {P : Pair} {st : State} {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk1 P st cov i0 = true) {k : ℕ} (hk : k < P.faces1.length) :
    faceDone P st (k + 1) = true ∧ notSub P st i0 (k + 1) = true := by
  unfold subChk1 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.2 k hk

/-- The SUB check for the smaller side `1` gives the two set facts of `sub_top_c1`: the face set of
cluster 1 is inside that of cluster 2, and some face of cluster 2 is not in cluster 1. -/
theorem sub_faceSet_c1 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128) {st : State}
    (hG : Good (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) st)
    {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk1 (pairOf c1.T c2.T L a order) st cov i0 = true) :
    c1.faceSet ⊆ c2.faceSet ∧ ∃ x ∈ c2.faceSet, x ∉ c1.faceSet := by
  have hn1 : (pairOf c1.T c2.T L a order).faces1.length = c1.T.faces.length := by
    simp [pairOf]
  have hn2 : (pairOf c1.T c2.T L a order).faces2.length = c2.T.faces.length := by
    simp [pairOf]
  obtain ⟨c0, hc0⟩ := side_of_map (subChk1_i0 h)
  rcases faceList_cases c1.T c2.T L a order i0 2 c0 hc0 with
    ⟨-, h0, -⟩ | ⟨m0, hm0, hi0eq, h1, -⟩ | ⟨k0, hk0, hi0eq, -, -⟩
  · exact absurd h0 (by norm_num)
  · exact absurd h1 (by norm_num)
  · have hA : c1.faceSet ⊆ c2.faceSet := by
      intro g hg
      obtain ⟨⟨k, hk⟩, rfl⟩ := (c1.mem_faceSet_iff _).1 hg
      have hk' : k < (pairOf c1.T c2.T L a order).faces1.length := by
        rw [hn1]
        exact hk
      obtain ⟨t, ht, htj, hs1, hs2, hm⟩ := subChk1_cover h hk'
      obtain ⟨cj, hcj⟩ := side_of_map hs1
      obtain ⟨ci, hci⟩ := side_of_map hs2
      obtain ⟨kk, hk1, hk2⟩ := fedge_pair_of (pairOf c1.T c2.T L a order) st t.2.1 t.2.2.1 t.1
        t.2.2.2 (by unfold fMatch at hm; exact hm)
      have heq := entry_face_eq_st (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hci hcj
        (by norm_num) (by norm_num) hk1 hk2
      rcases faceList_cases c1.T c2.T L a order t.2.1 2 ci hci with
        ⟨-, h0', -⟩ | ⟨m', hm', -, h1', -⟩ | ⟨k2, hk2', hti, -, -⟩
      · exact absurd h0' (by norm_num)
      · exact absurd h1' (by norm_num)
      · have e1 : H.ρ.face (drOf H c1 c2 (k + 1)) = H.ρ.face (c1.dart ⟨k, hk⟩) := by
          rw [drOf_one H c1 c2 k hk]
        have e2 : H.ρ.face (drOf H c1 c2 (k2 + 1 + c1.T.faces.length)) =
            H.ρ.face (c2.dart ⟨k2, hk2'⟩) := by
          rw [drOf_two H c1 c2 k2 hk2']
        have heq' : H.ρ.face (drOf H c1 c2 t.2.1) = H.ρ.face (drOf H c1 c2 t.1) := heq
        rw [hti, htj, e1, e2] at heq'
        exact (c2.mem_faceSet_iff _).2 ⟨⟨k2, hk2'⟩, heq'⟩
    refine ⟨hA, H.ρ.face (c2.dart ⟨k0, hk0⟩), (c2.mem_faceSet_iff _).2 ⟨⟨k0, hk0⟩, rfl⟩, ?_⟩
    intro hx
    obtain ⟨⟨m, hm⟩, hmx⟩ := (c1.mem_faceSet_iff _).1 hx
    have hm' : m < (pairOf c1.T c2.T L a order).faces1.length := by
      rw [hn1]
      exact hm
    have hj := faceList_side1 c1.T c2.T L a order m hm
    have hnots := subChk1_nots h hm'
    have hdone := faceDone_spec hj hnots.1
    have hne := face_ne_of_notSub (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hj hdone
      hnots.2
    apply hne
    have e0 : H.ρ.face (drOf H c1 c2 (m + 1)) = H.ρ.face (c1.dart ⟨m, hm⟩) := by
      rw [drOf_one H c1 c2 m hm]
    have e2 : H.ρ.face (drOf H c1 c2 (k0 + 1 + c1.T.faces.length)) =
        H.ρ.face (c2.dart ⟨k0, hk0⟩) := by
      rw [drOf_two H c1 c2 k0 hk0]
    show H.ρ.face (drOf H c1 c2 i0) = H.ρ.face (drOf H c1 c2 (m + 1))
    rw [hi0eq, e2, ← hmx, e0]

/-- The SUB leaf with the smaller side `1`: both clusters maximal, a passing check gives `False`. -/
theorem sub_leaf_c1 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) {st : State}
    (hG : Good (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) st)
    {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk1 (pairOf c1.T c2.T L a order) st cov i0 = true) : False := by
  obtain ⟨h2, h3⟩ := sub_faceSet_c1 c1 c2 L a order hL hd hm1 hm2 hL128 hG h
  exact sub_top_c1 hPi1 hPi2 h2 h3

#print axioms sub_faceSet_c2
#print axioms sub_leaf_c2
#print axioms sub_faceSet_c1
#print axioms sub_leaf_c1

end Erdos64.Planar.HK.S3.Tree
