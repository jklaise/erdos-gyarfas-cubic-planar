/-
Erdős Problem 64 for cubic planar graphs: the leaf tests of the bitmask checker equal the list tests
(Track S3T, layer two of the equality proof of `chkTopB`).

Each lemma has two hypotheses. `hfld` says that every valid vertex has the field of its label. `hFV`
says that every vertex of a cluster face is valid. Under these, the bitmask leaves of `TreeBits`
equal the leaves of `TreeCore`.
-/
module

public import Erdos64.Planar.HK.S3.TreeBitsLeaf

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

theorem faceList_getElem?_zero (P : Pair) : (faceList P)[0]? = some (0, List.range P.L) := rfl

theorem faceList_getElem?_succ (P : Pair) (i : ℕ) :
    (faceList P)[i + 1]? = (clusterFaces P)[i]? := rfl

theorem sideLen_eq (P : Pair) (i : ℕ) :
    sideLen P (clusterFaces P) i = ((faceList P)[i]?).map (fun fc => (fc.1, fc.2.length)) := by
  rcases i with _ | i
  · simp [sideLen, faceList_getElem?_zero]
  · rw [faceList_getElem?_succ]
    simp [sideLen]

theorem distinctB_eq (P : Pair) (i j : ℕ) :
    distinctB P (clusterFaces P) i j = distinctChk P i j := by
  unfold distinctB distinctChk
  rw [sideLen_eq P i, sideLen_eq P j]
  cases (faceList P)[i]? <;> cases (faceList P)[j]? <;> simp

theorem clusterFaces_side {P : Pair} {s : ℕ} {F : List ℕ} (h : (s, F) ∈ clusterFaces P) :
    s = 1 ∨ s = 2 := by
  unfold clusterFaces at h
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h
  rcases h with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega

theorem faceLenB_eq (P : Pair) (i : ℕ) (fi : ℕ × List ℕ) (h : (faceList P)[i]? = some fi) :
    faceLenB P (clusterFaces P) i = fi.2.length := by
  rcases i with _ | i
  · rw [faceList_getElem?_zero] at h
    cases h
    simp [faceLenB]
  · rw [faceList_getElem?_succ] at h
    simp [faceLenB, h]

theorem labB_of_valid {P : Pair} {S : ℕ} {st : State} {s v : ℕ} (hs : s ≠ 0)
    (hF : fld S (kid P s v) = enc (lkp st (s, v))) : labB P S s v = labOfVert st s v := by
  unfold labOfVert
  rw [if_neg hs]
  exact labB_eq hs hF

/-- The inner read of a cluster face at two positions. -/
theorem inner_eq (P : Pair) (S : ℕ) (st : State) (s : ℕ) (F : List ℕ) (p q : ℕ) (hs : s ≠ 0)
    (hF : ∀ v ∈ F, ValidV P s v)
    (hfld : ∀ v, ValidV P s v → fld S (kid P s v) = enc (lkp st (s, v))) :
    (match F[p]?, F[q]? with
      | some v, some w =>
        match labB P S s v, labB P S s w with
        | some x, some y => some (x, y)
        | _, _ => none
      | _, _ => none) =
    (match (F.map (labOfVert st s))[p]?, (F.map (labOfVert st s))[q]? with
      | some (some x), some (some y) => some (x, y)
      | _, _ => none) := by
  rw [List.getElem?_map, List.getElem?_map]
  cases hp : F[p]? with
  | none => simp
  | some v =>
    cases hq : F[q]? with
    | none => simp
    | some w =>
      have hv : ValidV P s v := hF v (List.mem_iff_getElem?.2 ⟨p, hp⟩)
      have hw : ValidV P s w := hF w (List.mem_iff_getElem?.2 ⟨q, hq⟩)
      simp only [Option.map_some]
      rw [labB_of_valid hs (hfld v hv), labB_of_valid hs (hfld w hw)]
      cases labOfVert st s v <;> cases labOfVert st s w <;> simp

/-- The bitmask edge read equals the list edge read, on a valid cluster face. -/
theorem edgeB_eq (P : Pair) (S : ℕ) (st : State)
    (hfld : ∀ s v, ValidV P s v → fld S (kid P s v) = enc (lkp st (s, v)))
    (hFV : ∀ fc ∈ clusterFaces P, ∀ v ∈ fc.2, ValidV P fc.1 v) (i p : ℕ) :
    edgeB P (clusterFaces P) S i p = edgeAt P st i p := by
  rcases i with _ | i
  · have hmap : (List.range P.L).map (labOfVert st 0) = (List.range P.L).map some :=
      List.map_congr_left (fun v _ => by simp [labOfVert])
    unfold edgeB edgeAt
    simp [faceList_getElem?_zero, labFace, hmap, edgeAtL_range]
  · unfold edgeB edgeAt
    rw [faceList_getElem?_succ]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    cases hfc : (clusterFaces P)[i]? with
    | none => simp
    | some fc =>
      obtain ⟨s, F⟩ := fc
      have hmem : (s, F) ∈ clusterFaces P := List.mem_iff_getElem?.2 ⟨i, hfc⟩
      have hs : s ≠ 0 := by
        have := clusterFaces_side hmem
        omega
      have hF : ∀ v ∈ F, ValidV P s v := fun v hv => hFV (s, F) hmem v hv
      simp only [Nat.add_one_sub_one, edgeAtL, labFace, List.length_map]
      exact inner_eq P S st s F p ((p + 1) % F.length) hs hF (fun v hv => hfld s v hv)

theorem m2B_eq (P : Pair) (S : ℕ) (st : State)
    (hfld : ∀ s v, ValidV P s v → fld S (kid P s v) = enc (lkp st (s, v)))
    (hFV : ∀ fc ∈ clusterFaces P, ∀ v ∈ fc.2, ValidV P fc.1 v) (i p j q k r : ℕ) :
    m2B P (clusterFaces P) S i p j q k r = chkM2 P st i p j q k r := by
  unfold m2B chkM2
  simp only [distinctB_eq, edgeB_eq P S st hfld hFV]
  rfl

theorem edgeHasB_eq (P : Pair) (S : ℕ) (st : State)
    (hfld : ∀ s v, ValidV P s v → fld S (kid P s v) = enc (lkp st (s, v)))
    (hFV : ∀ fc ∈ clusterFaces P, ∀ v ∈ fc.2, ValidV P fc.1 v) (x y i p : ℕ) :
    edgeHasB P (clusterFaces P) S x y i p = edgeHas P st x y i p := by
  unfold edgeHasB edgeHas
  simp only [edgeB_eq P S st hfld hFV]
  rfl

theorem nodup4_eq (a b c d : ℕ) :
    decide [a, b, c, d].Nodup =
      (decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
        decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d)) := by
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : a = d <;>
    by_cases h4 : b = c <;> by_cases h5 : b = d <;> by_cases h6 : c = d <;>
    simp [List.nodup_cons, *]

theorem t3B_eq (P : Pair) (S : ℕ) (st : State)
    (hfld : ∀ s v, ValidV P s v → fld S (kid P s v) = enc (lkp st (s, v)))
    (hFV : ∀ fc ∈ clusterFaces P, ∀ v ∈ fc.2, ValidV P fc.1 v)
    (x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 : ℕ) :
    t3B P (clusterFaces P) S x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 =
      chkT3 P st x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 := by
  unfold t3B chkT3
  rw [nodup4_eq y1 y2 y3 y4]
  simp only [edgeHasB_eq P S st hfld hFV, Bool.and_assoc]

/-- The positions `p` and `q` of the face of index `i`, read in the bitmask. -/
theorem pos2B_eq (P : Pair) (S : ℕ) (st : State)
    (hfld : ∀ s v, ValidV P s v → fld S (kid P s v) = enc (lkp st (s, v)))
    (hFV : ∀ fc ∈ clusterFaces P, ∀ v ∈ fc.2, ValidV P fc.1 v) (i p q : ℕ) :
    pos2B P (clusterFaces P) S i p q =
      (match faceEntry P i with
        | some fi => pos2 st fi p q
        | none => none) := by
  rcases i with _ | i
  · have hmap : (List.range P.L).map (labOfVert st 0) = (List.range P.L).map some :=
      List.map_congr_left (fun v _ => by simp [labOfVert])
    unfold pos2B pos2 faceEntry
    by_cases hp : p < P.L <;> by_cases hq : q < P.L <;>
      simp [faceList_getElem?_zero, labFace, hmap, List.getElem?_map, List.getElem?_range, hp, hq]
  · unfold pos2B faceEntry pos2
    rw [faceList_getElem?_succ]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    cases hfc : (clusterFaces P)[i]? with
    | none => simp
    | some fc =>
      obtain ⟨s, F⟩ := fc
      have hmem : (s, F) ∈ clusterFaces P := List.mem_iff_getElem?.2 ⟨i, hfc⟩
      have hs : s ≠ 0 := by
        have := clusterFaces_side hmem
        omega
      have hF : ∀ v ∈ F, ValidV P s v := fun v hv => hFV (s, F) hmem v hv
      simp only [labFace]
      exact inner_eq P S st s F p q hs hF (fun v hv => hfld s v hv)

theorem l13B_eq (P : Pair) (S : ℕ) (st : State)
    (hfld : ∀ s v, ValidV P s v → fld S (kid P s v) = enc (lkp st (s, v)))
    (hFV : ∀ fc ∈ clusterFaces P, ∀ v ∈ fc.2, ValidV P fc.1 v) (i px py j qx qy : ℕ) :
    l13B P (clusterFaces P) S i px py j qx qy = chkL13 P st i px py j qx qy := by
  unfold l13B chkL13
  rw [distinctB_eq, pos2B_eq P S st hfld hFV, pos2B_eq P S st hfld hFV]
  cases hi : faceEntry P i with
  | none => simp
  | some fi =>
    cases hj : faceEntry P j with
    | none => simp
    | some fj =>
      have hi' : (faceList P)[i]? = some fi := hi
      have hj' : (faceList P)[j]? = some fj := hj
      have hfi : faceLenB P (clusterFaces P) i = fi.2.length := faceLenB_eq P i fi hi'
      have hfj : faceLenB P (clusterFaces P) j = fj.2.length := faceLenB_eq P j fj hj'
      simp [hfi, hfj]
      rfl

end Erdos64.Planar.HK.S3.Tree
