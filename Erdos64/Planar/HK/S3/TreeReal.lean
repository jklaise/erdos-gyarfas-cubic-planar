/-
Erdős Problem 64 for cubic planar graphs: the realization of a pair of clusters (Track S3T).
-/
module

public import Erdos64.Planar.HK.S3.TreeSound
public import Erdos64.Planar.HK.S3.ConstructCluster
public import Erdos64.Planar.HK.S3.CheckThree

/-!
# The realization of two clusters

For two clusters `c1 c2 : Cluster H f` with types `c1.T`, `c2.T`, and a placement `a` (so that
`c2.d₀ = fdart c1.d₀ a`), this file builds a `Realization` of the pair `pairOf c1.T c2.T L a order`.
The darts of the faces, the real vertices of the decisions, and the real vertices of the labels are
the ones of the clusters. Then `TreeSound.chkTop_sound` applies to the clusters.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The real vertex of position `v` of the type of cluster `c`. -/
def vtxOf (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (v : ℕ) : V :=
  if h : v < c.T.n then c.φ ⟨v, h⟩ else H.ρ.fvert c.d₀ 0

/-- The real vertex of decision `(s, v)`: side `0` is the position `v` on `f`. -/
def vrOf (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (s v : ℕ) : V :=
  if s = 0 then H.ρ.fvert c1.d₀ v else if s = 1 then vtxOf H c1 v else vtxOf H c2 v

/-- The real vertex of a label: an f-label is a position on `f`; a fresh label is the real vertex
of the decision with that index in `order`. -/
def rOf (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (L : ℕ)
    (order : List (ℕ × ℕ)) (ℓ : ℕ) : V :=
  if ℓ < L then H.ρ.fvert c1.d₀ ℓ
  else vrOf H c1 c2 (order.getD (ℓ - L) (0, 0)).1 (order.getD (ℓ - L) (0, 0)).2

/-- The dart of the face with index `i` of `faceList`. -/
def drOf (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (i : ℕ) : G.Dart :=
  if h1 : i = 0 then c1.d₀
  else if h2 : i - 1 < c1.T.faces.length then c1.dart ⟨i - 1, h2⟩
  else if h3 : i - 1 - c1.T.faces.length < c2.T.faces.length then
    c2.dart ⟨i - 1 - c1.T.faces.length, h3⟩
  else c1.d₀

theorem vtxOf_val (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (x : Fin c.T.n) :
    vtxOf H c x.val = c.φ x := by
  unfold vtxOf
  rw [dif_pos x.isLt]

/-- The index cases of `faceList` of a pair of types. -/
theorem faceList_cases (T1 T2 : ClusterType) (L a : ℕ) (order : List (ℕ × ℕ)) (i s : ℕ)
    (cyc : List ℕ) (h : (faceList (pairOf T1 T2 L a order))[i]? = some (s, cyc)) :
    (i = 0 ∧ s = 0 ∧ cyc = List.range L) ∨
    (∃ k, ∃ hk : k < T1.faces.length, i = k + 1 ∧ s = 1 ∧
      cyc = (T1.faces.get ⟨k, hk⟩).map Fin.val) ∨
    (∃ k, ∃ hk : k < T2.faces.length, i = k + 1 + T1.faces.length ∧ s = 2 ∧
      cyc = (T2.faces.get ⟨k, hk⟩).map Fin.val) := by
  cases i with
  | zero =>
    left
    simp only [faceList, pairOf, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | succ j =>
    simp only [faceList, pairOf, List.getElem?_cons_succ] at h
    have hlen1 : (List.map (fun F => (1, F)) (T1.faces.map (fun F => F.map Fin.val))).length
        = T1.faces.length := by simp
    rcases Nat.lt_or_ge j T1.faces.length with hj | hj
    · right; left
      rw [List.getElem?_append_left (by simpa using hj)] at h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨j, hj, rfl, rfl, rfl⟩
    · right; right
      rw [List.getElem?_append_right (by simpa using hj)] at h
      simp only [List.length_map, List.getElem?_map] at h
      have hk : j - T1.faces.length < T2.faces.length := by
        by_contra hc
        simp [List.getElem?_eq_none (show T2.faces.length ≤ j - T1.faces.length by omega)] at h
      rw [List.getElem?_eq_getElem hk] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨j - T1.faces.length, hk, by omega, rfl, rfl⟩

/-- The dart of internal face `k` of cluster 1 is `c1.dart k`. -/
theorem drOf_one (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (k : ℕ)
    (hk : k < c1.T.faces.length) : drOf H c1 c2 (k + 1) = c1.dart ⟨k, hk⟩ := by
  unfold drOf
  rw [dif_neg (Nat.succ_ne_zero k), dif_pos (by simpa using hk)]
  congr 1

/-- The dart of internal face `k` of cluster 2 is `c2.dart k`. -/
theorem drOf_two (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (k : ℕ)
    (hk : k < c2.T.faces.length) :
    drOf H c1 c2 (k + 1 + c1.T.faces.length) = c2.dart ⟨k, hk⟩ := by
  unfold drOf
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by simpa using hk)]
  congr 1
  apply Fin.ext
  show k + 1 + c1.T.faces.length - 1 - c1.T.faces.length = k
  omega

/-- The fvert of a dart at a position reduces modulo the face length. -/
theorem fvert_mod_faceLen (H : HK.HKData G) (E : G.Dart) (n : ℕ) :
    H.ρ.fvert E n = H.ρ.fvert E (n % H.ρ.faceLen (H.ρ.face E)) := by
  conv_lhs => rw [← Nat.mod_add_div n (H.ρ.faceLen (H.ρ.face E))]
  rw [fvert_add_mul_faceLen H E]

/-- A list entry at a valid index, with `getD`. -/
theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The realization of a pair of clusters, with the darts and the real vertices of the clusters. -/
def realOf (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128) :
    Realization H (pairOf c1.T c2.T L a order) f where
  Dr := drOf H c1 c2
  Vr := vrOf H c1 c2
  R := rOf H c1 c2 L order
  face0 := by
    unfold drOf
    rw [dif_pos rfl]
    exact c1.face_d₀
  len0 := hL
  hR0 := by
    intro j hj
    have hj' : j < L := hj
    simp [rOf, vrOf, pairOf, hj']
  hV0inj := by
    intro j k hj hk hne h
    unfold vrOf at h
    simp only [if_pos rfl] at h
    exact hne (H.ρ.fvert_injOn c1.d₀ (H.faceCycle _)
      (by rw [c1.face_d₀, hL]; exact hj) (by rw [c1.face_d₀, hL]; exact hk) h)
  hRF := by
    intro t
    unfold rOf
    simp only [pairOf]
    simp
  hVinj := by
    intro s v w hc hne h
    rcases hc with ⟨rfl, hv, hw⟩ | ⟨rfl, hv, hw⟩
    · have hv' : v < c1.T.n := hv
      have hw' : w < c1.T.n := hw
      unfold vrOf vtxOf at h
      simp only [if_neg (show (1:ℕ) ≠ 0 by norm_num), if_pos rfl, dif_pos hv', dif_pos hw'] at h
      exact hne (congrArg Fin.val (c1.inj h))
    · have hv' : v < c2.T.n := hv
      have hw' : w < c2.T.n := hw
      unfold vrOf vtxOf at h
      simp only [if_neg (show (2:ℕ) ≠ 0 by norm_num), if_neg (show (2:ℕ) ≠ 1 by norm_num),
        dif_pos hv', dif_pos hw'] at h
      exact hne (congrArg Fin.val (c2.inj h))
  hface := by
    intro i s cyc h p hp
    rcases faceList_cases c1.T c2.T L a order i s cyc h with ⟨rfl, rfl, rfl⟩ |
      ⟨k, hk, rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl⟩
    · have hp' : p < L := by simpa using hp
      simp [drOf, vrOf, List.getD_eq_getElem?_getD, List.getElem?_range hp']
    · have hp' : p < (c1.T.faces.get ⟨k, hk⟩).length := by simpa using hp
      have hv := c1.dart_vert ⟨k, hk⟩ ⟨p, hp'⟩
      simp only at hv
      rw [drOf_one H c1 c2 k hk, hv]
      have hget : (((c1.T.faces.get ⟨k, hk⟩).map Fin.val)).getD p 0
          = ((c1.T.faces.get ⟨k, hk⟩).get ⟨p, hp'⟩).val := by
        rw [getD_of_lt _ _ (by simpa using hp')]
        simp
      rw [hget]
      unfold vrOf
      simp only [if_neg (show (1:ℕ) ≠ 0 by norm_num), if_pos rfl]
      exact (vtxOf_val H c1 _).symm
    · have hp' : p < (c2.T.faces.get ⟨k, hk⟩).length := by simpa using hp
      have hv := c2.dart_vert ⟨k, hk⟩ ⟨p, hp'⟩
      simp only at hv
      rw [drOf_two H c1 c2 k hk, hv]
      have hget : (((c2.T.faces.get ⟨k, hk⟩).map Fin.val)).getD p 0
          = ((c2.T.faces.get ⟨k, hk⟩).get ⟨p, hp'⟩).val := by
        rw [getD_of_lt _ _ (by simpa using hp')]
        simp
      rw [hget]
      unfold vrOf
      simp only [if_neg (show (2:ℕ) ≠ 0 by norm_num), if_neg (show (2:ℕ) ≠ 1 by norm_num)]
      exact (vtxOf_val H c2 _).symm
  hlen := by
    intro i s cyc h
    rcases faceList_cases c1.T c2.T L a order i s cyc h with ⟨rfl, rfl, rfl⟩ |
      ⟨k, hk, rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl⟩
    · have h0 : drOf H c1 c2 0 = c1.d₀ := by
        unfold drOf
        rw [dif_pos rfl]
      rw [h0, c1.face_d₀, hL]
      simp
    · rw [drOf_one H c1 c2 k hk, c1.dart_len ⟨k, hk⟩]
      simp
    · rw [drOf_two H c1 c2 k hk, c2.dart_len ⟨k, hk⟩]
      simp
  hside0 := by
    intro i cyc h
    rcases faceList_cases c1.T c2.T L a order i 0 cyc h with ⟨-, -, hc⟩ | ⟨k, hk, -, h1, -⟩ |
      ⟨k, hk, -, h2, -⟩
    · exact hc
    · exact absurd h1 (by norm_num)
    · exact absurd h2 (by norm_num)
  hdistF := by
    intro j s cyc h hs
    rcases faceList_cases c1.T c2.T L a order j s cyc h with ⟨-, rfl, -⟩ | ⟨k, hk, rfl, -, -⟩ |
      ⟨k, hk, rfl, rfl, -⟩
    · exact absurd rfl hs
    · rw [drOf_one H c1 c2 k hk]
      exact c1.dart_face_ne ⟨k, hk⟩
    · rw [drOf_two H c1 c2 k hk]
      exact c2.dart_face_ne ⟨k, hk⟩
  hdistS := by
    intro i j s ci cj hi hj hs hne
    rcases faceList_cases c1.T c2.T L a order i s ci hi with ⟨-, rfl, -⟩ |
      ⟨k, hk, rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl⟩
    · exact absurd rfl hs
    · rcases faceList_cases c1.T c2.T L a order j 1 cj hj with ⟨-, h0, -⟩ |
        ⟨k', hk', rfl, -, rfl⟩ | ⟨k', hk', -, h2, -⟩
      · exact absurd h0 (by norm_num)
      · rw [drOf_one H c1 c2 k hk, drOf_one H c1 c2 k' hk']
        intro heq
        have hm := c1.dart_face_injective heq
        have hkk : k = k' := congrArg Fin.val hm
        exact hne (by subst hkk; rfl)
      · exact absurd h2 (by norm_num)
    · rcases faceList_cases c1.T c2.T L a order j 2 cj hj with ⟨-, h0, -⟩ |
        ⟨k', hk', -, h1, -⟩ | ⟨k', hk', rfl, -, rfl⟩
      · exact absurd h0 (by norm_num)
      · exact absurd h1 (by norm_num)
      · rw [drOf_two H c1 c2 k hk, drOf_two H c1 c2 k' hk']
        intro heq
        have hm := c2.dart_face_injective heq
        have hkk : k = k' := congrArg Fin.val hm
        exact hne (by subst hkk; rfl)
  hm1 := by simpa [pairOf] using hm1
  hm2 := by simpa [pairOf] using hm2
  hnorm := by
    intro i s cyc h
    rcases faceList_cases c1.T c2.T L a order i s cyc h with ⟨-, -, rfl⟩ |
      ⟨k, hk, -, -, rfl⟩ | ⟨k, hk, -, -, rfl⟩
    · simpa using hL128
    · have := orientedTypes_faces_le c1.T c1.mem (c1.T.faces.get ⟨k, hk⟩)
        (List.get_mem _ _)
      simp only [List.length_map]
      omega
    · have := orientedTypes_faces_le c2.T c2.mem (c2.T.faces.get ⟨k, hk⟩)
        (List.get_mem _ _)
      simp only [List.length_map]
      omega
  hpath1 := by
    intro i hi
    have hi' : i < c1.T.path.length := by simpa [pairOf] using hi
    have hLi : i < L := by omega
    have hget : (c1.T.path.map Fin.val).getD i 0 = (c1.T.path.get ⟨i, hi'⟩).val := by
      rw [getD_of_lt _ _ (by simpa using hi')]
      simp
    show vrOf H c1 c2 1 ((c1.T.path.map Fin.val).getD i 0) = rOf H c1 c2 L order i
    rw [hget]
    have hv1 : vrOf H c1 c2 1 (c1.T.path.get ⟨i, hi'⟩).val
        = vtxOf H c1 (c1.T.path.get ⟨i, hi'⟩).val := by
      simp [vrOf]
    have hr : rOf H c1 c2 L order i = H.ρ.fvert c1.d₀ i := by
      unfold rOf
      rw [if_pos hLi]
    rw [hv1, vtxOf_val H c1 (c1.T.path.get ⟨i, hi'⟩), c1.path_eq ⟨i, hi'⟩, hr]
  hpath2 := by
    intro i hi
    have hi' : i < c2.T.path.length := by simpa [pairOf] using hi
    have hLpos : 0 < L := by omega
    have hget : (c2.T.path.map Fin.val).getD i 0 = (c2.T.path.get ⟨i, hi'⟩).val := by
      rw [getD_of_lt _ _ (by simpa using hi')]
      simp
    have key : c2.φ (c2.T.path.get ⟨i, hi'⟩) = H.ρ.fvert c1.d₀ (a + i) := by
      rw [c2.path_eq ⟨i, hi'⟩, hd]
      show (H.ρ.fdart (H.ρ.fdart c1.d₀ a) i).fst = H.ρ.fvert c1.d₀ (a + i)
      unfold RotationSystem.fvert
      rw [fdart_fdart H c1.d₀ a i, Nat.add_comm]
    have hper : H.ρ.fvert c1.d₀ (a + i) = H.ρ.fvert c1.d₀ ((a + i) % L) := by
      rw [fvert_mod_faceLen H c1.d₀ (a + i), c1.face_d₀, hL]
    show vrOf H c1 c2 2 ((c2.T.path.map Fin.val).getD i 0) = rOf H c1 c2 L order ((a + i) % L)
    rw [hget]
    unfold vrOf
    simp only [if_neg (show (2:ℕ) ≠ 0 by norm_num), if_neg (show (2:ℕ) ≠ 1 by norm_num)]
    rw [vtxOf_val H c2 _, key]
    unfold rOf
    rw [if_pos (Nat.mod_lt _ hLpos)]
    exact hper
  hrange1 := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact x.isLt
  hrange2 := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact x.isLt

/-- The face of cluster 1 with index `m` is the face `m + 1` of `faceList`. -/
theorem faceList_side1 (T1 T2 : ClusterType) (L a : ℕ) (order : List (ℕ × ℕ)) (m : ℕ)
    (hm : m < T1.faces.length) :
    (faceList (pairOf T1 T2 L a order))[m + 1]? = some (1, (T1.faces.get ⟨m, hm⟩).map Fin.val) := by
  simp only [faceList, pairOf, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using hm)]
  simp [List.getElem?_map, List.getElem?_eq_getElem hm]

/-- Maximality: if the premises of `MaxPremises` hold for the clusters `c1`, `c2`, and `c1` is in
`PiF`, then `False`. -/
theorem maxPremises_false (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi : c1 ∈ PiF H f)
    (hP : MaxPremises (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) : False := by
  obtain ⟨hcov, e, se, ce, he, hse, hdist⟩ := hP
  have hsub : c1.faceSet ⊆ c2.faceSet := by
    intro g hg
    obtain ⟨m, rfl⟩ := (c1.mem_faceSet_iff _).1 hg
    have hi := faceList_side1 c1.T c2.T L a order m.val m.isLt
    obtain ⟨j, s', cyc', hj, hs', heq⟩ := hcov (m.val + 1) 1 _ hi rfl
    have heq' : H.ρ.face (drOf H c1 c2 (m.val + 1)) = H.ρ.face (drOf H c1 c2 j) := heq
    rcases faceList_cases c1.T c2.T L a order j s' cyc' hj with
      ⟨-, h0, -⟩ | ⟨k, hk, -, h1, -⟩ | ⟨k, hk, hjk, -, -⟩
    · exact absurd hs' (by omega)
    · exact absurd hs' (by omega)
    · subst hjk
      rw [drOf_two H c1 c2 k hk, drOf_one H c1 c2 m.val m.isLt] at heq'
      exact (c2.mem_faceSet_iff _).2 ⟨⟨k, hk⟩, heq'.symm⟩
  have hse' : se = 2 := hse
  rcases faceList_cases c1.T c2.T L a order e se ce he with
    ⟨-, h0, -⟩ | ⟨k, hk, -, h1, -⟩ | ⟨k, hk, hek, -, -⟩
  · exact absurd h0 (by omega)
  · exact absurd h1 (by omega)
  · subst hek
    have hnot : ∀ m : Fin c1.T.faces.length, H.ρ.face (c2.dart ⟨k, hk⟩) ≠ H.ρ.face (c1.dart m) := by
      intro m hcontra
      have hi := faceList_side1 c1.T c2.T L a order m.val m.isLt
      have hd' := hdist (m.val + 1) 1 _ hi rfl
      change H.ρ.face (drOf H c1 c2 (k + 1 + c1.T.faces.length)) ≠
        H.ρ.face (drOf H c1 c2 (m.val + 1)) at hd'
      rw [drOf_two H c1 c2 k hk, drOf_one H c1 c2 m.val m.isLt] at hd'
      exact hd' hcontra
    have hss : c1.faceSet ⊂ c2.faceSet := by
      refine (Finset.ssubset_iff_of_subset hsub).2 ⟨H.ρ.face (c2.dart ⟨k, hk⟩),
        (c2.mem_faceSet_iff _).2 ⟨⟨k, hk⟩, rfl⟩, ?_⟩
      intro hmem
      obtain ⟨m, hm'⟩ := (c1.mem_faceSet_iff _).1 hmem
      exact hnot m hm'.symm
    exact not_ssubset_of_mem_piF hPi hss

/-- The face of cluster 2 with index `k` is the face `k + 1 + faces1.length` of `faceList`. -/
theorem faceList_side2_index (T1 T2 : ClusterType) (L a : ℕ) (order : List (ℕ × ℕ)) (k : ℕ)
    (hk : k < T2.faces.length) :
    (faceList (pairOf T1 T2 L a order))[k + 1 + T1.faces.length]? =
      some (2, (T2.faces.get ⟨k, hk⟩).map Fin.val) := by
  rw [show k + 1 + T1.faces.length = (k + T1.faces.length) + 1 by omega]
  simp only [faceList, pairOf, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_map, List.getElem?_eq_getElem hk]

/-- The same check gives equal face sets for the clusters, with no maximality. -/
theorem same_eq_of_premises (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hP : SamePremises (realOf H c1 c2 L a order hL hd hm1 hm2 hL128)) :
    c1.faceSet = c2.faceSet := by
  obtain ⟨hA, hB⟩ := hP
  ext g
  constructor
  · intro hg
    obtain ⟨m, rfl⟩ := (c1.mem_faceSet_iff _).1 hg
    have hi := faceList_side1 c1.T c2.T L a order m.val m.isLt
    obtain ⟨j, s', cyc', hj, hs', heq⟩ := hA (m.val + 1) 1 _ hi rfl
    have heq' : H.ρ.face (drOf H c1 c2 (m.val + 1)) = H.ρ.face (drOf H c1 c2 j) := heq
    rcases faceList_cases c1.T c2.T L a order j s' cyc' hj with
      ⟨-, h0, -⟩ | ⟨k, hk, -, h1, -⟩ | ⟨k, hk, hjk, -, -⟩
    · exact absurd hs' (by omega)
    · exact absurd hs' (by omega)
    · subst hjk
      rw [drOf_two H c1 c2 k hk, drOf_one H c1 c2 m.val m.isLt] at heq'
      exact (c2.mem_faceSet_iff _).2 ⟨⟨k, hk⟩, heq'.symm⟩
  · intro hg
    obtain ⟨k, rfl⟩ := (c2.mem_faceSet_iff _).1 hg
    have hj := faceList_side2_index c1.T c2.T L a order k.val k.isLt
    obtain ⟨i, s', cyc', hi, hs', heq⟩ := hB (k.val + 1 + c1.T.faces.length) 2 _ hj rfl
    have heq' : H.ρ.face (drOf H c1 c2 (k.val + 1 + c1.T.faces.length)) =
        H.ρ.face (drOf H c1 c2 i) := heq
    rcases faceList_cases c1.T c2.T L a order i s' cyc' hi with
      ⟨-, h0, -⟩ | ⟨m, hm, him, -, -⟩ | ⟨k2, hk2, -, h2, -⟩
    · exact absurd hs' (by omega)
    · subst him
      rw [drOf_two H c1 c2 k.val k.isLt, drOf_one H c1 c2 m hm] at heq'
      exact (c1.mem_faceSet_iff _).2 ⟨⟨m, hm⟩, heq'.symm⟩
    · exact absurd hs' (by omega)

end Erdos64.Planar.HK.S3.Tree
