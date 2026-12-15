/-
Erdős Problem 64 for cubic planar graphs: the bridge from the pair table of [HK] 3.4(1) to the disjointness input
of `LargeInputs` and `LargeInputsR` (Track TDX).
-/
module

public import Erdos64.Planar.HK.S3.TreeReal

/-!
# The bridge to the consumer form of 3.4(1)

The consumers `LargeInputs` (`Top/Assembly.lean`) and `LargeInputsR` (`Top/R10Assembly.lean`) need a finite family
`R` of clusters of `f` with: `c ≠ c'` in `R` implies that the paths of `c` and `c'` have no common vertex.

The per-pair theorems are taken as a named hypothesis family `TdxPairOK H Lmin k1 k2`, one `Prop` for each ordered
pair of keys `1 ≤ k1, k2 ≤ 36`. Its conclusion is the equality of the face sets. For `k1 ≠ k2` the proofs give
`False`. For `k1 = k2` two clusters with overlapping paths can coincide, so `False` is not provable. Also `c = c'`
is not provable in general: a cluster of type `(3)` and a cluster of its mirror type can have the same face and the
same start dart (see the memo, section 11). So the conclusion is `c1.faceSet = c2.faceSet`.

* (a) `tdx_overlap_range`: a common path vertex gives a placement `a` of `c2` relative to `c1` with
  `a < |P(c1)|` or `L < a + |P(c2)|`.
* (b) `tdx_type_cases`: the type of every cluster is `tdxKeyT k m` for a key `1 ≤ k ≤ 36` and a mirror flag `m`.
  The orientation index `o < 4` of the pair is `2·m1 + m2`, as for `T1o`, `T2o` (`Run612Defs.lean`).
* `tdx_bridge`: the family for the pairs `k1 ≤ k2` only gives equal face sets for two clusters of `Π_f` with a
  common path vertex. The pairs `k1 > k2` follow by exchanging the two clusters (role swap).
* `tdx_bridge_R`: the consumer form, for every family `R ⊆ Π_f` with one cluster for each face set.
* `tdx_exists_reps`, `tdx_bridge_reps`: such a family exists, and it meets every face set of `Π_f`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The oriented type of key `k` (keys `1` to `36`): the type, or its mirror image when `m`. -/
def tdxKeyT (k : ℕ) (m : Bool) : ClusterType :=
  if m then (typeList.getD (k - 1) hk01).mirror else typeList.getD (k - 1) hk01

/-- The first type of an ordered pair in orientation `o < 4`: mirrored when `2 ≤ o` (as `T1o`). -/
def tdxT1 (k o : ℕ) : ClusterType := tdxKeyT k (decide (2 ≤ o))

/-- The second type of an ordered pair in orientation `o < 4`: mirrored when `o` is odd (as `T2o`). -/
def tdxT2 (k o : ℕ) : ClusterType := tdxKeyT k (decide (o % 2 = 1))

/-- **The per-pair statement** for the ordered key pair `(k1, k2)` and the faces of length at least `Lmin`: two
clusters of `Π_f` of the oriented types `tdxT1 k1 o`, `tdxT2 k2 o`, whose paths overlap at the placement `a`, have
the same face set. -/
def TdxPairOK (H : HK.HKData G) (Lmin k1 k2 : ℕ) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o L a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
    c2.T = tdxT2 k2 o → H.ρ.faceLen f = L → Lmin ≤ L → a < L →
    (a < (tdxT1 k1 o).path.length ∨ L < a + (tdxT2 k2 o).path.length) →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f → c1.faceSet = c2.faceSet

/-! ### (b) The type of a cluster -/

/-- **(b)** Every oriented type is a key `1 ≤ k ≤ 36` with a mirror flag. -/
theorem tdx_type_cases (T : ClusterType) (hT : T ∈ orientedTypes) :
    ∃ k, 1 ≤ k ∧ k ≤ 36 ∧ ∃ m : Bool, T = tdxKeyT k m := by
  have hlen : typeList.length = 36 := typeList_length
  rcases List.mem_append.1 hT with h | h
  · obtain ⟨i, hi, hiT⟩ := List.mem_iff_getElem.1 h
    refine ⟨i + 1, by omega, by omega, false, ?_⟩
    rw [← hiT]
    simp [tdxKeyT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 h
    obtain ⟨i, hi, hiY⟩ := List.mem_iff_getElem.1 hY
    refine ⟨i + 1, by omega, by omega, true, ?_⟩
    rw [← hiY]
    simp [tdxKeyT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The orientation index of two mirror flags. -/
def tdxOrient (m1 m2 : Bool) : ℕ := (if m1 then 2 else 0) + (if m2 then 1 else 0)

theorem tdxOrient_lt (m1 m2 : Bool) : tdxOrient m1 m2 < 4 := by
  cases m1 <;> cases m2 <;> decide

theorem tdxT1_orient (k : ℕ) (m1 m2 : Bool) : tdxT1 k (tdxOrient m1 m2) = tdxKeyT k m1 := by
  cases m1 <;> cases m2 <;> rfl

theorem tdxT2_orient (k : ℕ) (m1 m2 : Bool) : tdxT2 k (tdxOrient m1 m2) = tdxKeyT k m2 := by
  cases m1 <;> cases m2 <;> rfl

/-! ### The path of a cluster fits in the face -/

/-- The paths of the oriented types have no repeated vertex. -/
theorem tdx_path_nodup : ∀ X ∈ orientedTypes, X.path.Nodup := by
  decide

/-- The path of a cluster is not longer than its face. -/
theorem tdx_path_le {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    c.T.path.length ≤ H.ρ.faceLen f := by
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < H.ρ.faceLen f := by
    have := H.ρ.faceLen_pos c.d₀
    rwa [c.face_d₀] at this
  have h0 : 0 < c.T.path.length := by omega
  have e1 := c.path_eq ⟨0, h0⟩
  have e2 := c.path_eq ⟨H.ρ.faceLen f, hlt⟩
  have hper : H.ρ.fvert c.d₀ (H.ρ.faceLen f) = H.ρ.fvert c.d₀ 0 := by
    have := H.ρ.fvert_faceLen c.d₀
    rwa [c.face_d₀] at this
  have heq : c.φ (c.T.path.get ⟨0, h0⟩) = c.φ (c.T.path.get ⟨H.ρ.faceLen f, hlt⟩) := by
    rw [e1, e2]
    exact hper.symm
  have hg := c.inj heq
  have hnd := tdx_path_nodup c.T c.mem
  have hfin := (List.Nodup.get_inj_iff hnd).1 hg
  have h0L : (0 : ℕ) = H.ρ.faceLen f := congrArg Fin.val hfin
  omega

/-! ### (a) A common path vertex gives a placement in the overlap range -/

/-- The vertex `i` of the dart `fdart d a` is the vertex `i + a` of `d` (copy of `fvert_fdart_shift`). -/
theorem tdx_fvert_fdart_shift (H : HK.HKData G) (d : G.Dart) (a i : ℕ) :
    H.ρ.fvert (H.ρ.fdart d a) i = H.ρ.fvert d (i + a) := by
  unfold RotationSystem.fvert
  rw [fdart_fdart H d a i]

/-- A common path vertex gives indices `i < |P(c2)|`, `j < |P(c1)|` with `(a + i) % L = j` (copy of
`overlap_placement`, `TreeBridge.lean`). -/
theorem tdx_overlap_placement (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) (hm1 : c1.T.path.length ≤ L)
    (hov : ∃ v, v ∈ c1.pathVerts ∧ v ∈ c2.pathVerts) :
    ∃ i, i < c2.T.path.length ∧ ∃ j, j < c1.T.path.length ∧ (a + i) % L = j := by
  obtain ⟨v, hv1, hv2⟩ := hov
  unfold Cluster.pathVerts at hv1 hv2
  obtain ⟨x, hx, h1⟩ := List.mem_map.1 hv1
  obtain ⟨y, hy, h2⟩ := List.mem_map.1 hv2
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hy
  have hjv : H.ρ.fvert c1.d₀ j = v := by
    rw [← c1.path_eq j]
    exact h1
  have hiv : H.ρ.fvert c1.d₀ (i + a) = v := by
    rw [← tdx_fvert_fdart_shift H c1.d₀ a i, ← hd, ← c2.path_eq i]
    exact h2
  have hL0 : H.ρ.faceLen (H.ρ.face c1.d₀) = L := by rw [c1.face_d₀, hL]
  have hjL : (j : ℕ) < H.ρ.faceLen (H.ρ.face c1.d₀) := by
    rw [hL0]
    have : (j : ℕ) < c1.T.path.length := j.isLt
    omega
  have hLpos : 0 < H.ρ.faceLen (H.ρ.face c1.d₀) := by omega
  have hmod : (i + a) % H.ρ.faceLen (H.ρ.face c1.d₀) < H.ρ.faceLen (H.ρ.face c1.d₀) :=
    Nat.mod_lt _ hLpos
  have hfv : H.ρ.fvert c1.d₀ j = H.ρ.fvert c1.d₀ ((i + a) % H.ρ.faceLen (H.ρ.face c1.d₀)) := by
    rw [hjv, ← fvert_mod_faceLen H c1.d₀ (i + a), hiv]
  have heq := H.ρ.fvert_injOn c1.d₀ (H.faceCycle _) hjL hmod hfv
  refine ⟨i, i.isLt, j, j.isLt, ?_⟩
  rw [hL0] at heq
  rw [Nat.add_comm a]
  exact heq.symm

/-- **(a)** A common path vertex of two clusters of `f` gives the placement `a < L` of `c2` relative to `c1`, and
`a` is in the overlap range: `a < |P(c1)|` or `L < a + |P(c2)|`. -/
theorem tdx_overlap_range (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (hov : ∃ v, v ∈ c1.pathVerts ∧ v ∈ c2.pathVerts) :
    ∃ a, a < H.ρ.faceLen f ∧ c2.d₀ = H.ρ.fdart c1.d₀ a ∧
      (a < c1.T.path.length ∨ H.ρ.faceLen f < a + c2.T.path.length) := by
  have hface : H.ρ.face c2.d₀ = H.ρ.face c1.d₀ := by rw [c2.face_d₀, c1.face_d₀]
  obtain ⟨a, ha, hda⟩ := H.ρ.exists_fdart_eq c1.d₀ hface
  rw [c1.face_d₀] at ha
  obtain ⟨i, hi, j, hj, hij⟩ := tdx_overlap_placement H c1 c2 (H.ρ.faceLen f) a rfl hda.symm
    (tdx_path_le c1) hov
  refine ⟨a, ha, hda.symm, ?_⟩
  by_cases hs : a + i < H.ρ.faceLen f
  · left
    rw [Nat.mod_eq_of_lt hs] at hij
    omega
  · right
    omega

/-! ### The bridge -/

/-- The bridge for an ordered pair of keys `k ≤ k'`. -/
theorem tdx_bridge_ord (H : HK.HKData G) (Lmin : ℕ)
    (hFam : ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → TdxPairOK H Lmin k1 k2)
    {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f) (c c' : Cluster H f) (k k' : ℕ) (m m' : Bool)
    (hk : 1 ≤ k) (hkk : k ≤ k') (hk' : k' ≤ 36) (hT : c.T = tdxKeyT k m) (hT' : c'.T = tdxKeyT k' m')
    (hc : c ∈ PiF H f) (hc' : c' ∈ PiF H f) (hov : ∃ v, v ∈ c.pathVerts ∧ v ∈ c'.pathVerts) :
    c.faceSet = c'.faceSet := by
  obtain ⟨a, ha, hda, hrange⟩ := tdx_overlap_range H c c' hov
  have hT1 : c.T = tdxT1 k (tdxOrient m m') := by rw [tdxT1_orient]; exact hT
  have hT2 : c'.T = tdxT2 k' (tdxOrient m m') := by rw [tdxT2_orient]; exact hT'
  rw [hT1, hT2] at hrange
  exact hFam k k' hk hkk hk' f c c' (tdxOrient m m') (H.ρ.faceLen f) a (tdxOrient_lt m m') hT1 hT2
    rfl hL ha hrange hda hc hc'

/-- **The bridge.** If the per-pair statement holds for every pair of keys `k1 ≤ k2`, then two clusters of `Π_f`
with a common path vertex have the same face set, on every face of length at least `Lmin`. The pairs `k1 > k2` are
not needed: they follow by exchanging the two clusters. -/
theorem tdx_bridge (H : HK.HKData G) (Lmin : ℕ)
    (hFam : ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → TdxPairOK H Lmin k1 k2)
    {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f) (c c' : Cluster H f) (hc : c ∈ PiF H f)
    (hc' : c' ∈ PiF H f) (x : V) (hx : x ∈ c.pathVerts) (hx' : x ∈ c'.pathVerts) :
    c.faceSet = c'.faceSet := by
  obtain ⟨k, hk1, hk36, m, hT⟩ := tdx_type_cases c.T c.mem
  obtain ⟨k', hk1', hk36', m', hT'⟩ := tdx_type_cases c'.T c'.mem
  rcases le_total k k' with h | h
  · exact tdx_bridge_ord H Lmin hFam hL c c' k k' m m' hk1 h hk36' hT hT' hc hc' ⟨x, hx, hx'⟩
  · exact (tdx_bridge_ord H Lmin hFam hL c' c k' k m' m hk1' h hk36 hT' hT hc' hc
      ⟨x, hx', hx⟩).symm

/-- **The consumer form** (the first condition of `LargeInputs` and `LargeInputsR`): in a family `R ⊆ Π_f` with one
cluster for each face set, distinct clusters have no common path vertex. -/
theorem tdx_bridge_R (H : HK.HKData G) (Lmin : ℕ)
    (hFam : ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → TdxPairOK H Lmin k1 k2)
    {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f) (R : Finset (Cluster H f))
    (hR : ∀ c ∈ R, c ∈ PiF H f) (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c') :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
  intro c hc c' hc' hne x hx hx'
  exact hne (hinj c hc c' hc' (tdx_bridge H Lmin hFam hL c c' (hR c hc) (hR c' hc') x hx hx'))

/-- A family of clusters of `Π_f` with one cluster for each face set of `Π_f`. -/
theorem tdx_exists_reps (H : HK.HKData G) (f : H.ρ.Face) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c') := by
  classical
  let S : Set (Finset H.ρ.Face) := {s | ∃ c ∈ PiF H f, c.faceSet = s}
  have hS : S.Finite := Set.toFinite S
  have hex : ∀ s : {s // s ∈ hS.toFinset}, ∃ c ∈ PiF H f, c.faceSet = s.1 :=
    fun s => hS.mem_toFinset.1 s.2
  let rep : {s // s ∈ hS.toFinset} → Cluster H f := fun s => Classical.choose (hex s)
  have hrep : ∀ s, rep s ∈ PiF H f ∧ (rep s).faceSet = s.1 := fun s => Classical.choose_spec (hex s)
  refine ⟨hS.toFinset.attach.image rep, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hc
    exact (hrep s).1
  · intro c hc
    have hs : c.faceSet ∈ hS.toFinset := hS.mem_toFinset.2 ⟨c, hc, rfl⟩
    exact ⟨rep ⟨c.faceSet, hs⟩, Finset.mem_image.2 ⟨⟨c.faceSet, hs⟩, Finset.mem_attach _ _, rfl⟩,
      (hrep _).2⟩
  · intro c hc c' hc' heq
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hc'
    have hss : s = s' := Subtype.ext (by rw [← (hrep s).2, ← (hrep s').2]; exact heq)
    rw [hss]

/-- **3.4(1) for the consumers**, from the per-pair family: on every face of length at least `Lmin` there is a
family `R ⊆ Π_f` that meets every face set of `Π_f`, in which distinct clusters have no common path vertex. -/
theorem tdx_bridge_reps (H : HK.HKData G) (Lmin : ℕ)
    (hFam : ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → TdxPairOK H Lmin k1 k2)
    {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) := by
  obtain ⟨R, hR, hcov, hinj⟩ := tdx_exists_reps H f
  exact ⟨R, hR, hcov, tdx_bridge_R H Lmin hFam hL R hR hinj⟩

#print axioms tdx_type_cases
#print axioms tdx_path_le
#print axioms tdx_overlap_range
#print axioms tdx_bridge
#print axioms tdx_bridge_R
#print axioms tdx_bridge_reps

end Erdos64.Planar.HK.S3.Tree
