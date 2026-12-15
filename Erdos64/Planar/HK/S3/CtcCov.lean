/-
Erdős Problem 64 for cubic planar graphs: which cluster vertices can lie on `f` (Track CTC).
-/
module

public import Erdos64.Planar.HK.S3.CtcCertSound

/-!
# Contact faces

For a type `T`:

* `ctcRowT T v`: `v` is not a path vertex and lies on a face of `T` with two consecutive path vertices (a row face).
  Such a vertex is never on `f` (row no-contact).
* `ctcPartT T v`: `v` lies on a face of `T` whose other vertices all satisfy `ctcRowT`. Such a vertex is never on `f`
  either: by the partner lemma another vertex of that face would be on `f`. (Vertex 6 of key 21.)
* `ctcCovT T tf`: every vertex of `T` is a path vertex, `ctcRowT`, `ctcPartT`, or lies on a face of the list `tf`.
* `ctcTF k`: the contact faces of key `k` (22, 23, 24, 36: `[3]`; 27: `[4]`; 26: `[3, 4]`; 25: `[3, 4, 5]`; else `[]`).
  `ctc_cov_all` checks `ctcCovT (tdxKeyT k m) (ctcTF k)` for all keys and both orientations.

`ctc_vertex_casesW`: in a W realization of `pairOf T1 T2 L a order` with `L ≥ 4`, a cluster vertex on `f` is a path
vertex or lies on a contact face of its type.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `v` is not a path vertex of `T` and lies on a row face of `T`. -/
def ctcRowT (T : ClusterType) (v : ℕ) : Bool :=
  !((T.path.map Fin.val).contains v) &&
    (List.range T.faces.length).any fun k => (List.range T.path.length).any fun t => tdxRowWitT T v k t

/-- The face `k` of `T` contains `v`. -/
def ctcOnFace (T : ClusterType) (k v : ℕ) : Bool :=
  match T.faces[k]? with
  | some F => (F.map Fin.val).contains v
  | none => false

/-- `v` lies on a face of `T` whose other vertices are all row vertices. -/
def ctcPartT (T : ClusterType) (v : ℕ) : Bool :=
  (List.range T.faces.length).any fun k =>
    match T.faces[k]? with
    | some F => (F.map Fin.val).contains v && (F.map Fin.val).all fun u => u == v || ctcRowT T u
    | none => false

/-- Every vertex of `T` is a path vertex, a row vertex, a partner-free vertex, or on a face of `tf`. -/
def ctcCovT (T : ClusterType) (tf : List ℕ) : Bool :=
  (List.range T.n).all fun v => (T.path.map Fin.val).contains v || ctcRowT T v || ctcPartT T v ||
    tf.any fun k => ctcOnFace T k v

/-- The contact faces of key `k`. -/
def ctcTF (k : ℕ) : List ℕ :=
  if k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 36 then [3] else if k = 27 then [4] else if k = 26 then [3, 4]
  else if k = 25 then [3, 4, 5] else []

/-- The number of contact faces of key `k`. -/
def ctcC (k : ℕ) : ℕ := (ctcTF k).length

theorem ctc_cov_all :
    (List.range 36).all (fun k => ctcCovT (tdxKeyT (k + 1) false) (ctcTF (k + 1)) &&
      ctcCovT (tdxKeyT (k + 1) true) (ctcTF (k + 1))) = true := by decide +kernel

theorem ctc_cov_key {k : ℕ} (h1 : 1 ≤ k) (h36 : k ≤ 36) (m : Bool) :
    ctcCovT (tdxKeyT k m) (ctcTF k) = true := by
  have h := List.all_eq_true.1 ctc_cov_all (k - 1) (List.mem_range.2 (by omega))
  rw [show k - 1 + 1 = k by omega] at h
  simp only [Bool.and_eq_true] at h
  cases m
  · exact h.1
  · exact h.2

/-- The type of side `s`. -/
def ctcTOf (T1 T2 : ClusterType) (s : ℕ) : ClusterType := if s = 1 then T1 else T2

/-- The index in `faceList` of the face `k` of side `s`. -/
def ctcIdx (T1 : ClusterType) (s k : ℕ) : ℕ := if s = 1 then k + 1 else k + T1.faces.length + 1

theorem ctc_faceList_side {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)} {s k : ℕ}
    (hs : s = 1 ∨ s = 2) {F : List (Fin (ctcTOf T1 T2 s).n)} (hF : (ctcTOf T1 T2 s).faces[k]? = some F) :
    (faceList (pairOf T1 T2 L a order))[ctcIdx T1 s k]? = some (s, F.map Fin.val) := by
  rcases hs with rfl | rfl
  · exact tdx_faceList_side1 T1 T2 L a order hF
  · exact tdx_faceList_side2 T1 T2 L a order hF

theorem ctc_pathOf_pair {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)} {s : ℕ} (hs : s = 1 ∨ s = 2) :
    ctcPathOf (pairOf T1 T2 L a order) s = (ctcTOf T1 T2 s).path.map Fin.val := by
  rcases hs with rfl | rfl <;> simp [ctcPathOf, ctcTOf, pairOf]

theorem ctc_n_pair {T1 T2 : ClusterType} {s v : ℕ} :
    (s = 1 ∧ v < T1.n ∨ s = 2 ∧ v < T2.n) → (s = 1 ∨ s = 2) ∧ v < (ctcTOf T1 T2 s).n := by
  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact ⟨Or.inl rfl, by simpa [ctcTOf] using h⟩
  · exact ⟨Or.inr rfl, by simpa [ctcTOf] using h⟩

/-- A type-level row witness gives a pair-level row witness. -/
theorem ctc_rowT_wit {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)} {s v : ℕ} (hs : s = 1 ∨ s = 2)
    (h : ctcRowT (ctcTOf T1 T2 s) v = true) :
    ∃ i t, ctcRowWit (pairOf T1 T2 L a order) s v i t = true := by
  unfold ctcRowT at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range] at h
  obtain ⟨hnp, k, -, t, -, hw⟩ := h
  obtain ⟨F, hF, hvF, h1, h2, ht⟩ := tdx_rowWit_spec hw
  refine ⟨ctcIdx T1 s k, t, ?_⟩
  unfold ctcRowWit
  rw [ctc_faceList_side hs hF, ctc_pathOf_pair hs]
  have hs0 : s ≠ 0 := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨trivial, hs0⟩, hnp⟩, by simpa using hvF⟩, by simpa using h1⟩, by simpa using h2⟩, by simpa using ht⟩

section W

variable {H : HK.HKData G} {f : H.ρ.Face}

/-- **Which cluster vertices lie on `f`** (W realization of a pair of types). -/
theorem ctc_vertex_casesW {T1 T2 : ClusterType} {L a : ℕ} {order : List (ℕ × ℕ)}
    (Rl : RealizationW H (pairOf T1 T2 L a order) f) (h4 : 4 ≤ L) {tf1 tf2 : List ℕ}
    (hc1 : ctcCovT T1 tf1 = true) (hc2 : ctcCovT T2 tf2 = true) {s v j : ℕ}
    (hsv : s = 1 ∧ v < T1.n ∨ s = 2 ∧ v < T2.n) (hj : j < L) (hvj : Rl.Vr s v = Rl.R j) :
    v ∈ (ctcTOf T1 T2 s).path.map Fin.val ∨
      ∃ k ∈ (if s = 1 then tf1 else tf2), ctcOnFace (ctcTOf T1 T2 s) k v = true := by
  obtain ⟨hs12, hvn⟩ := ctc_n_pair hsv
  have hcov : ctcCovT (ctcTOf T1 T2 s) (if s = 1 then tf1 else tf2) = true := by
    rcases hs12 with rfl | rfl
    · simpa [ctcTOf] using hc1
    · simpa [ctcTOf] using hc2
  have hv := List.all_eq_true.1 hcov v (List.mem_range.2 hvn)
  simp only [Bool.or_eq_true, List.any_eq_true] at hv
  have h4' : 4 ≤ (pairOf T1 T2 L a order).L := h4
  have hsvP : s = 1 ∧ v < (pairOf T1 T2 L a order).n1 ∨ s = 2 ∧ v < (pairOf T1 T2 L a order).n2 := hsv
  rcases hv with ((hp | hrow) | hpart) | htf
  · left
    simpa using hp
  · exfalso
    obtain ⟨i, t, hw⟩ := ctc_rowT_wit (L := L) (a := a) (order := order) hs12 hrow
    exact ctc_rowWit_noContactW Rl h4' hw hsvP hj hvj
  · exfalso
    unfold ctcPartT at hpart
    simp only [List.any_eq_true, List.mem_range] at hpart
    obtain ⟨k, -, hk⟩ := hpart
    rcases hF : (ctcTOf T1 T2 s).faces[k]? with _ | F
    · rw [hF] at hk
      exact absurd hk (by simp)
    · rw [hF] at hk
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
      obtain ⟨hvF, hall⟩ := hk
      have hFi := ctc_faceList_side (L := L) (a := a) (order := order) hs12 hF
      have hs0 : s ≠ 0 := by omega
      obtain ⟨u, hu, huv, j', hj', hVu, -⟩ :=
        ctc_partnerW Rl hFi hs0 (by simpa using hvF) hj hvj
      rcases hall u hu with h | h
      · exact huv h
      · obtain ⟨i, t, hw⟩ := ctc_rowT_wit (L := L) (a := a) (order := order) hs12 h
        have hun : u < (ctcTOf T1 T2 s).n := by
          obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
          exact x.isLt
        have hsuP : s = 1 ∧ u < (pairOf T1 T2 L a order).n1 ∨ s = 2 ∧ u < (pairOf T1 T2 L a order).n2 := by
          rcases hs12 with rfl | rfl
          · exact Or.inl ⟨rfl, by simpa [ctcTOf, pairOf] using hun⟩
          · exact Or.inr ⟨rfl, by simpa [ctcTOf, pairOf] using hun⟩
        exact ctc_rowWit_noContactW Rl h4' hw hsuP hj' hVu
  · right
    exact htf

end W

#print axioms ctc_cov_key
#print axioms ctc_vertex_casesW

end Erdos64.Planar.HK.S3.Tree
