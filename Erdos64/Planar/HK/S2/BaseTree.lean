/-
Erdős Problem 64 for cubic planar graphs: the boundary of a tree of faces (fact F2.3 of the
blueprint, [HK] Lemma 2.2 (1) without the arithmetic).
-/
module

public import Erdos64.Planar.HK.S2.Base

/-!
# The boundary of a tree of faces

Let `f 0, …, f n` be distinct normal faces such that each `f i` with `1 ≤ i ≤ n` is adjacent to
exactly one earlier face (a *leaf order* of the adjacency tree; `HK.HKData.FaceAdj`). Then the
faces, glued along their common edges, bound a cycle of length `∑ |f i| - 2 n` whose vertices are
the vertices of the faces (`HK.HKData.exists_isCyc_tree`, from the chain lemma
`CycleList.exists_isCyc_chain`).

The vertex condition "shares no vertex with the other earlier faces" of the blueprint is not
assumed: it follows from the edge condition by fact M1
(`RotationSystem.exists_common_edge`).
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset

namespace HK.HKData

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (H : HKData G)

/-- The boundary of a leaf-ordered tree of normal faces is a cycle (fact F2.3). -/
theorem exists_isCyc_tree (n : ℕ) (f : ℕ → H.ρ.Face)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j)
    (hnorm : ∀ i ≤ n, H.Normal (f i))
    (htree : ∀ i, 1 ≤ i → i ≤ n → ∃! j, j < i ∧ H.FaceAdj (f i) (f j)) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + 2 * n = ∑ i ∈ Finset.range (n + 1), H.ρ.faceLen (f i) ∧
      ∀ x, x ∈ l ↔ ∃ i ≤ n, x ∈ H.ρ.faceVerts (f i) := by
  -- a dart of each face, and the dart of the edge glued to the earlier face
  have hD : ∀ i, ∃ D : G.Dart, H.ρ.face D = f i ∧ (1 ≤ i → i ≤ n →
      ∃ j, j < i ∧ D.edge ∈ H.ρ.faceEdges (f j) ∧ ∀ k, k < i → H.FaceAdj (f i) (f k) → k = j) := by
    intro i
    obtain ⟨D₀, hD₀⟩ := Quotient.exists_rep (f i)
    have hD₀' : H.ρ.face D₀ = f i := hD₀
    by_cases h : 1 ≤ i ∧ i ≤ n
    · obtain ⟨j, ⟨hj, hadj⟩, huniq⟩ := htree i h.1 h.2
      obtain ⟨e, he₁, he₂⟩ := hadj
      obtain ⟨D, hDd, hDe⟩ := Finset.mem_image.1 he₁
      refine ⟨D, H.ρ.mem_darts.1 hDd, fun _ _ => ⟨j, hj, ?_, fun k hk hkadj => huniq k ⟨hk, hkadj⟩⟩⟩
      rw [hDe]
      exact he₂
    · exact ⟨D₀, hD₀', fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hDf hDpar using hD
  have hc : ∀ i, i ≤ n → Erdos64.IsCyc G.Adj (H.ρ.faceList (D i)) :=
    fun i _ => H.isCyc_faceList (D i)
  have he : ∀ i, 1 ≤ i → i ≤ n →
      s((D i).fst, (D i).snd) ∈ CycleList.cycEdges (H.ρ.faceList (D i)) := by
    intro i _ _
    rw [H.ρ.mem_cycEdges_faceList_iff]
    exact H.ρ.edge_mem_faceEdges (D i)
  have hm : ∀ i, 1 ≤ i → i ≤ n → ∀ x, x ∈ H.ρ.faceList (D i) →
      (∃ j < i, x ∈ H.ρ.faceList (D j)) → x = (D i).fst ∨ x = (D i).snd := by
    intro i h1 hi x hxi hxj
    obtain ⟨j, hj, hxj⟩ := hxj
    rw [H.ρ.mem_faceList_iff, hDf i] at hxi
    rw [H.ρ.mem_faceList_iff, hDf j] at hxj
    have hne : f i ≠ f j := fun h => by
      have := hinj i hi j (by omega) h
      omega
    obtain ⟨j0, hj0, hedge0, huniq⟩ := hDpar i h1 hi
    obtain ⟨e, he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic hne hxi hxj
    have hjj0 : j = j0 := huniq j hj ⟨e, he1, he2⟩
    subst hjj0
    have hDi : (D i).edge ∈ H.ρ.faceEdges (f i) := by
      rw [← hDf i]
      exact H.ρ.edge_mem_faceEdges (D i)
    have hx : x ∈ (D i).edge :=
      H.common_vertex_mem_edge hne (Or.inl (hnorm i hi)) hDi hedge0 hxi hxj
    exact (RotationSystem.mem_edge_iff (D i) x).1 hx
  have ho : ∀ i, 1 ≤ i → i ≤ n → ∃! j, j < i ∧
      s((D i).fst, (D i).snd) ∈ CycleList.cycEdges (H.ρ.faceList (D j)) := by
    intro i h1 hi
    obtain ⟨j0, hj0, hedge0, huniq⟩ := hDpar i h1 hi
    have hmemj : ∀ j, s((D i).fst, (D i).snd) ∈ CycleList.cycEdges (H.ρ.faceList (D j)) ↔
        (D i).edge ∈ H.ρ.faceEdges (f j) := by
      intro j
      rw [H.ρ.mem_cycEdges_faceList_iff, hDf j]
      exact Iff.rfl
    refine ⟨j0, ⟨hj0, (hmemj j0).2 hedge0⟩, ?_⟩
    rintro j ⟨hj, hjmem⟩
    have hDi : (D i).edge ∈ H.ρ.faceEdges (f i) := by
      rw [← hDf i]
      exact H.ρ.edge_mem_faceEdges (D i)
    exact huniq j hj ⟨(D i).edge, hDi, (hmemj j).1 hjmem⟩
  obtain ⟨B, hB, hlen, hvert, -⟩ :=
    CycleList.exists_isCyc_chain G.symm (fun i => H.ρ.faceList (D i)) (fun i => (D i).fst)
      (fun i => (D i).snd) n hc he hm ho
  refine ⟨B, hB, ?_, ?_⟩
  · have hsum : ∑ i ∈ Finset.range (n + 1), (H.ρ.faceList (D i)).length =
        ∑ i ∈ Finset.range (n + 1), H.ρ.faceLen (f i) :=
      Finset.sum_congr rfl fun i _ => by rw [H.ρ.length_faceList, hDf i]
    exact hlen.trans hsum
  · intro x
    rw [hvert x]
    simp only [H.ρ.mem_faceList_iff, hDf]

/-- The boundary of a path `a – m – b` of three normal faces, where `m` is adjacent to `a` and to
`b`, and `a` is not adjacent to `b`: a cycle of length `|a| + |m| + |b| - 4`. -/
theorem exists_isCyc_path (a m b : H.ρ.Face) (ha : H.Normal a) (hm : H.Normal m)
    (hb : H.Normal b) (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) (hma : H.FaceAdj m a)
    (hmb' : H.FaceAdj m b) (hnab : ¬ H.FaceAdj a b) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + 4 = H.ρ.faceLen a + H.ρ.faceLen m + H.ρ.faceLen b := by
  let f : ℕ → H.ρ.Face := fun i => if i = 0 then a else if i = 1 then m else b
  have f0 : f 0 = a := rfl
  have f1 : f 1 = m := rfl
  have f2 : f 2 = b := rfl
  have hinj : ∀ i ≤ 2, ∀ j ≤ 2, f i = f j → i = j := by
    intro i hi j hj hij
    interval_cases i <;> interval_cases j
    · rfl
    · rw [f0, f1] at hij
      exact absurd hij ham
    · rw [f0, f2] at hij
      exact absurd hij hab
    · rw [f0, f1] at hij
      exact absurd hij.symm ham
    · rfl
    · rw [f1, f2] at hij
      exact absurd hij hmb
    · rw [f0, f2] at hij
      exact absurd hij.symm hab
    · rw [f1, f2] at hij
      exact absurd hij.symm hmb
    · rfl
  have hnorm : ∀ i ≤ 2, H.Normal (f i) := by
    intro i hi
    interval_cases i
    · rw [f0]
      exact ha
    · rw [f1]
      exact hm
    · rw [f2]
      exact hb
  have htree : ∀ i, 1 ≤ i → i ≤ 2 → ∃! j, j < i ∧ H.FaceAdj (f i) (f j) := by
    intro i h1 hi
    interval_cases i
    · refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
      · rw [f1, f0]
        exact hma
      · have hj0 : j < 1 := hj.1
        omega
    · refine ⟨1, ⟨by norm_num, ?_⟩, ?_⟩
      · rw [f2, f1]
        exact H.faceAdj_comm hmb'
      · rintro j ⟨hj, hadj⟩
        interval_cases j
        · rw [f2, f0] at hadj
          exact absurd (H.faceAdj_comm hadj) hnab
        · rfl
  obtain ⟨l, hl, hlen, -⟩ := H.exists_isCyc_tree 2 f hinj hnorm htree
  refine ⟨l, hl, ?_⟩
  have hsum : ∑ i ∈ Finset.range (2 + 1), H.ρ.faceLen (f i) =
      H.ρ.faceLen a + H.ρ.faceLen m + H.ρ.faceLen b := by
    simp [Finset.sum_range_succ, f0, f1, f2]
  omega

/-- The same for a path `a – m – b` whose end faces `a`, `b` are vertex-disjoint. -/
theorem exists_isCyc_path_of_disjoint (a m b : H.ρ.Face) (ha : H.Normal a) (hm : H.Normal m)
    (hb : H.Normal b) (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) (hma : H.FaceAdj m a)
    (hmb' : H.FaceAdj m b) (hd : Disjoint (H.ρ.faceVerts a) (H.ρ.faceVerts b)) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + 4 = H.ρ.faceLen a + H.ρ.faceLen m + H.ρ.faceLen b :=
  H.exists_isCyc_path a m b ha hm hb ham hmb hab hma hmb' (H.not_faceAdj_of_disjoint hd)

end HK.HKData

end Erdos64.Planar
