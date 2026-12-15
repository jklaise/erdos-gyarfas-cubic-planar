/-
Erdős Problem 64 for cubic planar graphs: distinct neighbour faces of a `7`-face (Lemma 1.3).
-/
module

public import Erdos64.Planar.HK.S5.CycDeg
public import Erdos64.Planar.HK.S5.Star
public import Erdos64.Planar.HK.S5.Seven2

/-!
# Distinct neighbour faces of a `7`-face

Two distinct positions `j ≠ k` of a `7`-face `g = face d₀` have distinct neighbour faces. If
`nbr j = nbr k = h`, Lemma 1.3 (`HKData.lemma13`) makes every pair of distinct vertices of `g ∩ h`
an edge of the boundary cycle of `g`. Some vertex of that cycle then has three distinct
cycle-neighbours, which contradicts `cycDeg_two_nbrs`. No length of `h` is used.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset Erdos64.Planar.CycleList

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The consecutive pairs of `g 0, …, g (m+1)`, with the last entry `g (m+1)` given explicitly. -/
theorem distinct7_pathEdges_range_map {α : Type*} (g : ℕ → α) : ∀ m : ℕ,
    pathEdges ((List.range (m + 1)).map g ++ [g (m + 1)]) =
      (List.range (m + 1)).map (fun i => s(g i, g (i + 1)))
  | 0 => by simp [pathEdges]
  | m + 1 => by
    have ih := distinct7_pathEdges_range_map g m
    have h2 : (List.range (m + 1 + 1)).map g ++ [g (m + 1 + 1)] =
        (List.range (m + 1)).map g ++ [g (m + 1), g (m + 1 + 1)] := by
      simp [List.range_succ]
    rw [h2, pathEdges_append_pair, ih]
    simp [List.range_succ]

/-- The vertices of a face repeat with the face length. -/
theorem distinct7_fvert_add_faceLen (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fvert d₀ (i + H.ρ.faceLen (H.ρ.face d₀)) = H.ρ.fvert d₀ i := by
  unfold RotationSystem.fvert
  rw [H.ρ.fdart_add_faceLen]

/-- The cycle edges of the face list of `d₀` are the consecutive pairs of the face. -/
theorem distinct7_cycEdges_faceList (H : HK.HKData G) (d₀ : G.Dart) :
    cycEdges (H.ρ.faceList d₀) =
      (List.range (H.ρ.faceLen (H.ρ.face d₀))).map
        (fun i => s(H.ρ.fvert d₀ i, H.ρ.fvert d₀ (i + 1))) := by
  have h3 := H.three_le_faceLen (H.ρ.face d₀)
  obtain ⟨m, hm⟩ : ∃ m, H.ρ.faceLen (H.ρ.face d₀) = m + 1 :=
    ⟨H.ρ.faceLen (H.ρ.face d₀) - 1, by omega⟩
  have hper : H.ρ.fvert d₀ (m + 1) = H.ρ.fvert d₀ 0 := by
    have := distinct7_fvert_add_faceLen H d₀ 0
    rw [zero_add, hm] at this
    exact this
  have htake : ((List.range (m + 1)).map (H.ρ.fvert d₀)).take 1 = [H.ρ.fvert d₀ 0] := by
    simp [List.range_succ_eq_map]
  unfold cycEdges RotationSystem.faceList
  rw [hm, htake, ← hper]
  exact distinct7_pathEdges_range_map (H.ρ.fvert d₀) m

/-- Membership in the edges of a face: the consecutive pairs of the face. -/
theorem distinct7_mem_faceEdges (H : HK.HKData G) (d₀ : G.Dart) (e : Sym2 V) :
    e ∈ H.ρ.faceEdges (H.ρ.face d₀) ↔
      ∃ i < H.ρ.faceLen (H.ρ.face d₀), s(H.ρ.fvert d₀ i, H.ρ.fvert d₀ (i + 1)) = e := by
  unfold RotationSystem.faceEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨i, hi, hdi⟩ := H.ρ.exists_fdart_eq d₀ (H.ρ.mem_darts.1 hd)
    refine ⟨i, hi, ?_⟩
    rw [← hdi, H.ρ.edge_fdart]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨H.ρ.fdart d₀ i, H.ρ.mem_darts.2 (H.ρ.face_fdart d₀ i), ?_⟩
    rw [H.ρ.edge_fdart]

/-- The cycle edges of the face list are exactly the edges of the face. -/
theorem distinct7_mem_cycEdges (H : HK.HKData G) (d₀ : G.Dart) (e : Sym2 V) :
    e ∈ cycEdges (H.ρ.faceList d₀) ↔ e ∈ H.ρ.faceEdges (H.ρ.face d₀) := by
  rw [distinct7_cycEdges_faceList, distinct7_mem_faceEdges]
  constructor
  · intro he
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 he
    exact ⟨a, List.mem_range.1 ha, hae⟩
  · rintro ⟨i, hi, hie⟩
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, hie⟩

/-- The vertex `fvert d₀ i` lies on the face of `d₀`. -/
theorem distinct7_fvert_mem_faceVerts (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fvert d₀ i ∈ H.ρ.faceVerts (H.ρ.face d₀) := by
  unfold RotationSystem.faceVerts
  exact Finset.mem_image.2 ⟨H.ρ.fdart d₀ i, H.ρ.mem_darts.2 (H.ρ.face_fdart d₀ i), rfl⟩

/-- The vertex `fvert d₀ (i + 1)` lies on the neighbour face across the `i`-th edge. -/
theorem distinct7_fvert_succ_mem_nbr (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fvert d₀ (i + 1) ∈ H.ρ.faceVerts (H.ρ.nbr d₀ i) := by
  unfold RotationSystem.faceVerts RotationSystem.nbr
  exact Finset.mem_image.2
    ⟨(H.ρ.fdart d₀ i).symm, H.ρ.mem_darts.2 rfl, H.ρ.snd_fdart d₀ i⟩

/-- The vertex `fvert d₀ i` lies on the neighbour face across the `i`-th edge. -/
theorem distinct7_fvert_mem_nbr (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fvert d₀ i ∈ H.ρ.faceVerts (H.ρ.nbr d₀ i) := by
  unfold RotationSystem.faceVerts RotationSystem.nbr
  refine Finset.mem_image.2 ⟨H.ρ.fdart ((H.ρ.fdart d₀ i).symm) 1,
    H.ρ.mem_darts.2 (H.ρ.face_fdart _ 1), ?_⟩
  have h := H.ρ.snd_fdart ((H.ρ.fdart d₀ i).symm) 0
  rw [H.ρ.fdart_zero] at h
  exact h.symm

/-- The period `7` of the vertices of a `7`-face. -/
theorem distinct7_fvert_add_seven (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (i : ℕ) :
    H.ρ.fvert d₀ (i + 7) = H.ρ.fvert d₀ i := by
  have := distinct7_fvert_add_faceLen H d₀ i
  rwa [h7] at this

theorem distinct7_fvert_add_seven_mul (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (r q : ℕ) :
    H.ρ.fvert d₀ (r + 7 * q) = H.ρ.fvert d₀ r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 7 * (q + 1) = (r + 7 * q) + 7 by ring, distinct7_fvert_add_seven H d₀ h7, ih]

theorem distinct7_fvert_mod (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (i : ℕ) :
    H.ρ.fvert d₀ (i % 7) = H.ρ.fvert d₀ i := by
  conv_rhs => rw [← Nat.mod_add_div i 7]
  exact (distinct7_fvert_add_seven_mul H d₀ h7 _ _).symm

/-- Distinct residues modulo `7` give distinct vertices of a `7`-face. -/
theorem distinct7_fvert_ne (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (p q : ℕ) (hpq : p % 7 ≠ q % 7) :
    H.ρ.fvert d₀ p ≠ H.ρ.fvert d₀ q := by
  intro h
  have h' : H.ρ.fvert d₀ (p % 7) = H.ρ.fvert d₀ (q % 7) := by
    rw [distinct7_fvert_mod H d₀ h7, distinct7_fvert_mod H d₀ h7, h]
  have hp : p % 7 < H.ρ.faceLen (H.ρ.face d₀) := by rw [h7]; omega
  have hq : q % 7 < H.ρ.faceLen (H.ρ.face d₀) := by rw [h7]; omega
  exact hpq (H.ρ.fvert_injOn d₀ (H.faceCycle _) hp hq h')

theorem distinct7_fvert_mem_faceList (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (i : ℕ) :
    H.ρ.fvert d₀ i ∈ H.ρ.faceList d₀ := by
  rw [RotationSystem.mem_faceList]
  exact ⟨i % 7, by rw [h7]; omega, distinct7_fvert_mod H d₀ h7 i⟩

/-- Three distinct cycle-neighbours of a vertex of a cycle list are impossible. -/
theorem distinct7_three_nbrs_false {L : List V} (hL : Erdos64.IsCyc G.Adj L) {v a b c : V}
    (hv : v ∈ L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : s(v, a) ∈ cycEdges L) (hb : s(v, b) ∈ cycEdges L) (hc : s(v, c) ∈ cycEdges L) :
    False := by
  obtain ⟨u, w, -, -, -, -, -, hx⟩ :=
    cycDeg_two_nbrs (⟨fun _ _ h => h.symm⟩ : Std.Symm G.Adj) hL hv
  rcases hx a ha with h1 | h1 <;> rcases hx b hb with h2 | h2 <;>
    rcases hx c hc with h3 | h3 <;>
    first
    | exact hab (h1.trans h2.symm)
    | exact hac (h1.trans h3.symm)
    | exact hbc (h2.trans h3.symm)

/-- Lemma 1.3 and the boundary cycle: distinct positions of a `7`-face have distinct neighbour
faces. -/
theorem distinct7_nbrs (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (j k : ℕ) (hj : j < 7) (hk : k < 7) (hjk : j ≠ k) :
    H.ρ.nbr d₀ j ≠ H.ρ.nbr d₀ k := by
  intro heq
  have hkh : H.ρ.nbr d₀ k = H.ρ.nbr d₀ j := heq.symm
  have mj0 : H.ρ.fvert d₀ j ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j) := distinct7_fvert_mem_nbr H d₀ j
  have mj1 : H.ρ.fvert d₀ (j + 1) ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j) :=
    distinct7_fvert_succ_mem_nbr H d₀ j
  have mk0 : H.ρ.fvert d₀ k ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j) := by
    rw [← hkh]; exact distinct7_fvert_mem_nbr H d₀ k
  have mk1 : H.ρ.fvert d₀ (k + 1) ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j) := by
    rw [← hkh]; exact distinct7_fvert_succ_mem_nbr H d₀ k
  have hgh : H.ρ.face d₀ ≠ H.ρ.nbr d₀ j := (nbr_adj H d₀ j).2
  have hexc : H.ρ.face d₀ ∉ H.exc ∨ H.ρ.nbr d₀ j ∉ H.exc :=
    Or.inl (fun hm => by have := H.exc_len _ hm; omega)
  -- Lemma 1.3: two shared vertices give a boundary edge of the `7`-face
  have hpair : ∀ p q : ℕ, H.ρ.fvert d₀ p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j) →
      H.ρ.fvert d₀ q ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j) →
      H.ρ.fvert d₀ p ≠ H.ρ.fvert d₀ q →
      s(H.ρ.fvert d₀ p, H.ρ.fvert d₀ q) ∈ cycEdges (H.ρ.faceList d₀) := by
    intro p q hp hq hne
    have := H.lemma13 (H.ρ.face d₀) (H.ρ.nbr d₀ j) hgh hexc _ _ hne
      (distinct7_fvert_mem_faceVerts H d₀ p) (distinct7_fvert_mem_faceVerts H d₀ q) hp hq
    exact (distinct7_mem_cycEdges H d₀ _).2 this.2.1
  -- every boundary edge of the `7`-face is a cycle edge
  have hedge : ∀ m : ℕ,
      s(H.ρ.fvert d₀ m, H.ρ.fvert d₀ (m + 1)) ∈ cycEdges (H.ρ.faceList d₀) := by
    intro m
    refine (distinct7_mem_cycEdges H d₀ _).2 ?_
    have hm : (H.ρ.fdart d₀ m).edge ∈ H.ρ.faceEdges (H.ρ.face d₀) :=
      Finset.mem_image_of_mem (fun d : G.Dart => d.edge)
        (H.ρ.mem_darts.2 (H.ρ.face_fdart d₀ m))
    rw [H.ρ.edge_fdart] at hm
    exact hm
  have hL := H.isCyc_faceList d₀
  by_cases hB : k % 7 = (j + 1) % 7
  · -- `k ≡ j + 1`: the neighbours of `x_j` are `x_{j+1}`, `x_{j+6}`, `x_{k+1}`
    have e1 := hedge j
    have e2 : s(H.ρ.fvert d₀ j, H.ρ.fvert d₀ (j + 6)) ∈ cycEdges (H.ρ.faceList d₀) := by
      have := hedge (j + 6)
      rw [show j + 6 + 1 = j + 7 by ring, distinct7_fvert_add_seven H d₀ h7] at this
      rw [Sym2.eq_swap]
      exact this
    have e3 : s(H.ρ.fvert d₀ j, H.ρ.fvert d₀ (k + 1)) ∈ cycEdges (H.ρ.faceList d₀) :=
      hpair j (k + 1) mj0 mk1 (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
    exact distinct7_three_nbrs_false hL (distinct7_fvert_mem_faceList H d₀ h7 j)
      (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
      (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
      (distinct7_fvert_ne H d₀ h7 _ _ (by omega)) e1 e2 e3
  · by_cases hC : k % 7 = (j + 6) % 7
    · -- `k ≡ j - 1`: the neighbours of `x_{j+1}` are `x_{j+2}`, `x_j`, `x_k`
      have e1 : s(H.ρ.fvert d₀ (j + 1), H.ρ.fvert d₀ (j + 2)) ∈
          cycEdges (H.ρ.faceList d₀) := by
        have := hedge (j + 1)
        rw [show j + 1 + 1 = j + 2 by ring] at this
        exact this
      have e2 : s(H.ρ.fvert d₀ (j + 1), H.ρ.fvert d₀ j) ∈ cycEdges (H.ρ.faceList d₀) := by
        rw [Sym2.eq_swap]
        exact hedge j
      have e3 : s(H.ρ.fvert d₀ (j + 1), H.ρ.fvert d₀ k) ∈ cycEdges (H.ρ.faceList d₀) :=
        hpair (j + 1) k mj1 mk0 (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
      exact distinct7_three_nbrs_false hL (distinct7_fvert_mem_faceList H d₀ h7 (j + 1))
        (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
        (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
        (distinct7_fvert_ne H d₀ h7 _ _ (by omega)) e1 e2 e3
    · -- otherwise the neighbours of `x_j` are `x_{j+1}`, `x_{j+6}`, `x_k`
      have e1 := hedge j
      have e2 : s(H.ρ.fvert d₀ j, H.ρ.fvert d₀ (j + 6)) ∈ cycEdges (H.ρ.faceList d₀) := by
        have := hedge (j + 6)
        rw [show j + 6 + 1 = j + 7 by ring, distinct7_fvert_add_seven H d₀ h7] at this
        rw [Sym2.eq_swap]
        exact this
      have e3 : s(H.ρ.fvert d₀ j, H.ρ.fvert d₀ k) ∈ cycEdges (H.ρ.faceList d₀) :=
        hpair j k mj0 mk0 (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
      exact distinct7_three_nbrs_false hL (distinct7_fvert_mem_faceList H d₀ h7 j)
        (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
        (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
        (distinct7_fvert_ne H d₀ h7 _ _ (by omega)) e1 e2 e3

/-- [HK] Lemma 1.3 for `7`-faces: `Distinct7` holds. -/
theorem distinct7_holds (H : HK.HKData G) : Distinct7 H :=
  fun d₀ h7 j k hj hk hjk _ _ => distinct7_nbrs H d₀ h7 j k hj hk hjk

/-- [HK] 5.2 for `7`-faces, from the sole-sender and δ = 0 claims alone (`Distinct7` is proved). -/
theorem chStar_seven_of_sole_delta (H : HK.HKData G) (hsole : SoleLink7 H)
    (hdelta : Delta0Link7 H) (d₀ : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 :=
  chStar_seven_named H hsole hdelta (distinct7_holds H) d₀ h7

end Erdos64.Planar.HK.S5

end
