/-
Erdős Problem 64 for cubic planar graphs: a `7`-face that receives a link has no `5`-neighbour
(Case 1, δ = 0 of Lemma 5.2).
-/
module

public import Erdos64.Planar.HK.S5.Distinct7
public import Erdos64.Planar.HK.S2.Item211
public import Erdos64.Planar.HK.S2.Setup666

/-!
# Case 1 (δ = 0): a `7`-face that receives a link has no `5`-neighbour

Let `g = face d₀` have length `7`, and let `lnk (spoke d₀ j).symm ≠ 0`. Put
`d = (spoke d₀ j).symm`, `y = fvert d₀ j`, and let `σ = rot (rot d)`.

* The R7(b) pattern gives a `3`-face `face σ` with neighbour lengths `6, 9, 6`.
* `rot³ = id` gives `rot σ = d`, `nbr σ 2 = face (rot (rot σ)) = nbr d₀ j` and
  `nbr σ 0 = face (rot σ) = face d`. So `D = fdart σ 2` is a `Conf9` base whose `Dm 1`, `Dm 2`
  faces are `nbr d₀ j` and `face d`.
* `item211_strong` puts every vertex of these two faces outside every `5`-face.
* `exists_isCyc_three_faces` at `fdart d₀ j` gives a `13`-cycle `C` on the vertices of
  `g ∪ nbr d₀ j ∪ face d` minus `y`.
* A `5`-neighbour `nbr d₀ κ` with `κ` in the three middle positions meets `g` in its edge
  `(x_κ, x_{κ+1})` only. Its spoke end `a'` is off `C`, and `cycDeg_edges_of_nbrs` puts the edge
  `x_κ x_{κ+1}` on `C`. The other three vertices of the face give a path of length `4`, and
  `no_cycle13_replace` gives a `16`-cycle, which `noU7` forbids.
* The positions next to the two `6`-faces contain a label, or are `6`-faces themselves.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset Erdos64.Planar.CycleList Erdos64.Planar.HK.S2.S669

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- Step 1: a link leg into a `7`-receiver forces the R7(b) sender pattern `(6, 9, 6)` on a
`3`-face. -/
theorem delta0_pattern (H : HK.HKData G) (d : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) = 7) (hne : lnk H d ≠ 0) :
    H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 3 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 0 = 6 ∧
      nz H (H.ρ.rot (H.ρ.rot d)) 1 = 9 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 2 = 6 := by
  by_contra hpat
  apply hne
  unfold lnk
  have hA : ¬ (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 3 ∧
      nz H (H.ρ.rot (H.ρ.rot d)) 0 = 6 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 1 = 9 ∧
      nz H (H.ρ.rot (H.ρ.rot d)) 2 = 6 ∧
      7 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm)))) :=
    fun h => hpat ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hB : ¬ (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 3 ∧
      nz H (H.ρ.rot (H.ρ.rot d)) 0 = 6 ∧ nz H (H.ρ.rot (H.ρ.rot d)) 1 = 6 ∧
      nz H (H.ρ.rot (H.ρ.rot d)) 2 = 6 ∧
      9 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm)))) :=
    fun h => by have := h.2.2.2.2; omega
  have hC : ¬ (H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 5 ∧
      (∀ k < 5, nz H (H.ρ.rot (H.ρ.rot d)) k = 6) ∧
      10 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm)))) :=
    fun h => by have := h.2.2; omega
  simp only [hA, hB, hC, ↓reduceIte, add_zero, ite_self]

/-- A `3`-face has period `3` in its neighbour lengths. -/
theorem delta0_nz_three (H : HK.HKData G) (σ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face σ) = 3)
    (k : ℕ) : nz H σ (k + 3) = nz H σ k := by
  unfold nz RotationSystem.nbr
  rw [show k + 3 = k + H.ρ.faceLen (H.ρ.face σ) by omega, H.ρ.fdart_add_faceLen]

/-- The R7(b) sender `σ` gives a `Conf9` base at `fdart σ 2`. -/
theorem delta0_conf9 (H : HK.HKData G) (σ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face σ) = 3)
    (h0 : nz H σ 0 = 6) (h1 : nz H σ 1 = 9) (h2 : nz H σ 2 = 6) :
    Conf9 H (H.ρ.fdart σ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [H.ρ.face_fdart]; exact h3
  · show nz H (H.ρ.fdart σ 2) 0 = 6
    rw [nz_fdart]; simpa using h2
  · show nz H (H.ρ.fdart σ 2) 1 = 6
    rw [nz_fdart, show (2:ℕ) + 1 = 0 + 3 from rfl, delta0_nz_three H σ h3 0]; exact h0
  · show nz H (H.ρ.fdart σ 2) 2 = 9
    rw [nz_fdart, show (2:ℕ) + 2 = 1 + 3 from rfl, delta0_nz_three H σ h3 1]; exact h1

/-- The reverse of the second dart of a `3`-face is the double rotation of the first. -/
theorem delta0_fdart_two (H : HK.HKData G) (σ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face σ) = 3) :
    (H.ρ.fdart σ 2).symm = H.ρ.rot (H.ρ.rot σ) := by
  have hsucc : H.ρ.rot (H.ρ.fdart σ 2).symm = σ := by
    have h := H.ρ.fdart_succ σ 2
    rw [H.ρ.facePerm_apply] at h
    rw [← h]
    show H.ρ.fdart σ 3 = σ
    rw [show (3:ℕ) = 0 + H.ρ.faceLen (H.ρ.face σ) by omega, H.ρ.fdart_add_faceLen,
      H.ρ.fdart_zero]
  calc (H.ρ.fdart σ 2).symm = H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart σ 2).symm)) :=
        (H.ρ.rot_rot_rot H.cubic _).symm
    _ = H.ρ.rot (H.ρ.rot σ) := by rw [hsucc]

/-- The face across the second edge of the `3`-face `σ` is `face (rot (rot σ))`. -/
theorem delta0_nbr_two (H : HK.HKData G) (σ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face σ) = 3) :
    H.ρ.nbr σ 2 = H.ρ.face (H.ρ.rot (H.ρ.rot σ)) := by
  unfold RotationSystem.nbr
  rw [delta0_fdart_two H σ h3]

/-- The face across the first edge of the `3`-face `σ` is `face (rot σ)`. -/
theorem delta0_nbr_zero (H : HK.HKData G) (σ : G.Dart) :
    H.ρ.nbr σ 0 = H.ρ.face (H.ρ.rot σ) := by
  unfold RotationSystem.nbr
  rw [H.ρ.fdart_zero, H.ρ.face_rot]

/-- The first `Dm` face of the `Conf9` base `fdart σ 2` is `nbr d₀ j`, where `σ = rot (rot d)`
and `d = (spoke d₀ j).symm`. -/
theorem delta0_dm1 (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) (σ : G.Dart)
    (hσ : σ = H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm)))
    (h3 : H.ρ.faceLen (H.ρ.face σ) = 3) :
    H.ρ.face (Dm H (H.ρ.fdart σ 2) 1) = H.ρ.nbr d₀ j := by
  show H.ρ.face (Erdos64.Planar.HK.S2.ed H (H.ρ.fdart σ 2) 0) = _
  unfold Erdos64.Planar.HK.S2.ed
  rw [H.ρ.fdart_zero, delta0_fdart_two H σ h3]
  have e1 : H.ρ.rot (H.ρ.rot σ) = H.ρ.rot ((H.ρ.spoke d₀ j).symm) := by
    rw [hσ]; exact H.ρ.rot_rot_rot H.cubic _
  rw [e1, H.ρ.face_rot, Dart.symm_symm, H.ρ.face_spoke]

/-- The `3`-face `σ` has `fdart σ 3 = σ`. -/
theorem delta0_fdart_three (H : HK.HKData G) (σ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face σ) = 3) :
    H.ρ.fdart σ 3 = σ := by
  rw [show (3:ℕ) = 0 + H.ρ.faceLen (H.ρ.face σ) by omega, H.ρ.fdart_add_faceLen, H.ρ.fdart_zero]

/-- The second `Dm` face of the `Conf9` base `fdart σ 2` is `face d`, where `d = (spoke d₀ j).symm`. -/
theorem delta0_dm2 (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) (σ : G.Dart)
    (hσ : σ = H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm)))
    (h3 : H.ρ.faceLen (H.ρ.face σ) = 3) :
    H.ρ.face (Dm H (H.ρ.fdart σ 2) 2) = H.ρ.face ((H.ρ.spoke d₀ j).symm) := by
  show H.ρ.face (Erdos64.Planar.HK.S2.ed H (H.ρ.fdart σ 2) 1) = _
  unfold Erdos64.Planar.HK.S2.ed
  have hD : H.ρ.fdart (H.ρ.fdart σ 2) 1 = σ := by
    rw [fdart_fdart' H σ 2 1]
    exact delta0_fdart_three H σ h3
  have hrot : H.ρ.rot σ = (H.ρ.spoke d₀ j).symm := by
    rw [hσ]; exact H.ρ.rot_rot_rot H.cubic _
  rw [hD, ← H.ρ.face_rot, hrot]

/-- The rotation preserves the tail of a dart. -/
theorem delta0_rot_fst (H : HK.HKData G) (x : G.Dart) : (H.ρ.rot x).fst = x.fst := by
  simpa using H.ρ.fst_rot_iterate 1 x

/-- The spoke at `j` starts at `fvert d₀ j`. -/
theorem delta0_spoke_fst (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    (H.ρ.spoke d₀ j).fst = H.ρ.fvert d₀ j :=
  delta0_rot_fst H (H.ρ.fdart d₀ j)

/-- The boundary edges of a face are cycle edges of its face list. -/
theorem delta0_hedge (H : HK.HKData G) (d₀ : G.Dart) (m : ℕ) :
    s(H.ρ.fvert d₀ m, H.ρ.fvert d₀ (m + 1)) ∈ cycEdges (H.ρ.faceList d₀) := by
  refine (distinct7_mem_cycEdges H d₀ _).2 ?_
  have hm : (H.ρ.fdart d₀ m).edge ∈ H.ρ.faceEdges (H.ρ.face d₀) :=
    Finset.mem_image_of_mem (fun d : G.Dart => d.edge)
      (H.ρ.mem_darts.2 (H.ρ.face_fdart d₀ m))
  rw [H.ρ.edge_fdart] at hm
  exact hm

/-- Every vertex of a `Dm` face of a `Conf9` base is a label. -/
theorem delta0_label (H : HK.HKData G) (D : G.Dart) (hS : Conf9 H D) (m : Fin 4) (z : V)
    (hz : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H D m))) : ∃ c : Fin 15, W H D c = z := by
  obtain ⟨j, hj, hjz⟩ := (H.ρ.mem_faceVerts_iff_exists (Dm H D m) z).1 hz
  have hflen9 : flen m ≤ 9 := by fin_cases m <;> simp [flen]
  have hlen : j < flen m := by rw [faceLen_Dm hS] at hj; exact hj
  have hj9 : j < 9 := lt_of_lt_of_le hlen hflen9
  refine ⟨vlab m ⟨j, hj9⟩, ?_⟩
  rw [posMem hS m ⟨j, hj9⟩ hlen]
  exact hjz

/-- A `5`-face avoids every vertex of a `Dm` face of a `Conf9` base (`item211_strong`). -/
theorem delta0_no5 (H : HK.HKData G) (D : G.Dart) (hS : Conf9 H D) (q : H.ρ.Face)
    (hq : H.ρ.faceLen q = 5) (z : V) (hzq : z ∈ H.ρ.faceVerts q) (m : Fin 4)
    (hz : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H D m))) : False := by
  obtain ⟨c, rfl⟩ := delta0_label H D hS m z hz
  have hF : ∀ m' : Fin 4, q ≠ H.ρ.face (Dm H D m') := by
    intro m' hm'
    have h := faceLen_Dm hS m'
    rw [← hm', hq] at h
    fin_cases m' <;> simp [flen] at h
  rcases item211_strong hS hF (Or.inl hq) with h | ⟨h9, -, -⟩
  · exact h c hzq
  · omega

/-- The face of `x_{k₀}` for `k₀ = (j+6) % 7` is `face (spoke d₀ j).symm`. -/
theorem delta0_nbr_k0 (H : HK.HKData G) (d₀ : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7)
    (j : ℕ) (hj : j < 7) :
    H.ρ.nbr d₀ ((j + 6) % 7) = H.ρ.face ((H.ρ.spoke d₀ j).symm) := by
  have e : H.ρ.fvert d₀ ((j + 6) % 7 + 1) = H.ρ.fvert d₀ j := by
    rw [← distinct7_fvert_mod H d₀ h7 ((j + 6) % 7 + 1), ← distinct7_fvert_mod H d₀ h7 j]
    congr 1
    omega
  have hmem : (H.ρ.fdart d₀ j).fst ∈ H.ρ.faceVerts (H.ρ.nbr d₀ ((j + 6) % 7)) := by
    have h := distinct7_fvert_succ_mem_nbr H d₀ ((j + 6) % 7)
    rw [e] at h
    exact h
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart d₀ j) hmem with h | h | h
  · exact absurd (by rw [← H.ρ.face_fdart d₀ j]; exact h.symm) (nbr_adj H d₀ ((j + 6) % 7)).2
  · exact absurd (h.trans (H.ρ.face_spoke d₀ j))
      (distinct7_nbrs H d₀ h7 ((j + 6) % 7) j (by omega) hj (by omega))
  · rw [h, show H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j)) = H.ρ.rot (H.ρ.spoke d₀ j) from rfl,
      H.ρ.face_rot]

/-- Lemma 1.3 and the boundary cycle: a `5`-face at a position `κ` meets the `7`-face `g` only in
the endpoints `x_κ`, `x_{κ+1}` of its edge. -/
theorem delta0_meet (H : HK.HKData G) (d₀ : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7)
    (κ : ℕ) (z : V) (hz1 : z ∈ H.ρ.faceVerts (H.ρ.nbr d₀ κ))
    (hz2 : z ∈ H.ρ.faceVerts (H.ρ.face d₀)) :
    z = H.ρ.fvert d₀ κ ∨ z = H.ρ.fvert d₀ (κ + 1) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hzκ, hzκ1⟩ := hcon
  have hgh : H.ρ.face d₀ ≠ H.ρ.nbr d₀ κ := (nbr_adj H d₀ κ).2
  have hexc : H.ρ.face d₀ ∉ H.exc ∨ H.ρ.nbr d₀ κ ∉ H.exc :=
    Or.inl (fun hm => by have := H.exc_len _ hm; omega)
  have hpair : ∀ p q : V, p ≠ q → p ∈ H.ρ.faceVerts (H.ρ.nbr d₀ κ) →
      q ∈ H.ρ.faceVerts (H.ρ.nbr d₀ κ) → p ∈ H.ρ.faceVerts (H.ρ.face d₀) →
      q ∈ H.ρ.faceVerts (H.ρ.face d₀) → s(p, q) ∈ cycEdges (H.ρ.faceList d₀) := by
    intro p q hpq hp hq hpg hqg
    have := H.lemma13 (H.ρ.face d₀) (H.ρ.nbr d₀ κ) hgh hexc p q hpq hpg hqg hp hq
    exact (distinct7_mem_cycEdges H d₀ _).2 this.2.1
  have eκ : s(H.ρ.fvert d₀ κ, z) ∈ cycEdges (H.ρ.faceList d₀) :=
    hpair _ _ (fun h => hzκ h.symm) (distinct7_fvert_mem_nbr H d₀ κ) hz1
      (distinct7_fvert_mem_faceVerts H d₀ κ) hz2
  have eκ1 : s(H.ρ.fvert d₀ (κ + 1), z) ∈ cycEdges (H.ρ.faceList d₀) :=
    hpair _ _ (fun h => hzκ1 h.symm) (distinct7_fvert_succ_mem_nbr H d₀ κ) hz1
      (distinct7_fvert_mem_faceVerts H d₀ (κ + 1)) hz2
  have hL := H.isCyc_faceList d₀
  have hv : ∀ i, H.ρ.fvert d₀ i ∈ H.ρ.faceList d₀ :=
    fun i => distinct7_fvert_mem_faceList H d₀ h7 i
  have eκ6 : s(H.ρ.fvert d₀ κ, H.ρ.fvert d₀ (κ + 6)) ∈ cycEdges (H.ρ.faceList d₀) := by
    have h := delta0_hedge H d₀ (κ + 6)
    rw [show κ + 6 + 1 = κ + 7 by ring, distinct7_fvert_add_seven H d₀ h7] at h
    rw [Sym2.eq_swap]
    exact h
  by_cases hz6 : z = H.ρ.fvert d₀ (κ + 6)
  · -- `z = x_{κ+6}`: the neighbours of `x_{κ+1}` are `x_κ`, `x_{κ+2}`, `z`
    have eA : s(H.ρ.fvert d₀ (κ + 1), H.ρ.fvert d₀ κ) ∈ cycEdges (H.ρ.faceList d₀) := by
      rw [Sym2.eq_swap]
      exact delta0_hedge H d₀ κ
    have eB : s(H.ρ.fvert d₀ (κ + 1), H.ρ.fvert d₀ (κ + 2)) ∈
        cycEdges (H.ρ.faceList d₀) := delta0_hedge H d₀ (κ + 1)
    rw [hz6] at eκ1
    exact distinct7_three_nbrs_false hL (hv (κ + 1))
      (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
      (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
      (distinct7_fvert_ne H d₀ h7 _ _ (by omega)) eA eB eκ1
  · -- otherwise the neighbours of `x_κ` are `x_{κ+1}`, `x_{κ+6}`, `z`
    exact distinct7_three_nbrs_false hL (hv κ)
      (distinct7_fvert_ne H d₀ h7 _ _ (by omega))
      (fun h => hzκ1 h.symm) (fun h => hz6 h.symm)
      (delta0_hedge H d₀ κ) eκ6 eκ

/-- The main case: a `5`-neighbour `nbr d₀ k` with `k` in the three middle positions gives a
`16`-cycle, which `noU7` forbids. -/
theorem delta0_main (H : HK.HKData G) (d₀ : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7)
    (j k : ℕ) (hj : j < 7) (hk : k < 7) (hr : 2 ≤ (k + 7 - j) % 7 ∧ (k + 7 - j) % 7 ≤ 4)
    (hF1len : H.ρ.faceLen (H.ρ.nbr d₀ j) = 6)
    (hF2len : H.ρ.faceLen (H.ρ.face ((H.ρ.spoke d₀ j).symm)) = 6)
    (hlab : ∀ q : H.ρ.Face, H.ρ.faceLen q = 5 → ∀ z ∈ H.ρ.faceVerts q,
      z ∉ H.ρ.faceVerts (H.ρ.nbr d₀ j) ∧
        z ∉ H.ρ.faceVerts (H.ρ.face ((H.ρ.spoke d₀ j).symm)))
    (hq5 : H.ρ.faceLen (H.ρ.nbr d₀ k) = 5) : False := by
  have hf0 : H.ρ.face (H.ρ.fdart d₀ j) = H.ρ.face d₀ := H.ρ.face_fdart d₀ j
  have hf1 : H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ j)) = H.ρ.nbr d₀ j := H.ρ.face_spoke d₀ j
  have hf2 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j))) =
      H.ρ.face ((H.ρ.spoke d₀ j).symm) := by
    rw [show H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j)) = H.ρ.rot (H.ρ.spoke d₀ j) from rfl,
      H.ρ.face_rot]
  have hn0 : H.Normal (H.ρ.face (H.ρ.fdart d₀ j)) := fun hm => by
    have := H.exc_len _ hm
    rw [hf0, h7] at this
    omega
  have hn1 : H.Normal (H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ j))) := fun hm => by
    have := H.exc_len _ hm
    rw [hf1, hF1len] at this
    omega
  obtain ⟨C, hC, hlenC, hmemC⟩ := H.exists_isCyc_three_faces (H.ρ.fdart d₀ j) hn0 hn1
  rw [hf0, hf1, hf2, h7, hF1len, hF2len] at hlenC
  have hlen13 : C.length = 13 := by omega
  have hmem : ∀ x, x ∈ C ↔ x ≠ H.ρ.fvert d₀ j ∧
      (x ∈ H.ρ.faceVerts (H.ρ.face d₀) ∨ x ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j) ∨
        x ∈ H.ρ.faceVerts (H.ρ.face ((H.ρ.spoke d₀ j).symm))) := by
    intro x
    rw [hmemC x, hf0, hf1, hf2]
    exact Iff.rfl
  -- the `5`-face `q = face δq` at position `k`
  have hk_y : ∀ p, p % 7 ≠ j % 7 → H.ρ.fvert d₀ p ≠ H.ρ.fvert d₀ j :=
    fun p hp => distinct7_fvert_ne H d₀ h7 p j hp
  have hk_C : H.ρ.fvert d₀ k ∈ C := (hmem _).2
    ⟨hk_y k (by omega), Or.inl (distinct7_fvert_mem_faceVerts H d₀ k)⟩
  have hk1_C : H.ρ.fvert d₀ (k + 1) ∈ C := (hmem _).2
    ⟨hk_y (k + 1) (by omega), Or.inl (distinct7_fvert_mem_faceVerts H d₀ (k + 1))⟩
  have hk6_C : H.ρ.fvert d₀ (k + 6) ∈ C := (hmem _).2
    ⟨hk_y (k + 6) (by omega), Or.inl (distinct7_fvert_mem_faceVerts H d₀ (k + 6))⟩
  -- the spoke end `a'` of `x_k` lies on `q` and off `C`
  have hsn : (H.ρ.spoke d₀ k).snd = H.ρ.fvert (H.ρ.spoke d₀ k) 1 := by
    have := H.ρ.snd_fdart (H.ρ.spoke d₀ k) 0
    rwa [H.ρ.fdart_zero] at this
  have ha'_q : (H.ρ.spoke d₀ k).snd ∈ H.ρ.faceVerts (H.ρ.nbr d₀ k) := by
    have h := distinct7_fvert_mem_faceVerts H (H.ρ.spoke d₀ k) 1
    rw [← hsn, H.ρ.face_spoke d₀ k] at h
    exact h
  have ha'_ne_k : (H.ρ.spoke d₀ k).snd ≠ H.ρ.fvert d₀ k := by
    intro h
    exact (H.ρ.spoke d₀ k).adj.ne (by rw [delta0_spoke_fst H d₀ k, h])
  have ha'_ne_k1 : (H.ρ.spoke d₀ k).snd ≠ H.ρ.fvert d₀ (k + 1) := by
    intro h
    have heq : H.ρ.spoke d₀ k = H.ρ.fdart d₀ k :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (delta0_spoke_fst H d₀ k)
        (by show (H.ρ.spoke d₀ k).snd = (H.ρ.fdart d₀ k).snd; rw [h, H.ρ.snd_fdart]))
    apply (nbr_adj H d₀ k).2
    rw [← H.ρ.face_fdart d₀ k, ← heq, H.ρ.face_spoke]
  have ha'_not_g : (H.ρ.spoke d₀ k).snd ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hg
    rcases delta0_meet H d₀ h7 k _ ha'_q hg with h | h
    · exact ha'_ne_k h
    · exact ha'_ne_k1 h
  have ha'_not_C : (H.ρ.spoke d₀ k).snd ∉ C := by
    intro hC'
    rcases (hmem _).1 hC' with ⟨-, hg | hF | hF⟩
    · exact ha'_not_g hg
    · exact (hlab _ hq5 _ ha'_q).1 hF
    · exact (hlab _ hq5 _ ha'_q).2 hF
  -- the three neighbours of `x_k`
  have hnb : ∀ z, G.Adj (H.ρ.fvert d₀ k) z →
      z = H.ρ.fvert d₀ (k + 1) ∨ z = H.ρ.fvert d₀ (k + 6) ∨
        z = (H.ρ.spoke d₀ k).snd := by
    intro z hz
    have hfst : (⟨(H.ρ.fvert d₀ k, z), hz⟩ : G.Dart).fst = (H.ρ.fdart d₀ k).fst := rfl
    rcases H.ρ.eq_or_eq_rot_or_eq_rot_rot H.cubic (H.ρ.fdart d₀ k) _ hfst with h | h | h
    · left
      have hz' : z = (H.ρ.fdart d₀ k).snd := congrArg (fun x : G.Dart => x.snd) h
      rw [hz', H.ρ.snd_fdart]
    · right; right
      exact congrArg (fun x : G.Dart => x.snd) h
    · right; left
      have hX : H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ k)) = (H.ρ.fdart d₀ (k + 6)).symm := by
        have hs := H.ρ.fdart_succ d₀ (k + 6)
        rw [H.ρ.facePerm_apply, show k + 6 + 1 = k + H.ρ.faceLen (H.ρ.face d₀) by omega,
          H.ρ.fdart_add_faceLen] at hs
        rw [hs]
        exact H.ρ.rot_rot_rot H.cubic _
      have hz' : z = (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ k))).snd := congrArg (fun x : G.Dart => x.snd) h
      rw [hX] at hz'
      exact hz'
  have hbc : H.ρ.fvert d₀ (k + 1) ≠ H.ρ.fvert d₀ (k + 6) :=
    distinct7_fvert_ne H d₀ h7 _ _ (by omega)
  have hedge_xk : s(H.ρ.fvert d₀ k, H.ρ.fvert d₀ (k + 1)) ∈ cycEdges C :=
    (cycDeg_edges_of_nbrs (⟨fun _ _ h => h.symm⟩ : Std.Symm G.Adj) hC hk_C hk1_C hk6_C
      ha'_not_C hbc hnb).1
  -- the `5`-face `face δq` with `δq = (fdart d₀ k).symm`, and its path around the far side
  have hq_len : H.ρ.faceLen (H.ρ.face ((H.ρ.fdart d₀ k).symm)) = 5 := hq5
  have v0 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 0 = H.ρ.fvert d₀ (k + 1) :=
    H.ρ.snd_fdart d₀ k
  have hfd1 : H.ρ.fdart ((H.ρ.fdart d₀ k).symm) 1 = H.ρ.spoke d₀ k := by
    have hs := H.ρ.fdart_succ ((H.ρ.fdart d₀ k).symm) 0
    rw [H.ρ.fdart_zero, H.ρ.facePerm_apply, Dart.symm_symm] at hs
    exact hs
  have v1 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 1 = H.ρ.fvert d₀ k := by
    show (H.ρ.fdart ((H.ρ.fdart d₀ k).symm) 1).fst = _
    rw [hfd1]
    exact delta0_spoke_fst H d₀ k
  have v2 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2 = (H.ρ.spoke d₀ k).snd := by
    have hs2 := H.ρ.fdart_succ ((H.ρ.fdart d₀ k).symm) 1
    rw [H.ρ.facePerm_apply, hfd1] at hs2
    show (H.ρ.fdart ((H.ρ.fdart d₀ k).symm) 2).fst = _
    rw [show (2:ℕ) = 1 + 1 from rfl, hs2, delta0_rot_fst]
    rfl
  have v5 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) (0 + 5) =
      H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 0 := by
    have := distinct7_fvert_add_faceLen H ((H.ρ.fdart d₀ k).symm) 0
    rwa [hq_len] at this
  have a1 : G.Adj (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 1) (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2) :=
    H.ρ.adj_fvert_succ _ 1
  have a2 : G.Adj (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2) (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3) :=
    H.ρ.adj_fvert_succ _ 2
  have a3 : G.Adj (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3) (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4) :=
    H.ρ.adj_fvert_succ _ 3
  have a4 : G.Adj (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4) (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 0) := by
    have h := H.ρ.adj_fvert_succ ((H.ρ.fdart d₀ k).symm) 4
    rw [show (4:ℕ) + 1 = 0 + 5 from rfl, v5] at h
    exact h
  have hinj : ∀ i i' : ℕ, i < 5 → i' < 5 →
      H.ρ.fvert ((H.ρ.fdart d₀ k).symm) i = H.ρ.fvert ((H.ρ.fdart d₀ k).symm) i' → i = i' :=
    fun i i' hi hi' h => H.ρ.fvert_injOn _ (H.faceCycle _) (by rw [hq_len]; exact hi)
      (by rw [hq_len]; exact hi') h
  have ne23 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2 ≠ H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3 :=
    fun h => by have := hinj 2 3 (by norm_num) (by norm_num) h; omega
  have ne24 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2 ≠ H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4 :=
    fun h => by have := hinj 2 4 (by norm_num) (by norm_num) h; omega
  have ne34 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3 ≠ H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4 :=
    fun h => by have := hinj 3 4 (by norm_num) (by norm_num) h; omega
  have m1 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2 ∉
      [H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3, H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4] := by
    simp only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, or_false]
    exact ⟨ne23, ne24⟩
  have m2 : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3 ∉ [H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4] := by
    simp only [List.mem_singleton]
    exact ne34
  have hn : [H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2, H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3,
      H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4].Nodup :=
    List.nodup_cons.2 ⟨m1, List.nodup_cons.2 ⟨m2, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩⟩⟩
  have hpath : Erdos64.IsPath G.Adj (H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 1 ::
      [H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2, H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3,
        H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4] ++ [H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 0]) :=
    ⟨a1, a2, a3, a4, trivial⟩
  -- the interior vertices of the path are off `C`
  have hcompl : ∀ i : ℕ, (i = 3 ∨ i = 4) → H.ρ.fvert ((H.ρ.fdart d₀ k).symm) i ∉ C := by
    intro i hi hCi
    have hq_i : H.ρ.fvert ((H.ρ.fdart d₀ k).symm) i ∈ H.ρ.faceVerts (H.ρ.nbr d₀ k) :=
      distinct7_fvert_mem_faceVerts H _ i
    rcases (hmem _).1 hCi with ⟨-, hg | hF | hF⟩
    · rcases delta0_meet H d₀ h7 k _ hq_i hg with h | h
      · rw [← v1] at h
        have := hinj i 1 (by omega) (by norm_num) h
        omega
      · rw [← v0] at h
        have := hinj i 0 (by omega) (by norm_num) h
        omega
    · exact (hlab _ hq5 _ hq_i).1 hF
    · exact (hlab _ hq5 _ hq_i).2 hF
  have hpl : ∀ x ∈ [H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2, H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3,
      H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4], x ∉ C := by
    intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h, v2]
      exact ha'_not_C
    · rw [h]
      exact hcompl 3 (Or.inl rfl)
    · rw [h]
      exact hcompl 4 (Or.inr rfl)
  have he' : s(H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 1, H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 0) ∈
      cycEdges C := by
    rw [v1, v0]
    exact hedge_xk
  exact no_cycle13_replace H C hC hlen13 _ _ he'
    [H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 2, H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 3,
      H.ρ.fvert ((H.ρ.fdart d₀ k).symm) 4] hpath hn hpl rfl

/-- The face list of the `Conf9` base gives `Delta0Link7`: a `7`-face that receives a link has no
`5`-neighbour. -/
theorem delta0_link7_holds (H : HK.HKData G) : Delta0Link7 H := by
  intro d₀ h7 j hj hne k hk hq5
  have hrec : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm).symm))) = 7 := by
    rw [Dart.symm_symm, rot_rot_spoke, H.ρ.face_fdart, h7]
  obtain ⟨hs3, hn0, hn1, hn2⟩ := delta0_pattern H ((H.ρ.spoke d₀ j).symm) hrec hne
  obtain ⟨σ, hσ⟩ : ∃ σ : G.Dart, σ = H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm)) := ⟨_, rfl⟩
  rw [← hσ] at hs3 hn0 hn1 hn2
  have hcf := delta0_conf9 H σ hs3 hn0 hn1 hn2
  have hF1 := delta0_dm1 H d₀ j σ hσ hs3
  have hF2 := delta0_dm2 H d₀ j σ hσ hs3
  have hF1len : H.ρ.faceLen (H.ρ.nbr d₀ j) = 6 := by
    rw [← hF1, faceLen_Dm hcf]
    simp [flen]
  have hF2len : H.ρ.faceLen (H.ρ.face ((H.ρ.spoke d₀ j).symm)) = 6 := by
    rw [← hF2, faceLen_Dm hcf]
    simp [flen]
  have hlab : ∀ q : H.ρ.Face, H.ρ.faceLen q = 5 → ∀ z ∈ H.ρ.faceVerts q,
      z ∉ H.ρ.faceVerts (H.ρ.nbr d₀ j) ∧
        z ∉ H.ρ.faceVerts (H.ρ.face ((H.ρ.spoke d₀ j).symm)) := by
    intro q hq z hzq
    exact ⟨fun hz => delta0_no5 H _ hcf q hq z hzq 1 (by rw [hF1]; exact hz),
      fun hz => delta0_no5 H _ hcf q hq z hzq 2 (by rw [hF2]; exact hz)⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (k + 7 - j) % 7 := ⟨_, rfl⟩
  have hr7 : r < 7 := by omega
  interval_cases r
  · -- `k = j`: the face is `nbr d₀ j`, of length `6`
    have hkj : k = j := by omega
    rw [hkj, hF1len] at hq5
    omega
  · -- `k ≡ j + 1`: `x_k = x_{j+1}` lies on `nbr d₀ j`
    have hk1 : H.ρ.fvert d₀ k = H.ρ.fvert d₀ (j + 1) := by
      rw [show k = (j + 1) % 7 by omega, distinct7_fvert_mod H d₀ h7 (j + 1)]
    exact (hlab _ hq5 _ (distinct7_fvert_mem_nbr H d₀ k)).1
      (by rw [hk1]; exact distinct7_fvert_succ_mem_nbr H d₀ j)
  · exact delta0_main H d₀ h7 j k hj hk ⟨by omega, by omega⟩ hF1len hF2len hlab hq5
  · exact delta0_main H d₀ h7 j k hj hk ⟨by omega, by omega⟩ hF1len hF2len hlab hq5
  · exact delta0_main H d₀ h7 j k hj hk ⟨by omega, by omega⟩ hF1len hF2len hlab hq5
  · -- `k ≡ j + 5`: `x_{k+1} = x_{j+6}` lies on `face (spoke d₀ j).symm`
    have e : H.ρ.fvert d₀ (k + 1) = H.ρ.fvert d₀ ((j + 6) % 7) := by
      rw [← distinct7_fvert_mod H d₀ h7 (k + 1)]
      congr 1
      omega
    exact (hlab _ hq5 _ (distinct7_fvert_succ_mem_nbr H d₀ k)).2
      (by rw [← delta0_nbr_k0 H d₀ h7 j hj, e]; exact distinct7_fvert_mem_nbr H d₀ ((j + 6) % 7))
  · -- `k ≡ j + 6`: the face is `face (spoke d₀ j).symm`, of length `6`
    have h6 : H.ρ.faceLen (H.ρ.nbr d₀ k) = 6 := by
      rw [show k = (j + 6) % 7 by omega, delta0_nbr_k0 H d₀ h7 j hj]
      exact hF2len
    omega

/-- [HK] 5.2 for `7`-faces, from the sole-sender claim alone: `Distinct7` and `Delta0Link7` are
both proved. -/
theorem chStar_seven_of_sole (H : HK.HKData G) (hsole : SoleLink7 H) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 :=
  chStar_seven_of_sole_delta H hsole (delta0_link7_holds H) d₀ h7

end Erdos64.Planar.HK.S5

end
