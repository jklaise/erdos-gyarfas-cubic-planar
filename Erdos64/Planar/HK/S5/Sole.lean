/-
Erdős Problem 64 for cubic planar graphs: a `7`-face receives at most one Rule 7(b) link
(`SoleLink7`). With it, `chStar_seven_holds` is the unconditional `7`-face case of Lemma 5.2.
-/
module

public import Erdos64.Planar.HK.S5.Delta0

/-!
# Sole sender: a `7`-face receives at most one link

Let `g = face d₀` have length `7`. Let the links at positions `j ≠ k` be nonzero.

* The first link gives a `Conf9` base `D` with `Dm 1 = nbr d₀ j` and `Dm 2 = nbr d₀ (j+6)`.
  Both are `6`-faces (`sole_package`, `sole_len6`).
* The second link gives the `6`-faces `nbr d₀ k` and `nbr d₀ (k+6)`.
* Residues `k - j ∈ {1, 2, 5, 6}`: a `6`-face of the second link contains a vertex of `Dm 1` or
  `Dm 2`, and it is not a `Dm` face. `item211_strong` forbids this (`sole_disjoint_dm`).
* Residues `k - j ∈ {3, 4}`: the `6`-face `e = nbr d₀ m` with `m = k + 6` closes a face tree
  `s – f1 – g – e`, where `s = face D` has length `3` and `f1 = nbr d₀ j`. The boundary has
  length `3 + 6 + 7 + 6 - 2·3 = 16`, which `noU7` forbids (`exists_isCyc_tree`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset Erdos64.Planar.CycleList Erdos64.Planar.HK.S2.S669

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-! ### Adjacent faces share a vertex -/

/-- Adjacent faces have a common vertex. -/
theorem sole_adj_vertex (H : HK.HKData G) {f g : H.ρ.Face} (h : H.FaceAdj f g) :
    ∃ z : V, z ∈ H.ρ.faceVerts f ∧ z ∈ H.ρ.faceVerts g := by
  obtain ⟨e, he1, he2⟩ := h
  unfold RotationSystem.faceEdges at he1 he2
  obtain ⟨d, hd, hde⟩ := Finset.mem_image.1 he1
  obtain ⟨d', hd', hde'⟩ := Finset.mem_image.1 he2
  rw [H.ρ.mem_darts] at hd hd'
  subst hd hd'
  refine ⟨d.fst, distinct7_fvert_mem_faceVerts H d 0, ?_⟩
  have hmem : d.fst ∈ s(d'.fst, d'.snd) := by
    have h1 : d.fst ∈ d'.edge := by
      rw [hde', ← hde]
      exact Sym2.mem_mk_left _ _
    exact h1
  rcases Sym2.mem_iff.1 hmem with h1 | h1
  · rw [h1]
    exact distinct7_fvert_mem_faceVerts H d' 0
  · rw [h1]
    have hs : d'.snd = H.ρ.fvert d' 1 := by
      have h2 := H.ρ.snd_fdart d' 0
      rw [H.ρ.fdart_zero] at h2
      exact h2
    rw [hs]
    exact distinct7_fvert_mem_faceVerts H d' 1

/-! ### Labels of the `Conf9` base -/

/-- Each vertex of a `Dm` face is the label `W c` for some `c` with `InF m c`. -/
theorem sole_label_face (H : HK.HKData G) (D : G.Dart) (hS : Conf9 H D) (m : Fin 4) (z : V)
    (hz : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H D m))) :
    ∃ c : Fin 15, InF m c ∧ W H D c = z := by
  obtain ⟨j, hj, hjz⟩ := (H.ρ.mem_faceVerts_iff_exists (Dm H D m) z).1 hz
  have hlen : j < flen m := by rw [faceLen_Dm hS] at hj; exact hj
  have hflen9 : flen m ≤ 9 := by fin_cases m <;> simp [flen]
  have hj9 : j < 9 := lt_of_lt_of_le hlen hflen9
  refine ⟨vlab m ⟨j, hj9⟩, ⟨⟨j, hj9⟩, hlen, rfl⟩, ?_⟩
  rw [posMem hS m ⟨j, hj9⟩ hlen]
  exact hjz

/-- The labels of the face `Dm 0` are `W 0`, `W 1`, `W 2`. -/
theorem sole_inF0 : ∀ c : Fin 15, InF 0 c → c = 0 ∨ c = 1 ∨ c = 2 := by decide

/-- Two `Dm` faces of different lengths are different. -/
theorem Dm_ne_of_flen (H : HK.HKData G) (D : G.Dart) (hS : Conf9 H D) {m m' : Fin 4}
    (h : flen m ≠ flen m') : H.ρ.face (Dm H D m) ≠ H.ρ.face (Dm H D m') := by
  intro e
  apply h
  rw [← faceLen_Dm hS m, ← faceLen_Dm hS m', e]

/-- A `7`-face is not a `Dm` face. -/
theorem sole_seven_ne_dm (H : HK.HKData G) (d₀ D : G.Dart) (hS : Conf9 H D)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (m : Fin 4) :
    H.ρ.face d₀ ≠ H.ρ.face (Dm H D m) := by
  intro e
  have h := congrArg H.ρ.faceLen e
  rw [h7, faceLen_Dm hS] at h
  fin_cases m <;> simp [flen] at h

/-- A `6`-face that is not a `Dm` face avoids every vertex of the `Dm` faces. -/
theorem sole_disjoint_dm (H : HK.HKData G) (D : G.Dart) (hS : Conf9 H D) (q : H.ρ.Face)
    (hq : H.ρ.faceLen q = 6) (hF : ∀ m' : Fin 4, q ≠ H.ρ.face (Dm H D m'))
    (m : Fin 4) (z : V) (hzq : z ∈ H.ρ.faceVerts q)
    (hz : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H D m))) : False := by
  obtain ⟨c, rfl⟩ := delta0_label H D hS m z hz
  rcases item211_strong hS hF (Or.inr (Or.inl hq)) with h | ⟨h9, -, -⟩
  · exact h c hzq
  · omega

/-! ### Three faces at a vertex -/

/-- Three distinct faces at a vertex exhaust the faces at that vertex (abstract form). -/
theorem sole_three_cover {α : Type*} (t1 t2 t3 A2 A3 B : α)
    (h2 : A2 = t1 ∨ A2 = t2 ∨ A2 = t3) (h3 : A3 = t1 ∨ A3 = t2 ∨ A3 = t3)
    (hB : B = t1 ∨ B = t2 ∨ B = t3) (d12 : t1 ≠ A2) (d13 : t1 ≠ A3) (d23 : A2 ≠ A3) :
    B = t1 ∨ B = A2 ∨ B = A3 := by
  rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl <;> simp_all

/-- Three faces `face a1`, `face a2`, `face a3` at a vertex `z` are distinct. Then every other
face at `z` is one of them. -/
theorem sole_corner (H : HK.HKData G) (z : V) (a1 a2 a3 b : G.Dart)
    (h1 : z ∈ H.ρ.faceVerts (H.ρ.face a1)) (h2 : z ∈ H.ρ.faceVerts (H.ρ.face a2))
    (h3 : z ∈ H.ρ.faceVerts (H.ρ.face a3)) (hb : z ∈ H.ρ.faceVerts (H.ρ.face b))
    (d12 : H.ρ.face a1 ≠ H.ρ.face a2) (d13 : H.ρ.face a1 ≠ H.ρ.face a3)
    (d23 : H.ρ.face a2 ≠ H.ρ.face a3) :
    H.ρ.face b = H.ρ.face a1 ∨ H.ρ.face b = H.ρ.face a2 ∨ H.ρ.face b = H.ρ.face a3 := by
  obtain ⟨j, -, hj⟩ := (H.ρ.mem_faceVerts_iff_exists a1 z).1 h1
  obtain ⟨e, hez, hface⟩ : ∃ e : G.Dart, e.fst = z ∧ H.ρ.face e = H.ρ.face a1 :=
    ⟨H.ρ.fdart a1 j, hj, H.ρ.face_fdart a1 j⟩
  have key : ∀ x : G.Dart, z ∈ H.ρ.faceVerts (H.ρ.face x) →
      (H.ρ.face x = H.ρ.face e ∨ H.ρ.face x = H.ρ.face (H.ρ.rot e) ∨
        H.ρ.face x = H.ρ.face (H.ρ.rot (H.ρ.rot e))) := by
    intro x hx
    rw [← hez] at hx
    exact H.ρ.face_eq_of_mem_faceVerts H.cubic e hx
  have hc := sole_three_cover (H.ρ.face e) (H.ρ.face (H.ρ.rot e))
    (H.ρ.face (H.ρ.rot (H.ρ.rot e))) (H.ρ.face a2) (H.ρ.face a3) (H.ρ.face b)
    (key a2 h2) (key a3 h3) (key b hb)
    (by rw [hface]; exact d12) (by rw [hface]; exact d13) d23
  rw [hface] at hc
  exact hc

/-! ### Non-adjacency of the `7`-face and the `3`-face -/

/-- The `7`-face `g = face d₀` is not adjacent to the `3`-face `s = face D`. Each vertex of `s`
lies on exactly three faces, and `g` is not one of them. -/
theorem sole_not_adj_seven (H : HK.HKData G) (d₀ D : G.Dart) (hS : Conf9 H D)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7)
    (hd12 : H.ρ.face (Dm H D 1) ≠ H.ρ.face (Dm H D 2)) :
    ¬ H.FaceAdj (H.ρ.face d₀) (H.ρ.face D) := by
  intro hadj
  obtain ⟨z, hzg, hzs⟩ := sole_adj_vertex H hadj
  obtain ⟨c, hc, rfl⟩ := sole_label_face H D hS 0 z hzs
  have d01 : H.ρ.face (Dm H D 0) ≠ H.ρ.face (Dm H D 1) :=
    Dm_ne_of_flen H D hS (by decide)
  have d02 : H.ρ.face (Dm H D 0) ≠ H.ρ.face (Dm H D 2) :=
    Dm_ne_of_flen H D hS (by decide)
  have d03 : H.ρ.face (Dm H D 0) ≠ H.ρ.face (Dm H D 3) :=
    Dm_ne_of_flen H D hS (by decide)
  have d13 : H.ρ.face (Dm H D 1) ≠ H.ρ.face (Dm H D 3) :=
    Dm_ne_of_flen H D hS (by decide)
  have d23 : H.ρ.face (Dm H D 2) ≠ H.ρ.face (Dm H D 3) :=
    Dm_ne_of_flen H D hS (by decide)
  rcases sole_inF0 c hc with rfl | rfl | rfl
  · rcases sole_corner H (W H D 0) (Dm H D 0) (Dm H D 1) (Dm H D 3) d₀ hzs
        (mem_of_InF hS (by decide : InF 1 0)) (mem_of_InF hS (by decide : InF 3 0)) hzg
        d01 d03 d13 with h | h | h
    · exact sole_seven_ne_dm H d₀ D hS h7 0 h
    · exact sole_seven_ne_dm H d₀ D hS h7 1 h
    · exact sole_seven_ne_dm H d₀ D hS h7 3 h
  · rcases sole_corner H (W H D 1) (Dm H D 0) (Dm H D 1) (Dm H D 2) d₀ hzs
        (mem_of_InF hS (by decide : InF 1 1)) (mem_of_InF hS (by decide : InF 2 1)) hzg
        d01 d02 hd12 with h | h | h
    · exact sole_seven_ne_dm H d₀ D hS h7 0 h
    · exact sole_seven_ne_dm H d₀ D hS h7 1 h
    · exact sole_seven_ne_dm H d₀ D hS h7 2 h
  · rcases sole_corner H (W H D 2) (Dm H D 0) (Dm H D 2) (Dm H D 3) d₀ hzs
        (mem_of_InF hS (by decide : InF 2 2)) (mem_of_InF hS (by decide : InF 3 2)) hzg
        d02 d03 d23 with h | h | h
    · exact sole_seven_ne_dm H d₀ D hS h7 0 h
    · exact sole_seven_ne_dm H d₀ D hS h7 2 h
    · exact sole_seven_ne_dm H d₀ D hS h7 3 h

/-! ### The second link's `6`-faces avoid the `Dm` faces -/

/-- A `6`-face `nbr d₀ q` with `q ∉ {j, j+6}` is not a `Dm` face of the base `D`. -/
theorem sole_six_not_dm (H : HK.HKData G) (d₀ D : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (j q : ℕ) (hj : j < 7) (hq : q < 7)
    (hqj : q ≠ j) (hqj6 : q ≠ (j + 6) % 7) (hS : Conf9 H D)
    (hf1 : H.ρ.face (Dm H D 1) = H.ρ.nbr d₀ j)
    (hf2 : H.ρ.face (Dm H D 2) = H.ρ.nbr d₀ ((j + 6) % 7))
    (hQ6 : H.ρ.faceLen (H.ρ.nbr d₀ q) = 6) :
    ∀ m' : Fin 4, H.ρ.nbr d₀ q ≠ H.ρ.face (Dm H D m') := by
  intro m' h
  fin_cases m'
  · have h' := congrArg H.ρ.faceLen h
    rw [hQ6, faceLen_Dm hS] at h'
    simp [flen] at h'
  · exact distinct7_nbrs H d₀ h7 q j hq hj hqj (h.trans hf1)
  · exact distinct7_nbrs H d₀ h7 q ((j + 6) % 7) hq (by omega) hqj6 (h.trans hf2)
  · have h' := congrArg H.ρ.faceLen h
    rw [hQ6, faceLen_Dm hS] at h'
    simp [flen] at h'

/-- Two `6`-faces of the second link meet a `Dm 1` vertex: contradiction. -/
theorem sole_meet_f1 (H : HK.HKData G) (d₀ D : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (j q : ℕ) (hj : j < 7) (hq : q < 7)
    (hqj : q ≠ j) (hqj6 : q ≠ (j + 6) % 7)
    (hQ6 : H.ρ.faceLen (H.ρ.nbr d₀ q) = 6)
    (z : V) (hzq : z ∈ H.ρ.faceVerts (H.ρ.nbr d₀ q))
    (hz : z ∈ H.ρ.faceVerts (H.ρ.nbr d₀ j))
    (hS : Conf9 H D) (hf1 : H.ρ.face (Dm H D 1) = H.ρ.nbr d₀ j)
    (hf2 : H.ρ.face (Dm H D 2) = H.ρ.nbr d₀ ((j + 6) % 7)) : False :=
  sole_disjoint_dm H D hS (H.ρ.nbr d₀ q) hQ6
    (sole_six_not_dm H d₀ D h7 j q hj hq hqj hqj6 hS hf1 hf2 hQ6) 1 z hzq (by rw [hf1]; exact hz)

/-- Two `6`-faces of the second link meet a `Dm 2` vertex: contradiction. -/
theorem sole_meet_f2 (H : HK.HKData G) (d₀ D : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (j q : ℕ) (hj : j < 7) (hq : q < 7)
    (hqj : q ≠ j) (hqj6 : q ≠ (j + 6) % 7)
    (hQ6 : H.ρ.faceLen (H.ρ.nbr d₀ q) = 6)
    (z : V) (hzq : z ∈ H.ρ.faceVerts (H.ρ.nbr d₀ q))
    (hz : z ∈ H.ρ.faceVerts (H.ρ.nbr d₀ ((j + 6) % 7)))
    (hS : Conf9 H D) (hf1 : H.ρ.face (Dm H D 1) = H.ρ.nbr d₀ j)
    (hf2 : H.ρ.face (Dm H D 2) = H.ρ.nbr d₀ ((j + 6) % 7)) : False :=
  sole_disjoint_dm H D hS (H.ρ.nbr d₀ q) hQ6
    (sole_six_not_dm H d₀ D h7 j q hj hq hqj hqj6 hS hf1 hf2 hQ6) 2 z hzq (by rw [hf2]; exact hz)

/-! ### The face tree gives a 16-cycle -/

/-- Four faces `A – B – C` and `E` (a path `A – B – C – E` in the adjacency graph, with no other
adjacencies) have boundary length `3 + 6 + 7 + 6 - 2·3 = 16`. Since `16 ∈ U7`, this is
impossible. -/
theorem sole_tree_abstract (H : HK.HKData G) (A B C E : H.ρ.Face)
    (hA : H.ρ.faceLen A = 3) (hB : H.ρ.faceLen B = 6) (hC : H.ρ.faceLen C = 7)
    (hE : H.ρ.faceLen E = 6) (hAB : A ≠ B) (hAC : A ≠ C) (hAE : A ≠ E) (hBC : B ≠ C)
    (hBE : B ≠ E) (hCE : C ≠ E) (hAdjBA : H.FaceAdj B A) (hAdjCB : H.FaceAdj C B)
    (hAdjEC : H.FaceAdj E C) (hnCA : ¬ H.FaceAdj C A) (hnEA : ¬ H.FaceAdj E A)
    (hnEB : ¬ H.FaceAdj E B) : False := by
  let f : ℕ → H.ρ.Face := fun i => if i = 0 then A else if i = 1 then B else if i = 2 then C
    else E
  have f0 : f 0 = A := rfl
  have f1 : f 1 = B := rfl
  have f2 : f 2 = C := rfl
  have f3 : f 3 = E := rfl
  have hinj : ∀ i ≤ 3, ∀ j ≤ 3, f i = f j → i = j := by
    intro i hi j hj h
    interval_cases i <;> interval_cases j <;> simp_all [f]
  have hnorm : ∀ i ≤ 3, H.Normal (f i) := by
    intro i hi
    interval_cases i
    · exact H.normal_of_faceLen_le (by change H.ρ.faceLen A ≤ 128; omega)
    · exact H.normal_of_faceLen_le (by change H.ρ.faceLen B ≤ 128; omega)
    · exact H.normal_of_faceLen_le (by change H.ρ.faceLen C ≤ 128; omega)
    · exact H.normal_of_faceLen_le (by change H.ρ.faceLen E ≤ 128; omega)
  have htree : ∀ i, 1 ≤ i → i ≤ 3 → ∃! j, j < i ∧ H.FaceAdj (f i) (f j) := by
    intro i hi1 hi3
    interval_cases i
    · refine ⟨0, ⟨by norm_num, hAdjBA⟩, fun y hy => ?_⟩
      obtain ⟨hy1, -⟩ := hy
      omega
    · refine ⟨1, ⟨by norm_num, hAdjCB⟩, fun y hy => ?_⟩
      obtain ⟨hy1, hy2⟩ := hy
      interval_cases y
      · exact absurd hy2 hnCA
      · rfl
    · refine ⟨2, ⟨by norm_num, hAdjEC⟩, fun y hy => ?_⟩
      obtain ⟨hy1, hy2⟩ := hy
      interval_cases y
      · exact absurd hy2 hnEA
      · exact absurd hy2 hnEB
      · rfl
  obtain ⟨l, hl, hlen, -⟩ := H.exists_isCyc_tree 3 f hinj hnorm htree
  have hsum : ∑ i ∈ Finset.range (3 + 1), H.ρ.faceLen (f i) = 22 := by
    simp [Finset.sum_range_succ, f0, f1, f2, f3, hA, hB, hC, hE]
  have h16 : l.length = 16 := by omega
  exact H.noU7 l hl (by rw [h16]; simp [U7])

/-- The face tree of the second link at `m` with `m ∈ {j+2, j+3}`: contradiction. -/
theorem sole_tree_core (H : HK.HKData G) (d₀ D : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (j m : ℕ) (hj : j < 7) (hm : m < 7)
    (hmj : m ≠ j) (hm6 : m ≠ (j + 6) % 7) (hS : Conf9 H D)
    (hf1 : H.ρ.face (Dm H D 1) = H.ρ.nbr d₀ j)
    (hf2 : H.ρ.face (Dm H D 2) = H.ρ.nbr d₀ ((j + 6) % 7))
    (hB : H.ρ.faceLen (H.ρ.nbr d₀ j) = 6) (hE : H.ρ.faceLen (H.ρ.nbr d₀ m) = 6) : False := by
  have hd12 : H.ρ.face (Dm H D 1) ≠ H.ρ.face (Dm H D 2) := by
    rw [hf1, hf2]
    exact distinct7_nbrs H d₀ h7 j ((j + 6) % 7) hj (by omega) (by omega)
  have hnDm := sole_six_not_dm H d₀ D h7 j m hj hm hmj hm6 hS hf1 hf2 hE
  have hAB : H.ρ.face D ≠ H.ρ.nbr d₀ j := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hS.len3, hB] at h'
    omega
  have hAC : H.ρ.face D ≠ H.ρ.face d₀ := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hS.len3, h7] at h'
    omega
  have hAE : H.ρ.face D ≠ H.ρ.nbr d₀ m := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hS.len3, hE] at h'
    omega
  have hBC : H.ρ.nbr d₀ j ≠ H.ρ.face d₀ := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hB, h7] at h'
    omega
  have hBE : H.ρ.nbr d₀ j ≠ H.ρ.nbr d₀ m :=
    distinct7_nbrs H d₀ h7 j m hj hm (Ne.symm hmj)
  have hCE : H.ρ.face d₀ ≠ H.ρ.nbr d₀ m := (nbr_adj H d₀ m).2
  have hAdjBA : H.FaceAdj (H.ρ.nbr d₀ j) (H.ρ.face D) := by
    rw [← hf1]
    exact H.faceAdj_comm (nbr_adj H D 0).1
  have hAdjCB : H.FaceAdj (H.ρ.face d₀) (H.ρ.nbr d₀ j) := (nbr_adj H d₀ j).1
  have hAdjEC : H.FaceAdj (H.ρ.nbr d₀ m) (H.ρ.face d₀) :=
    H.faceAdj_comm (nbr_adj H d₀ m).1
  have hnCA : ¬ H.FaceAdj (H.ρ.face d₀) (H.ρ.face D) :=
    sole_not_adj_seven H d₀ D hS h7 hd12
  have hnEA : ¬ H.FaceAdj (H.ρ.nbr d₀ m) (H.ρ.face D) := by
    intro hadj
    obtain ⟨z, hze, hzA⟩ := sole_adj_vertex H hadj
    exact sole_disjoint_dm H D hS (H.ρ.nbr d₀ m) hE hnDm 0 z hze hzA
  have hnEB : ¬ H.FaceAdj (H.ρ.nbr d₀ m) (H.ρ.nbr d₀ j) := by
    intro hadj
    obtain ⟨z, hze, hzB⟩ := sole_adj_vertex H hadj
    exact sole_disjoint_dm H D hS (H.ρ.nbr d₀ m) hE hnDm 1 z hze (by rw [hf1]; exact hzB)
  exact sole_tree_abstract H (H.ρ.face D) (H.ρ.nbr d₀ j) (H.ρ.face d₀) (H.ρ.nbr d₀ m)
    hS.len3 hB h7 hE hAB hAC hAE hBC hBE hCE hAdjBA hAdjCB hAdjEC hnCA hnEA hnEB

/-! ### Links give `Conf9` bases and `6`-faces -/

/-- Vertex indices congruent modulo `7` give the same vertex of a `7`-face. -/
theorem fvert_mod_eq (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (a b : ℕ) (h : a % 7 = b % 7) :
    H.ρ.fvert d₀ a = H.ρ.fvert d₀ b :=
  calc H.ρ.fvert d₀ a = H.ρ.fvert d₀ (a % 7) := (distinct7_fvert_mod H d₀ h7 a).symm
    _ = H.ρ.fvert d₀ (b % 7) := by rw [h]
    _ = H.ρ.fvert d₀ b := distinct7_fvert_mod H d₀ h7 b

/-- A nonzero link at position `j` gives a `Conf9` base `D` whose `Dm 1` and `Dm 2` faces are
`nbr d₀ j` and `nbr d₀ (j+6)`. -/
theorem sole_package (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (j : ℕ) (hj : j < 7)
    (hne : lnk H (H.ρ.spoke d₀ j).symm ≠ 0) :
    ∃ D : G.Dart, Conf9 H D ∧ H.ρ.face (Dm H D 1) = H.ρ.nbr d₀ j ∧
      H.ρ.face (Dm H D 2) = H.ρ.nbr d₀ ((j + 6) % 7) := by
  have hrec : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm).symm))) = 7 := by
    rw [Dart.symm_symm, rot_rot_spoke, H.ρ.face_fdart, h7]
  obtain ⟨hs3, hn0, hn1, hn2⟩ := delta0_pattern H ((H.ρ.spoke d₀ j).symm) hrec hne
  obtain ⟨σ, hσ⟩ : ∃ σ : G.Dart, σ = H.ρ.rot (H.ρ.rot ((H.ρ.spoke d₀ j).symm)) := ⟨_, rfl⟩
  rw [← hσ] at hs3 hn0 hn1 hn2
  refine ⟨H.ρ.fdart σ 2, delta0_conf9 H σ hs3 hn0 hn1 hn2, delta0_dm1 H d₀ j σ hσ hs3, ?_⟩
  rw [delta0_dm2 H d₀ j σ hσ hs3, delta0_nbr_k0 H d₀ h7 j hj]

/-- A nonzero link at position `j` gives `6`-faces at positions `j` and `j + 6`. -/
theorem sole_len6 (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) (j : ℕ) (hj : j < 7)
    (hne : lnk H (H.ρ.spoke d₀ j).symm ≠ 0) :
    H.ρ.faceLen (H.ρ.nbr d₀ j) = 6 ∧ H.ρ.faceLen (H.ρ.nbr d₀ ((j + 6) % 7)) = 6 := by
  obtain ⟨D, hS, hf1, hf2⟩ := sole_package H d₀ h7 j hj hne
  have e1 := faceLen_Dm hS 1
  have e2 := faceLen_Dm hS 2
  rw [hf1] at e1
  rw [hf2] at e2
  exact ⟨by simpa [flen] using e1, by simpa [flen] using e2⟩

/-! ### The sole-sender claim -/

/-- Sole sender: a `7`-face receives at most one nonzero link leg. -/
theorem soleLink7_holds (H : HK.HKData G) : SoleLink7 H := by
  intro d₀ h7 j k hj hk hne1 hne2
  by_contra hjk
  obtain ⟨D, hS, hf1, hf2⟩ := sole_package H d₀ h7 j hj hne1
  obtain ⟨hj1, -⟩ := sole_len6 H d₀ h7 j hj hne1
  obtain ⟨hk1, hk2⟩ := sole_len6 H d₀ h7 k hk hne2
  have hres : k = (j + 1) % 7 ∨ k = (j + 2) % 7 ∨ k = (j + 3) % 7 ∨ k = (j + 4) % 7 ∨
      k = (j + 5) % 7 ∨ k = (j + 6) % 7 := by omega
  rcases hres with h | h | h | h | h | h
  · exact sole_meet_f1 H d₀ D h7 j k hj hk (by omega) (by omega) hk1 (H.ρ.fvert d₀ k)
      (distinct7_fvert_mem_nbr H d₀ k)
      (by rw [fvert_mod_eq H d₀ h7 k (j + 1) (by omega)]
          exact distinct7_fvert_succ_mem_nbr H d₀ j)
      hS hf1 hf2
  · exact sole_meet_f1 H d₀ D h7 j ((k + 6) % 7) hj (by omega) (by omega) (by omega) hk2
      (H.ρ.fvert d₀ ((k + 6) % 7)) (distinct7_fvert_mem_nbr H d₀ ((k + 6) % 7))
      (by rw [fvert_mod_eq H d₀ h7 ((k + 6) % 7) (j + 1) (by omega)]
          exact distinct7_fvert_succ_mem_nbr H d₀ j)
      hS hf1 hf2
  · exact sole_tree_core H d₀ D h7 j ((k + 6) % 7) hj (by omega) (by omega) (by omega)
      hS hf1 hf2 hj1 hk2
  · exact sole_tree_core H d₀ D h7 j ((k + 6) % 7) hj (by omega) (by omega) (by omega)
      hS hf1 hf2 hj1 hk2
  · exact sole_meet_f2 H d₀ D h7 j k hj hk (by omega) (by omega) hk1 (H.ρ.fvert d₀ (k + 1))
      (distinct7_fvert_succ_mem_nbr H d₀ k)
      (by rw [fvert_mod_eq H d₀ h7 (k + 1) ((j + 6) % 7) (by omega)]
          exact distinct7_fvert_mem_nbr H d₀ ((j + 6) % 7))
      hS hf1 hf2
  · exact sole_meet_f2 H d₀ D h7 j ((k + 6) % 7) hj (by omega) (by omega) (by omega) hk2
      (H.ρ.fvert d₀ ((k + 6) % 7 + 1)) (distinct7_fvert_succ_mem_nbr H d₀ ((k + 6) % 7))
      (by rw [fvert_mod_eq H d₀ h7 ((k + 6) % 7 + 1) ((j + 6) % 7) (by omega)]
          exact distinct7_fvert_mem_nbr H d₀ ((j + 6) % 7))
      hS hf1 hf2

/-- [HK] 5.2 for `7`-faces, unconditionally (`SoleLink7` is proved). -/
theorem chStar_seven_holds (H : HK.HKData G) (d₀ : G.Dart)
    (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 :=
  chStar_seven_of_sole H (soleLink7_holds H) d₀ h7

end Erdos64.Planar.HK.S5

end
