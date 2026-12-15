/-
Erdős Problem 64 for cubic planar graphs: the configuration S666 of Heckman–Krakovski §2.1.1, the
part used by item 2.4 (pilot track; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, S666 and 2.4).
-/
module

public import Erdos64.Planar.HK.Cycles

/-!
# The configuration S666: twelve labelled vertices and fifteen edges

Let `H : HK.HKData G` and let `d₀` be a dart. The dart `ed H d₀ i` is the reverse of the `i`-th dart
of the face of `d₀`; its face is the neighbour `H.ρ.nbr d₀ i` of the face of `d₀` across that edge.
`Conf H d₀` says that the face of `d₀` has length `3` and that its three neighbours have length `6`.
Then, with `x i = H.ρ.fvert d₀ i`, `y i` the head of the spoke at `x i`, and indices of `x` and `y`
taken mod `3`:

* the face of `ed H d₀ i` visits `x (i+1), x i, y i, p i 0, p i 1, y (i+1)` in this order
  (`fvert_ed_zero`, `fvert_ed_one`, `fvert_ed_two`, `fvert_ed_five`);
* `W H d₀ : Fin 12 → V` is the labelling `x 0, x 1, x 2, y 0, y 1, y 2, p 0 0, p 0 1, p 1 0, p 1 1,
  p 2 0, p 2 1`, and `edgesS` lists the fifteen edges of `S` on the labels.

Results: `W_injective` (the twelve vertices are pairwise distinct) and `W_adj` (each of the fifteen
edges of `edgesS` is an edge of `G`). The distinctness proof uses the four faces of the setup only,
through `HKData.common_vertex_two_faces` (for two faces that share an edge) and the injectivity of
a face walk (`RotationSystem.fvert_injOn`). It does not use `noU7`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The hypotheses of the configuration: the face of `d₀` has length `3`, and its three neighbours
have length `6`. -/
structure Conf (H : HK.HKData G) (d₀ : G.Dart) : Prop where
  /-- The face of `d₀` is a `3`-face. -/
  len3 : H.ρ.faceLen (H.ρ.face d₀) = 3
  /-- The neighbour across the `0`-th edge is a `6`-face. -/
  len6₀ : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6
  /-- The neighbour across the `1`-st edge is a `6`-face. -/
  len6₁ : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 6
  /-- The neighbour across the `2`-nd edge is a `6`-face. -/
  len6₂ : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 6

/-- The reverse of the `i`-th dart of the face of `d₀`. Its face is `H.ρ.nbr d₀ i`. -/
def ed (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) : G.Dart := (H.ρ.fdart d₀ i).symm

/-! ### Periodicity of the 3-face -/

theorem fdart_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    H.ρ.fdart d₀ 3 = d₀ := by
  have h := H.ρ.fdart_faceLen d₀
  rw [hS.len3] at h
  exact h

theorem fvert_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    H.ρ.fvert d₀ 3 = H.ρ.fvert d₀ 0 := by
  unfold RotationSystem.fvert
  rw [fdart_three hS]
  rfl

theorem spoke_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    H.ρ.spoke d₀ 3 = H.ρ.spoke d₀ 0 := by
  unfold RotationSystem.spoke
  rw [fdart_three hS]
  rfl

/-! ### The face walk of `ed H d₀ i` -/

theorem fvert_ed_zero (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fvert (ed H d₀ i) 0 = H.ρ.fvert d₀ (i + 1) := by
  rw [← H.ρ.snd_fdart d₀ i]
  rfl

theorem rot_spoke_succ (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.spoke d₀ (j + 1)) = (H.ρ.fdart d₀ j).symm := by
  rw [RotationSystem.spoke, H.ρ.fdart_succ, RotationSystem.facePerm_apply,
    H.ρ.rot_rot_rot H.cubic]

theorem fdart_ed_one (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fdart (ed H d₀ i) 1 = H.ρ.spoke d₀ i := by
  rw [RotationSystem.fdart, Function.iterate_one, RotationSystem.facePerm_apply, ed,
    Dart.symm_symm]
  rfl

theorem fvert_ed_one (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fvert (ed H d₀ i) 1 = H.ρ.fvert d₀ i := by
  change (H.ρ.fdart (ed H d₀ i) 1).fst = _
  rw [fdart_ed_one]
  exact H.ρ.fst_spoke d₀ i

theorem fvert_ed_two (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.fvert (ed H d₀ i) 2 = (H.ρ.spoke d₀ i).snd := by
  change (H.ρ.fdart (ed H d₀ i) 2).fst = _
  have h2 : H.ρ.fdart (ed H d₀ i) 2 = H.ρ.facePerm (H.ρ.fdart (ed H d₀ i) 1) :=
    H.ρ.fdart_succ (ed H d₀ i) 1
  rw [h2, H.ρ.fst_facePerm, fdart_ed_one]

/-- The fifth vertex of the face of `ed H d₀ i` is the head of the spoke at `x (i+1)`. The dart at
position `5` is the reverse of that spoke, because both have the same image under `facePerm`. -/
theorem fvert_ed_five (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ i)) = 6) :
    H.ρ.fvert (ed H d₀ i) 5 = (H.ρ.spoke d₀ (i + 1)).snd := by
  have h6 : H.ρ.fdart (ed H d₀ i) 6 = ed H d₀ i := by
    have h := H.ρ.fdart_add_faceLen (ed H d₀ i) 0
    rw [hlen, zero_add] at h
    exact h
  have h5 : H.ρ.fdart (ed H d₀ i) 5 = (H.ρ.spoke d₀ (i + 1)).symm := by
    apply H.ρ.facePerm.injective
    have hL : H.ρ.facePerm (H.ρ.fdart (ed H d₀ i) 5) = ed H d₀ i := by
      rw [← H.ρ.fdart_succ]
      exact h6
    have hR : H.ρ.facePerm (H.ρ.spoke d₀ (i + 1)).symm = ed H d₀ i := by
      rw [RotationSystem.facePerm_apply, Dart.symm_symm, rot_spoke_succ H d₀ i]
      rfl
    rw [hL, hR]
  change (H.ρ.fdart (ed H d₀ i) 5).fst = _
  rw [h5]
  rfl

/-- The face on the other side of the spoke at `x (i+1)` is the neighbour across the `i`-th edge. -/
theorem face_spoke_symm (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) :
    H.ρ.face (H.ρ.spoke d₀ (i + 1)).symm = H.ρ.nbr d₀ i :=
  H.ρ.face_spoke_succ_symm d₀ H.cubic i

theorem face_spoke_symm_zero {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    H.ρ.face (H.ρ.spoke d₀ 0).symm = H.ρ.nbr d₀ 2 := by
  have h : H.ρ.face (H.ρ.spoke d₀ 3).symm = H.ρ.nbr d₀ 2 := face_spoke_symm H d₀ 2
  rw [spoke_three hS] at h
  exact h

theorem face_spoke_symm_one {H : HK.HKData G} {d₀ : G.Dart} :
    H.ρ.face (H.ρ.spoke d₀ 1).symm = H.ρ.nbr d₀ 0 :=
  face_spoke_symm H d₀ 0

theorem face_spoke_symm_two {H : HK.HKData G} {d₀ : G.Dart} :
    H.ρ.face (H.ρ.spoke d₀ 2).symm = H.ρ.nbr d₀ 1 :=
  face_spoke_symm H d₀ 1

/-! ### The twelve labels and the four faces -/

/-- The four faces of the setup, given by darts: the face of `d₀`, and the three neighbours. -/
def Dm (H : HK.HKData G) (d₀ : G.Dart) : Fin 4 → G.Dart :=
  ![d₀, ed H d₀ 0, ed H d₀ 1, ed H d₀ 2]

/-- The number of vertices of the face `Dm m`. -/
def flen : Fin 4 → ℕ := ![3, 6, 6, 6]

/-- `vlab m j` is the label of the `j`-th vertex of the face `Dm m`, for `j < flen m`. The labels
are those of `W`: `0, 1, 2` are `x 0, x 1, x 2`; `3, 4, 5` are `y 0, y 1, y 2`; `6, …, 11` are
the inner vertices `p i j = 6 + 2 i + j`. -/
def vlab : Fin 4 → Fin 6 → Fin 12 :=
  ![![0, 1, 2, 0, 0, 0], ![1, 0, 3, 6, 7, 4], ![2, 1, 4, 8, 9, 5], ![0, 2, 5, 10, 11, 3]]

/-- The label `c` is a vertex of the face `Dm m`. -/
abbrev InF (m : Fin 4) (c : Fin 12) : Prop := ∃ j : Fin 6, j.val < flen m ∧ vlab m j = c

/-- The twelve labelled vertices: `x 0, x 1, x 2, y 0, y 1, y 2, p 0 0, p 0 1, p 1 0, p 1 1,
p 2 0, p 2 1`. -/
def W (H : HK.HKData G) (d₀ : G.Dart) : Fin 12 → V :=
  ![H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2,
    (H.ρ.spoke d₀ 0).snd, (H.ρ.spoke d₀ 1).snd, (H.ρ.spoke d₀ 2).snd,
    H.ρ.fvert (ed H d₀ 0) 3, H.ρ.fvert (ed H d₀ 0) 4,
    H.ρ.fvert (ed H d₀ 1) 3, H.ρ.fvert (ed H d₀ 1) 4,
    H.ρ.fvert (ed H d₀ 2) 3, H.ρ.fvert (ed H d₀ 2) 4]

theorem faceLen_Dm {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (m : Fin 4) :
    H.ρ.faceLen (H.ρ.face (Dm H d₀ m)) = flen m := by
  fin_cases m
  · exact hS.len3
  · exact hS.len6₀
  · exact hS.len6₁
  · exact hS.len6₂

/-- The labelled vertex at position `j` of the face `Dm m` is the `j`-th vertex of its face walk. -/
theorem posMem {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (m : Fin 4) (j : Fin 6)
    (hj : j.val < flen m) : W H d₀ (vlab m j) = H.ρ.fvert (Dm H d₀ m) j.val := by
  have f5₀ := fvert_ed_five H d₀ 0 hS.len6₀
  have f5₁ := fvert_ed_five H d₀ 1 hS.len6₁
  have f5₂ := fvert_ed_five H d₀ 2 hS.len6₂
  have z2 := fvert_three hS
  have s3 := spoke_three hS
  fin_cases m <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · simp [flen] at hj
  · simp [flen] at hj
  · simp [flen] at hj
  · exact (fvert_ed_zero H d₀ 0).symm
  · exact (fvert_ed_one H d₀ 0).symm
  · exact (fvert_ed_two H d₀ 0).symm
  · rfl
  · rfl
  · exact f5₀.symm
  · exact (fvert_ed_zero H d₀ 1).symm
  · exact (fvert_ed_one H d₀ 1).symm
  · exact (fvert_ed_two H d₀ 1).symm
  · rfl
  · rfl
  · exact f5₁.symm
  · exact ((fvert_ed_zero H d₀ 2).trans z2).symm
  · exact (fvert_ed_one H d₀ 2).symm
  · exact (fvert_ed_two H d₀ 2).symm
  · rfl
  · rfl
  · exact (congrArg (fun d : G.Dart => d.snd) s3.symm).trans f5₂.symm

/-! ### Two faces of one edge, and the four pair facts -/

/-- Two faces of one edge `d`: a common vertex is an end of `d` (Lemma 1.3 and the cubic local
structure, `HKData.common_vertex_two_faces`). -/
theorem common_ends (H : HK.HKData G) (d : G.Dart) (hd : H.ρ.faceLen (H.ρ.face d) ≤ 128) {w : V}
    (h1 : w ∈ H.ρ.faceVerts (H.ρ.face d)) (h2 : w ∈ H.ρ.faceVerts (H.ρ.face d.symm)) :
    w = d.fst ∨ w = d.snd :=
  H.common_vertex_two_faces d (Or.inl (H.normal_of_faceLen_le hd)) h1 h2

theorem pair01 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1))) :
    ∃ c : Fin 12, InF 0 c ∧ InF 1 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 0)) ≤ 128 := by
    rw [H.ρ.face_fdart, hS.len3]
    norm_num
  rcases common_ends H (H.ρ.fdart d₀ 0) hd (by rw [H.ρ.face_fdart]; exact hw) hw' with h | h
  · exact ⟨0, by decide, by decide, h.symm⟩
  · rw [H.ρ.snd_fdart] at h
    exact ⟨1, by decide, by decide, h.symm⟩

theorem pair02 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))) :
    ∃ c : Fin 12, InF 0 c ∧ InF 2 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 1)) ≤ 128 := by
    rw [H.ρ.face_fdart, hS.len3]
    norm_num
  rcases common_ends H (H.ρ.fdart d₀ 1) hd (by rw [H.ρ.face_fdart]; exact hw) hw' with h | h
  · exact ⟨1, by decide, by decide, h.symm⟩
  · rw [H.ρ.snd_fdart] at h
    exact ⟨2, by decide, by decide, h.symm⟩

theorem pair03 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))) :
    ∃ c : Fin 12, InF 0 c ∧ InF 3 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 2)) ≤ 128 := by
    rw [H.ρ.face_fdart, hS.len3]
    norm_num
  rcases common_ends H (H.ρ.fdart d₀ 2) hd (by rw [H.ρ.face_fdart]; exact hw) hw' with h | h
  · exact ⟨2, by decide, by decide, h.symm⟩
  · rw [H.ρ.snd_fdart] at h
    exact ⟨0, by decide, by decide, (h.trans (fvert_three hS)).symm⟩

theorem pair12 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))) :
    ∃ c : Fin 12, InF 1 c ∧ InF 2 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.spoke d₀ 1)) ≤ 128 := by
    rw [H.ρ.face_spoke, hS.len6₁]
    norm_num
  have h1 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 1)) := by
    rw [H.ρ.face_spoke]
    exact hw'
  have h2 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 1).symm) := by
    rw [face_spoke_symm_one]
    exact hw
  rcases common_ends H (H.ρ.spoke d₀ 1) hd h1 h2 with h | h
  · rw [H.ρ.fst_spoke] at h
    exact ⟨1, by decide, by decide, h.symm⟩
  · exact ⟨4, by decide, by decide, h.symm⟩

theorem pair13 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))) :
    ∃ c : Fin 12, InF 1 c ∧ InF 3 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.spoke d₀ 0)) ≤ 128 := by
    rw [H.ρ.face_spoke, hS.len6₀]
    norm_num
  have h1 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 0)) := by
    rw [H.ρ.face_spoke]
    exact hw
  have h2 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 0).symm) := by
    rw [face_spoke_symm_zero hS]
    exact hw'
  rcases common_ends H (H.ρ.spoke d₀ 0) hd h1 h2 with h | h
  · rw [H.ρ.fst_spoke] at h
    exact ⟨0, by decide, by decide, h.symm⟩
  · exact ⟨3, by decide, by decide, h.symm⟩

theorem pair23 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))) :
    ∃ c : Fin 12, InF 2 c ∧ InF 3 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.spoke d₀ 2)) ≤ 128 := by
    rw [H.ρ.face_spoke, hS.len6₂]
    norm_num
  have h1 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 2)) := by
    rw [H.ρ.face_spoke]
    exact hw'
  have h2 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 2).symm) := by
    rw [face_spoke_symm_two]
    exact hw
  rcases common_ends H (H.ρ.spoke d₀ 2) hd h1 h2 with h | h
  · rw [H.ρ.fst_spoke] at h
    exact ⟨2, by decide, by decide, h.symm⟩
  · exact ⟨5, by decide, by decide, h.symm⟩

/-- The pair facts for all pairs of distinct faces of the setup. -/
theorem pair_all {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {m m' : Fin 4} (hne : m ≠ m')
    {w : V} (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m'))) :
    ∃ c : Fin 12, InF m c ∧ InF m' c ∧ W H d₀ c = w := by
  fin_cases m <;> fin_cases m'
  · exact absurd rfl hne
  · exact pair01 hS hw hw'
  · exact pair02 hS hw hw'
  · exact pair03 hS hw hw'
  · obtain ⟨c, h1, h2, h3⟩ := pair01 hS hw' hw
    exact ⟨c, h2, h1, h3⟩
  · exact absurd rfl hne
  · exact pair12 hS hw hw'
  · exact pair13 hS hw hw'
  · obtain ⟨c, h1, h2, h3⟩ := pair02 hS hw' hw
    exact ⟨c, h2, h1, h3⟩
  · obtain ⟨c, h1, h2, h3⟩ := pair12 hS hw' hw
    exact ⟨c, h2, h1, h3⟩
  · exact absurd rfl hne
  · exact pair23 hS hw hw'
  · obtain ⟨c, h1, h2, h3⟩ := pair03 hS hw' hw
    exact ⟨c, h2, h1, h3⟩
  · obtain ⟨c, h1, h2, h3⟩ := pair13 hS hw' hw
    exact ⟨c, h2, h1, h3⟩
  · obtain ⟨c, h1, h2, h3⟩ := pair23 hS hw' hw
    exact ⟨c, h2, h1, h3⟩
  · exact absurd rfl hne

/-- Every label is a vertex of some face of the setup. -/
theorem cover_all : ∀ a : Fin 12, ∃ m : Fin 4, InF m a := by decide

/-- A label of the face `Dm m` is a vertex of that face. -/
theorem mem_of_InF {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {m : Fin 4} {c : Fin 12}
    (hc : InF m c) : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m)) := by
  obtain ⟨j, hj, rfl⟩ := hc
  rw [posMem hS m j hj, H.ρ.mem_faceVerts_iff_exists]
  exact ⟨j.val, by rw [faceLen_Dm hS]; exact hj, rfl⟩

/-- Within one face, distinct labels are distinct vertices (the tails of a face are distinct). -/
theorem inj_face {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {m : Fin 4} {a b : Fin 12}
    (ha : InF m a) (hb : InF m b) (hab : W H d₀ a = W H d₀ b) : a = b := by
  obtain ⟨j, hj, rfl⟩ := ha
  obtain ⟨k, hk, rfl⟩ := hb
  rw [posMem hS m j hj, posMem hS m k hk] at hab
  have hjk : j.val = k.val :=
    H.ρ.fvert_injOn (Dm H d₀ m) (H.faceCycle _) (by rw [faceLen_Dm hS]; exact hj)
      (by rw [faceLen_Dm hS]; exact hk) hab
  rw [Fin.ext hjk]

/-- The twelve labelled vertices are pairwise distinct. -/
theorem W_injective {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    Function.Injective (W H d₀) := by
  intro a b hab
  obtain ⟨m, hm⟩ := cover_all a
  by_cases hbm : InF m b
  · exact inj_face hS hm hbm hab
  · obtain ⟨m', hm'⟩ := cover_all b
    have hne : m ≠ m' := by
      intro h
      subst h
      exact hbm hm'
    obtain ⟨c, hcm, hcm', hc⟩ :=
      pair_all hS hne (by rw [← hab]; exact mem_of_InF hS hm) (mem_of_InF hS hm')
    have hbc : b = c := inj_face hS hm' hcm' hc.symm
    exact (hbm (by rw [hbc]; exact hcm)).elim

/-! ### The fifteen edges of `S` -/

/-- The fifteen edges of `S` on the labels: the triangle `x 0 x 1 x 2`, the spokes `x i y i`, and
the nine edges of the outer 9-cycle `y 0, p 0 0, p 0 1, y 1, p 1 0, p 1 1, y 2, p 2 0, p 2 1`. -/
def edgesS : List (Fin 12 × Fin 12) :=
  [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (6, 7), (7, 4), (4, 8), (8, 9), (9, 5),
    (5, 10), (10, 11), (11, 3)]

/-- The adjacency of `S` on the labels, as a Boolean function. -/
def adjS (a b : Fin 12) : Bool :=
  edgesS.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Each of the fifteen edges of `edgesS` is an edge of `G`. -/
theorem edges_adj {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    ∀ e ∈ edgesS, G.Adj (W H d₀ e.1) (W H d₀ e.2) := by
  have a01 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 1) := H.ρ.adj_fvert_succ d₀ 0
  have a12 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := H.ρ.adj_fvert_succ d₀ 1
  have a02 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 2) := by
    have h : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 3) := H.ρ.adj_fvert_succ d₀ 2
    rw [fvert_three hS] at h
    exact h.symm
  have spoke_adj : ∀ k : ℕ, G.Adj (H.ρ.fvert d₀ k) (H.ρ.spoke d₀ k).snd := by
    intro k
    have h := (H.ρ.spoke d₀ k).adj
    rw [H.ρ.fst_spoke] at h
    exact h
  have s0 := spoke_adj 0
  have s1 := spoke_adj 1
  have s2 := spoke_adj 2
  have o03 : G.Adj (H.ρ.spoke d₀ 0).snd (H.ρ.fvert (ed H d₀ 0) 3) := by
    have h : G.Adj (H.ρ.fvert (ed H d₀ 0) 2) (H.ρ.fvert (ed H d₀ 0) 3) :=
      H.ρ.adj_fvert_succ _ 2
    rw [fvert_ed_two] at h
    exact h
  have o34 : G.Adj (H.ρ.fvert (ed H d₀ 0) 3) (H.ρ.fvert (ed H d₀ 0) 4) :=
    H.ρ.adj_fvert_succ _ 3
  have o41 : G.Adj (H.ρ.fvert (ed H d₀ 0) 4) (H.ρ.spoke d₀ 1).snd := by
    have h : G.Adj (H.ρ.fvert (ed H d₀ 0) 4) (H.ρ.fvert (ed H d₀ 0) 5) :=
      H.ρ.adj_fvert_succ _ 4
    rw [fvert_ed_five H d₀ 0 hS.len6₀] at h
    exact h
  have o48 : G.Adj (H.ρ.spoke d₀ 1).snd (H.ρ.fvert (ed H d₀ 1) 3) := by
    have h : G.Adj (H.ρ.fvert (ed H d₀ 1) 2) (H.ρ.fvert (ed H d₀ 1) 3) :=
      H.ρ.adj_fvert_succ _ 2
    rw [fvert_ed_two] at h
    exact h
  have o89 : G.Adj (H.ρ.fvert (ed H d₀ 1) 3) (H.ρ.fvert (ed H d₀ 1) 4) :=
    H.ρ.adj_fvert_succ _ 3
  have o95 : G.Adj (H.ρ.fvert (ed H d₀ 1) 4) (H.ρ.spoke d₀ 2).snd := by
    have h : G.Adj (H.ρ.fvert (ed H d₀ 1) 4) (H.ρ.fvert (ed H d₀ 1) 5) :=
      H.ρ.adj_fvert_succ _ 4
    rw [fvert_ed_five H d₀ 1 hS.len6₁] at h
    exact h
  have o52 : G.Adj (H.ρ.spoke d₀ 2).snd (H.ρ.fvert (ed H d₀ 2) 3) := by
    have h : G.Adj (H.ρ.fvert (ed H d₀ 2) 2) (H.ρ.fvert (ed H d₀ 2) 3) :=
      H.ρ.adj_fvert_succ _ 2
    rw [fvert_ed_two] at h
    exact h
  have o10 : G.Adj (H.ρ.fvert (ed H d₀ 2) 3) (H.ρ.fvert (ed H d₀ 2) 4) :=
    H.ρ.adj_fvert_succ _ 3
  have o113 : G.Adj (H.ρ.fvert (ed H d₀ 2) 4) (H.ρ.spoke d₀ 0).snd := by
    have h : G.Adj (H.ρ.fvert (ed H d₀ 2) 4) (H.ρ.fvert (ed H d₀ 2) 5) :=
      H.ρ.adj_fvert_succ _ 4
    have e5 : H.ρ.fvert (ed H d₀ 2) 5 = (H.ρ.spoke d₀ 0).snd :=
      (fvert_ed_five H d₀ 2 hS.len6₂).trans (congrArg (fun d : G.Dart => d.snd) (spoke_three hS))
    rw [e5] at h
    exact h
  intro e he
  simp only [edgesS, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact a01
  · exact a12
  · exact a02
  · exact s0
  · exact s1
  · exact s2
  · exact o03
  · exact o34
  · exact o41
  · exact o48
  · exact o89
  · exact o95
  · exact o52
  · exact o10
  · exact o113

/-- The adjacency of `S` on the labels is an adjacency of `G`. -/
theorem W_adj {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {a b : Fin 12}
    (h : adjS a b = true) : G.Adj (W H d₀ a) (W H d₀ b) := by
  simp only [adjS, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, h | h⟩ := h
  · obtain ⟨rfl, rfl⟩ := h
    exact edges_adj hS e he
  · obtain ⟨rfl, rfl⟩ := h
    exact (edges_adj hS e he).symm

end Erdos64.Planar.HK.S2
