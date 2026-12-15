/-
Erdős Problem 64 for cubic planar graphs: the configuration S669 of Heckman–Krakovski §2.1.2, the
part used by item 2.11 (track H2b2; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, S669 and 2.11).
-/
module

public import Erdos64.Planar.HK.S2.Item24

/-!
# The configuration S669: fifteen labelled vertices, eighteen edges, four faces

Let `H : HK.HKData G` and let `d₀` be a dart whose face `f` has length `3`. Write
`x i = H.ρ.fvert d₀ i` and `y i = (H.ρ.spoke d₀ i).snd` (indices mod `3`). The faces
`f_i = H.ρ.nbr d₀ i` (across the edge `x i x (i+1)`) have lengths `6, 6, 9` for `i = 0, 1, 2`.
With `ed H d₀ i` the reverse of the `i`-th dart of `f`, the four faces of the setup are the faces
of `d₀`, `ed 0`, `ed 1`, `ed 2`, with the walks

* `ed 0`: `x 1, x 0, y 0, p 0 0, p 0 1, y 1`;
* `ed 1`: `x 2, x 1, y 1, p 1 0, p 1 1, y 2`;
* `ed 2`: `x 0, x 2, y 2, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, y 0`.

The labels `W : Fin 15 → V` are `x 0, x 1, x 2, y 0, y 1, y 2, p 0 0, p 0 1, p 1 0, p 1 1, p 2 0, …,
p 2 4` (indices `0 … 14`). `W_injective` (the fifteen vertices are distinct) and `W_adj` (each of
the eighteen edges `edgesS669` is an edge of `G`) are the soundness facts of the setup.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2.S669

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The hypotheses of the configuration: the face of `d₀` has length `3`; the faces across the
edges `0`, `1`, `2` have lengths `6`, `6`, `9`. -/
structure Conf9 (H : HK.HKData G) (d₀ : G.Dart) : Prop where
  /-- The face of `d₀` is a `3`-face. -/
  len3 : H.ρ.faceLen (H.ρ.face d₀) = 3
  /-- The neighbour across the `0`-th edge is a `6`-face. -/
  len6₀ : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6
  /-- The neighbour across the `1`-st edge is a `6`-face. -/
  len6₁ : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 6
  /-- The neighbour across the `2`-nd edge is a `9`-face. -/
  len9₂ : H.ρ.faceLen (H.ρ.nbr d₀ 2) = 9

/-! ### Periodicity of the `3`-face and the walk of `ed 2` -/

theorem fdart_three9 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fdart d₀ 3 = d₀ := by
  have h := H.ρ.fdart_faceLen d₀
  rw [hS.len3] at h
  exact h

theorem fvert_three9 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert d₀ 3 = H.ρ.fvert d₀ 0 := by
  unfold RotationSystem.fvert
  rw [fdart_three9 hS]
  rfl

theorem spoke_three9 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.spoke d₀ 3 = H.ρ.spoke d₀ 0 := by
  unfold RotationSystem.spoke
  rw [fdart_three9 hS]
  rfl

/-- The vertex at position `n` of the face of `ed i` (of length `n + 1`) is the head of the spoke
at the vertex `x (i + 1)`. The dart at position `n` is the reverse of that spoke. -/
theorem fvert_ed_last (H : HK.HKData G) (d₀ : G.Dart) (i n : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ i)) = n + 1) :
    H.ρ.fvert (S2.ed H d₀ i) n = (H.ρ.spoke d₀ (i + 1)).snd := by
  have h6 : H.ρ.fdart (S2.ed H d₀ i) (n + 1) = S2.ed H d₀ i := by
    have h := H.ρ.fdart_add_faceLen (S2.ed H d₀ i) 0
    rw [hlen, zero_add] at h
    exact h
  have h5 : H.ρ.fdart (S2.ed H d₀ i) n = (H.ρ.spoke d₀ (i + 1)).symm := by
    apply H.ρ.facePerm.injective
    have hL : H.ρ.facePerm (H.ρ.fdart (S2.ed H d₀ i) n) = S2.ed H d₀ i := by
      rw [← H.ρ.fdart_succ]
      exact h6
    have hR : H.ρ.facePerm (H.ρ.spoke d₀ (i + 1)).symm = S2.ed H d₀ i := by
      rw [RotationSystem.facePerm_apply, Dart.symm_symm, S2.rot_spoke_succ H d₀ i]
      rfl
    rw [hL, hR]
  change (H.ρ.fdart (S2.ed H d₀ i) n).fst = _
  rw [h5]
  rfl

/-! ### The labels and the four faces -/

/-- The four faces of the setup, given by darts: the face of `d₀`, and the faces of `ed 0, 1, 2`. -/
def Dm (H : HK.HKData G) (d₀ : G.Dart) : Fin 4 → G.Dart :=
  ![d₀, S2.ed H d₀ 0, S2.ed H d₀ 1, S2.ed H d₀ 2]

/-- The number of vertices of the face `Dm m`. -/
def flen : Fin 4 → ℕ := ![3, 6, 6, 9]

/-- `vlab m j` is the label of the `j`-th vertex of the face `Dm m`, for `j < flen m`. -/
def vlab : Fin 4 → Fin 9 → Fin 15 :=
  ![![0, 1, 2, 0, 0, 0, 0, 0, 0], ![1, 0, 3, 6, 7, 4, 0, 0, 0], ![2, 1, 4, 8, 9, 5, 0, 0, 0],
    ![0, 2, 5, 10, 11, 12, 13, 14, 3]]

/-- The label `c` is a vertex of the face `Dm m`. -/
abbrev InF (m : Fin 4) (c : Fin 15) : Prop := ∃ j : Fin 9, j.val < flen m ∧ vlab m j = c

/-- The fifteen labelled vertices: `x 0, x 1, x 2, y 0, y 1, y 2, p 0 0, p 0 1, p 1 0, p 1 1,
p 2 0, …, p 2 4` (the inner vertices of the three faces `ed 0, 1, 2`). -/
def W (H : HK.HKData G) (d₀ : G.Dart) : Fin 15 → V :=
  ![H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 2,
    (H.ρ.spoke d₀ 0).snd, (H.ρ.spoke d₀ 1).snd, (H.ρ.spoke d₀ 2).snd,
    H.ρ.fvert (S2.ed H d₀ 0) 3, H.ρ.fvert (S2.ed H d₀ 0) 4,
    H.ρ.fvert (S2.ed H d₀ 1) 3, H.ρ.fvert (S2.ed H d₀ 1) 4,
    H.ρ.fvert (S2.ed H d₀ 2) 3, H.ρ.fvert (S2.ed H d₀ 2) 4, H.ρ.fvert (S2.ed H d₀ 2) 5,
    H.ρ.fvert (S2.ed H d₀ 2) 6, H.ρ.fvert (S2.ed H d₀ 2) 7]

theorem faceLen_Dm {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (m : Fin 4) :
    H.ρ.faceLen (H.ρ.face (Dm H d₀ m)) = flen m := by
  fin_cases m
  · exact hS.len3
  · exact hS.len6₀
  · exact hS.len6₁
  · exact hS.len9₂

/-- The labelled vertex at position `j` of the face `Dm m` is the `j`-th vertex of its face walk. -/
theorem posMem {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (m : Fin 4) (j : Fin 9)
    (hj : j.val < flen m) : W H d₀ (vlab m j) = H.ρ.fvert (Dm H d₀ m) j.val := by
  have f5₀ := S2.fvert_ed_five H d₀ 0 hS.len6₀
  have f5₁ := S2.fvert_ed_five H d₀ 1 hS.len6₁
  have f8 := fvert_ed_last H d₀ 2 8 hS.len9₂
  have z2 := fvert_three9 hS
  have s3 := spoke_three9 hS
  fin_cases m <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · simp [flen] at hj
  · simp [flen] at hj
  · simp [flen] at hj
  · simp [flen] at hj
  · simp [flen] at hj
  · simp [flen] at hj
  · exact (S2.fvert_ed_zero H d₀ 0).symm
  · exact (S2.fvert_ed_one H d₀ 0).symm
  · exact (S2.fvert_ed_two H d₀ 0).symm
  · rfl
  · rfl
  · exact f5₀.symm
  · simp [flen] at hj
  · simp [flen] at hj
  · simp [flen] at hj
  · exact (S2.fvert_ed_zero H d₀ 1).symm
  · exact (S2.fvert_ed_one H d₀ 1).symm
  · exact (S2.fvert_ed_two H d₀ 1).symm
  · rfl
  · rfl
  · exact f5₁.symm
  · simp [flen] at hj
  · simp [flen] at hj
  · simp [flen] at hj
  · exact ((S2.fvert_ed_zero H d₀ 2).trans z2).symm
  · exact (S2.fvert_ed_one H d₀ 2).symm
  · exact (S2.fvert_ed_two H d₀ 2).symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ((congrArg (fun d : G.Dart => d.snd) s3).symm.trans f8.symm)

/-! ### Two faces of one edge, and the pair facts -/

theorem pair01 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1))) :
    ∃ c : Fin 15, InF 0 c ∧ InF 1 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 0)) ≤ 128 := by
    rw [H.ρ.face_fdart, hS.len3]
    norm_num
  rcases S2.common_ends H (H.ρ.fdart d₀ 0) hd (by rw [H.ρ.face_fdart]; exact hw) hw' with h | h
  · exact ⟨0, by decide, by decide, h.symm⟩
  · rw [H.ρ.snd_fdart] at h
    exact ⟨1, by decide, by decide, h.symm⟩

theorem pair02 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))) :
    ∃ c : Fin 15, InF 0 c ∧ InF 2 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 1)) ≤ 128 := by
    rw [H.ρ.face_fdart, hS.len3]
    norm_num
  rcases S2.common_ends H (H.ρ.fdart d₀ 1) hd (by rw [H.ρ.face_fdart]; exact hw) hw' with h | h
  · exact ⟨1, by decide, by decide, h.symm⟩
  · rw [H.ρ.snd_fdart] at h
    exact ⟨2, by decide, by decide, h.symm⟩

theorem pair03 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))) :
    ∃ c : Fin 15, InF 0 c ∧ InF 3 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 2)) ≤ 128 := by
    rw [H.ρ.face_fdart, hS.len3]
    norm_num
  rcases S2.common_ends H (H.ρ.fdart d₀ 2) hd (by rw [H.ρ.face_fdart]; exact hw) hw' with h | h
  · exact ⟨2, by decide, by decide, h.symm⟩
  · rw [H.ρ.snd_fdart] at h
    exact ⟨0, by decide, by decide, (h.trans (fvert_three9 hS)).symm⟩

theorem face_spoke_symm_zero9 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.face (H.ρ.spoke d₀ 0).symm = H.ρ.nbr d₀ 2 := by
  have h : H.ρ.face (H.ρ.spoke d₀ 3).symm = H.ρ.nbr d₀ 2 := S2.face_spoke_symm H d₀ 2
  rw [spoke_three9 hS] at h
  exact h

theorem pair12 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))) :
    ∃ c : Fin 15, InF 1 c ∧ InF 2 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.spoke d₀ 1)) ≤ 128 := by
    rw [H.ρ.face_spoke, hS.len6₁]
    norm_num
  have h1 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 1)) := by
    rw [H.ρ.face_spoke]
    exact hw'
  have h2 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 1).symm) := by
    rw [S2.face_spoke_symm_one]
    exact hw
  rcases S2.common_ends H (H.ρ.spoke d₀ 1) hd h1 h2 with h | h
  · rw [H.ρ.fst_spoke] at h
    exact ⟨1, by decide, by decide, h.symm⟩
  · exact ⟨4, by decide, by decide, h.symm⟩

theorem pair13 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))) :
    ∃ c : Fin 15, InF 1 c ∧ InF 3 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.spoke d₀ 0)) ≤ 128 := by
    rw [H.ρ.face_spoke, hS.len6₀]
    norm_num
  have h1 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 0)) := by
    rw [H.ρ.face_spoke]
    exact hw
  have h2 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 0).symm) := by
    rw [face_spoke_symm_zero9 hS]
    exact hw'
  rcases S2.common_ends H (H.ρ.spoke d₀ 0) hd h1 h2 with h | h
  · rw [H.ρ.fst_spoke] at h
    exact ⟨0, by decide, by decide, h.symm⟩
  · exact ⟨3, by decide, by decide, h.symm⟩

theorem pair23 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))) :
    ∃ c : Fin 15, InF 2 c ∧ InF 3 c ∧ W H d₀ c = w := by
  have hd : H.ρ.faceLen (H.ρ.face (H.ρ.spoke d₀ 2)) ≤ 128 := by
    rw [H.ρ.face_spoke, hS.len9₂]
    norm_num
  have h1 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 2)) := by
    rw [H.ρ.face_spoke]
    exact hw'
  have h2 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ 2).symm) := by
    rw [S2.face_spoke_symm_two]
    exact hw
  rcases S2.common_ends H (H.ρ.spoke d₀ 2) hd h1 h2 with h | h
  · rw [H.ρ.fst_spoke] at h
    exact ⟨2, by decide, by decide, h.symm⟩
  · exact ⟨5, by decide, by decide, h.symm⟩

/-- The pair facts for all pairs of distinct faces of the setup. -/
theorem pair_all {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {m m' : Fin 4} (hne : m ≠ m')
    {w : V} (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m)))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m'))) :
    ∃ c : Fin 15, InF m c ∧ InF m' c ∧ W H d₀ c = w := by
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
theorem cover_all : ∀ a : Fin 15, ∃ m : Fin 4, InF m a := by decide

/-- A label of the face `Dm m` is a vertex of that face. -/
theorem mem_of_InF {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {m : Fin 4} {c : Fin 15}
    (hc : InF m c) : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m)) := by
  obtain ⟨j, hj, rfl⟩ := hc
  rw [posMem hS m j hj, H.ρ.mem_faceVerts_iff_exists]
  exact ⟨j.val, by rw [faceLen_Dm hS]; exact hj, rfl⟩

/-- Within one face, distinct labels are distinct vertices (the tails of a face are distinct). -/
theorem inj_face {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {m : Fin 4} {a b : Fin 15}
    (ha : InF m a) (hb : InF m b) (hab : W H d₀ a = W H d₀ b) : a = b := by
  obtain ⟨j, hj, rfl⟩ := ha
  obtain ⟨k, hk, rfl⟩ := hb
  rw [posMem hS m j hj, posMem hS m k hk] at hab
  have hjk : j.val = k.val :=
    H.ρ.fvert_injOn (Dm H d₀ m) (H.faceCycle _) (by rw [faceLen_Dm hS]; exact hj)
      (by rw [faceLen_Dm hS]; exact hk) hab
  rw [Fin.ext hjk]

/-- The fifteen labelled vertices are pairwise distinct. -/
theorem W_injective {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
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

/-! ### The eighteen edges of `S` -/

/-- The eighteen edges of `S` on the labels: the triangle `0 1 2`, the spokes `i (i+3)`, and the
twelve edges of the outer cycle `3 6 7 4 8 9 5 10 11 12 13 14` (back to `3`). -/
def edgesS669 : List (Fin 15 × Fin 15) :=
  [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (6, 7), (7, 4), (4, 8), (8, 9), (9, 5),
    (5, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 3)]

/-- The adjacency of `S` on the labels, as a Boolean function. -/
def adjS669 (a b : Fin 15) : Bool :=
  edgesS669.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Each of the eighteen edges of `edgesS669` is an edge of `G`. -/
theorem edges_adj {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    ∀ e ∈ edgesS669, G.Adj (W H d₀ e.1) (W H d₀ e.2) := by
  have a01 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 1) := H.ρ.adj_fvert_succ d₀ 0
  have a12 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := H.ρ.adj_fvert_succ d₀ 1
  have a02 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 2) := by
    have h : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 3) := H.ρ.adj_fvert_succ d₀ 2
    rw [fvert_three9 hS] at h
    exact h.symm
  have spoke_adj : ∀ k : ℕ, G.Adj (H.ρ.fvert d₀ k) (H.ρ.spoke d₀ k).snd := by
    intro k
    have h := (H.ρ.spoke d₀ k).adj
    rw [H.ρ.fst_spoke] at h
    exact h
  have s0 := spoke_adj 0
  have s1 := spoke_adj 1
  have s2 := spoke_adj 2
  -- the face `ed 0`: x 1, x 0, y 0, p 0 0, p 0 1, y 1
  have o03 : G.Adj (H.ρ.spoke d₀ 0).snd (H.ρ.fvert (S2.ed H d₀ 0) 3) := by
    have h : G.Adj (H.ρ.fvert (S2.ed H d₀ 0) 2) (H.ρ.fvert (S2.ed H d₀ 0) 3) :=
      H.ρ.adj_fvert_succ _ 2
    rw [S2.fvert_ed_two] at h
    exact h
  have o34 : G.Adj (H.ρ.fvert (S2.ed H d₀ 0) 3) (H.ρ.fvert (S2.ed H d₀ 0) 4) :=
    H.ρ.adj_fvert_succ _ 3
  have o41 : G.Adj (H.ρ.fvert (S2.ed H d₀ 0) 4) (H.ρ.spoke d₀ 1).snd := by
    have h : G.Adj (H.ρ.fvert (S2.ed H d₀ 0) 4) (H.ρ.fvert (S2.ed H d₀ 0) 5) :=
      H.ρ.adj_fvert_succ _ 4
    rw [S2.fvert_ed_five H d₀ 0 hS.len6₀] at h
    exact h
  -- the face `ed 1`: x 2, x 1, y 1, p 1 0, p 1 1, y 2
  have o48 : G.Adj (H.ρ.spoke d₀ 1).snd (H.ρ.fvert (S2.ed H d₀ 1) 3) := by
    have h : G.Adj (H.ρ.fvert (S2.ed H d₀ 1) 2) (H.ρ.fvert (S2.ed H d₀ 1) 3) :=
      H.ρ.adj_fvert_succ _ 2
    rw [S2.fvert_ed_two] at h
    exact h
  have o89 : G.Adj (H.ρ.fvert (S2.ed H d₀ 1) 3) (H.ρ.fvert (S2.ed H d₀ 1) 4) :=
    H.ρ.adj_fvert_succ _ 3
  have o95 : G.Adj (H.ρ.fvert (S2.ed H d₀ 1) 4) (H.ρ.spoke d₀ 2).snd := by
    have h : G.Adj (H.ρ.fvert (S2.ed H d₀ 1) 4) (H.ρ.fvert (S2.ed H d₀ 1) 5) :=
      H.ρ.adj_fvert_succ _ 4
    rw [S2.fvert_ed_five H d₀ 1 hS.len6₁] at h
    exact h
  -- the face `ed 2`: x 0, x 2, y 2, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, y 0
  have o52 : G.Adj (H.ρ.spoke d₀ 2).snd (H.ρ.fvert (S2.ed H d₀ 2) 3) := by
    have h : G.Adj (H.ρ.fvert (S2.ed H d₀ 2) 2) (H.ρ.fvert (S2.ed H d₀ 2) 3) :=
      H.ρ.adj_fvert_succ _ 2
    rw [S2.fvert_ed_two] at h
    exact h
  have o10 : G.Adj (H.ρ.fvert (S2.ed H d₀ 2) 3) (H.ρ.fvert (S2.ed H d₀ 2) 4) :=
    H.ρ.adj_fvert_succ _ 3
  have o11 : G.Adj (H.ρ.fvert (S2.ed H d₀ 2) 4) (H.ρ.fvert (S2.ed H d₀ 2) 5) :=
    H.ρ.adj_fvert_succ _ 4
  have o12 : G.Adj (H.ρ.fvert (S2.ed H d₀ 2) 5) (H.ρ.fvert (S2.ed H d₀ 2) 6) :=
    H.ρ.adj_fvert_succ _ 5
  have o13 : G.Adj (H.ρ.fvert (S2.ed H d₀ 2) 6) (H.ρ.fvert (S2.ed H d₀ 2) 7) :=
    H.ρ.adj_fvert_succ _ 6
  have o14 : G.Adj (H.ρ.fvert (S2.ed H d₀ 2) 7) (H.ρ.spoke d₀ 0).snd := by
    have h : G.Adj (H.ρ.fvert (S2.ed H d₀ 2) 7) (H.ρ.fvert (S2.ed H d₀ 2) 8) :=
      H.ρ.adj_fvert_succ _ 7
    have e8 : H.ρ.fvert (S2.ed H d₀ 2) 8 = (H.ρ.spoke d₀ 0).snd :=
      (fvert_ed_last H d₀ 2 8 hS.len9₂).trans
        (congrArg (fun d : G.Dart => d.snd) (spoke_three9 hS))
    rw [e8] at h
    exact h
  intro e he
  simp only [edgesS669, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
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
  · exact o11
  · exact o12
  · exact o13
  · exact o14

/-- The adjacency of `S` on the labels is an adjacency of `G`. -/
theorem W_adj {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {a b : Fin 15}
    (h : adjS669 a b = true) : G.Adj (W H d₀ a) (W H d₀ b) := by
  simp only [adjS669, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, h | h⟩ := h
  · obtain ⟨rfl, rfl⟩ := h
    exact edges_adj hS e he
  · obtain ⟨rfl, rfl⟩ := h
    exact (edges_adj hS e he).symm

/-! ### The Boolean path check of `S669` -/

/-- The Boolean path check for the relation `adjS669`. -/
def pathB669 : List (Fin 15) → Bool
  | a :: b :: l => adjS669 a b && pathB669 (b :: l)
  | _ => true

theorem pathB669_spec : ∀ l : List (Fin 15), pathB669 l = true →
    Erdos64.IsPath (fun a b => adjS669 a b = true) l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have h' : adjS669 a b = true ∧ pathB669 (b :: l) = true := by
      simpa [pathB669] using h
    exact CycleList.isPath_cons_cons.mpr ⟨h'.1, pathB669_spec (b :: l) h'.2⟩

end Erdos64.Planar.HK.S2.S669
