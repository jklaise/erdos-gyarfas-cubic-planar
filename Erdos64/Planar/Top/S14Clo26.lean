/-
Erdős Problem 64 for cubic planar graphs: the type-26 closure of a Rule 10 face (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.HK.S3.M3bClose25
public import Erdos64.Planar.HK.S2.S2C

/-!
# The closure of a Rule 10 face: type 26 `(6^6 5^6 6) "66 56 6"`

Let `d` be a dart of `f` and `D = d.symm`. Let the face of `D` be a `5`-face with no `3`-face next to it
(`Pent H D`) whose neighbours `1..4` are `6`-faces (neighbour `0` is `f`). The labelled vertices of the graph `S′`
of [HK] S2.2C (`S2.S2C.W H D`, the 18 labels `< 20` other than `10, 11`) are pairwise distinct
(`S2.S2C.W_injective_Sp`, PROVED in `HK/S2/S2C.lean`). The type-26 cluster `clo26` is the relabelling `sig26` of
these labels. Its path is `y 1, x 1, x 0, y 0` on `f`, from the dart `m3bS H d` of `f` that ends at
`d.fst = x 1`. Its `5`-face (type face `1`) is the face of `D`; its four `6`-faces are the neighbours `1..4` of
`D`. Type face `m` is the setup face `tau26 m` read from position `sh26 m`. The tables were found by hand from
`hk26` and `S2.S2C.lab`; here `decide` checks them.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The relabelling of type 26: type vertex ↦ label of `S2.S2C.W`. -/
def sig26 : Fin 18 → ℕ := ![6, 1, 0, 5, 2, 7, 13, 12, 3, 4, 19, 18, 9, 14, 15, 8, 16, 17]

/-- The setup face (index of `S2.S2C.Vt`) of each type face of type 26. -/
def tau26 : Fin 5 → ℕ := ![2, 0, 5, 3, 4]

/-- The shift of each type face of type 26. -/
def sh26 : Fin 5 → ℕ := ![3, 1, 1, 2, 2]

theorem sig26_inj : ∀ a b : Fin 18, sig26 a = sig26 b → a = b := by decide

theorem sig26_lt : ∀ a : Fin 18, sig26 a < 20 := by decide

theorem sig26_ne10 : ∀ a : Fin 18, sig26 a ≠ 10 := by decide

theorem sig26_ne11 : ∀ a : Fin 18, sig26 a ≠ 11 := by decide

theorem tau26_ok : ∀ m : Fin 5, tau26 m = 0 ∨ (2 ≤ tau26 m ∧ tau26 m ≤ 5) := by decide

theorem len26_le : ∀ m : Fin hk26.faces.length, (hk26.faces.get m).length ≤ 6 := by decide

section Local

variable {H : HK.HKData G} {D : G.Dart}

theorem dr26_len (hP : HK.S2.Setup5.Pent H D)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) {t : ℕ}
    (ht : t = 0 ∨ (2 ≤ t ∧ t ≤ 5)) :
    H.ρ.faceLen (H.ρ.face (m3bDr25 H D t)) = HK.S2.S2C.lenOf t := by
  rcases ht with rfl | ⟨h2, h5⟩
  · exact hP.len5
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact hL k (by omega) (by omega)

/-- A shifted setup face: position `j` of `fdart (Dr t) s` is the label at position `(j + s) mod |Dr t|`. -/
theorem pos26 (hP : HK.S2.Setup5.Pent H D)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) {t : ℕ}
    (ht : t = 0 ∨ (2 ≤ t ∧ t ≤ 5)) (s j : ℕ) :
    H.ρ.fvert (H.ρ.fdart (m3bDr25 H D t) s) j =
      HK.S2.S2C.W H D (HK.S2.S2C.lab t ((j + s) % HK.S2.S2C.lenOf t)) := by
  have hlen := dr26_len hP hL ht
  have hpos : 0 < HK.S2.S2C.lenOf t := by
    cases t <;> simp [HK.S2.S2C.lenOf]
  rw [H.ρ.fvert_fdart]
  have h1 : H.ρ.fvert (m3bDr25 H D t) (j + s) =
      H.ρ.fvert (m3bDr25 H D t) ((j + s) % HK.S2.S2C.lenOf t) :=
    (fvert_eq_iff_mod H (m3bDr25 H D t) _ _).2 (by rw [hlen, Nat.mod_mod])
  rw [h1]
  have hV : H.ρ.fvert (m3bDr25 H D t) ((j + s) % HK.S2.S2C.lenOf t) =
      HK.S2.S2C.Vt H D t ((j + s) % HK.S2.S2C.lenOf t) := by
    cases t <;> rfl
  rw [hV]
  exact HK.S2.S2C.Vt_eq_W hP hL ht (Nat.mod_lt _ hpos)

end Local

/-- The darts of the type-26 closure. -/
def dart26 (H : HK.HKData G) (D : G.Dart) (m : Fin hk26.faces.length) : G.Dart :=
  H.ρ.fdart (m3bDr25 H D (tau26 m)) (sh26 m)

/-- The vertices of the type-26 closure. -/
def phi26 (H : HK.HKData G) (D : G.Dart) (v : Fin hk26.n) : V := HK.S2.S2C.W H D (sig26 v)

theorem dart26_len {H : HK.HKData G} {D : G.Dart} (hP : HK.S2.Setup5.Pent H D)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) (m : Fin hk26.faces.length) :
    H.ρ.faceLen (H.ρ.face (dart26 H D m)) = (hk26.faces.get m).length := by
  unfold dart26
  rw [H.ρ.face_fdart, dr26_len hP hL (tau26_ok m)]
  fin_cases m <;> rfl

theorem dart26_vert {H : HK.HKData G} {D : G.Dart} (hP : HK.S2.Setup5.Pent H D)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) (m : Fin hk26.faces.length)
    (i : Fin (hk26.faces.get m).length) :
    H.ρ.fvert (dart26 H D m) i = phi26 H D ((hk26.faces.get m).get i) := by
  fin_cases m <;> fin_cases i <;>
    exact (pos26 hP hL (tau26_ok _) _ _).trans (congrArg (HK.S2.S2C.W H D) (by decide))

/-- The first dart of the `5`-face after `d.symm` is the rotation of `d`. -/
theorem fdart_symm_one (H : HK.HKData G) (d : G.Dart) : H.ρ.fdart d.symm 1 = H.ρ.rot d := by
  have e : H.ρ.fdart d.symm 1 = H.ρ.facePerm (H.ρ.fdart d.symm 0) := H.ρ.fdart_succ _ 0
  rw [e]
  show H.ρ.facePerm d.symm = H.ρ.rot d
  exact H.ρ.facePerm_symm_apply d

/-- The fourth vertex of the start dart: the vertex after `d.snd` on `f`. -/
theorem m3bS_fvert3 (H : HK.HKData G) (d : G.Dart) :
    H.ρ.fvert (m3bS H d) 3 = (H.ρ.rot d.symm).snd := by
  have e3 : H.ρ.fdart (m3bS H d) 3 = H.ρ.fdart d 2 := by
    have h := m3b_fdart_fdart H (m3bS H d) 1 2
    rw [m3bS_fdart1] at h
    exact h.symm
  show (H.ρ.fdart (m3bS H d) 3).fst = (H.ρ.rot d.symm).snd
  rw [e3]
  have e2 : H.ρ.fdart d 2 = H.ρ.facePerm (H.ρ.fdart d 1) := H.ρ.fdart_succ _ 1
  have e1 : H.ρ.fdart d 1 = H.ρ.facePerm (H.ρ.fdart d 0) := H.ρ.fdart_succ _ 0
  rw [e2, H.ρ.fst_facePerm, e1]
  rfl

theorem path26 (H : HK.HKData G) (d : G.Dart) (hP : HK.S2.Setup5.Pent H d.symm)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d.symm k) = 6) (i : Fin hk26.path.length) :
    phi26 H d.symm (hk26.path.get i) = H.ρ.fvert (m3bS H d) i := by
  fin_cases i
  · have h6 : HK.S2.S2C.W H d.symm 6 = HK.S2.Setup5.yv H d.symm 1 :=
      HK.S2.S2C.W_y hP hL (i := 1) (by norm_num)
    show HK.S2.S2C.W H d.symm 6 = H.ρ.fvert (m3bS H d) 0
    rw [h6, m3bS_fvert0]
    show (H.ρ.rot (H.ρ.fdart d.symm 1)).snd = (H.ρ.rot (H.ρ.rot d)).snd
    rw [fdart_symm_one]
  · have h1 : HK.S2.S2C.W H d.symm 1 = H.ρ.fvert d.symm 1 := HK.S2.S2C.W_small (by norm_num)
    show HK.S2.S2C.W H d.symm 1 = H.ρ.fvert (m3bS H d) 1
    rw [h1, m3bS_fvert1]
    show (H.ρ.fdart d.symm 1).fst = d.fst
    rw [fdart_symm_one, H.ρ.fst_rot]
  · have h0 : HK.S2.S2C.W H d.symm 0 = H.ρ.fvert d.symm 0 := HK.S2.S2C.W_small (by norm_num)
    show HK.S2.S2C.W H d.symm 0 = H.ρ.fvert (m3bS H d) 2
    rw [h0, m3bS_fvert2]
    rfl
  · have h5 : HK.S2.S2C.W H d.symm 5 = HK.S2.Setup5.yv H d.symm 0 :=
      HK.S2.S2C.W_y hP hL (i := 0) (by norm_num)
    show HK.S2.S2C.W H d.symm 5 = H.ρ.fvert (m3bS H d) 3
    rw [h5, m3bS_fvert3]
    rfl

/-- **The closure of a Rule 10 face**, a cluster of type 26 whose `5`-face is the face of `d.symm`, for a dart
`d` of `f`. -/
noncomputable def clo26 (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (hP : HK.S2.Setup5.Pent H d.symm)
    (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d.symm k) = 6) (hf : 7 ≤ H.ρ.faceLen f) :
    Cluster H f where
  T := hk26
  mem := by simp [orientedTypes, typeList]
  d₀ := m3bS H d
  face_d₀ := (m3bS_face H d).trans hdf
  φ := phi26 H d.symm
  inj := by
    intro a b h
    exact sig26_inj a b (HK.S2.S2C.W_injective_Sp hP hL (sig26_lt a) (sig26_ne10 a) (sig26_ne11 a)
      (sig26_lt b) (sig26_ne10 b) (sig26_ne11 b) h)
  path_eq := path26 H d hP hL
  dart := dart26 H d.symm
  dart_face_ne := by
    intro m h
    have h1 := dart26_len hP hL m
    rw [h] at h1
    have h2 := len26_le m
    omega
  dart_len := dart26_len hP hL
  dart_vert := dart26_vert hP hL

section Facts

variable (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
  (hP : HK.S2.Setup5.Pent H d.symm)
  (hL : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr d.symm k) = 6) (hf : 7 ≤ H.ρ.faceLen f)

/-- The `5`-face of the closure is the face of `d.symm`. -/
theorem clo26_face1 :
    H.ρ.face ((clo26 H d hdf hP hL hf).dart (⟨1, by decide⟩ : Fin hk26.faces.length)) = H.ρ.face d.symm :=
  H.ρ.face_fdart d.symm 1

theorem clo26_phi1 : (clo26 H d hdf hP hL hf).φ (⟨1, by decide⟩ : Fin hk26.n) = d.fst :=
  (path26 H d hP hL ⟨1, by decide⟩).trans (m3bS_fvert1 H d)

theorem clo26_phi2 : (clo26 H d hdf hP hL hf).φ (⟨2, by decide⟩ : Fin hk26.n) = d.snd :=
  (path26 H d hP hL ⟨2, by decide⟩).trans (m3bS_fvert2 H d)

end Facts

/-- Each vertex of the `5`-face of type 26 other than the path vertices `1, 2` lies on two other faces. -/
theorem hk26_inner : ∀ s : Fin hk26.n, s ∈ hk26.faces.get (⟨1, by decide⟩ : Fin hk26.faces.length) →
    s ≠ ⟨1, by decide⟩ → s ≠ ⟨2, by decide⟩ →
    ∃ a b : Fin hk26.faces.length, a ≠ b ∧ a ≠ ⟨1, by decide⟩ ∧ b ≠ ⟨1, by decide⟩ ∧
      s ∈ hk26.faces.get a ∧ s ∈ hk26.faces.get b := by
  decide

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.clo26
#print axioms Erdos64.Planar.Top.S14.clo26_phi1
#print axioms Erdos64.Planar.Top.S14.hk26_inner
