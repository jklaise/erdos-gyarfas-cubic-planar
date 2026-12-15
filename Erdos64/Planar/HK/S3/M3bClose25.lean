/-
Erdős Problem 64 for cubic planar graphs: the closure of a `(6,6,6,6,6)` link sender, a cluster of type 25 (M-3 (b),
agent M3).
-/
module

public import Erdos64.Planar.HK.S3.M3bRot
public import Erdos64.Planar.HK.S2.S2C

/-!
# The closure of a Rule 11 sender: type 25 `(6^6 5^6 6) "6656 6"`

The sender is the `5`-face of `D = m3bD H d` with five `6`-neighbours (`S2.Setup5.Pent H D` and `hL`). Its twenty
labelled vertices `S2.S2C.W H D` are pairwise distinct (`S2.S2C.W_injective_S`, PROVED in `HK/S2/S2C.lean`). The
type-25 cluster `m3bClo25` is the relabelling `σ = m3bSig25` (`v = x 0`, `u = y 0`); its path is `x, u, y` on `f`
(`x = p^0_0`, `y = p^4_1`). Type 25 has six faces, as many as the closure, which is what the count in
`m3b_exists_piF` needs.

`m3b_link25`: `u = d.fst` is a path vertex of a cluster of `Π_f`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The relabelling of type 25: type vertex ↦ label of `S2.S2C.W`. -/
def m3bSig25 : Fin 20 → ℕ := ![10, 5, 19, 0, 1, 6, 11, 18, 9, 4, 2, 3, 8, 15, 14, 7, 13, 12, 16, 17]

/-- The setup face (index of `S2.S2C.Vt`) of each type face of type 25. -/
def m3bTau25 : Fin 6 → ℕ := ![1, 5, 0, 3, 2, 4]

/-- The shift of each type face of type 25. -/
def m3bSh25 : Fin 6 → ℕ := ![4, 0, 1, 2, 4, 2]

theorem m3bSig25_inj : ∀ a b : Fin 20, m3bSig25 a = m3bSig25 b → a = b := by decide

theorem m3bSig25_lt : ∀ a : Fin 20, m3bSig25 a < 20 := by decide

theorem m3bTau25_le : ∀ m : Fin 6, m3bTau25 m ≤ 5 := by decide

/-- The setup darts: the `5`-face and the faces across its edges. -/
def m3bDr25 (H : HK.HKData G) (D : G.Dart) : ℕ → G.Dart
  | 0 => D
  | k + 1 => (H.ρ.fdart D k).symm

theorem m3b_Dr25_ne {H : HK.HKData G} {D : G.Dart} {f : H.ρ.Face}
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face D)) (H.ρ.faceVerts f)) (t : ℕ) :
    H.ρ.face (m3bDr25 H D t) ≠ f := by
  cases t with
  | zero => exact m3b_ne_self hdisj
  | succ k => exact m3b_ne_ed hdisj k

theorem m3b_Dr25_len {H : HK.HKData G} {D : G.Dart} (hP : S2.Setup5.Pent H D)
    (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) {t : ℕ} (ht : t ≤ 5) :
    H.ρ.faceLen (H.ρ.face (m3bDr25 H D t)) = S2.S2C.lenOf t := by
  cases t with
  | zero => exact hP.len5
  | succ k => exact hL k (by omega)

/-- A shifted setup face: position `j` of `fdart (Dr t) s` is the label at position `(j + s) mod |Dr t|`. -/
theorem m3b_pos25 {H : HK.HKData G} {D : G.Dart} (hP : S2.Setup5.Pent H D)
    (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) {t : ℕ} (ht : t ≤ 5) (s j : ℕ) :
    H.ρ.fvert (H.ρ.fdart (m3bDr25 H D t) s) j =
      S2.S2C.W H D (S2.S2C.lab t ((j + s) % S2.S2C.lenOf t)) := by
  have hlen := m3b_Dr25_len hP hL ht
  have hpos : 0 < S2.S2C.lenOf t := by
    cases t <;> simp [S2.S2C.lenOf]
  rw [H.ρ.fvert_fdart]
  have h1 : H.ρ.fvert (m3bDr25 H D t) (j + s) = H.ρ.fvert (m3bDr25 H D t) ((j + s) % S2.S2C.lenOf t) :=
    (fvert_eq_iff_mod H (m3bDr25 H D t) _ _).2 (by rw [hlen, Nat.mod_mod])
  rw [h1]
  have hV : H.ρ.fvert (m3bDr25 H D t) ((j + s) % S2.S2C.lenOf t) =
      S2.S2C.Vt H D t ((j + s) % S2.S2C.lenOf t) := by
    cases t <;> rfl
  rw [hV]
  exact S2.S2C.Vt_eq_W_S hP hL (by omega) (Nat.mod_lt _ hpos)

/-- The darts of the type-25 closure. -/
def m3bDart25 (H : HK.HKData G) (D : G.Dart) (m : Fin hk25.faces.length) : G.Dart :=
  H.ρ.fdart (m3bDr25 H D (m3bTau25 m)) (m3bSh25 m)

/-- The vertices of the type-25 closure. -/
def m3bPhi25 (H : HK.HKData G) (D : G.Dart) (v : Fin hk25.n) : V := S2.S2C.W H D (m3bSig25 v)

theorem m3bDart25_len {H : HK.HKData G} {D : G.Dart} (hP : S2.Setup5.Pent H D)
    (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) (m : Fin hk25.faces.length) :
    H.ρ.faceLen (H.ρ.face (m3bDart25 H D m)) = (hk25.faces.get m).length := by
  unfold m3bDart25
  rw [H.ρ.face_fdart, m3b_Dr25_len hP hL (m3bTau25_le m)]
  fin_cases m <;> rfl

theorem m3bDart25_vert {H : HK.HKData G} {D : G.Dart} (hP : S2.Setup5.Pent H D)
    (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr D k) = 6) (m : Fin hk25.faces.length)
    (i : Fin (hk25.faces.get m).length) :
    H.ρ.fvert (m3bDart25 H D m) i = m3bPhi25 H D ((hk25.faces.get m).get i) := by
  fin_cases m <;> fin_cases i <;>
    exact (m3b_pos25 hP hL (m3bTau25_le _) _ _).trans (congrArg (S2.S2C.W H D) (by decide))

theorem m3bPath25 (H : HK.HKData G) (d : G.Dart) (hP : S2.Setup5.Pent H (m3bD H d))
    (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr (m3bD H d) k) = 6) (i : Fin hk25.path.length) :
    m3bPhi25 H (m3bD H d) (hk25.path.get i) = H.ρ.fvert (m3bS H d) i := by
  have hL' : ∀ k, 1 ≤ k → k ≤ 4 → H.ρ.faceLen (H.ρ.nbr (m3bD H d) k) = 6 := fun k _ hk => hL k hk
  fin_cases i
  · have hx : S2.S2C.W H (m3bD H d) 10 = H.ρ.fvert (H.ρ.fdart (m3bD H d) 0).symm 3 :=
      S2.S2C.W_p0 (j := 0) (by norm_num)
    show S2.S2C.W H (m3bD H d) 10 = H.ρ.fvert (m3bS H d) 0
    rw [hx, m3bS_fvert0]
    exact m3b_x H d
  · have hu : S2.S2C.W H (m3bD H d) 5 = (H.ρ.spoke (m3bD H d) 0).snd :=
      S2.S2C.W_y hP hL' (i := 0) (by norm_num)
    show S2.S2C.W H (m3bD H d) 5 = H.ρ.fvert (m3bS H d) 1
    rw [hu, m3bS_fvert1]
    exact m3b_spoke0_snd H d
  · have hy : S2.S2C.W H (m3bD H d) 19 = H.ρ.fvert (H.ρ.fdart (m3bD H d) 4).symm 4 :=
      S2.S2C.W_p1 (j := 4) (by norm_num)
    show S2.S2C.W H (m3bD H d) 19 = H.ρ.fvert (m3bS H d) 2
    rw [hy, m3bS_fvert2]
    exact m3b_y H d (k := 4) hP.len5 (hL 4 (by norm_num))

/-- **The closure of a Rule 11 sender**, a cluster of type 25 with `d.fst` the middle vertex of its path. -/
noncomputable def m3bClo25 (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (hP : S2.Setup5.Pent H (m3bD H d)) (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr (m3bD H d) k) = 6)
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (m3bD H d))) (H.ρ.faceVerts f)) : Cluster H f where
  T := hk25
  mem := by simp [orientedTypes, typeList]
  d₀ := m3bS H d
  face_d₀ := (m3bS_face H d).trans hdf
  φ := m3bPhi25 H (m3bD H d)
  inj := by
    intro a b h
    exact m3bSig25_inj a b (S2.S2C.W_injective_S hP hL (m3bSig25_lt a) (m3bSig25_lt b) h)
  path_eq := m3bPath25 H d hP hL
  dart := m3bDart25 H (m3bD H d)
  dart_face_ne := by
    intro m
    unfold m3bDart25
    rw [H.ρ.face_fdart]
    exact m3b_Dr25_ne hdisj _
  dart_len := m3bDart25_len hP hL
  dart_vert := m3bDart25_vert hP hL

/-! ### The data of `m3b_exists_piF` for type 25 (`ms = 2`, `ma = 1`, `mb = 0`, `a0 = 1`, `b0 = 3`) -/

theorem m3b25_sa : (⟨2, by decide⟩ : Fin hk25.faces.length) ≠ ⟨1, by decide⟩ := by decide
theorem m3b25_sb : (⟨2, by decide⟩ : Fin hk25.faces.length) ≠ ⟨0, by decide⟩ := by decide
theorem m3b25_ab : (⟨1, by decide⟩ : Fin hk25.faces.length) ≠ ⟨0, by decide⟩ := by decide
theorem m3b25_ls :
    (hk25.faces.get ⟨2, by decide⟩).length = 3 ∨ (hk25.faces.get ⟨2, by decide⟩).length = 5 := by
  decide
theorem m3b25_la : (hk25.faces.get ⟨1, by decide⟩).length = 6 := by decide
theorem m3b25_lb : (hk25.faces.get ⟨0, by decide⟩).length = 6 := by decide
theorem m3b25_bs : (⟨3, by decide⟩ : Fin hk25.n) ∈ hk25.faces.get ⟨2, by decide⟩ := by decide
theorem m3b25_ba : (⟨3, by decide⟩ : Fin hk25.n) ∈ hk25.faces.get ⟨1, by decide⟩ := by decide
theorem m3b25_bb : (⟨3, by decide⟩ : Fin hk25.n) ∈ hk25.faces.get ⟨0, by decide⟩ := by decide
theorem m3b25_aa : (⟨1, by decide⟩ : Fin hk25.n) ∈ hk25.faces.get ⟨1, by decide⟩ := by decide
theorem m3b25_ab' : (⟨1, by decide⟩ : Fin hk25.n) ∈ hk25.faces.get ⟨0, by decide⟩ := by decide
theorem m3b25_ne : (⟨1, by decide⟩ : Fin hk25.n) ≠ ⟨3, by decide⟩ := by decide
theorem m3b25_P : (⟨1, by decide⟩ : Fin hk25.n) ∈ hk25.path := by decide
theorem m3b25_card : (hk25.faces.get ⟨2, by decide⟩).length = 5 → 6 ≤ hk25.faces.length := by decide

/-- **M-3 (b) for a Rule 11 link.** If the sender of the link into `f` at `u = d.fst` is a `5`-face with five
`6`-neighbours, vertex-disjoint from `f`, then `u` is a path vertex of a cluster of `Π_f`. -/
theorem m3b_link25 (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h4 : 4 ≤ H.ρ.faceLen f) (hP : S2.Setup5.Pent H (m3bD H d))
    (hL : ∀ k, k ≤ 4 → H.ρ.faceLen (H.ρ.nbr (m3bD H d) k) = 6)
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (m3bD H d))) (H.ρ.faceVerts f)) :
    ∃ c ∈ PiF H f, d.fst ∈ c.pathVerts := by
  have hface : H.ρ.face ((m3bClo25 H d hdf hP hL hdisj).dart (⟨2, by decide⟩ : Fin hk25.faces.length)) =
      H.ρ.face (m3bD H d) :=
    H.ρ.face_fdart (m3bD H d) 1
  have hdisj' : Disjoint (H.ρ.faceVerts (H.ρ.face
      ((m3bClo25 H d hdf hP hL hdisj).dart (⟨2, by decide⟩ : Fin hk25.faces.length)))) (H.ρ.faceVerts f) := by
    rw [hface]
    exact hdisj
  obtain ⟨c, hc, hu⟩ := m3b_exists_piF (m3bClo25 H d hdf hP hL hdisj) h4
    (ms := (⟨2, by decide⟩ : Fin hk25.faces.length)) (ma := (⟨1, by decide⟩ : Fin hk25.faces.length))
    (mb := (⟨0, by decide⟩ : Fin hk25.faces.length))
    (a0 := (⟨1, by decide⟩ : Fin hk25.n)) (b0 := (⟨3, by decide⟩ : Fin hk25.n))
    m3b25_sa m3b25_sb m3b25_ab m3b25_ls m3b25_la m3b25_lb hdisj' m3b25_bs m3b25_ba m3b25_bb m3b25_aa
    m3b25_ab' m3b25_ne m3b25_P m3b25_card
  have hφ : (m3bClo25 H d hdf hP hL hdisj).φ (⟨1, by decide⟩ : Fin hk25.n) = d.fst :=
    (m3bPath25 H d hP hL ⟨1, by decide⟩).trans (m3bS_fvert1 H d)
  refine ⟨c, hc, ?_⟩
  rw [← hφ]
  exact hu

#print axioms m3b_link25

end Erdos64.Planar.HK.S3.Tree
