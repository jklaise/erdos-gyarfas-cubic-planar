/-
Erdős Problem 64 for cubic planar graphs: the closure of a `(6,9,6)` link sender, a cluster of type 36 (M-3 (b),
agent M3).
-/
module

public import Erdos64.Planar.HK.S3.M3bRot
public import Erdos64.Planar.HK.S2.Setup669

/-!
# The closure of a Rule 7(b) sender: type 36 `(6^3 6)*`

The sender is the `3`-face of `D = m3bD H d` with neighbours `6, 9, 6` across the edges `0, 1, 2` of `D`. The setup
`S2.S669.Conf9` wants the `9`-face across the edge `2`, so it is read at `E = fdart D 2` (`v = x 1`, `u = y 1`). Its
fifteen labelled vertices `S2.S669.W H E` are pairwise distinct (`S2.S669.W_injective`, PROVED). The type-36 cluster
`m3bClo36` is the relabelling `σ = m3bSig36`; its path is `x, u, y` on `f` (`x = p 1 0`, `y = p 0 1`).

`m3b_link36`: `u = d.fst` is a path vertex of a cluster of `Π_f`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The relabelling of type 36: type vertex ↦ label of `S2.S669.W`. -/
def m3bSig36 : Fin 15 → Fin 15 := ![8, 4, 7, 1, 2, 5, 9, 6, 3, 0, 10, 11, 12, 13, 14]

/-- The setup face of each type face of type 36. -/
def m3bTau36 : Fin 4 → Fin 4 := ![2, 1, 0, 3]

/-- The shift of each type face of type 36. -/
def m3bSh36 : Fin 4 → ℕ := ![4, 0, 2, 2]

theorem m3bSig36_inj : ∀ a b : Fin 15, m3bSig36 a = m3bSig36 b → a = b := by decide

theorem m3b_flen669_pos (t : Fin 4) : 0 < S2.S669.flen t := by
  fin_cases t <;> decide

theorem m3b_flen669_le (t : Fin 4) : S2.S669.flen t ≤ 9 := by
  fin_cases t <;> decide

theorem m3b_flen669_lt (t : Fin 4) (x : ℕ) : x % S2.S669.flen t < 9 :=
  lt_of_lt_of_le (Nat.mod_lt _ (m3b_flen669_pos t)) (m3b_flen669_le t)

/-- A shifted setup face: position `j` of `fdart (Dm t) s` is the label at position `(j + s) mod |Dm t|`. -/
theorem m3b_pos669 {H : HK.HKData G} {E : G.Dart} (hS : S2.S669.Conf9 H E) (t : Fin 4) (s j : ℕ) :
    H.ρ.fvert (H.ρ.fdart (S2.S669.Dm H E t) s) j =
      S2.S669.W H E (S2.S669.vlab t ⟨(j + s) % S2.S669.flen t, m3b_flen669_lt t _⟩) := by
  rw [H.ρ.fvert_fdart]
  have hL := S2.S669.faceLen_Dm hS t
  have h1 : H.ρ.fvert (S2.S669.Dm H E t) (j + s) =
      H.ρ.fvert (S2.S669.Dm H E t) ((j + s) % S2.S669.flen t) :=
    (fvert_eq_iff_mod H (S2.S669.Dm H E t) _ _).2 (by rw [hL, Nat.mod_mod])
  rw [h1]
  exact (S2.S669.posMem hS t ⟨(j + s) % S2.S669.flen t, m3b_flen669_lt t _⟩
    (Nat.mod_lt _ (m3b_flen669_pos t))).symm

/-- No setup face is `f` when the sender is vertex-disjoint from `f`. -/
theorem m3b_Dm669_ne {H : HK.HKData G} {E : G.Dart} {f : H.ρ.Face}
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face E)) (H.ρ.faceVerts f)) (t : Fin 4) :
    H.ρ.face (S2.S669.Dm H E t) ≠ f := by
  fin_cases t
  · exact m3b_ne_self hdisj
  · exact m3b_ne_ed hdisj 0
  · exact m3b_ne_ed hdisj 1
  · exact m3b_ne_ed hdisj 2

/-- The darts of the type-36 closure. -/
def m3bDart36 (H : HK.HKData G) (E : G.Dart) (m : Fin hk36.faces.length) : G.Dart :=
  H.ρ.fdart (S2.S669.Dm H E (m3bTau36 m)) (m3bSh36 m)

/-- The vertices of the type-36 closure. -/
def m3bPhi36 (H : HK.HKData G) (E : G.Dart) (v : Fin hk36.n) : V := S2.S669.W H E (m3bSig36 v)

theorem m3bDart36_len {H : HK.HKData G} {E : G.Dart} (hS : S2.S669.Conf9 H E) (m : Fin hk36.faces.length) :
    H.ρ.faceLen (H.ρ.face (m3bDart36 H E m)) = (hk36.faces.get m).length := by
  unfold m3bDart36
  rw [H.ρ.face_fdart, S2.S669.faceLen_Dm hS]
  fin_cases m <;> rfl

theorem m3bDart36_vert {H : HK.HKData G} {E : G.Dart} (hS : S2.S669.Conf9 H E) (m : Fin hk36.faces.length)
    (i : Fin (hk36.faces.get m).length) :
    H.ρ.fvert (m3bDart36 H E m) i = m3bPhi36 H E ((hk36.faces.get m).get i) := by
  fin_cases m <;> fin_cases i <;>
    exact (m3b_pos669 hS _ _ _).trans (congrArg (S2.S669.W H E) (by decide))

theorem m3bPath36 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face (m3bD H d)) = 3)
    (hS : S2.S669.Conf9 H (H.ρ.fdart (m3bD H d) 2)) (i : Fin hk36.path.length) :
    m3bPhi36 H (H.ρ.fdart (m3bD H d) 2) (hk36.path.get i) = H.ρ.fvert (m3bS H d) i := by
  fin_cases i
  · show H.ρ.fvert (H.ρ.fdart (H.ρ.fdart (m3bD H d) 2) 1).symm 3 = H.ρ.fvert (m3bS H d) 0
    rw [m3b_fdart21 H (m3bD H d) h3, m3bS_fvert0]
    exact m3b_x H d
  · show (H.ρ.rot (H.ρ.fdart (H.ρ.fdart (m3bD H d) 2) 1)).snd = H.ρ.fvert (m3bS H d) 1
    rw [m3b_fdart21 H (m3bD H d) h3, m3b_rot_D, m3bS_fvert1]
    exact H.ρ.fst_rot d
  · show H.ρ.fvert (H.ρ.fdart (m3bD H d) 2).symm 4 = H.ρ.fvert (m3bS H d) 2
    rw [m3b_y H d (k := 2) h3 hS.len6₀, m3bS_fvert2]

/-- **The closure of a Rule 7(b) sender**, a cluster of type 36 with `d.fst` the middle vertex of its path. -/
noncomputable def m3bClo36 (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h3 : H.ρ.faceLen (H.ρ.face (m3bD H d)) = 3) (hS : S2.S669.Conf9 H (H.ρ.fdart (m3bD H d) 2))
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (m3bD H d))) (H.ρ.faceVerts f)) : Cluster H f where
  T := hk36
  mem := by simp [orientedTypes, typeList]
  d₀ := m3bS H d
  face_d₀ := (m3bS_face H d).trans hdf
  φ := m3bPhi36 H (H.ρ.fdart (m3bD H d) 2)
  inj := by
    intro a b h
    exact m3bSig36_inj a b (S2.S669.W_injective hS h)
  path_eq := m3bPath36 H d h3 hS
  dart := m3bDart36 H (H.ρ.fdart (m3bD H d) 2)
  dart_face_ne := by
    intro m
    unfold m3bDart36
    rw [H.ρ.face_fdart]
    have hdisjE : Disjoint (H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (m3bD H d) 2))) (H.ρ.faceVerts f) := by
      rw [H.ρ.face_fdart]
      exact hdisj
    exact m3b_Dm669_ne hdisjE _
  dart_len := m3bDart36_len hS
  dart_vert := m3bDart36_vert hS

/-! ### The data of `m3b_exists_piF` for type 36 (`ms = 2`, `ma = 1`, `mb = 0`, `a0 = 1`, `b0 = 3`) -/

theorem m3b36_sa : (⟨2, by decide⟩ : Fin hk36.faces.length) ≠ ⟨1, by decide⟩ := by decide
theorem m3b36_sb : (⟨2, by decide⟩ : Fin hk36.faces.length) ≠ ⟨0, by decide⟩ := by decide
theorem m3b36_ab : (⟨1, by decide⟩ : Fin hk36.faces.length) ≠ ⟨0, by decide⟩ := by decide
theorem m3b36_ls :
    (hk36.faces.get ⟨2, by decide⟩).length = 3 ∨ (hk36.faces.get ⟨2, by decide⟩).length = 5 := by
  decide
theorem m3b36_la : (hk36.faces.get ⟨1, by decide⟩).length = 6 := by decide
theorem m3b36_lb : (hk36.faces.get ⟨0, by decide⟩).length = 6 := by decide
theorem m3b36_bs : (⟨3, by decide⟩ : Fin hk36.n) ∈ hk36.faces.get ⟨2, by decide⟩ := by decide
theorem m3b36_ba : (⟨3, by decide⟩ : Fin hk36.n) ∈ hk36.faces.get ⟨1, by decide⟩ := by decide
theorem m3b36_bb : (⟨3, by decide⟩ : Fin hk36.n) ∈ hk36.faces.get ⟨0, by decide⟩ := by decide
theorem m3b36_aa : (⟨1, by decide⟩ : Fin hk36.n) ∈ hk36.faces.get ⟨1, by decide⟩ := by decide
theorem m3b36_ab' : (⟨1, by decide⟩ : Fin hk36.n) ∈ hk36.faces.get ⟨0, by decide⟩ := by decide
theorem m3b36_ne : (⟨1, by decide⟩ : Fin hk36.n) ≠ ⟨3, by decide⟩ := by decide
theorem m3b36_P : (⟨1, by decide⟩ : Fin hk36.n) ∈ hk36.path := by decide
theorem m3b36_card : (hk36.faces.get ⟨2, by decide⟩).length = 5 → 6 ≤ hk36.faces.length := by decide

/-- **M-3 (b) for a Rule 7(b) link.** If the sender of the link into `f` at `u = d.fst` is a `3`-face with
neighbours `6, 9, 6` across the edges `0, 1, 2` of `m3bD H d`, vertex-disjoint from `f`, then `u` is a path vertex
of a cluster of `Π_f`. -/
theorem m3b_link36 (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h4 : 4 ≤ H.ρ.faceLen f) (h3 : H.ρ.faceLen (H.ρ.face (m3bD H d)) = 3)
    (hS : S2.S669.Conf9 H (H.ρ.fdart (m3bD H d) 2))
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (m3bD H d))) (H.ρ.faceVerts f)) :
    ∃ c ∈ PiF H f, d.fst ∈ c.pathVerts := by
  have hface : H.ρ.face ((m3bClo36 H d hdf h3 hS hdisj).dart (⟨2, by decide⟩ : Fin hk36.faces.length)) =
      H.ρ.face (m3bD H d) :=
    (H.ρ.face_fdart (H.ρ.fdart (m3bD H d) 2) 2).trans (H.ρ.face_fdart (m3bD H d) 2)
  have hdisj' : Disjoint (H.ρ.faceVerts (H.ρ.face
      ((m3bClo36 H d hdf h3 hS hdisj).dart (⟨2, by decide⟩ : Fin hk36.faces.length)))) (H.ρ.faceVerts f) := by
    rw [hface]
    exact hdisj
  obtain ⟨c, hc, hu⟩ := m3b_exists_piF (m3bClo36 H d hdf h3 hS hdisj) h4
    (ms := (⟨2, by decide⟩ : Fin hk36.faces.length)) (ma := (⟨1, by decide⟩ : Fin hk36.faces.length))
    (mb := (⟨0, by decide⟩ : Fin hk36.faces.length))
    (a0 := (⟨1, by decide⟩ : Fin hk36.n)) (b0 := (⟨3, by decide⟩ : Fin hk36.n))
    m3b36_sa m3b36_sb m3b36_ab m3b36_ls m3b36_la m3b36_lb hdisj' m3b36_bs m3b36_ba m3b36_bb m3b36_aa
    m3b36_ab' m3b36_ne m3b36_P m3b36_card
  have hφ : (m3bClo36 H d hdf h3 hS hdisj).φ (⟨1, by decide⟩ : Fin hk36.n) = d.fst := by
    show (H.ρ.rot (H.ρ.fdart (H.ρ.fdart (m3bD H d) 2) 1)).snd = d.fst
    rw [m3b_fdart21 H (m3bD H d) h3, m3b_rot_D]
    exact H.ρ.fst_rot d
  refine ⟨c, hc, ?_⟩
  rw [← hφ]
  exact hu

#print axioms m3b_link36

end Erdos64.Planar.HK.S3.Tree
