/-
Erdős Problem 64 for cubic planar graphs: the closure of a `(6,6,6)` link sender, a cluster of type 22 (M-3 (b),
agent M3).
-/
module

public import Erdos64.Planar.HK.S3.M3bRot
public import Erdos64.Planar.HK.S2.Setup666

/-!
# The closure of a Rule 8 sender: type 22 `(6^3 6)`

The sender is the `3`-face of the dart `D = m3bD H d` with three `6`-neighbours (`S2.Conf H D`). Its twelve
labelled vertices `S2.W H D` are pairwise distinct (`S2.W_injective`, PROVED in `HK/S2/Setup666.lean`). The type-22
cluster `m3bClo22` is the relabelling `σ = m3bSig22` of these labels (`v = x 0`, `u = y 0`): its path is
`x, u, y` (`x = p 0 0`, `y = p 2 1`) on `f`, and type face `m` is the setup face `τ m` read from position `sh m`.
The tables (σ, τ, sh) were found and checked by `fullproof/lean/M3/scripts/m3_relabel2.py`; here `decide` checks them.

`m3b_link22`: `u = d.fst` is a path vertex of a cluster of `Π_f` (by `m3b_exists_piF`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The relabelling of type 22: type vertex ↦ label of `S2.W`. -/
def m3bSig22 : Fin 12 → Fin 12 := ![6, 3, 11, 0, 1, 4, 7, 10, 5, 2, 8, 9]

/-- The setup face of each type face of type 22. -/
def m3bTau22 : Fin 4 → Fin 4 := ![1, 3, 0, 2]

/-- The shift of each type face of type 22. -/
def m3bSh22 : Fin 4 → ℕ := ![4, 0, 1, 3]

theorem m3bSig22_inj : ∀ a b : Fin 12, m3bSig22 a = m3bSig22 b → a = b := by decide

theorem m3b_flen666_pos (t : Fin 4) : 0 < S2.flen t := by
  fin_cases t <;> decide

theorem m3b_flen666_le (t : Fin 4) : S2.flen t ≤ 6 := by
  fin_cases t <;> decide

theorem m3b_flen666_lt (t : Fin 4) (x : ℕ) : x % S2.flen t < 6 :=
  lt_of_lt_of_le (Nat.mod_lt _ (m3b_flen666_pos t)) (m3b_flen666_le t)

/-- A shifted setup face: position `j` of `fdart (Dm t) s` is the label at position `(j + s) mod |Dm t|`. -/
theorem m3b_pos666 {H : HK.HKData G} {D : G.Dart} (hS : S2.Conf H D) (t : Fin 4) (s j : ℕ) :
    H.ρ.fvert (H.ρ.fdart (S2.Dm H D t) s) j =
      S2.W H D (S2.vlab t ⟨(j + s) % S2.flen t, m3b_flen666_lt t _⟩) := by
  rw [H.ρ.fvert_fdart]
  have hL := S2.faceLen_Dm hS t
  have h1 : H.ρ.fvert (S2.Dm H D t) (j + s) = H.ρ.fvert (S2.Dm H D t) ((j + s) % S2.flen t) :=
    (fvert_eq_iff_mod H (S2.Dm H D t) _ _).2 (by rw [hL, Nat.mod_mod])
  rw [h1]
  exact (S2.posMem hS t ⟨(j + s) % S2.flen t, m3b_flen666_lt t _⟩
    (Nat.mod_lt _ (m3b_flen666_pos t))).symm

/-- No setup face is `f` when the sender is vertex-disjoint from `f`. -/
theorem m3b_Dm666_ne {H : HK.HKData G} {D : G.Dart} {f : H.ρ.Face}
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face D)) (H.ρ.faceVerts f)) (t : Fin 4) :
    H.ρ.face (S2.Dm H D t) ≠ f := by
  fin_cases t
  · exact m3b_ne_self hdisj
  · exact m3b_ne_ed hdisj 0
  · exact m3b_ne_ed hdisj 1
  · exact m3b_ne_ed hdisj 2

/-- The darts of the type-22 closure. -/
def m3bDart22 (H : HK.HKData G) (D : G.Dart) (m : Fin hk22.faces.length) : G.Dart :=
  H.ρ.fdart (S2.Dm H D (m3bTau22 m)) (m3bSh22 m)

/-- The vertices of the type-22 closure. -/
def m3bPhi22 (H : HK.HKData G) (D : G.Dart) (v : Fin hk22.n) : V := S2.W H D (m3bSig22 v)

theorem m3bDart22_len {H : HK.HKData G} {D : G.Dart} (hS : S2.Conf H D) (m : Fin hk22.faces.length) :
    H.ρ.faceLen (H.ρ.face (m3bDart22 H D m)) = (hk22.faces.get m).length := by
  unfold m3bDart22
  rw [H.ρ.face_fdart, S2.faceLen_Dm hS]
  fin_cases m <;> rfl

theorem m3bDart22_vert {H : HK.HKData G} {D : G.Dart} (hS : S2.Conf H D) (m : Fin hk22.faces.length)
    (i : Fin (hk22.faces.get m).length) :
    H.ρ.fvert (m3bDart22 H D m) i = m3bPhi22 H D ((hk22.faces.get m).get i) := by
  fin_cases m <;> fin_cases i <;>
    exact (m3b_pos666 hS _ _ _).trans (congrArg (S2.W H D) (by decide))

theorem m3bPath22 (H : HK.HKData G) (d : G.Dart) (hS : S2.Conf H (m3bD H d)) (i : Fin hk22.path.length) :
    m3bPhi22 H (m3bD H d) (hk22.path.get i) = H.ρ.fvert (m3bS H d) i := by
  fin_cases i
  · show H.ρ.fvert (H.ρ.fdart (m3bD H d) 0).symm 3 = H.ρ.fvert (m3bS H d) 0
    rw [m3b_x, m3bS_fvert0]
  · show (H.ρ.spoke (m3bD H d) 0).snd = H.ρ.fvert (m3bS H d) 1
    rw [m3b_spoke0_snd, m3bS_fvert1]
  · show H.ρ.fvert (H.ρ.fdart (m3bD H d) 2).symm 4 = H.ρ.fvert (m3bS H d) 2
    rw [m3b_y H d (k := 2) hS.len3 hS.len6₂, m3bS_fvert2]

/-- **The closure of a Rule 8 sender**, a cluster of type 22 with `d.fst` the middle vertex of its path. -/
noncomputable def m3bClo22 (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (hS : S2.Conf H (m3bD H d))
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (m3bD H d))) (H.ρ.faceVerts f)) : Cluster H f where
  T := hk22
  mem := by simp [orientedTypes, typeList]
  d₀ := m3bS H d
  face_d₀ := (m3bS_face H d).trans hdf
  φ := m3bPhi22 H (m3bD H d)
  inj := by
    intro a b h
    exact m3bSig22_inj a b (S2.W_injective hS h)
  path_eq := m3bPath22 H d hS
  dart := m3bDart22 H (m3bD H d)
  dart_face_ne := by
    intro m
    unfold m3bDart22
    rw [H.ρ.face_fdart]
    exact m3b_Dm666_ne hdisj _
  dart_len := m3bDart22_len hS
  dart_vert := m3bDart22_vert hS

/-! ### The data of `m3b_exists_piF` for type 22 (`ms = 2`, `ma = 1`, `mb = 0`, `a0 = 1`, `b0 = 3`) -/

theorem m3b22_sa : (⟨2, by decide⟩ : Fin hk22.faces.length) ≠ ⟨1, by decide⟩ := by decide
theorem m3b22_sb : (⟨2, by decide⟩ : Fin hk22.faces.length) ≠ ⟨0, by decide⟩ := by decide
theorem m3b22_ab : (⟨1, by decide⟩ : Fin hk22.faces.length) ≠ ⟨0, by decide⟩ := by decide
theorem m3b22_ls : (hk22.faces.get ⟨2, by decide⟩).length = 3 ∨ (hk22.faces.get ⟨2, by decide⟩).length = 5 := by
  decide
theorem m3b22_la : (hk22.faces.get ⟨1, by decide⟩).length = 6 := by decide
theorem m3b22_lb : (hk22.faces.get ⟨0, by decide⟩).length = 6 := by decide
theorem m3b22_bs : (⟨3, by decide⟩ : Fin hk22.n) ∈ hk22.faces.get ⟨2, by decide⟩ := by decide
theorem m3b22_ba : (⟨3, by decide⟩ : Fin hk22.n) ∈ hk22.faces.get ⟨1, by decide⟩ := by decide
theorem m3b22_bb : (⟨3, by decide⟩ : Fin hk22.n) ∈ hk22.faces.get ⟨0, by decide⟩ := by decide
theorem m3b22_aa : (⟨1, by decide⟩ : Fin hk22.n) ∈ hk22.faces.get ⟨1, by decide⟩ := by decide
theorem m3b22_ab' : (⟨1, by decide⟩ : Fin hk22.n) ∈ hk22.faces.get ⟨0, by decide⟩ := by decide
theorem m3b22_ne : (⟨1, by decide⟩ : Fin hk22.n) ≠ ⟨3, by decide⟩ := by decide
theorem m3b22_P : (⟨1, by decide⟩ : Fin hk22.n) ∈ hk22.path := by decide
theorem m3b22_card : (hk22.faces.get ⟨2, by decide⟩).length = 5 → 6 ≤ hk22.faces.length := by decide

/-- **M-3 (b) for a Rule 8 link.** If the sender of the link into `f` at `u = d.fst` is a `3`-face with three
`6`-neighbours, vertex-disjoint from `f`, then `u` is a path vertex of a cluster of `Π_f`. -/
theorem m3b_link22 (H : HK.HKData G) (d : G.Dart) {f : H.ρ.Face} (hdf : H.ρ.face d = f)
    (h4 : 4 ≤ H.ρ.faceLen f) (hS : S2.Conf H (m3bD H d))
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face (m3bD H d))) (H.ρ.faceVerts f)) :
    ∃ c ∈ PiF H f, d.fst ∈ c.pathVerts := by
  have hface : H.ρ.face ((m3bClo22 H d hdf hS hdisj).dart (⟨2, by decide⟩ : Fin hk22.faces.length)) = H.ρ.face (m3bD H d) :=
    H.ρ.face_fdart (m3bD H d) 1
  have hdisj' : Disjoint (H.ρ.faceVerts (H.ρ.face ((m3bClo22 H d hdf hS hdisj).dart (⟨2, by decide⟩ : Fin hk22.faces.length))))
      (H.ρ.faceVerts f) := by
    rw [hface]
    exact hdisj
  obtain ⟨c, hc, hu⟩ := m3b_exists_piF (m3bClo22 H d hdf hS hdisj) h4
    (ms := (⟨2, by decide⟩ : Fin hk22.faces.length)) (ma := (⟨1, by decide⟩ : Fin hk22.faces.length))
    (mb := (⟨0, by decide⟩ : Fin hk22.faces.length))
    (a0 := (⟨1, by decide⟩ : Fin hk22.n)) (b0 := (⟨3, by decide⟩ : Fin hk22.n))
    m3b22_sa m3b22_sb m3b22_ab m3b22_ls m3b22_la m3b22_lb hdisj' m3b22_bs m3b22_ba m3b22_bb m3b22_aa
    m3b22_ab' m3b22_ne m3b22_P m3b22_card
  have hφ : (m3bClo22 H d hdf hS hdisj).φ (⟨1, by decide⟩ : Fin hk22.n) = d.fst := m3b_spoke0_snd H d
  refine ⟨c, hc, ?_⟩
  rw [← hφ]
  exact hu

#print axioms m3b_link22

end Erdos64.Planar.HK.S3.Tree
