/-
Erdős Problem 64 for cubic planar graphs: the chain position of a 3- or 5-face of a cluster next to `f` (agent M2).
-/
module

public import Erdos64.Planar.HK.S3.LgiPathSep
public import Erdos64.Planar.HK.S2.Base

/-!
# The M-2 core: chain position

`m2_core`: let `c` be a cluster of a face `f` with `|f| ≥ 4`, and let `d` be a dart of `f` such that the face `g`
across `d` has length `3` or `5` and lies in the face set `F(c)`. Then `d = fdart c.d₀ i` with `i + 1 < |P(c)|`: the
edge of `d` is the path edge `p_i p_{i+1}` of `c`. No `Π_f` and no direct amount are used, so the lemma also serves
the 3-faces of M-3 (a).

Proof. `g` is the face of `c.dart m` for an internal face `F_m` of the type, of length `3` or `5`. The two ends of `d`
are the images of two distinct vertices `a`, `b` of `F_m`. One finite check over the 72 oriented types (`m2Check`,
`decide +kernel`) gives one of three cases:
* an end `w` is off the path and lies on a face of the type with a path vertex: `lgi_edge_transfer` (Lemma 1.3)
  puts `φ w` on the path, against the injectivity of `φ`;
* `a`, `b` are path vertices at consecutive positions: the positions on `f` give `d = fdart c.d₀ i` (the other
  order gives `|f| ≤ 2`);
* an end `w` lies on three faces of the type: with `f` its image lies on four faces of `G`, against
  `eq_of_faces_at_vertex` (three faces at a vertex).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The type check -/

/-- `a` and `b` are path vertices at consecutive positions (in either order). -/
def m2PathAdj (T : ClusterType) (a b : Fin T.n) : Bool :=
  (List.finRange T.path.length).any fun j => (List.finRange T.path.length).any fun j' =>
    decide (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) && decide (T.path.get j = a) &&
      decide (T.path.get j' = b)

/-- `w` is off the path and lies on a face of the type that contains a path vertex. -/
def m2OffRow (T : ClusterType) (w : Fin T.n) : Bool :=
  decide (w ∉ T.path) && T.faces.any fun F => decide (w ∈ F) && T.path.any fun p => decide (p ∈ F)

/-- `w` lies on three distinct faces of the type. -/
def m2Inner (T : ClusterType) (w : Fin T.n) : Bool :=
  (List.finRange T.faces.length).any fun m1 => (List.finRange T.faces.length).any fun m2 =>
    (List.finRange T.faces.length).any fun m3 =>
      decide (m1 ≠ m2 ∧ m1 ≠ m3 ∧ m2 ≠ m3) && decide (w ∈ T.faces.get m1) &&
        decide (w ∈ T.faces.get m2) && decide (w ∈ T.faces.get m3)

/-- **The type check of M-2.** For every face of length `3` or `5` and every two distinct vertices `a`, `b` of it:
`a` or `b` is off the path on a face with a path vertex, or `a`, `b` are consecutive path vertices, or `a` or `b`
lies on three faces. -/
def m2Check (T : ClusterType) : Bool :=
  T.faces.all fun F => (decide (F.length ≠ 3) && decide (F.length ≠ 5)) ||
    F.all fun a => m2OffRow T a || F.all fun b =>
      decide (a = b) || (m2OffRow T b || (m2PathAdj T a b || (m2Inner T a || m2Inner T b)))

theorem m2Check_all : ∀ X ∈ orientedTypes, m2Check X = true := by decide +kernel

theorem m2PathAdj_spec {T : ClusterType} {a b : Fin T.n} (h : m2PathAdj T a b = true) :
    ∃ j j' : Fin T.path.length, (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) ∧ T.path.get j = a ∧
      T.path.get j' = b := by
  simp only [m2PathAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, -, j', -, ⟨hjj, hja⟩, hjb⟩ := h
  exact ⟨j, j', hjj, hja, hjb⟩

theorem m2OffRow_spec {T : ClusterType} {w : Fin T.n} (h : m2OffRow T w = true) :
    w ∉ T.path ∧ ∃ m : Fin T.faces.length, w ∈ T.faces.get m ∧ ∃ p ∈ T.path, p ∈ T.faces.get m := by
  simp only [m2OffRow, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, F, hF, hwF, p, hp, hpF⟩ := h
  obtain ⟨m, rfl⟩ := List.mem_iff_get.1 hF
  exact ⟨hw, m, hwF, p, hp, hpF⟩

theorem m2Inner_spec {T : ClusterType} {w : Fin T.n} (h : m2Inner T w = true) :
    ∃ m1 m2 m3 : Fin T.faces.length, m1 ≠ m2 ∧ m1 ≠ m3 ∧ m2 ≠ m3 ∧ w ∈ T.faces.get m1 ∧
      w ∈ T.faces.get m2 ∧ w ∈ T.faces.get m3 := by
  simp only [m2Inner, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m1, -, m2, -, m3, -, ⟨⟨⟨h12, h13, h23⟩, h1⟩, h2⟩, h3⟩ := h
  exact ⟨m1, m2, m3, h12, h13, h23, h1, h2, h3⟩

theorem m2Check_spec {T : ClusterType} (h : m2Check T = true) (m : Fin T.faces.length)
    (h35 : (T.faces.get m).length = 3 ∨ (T.faces.get m).length = 5) {a b : Fin T.n}
    (ha : a ∈ T.faces.get m) (hb : b ∈ T.faces.get m) (hab : a ≠ b) :
    m2OffRow T a = true ∨ m2OffRow T b = true ∨ m2PathAdj T a b = true ∨ m2Inner T a = true ∨
      m2Inner T b = true := by
  unfold m2Check at h
  rw [List.all_eq_true] at h
  have h1 := h (T.faces.get m) (List.mem_iff_get.2 ⟨m, rfl⟩)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  rcases h1 with ⟨h1a, h1b⟩ | h1
  · rcases h35 with h35 | h35
    · exact absurd h35 h1a
    · exact absurd h35 h1b
  · rcases h1 a ha with h2 | h2
    · exact Or.inl h2
    · rcases h2 b hb with h3 | h3 | h3 | h3 | h3
      · exact absurd h3 hab
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

/-! ### The three cases in `G` -/

/-- A vertex of the face of `c.dart m` is the image of a vertex of the internal face `m`. -/
theorem m2_preimage {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : Fin c.T.faces.length) {x : V}
    (hx : x ∈ H.ρ.faceVerts (H.ρ.face (c.dart m))) : ∃ a, a ∈ c.T.faces.get m ∧ c.φ a = x := by
  obtain ⟨j, hj, hjx⟩ := (H.ρ.mem_faceVerts_iff_exists (c.dart m) x).1 hx
  rw [c.dart_len m] at hj
  refine ⟨(c.T.faces.get m).get ⟨j, hj⟩, List.mem_iff_get.2 ⟨⟨j, hj⟩, rfl⟩, ?_⟩
  rw [← c.dart_vert m ⟨j, hj⟩]
  exact hjx

/-- (O1) A vertex off the path of the type, on a face of the type with a path vertex, is not mapped onto `f`. -/
theorem m2_offRow_absurd {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f)
    {w : Fin c.T.n} (hw : m2OffRow c.T w = true) (hwf : c.φ w ∈ H.ρ.faceVerts f) : False := by
  obtain ⟨hwP, m, hwm, p, hp, hpm⟩ := m2OffRow_spec hw
  have hrow : lgiPathFaceRow c.T = true := lgi_pathFaceRow_all c.T c.mem
  have hne : c.φ p ≠ c.φ w := by
    intro h
    apply hwP
    rw [← c.inj h]
    exact hp
  have hpP : c.φ p ∈ c.pathVerts := by
    show c.φ p ∈ c.T.path.map c.φ
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  have hwP' : c.φ w ∈ c.pathVerts :=
    lgi_edge_transfer c h4 hrow m ((c.mem_face_iff m p).1 hpm) ((c.mem_face_iff m w).1 hwm) hwf hne hpP
  have hwP'' : c.φ w ∈ c.T.path.map c.φ := hwP'
  obtain ⟨q, hq, hqw⟩ := List.mem_map.1 hwP''
  apply hwP
  rw [← c.inj hqw]
  exact hq

/-- (O3) A vertex of the type on three faces of the type is not mapped onto `f`: its image would lie on four
faces of `G`. -/
theorem m2_inner_absurd {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {w : Fin c.T.n}
    (hw : m2Inner c.T w = true) (hwf : c.φ w ∈ H.ρ.faceVerts f) : False := by
  obtain ⟨m1, m2, m3, h12, h13, h23, h1, h2, h3⟩ := m2Inner_spec hw
  have hinj := c.dart_face_injective
  have e := H.eq_of_faces_at_vertex hwf ((c.mem_face_iff m1 w).1 h1) (fun h => c.dart_face_ne m1 h.symm)
    ((c.mem_face_iff m2 w).1 h2) ((c.mem_face_iff m3 w).1 h3) (c.dart_face_ne m2)
    (fun h => h12 (hinj h).symm) (c.dart_face_ne m3) (fun h => h13 (hinj h).symm)
  exact h23 (hinj e)

/-! ### The core -/

/-- **The M-2 core** (chain position). Let `c` be a cluster of `f` (`|f| ≥ 4`) and `d` a dart of `f` such that the
face across `d` has length `3` or `5` and lies in `F(c)`. Then `d` is the dart of the path edge `p_i p_{i+1}` of `c`. -/
theorem m2_core {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h4 : 4 ≤ H.ρ.faceLen f) {d : G.Dart}
    (hdf : H.ρ.face d = f) (hg : H.ρ.face d.symm ∈ c.faceSet)
    (h35 : H.ρ.faceLen (H.ρ.face d.symm) = 3 ∨ H.ρ.faceLen (H.ρ.face d.symm) = 5) :
    ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i := by
  obtain ⟨m, hm⟩ := (c.mem_faceSet_iff _).1 hg
  have h35' : (c.T.faces.get m).length = 3 ∨ (c.T.faces.get m).length = 5 := by
    rw [← c.dart_len m, hm]
    exact h35
  have hlen := tdx_path_le c
  have hf : H.ρ.face c.d₀ = f := c.face_d₀
  have hL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [hf]
  -- the ends of `d` on the face across `d` and on `f`
  have hfst : d.fst ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) := by
    rw [hm]
    exact H.ρ.snd_mem_faceVerts d.symm
  have hsnd : d.snd ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) := by
    rw [hm]
    exact H.ρ.fst_mem_faceVerts d.symm
  have hfstf : d.fst ∈ H.ρ.faceVerts f := by
    rw [← hdf]
    exact H.ρ.fst_mem_faceVerts d
  have hsndf : d.snd ∈ H.ρ.faceVerts f := by
    rw [← hdf]
    exact H.ρ.snd_mem_faceVerts d
  obtain ⟨a, ha, hax⟩ := m2_preimage c m hfst
  obtain ⟨b, hb, hbx⟩ := m2_preimage c m hsnd
  have hab : a ≠ b := by
    rintro rfl
    exact d.adj.ne (hax.symm.trans hbx)
  have haf : c.φ a ∈ H.ρ.faceVerts f := by
    rw [hax]
    exact hfstf
  have hbf : c.φ b ∈ H.ρ.faceVerts f := by
    rw [hbx]
    exact hsndf
  rcases m2Check_spec (m2Check_all c.T c.mem) m h35' ha hb hab with hO | hO | hA | hI | hI
  · exact (m2_offRow_absurd c h4 hO haf).elim
  · exact (m2_offRow_absurd c h4 hO hbf).elim
  · obtain ⟨j, j', hjj, hja, hjb⟩ := m2PathAdj_spec hA
    have hjP := j.2
    have hj'P := j'.2
    have hjL : (j : ℕ) < H.ρ.faceLen (H.ρ.face c.d₀) := by omega
    have hj'L : (j' : ℕ) < H.ρ.faceLen (H.ρ.face c.d₀) := by omega
    obtain ⟨p, hp, hpd⟩ := H.ρ.exists_fdart_eq c.d₀ (show H.ρ.face d = H.ρ.face c.d₀ by rw [hf, hdf])
    have h1 : H.ρ.fvert c.d₀ p = d.fst := by
      show (H.ρ.fdart c.d₀ p).fst = d.fst
      rw [hpd]
    have e1 : H.ρ.fvert c.d₀ p = H.ρ.fvert c.d₀ (j : ℕ) := by
      rw [h1, ← hax, ← hja, c.path_eq j]
    have hpj : p = (j : ℕ) := H.ρ.fvert_injOn c.d₀ (H.faceCycle _) hp hjL e1
    subst hpj
    rcases hjj with hjj | hjj
    · exact ⟨(j : ℕ), by omega, hpd.symm⟩
    · exfalso
      have e2 : H.ρ.fvert c.d₀ ((j : ℕ) + 1) = H.ρ.fvert c.d₀ (j' : ℕ) := by
        rw [← H.ρ.snd_fdart c.d₀, hpd, ← hbx, ← hjb, c.path_eq j']
      rcases Nat.lt_or_ge ((j : ℕ) + 1) (H.ρ.faceLen (H.ρ.face c.d₀)) with hlt | hge
      · have := H.ρ.fvert_injOn c.d₀ (H.faceCycle _) hlt hj'L e2
        omega
      · have hjL1 : (j : ℕ) + 1 = H.ρ.faceLen (H.ρ.face c.d₀) := by omega
        rw [hjL1, H.ρ.fvert_faceLen c.d₀] at e2
        have h0 : 0 < H.ρ.faceLen (H.ρ.face c.d₀) := H.ρ.faceLen_pos c.d₀
        have := H.ρ.fvert_injOn c.d₀ (H.faceCycle _) h0 hj'L e2
        omega
  · exact (m2_inner_absurd c hI haf).elim
  · exact (m2_inner_absurd c hI hbf).elim

#print axioms m2Check_all
#print axioms m2_core

end Erdos64.Planar.HK.S3.Tree
