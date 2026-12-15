/-
Erdős Problem 64 for cubic planar graphs: the boundary of the three faces at a vertex (fact F2.4 of
the blueprint, [HK] 2.2 (2) without the arithmetic).
-/
module

public import Erdos64.Planar.HK.S2.Base

/-!
# The boundary of the three faces at a vertex

Let `d` be a dart with tail `v`, and let `p = face d`, `q = face (rot d)`, `r = face (rot (rot d))`
be the three faces at `v`. Write `b = d.snd`, `c = (rot d).snd`, `a = (rot (rot d)).snd` for the
three neighbours of `v`. If `p` and `q` are normal, the vertices of the three faces other than `v`
form a cycle of length `|p| + |q| + |r| - 6` (`HK.HKData.exists_isCyc_three_faces`).

The cycle is read off the faces: from `b` along `p` to `a`, from `a` along `r` to `c`, and from `c`
along `q` back to `b`. The proof uses the walking coordinates `RotationSystem.fvert`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset

/-- A list of the form `(l₁ ++ l₂)` is a chain if both parts are chains and they join. -/
theorem isPath_iff_isChain {α : Type*} (r : α → α → Prop) : ∀ l : List α,
    Erdos64.IsPath r l ↔ List.IsChain r l
  | [] => ⟨fun _ => List.isChain_nil, fun _ => trivial⟩
  | [a] => ⟨fun _ => List.isChain_singleton a, fun _ => trivial⟩
  | a :: b :: l => by
    rw [Erdos64.Planar.CycleList.isPath_cons_cons, List.isChain_cons_cons,
      isPath_iff_isChain r (b :: l)]

/-- A list of at least three distinct entries whose chain closes up at its head is a cycle. -/
theorem isCyc_of_isChain {α : Type*} {r : α → α → Prop} {L : List α} {x : α}
    (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hx : L.head? = some x)
    (hc : List.IsChain r (L ++ [x])) : Erdos64.IsCyc r L := by
  refine ⟨h3, hnd, (isPath_iff_isChain r L).2 (List.isChain_append.1 hc).1, ?_⟩
  intro a b ha hb
  have hax : a = x := Option.some.inj (ha.symm.trans hx)
  subst hax
  exact (List.isChain_append.1 hc).2.2 b hb a (by simp)

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : RotationSystem G)

/-- Walking back along a face: if the face permutation of the dart `x` is `d₀`, then the last
vertex `ρ.fvert d₀ (|f| - 1)` of the face of `d₀` is the tail of `x`. -/
theorem fvert_faceLen_sub_one [Fintype V] [DecidableRel G.Adj] (d₀ x : G.Dart)
    (hx : ρ.facePerm x = d₀) : ρ.fvert d₀ (ρ.faceLen (ρ.face d₀) - 1) = x.fst := by
  have hface : ρ.face x = ρ.face d₀ := by rw [← hx, face_facePerm]
  obtain ⟨j, hj, hjx⟩ := ρ.exists_fdart_eq d₀ hface
  have hsucc : ρ.fdart d₀ (j + 1) = ρ.fdart d₀ 0 := by
    rw [fdart_succ, hjx, hx, fdart_zero]
  have hL := ρ.faceLen_pos d₀
  have hjL : j + 1 = ρ.faceLen (ρ.face d₀) := by
    by_contra hne
    have hlt : j + 1 < ρ.faceLen (ρ.face d₀) := by omega
    have := ρ.fdart_injOn d₀ hlt hL hsucc
    omega
  have hidx : ρ.faceLen (ρ.face d₀) - 1 = j := by omega
  rw [hidx, fvert, hjx]

/-- The vertices `ρ.fvert d₀ j` for `s ≤ j < s + n` are the entries of the mapped range. -/
theorem mem_map_fvert_range' (d₀ : G.Dart) {s n : ℕ} {x : V} :
    x ∈ (List.range' s n).map (ρ.fvert d₀) ↔ ∃ j, s ≤ j ∧ j < s + n ∧ ρ.fvert d₀ j = x := by
  simp only [List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩
    exact ⟨j, h1, h2, h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, ⟨h1, h2⟩, h3⟩

/-- The entries `ρ.fvert d₀ j` with `s ≤ j < s + n` are distinct, if the face of `d₀` visits each
vertex at most once and `s + n` is at most its length. -/
theorem nodup_map_fvert_range' [Fintype V] [DecidableRel G.Adj] (d₀ : G.Dart)
    (htd : ρ.TailsDistinct (ρ.face d₀)) {s n : ℕ} (hsn : s + n ≤ ρ.faceLen (ρ.face d₀)) :
    ((List.range' s n).map (ρ.fvert d₀)).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range' 1)
  intro i hi j hj hij
  rw [List.mem_range'_1] at hi hj
  exact ρ.fvert_injOn d₀ htd (by omega) (by omega) hij

/-- The chain of the entries `ρ.fvert d₀ j`, `s ≤ j < s + n`. -/
theorem isChain_map_fvert_range' (d₀ : G.Dart) (s n : ℕ) :
    List.IsChain G.Adj ((List.range' s n).map (ρ.fvert d₀)) :=
  (isPath_iff_isChain G.Adj _).1
    (isPath_map_range' G.Adj (ρ.fvert d₀) (ρ.adj_fvert_succ d₀) s n)

/-- The first entry of a nonempty arc. -/
theorem head?_map_range' {W : Type*} (g : ℕ → W) {s n : ℕ} (hn : 0 < n) :
    ((List.range' s n).map g).head? = some (g s) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range'_succ, List.map_cons, List.head?_cons]

/-- The last entry of a nonempty arc. -/
theorem getLast?_map_range' {W : Type*} (g : ℕ → W) {s n : ℕ} (hn : 0 < n) :
    ((List.range' s n).map g).getLast? = some (g (s + n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : s + (m + 1) - 1 = s + 1 * m := by omega
  rw [h, List.range'_concat, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat]

/-- The vertex `ρ.fvert d₀ j` lies on the face of `d₀`. -/
theorem fvert_mem_faceVerts [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (d₀ : G.Dart)
    (j : ℕ) : ρ.fvert d₀ j ∈ ρ.faceVerts (ρ.face d₀) := by
  have h := ρ.fst_mem_faceVerts (ρ.fdart d₀ j)
  rw [face_fdart] at h
  exact h

end RotationSystem

namespace HK.HKData

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (H : HKData G)

/-- [HK] 2.2 (2) without the arithmetic, in cycle form (fact F2.4): let `p`, `q`, `r` be the three
faces at the vertex `d.fst` (`p = face d`, `q = face (rot d)`, `r = face (rot (rot d))`). If `p` and
`q` are normal, the vertices of `p`, `q`, `r` other than `d.fst` are the vertices of a cycle of
length `|p| + |q| + |r| - 6`. (Two normal faces suffice: each of the three pairs of faces then has a
normal member, which is what the pair lemma needs.) -/
theorem exists_isCyc_three_faces (d : G.Dart) (hp : H.Normal (H.ρ.face d))
    (hq : H.Normal (H.ρ.face (H.ρ.rot d))) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + 6 = H.ρ.faceLen (H.ρ.face d) + H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) +
        H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ∧
      ∀ x, x ∈ l ↔ x ≠ d.fst ∧ (x ∈ H.ρ.faceVerts (H.ρ.face d) ∨
        x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.rot d)) ∨
        x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.rot (H.ρ.rot d)))) := by
  have htd := H.faceCycle
  -- the lengths of the three faces
  obtain ⟨p', hp'⟩ : ∃ p', H.ρ.faceLen (H.ρ.face d) = p' + 3 :=
    ⟨H.ρ.faceLen (H.ρ.face d) - 3, by have := H.three_le_faceLen (H.ρ.face d); omega⟩
  obtain ⟨q', hq'⟩ : ∃ q', H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) = q' + 3 :=
    ⟨H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) - 3, by
      have := H.three_le_faceLen (H.ρ.face (H.ρ.rot d)); omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = r' + 3 :=
    ⟨H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) - 3, by
      have := H.three_le_faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))); omega⟩
  -- the three neighbours of `d.fst`: `b` on `p`, `c` on `q`, `a` on `r`
  obtain ⟨a, ha⟩ : ∃ a : V, a = (H.ρ.rot (H.ρ.rot d)).snd := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : V, b = d.snd := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : V, c = (H.ρ.rot d).snd := ⟨_, rfl⟩
  have hfst_f : (H.ρ.rot d).fst = d.fst := H.ρ.fst_rot d
  have hfst_e : (H.ρ.rot (H.ρ.rot d)).fst = d.fst := by rw [H.ρ.fst_rot, H.ρ.fst_rot]
  -- the walking coordinates of the three faces
  have hb1 : H.ρ.fvert d 1 = b := by rw [hb]; exact (H.ρ.snd_fdart d 0).symm
  have hc1 : H.ρ.fvert (H.ρ.rot d) 1 = c := by
    rw [hc]; exact (H.ρ.snd_fdart (H.ρ.rot d) 0).symm
  have ha1 : H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) 1 = a := by
    rw [ha]; exact (H.ρ.snd_fdart (H.ρ.rot (H.ρ.rot d)) 0).symm
  have hap : H.ρ.fvert d (p' + 2) = a := by
    have h := H.ρ.fvert_faceLen_sub_one d (H.ρ.rot (H.ρ.rot d)).symm
      (by rw [H.ρ.facePerm_apply, Dart.symm_symm, H.ρ.rot_rot_rot H.cubic])
    rw [show p' + 2 = H.ρ.faceLen (H.ρ.face d) - 1 by omega, ha]
    exact h
  have hcf : H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) (r' + 2) = c := by
    have h := H.ρ.fvert_faceLen_sub_one (H.ρ.rot (H.ρ.rot d)) (H.ρ.rot d).symm
      (by rw [H.ρ.facePerm_apply, Dart.symm_symm])
    rw [show r' + 2 = H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) - 1 by omega, hc]
    exact h
  have hbq : H.ρ.fvert (H.ρ.rot d) (q' + 2) = b := by
    have h := H.ρ.fvert_faceLen_sub_one (H.ρ.rot d) d.symm (H.ρ.facePerm_symm_apply d)
    rw [show q' + 2 = H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) - 1 by omega, hb]
    exact h
  -- the three arcs of the cycle: `Ap` from `b` to `a` along `p`, `Ar` from `a` to `c` along `r`,
  -- `Aq` from `c` to `b` along `q`; `Aq'` is `Aq` followed by `b`
  obtain ⟨Ap, hAp⟩ : ∃ l : List V, l = (List.range' 1 (p' + 2)).map (H.ρ.fvert d) := ⟨_, rfl⟩
  obtain ⟨Ar, hAr⟩ : ∃ l : List V,
      l = (List.range' 2 (r' + 1)).map (H.ρ.fvert (H.ρ.rot (H.ρ.rot d))) := ⟨_, rfl⟩
  obtain ⟨Aq, hAq⟩ : ∃ l : List V, l = (List.range' 2 q').map (H.ρ.fvert (H.ρ.rot d)) :=
    ⟨_, rfl⟩
  obtain ⟨Aq', hAq'⟩ : ∃ l : List V,
      l = (List.range' 2 (q' + 1)).map (H.ρ.fvert (H.ρ.rot d)) := ⟨_, rfl⟩
  have hAqb : Aq ++ [b] = Aq' := by
    have hidx : (2 : ℕ) + 1 * q' = q' + 2 := by omega
    rw [hAq, hAq', List.range'_concat, List.map_append, List.map_cons, List.map_nil, hidx, hbq]
  have hLa : Ap.length = p' + 2 := by rw [hAp]; simp
  have hLr : Ar.length = r' + 1 := by rw [hAr]; simp
  have hLq : Aq.length = q' := by rw [hAq]; simp
  -- membership in the arcs
  have hmAp : ∀ x, x ∈ Ap ↔ ∃ j, 1 ≤ j ∧ j ≤ p' + 2 ∧ H.ρ.fvert d j = x := by
    intro x
    rw [hAp, H.ρ.mem_map_fvert_range' d]
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      exact ⟨j, h1, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      exact ⟨j, h1, by omega, h3⟩
  have hmAr : ∀ x, x ∈ Ar ↔ ∃ k, 2 ≤ k ∧ k ≤ r' + 2 ∧
      H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) k = x := by
    intro x
    rw [hAr, H.ρ.mem_map_fvert_range' _]
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      exact ⟨j, h1, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      exact ⟨j, h1, by omega, h3⟩
  have hmAq : ∀ x, x ∈ Aq ↔ ∃ k, 2 ≤ k ∧ k ≤ q' + 1 ∧ H.ρ.fvert (H.ρ.rot d) k = x := by
    intro x
    rw [hAq, H.ρ.mem_map_fvert_range' _]
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      exact ⟨j, h1, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      exact ⟨j, h1, by omega, h3⟩
  -- injectivity of the walking coordinates
  have injd : ∀ i j, i < H.ρ.faceLen (H.ρ.face d) → j < H.ρ.faceLen (H.ρ.face d) →
      H.ρ.fvert d i = H.ρ.fvert d j → i = j :=
    fun i j hi hj h => H.ρ.fvert_injOn d (htd _) hi hj h
  have inje : ∀ i j, i < H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) →
      j < H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) →
      H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) i = H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) j → i = j :=
    fun i j hi hj h => H.ρ.fvert_injOn _ (htd _) hi hj h
  have injf : ∀ i j, i < H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) →
      j < H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) →
      H.ρ.fvert (H.ρ.rot d) i = H.ρ.fvert (H.ρ.rot d) j → i = j :=
    fun i j hi hj h => H.ρ.fvert_injOn _ (htd _) hi hj h
  -- the arcs are without repetitions
  have hNdAp : Ap.Nodup := by
    rw [hAp]; exact H.ρ.nodup_map_fvert_range' d (htd _) (by omega)
  have hNdAr : Ar.Nodup := by
    rw [hAr]; exact H.ρ.nodup_map_fvert_range' _ (htd _) (by omega)
  have hNdAq : Aq.Nodup := by
    rw [hAq]; exact H.ρ.nodup_map_fvert_range' _ (htd _) (by omega)
  -- the arcs are pairwise disjoint: each common vertex lies on a common edge of the two faces
  have D1 : ∀ x, x ∈ Ap → x ∈ Ar → False := by
    intro x hx1 hx2
    obtain ⟨j, hj1, hj2, rfl⟩ := (hmAp _).1 hx1
    obtain ⟨k, hk1, hk2, hk⟩ := (hmAr _).1 hx2
    have hed : (H.ρ.rot (H.ρ.rot d)).edge ∈ H.ρ.faceEdges (H.ρ.face d) := by
      have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.rot (H.ρ.rot d))
      rwa [H.ρ.face_rot_rot_symm H.cubic d] at h
    have hee : (H.ρ.rot (H.ρ.rot d)).edge ∈
        H.ρ.faceEdges (H.ρ.face (H.ρ.rot (H.ρ.rot d))) :=
      H.ρ.edge_mem_faceEdges _
    have hne : H.ρ.face d ≠ H.ρ.face (H.ρ.rot (H.ρ.rot d)) :=
      (H.ρ.face_rot_rot_ne H.cubic d (htd _)).symm
    have hxE := H.common_vertex_mem_edge hne (Or.inl hp) hed hee
      (H.ρ.fvert_mem_faceVerts d j) (by rw [← hk]; exact H.ρ.fvert_mem_faceVerts _ k)
    rcases (RotationSystem.mem_edge_iff _ _).1 hxE with h | h
    · have h' : H.ρ.fvert d j = H.ρ.fvert d 0 := h.trans hfst_e
      have := injd j 0 (by omega) (by omega) h'
      omega
    · have h' : H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) k = H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) 1 :=
        hk.trans (h.trans (ha.symm.trans ha1.symm))
      have := inje k 1 (by omega) (by omega) h'
      omega
  have D2 : ∀ x, x ∈ Ap → x ∈ Aq → False := by
    intro x hx1 hx2
    obtain ⟨j, hj1, hj2, rfl⟩ := (hmAp _).1 hx1
    obtain ⟨k, hk1, hk2, hk⟩ := (hmAq _).1 hx2
    have hdd : d.edge ∈ H.ρ.faceEdges (H.ρ.face d) := H.ρ.edge_mem_faceEdges d
    have hdf : d.edge ∈ H.ρ.faceEdges (H.ρ.face (H.ρ.rot d)) := by
      rw [H.ρ.face_rot]
      exact H.ρ.edge_mem_faceEdges_symm d
    have hne : H.ρ.face d ≠ H.ρ.face (H.ρ.rot d) := (H.ρ.face_rot_ne H.cubic d (htd _)).symm
    have hxE := H.common_vertex_mem_edge hne (Or.inl hp) hdd hdf
      (H.ρ.fvert_mem_faceVerts d j) (by rw [← hk]; exact H.ρ.fvert_mem_faceVerts _ k)
    rcases (RotationSystem.mem_edge_iff _ _).1 hxE with h | h
    · have := injd j 0 (by omega) (by omega) h
      omega
    · have h' : H.ρ.fvert (H.ρ.rot d) k = H.ρ.fvert (H.ρ.rot d) (q' + 2) :=
        hk.trans (h.trans (hb.symm.trans hbq.symm))
      have := injf k (q' + 2) (by omega) (by omega) h'
      omega
  have D3 : ∀ x, x ∈ Ar → x ∈ Aq → False := by
    intro x hx1 hx2
    obtain ⟨k, hk1, hk2, rfl⟩ := (hmAr _).1 hx1
    obtain ⟨j, hj1, hj2, hj⟩ := (hmAq _).1 hx2
    have hdf : (H.ρ.rot d).edge ∈ H.ρ.faceEdges (H.ρ.face (H.ρ.rot d)) :=
      H.ρ.edge_mem_faceEdges _
    have hde : (H.ρ.rot d).edge ∈ H.ρ.faceEdges (H.ρ.face (H.ρ.rot (H.ρ.rot d))) := by
      rw [H.ρ.face_rot (H.ρ.rot d)]
      exact H.ρ.edge_mem_faceEdges_symm _
    have hne : H.ρ.face (H.ρ.rot d) ≠ H.ρ.face (H.ρ.rot (H.ρ.rot d)) :=
      (H.ρ.face_rot_rot_ne_face_rot H.cubic d (htd _)).symm
    have hxE := H.common_vertex_mem_edge hne (Or.inl hq) hdf hde
      (by rw [← hj]; exact H.ρ.fvert_mem_faceVerts _ j) (H.ρ.fvert_mem_faceVerts _ k)
    rcases (RotationSystem.mem_edge_iff _ _).1 hxE with h | h
    · have h' : H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) k = H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) 0 :=
        h.trans (hfst_f.trans hfst_e.symm)
      have := inje k 0 (by omega) (by omega) h'
      omega
    · have h' : H.ρ.fvert (H.ρ.rot d) j = H.ρ.fvert (H.ρ.rot d) 1 :=
        hj.trans (h.trans (hc.symm.trans hc1.symm))
      have := injf j 1 (by omega) (by omega) h'
      omega
  -- the cycle `Ap ++ Ar ++ Aq`: no repetitions
  have hNd : (Ap ++ Ar ++ Aq).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hNdAp, hNdAr, fun x hx y hy hxy =>
      D1 x hx (by rw [hxy]; exact hy)⟩, hNdAq, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_append.1 hx with hx | hx
    · exact D2 x hx (by rw [hxy]; exact hy)
    · exact D3 x hx (by rw [hxy]; exact hy)
  -- the chains and their junctions
  have hchAp : List.IsChain G.Adj Ap := by
    rw [hAp]; exact H.ρ.isChain_map_fvert_range' d 1 (p' + 2)
  have hchAr : List.IsChain G.Adj Ar := by
    rw [hAr]; exact H.ρ.isChain_map_fvert_range' _ 2 (r' + 1)
  have hchAq' : List.IsChain G.Adj Aq' := by
    rw [hAq']; exact H.ρ.isChain_map_fvert_range' _ 2 (q' + 1)
  have hApH : Ap.head? = some b := by
    rw [hAp, RotationSystem.head?_map_range' (H.ρ.fvert d) (s := 1) (n := p' + 2) (by omega),
      hb1]
  have hApL : Ap.getLast? = some a := by
    rw [hAp, RotationSystem.getLast?_map_range' (H.ρ.fvert d) (s := 1) (n := p' + 2) (by omega),
      show 1 + (p' + 2) - 1 = p' + 2 by omega, hap]
  have hArH : Ar.head? = some (H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) 2) := by
    rw [hAr, RotationSystem.head?_map_range' _ (s := 2) (n := r' + 1) (by omega)]
  have hArL : Ar.getLast? = some c := by
    rw [hAr, RotationSystem.getLast?_map_range' _ (s := 2) (n := r' + 1) (by omega),
      show 2 + (r' + 1) - 1 = r' + 2 by omega, hcf]
  have hAq'H : Aq'.head? = some (H.ρ.fvert (H.ρ.rot d) 2) := by
    rw [hAq', RotationSystem.head?_map_range' _ (s := 2) (n := q' + 1) (by omega)]
  have hJ1 : ∀ x ∈ Ap.getLast?, ∀ y ∈ Ar.head?, G.Adj x y := by
    intro x hx y hy
    rw [Option.mem_def, hApL] at hx
    rw [Option.mem_def, hArH] at hy
    have hx' : a = x := Option.some.inj hx
    have hy' : H.ρ.fvert (H.ρ.rot (H.ρ.rot d)) 2 = y := Option.some.inj hy
    rw [← hx', ← hy', ← ha1]
    exact H.ρ.adj_fvert_succ _ 1
  have hJ2 : ∀ x ∈ (Ap ++ Ar).getLast?, ∀ y ∈ Aq'.head?, G.Adj x y := by
    intro x hx y hy
    rw [Option.mem_def, List.getLast?_append, hArL, Option.some_or] at hx
    rw [Option.mem_def, hAq'H] at hy
    have hx' : c = x := Option.some.inj hx
    have hy' : H.ρ.fvert (H.ρ.rot d) 2 = y := Option.some.inj hy
    rw [← hx', ← hy', ← hc1]
    exact H.ρ.adj_fvert_succ _ 1
  have hchain : List.IsChain G.Adj ((Ap ++ Ar ++ Aq) ++ [b]) := by
    rw [List.append_assoc, hAqb]
    exact List.isChain_append.2 ⟨List.isChain_append.2 ⟨hchAp, hchAr, hJ1⟩, hchAq', hJ2⟩
  have hhead : (Ap ++ Ar ++ Aq).head? = some b := by
    simp [List.head?_append, hApH]
  have h3 : 3 ≤ (Ap ++ Ar ++ Aq).length := by
    simp only [List.length_append, hLa, hLr, hLq]
    omega
  refine ⟨Ap ++ Ar ++ Aq, isCyc_of_isChain h3 hNd hhead hchain, ?_, ?_⟩
  · simp only [List.length_append, hLa, hLr, hLq]
    omega
  · intro x
    constructor
    · intro hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨j, hj1, hj2, rfl⟩ := (hmAp _).1 hx
          refine ⟨fun h => ?_, Or.inl (H.ρ.fvert_mem_faceVerts d j)⟩
          have := injd j 0 (by omega) (by omega) h
          omega
        · obtain ⟨k, hk1, hk2, rfl⟩ := (hmAr _).1 hx
          refine ⟨fun h => ?_, Or.inr (Or.inr (H.ρ.fvert_mem_faceVerts _ k))⟩
          have := inje k 0 (by omega) (by omega) (h.trans hfst_e.symm)
          omega
      · obtain ⟨j, hj1, hj2, rfl⟩ := (hmAq _).1 hx
        refine ⟨fun h => ?_, Or.inr (Or.inl (H.ρ.fvert_mem_faceVerts _ j))⟩
        have := injf j 0 (by omega) (by omega) (h.trans hfst_f.symm)
        omega
    · rintro ⟨hne, hV | hV | hV⟩
      · obtain ⟨j, hjlt, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists d x).1 hV
        have hj0 : j ≠ 0 := fun h => hne (by subst h; rfl)
        exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
          ((hmAp _).2 ⟨j, by omega, by omega, rfl⟩))))
      · obtain ⟨j, hjlt, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists (H.ρ.rot d) x).1 hV
        have hjcase : j = 0 ∨ j = 1 ∨ j = q' + 2 ∨ (2 ≤ j ∧ j ≤ q' + 1) := by omega
        rcases hjcase with h0 | h1 | h2 | h3'
        · exfalso
          apply hne
          subst h0
          exact hfst_f
        · subst h1
          exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
            ((hmAr _).2 ⟨r' + 2, by omega, le_refl _, hcf.trans hc1.symm⟩))))
        · subst h2
          exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
            ((hmAp _).2 ⟨1, le_refl _, by omega, hb1.trans hbq.symm⟩))))
        · exact List.mem_append.2 (Or.inr ((hmAq _).2 ⟨j, h3'.1, h3'.2, rfl⟩))
      · obtain ⟨j, hjlt, rfl⟩ :=
          (H.ρ.mem_faceVerts_iff_exists (H.ρ.rot (H.ρ.rot d)) x).1 hV
        have hjcase : j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j ≤ r' + 2) := by omega
        rcases hjcase with h0 | h1 | h3'
        · exfalso
          apply hne
          subst h0
          exact hfst_e
        · subst h1
          exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
            ((hmAp _).2 ⟨p' + 2, by omega, le_refl _, hap.trans ha1.symm⟩))))
        · exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
            ((hmAr _).2 ⟨j, h3'.1, h3'.2, rfl⟩))))

end HK.HKData

end Erdos64.Planar
