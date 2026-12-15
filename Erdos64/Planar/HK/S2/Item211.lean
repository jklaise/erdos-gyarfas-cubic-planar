/-
Erdős Problem 64 for cubic planar graphs: item 2.11 of Heckman–Krakovski §2 in the configuration
S669 (track H2b2), strong form. Blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, item 2.11.
-/
module

public import Erdos64.Planar.HK.S2.Setup669
public import Erdos64.Planar.HK.S2.BaseItems

/-!
# Item 2.11 in the configuration S669

Generic facts used here: the walk of a face (`fvert_fdart'`, `edge_at_pos`), the gluing of a face
arc with an `S`-path (`face_arc_cycle`), a table-checked freeness condition (`hfree_of_table`), and
the chord lemma H'10 (`chord_contra`, `chord_gen`), whose table of `24` paths is checked by
the kernel.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2.S669

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Generic facts about the walk of a face -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem fdart_fdart' (ρ : RotationSystem G) (e : G.Dart) (k j : ℕ) :
    ρ.fdart (ρ.fdart e k) j = ρ.fdart e (k + j) := by
  unfold RotationSystem.fdart
  rw [← Function.iterate_add_apply, Nat.add_comm j k]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem fvert_fdart' (ρ : RotationSystem G) (e : G.Dart) (k j : ℕ) :
    ρ.fvert (ρ.fdart e k) j = ρ.fvert e (k + j) := by
  unfold RotationSystem.fvert
  rw [fdart_fdart']

/-- The two edges of a face at its `k`-th vertex: the edge to the next vertex and the edge from the
previous one (indices mod the length of the face). -/
theorem edge_at_pos (H : HK.HKData G) (d : G.Dart) {k : ℕ}
    (hk : k < H.ρ.faceLen (H.ρ.face d)) {e : Sym2 V} (he : e ∈ H.ρ.faceEdges (H.ρ.face d))
    (hx : H.ρ.fvert d k ∈ e) :
    e = s(H.ρ.fvert d k, H.ρ.fvert d (k + 1)) ∨
      e = s(H.ρ.fvert d (k + (H.ρ.faceLen (H.ρ.face d) - 1)), H.ρ.fvert d k) := by
  obtain ⟨j, hj, hje⟩ := (H.ρ.mem_faceEdges_iff_exists d e).1 he
  have hm : 0 < H.ρ.faceLen (H.ρ.face d) := H.ρ.faceLen_pos d
  have hinj : ∀ {i i' : ℕ}, i < H.ρ.faceLen (H.ρ.face d) → i' < H.ρ.faceLen (H.ρ.face d) →
      H.ρ.fvert d i = H.ρ.fvert d i' → i = i' :=
    fun hi hi' h => H.ρ.fvert_injOn d (H.faceCycle _) hi hi' h
  have he' : e = s(H.ρ.fvert d j, H.ρ.fvert d (j + 1)) := by
    rw [← hje, H.ρ.edge_fdart]
  rw [he'] at hx ⊢
  rcases Sym2.mem_iff.1 hx with h | h
  · have hkj : k = j := hinj hk hj h
    subst hkj
    exact Or.inl rfl
  · by_cases hj1 : j + 1 < H.ρ.faceLen (H.ρ.face d)
    · have hkj : k = j + 1 := hinj hk hj1 h
      subst hkj
      right
      have h1 : H.ρ.fvert d (j + 1 + (H.ρ.faceLen (H.ρ.face d) - 1)) = H.ρ.fvert d j := by
        have : j + 1 + (H.ρ.faceLen (H.ρ.face d) - 1) = j + H.ρ.faceLen (H.ρ.face d) := by omega
        rw [this, H.ρ.fvert_add_faceLen]
      rw [h1]
    · have hjm : j + 1 = H.ρ.faceLen (H.ρ.face d) := by omega
      have h0 : H.ρ.fvert d (j + 1) = H.ρ.fvert d 0 := by
        rw [hjm, H.ρ.fvert_faceLen]
      rw [h0] at h
      have hk0 : k = 0 := hinj hk hm h
      subst hk0
      right
      have h2 : 0 + (H.ρ.faceLen (H.ρ.face d) - 1) = j := by omega
      rw [h2, h0]

/-- The list of the `n + 2` vertices of the walk of `d` from position `0` to position `n + 1`
splits as its first vertex, its inner vertices, and its last vertex. -/
theorem arc_split {W' : Type*} (g : ℕ → W') (n : ℕ) :
    (List.range' 0 (n + 2)).map g = g 0 :: ((List.range' 1 n).map g ++ [g (n + 1)]) := by
  have h := List.range'_concat (s := 1) (n := n) (step := 1)
  rw [List.range'_succ, List.map_cons]
  congr 1
  rw [h, List.map_append, List.map_singleton, Nat.one_mul, Nat.add_comm 1 n]

/-- Gluing an arc of a face with an `S`-path: a cycle of length `(n + 2) + |I|`. The arc runs from
position `0` to position `n + 1` of the walk of `d` (through the inner positions `1, …, n`); the
`S`-path runs from `s₀` to `t₀` through the inner labels `I`. The inner labels of the path avoid the
inner positions of the arc (`hfree`). -/
theorem face_arc_cycle {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (d : G.Dart) {n : ℕ}
    (hn : n + 1 < H.ρ.faceLen (H.ρ.face d)) {s₀ t₀ : Fin 15} (I : List (Fin 15))
    (hq : Erdos64.IsPath (fun a b => adjS669 a b = true) (s₀ :: (I ++ [t₀])))
    (hqn : (s₀ :: (I ++ [t₀])).Nodup)
    (hs : H.ρ.fvert d 0 = W H d₀ s₀) (ht : H.ρ.fvert d (n + 1) = W H d₀ t₀)
    (hfree : ∀ c ∈ I, ∀ k, 1 ≤ k → k ≤ n → W H d₀ c ≠ H.ρ.fvert d k)
    (hlen : 3 ≤ (n + 2) + I.length) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧ l.length = (n + 2) + I.length := by
  have hqG : Erdos64.IsPath G.Adj (W H d₀ s₀ :: (I.map (W H d₀) ++ [W H d₀ t₀])) := by
    have h := isPath_map' (W H d₀) (fun a b hab => W_adj hS hab) _ hq
    simpa [List.map_append] using h
  have hqnG : (W H d₀ s₀ :: (I.map (W H d₀) ++ [W H d₀ t₀])).Nodup := by
    have h := hqn.map (W_injective hS)
    simpa [List.map_append] using h
  rw [← hs, ← ht] at hqG hqnG
  have hg : ∀ j, G.Adj (H.ρ.fvert d j) (H.ρ.fvert d (j + 1)) := fun j => H.ρ.adj_fvert_succ d j
  have harc : Erdos64.IsPath G.Adj ((List.range' 0 (n + 2)).map (H.ρ.fvert d)) :=
    RotationSystem.isPath_map_range' G.Adj (H.ρ.fvert d) hg 0 (n + 2)
  have hnd0 : (List.range' 0 (n + 2)).Nodup := List.nodup_range'
  have harc_nd : ((List.range' 0 (n + 2)).map (H.ρ.fvert d)).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd0]
    intro i hi j hj hij
    simp only [List.mem_range'_1, Nat.zero_le, true_and] at hi hj
    exact H.ρ.fvert_injOn d (H.faceCycle _) (by omega) (by omega) hij
  rw [arc_split] at harc harc_nd
  have hdisj : ∀ x ∈ I.map (W H d₀),
      x ∉ H.ρ.fvert d 0 :: ((List.range' 1 n).map (H.ρ.fvert d) ++ [H.ρ.fvert d (n + 1)]) := by
    intro x hx hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    have hnd := List.nodup_cons.1 hqn
    have hs0 : s₀ ∉ I := fun h => hnd.1 (List.mem_append_left _ h)
    have ht0 : t₀ ∉ I := fun h =>
      (List.nodup_append.1 hnd.2).2.2 t₀ h t₀ (List.mem_singleton_self t₀) rfl
    rcases List.mem_cons.1 hmem with h0 | hrest
    · have hc0 : c = s₀ := W_injective hS (h0.trans hs)
      subst hc0
      exact hs0 hc
    · rcases List.mem_append.1 hrest with hB | hlast
      · obtain ⟨k, hk, hkg⟩ := List.mem_map.1 hB
        rw [List.mem_range'_1] at hk
        exact hfree c hc k (by omega) (by omega) hkg.symm
      · have hl : W H d₀ c = H.ρ.fvert d (n + 1) := List.mem_singleton.1 hlast
        have hc0 : c = t₀ := W_injective hS (hl.trans ht)
        subst hc0
        exact ht0 hc
  have hlen3 : 3 ≤ (((List.range' 1 n).map (H.ρ.fvert d)).length + 2) +
      (I.map (W H d₀)).length := by
    simp only [List.length_map, List.length_range']
    omega
  have hcyc := isCyc_arc G.symm harc harc_nd hqG hqnG hdisj hlen3
  refine ⟨_, hcyc, ?_⟩
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_map,
    List.length_range', List.length_nil]


/-! ### Freeness from a table of trace positions -/

/-- A label of the walk of `d` at a position `k ∈ [1, n]` is not a label `c` of `I` whenever the
table `tr` of trace positions has no entry `(c, p)` with `p ∈ [1, n]`. -/
theorem hfree_of_table {H : HK.HKData G} {d₀ : G.Dart} (d : G.Dart)
    (tr : List (Fin 15 × ℕ))
    (hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d) →
      ∃ p, (c, p) ∈ tr ∧ H.ρ.fvert d p = W H d₀ c)
    (htr : ∀ x ∈ tr, x.2 < H.ρ.faceLen (H.ρ.face d))
    {n : ℕ} (hn : n + 1 < H.ρ.faceLen (H.ρ.face d)) (I : List (Fin 15))
    (hchk : ∀ c ∈ I, ∀ q ∈ tr, q.1 = c → (q.2 < 1 ∨ n < q.2)) :
    ∀ c ∈ I, ∀ k, 1 ≤ k → k ≤ n → W H d₀ c ≠ H.ρ.fvert d k := by
  intro c hc k hk1 hkn heq
  have hmem : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d) := by
    rw [heq, H.ρ.mem_faceVerts_iff_exists]
    exact ⟨k, by omega, rfl⟩
  obtain ⟨p, hp, hpv⟩ := hT c hmem
  have hpl : p < H.ρ.faceLen (H.ρ.face d) := htr (c, p) hp
  have hpk : p = k := H.ρ.fvert_injOn d (H.faceCycle _) hpl (by omega) (hpv.trans heq)
  have := hchk c hc (c, p) hp rfl
  simp only at this
  omega

/-! ### The chord lemma H'10 -/

/-- A chord `uv` of `G` (`u`, `v` labels) closes a cycle with an `S`-path from `u` to `v` whose
number of vertices is in `U7`: contradiction. -/
theorem chord_contra {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (u v : Fin 15)
    (I : List (Fin 15)) (hq : pathB669 (u :: (I ++ [v])) = true)
    (hqn : (u :: (I ++ [v])).Nodup) (hadj : G.Adj (W H d₀ u) (W H d₀ v))
    (hU : I.length + 2 ∈ HK.U7) : False := by
  have hpath := pathB669_spec _ hq
  have hqG : Erdos64.IsPath G.Adj (W H d₀ u :: (I.map (W H d₀) ++ [W H d₀ v])) := by
    have h := isPath_map' (W H d₀) (fun a b hab => W_adj hS hab) _ hpath
    simpa [List.map_append] using h
  have hqnG : (W H d₀ u :: (I.map (W H d₀) ++ [W H d₀ v])).Nodup := by
    have h := hqn.map (W_injective hS)
    simpa [List.map_append] using h
  have hA : Erdos64.IsPath G.Adj (W H d₀ u :: ([] ++ [W H d₀ v])) := ⟨hadj, trivial⟩
  have hAn : (W H d₀ u :: ([] ++ [W H d₀ v])).Nodup := by
    simp [hadj.ne]
  have hdisj : ∀ x ∈ I.map (W H d₀), x ∉ W H d₀ u :: ([] ++ [W H d₀ v]) := by
    intro x hx hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    have hnd := List.nodup_cons.1 hqn
    have hu : u ∉ I := fun h => hnd.1 (List.mem_append_left _ h)
    have hv : v ∉ I := fun h =>
      (List.nodup_append.1 hnd.2).2.2 v h v (List.mem_singleton_self v) rfl
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact hu (W_injective hS h ▸ hc)
    · exact hv (W_injective hS h ▸ hc)
  have hlen2 : 4 ≤ I.length + 2 := by
    unfold HK.U7 at hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    omega
  have hlen3 : 3 ≤ (0 + 2) + (I.map (W H d₀)).length := by
    rw [List.length_map]
    omega
  have hcyc := isCyc_arc G.symm hA hAn hqG hqnG hdisj hlen3
  have hlenEq : ((W H d₀ u :: ([] ++ [W H d₀ v])) ++ (I.map (W H d₀)).reverse).length =
      I.length + 2 := by
    simp only [List.nil_append, List.length_append, List.length_reverse, List.length_cons,
      List.length_map, List.length_nil]
    omega
  exact H.noU7 _ hcyc (by rw [hlenEq]; exact hU)

/-- The table of the chord lemma H'10: for each pair `(u, v)` with `u ∈ {6, 7, 8, 9}` and `v` a
`p`-label that is not an `S`-neighbour of `u` (and the pairs `6 8`, `6 9`, `7 8`, `7 9`), an
`S`-path from `u` to `v` with `4` or `8` vertices, given by its inner list. -/
def chordTab : List (Fin 15 × Fin 15 × List (Fin 15)) :=
  [(6, 10, [7, 4, 1, 0, 2, 5]), (6, 11, [3, 0, 1, 2, 5, 10]), (6, 12, [3, 0, 2, 5, 10, 11]),
   (6, 13, [3, 14]), (6, 14, [7, 4, 1, 2, 0, 3]), (7, 10, [6, 3, 0, 1, 2, 5]),
   (7, 11, [4, 1, 0, 2, 5, 10]), (7, 12, [4, 1, 0, 3, 14, 13]), (7, 13, [4, 1, 2, 0, 3, 14]),
   (7, 14, [6, 3]), (8, 10, [9, 5]), (8, 11, [4, 1, 0, 2, 5, 10]), (8, 12, [4, 1, 0, 3, 14, 13]),
   (8, 13, [4, 1, 2, 0, 3, 14]), (8, 14, [9, 5, 2, 1, 0, 3]), (9, 10, [8, 4, 1, 0, 2, 5]),
   (9, 11, [5, 10]), (9, 12, [5, 2, 0, 3, 14, 13]), (9, 13, [5, 2, 1, 0, 3, 14]),
   (9, 14, [8, 4, 1, 2, 0, 3]), (6, 8, [7, 4]), (6, 9, [3, 0, 2, 1, 4, 8]),
   (7, 8, [4, 1, 0, 2, 5, 9]), (7, 9, [4, 8])]

theorem chordTab_ok : ∀ p ∈ chordTab,
    pathB669 (p.1 :: (p.2.2 ++ [p.2.1])) = true ∧ (p.1 :: (p.2.2 ++ [p.2.1])).Nodup ∧
      p.2.2.length + 2 ∈ HK.U7 := by
  decide

/-- The chord pairs of H'10. -/
def chordPairs : List (Fin 15 × Fin 15) := chordTab.map fun p => (p.1, p.2.1)

/-- **H'10**: for a chord pair `(u, v)` of the table, `u` and `v` are not adjacent in `G`. -/
theorem chord_gen {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {u v : Fin 15}
    (h : (u, v) ∈ chordPairs) : ¬ G.Adj (W H d₀ u) (W H d₀ v) := by
  intro hadj
  obtain ⟨p, hp, hpuv⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at hpuv
  obtain ⟨rfl, rfl⟩ := hpuv
  obtain ⟨h1, h2, h3⟩ := chordTab_ok p hp
  exact chord_contra hS p.1 p.2.1 p.2.2 h1 h2 hadj h3


/-! ### Part 2: labels, traces, and the corner at `y 1` (case Y1, blueprint 1a) -/

theorem cover_x : ∀ i : Fin 15, i.val < 3 → InF 0 i := by decide

theorem label_of_mem {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {m : Fin 4} {c : Fin 15}
    (hc : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m))) : InF m c := by
  obtain ⟨j, hj, hjv⟩ := (H.ρ.mem_faceVerts_iff_exists (Dm H d₀ m) (W H d₀ c)).1 hc
  rw [faceLen_Dm hS] at hj
  have hle : flen m ≤ 9 := by fin_cases m <;> decide
  have hj9 : j < 9 := by omega
  refine ⟨⟨j, hj9⟩, hj, ?_⟩
  apply W_injective hS
  rw [posMem hS m ⟨j, hj9⟩ hj]
  exact hjv

theorem vert_label {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {m : Fin 4} {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m))) : ∃ c, W H d₀ c = w ∧ InF m c := by
  obtain ⟨j, hj, hjv⟩ := (H.ρ.mem_faceVerts_iff_exists (Dm H d₀ m) w).1 hw
  rw [faceLen_Dm hS] at hj
  have hle : flen m ≤ 9 := by fin_cases m <;> decide
  have hj9 : j < 9 := by omega
  refine ⟨vlab m ⟨j, hj9⟩, ?_, ⟨⟨j, hj9⟩, hj, rfl⟩⟩
  rw [posMem hS m ⟨j, hj9⟩ hj]
  exact hjv

theorem sym_label {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {c a b : Fin 15}
    (h : W H d₀ c ∈ s(W H d₀ a, W H d₀ b)) : c = a ∨ c = b := by
  rcases Sym2.mem_iff.1 h with h | h
  · exact Or.inl (W_injective hS h)
  · exact Or.inr (W_injective hS h)

/-- A face has a dart whose second vertex is any given vertex of the face. -/
theorem base_pos {H : HK.HKData G} {F : H.ρ.Face} {x : V} (hx : x ∈ H.ρ.faceVerts F) :
    ∃ e : G.Dart, H.ρ.face e = F ∧ H.ρ.fvert e 1 = x := by
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep F
  have hF : H.ρ.face e₀ = F := he₀
  subst hF
  obtain ⟨j, hj, hjx⟩ := (H.ρ.mem_faceVerts_iff_exists e₀ x).1 hx
  refine ⟨H.ρ.fdart e₀ (j + (H.ρ.faceLen (H.ρ.face e₀) - 1)), H.ρ.face_fdart _ _, ?_⟩
  rw [fvert_fdart']
  have hm : 0 < H.ρ.faceLen (H.ρ.face e₀) := H.ρ.faceLen_pos e₀
  have h1 : j + (H.ρ.faceLen (H.ρ.face e₀) - 1) + 1 = j + H.ρ.faceLen (H.ρ.face e₀) := by omega
  rw [h1, H.ρ.fvert_add_faceLen]
  exact hjx

/-- The edge of the walk of `d` at position `j`, as an edge of its face. -/
theorem edge_mem_of_pos {H : HK.HKData G} {d : G.Dart} {j : ℕ} {x y : V}
    (hx : H.ρ.fvert d j = x) (hy : H.ρ.fvert d (j + 1) = y) :
    s(x, y) ∈ H.ρ.faceEdges (H.ρ.face d) := by
  have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart d j)
  rw [H.ρ.face_fdart, H.ρ.edge_fdart, hx, hy] at h
  exact h

/-- The vertices `x 0, x 1, x 2` are not on a face other than `f` and its three neighbours. -/
theorem x_not_mem {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) {i : Fin 15} (hi : i.val < 3) :
    W H d₀ i ∉ H.ρ.faceVerts F := by
  intro hmem
  have hd0 : W H d₀ i ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)) :=
    mem_of_InF hS (cover_x i hi)
  obtain ⟨e, he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic (hF 0) hmem hd0
  obtain ⟨j, hj, hje⟩ := (H.ρ.mem_faceEdges_iff_exists d₀ e).1 he2
  rw [hS.len3] at hj
  have hje' : (H.ρ.fdart d₀ j).edge ∈ H.ρ.faceEdges F := by rw [hje]; exact he1
  rcases (H.ρ.mem_faceEdges_iff (H.ρ.fdart d₀ j) F).1 hje' with h | h
  · exact hF 0 (h.trans (H.ρ.face_fdart d₀ j))
  · interval_cases j
    · exact hF 1 h
    · exact hF 2 h
    · exact hF 3 h

/-- A common vertex of two faces lies on any common edge (Lemma 1.3). -/
theorem trace_mem {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hN : H.Normal F) {m : Fin 4} (hFm : F ≠ H.ρ.face (Dm H d₀ m)) {e : Sym2 V}
    (he1 : e ∈ H.ρ.faceEdges F) (he2 : e ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ m))) {c : Fin 15}
    (hc : W H d₀ c ∈ H.ρ.faceVerts F) (hcm : InF m c) : W H d₀ c ∈ e :=
  H.common_vertex_mem_edge hFm (Or.inl hN) he1 he2 hc (mem_of_InF hS hcm)

/-- An edge `s(x, x)` is not an edge of a face (the ends of a dart are adjacent). -/
theorem not_mem_diag {H : HK.HKData G} {F : H.ρ.Face} {x : V}
    (he : s(x, x) ∈ H.ρ.faceEdges F) : False := by
  obtain ⟨d, -, hd⟩ := Finset.mem_image.1 he
  have h : s(d.fst, d.snd) = s(x, x) := hd
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact G.ne_of_adj d.adj (h1.trans h2.symm)
  · exact G.ne_of_adj d.adj (h1.trans h2.symm)

/-- The faces of `f_1` and `f_2` are distinct (the label `x 0` is on `f_1` only). -/
theorem faces_12 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.face (Dm H d₀ 1) ≠ H.ρ.face (Dm H d₀ 2) := by
  intro h
  have h0 : W H d₀ 0 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)) := by
    rw [← h]
    exact mem_of_InF hS (⟨1, by decide, by decide⟩ : InF 1 0)
  exact absurd (label_of_mem hS h0) (by decide)

theorem faces_13 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.face (Dm H d₀ 1) ≠ H.ρ.face (Dm H d₀ 3) := by
  intro h
  have h1 : W H d₀ 1 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) := by
    rw [← h]
    exact mem_of_InF hS (⟨0, by decide, by decide⟩ : InF 1 1)
  exact absurd (label_of_mem hS h1) (by decide)

theorem faces_23 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.face (Dm H d₀ 2) ≠ H.ρ.face (Dm H d₀ 3) := by
  intro h
  have h4 : W H d₀ 4 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) := by
    rw [← h]
    exact mem_of_InF hS (⟨2, by decide, by decide⟩ : InF 2 4)
  exact absurd (label_of_mem hS h4) (by decide)

/-- The position `5 + 1` of the walk of `ed 0` is the vertex `x 1`. -/
theorem ed0_wrap {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 0) (5 + 1) = W H d₀ 1 := by
  have hl1 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 0)) = 6 := hS.len6₀
  have h := H.ρ.fvert_faceLen (S2.ed H d₀ 0)
  rw [hl1] at h
  exact h.trans (S2.fvert_ed_zero H d₀ 0)

/-- The position `5 + (6 - 1)` of the walk of `ed 0` is the vertex `p 0 1`. -/
theorem ed0_ten {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 0) (5 + (6 - 1)) = W H d₀ 7 := by
  have hl1 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 0)) = 6 := hS.len6₀
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 0) 4
  rw [hl1] at h
  exact h

/-- The position `2 + (6 - 1)` of the walk of `ed 1` is the vertex `x 1`. -/
theorem ed1_seven {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 1) (2 + (6 - 1)) = W H d₀ 1 := by
  have hl2 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 1)) = 6 := hS.len6₁
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 1) 1
  rw [hl2] at h
  exact h.trans (S2.fvert_ed_one H d₀ 1)

/-- The spoke `x 1 y 1` lies on the faces `f_1` and `f_2`, so no face other than these two contains
it: `F ≠ f_1, f_2` gives `s(x 1, y 1) ∉ E(F)`. -/
theorem not_edge14 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF1 : F ≠ H.ρ.face (Dm H d₀ 1)) (hF2 : F ≠ H.ρ.face (Dm H d₀ 2)) :
    s(W H d₀ 1, W H d₀ 4) ∉ H.ρ.faceEdges F := by
  intro h
  have h1 : s(W H d₀ 1, W H d₀ 4) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) := by
    rw [Sym2.eq_swap]
    exact edge_mem_of_pos (d := S2.ed H d₀ 0) (j := 5) (S2.fvert_ed_five H d₀ 0 hS.len6₀)
      (ed0_wrap hS)
  have h2 : s(W H d₀ 1, W H d₀ 4) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) :=
    edge_mem_of_pos (d := S2.ed H d₀ 1) (j := 1) (S2.fvert_ed_one H d₀ 1)
      (S2.fvert_ed_two H d₀ 1)
  exact H.not_three_faces_on_edge hF1 hF2 (faces_12 hS) h h1 h2

/-- The corner at `y 1`: the two edges of `F` at `y 1` are `y 1 p 0 1` and `y 1 p 1 0`. -/
theorem corner_y1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hy : W H d₀ 4 ∈ H.ρ.faceVerts F) :
    s(W H d₀ 4, W H d₀ 7) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 4, W H d₀ 7) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) ∧
      s(W H d₀ 4, W H d₀ 8) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 4, W H d₀ 8) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) := by
  have hl1 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 0)) = 6 := hS.len6₀
  have hl2 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 1)) = 6 := hS.len6₁
  have hD1 : W H d₀ 4 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)) :=
    mem_of_InF hS (⟨5, by decide, by decide⟩ : InF 1 4)
  have hD2 : W H d₀ 4 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)) :=
    mem_of_InF hS (⟨2, by decide, by decide⟩ : InF 2 4)
  have hnot := not_edge14 hS (hF 1) (hF 2)
  -- the common edge of `F` and `f_1` at `y 1`
  obtain ⟨e1, he1F, he1D, hy1⟩ := H.ρ.exists_common_edge H.cubic (hF 1) hy hD1
  have hpos5 : H.ρ.fvert (S2.ed H d₀ 0) 5 = W H d₀ 4 := S2.fvert_ed_five H d₀ 0 hS.len6₀
  have hcase1 := edge_at_pos H (S2.ed H d₀ 0) (k := 5) (by rw [hl1]; decide) he1D
    (by rw [hpos5]; exact hy1)
  rw [hl1, hpos5, ed0_wrap hS, ed0_ten hS] at hcase1
  have hA : s(W H d₀ 4, W H d₀ 7) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 4, W H d₀ 7) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) := by
    rcases hcase1 with h | h
    · exfalso
      rw [h, Sym2.eq_swap] at he1F
      exact hnot he1F
    · rw [h, Sym2.eq_swap] at he1F he1D
      exact ⟨he1F, he1D⟩
  -- the common edge of `F` and `f_2` at `y 1`
  obtain ⟨e2, he2F, he2D, hy2⟩ := H.ρ.exists_common_edge H.cubic (hF 2) hy hD2
  have hpos2 : H.ρ.fvert (S2.ed H d₀ 1) 2 = W H d₀ 4 := S2.fvert_ed_two H d₀ 1
  have hcase2 := edge_at_pos H (S2.ed H d₀ 1) (k := 2) (by rw [hl2]; decide) he2D
    (by rw [hpos2]; exact hy2)
  have hW8 : H.ρ.fvert (S2.ed H d₀ 1) (2 + 1) = W H d₀ 8 := rfl
  rw [hl2, hpos2, ed1_seven hS, hW8] at hcase2
  have hB : s(W H d₀ 4, W H d₀ 8) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 4, W H d₀ 8) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) := by
    rcases hcase2 with h | h
    · rw [h] at he2F he2D
      exact ⟨he2F, he2D⟩
    · exfalso
      rw [h] at he2F
      exact hnot he2F
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-! ### Part 3: arcs, the base dart at `y 1`, and case Y1 (blueprint 1a) -/

theorem inF0_lt3 : ∀ c : Fin 15, InF 0 c → c.val < 3 := by decide

/-- Freeness of an arc with three trace positions: the labels `a` (position `0`), `b` (position
`n + 1`) and `c3` (position `n + 2`) are the only labels of the face, so no label of the arc's inner
positions `1, …, n` is a vertex of the face. -/
theorem free_of_trace3 {H : HK.HKData G} {d₀ : G.Dart} (d : G.Dart) {n : ℕ}
    (hn : n + 2 < H.ρ.faceLen (H.ρ.face d)) {a b c3 : Fin 15}
    (ha : H.ρ.fvert d 0 = W H d₀ a) (hb : H.ρ.fvert d (n + 1) = W H d₀ b)
    (hc : H.ρ.fvert d (n + 2) = W H d₀ c3)
    (hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d) → c = a ∨ c = b ∨ c = c3) :
    ∀ c : Fin 15, ∀ k, 1 ≤ k → k ≤ n → W H d₀ c ≠ H.ρ.fvert d k := by
  intro c k hk1 hkn heq
  have hmem : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d) := by
    rw [heq, H.ρ.mem_faceVerts_iff_exists]
    exact ⟨k, by omega, rfl⟩
  have hinj : ∀ i j : ℕ, i < H.ρ.faceLen (H.ρ.face d) → j < H.ρ.faceLen (H.ρ.face d) →
      H.ρ.fvert d i = H.ρ.fvert d j → i = j :=
    fun i j hi hj h => H.ρ.fvert_injOn d (H.faceCycle _) hi hj h
  have hk : k < H.ρ.faceLen (H.ρ.face d) := by omega
  rcases hT c hmem with h | h | h
  · have e : H.ρ.fvert d k = H.ρ.fvert d 0 := heq.symm.trans ((congrArg (W H d₀) h).trans ha.symm)
    have := hinj k 0 hk (by omega) e
    omega
  · have e : H.ρ.fvert d k = H.ρ.fvert d (n + 1) :=
      heq.symm.trans ((congrArg (W H d₀) h).trans hb.symm)
    have := hinj k (n + 1) hk (by omega) e
    omega
  · have e : H.ρ.fvert d k = H.ρ.fvert d (n + 2) :=
      heq.symm.trans ((congrArg (W H d₀) h).trans hc.symm)
    have := hinj k (n + 2) hk hn e
    omega

/-- An arc of a face with an `S`-path of total length `16` is a contradiction (`noU7`). -/
theorem arc_contra {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {d : G.Dart} {n : ℕ}
    (hn : n + 1 < H.ρ.faceLen (H.ρ.face d)) {s₀ t₀ : Fin 15} (I : List (Fin 15))
    (hpath : pathB669 (s₀ :: (I ++ [t₀])) = true) (hnd : (s₀ :: (I ++ [t₀])).Nodup)
    (hs : H.ρ.fvert d 0 = W H d₀ s₀) (ht : H.ρ.fvert d (n + 1) = W H d₀ t₀)
    (hfree : ∀ c : Fin 15, ∀ k, 1 ≤ k → k ≤ n → W H d₀ c ≠ H.ρ.fvert d k)
    (hL : (n + 2) + I.length ∈ HK.U7) : False := by
  have hlen4 : 4 ≤ (n + 2) + I.length := by
    unfold HK.U7 at hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    omega
  obtain ⟨l, hl, hlen⟩ := face_arc_cycle hS d hn I (pathB669_spec _ hpath) hnd hs ht
    (fun c _ k h1 h2 => hfree c k h1 h2) (by omega)
  exact H.noU7 l hl (by rw [hlen]; exact hL)

/-- The chord lemma with a `p`-label `x` of the table: `u ∈ {6,7,8,9}` is not adjacent to `x`. -/
theorem chordP_mem : ∀ u x : Fin 15, (u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9) →
    (10 ≤ x.val ∧ x.val ≤ 14) → (u, x) ∈ chordPairs := by decide

theorem chord_p2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {u x : Fin 15}
    (hu : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9) (hx : 10 ≤ x.val ∧ x.val ≤ 14) :
    ¬ G.Adj (W H d₀ u) (W H d₀ x) :=
  chord_gen hS (chordP_mem u x hu hx)

/-- A `p`-label of a face of length `n + 3` lies at a position `1, …, n`. -/
theorem pos_mid {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (d : G.Dart) {n : ℕ}
    (hm : H.ρ.faceLen (H.ρ.face d) = n + 3)
    (hu0 : H.ρ.fvert d 0 = W H d₀ 7 ∨ H.ρ.fvert d 0 = W H d₀ 8)
    (hun : H.ρ.fvert d (n + 1) = W H d₀ 7 ∨ H.ρ.fvert d (n + 1) = W H d₀ 8)
    (hyn : H.ρ.fvert d (n + 2) = W H d₀ 4)
    {x : Fin 15} (hx : 10 ≤ x.val ∧ x.val ≤ 14) {q : ℕ}
    (hq : H.ρ.fvert d q = W H d₀ x) (hqm : q < H.ρ.faceLen (H.ρ.face d)) :
    1 ≤ q ∧ q ≤ n := by
  by_contra hcon
  have hx7 : ∀ u : Fin 15, (u = 7 ∨ u = 8) → x ≠ u := by
    intro u hu hxu
    rcases hu with rfl | rfl <;> subst hxu <;> revert hx <;> decide
  rcases Nat.lt_or_ge q 1 with h0 | h1
  · have hq0 : q = 0 := by omega
    subst hq0
    rcases hu0 with h | h
    · exact hx7 7 (Or.inl rfl) (W_injective hS (hq.symm.trans h))
    · exact hx7 8 (Or.inr rfl) (W_injective hS (hq.symm.trans h))
  · rcases (show q = n + 1 ∨ q = n + 2 by omega) with h2 | h2
    · subst h2
      rcases hun with h | h
      · exact hx7 7 (Or.inl rfl) (W_injective hS (hq.symm.trans h))
      · exact hx7 8 (Or.inr rfl) (W_injective hS (hq.symm.trans h))
    · subst h2
      have hx4 : x ≠ 4 := fun h => by subst h; revert hx; decide
      exact hx4 (W_injective hS (hq.symm.trans hyn))

/-- Two distinct `p`-labels of the face of length `n + 3` at positions `1, …, n` (`n ∈ {2, 3}`) give
a chord: one of them is adjacent to the end of the arc (position `0` or `n + 1`). -/
theorem chord_two {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (d : G.Dart) {n : ℕ}
    (hn23 : n = 2 ∨ n = 3) (hm : H.ρ.faceLen (H.ρ.face d) = n + 3)
    (hu0 : H.ρ.fvert d 0 = W H d₀ 7 ∨ H.ρ.fvert d 0 = W H d₀ 8)
    (hun : H.ρ.fvert d (n + 1) = W H d₀ 7 ∨ H.ρ.fvert d (n + 1) = W H d₀ 8)
    (hyn : H.ρ.fvert d (n + 2) = W H d₀ 4)
    {x y : Fin 15} (hx : 10 ≤ x.val ∧ x.val ≤ 14) (hy : 10 ≤ y.val ∧ y.val ≤ 14) (hxy : x ≠ y)
    {q r : ℕ} (hq : H.ρ.fvert d q = W H d₀ x) (hr : H.ρ.fvert d r = W H d₀ y)
    (hqm : q < H.ρ.faceLen (H.ρ.face d)) (hrm : r < H.ρ.faceLen (H.ρ.face d)) : False := by
  obtain ⟨hq1, hqn⟩ := pos_mid hS d hm hu0 hun hyn hx hq hqm
  obtain ⟨hr1, hrn⟩ := pos_mid hS d hm hu0 hun hyn hy hr hrm
  have hqr : q ≠ r := by
    intro h
    subst h
    exact hxy (W_injective hS (hq.symm.trans hr))
  have hend : q = 1 ∨ r = 1 ∨ q = n ∨ r = n := by omega
  have hadj0 : G.Adj (H.ρ.fvert d 0) (H.ρ.fvert d 1) := H.ρ.adj_fvert_succ d 0
  have hadjn : G.Adj (H.ρ.fvert d n) (H.ρ.fvert d (n + 1)) := H.ρ.adj_fvert_succ d n
  rcases hend with h | h | h | h
  · -- position `1` is adjacent to position `0`
    have hA : G.Adj (H.ρ.fvert d 0) (W H d₀ x) := by
      rw [← hq, h]
      exact hadj0
    rcases hu0 with h0 | h0 <;> rw [h0] at hA
    · exact chord_p2 hS (by decide) hx hA
    · exact chord_p2 hS (by decide) hx hA
  · have hA : G.Adj (H.ρ.fvert d 0) (W H d₀ y) := by
      rw [← hr, h]
      exact hadj0
    rcases hu0 with h0 | h0 <;> rw [h0] at hA
    · exact chord_p2 hS (by decide) hy hA
    · exact chord_p2 hS (by decide) hy hA
  · -- position `n` is adjacent to position `n + 1`
    have hA : G.Adj (W H d₀ x) (H.ρ.fvert d (n + 1)) := by
      rw [← hq, h]
      exact hadjn
    rcases hun with h0 | h0 <;> rw [h0] at hA
    · exact chord_p2 hS (by decide) hx hA.symm
    · exact chord_p2 hS (by decide) hx hA.symm
  · have hA : G.Adj (W H d₀ y) (H.ρ.fvert d (n + 1)) := by
      rw [← hr, h]
      exact hadjn
    rcases hun with h0 | h0 <;> rw [h0] at hA
    · exact chord_p2 hS (by decide) hy hA.symm
    · exact chord_p2 hS (by decide) hy hA.symm


/-! ### Part 4: the base dart at `y 1` and case Y1 -/

/-- A face of length `n + 3` containing `y 1` with its two `F`-edges `y 1 p 0 1`, `y 1 p 1 0` has a
dart `d'` whose walk runs `p 1 0 (or p 0 1), …, y 1` (positions `0, …, n + 2`). -/
theorem y1_base {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face} {n : ℕ}
    (hy : W H d₀ 4 ∈ H.ρ.faceVerts F) (hn : H.ρ.faceLen F = n + 3)
    (hE7 : s(W H d₀ 4, W H d₀ 7) ∈ H.ρ.faceEdges F)
    (hE8 : s(W H d₀ 4, W H d₀ 8) ∈ H.ρ.faceEdges F) :
    ∃ d' : G.Dart, H.ρ.face d' = F ∧ H.ρ.fvert d' (n + 2) = W H d₀ 4 ∧
      ((H.ρ.fvert d' 0 = W H d₀ 7 ∧ H.ρ.fvert d' (n + 1) = W H d₀ 8) ∨
        (H.ρ.fvert d' 0 = W H d₀ 8 ∧ H.ρ.fvert d' (n + 1) = W H d₀ 7)) := by
  obtain ⟨e, hFe, he1⟩ := base_pos hy
  have hmF : H.ρ.faceLen F = H.ρ.faceLen (H.ρ.face e) := by rw [hFe]
  -- the neighbours of `y 1` on the walk of `e`
  have key : ∀ x : Fin 15, x ≠ 4 → s(W H d₀ 4, W H d₀ x) ∈ H.ρ.faceEdges F →
      W H d₀ x = H.ρ.fvert e 2 ∨ W H d₀ x = H.ρ.fvert e 0 := by
    intro x hxne hx
    rw [← hFe] at hx
    have hk : 1 < H.ρ.faceLen (H.ρ.face e) := by omega
    have hxmem : H.ρ.fvert e 1 ∈ s(W H d₀ 4, W H d₀ x) := by
      rw [he1]
      exact Sym2.mem_mk_left _ _
    have hxW : W H d₀ x ∈ s(W H d₀ 4, W H d₀ x) := Sym2.mem_mk_right _ _
    rcases edge_at_pos H e hk hx hxmem with h | h
    · have hm' : W H d₀ x ∈ s(H.ρ.fvert e 1, H.ρ.fvert e (1 + 1)) := by
        rw [← h]
        exact hxW
      rcases Sym2.mem_iff.1 hm' with h' | h'
      · exact absurd (W_injective hS (h'.trans he1)) hxne
      · exact Or.inl h'
    · have hm' : W H d₀ x ∈
          s(H.ρ.fvert e (1 + (H.ρ.faceLen (H.ρ.face e) - 1)), H.ρ.fvert e 1) := by
        rw [← h]
        exact hxW
      rcases Sym2.mem_iff.1 hm' with h' | h'
      · refine Or.inr ?_
        rw [h']
        have hper : 1 + (H.ρ.faceLen (H.ρ.face e) - 1) = H.ρ.faceLen (H.ρ.face e) := by omega
        rw [hper, H.ρ.fvert_faceLen]
      · exact absurd (W_injective hS (h'.trans he1)) hxne
  have h7 := key 7 (by decide) hE7
  have h8 := key 8 (by decide) hE8
  refine ⟨H.ρ.fdart e 2, (H.ρ.face_fdart e 2).trans hFe, ?_, ?_⟩
  · have h1 : 2 + (n + 2) = 1 + H.ρ.faceLen (H.ρ.face e) := by omega
    rw [fvert_fdart' H.ρ e 2, h1, H.ρ.fvert_add_faceLen]
    exact he1
  · have h2 : 2 + (n + 1) = H.ρ.faceLen (H.ρ.face e) := by omega
    simp only [fvert_fdart' H.ρ e 2, Nat.add_zero, h2, H.ρ.fvert_faceLen]
    rcases h7 with h7 | h7 <;> rcases h8 with h8 | h8
    · exact absurd (W_injective hS (h7.trans h8.symm)) (by decide)
    · exact Or.inl ⟨h7.symm, h8.symm⟩
    · exact Or.inr ⟨h8.symm, h7.symm⟩
    · exact absurd (W_injective hS (h7.trans h8.symm)) (by decide)

/-- **Case Y1** (blueprint 1a): a face `F ∉ {f, f_1, f_2, f_3}` that contains `y 1` (the vertex of
`f` where the two `6`-faces meet) has length `9` and meets `V(S)` exactly in `p 0 1, y 1, p 1 0`. -/
theorem case_y1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hlen : H.ρ.faceLen F = 5 ∨ H.ρ.faceLen F = 6 ∨ H.ρ.faceLen F = 9)
    (hy : W H d₀ 4 ∈ H.ρ.faceVerts F) :
    H.ρ.faceLen F = 9 ∧
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F ↔ (c = 7 ∨ c = 4 ∨ c = 8) := by
  have hN : H.Normal F := H.normal_of_faceLen_le (by rcases hlen with h | h | h <;> omega)
  have hm3 : 3 ≤ H.ρ.faceLen F := by rcases hlen with h | h | h <;> omega
  obtain ⟨hE7F, hE7D, hE8F, hE8D⟩ := corner_y1 hS hF hy
  have hW7 : W H d₀ 7 ∈ H.ρ.faceVerts F :=
    H.mem_faceVerts_of_mem_faceEdges hE7F (Sym2.mem_mk_right _ _)
  have hW8 : W H d₀ 8 ∈ H.ρ.faceVerts F :=
    H.mem_faceVerts_of_mem_faceEdges hE8F (Sym2.mem_mk_right _ _)
  -- the labels of `f_1` and `f_2` on `F`
  have htr1 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 1 c → c = 4 ∨ c = 7 :=
    fun c hc hcm => sym_label hS (trace_mem hS hN (hF 1) hE7F hE7D hc hcm)
  have htr2 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 2 c → c = 4 ∨ c = 8 :=
    fun c hc hcm => sym_label hS (trace_mem hS hN (hF 2) hE8F hE8D hc hcm)
  have hnot3 : W H d₀ 3 ∉ H.ρ.faceVerts F := fun h => by
    rcases htr1 3 h (by decide) with h' | h' <;> exact absurd h' (by decide)
  have hnot5 : W H d₀ 5 ∉ H.ρ.faceVerts F := fun h => by
    rcases htr2 5 h (by decide) with h' | h' <;> exact absurd h' (by decide)
  have hnot0 : W H d₀ 0 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 0) (by decide)
  have hnot2 : W H d₀ 2 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 2) (by decide)
  have hlab3 : ∀ c : Fin 15, InF 3 c → c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 5 ∨
      (10 ≤ c.val ∧ c.val ≤ 14) := by decide
  by_cases h3 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))
  · -- sub-case (ii): an edge of `F` on `f_3`, with two distinct `p`-labels
    obtain ⟨w, hwF, hwD⟩ := h3
    obtain ⟨e3, he3F, he3D, hwe3⟩ := H.ρ.exists_common_edge H.cubic (hF 3) hwF hwD
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hwe3
    have hzF : z ∈ H.ρ.faceVerts F :=
      H.mem_faceVerts_of_mem_faceEdges (hz ▸ he3F) (Sym2.mem_mk_right _ _)
    have hzD : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) :=
      H.mem_faceVerts_of_mem_faceEdges (hz ▸ he3D) (Sym2.mem_mk_right _ _)
    obtain ⟨c, rfl, hcI⟩ := vert_label hS hwD
    obtain ⟨c', rfl, hcI'⟩ := vert_label hS hzD
    have hc10 : 10 ≤ c.val ∧ c.val ≤ 14 := by
      rcases hlab3 c hcI with h | h | h | h | h
      · subst h
        exact absurd hwF hnot0
      · subst h
        exact absurd hwF hnot2
      · subst h
        exact absurd hwF hnot3
      · subst h
        exact absurd hwF hnot5
      · exact h
    have hc10' : 10 ≤ c'.val ∧ c'.val ≤ 14 := by
      rcases hlab3 c' hcI' with h | h | h | h | h
      · subst h
        exact absurd hzF hnot0
      · subst h
        exact absurd hzF hnot2
      · subst h
        exact absurd hzF hnot3
      · subst h
        exact absurd hzF hnot5
      · exact h
    have hcc' : c ≠ c' := by
      intro h
      subst h
      rw [hz] at he3F
      exact not_mem_diag he3F
    rcases hlen with h5 | h6 | h9
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y1_base (n := 2) hS hy (by omega) hE7F hE8F
      have hm : H.ρ.faceLen (H.ρ.face d') = 2 + 3 := by rw [hd']; omega
      have hu0 : H.ρ.fvert d' 0 = W H d₀ 7 ∨ H.ρ.fvert d' 0 = W H d₀ 8 :=
        hdir.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hun : H.ρ.fvert d' (2 + 1) = W H d₀ 7 ∨ H.ρ.fvert d' (2 + 1) = W H d₀ 8 :=
        hdir.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      obtain ⟨q, hqm, hq⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ c)).1
        (by rw [hd']; exact hwF)
      obtain ⟨r, hrm, hr⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ c')).1
        (by rw [hd']; exact hzF)
      exact chord_two hS d' (n := 2) (Or.inl rfl) hm hu0 hun hy' hc10 hc10' hcc' hq hr hqm hrm
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y1_base (n := 3) hS hy (by omega) hE7F hE8F
      have hm : H.ρ.faceLen (H.ρ.face d') = 3 + 3 := by rw [hd']; omega
      have hu0 : H.ρ.fvert d' 0 = W H d₀ 7 ∨ H.ρ.fvert d' 0 = W H d₀ 8 :=
        hdir.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hun : H.ρ.fvert d' (3 + 1) = W H d₀ 7 ∨ H.ρ.fvert d' (3 + 1) = W H d₀ 8 :=
        hdir.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      obtain ⟨q, hqm, hq⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ c)).1
        (by rw [hd']; exact hwF)
      obtain ⟨r, hrm, hr⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ c')).1
        (by rw [hd']; exact hzF)
      exact chord_two hS d' (n := 3) (Or.inr rfl) hm hu0 hun hy' hc10 hc10' hcc' hq hr hqm hrm
    · exact absurd (show H.FaceAdj F (H.ρ.face (Dm H d₀ 3)) from ⟨e3, he3F, he3D⟩)
        (H.item23_five F (H.ρ.face (Dm H d₀ 3)) h9 hS.len9₂ (hF 3))
  · -- sub-case (i): no common vertex of `F` and `f_3`
    simp only [not_exists, not_and] at h3
    have htr : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c = 4 ∨ c = 7 ∨ c = 8 := by
      intro c hc
      obtain ⟨m', hm'⟩ := cover_all c
      fin_cases m'
      · exact absurd hc (x_not_mem hS hF (inF0_lt3 c hm'))
      · rcases htr1 c hc hm' with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases htr2 c hc hm' with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact absurd (mem_of_InF hS hm') (h3 _ hc)
    rcases hlen with h5 | h6 | h9
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y1_base (n := 2) hS hy (by omega) hE7F hE8F
      have hn1 : 2 + 1 < H.ρ.faceLen (H.ρ.face d') := by rw [hd']; omega
      have hn2 : 2 + 2 < H.ρ.faceLen (H.ρ.face d') := by rw [hd']; omega
      have hT78 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d') →
          c = 7 ∨ c = 8 ∨ c = 4 := fun c hc => by
        rw [hd'] at hc
        rcases htr c hc with h | h | h <;> subst h <;> decide
      have hT87 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d') →
          c = 8 ∨ c = 7 ∨ c = 4 := fun c hc => by
        rw [hd'] at hc
        rcases htr c hc with h | h | h <;> subst h <;> decide
      rcases hdir with ⟨h0, ht⟩ | ⟨h0, ht⟩
      · exact arc_contra hS hn1 (s₀ := 7) (t₀ := 8) [4, 1, 2, 0, 3, 14, 13, 12, 11, 10, 5, 9]
          (by decide) (by decide) h0 ht
          (free_of_trace3 (a := 7) (b := 8) (c3 := 4) d' hn2 h0 ht hy' hT78) (by decide)
      · exact arc_contra hS hn1 (s₀ := 8) (t₀ := 7) [9, 5, 10, 11, 12, 13, 14, 3, 0, 2, 1, 4]
          (by decide) (by decide) h0 ht
          (free_of_trace3 (a := 8) (b := 7) (c3 := 4) d' hn2 h0 ht hy' hT87) (by decide)
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y1_base (n := 3) hS hy (by omega) hE7F hE8F
      have hn1 : 3 + 1 < H.ρ.faceLen (H.ρ.face d') := by rw [hd']; omega
      have hn2 : 3 + 2 < H.ρ.faceLen (H.ρ.face d') := by rw [hd']; omega
      have hT78 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d') →
          c = 7 ∨ c = 8 ∨ c = 4 := fun c hc => by
        rw [hd'] at hc
        rcases htr c hc with h | h | h <;> subst h <;> decide
      have hT87 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d') →
          c = 8 ∨ c = 7 ∨ c = 4 := fun c hc => by
        rw [hd'] at hc
        rcases htr c hc with h | h | h <;> subst h <;> decide
      rcases hdir with ⟨h0, ht⟩ | ⟨h0, ht⟩
      · exact arc_contra hS hn1 (s₀ := 7) (t₀ := 8) [4, 1, 0, 3, 14, 13, 12, 11, 10, 5, 9]
          (by decide) (by decide) h0 ht
          (free_of_trace3 (a := 7) (b := 8) (c3 := 4) d' hn2 h0 ht hy' hT78) (by decide)
      · exact arc_contra hS hn1 (s₀ := 8) (t₀ := 7) [9, 5, 10, 11, 12, 13, 14, 3, 0, 1, 4]
          (by decide) (by decide) h0 ht
          (free_of_trace3 (a := 8) (b := 7) (c3 := 4) d' hn2 h0 ht hy' hT87) (by decide)
    · refine ⟨h9, fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
      · rcases htr c hc with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rcases hc with h | h | h
        · subst h
          exact hW7
        · subst h
          exact hy
        · subst h
          exact hW8


/-! ### Part 5: generic positions and chords, the corners at `y 0` and `y 2`, cases Y0 and Y2 -/

/-- A label of the walk at a position `1, …, n` is not one of the three end labels (generic). -/
theorem pos_gen {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (d : G.Dart) {n : ℕ}
    (hm : H.ρ.faceLen (H.ρ.face d) = n + 3) {a b c3 : Fin 15}
    (hu0 : H.ρ.fvert d 0 = W H d₀ a ∨ H.ρ.fvert d 0 = W H d₀ b)
    (hun : H.ρ.fvert d (n + 1) = W H d₀ a ∨ H.ρ.fvert d (n + 1) = W H d₀ b)
    (hyn : H.ρ.fvert d (n + 2) = W H d₀ c3)
    {x : Fin 15} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c3) {q : ℕ}
    (hq : H.ρ.fvert d q = W H d₀ x) (hqm : q < H.ρ.faceLen (H.ρ.face d)) :
    1 ≤ q ∧ q ≤ n := by
  by_contra hcon
  rcases Nat.lt_or_ge q 1 with h0 | h1
  · have hq0 : q = 0 := by omega
    subst hq0
    rcases hu0 with h | h
    · exact hxa (W_injective hS (hq.symm.trans h))
    · exact hxb (W_injective hS (hq.symm.trans h))
  · rcases (show q = n + 1 ∨ q = n + 2 by omega) with h2 | h2
    · subst h2
      rcases hun with h | h
      · exact hxa (W_injective hS (hq.symm.trans h))
      · exact hxb (W_injective hS (hq.symm.trans h))
    · subst h2
      exact hxc (W_injective hS (hq.symm.trans hyn))

/-- Two distinct labels at inner positions of an arc with ends `a, b` give a chord (generic). -/
theorem chord_two_gen {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) (d : G.Dart) {n : ℕ}
    (hn23 : n = 2 ∨ n = 3) (hm : H.ρ.faceLen (H.ρ.face d) = n + 3) {a b c3 : Fin 15}
    (hu0 : H.ρ.fvert d 0 = W H d₀ a ∨ H.ρ.fvert d 0 = W H d₀ b)
    (hun : H.ρ.fvert d (n + 1) = W H d₀ a ∨ H.ρ.fvert d (n + 1) = W H d₀ b)
    (hyn : H.ρ.fvert d (n + 2) = W H d₀ c3)
    {x y : Fin 15} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c3)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c3) (hxy : x ≠ y)
    (hchx : ∀ u : Fin 15, (u = a ∨ u = b) → ¬ G.Adj (W H d₀ u) (W H d₀ x))
    (hchy : ∀ u : Fin 15, (u = a ∨ u = b) → ¬ G.Adj (W H d₀ u) (W H d₀ y))
    {q r : ℕ} (hq : H.ρ.fvert d q = W H d₀ x) (hr : H.ρ.fvert d r = W H d₀ y)
    (hqm : q < H.ρ.faceLen (H.ρ.face d)) (hrm : r < H.ρ.faceLen (H.ρ.face d)) : False := by
  obtain ⟨hq1, hqn⟩ := pos_gen hS d hm hu0 hun hyn hxa hxb hxc hq hqm
  obtain ⟨hr1, hrn⟩ := pos_gen hS d hm hu0 hun hyn hya hyb hyc hr hrm
  have hqr : q ≠ r := by
    intro h
    subst h
    exact hxy (W_injective hS (hq.symm.trans hr))
  have hend : q = 1 ∨ r = 1 ∨ q = n ∨ r = n := by omega
  have hadj0 : G.Adj (H.ρ.fvert d 0) (H.ρ.fvert d 1) := H.ρ.adj_fvert_succ d 0
  have hadjn : G.Adj (H.ρ.fvert d n) (H.ρ.fvert d (n + 1)) := H.ρ.adj_fvert_succ d n
  rcases hend with h | h | h | h
  · have hA : G.Adj (H.ρ.fvert d 0) (W H d₀ x) := by
      rw [← hq, h]
      exact hadj0
    rcases hu0 with h0 | h0 <;> rw [h0] at hA
    · exact hchx a (Or.inl rfl) hA
    · exact hchx b (Or.inr rfl) hA
  · have hA : G.Adj (H.ρ.fvert d 0) (W H d₀ y) := by
      rw [← hr, h]
      exact hadj0
    rcases hu0 with h0 | h0 <;> rw [h0] at hA
    · exact hchy a (Or.inl rfl) hA
    · exact hchy b (Or.inr rfl) hA
  · have hA : G.Adj (W H d₀ x) (H.ρ.fvert d (n + 1)) := by
      rw [← hq, h]
      exact hadjn
    rcases hun with h0 | h0 <;> rw [h0] at hA
    · exact hchx a (Or.inl rfl) hA.symm
    · exact hchx b (Or.inr rfl) hA.symm
  · have hA : G.Adj (W H d₀ y) (H.ρ.fvert d (n + 1)) := by
      rw [← hr, h]
      exact hadjn
    rcases hun with h0 | h0 <;> rw [h0] at hA
    · exact hchy a (Or.inl rfl) hA.symm
    · exact hchy b (Or.inr rfl) hA.symm

/-- The base dart at a vertex `y` of `F` whose two `F`-edges go to `a` and `b`: the walk runs
`a, …, b` on the positions `0 … n + 1`, with `y` at position `n + 2`. Generic in `y`. -/
theorem y_base {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face} {n : ℕ}
    {y a b : Fin 15}
    (hy : W H d₀ y ∈ H.ρ.faceVerts F) (hn : H.ρ.faceLen F = n + 3)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hEa : s(W H d₀ y, W H d₀ a) ∈ H.ρ.faceEdges F)
    (hEb : s(W H d₀ y, W H d₀ b) ∈ H.ρ.faceEdges F) :
    ∃ d' : G.Dart, H.ρ.face d' = F ∧ H.ρ.fvert d' (n + 2) = W H d₀ y ∧
      ((H.ρ.fvert d' 0 = W H d₀ a ∧ H.ρ.fvert d' (n + 1) = W H d₀ b) ∨
        (H.ρ.fvert d' 0 = W H d₀ b ∧ H.ρ.fvert d' (n + 1) = W H d₀ a)) := by
  obtain ⟨e, hFe, he1⟩ := base_pos hy
  have hmF : H.ρ.faceLen F = H.ρ.faceLen (H.ρ.face e) := by rw [hFe]
  have key : ∀ x : Fin 15, x ≠ y → s(W H d₀ y, W H d₀ x) ∈ H.ρ.faceEdges F →
      W H d₀ x = H.ρ.fvert e 2 ∨ W H d₀ x = H.ρ.fvert e 0 := by
    intro x hxne hx
    rw [← hFe] at hx
    have hk : 1 < H.ρ.faceLen (H.ρ.face e) := by omega
    have hxmem : H.ρ.fvert e 1 ∈ s(W H d₀ y, W H d₀ x) := by
      rw [he1]
      exact Sym2.mem_mk_left _ _
    have hxW : W H d₀ x ∈ s(W H d₀ y, W H d₀ x) := Sym2.mem_mk_right _ _
    rcases edge_at_pos H e hk hx hxmem with h | h
    · have hm' : W H d₀ x ∈ s(H.ρ.fvert e 1, H.ρ.fvert e (1 + 1)) := by
        rw [← h]
        exact hxW
      rcases Sym2.mem_iff.1 hm' with h' | h'
      · exact absurd (W_injective hS (h'.trans he1)) hxne
      · exact Or.inl h'
    · have hm' : W H d₀ x ∈
          s(H.ρ.fvert e (1 + (H.ρ.faceLen (H.ρ.face e) - 1)), H.ρ.fvert e 1) := by
        rw [← h]
        exact hxW
      rcases Sym2.mem_iff.1 hm' with h' | h'
      · refine Or.inr ?_
        rw [h']
        have hper : 1 + (H.ρ.faceLen (H.ρ.face e) - 1) = H.ρ.faceLen (H.ρ.face e) := by omega
        rw [hper, H.ρ.fvert_faceLen]
      · exact absurd (W_injective hS (h'.trans he1)) hxne
  have h7 := key a (Ne.symm hya) hEa
  have h8 := key b (Ne.symm hyb) hEb
  refine ⟨H.ρ.fdart e 2, (H.ρ.face_fdart e 2).trans hFe, ?_, ?_⟩
  · have h1 : 2 + (n + 2) = 1 + H.ρ.faceLen (H.ρ.face e) := by omega
    rw [fvert_fdart' H.ρ e 2, h1, H.ρ.fvert_add_faceLen]
    exact he1
  · have h2 : 2 + (n + 1) = H.ρ.faceLen (H.ρ.face e) := by omega
    simp only [fvert_fdart' H.ρ e 2, Nat.add_zero, h2, H.ρ.fvert_faceLen]
    rcases h7 with h7 | h7 <;> rcases h8 with h8 | h8
    · exact absurd (W_injective hS (h7.trans h8.symm)) hab
    · exact Or.inl ⟨h7.symm, h8.symm⟩
    · exact Or.inr ⟨h8.symm, h7.symm⟩
    · exact absurd (W_injective hS (h7.trans h8.symm)) hab

/-! Position facts of the walks of `ed 0`, `ed 1`, `ed 2` used by the corners at `y 0`, `y 2`. -/

theorem ed0_2 {H : HK.HKData G} {d₀ : G.Dart} (_hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 0) 2 = W H d₀ 3 := S2.fvert_ed_two H d₀ 0

theorem ed0_seven {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 0) (2 + (6 - 1)) = W H d₀ 0 := by
  have hl1 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 0)) = 6 := hS.len6₀
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 0) 1
  rw [hl1] at h
  exact h.trans (S2.fvert_ed_one H d₀ 0)

theorem ed1_5 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 1) 5 = W H d₀ 5 := S2.fvert_ed_five H d₀ 1 hS.len6₁

theorem ed1_wrap5 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 1) (5 + 1) = W H d₀ 2 := by
  have hl2 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 1)) = 6 := hS.len6₁
  have h := H.ρ.fvert_faceLen (S2.ed H d₀ 1)
  rw [hl2] at h
  exact h.trans (S2.fvert_ed_zero H d₀ 1)

theorem ed1_ten {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 1) (5 + (6 - 1)) = W H d₀ 9 := by
  have hl2 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 1)) = 6 := hS.len6₁
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 1) 4
  rw [hl2] at h
  exact h

theorem ed2_8 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) 8 = W H d₀ 3 := (posMem hS 3 8 (by decide)).symm

theorem ed2_wrap {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (8 + 1) = W H d₀ 0 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_faceLen (S2.ed H d₀ 2)
  rw [hl3] at h
  exact h.trans (posMem hS 3 0 (by decide)).symm

theorem ed2_wrap16 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (8 + (9 - 1)) = W H d₀ 14 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 2) 7
  rw [hl3] at h
  exact h.trans (posMem hS 3 7 (by decide)).symm

theorem ed2_2 {H : HK.HKData G} {d₀ : G.Dart} (_hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) 2 = W H d₀ 5 := S2.fvert_ed_two H d₀ 2

theorem ed2_ten {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (2 + (9 - 1)) = W H d₀ 2 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 2) 1
  rw [hl3] at h
  exact h.trans (S2.fvert_ed_one H d₀ 2)

/-- The corner at `y 0`: the two `F`-edges at `y 0` are `y0 p00` and `y0 p24`. -/
theorem corner_y0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) (hy : W H d₀ 3 ∈ H.ρ.faceVerts F) :
    s(W H d₀ 3, W H d₀ 6) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 3, W H d₀ 6) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) ∧
      s(W H d₀ 3, W H d₀ 14) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 3, W H d₀ 14) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) := by
  have hl1 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 0)) = 6 := hS.len6₀
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have hD1 : W H d₀ 3 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)) :=
    mem_of_InF hS (⟨2, by decide, by decide⟩ : InF 1 3)
  have hD3 : W H d₀ 3 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) :=
    mem_of_InF hS (⟨8, by decide, by decide⟩ : InF 3 3)
  have hsp1 : s(W H d₀ 0, W H d₀ 3) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) :=
    edge_mem_of_pos (d := S2.ed H d₀ 0) (j := 1) (S2.fvert_ed_one H d₀ 0) (ed0_2 hS)
  have hsp3 : s(W H d₀ 3, W H d₀ 0) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) :=
    edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 8) (ed2_8 hS) (ed2_wrap hS)
  have hsp3' : s(W H d₀ 0, W H d₀ 3) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) := by
    rw [Sym2.eq_swap]
    exact hsp3
  have hsp1' : s(W H d₀ 3, W H d₀ 0) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) := by
    rw [Sym2.eq_swap]
    exact hsp1
  -- the common edge of `F` and `f_1` at `y 0`
  obtain ⟨eA, heAF, heAD, hyA⟩ := H.ρ.exists_common_edge H.cubic (hF 1) hy hD1
  have hc := edge_at_pos H (S2.ed H d₀ 0) (k := 2) (by rw [hl1]; decide) heAD
    (by rw [ed0_2 hS]; exact hyA)
  rw [hl1, ed0_2 hS, ed0_seven hS] at hc
  have hA : s(W H d₀ 3, W H d₀ 6) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 3, W H d₀ 6) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) := by
    rcases hc with h | h
    · have e36 : eA = s(W H d₀ 3, W H d₀ 6) := h
      rw [e36] at heAF heAD
      exact ⟨heAF, heAD⟩
    · exfalso
      have e03 : eA = s(W H d₀ 0, W H d₀ 3) := h
      rw [e03] at heAF
      exact H.not_three_faces_on_edge (hF 1) (hF 3) (faces_13 hS) heAF hsp1 hsp3'
  -- the common edge of `F` and `f_3` at `y 0`
  obtain ⟨eB, heBF, heBD, hyB⟩ := H.ρ.exists_common_edge H.cubic (hF 3) hy hD3
  have hc3 := edge_at_pos H (S2.ed H d₀ 2) (k := 8) (by rw [hl3]; decide) heBD
    (by rw [ed2_8 hS]; exact hyB)
  rw [hl3, ed2_8 hS, ed2_wrap hS, ed2_wrap16 hS] at hc3
  have hB : s(W H d₀ 3, W H d₀ 14) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 3, W H d₀ 14) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) := by
    rcases hc3 with h | h
    · exfalso
      have e30 : eB = s(W H d₀ 3, W H d₀ 0) := h
      rw [e30] at heBF
      exact H.not_three_faces_on_edge (hF 3) (hF 1) (faces_13 hS).symm heBF hsp3 hsp1'
    · have e143 : eB = s(W H d₀ 14, W H d₀ 3) := h
      constructor
      · rw [Sym2.eq_swap, ← e143]
        exact heBF
      · rw [Sym2.eq_swap, ← e143]
        exact heBD
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-- The corner at `y 2`: the two `F`-edges at `y 2` are `y2 p11` and `y2 p20`. -/
theorem corner_y2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) (hy : W H d₀ 5 ∈ H.ρ.faceVerts F) :
    s(W H d₀ 5, W H d₀ 9) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 5, W H d₀ 9) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) ∧
      s(W H d₀ 5, W H d₀ 10) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 5, W H d₀ 10) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) := by
  have hl2 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 1)) = 6 := hS.len6₁
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have hD2 : W H d₀ 5 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)) :=
    mem_of_InF hS (⟨5, by decide, by decide⟩ : InF 2 5)
  have hD3 : W H d₀ 5 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) :=
    mem_of_InF hS (⟨2, by decide, by decide⟩ : InF 3 5)
  -- the spoke x2 y2 lies on f_2 and f_3
  have hsp2 : s(W H d₀ 5, W H d₀ 2) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) :=
    edge_mem_of_pos (d := S2.ed H d₀ 1) (j := 5) (ed1_5 hS) (ed1_wrap5 hS)
  have hsp3 : s(W H d₀ 2, W H d₀ 5) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) :=
    edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 1) (S2.fvert_ed_one H d₀ 2) (ed2_2 hS)
  have hsp2' : s(W H d₀ 2, W H d₀ 5) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) := by
    rw [Sym2.eq_swap]
    exact hsp2
  have hsp3' : s(W H d₀ 5, W H d₀ 2) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) := by
    rw [Sym2.eq_swap]
    exact hsp3
  -- the common edge of `F` and `f_2` at `y 2`
  obtain ⟨eA, heAF, heAD, hyA⟩ := H.ρ.exists_common_edge H.cubic (hF 2) hy hD2
  have hc := edge_at_pos H (S2.ed H d₀ 1) (k := 5) (by rw [hl2]; decide) heAD
    (by rw [ed1_5 hS]; exact hyA)
  rw [hl2, ed1_5 hS, ed1_wrap5 hS, ed1_ten hS] at hc
  have hA : s(W H d₀ 5, W H d₀ 9) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 5, W H d₀ 9) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) := by
    rcases hc with h | h
    · exfalso
      have e52 : eA = s(W H d₀ 5, W H d₀ 2) := h
      rw [e52] at heAF
      exact H.not_three_faces_on_edge (hF 2) (hF 3) (faces_23 hS) heAF hsp2 hsp3'
    · have e95 : eA = s(W H d₀ 9, W H d₀ 5) := h
      constructor
      · rw [Sym2.eq_swap, ← e95]
        exact heAF
      · rw [Sym2.eq_swap, ← e95]
        exact heAD
  -- the common edge of `F` and `f_3` at `y 2`
  obtain ⟨eB, heBF, heBD, hyB⟩ := H.ρ.exists_common_edge H.cubic (hF 3) hy hD3
  have hc3 := edge_at_pos H (S2.ed H d₀ 2) (k := 2) (by rw [hl3]; decide) heBD
    (by rw [ed2_2 hS]; exact hyB)
  rw [hl3, ed2_2 hS, ed2_ten hS] at hc3
  have hB : s(W H d₀ 5, W H d₀ 10) ∈ H.ρ.faceEdges F ∧
      s(W H d₀ 5, W H d₀ 10) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) := by
    rcases hc3 with h | h
    · have e5x : eB = s(W H d₀ 5, W H d₀ 10) := h
      constructor
      · rw [e5x] at heBF
        exact heBF
      · rw [e5x] at heBD
        exact heBD
    · exfalso
      have e25 : eB = s(W H d₀ 2, W H d₀ 5) := h
      rw [e25] at heBF
      exact H.not_three_faces_on_edge (hF 3) (hF 2) (faces_23 hS).symm heBF hsp3 hsp2'
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-! ### Part 6: the arc of a `y`-face with two `F`-neighbours, and the cases Y0 and Y2 -/

/-- Case (i) of a `y`-face: the labels of `F` are `a, b, y` only. Both orientations of the arc
from `a` to `b` (of `n + 2` vertices) with an `S`-path of total length `16` give a contradiction. -/
theorem arc_pair_contra {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face} {n : ℕ}
    (hn : H.ρ.faceLen F = n + 3) {y a b : Fin 15}
    (hy : W H d₀ y ∈ H.ρ.faceVerts F) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hEa : s(W H d₀ y, W H d₀ a) ∈ H.ρ.faceEdges F)
    (hEb : s(W H d₀ y, W H d₀ b) ∈ H.ρ.faceEdges F)
    (hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c = a ∨ c = b ∨ c = y)
    (I1 I2 : List (Fin 15))
    (hp1 : pathB669 (a :: (I1 ++ [b])) = true) (hn1 : (a :: (I1 ++ [b])).Nodup)
    (hp2 : pathB669 (b :: (I2 ++ [a])) = true) (hn2 : (b :: (I2 ++ [a])).Nodup)
    (hL1 : (n + 2) + I1.length ∈ HK.U7) (hL2 : (n + 2) + I2.length ∈ HK.U7) : False := by
  obtain ⟨d', hd', hy', hdir⟩ := y_base hS hy hn hya hyb hab hEa hEb
  have hn1' : n + 1 < H.ρ.faceLen (H.ρ.face d') := by rw [hd']; omega
  have hn2' : n + 2 < H.ρ.faceLen (H.ρ.face d') := by rw [hd']; omega
  have hT' : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d') →
      c = a ∨ c = b ∨ c = y := fun c hc => hT c (by rw [hd'] at hc; exact hc)
  rcases hdir with ⟨h0, ht⟩ | ⟨h0, ht⟩
  · exact arc_contra hS hn1' I1 hp1 hn1 h0 ht
      (free_of_trace3 d' hn2' h0 ht hy' hT') hL1
  · have hT'' : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face d') →
        c = b ∨ c = a ∨ c = y := by
      intro c hc
      rcases hT' c hc with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    exact arc_contra hS hn1' I2 hp2 hn2 h0 ht
      (free_of_trace3 d' hn2' h0 ht hy' hT'') hL2

/-- Case Y0 (blueprint 1b): there is no face `F ∉ {f, f_1, f_2, f_3}` of length `5, 6, 9` through
`y 0`. -/
theorem case_y0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hlen : H.ρ.faceLen F = 5 ∨ H.ρ.faceLen F = 6 ∨ H.ρ.faceLen F = 9)
    (hy : W H d₀ 3 ∈ H.ρ.faceVerts F) : False := by
  have hN : H.Normal F := H.normal_of_faceLen_le (by rcases hlen with h | h | h <;> omega)
  obtain ⟨hE36F, hE36D, hE314F, hE314D⟩ := corner_y0 hS hF hy
  have htr1 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 1 c → c = 3 ∨ c = 6 :=
    fun c hc hcm => sym_label hS (trace_mem hS hN (hF 1) hE36F hE36D hc hcm)
  have htr3 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 3 c → c = 3 ∨ c = 14 :=
    fun c hc hcm => sym_label hS (trace_mem hS hN (hF 3) hE314F hE314D hc hcm)
  have hnot4 : W H d₀ 4 ∉ H.ρ.faceVerts F := fun h => by
    rcases htr1 4 h (by decide) with h' | h' <;> exact absurd h' (by decide)
  have hnot5 : W H d₀ 5 ∉ H.ρ.faceVerts F := fun h => by
    rcases htr3 5 h (by decide) with h' | h' <;> exact absurd h' (by decide)
  have hnot0 : W H d₀ 0 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 0) (by decide)
  have hnot1 : W H d₀ 1 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 1) (by decide)
  have hnot2 : W H d₀ 2 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 2) (by decide)
  have hlab2 : ∀ c : Fin 15, InF 2 c → c = 2 ∨ c = 1 ∨ c = 4 ∨ c = 8 ∨ c = 9 ∨ c = 5 := by
    decide
  have hchx8 : ∀ u : Fin 15, (u = 6 ∨ u = 14) → ¬ G.Adj (W H d₀ u) (W H d₀ 8) := by
    rintro u (rfl | rfl)
    · exact chord_gen hS (by decide)
    · intro hadj
      exact chord_gen hS (by decide : ((8 : Fin 15), (14 : Fin 15)) ∈ chordPairs) hadj.symm
  have hchy9 : ∀ u : Fin 15, (u = 6 ∨ u = 14) → ¬ G.Adj (W H d₀ u) (W H d₀ 9) := by
    rintro u (rfl | rfl)
    · exact chord_gen hS (by decide)
    · intro hadj
      exact chord_gen hS (by decide : ((9 : Fin 15), (14 : Fin 15)) ∈ chordPairs) hadj.symm
  by_cases p2 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))
  · -- sub-case (ii): the trace on `f_2` is the edge `p10 p11`
    obtain ⟨w, hwF, hwD⟩ := p2
    obtain ⟨e2, he2F, he2D, hwe2⟩ := H.ρ.exists_common_edge H.cubic (hF 2) hwF hwD
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hwe2
    have hzF : z ∈ H.ρ.faceVerts F :=
      H.mem_faceVerts_of_mem_faceEdges (hz ▸ he2F) (Sym2.mem_mk_right _ _)
    have hzD : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)) :=
      H.mem_faceVerts_of_mem_faceEdges (hz ▸ he2D) (Sym2.mem_mk_right _ _)
    obtain ⟨c, rfl, hcI⟩ := vert_label hS hwD
    obtain ⟨c', rfl, hcI'⟩ := vert_label hS hzD
    have hc89 : c = 8 ∨ c = 9 := by
      rcases hlab2 c hcI with h | h | h | h | h | h
      · subst h
        exact absurd hwF hnot2
      · subst h
        exact absurd hwF hnot1
      · subst h
        exact absurd hwF hnot4
      · exact Or.inl h
      · exact Or.inr h
      · subst h
        exact absurd hwF hnot5
    have hc89' : c' = 8 ∨ c' = 9 := by
      rcases hlab2 c' hcI' with h | h | h | h | h | h
      · subst h
        exact absurd hzF hnot2
      · subst h
        exact absurd hzF hnot1
      · subst h
        exact absurd hzF hnot4
      · exact Or.inl h
      · exact Or.inr h
      · subst h
        exact absurd hzF hnot5
    have hcc' : c ≠ c' := by
      intro h
      subst h
      rw [hz] at he2F
      exact not_mem_diag he2F
    have hE89F : s(W H d₀ 8, W H d₀ 9) ∈ H.ρ.faceEdges F := by
      rcases hc89 with rfl | rfl <;> rcases hc89' with rfl | rfl
      · exact absurd rfl hcc'
      · rw [hz] at he2F
        exact he2F
      · rw [hz, Sym2.eq_swap] at he2F
        exact he2F
      · exact absurd rfl hcc'
    have hE89D : s(W H d₀ 8, W H d₀ 9) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) :=
      edge_mem_of_pos (d := S2.ed H d₀ 1) (j := 3) rfl rfl
    have hW8 : W H d₀ 8 ∈ H.ρ.faceVerts F :=
      H.mem_faceVerts_of_mem_faceEdges hE89F (Sym2.mem_mk_left _ _)
    have hW9 : W H d₀ 9 ∈ H.ρ.faceVerts F :=
      H.mem_faceVerts_of_mem_faceEdges hE89F (Sym2.mem_mk_right _ _)
    rcases hlen with h5 | h6 | h9
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y_base (n := 2) hS hy (by omega) (by decide)
        (by decide) (by decide) hE36F hE314F
      have hm : H.ρ.faceLen (H.ρ.face d') = 2 + 3 := by rw [hd']; omega
      have hu0 : H.ρ.fvert d' 0 = W H d₀ 6 ∨ H.ρ.fvert d' 0 = W H d₀ 14 :=
        hdir.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hun : H.ρ.fvert d' (2 + 1) = W H d₀ 6 ∨ H.ρ.fvert d' (2 + 1) = W H d₀ 14 :=
        hdir.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      obtain ⟨q, hqm, hq⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 8)).1
        (by rw [hd']; exact hW8)
      obtain ⟨r, hrm, hr⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 9)).1
        (by rw [hd']; exact hW9)
      exact chord_two_gen hS d' (n := 2) (Or.inl rfl) hm hu0 hun hy' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hchx8 hchy9 hq hr hqm hrm
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y_base (n := 3) hS hy (by omega) (by decide)
        (by decide) (by decide) hE36F hE314F
      have hm : H.ρ.faceLen (H.ρ.face d') = 3 + 3 := by rw [hd']; omega
      have hu0 : H.ρ.fvert d' 0 = W H d₀ 6 ∨ H.ρ.fvert d' 0 = W H d₀ 14 :=
        hdir.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hun : H.ρ.fvert d' (3 + 1) = W H d₀ 6 ∨ H.ρ.fvert d' (3 + 1) = W H d₀ 14 :=
        hdir.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      obtain ⟨q, hqm, hq⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 8)).1
        (by rw [hd']; exact hW8)
      obtain ⟨r, hrm, hr⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 9)).1
        (by rw [hd']; exact hW9)
      exact chord_two_gen hS d' (n := 3) (Or.inr rfl) hm hu0 hun hy' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hchx8 hchy9 hq hr hqm hrm
    · exact absurd (show H.FaceAdj F (H.ρ.face (Dm H d₀ 3)) from ⟨s(W H d₀ 3, W H d₀ 14), hE314F, hE314D⟩)
        (H.item23_five F (H.ρ.face (Dm H d₀ 3)) h9 hS.len9₂ (hF 3))
  · -- sub-case (i): no common vertex of `F` and `f_2`: the labels of `F` are `3, 6, 14`
    have hno2 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 2 c → False :=
      fun c hc hcm => p2 ⟨W H d₀ c, hc, mem_of_InF hS hcm⟩
    have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c = 6 ∨ c = 14 ∨ c = 3 := by
      intro c hc
      obtain ⟨m', hm'⟩ := cover_all c
      fin_cases m'
      · exact absurd hc (x_not_mem hS hF (inF0_lt3 c hm'))
      · rcases htr1 c hc hm' with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · exact (hno2 c hc hm').elim
      · rcases htr3 c hc hm' with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    rcases hlen with h5 | h6 | h9
    · exfalso
      exact arc_pair_contra hS (n := 2) (by omega) hy (by decide) (by decide) (by decide)
        hE36F hE314F hT [3, 0, 2, 1, 4, 8, 9, 5, 10, 11, 12, 13]
        [13, 12, 11, 10, 5, 9, 8, 4, 1, 2, 0, 3] (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exfalso
      exact arc_pair_contra hS (n := 3) (by omega) hy (by decide) (by decide) (by decide)
        hE36F hE314F hT [3, 0, 1, 4, 8, 9, 5, 10, 11, 12, 13]
        [13, 12, 11, 10, 5, 9, 8, 4, 1, 0, 3] (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact absurd (show H.FaceAdj F (H.ρ.face (Dm H d₀ 3)) from ⟨s(W H d₀ 3, W H d₀ 14), hE314F, hE314D⟩)
        (H.item23_five F (H.ρ.face (Dm H d₀ 3)) h9 hS.len9₂ (hF 3))


/-- Case Y2 (blueprint 1c): there is no face `F ∉ {f, f_1, f_2, f_3}` of length `5, 6, 9` through
`y 2`. -/
theorem case_y2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hlen : H.ρ.faceLen F = 5 ∨ H.ρ.faceLen F = 6 ∨ H.ρ.faceLen F = 9)
    (hy : W H d₀ 5 ∈ H.ρ.faceVerts F) : False := by
  have hN : H.Normal F := H.normal_of_faceLen_le (by rcases hlen with h | h | h <;> omega)
  obtain ⟨hE59F, hE59D, hE510F, hE510D⟩ := corner_y2 hS hF hy
  have htr2 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 2 c → c = 5 ∨ c = 9 :=
    fun c hc hcm => sym_label hS (trace_mem hS hN (hF 2) hE59F hE59D hc hcm)
  have htr3 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 3 c → c = 5 ∨ c = 10 :=
    fun c hc hcm => sym_label hS (trace_mem hS hN (hF 3) hE510F hE510D hc hcm)
  have hnot3 : W H d₀ 3 ∉ H.ρ.faceVerts F := fun h => by
    rcases htr3 3 h (by decide) with h' | h' <;> exact absurd h' (by decide)
  have hnot4 : W H d₀ 4 ∉ H.ρ.faceVerts F := fun h => by
    rcases htr2 4 h (by decide) with h' | h' <;> exact absurd h' (by decide)
  have hnot0 : W H d₀ 0 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 0) (by decide)
  have hnot1 : W H d₀ 1 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 1) (by decide)
  have hnot2 : W H d₀ 2 ∉ H.ρ.faceVerts F := x_not_mem hS hF (i := 2) (by decide)
  have hlab1 : ∀ c : Fin 15, InF 1 c → c = 1 ∨ c = 0 ∨ c = 3 ∨ c = 6 ∨ c = 7 ∨ c = 4 := by
    decide
  have hchx6 : ∀ u : Fin 15, (u = 9 ∨ u = 10) → ¬ G.Adj (W H d₀ u) (W H d₀ 6) := by
    rintro u (rfl | rfl)
    · intro hadj
      exact chord_gen hS (by decide : ((6 : Fin 15), (9 : Fin 15)) ∈ chordPairs) hadj.symm
    · intro hadj
      exact chord_gen hS (by decide : ((6 : Fin 15), (10 : Fin 15)) ∈ chordPairs) hadj.symm
  have hchx7 : ∀ u : Fin 15, (u = 9 ∨ u = 10) → ¬ G.Adj (W H d₀ u) (W H d₀ 7) := by
    rintro u (rfl | rfl)
    · intro hadj
      exact chord_gen hS (by decide : ((7 : Fin 15), (9 : Fin 15)) ∈ chordPairs) hadj.symm
    · intro hadj
      exact chord_gen hS (by decide : ((7 : Fin 15), (10 : Fin 15)) ∈ chordPairs) hadj.symm
  by_cases p1 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1))
  · -- sub-case (ii): the trace on `f_1` is the edge `p00 p01`
    obtain ⟨w, hwF, hwD⟩ := p1
    obtain ⟨e1, he1F, he1D, hwe1⟩ := H.ρ.exists_common_edge H.cubic (hF 1) hwF hwD
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hwe1
    have hzF : z ∈ H.ρ.faceVerts F :=
      H.mem_faceVerts_of_mem_faceEdges (hz ▸ he1F) (Sym2.mem_mk_right _ _)
    have hzD : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)) :=
      H.mem_faceVerts_of_mem_faceEdges (hz ▸ he1D) (Sym2.mem_mk_right _ _)
    obtain ⟨c, rfl, hcI⟩ := vert_label hS hwD
    obtain ⟨c', rfl, hcI'⟩ := vert_label hS hzD
    have hc67 : c = 6 ∨ c = 7 := by
      rcases hlab1 c hcI with h | h | h | h | h | h
      · subst h
        exact absurd hwF hnot1
      · subst h
        exact absurd hwF hnot0
      · subst h
        exact absurd hwF hnot3
      · exact Or.inl h
      · exact Or.inr h
      · subst h
        exact absurd hwF hnot4
    have hc67' : c' = 6 ∨ c' = 7 := by
      rcases hlab1 c' hcI' with h | h | h | h | h | h
      · subst h
        exact absurd hzF hnot1
      · subst h
        exact absurd hzF hnot0
      · subst h
        exact absurd hzF hnot3
      · exact Or.inl h
      · exact Or.inr h
      · subst h
        exact absurd hzF hnot4
    have hcc' : c ≠ c' := by
      intro h
      subst h
      rw [hz] at he1F
      exact not_mem_diag he1F
    have hE67F : s(W H d₀ 6, W H d₀ 7) ∈ H.ρ.faceEdges F := by
      rcases hc67 with rfl | rfl <;> rcases hc67' with rfl | rfl
      · exact absurd rfl hcc'
      · rw [hz] at he1F
        exact he1F
      · rw [hz, Sym2.eq_swap] at he1F
        exact he1F
      · exact absurd rfl hcc'
    have hW6 : W H d₀ 6 ∈ H.ρ.faceVerts F :=
      H.mem_faceVerts_of_mem_faceEdges hE67F (Sym2.mem_mk_left _ _)
    have hW7 : W H d₀ 7 ∈ H.ρ.faceVerts F :=
      H.mem_faceVerts_of_mem_faceEdges hE67F (Sym2.mem_mk_right _ _)
    rcases hlen with h5 | h6 | h9
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y_base (n := 2) hS hy (by omega) (by decide)
        (by decide) (by decide) hE59F hE510F
      have hm : H.ρ.faceLen (H.ρ.face d') = 2 + 3 := by rw [hd']; omega
      have hu0 : H.ρ.fvert d' 0 = W H d₀ 9 ∨ H.ρ.fvert d' 0 = W H d₀ 10 :=
        hdir.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hun : H.ρ.fvert d' (2 + 1) = W H d₀ 9 ∨ H.ρ.fvert d' (2 + 1) = W H d₀ 10 :=
        hdir.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      obtain ⟨q, hqm, hq⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 6)).1
        (by rw [hd']; exact hW6)
      obtain ⟨r, hrm, hr⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 7)).1
        (by rw [hd']; exact hW7)
      exact chord_two_gen hS d' (n := 2) (Or.inl rfl) hm hu0 hun hy' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hchx6 hchx7 hq hr hqm hrm
    · exfalso
      obtain ⟨d', hd', hy', hdir⟩ := y_base (n := 3) hS hy (by omega) (by decide)
        (by decide) (by decide) hE59F hE510F
      have hm : H.ρ.faceLen (H.ρ.face d') = 3 + 3 := by rw [hd']; omega
      have hu0 : H.ρ.fvert d' 0 = W H d₀ 9 ∨ H.ρ.fvert d' 0 = W H d₀ 10 :=
        hdir.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hun : H.ρ.fvert d' (3 + 1) = W H d₀ 9 ∨ H.ρ.fvert d' (3 + 1) = W H d₀ 10 :=
        hdir.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      obtain ⟨q, hqm, hq⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 6)).1
        (by rw [hd']; exact hW6)
      obtain ⟨r, hrm, hr⟩ := (H.ρ.mem_faceVerts_iff_exists d' (W H d₀ 7)).1
        (by rw [hd']; exact hW7)
      exact chord_two_gen hS d' (n := 3) (Or.inr rfl) hm hu0 hun hy' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hchx6 hchx7 hq hr hqm hrm
    · exact absurd (show H.FaceAdj F (H.ρ.face (Dm H d₀ 3)) from
        ⟨s(W H d₀ 5, W H d₀ 10), hE510F, hE510D⟩)
        (H.item23_five F (H.ρ.face (Dm H d₀ 3)) h9 hS.len9₂ (hF 3))
  · -- sub-case (i): no common vertex of `F` and `f_1`: the labels of `F` are `5, 9, 10`
    have hno1 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 1 c → False :=
      fun c hc hcm => p1 ⟨W H d₀ c, hc, mem_of_InF hS hcm⟩
    have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c = 9 ∨ c = 10 ∨ c = 5 := by
      intro c hc
      obtain ⟨m', hm'⟩ := cover_all c
      fin_cases m'
      · exact absurd hc (x_not_mem hS hF (inF0_lt3 c hm'))
      · exact (hno1 c hc hm').elim
      · rcases htr2 c hc hm' with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rcases htr3 c hc hm' with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    rcases hlen with h5 | h6 | h9
    · exfalso
      exact arc_pair_contra hS (n := 2) (by omega) hy (by decide) (by decide) (by decide)
        hE59F hE510F hT [5, 2, 0, 1, 4, 7, 6, 3, 14, 13, 12, 11]
        [11, 12, 13, 14, 3, 6, 7, 4, 1, 0, 2, 5] (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exfalso
      exact arc_pair_contra hS (n := 3) (by omega) hy (by decide) (by decide) (by decide)
        hE59F hE510F hT [5, 2, 1, 4, 7, 6, 3, 14, 13, 12, 11]
        [11, 12, 13, 14, 3, 6, 7, 4, 1, 2, 5] (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact absurd (show H.FaceAdj F (H.ρ.face (Dm H d₀ 3)) from
        ⟨s(W H d₀ 5, W H d₀ 10), hE510F, hE510D⟩)
        (H.item23_five F (H.ρ.face (Dm H d₀ 3)) h9 hS.len9₂ (hF 3))


/-! ### Part 8: case P (no `y`-vertex in `F`): generic edge-arcs and presence lemmas -/

/-- The base dart along an edge `s(x, y)` of a face: the walk runs `x, y` or `y, x` on the positions
`0, 1`. -/
theorem base_of_edge {H : HK.HKData G} {F : H.ρ.Face} {x y : V}
    (he : s(x, y) ∈ H.ρ.faceEdges F) :
    ∃ e : G.Dart, H.ρ.face e = F ∧
      ((H.ρ.fvert e 0 = x ∧ H.ρ.fvert e 1 = y) ∨ (H.ρ.fvert e 0 = y ∧ H.ρ.fvert e 1 = x)) := by
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep F
  have hF : H.ρ.face e₀ = F := he₀
  subst hF
  obtain ⟨j, hj, hje⟩ := (H.ρ.mem_faceEdges_iff_exists e₀ _).1 he
  refine ⟨H.ρ.fdart e₀ j, H.ρ.face_fdart e₀ j, ?_⟩
  have hs : s(H.ρ.fvert e₀ j, H.ρ.fvert e₀ (j + 1)) = s(x, y) := by
    rw [← H.ρ.edge_fdart]
    exact hje
  simp only [fvert_fdart' H.ρ e₀ j, Nat.add_zero]
  exact Sym2.eq_iff.1 hs

/-- The arc of `F` from `W v` to `W u` along the walk of the base dart `fdart e 1` (the long way
around the face, avoiding the edge `u v`), with the `S`-path closing it. -/
theorem edge_cycle_contra {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face} {n : ℕ}
    (hm : H.ρ.faceLen F = n + 2) {u v : Fin 15}
    (hE : s(W H d₀ u, W H d₀ v) ∈ H.ρ.faceEdges F)
    (Tf : List (Fin 15)) (hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c ∈ Tf)
    (I I' : List (Fin 15)) (hI : ∀ c ∈ I, c ∉ Tf) (hI' : ∀ c ∈ I', c ∉ Tf)
    (hp : pathB669 (u :: (I ++ [v])) = true) (hpn : (u :: (I ++ [v])).Nodup)
    (hp' : pathB669 (v :: (I' ++ [u])) = true) (hpn' : (v :: (I' ++ [u])).Nodup)
    (hL : (n + 2) + I.length ∈ HK.U7) (hL' : (n + 2) + I'.length ∈ HK.U7) : False := by
  obtain ⟨e, he, hdir⟩ := base_of_edge hE
  have hme : H.ρ.faceLen (H.ρ.face e) = n + 2 := by rw [he]; exact hm
  have hd' : H.ρ.face (H.ρ.fdart e 1) = F := (H.ρ.face_fdart e 1).trans he
  have hend : H.ρ.fvert (H.ρ.fdart e 1) (n + 1) = H.ρ.fvert e 0 := by
    rw [fvert_fdart' H.ρ e 1]
    have h1 : 1 + (n + 1) = n + 2 := by omega
    rw [h1, ← hme, H.ρ.fvert_faceLen]
  have hstart : H.ρ.fvert (H.ρ.fdart e 1) 0 = H.ρ.fvert e 1 := by
    rw [fvert_fdart' H.ρ e 1]
  have hn1 : n + 1 < H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 1)) := by rw [hd']; omega
  have hfree : ∀ (Tf' : List (Fin 15)) (I0 : List (Fin 15)),
      (∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c ∈ Tf') → (∀ c ∈ I0, c ∉ Tf') →
      ∀ c ∈ I0, ∀ k, 1 ≤ k → k ≤ n → W H d₀ c ≠ H.ρ.fvert (H.ρ.fdart e 1) k := by
    intro Tf' I0 hT0 hI0 c hc k hk1 hkn heq
    have hmem : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart e 1)) := by
      rw [heq, H.ρ.mem_faceVerts_iff_exists]
      exact ⟨k, by omega, rfl⟩
    rw [hd'] at hmem
    exact hI0 c hc (hT0 c hmem)
  rcases hdir with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · -- the arc runs from `W v` (position 0 of the base dart) to `W u`
    have hs : H.ρ.fvert (H.ρ.fdart e 1) 0 = W H d₀ v := by rw [hstart, h1]
    have ht : H.ρ.fvert (H.ρ.fdart e 1) (n + 1) = W H d₀ u := by rw [hend, h0]
    obtain ⟨l, hl, hlen⟩ := face_arc_cycle hS (H.ρ.fdart e 1) hn1 I' (pathB669_spec _ hp') hpn'
      hs ht (hfree Tf I' hT hI') (by
        unfold HK.U7 at hL'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL'
        omega)
    exact H.noU7 l hl (by rw [hlen]; exact hL')
  · -- the arc runs from `W u` to `W v`
    have hs : H.ρ.fvert (H.ρ.fdart e 1) 0 = W H d₀ u := by rw [hstart, h1]
    have ht : H.ρ.fvert (H.ρ.fdart e 1) (n + 1) = W H d₀ v := by rw [hend, h0]
    obtain ⟨l, hl, hlen⟩ := face_arc_cycle hS (H.ρ.fdart e 1) hn1 I (pathB669_spec _ hp)
      hpn hs ht (hfree Tf I hT hI) (by
        unfold HK.U7 at hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        omega)
    exact H.noU7 l hl (by rw [hlen]; exact hL)


/-! ### Part 9: presence of the trace on `f_1`, `f_2`, `f_3` (case P) -/

theorem inF1_cases : ∀ c : Fin 15, InF 1 c → c = 1 ∨ c = 0 ∨ c = 3 ∨ c = 6 ∨ c = 7 ∨ c = 4 := by
  decide

theorem inF2_cases : ∀ c : Fin 15, InF 2 c → c = 2 ∨ c = 1 ∨ c = 4 ∨ c = 8 ∨ c = 9 ∨ c = 5 := by
  decide

theorem inF3_cases : ∀ c : Fin 15, InF 3 c → c = 0 ∨ c = 2 ∨ c = 5 ∨ c = 3 ∨
    (10 ≤ c.val ∧ c.val ≤ 14) := by
  decide

theorem p3_cases : ∀ c : Fin 15, 10 ≤ c.val → c.val ≤ 14 →
    c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 := by
  decide

theorem ed2_11 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (3 + (9 - 1)) = W H d₀ 5 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 2) 2
  rw [hl3] at h
  exact h.trans (S2.fvert_ed_two H d₀ 2)

theorem ed2_12 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (4 + (9 - 1)) = W H d₀ 10 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 2) 3
  rw [hl3] at h
  exact h

theorem ed2_13 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (5 + (9 - 1)) = W H d₀ 11 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 2) 4
  rw [hl3] at h
  exact h

theorem ed2_14 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (6 + (9 - 1)) = W H d₀ 12 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 2) 5
  rw [hl3] at h
  exact h

theorem ed2_15 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) :
    H.ρ.fvert (S2.ed H d₀ 2) (7 + (9 - 1)) = W H d₀ 13 := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have h := H.ρ.fvert_add_faceLen (S2.ed H d₀ 2) 6
  rw [hl3] at h
  exact h

/-- An edge of `f_3` between two of the labels `10, …, 14` is one of the four consecutive pairs. -/
theorem f3_pair {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {c z : Fin 15}
    (hc : c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (hzr : 10 ≤ z.val ∧ z.val ≤ 14) (hcz : c ≠ z)
    (he : s(W H d₀ c, W H d₀ z) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3))) :
    s(W H d₀ c, W H d₀ z) = s(W H d₀ 10, W H d₀ 11) ∨
      s(W H d₀ c, W H d₀ z) = s(W H d₀ 11, W H d₀ 12) ∨
      s(W H d₀ c, W H d₀ z) = s(W H d₀ 12, W H d₀ 13) ∨
      s(W H d₀ c, W H d₀ z) = s(W H d₀ 13, W H d₀ 14) := by
  have hl3 : H.ρ.faceLen (H.ρ.face (S2.ed H d₀ 2)) = 9 := hS.len9₂
  have hzc : z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 := p3_cases z hzr.1 hzr.2
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- c = 10 (position 3): the neighbours are `11` and `5`
    have hA := edge_at_pos H (S2.ed H d₀ 2) (k := 3) (by rw [hl3]; decide) he
      (Sym2.mem_mk_left _ _)
    rw [hl3] at hA
    rcases hA with h | h
    · exact Or.inl h
    · exfalso
      have hzW : W H d₀ z ∈ s(W H d₀ 10, W H d₀ z) := Sym2.mem_mk_right _ _
      rw [h, ed2_11 hS] at hzW
      rcases Sym2.mem_iff.1 hzW with h' | h'
      · exact hz5 (W_injective hS h')
      · have h10 : W H d₀ z = W H d₀ 10 := h'
        exact hcz (W_injective hS h10).symm
  · -- c = 11 (position 4): the neighbours are `12` and `10`
    have hA := edge_at_pos H (S2.ed H d₀ 2) (k := 4) (by rw [hl3]; decide) he
      (Sym2.mem_mk_left _ _)
    rw [hl3] at hA
    rcases hA with h | h
    · exact Or.inr (Or.inl h)
    · rw [ed2_12 hS] at h
      exact Or.inl h
  · -- c = 12 (position 5): the neighbours are `13` and `11`
    have hA := edge_at_pos H (S2.ed H d₀ 2) (k := 5) (by rw [hl3]; decide) he
      (Sym2.mem_mk_left _ _)
    rw [hl3] at hA
    rcases hA with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [ed2_13 hS] at h
      exact Or.inr (Or.inl h)
  · -- c = 13 (position 6): the neighbours are `14` and `12`
    have hA := edge_at_pos H (S2.ed H d₀ 2) (k := 6) (by rw [hl3]; decide) he
      (Sym2.mem_mk_left _ _)
    rw [hl3] at hA
    rcases hA with h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · rw [ed2_14 hS] at h
      exact Or.inr (Or.inr (Or.inl h))
  · -- c = 14 (position 7): the neighbours are `3` (excluded) and `13`
    have hA := edge_at_pos H (S2.ed H d₀ 2) (k := 7) (by rw [hl3]; decide) he
      (Sym2.mem_mk_left _ _)
    rw [hl3] at hA
    rcases hA with h | h
    · exfalso
      have hzW : W H d₀ z ∈ s(W H d₀ 14, W H d₀ z) := Sym2.mem_mk_right _ _
      rw [h] at hzW
      rcases Sym2.mem_iff.1 hzW with h' | h'
      · have h14 : W H d₀ z = W H d₀ 14 := h'
        exact hcz (W_injective hS h14).symm
      · have h3 : W H d₀ z = W H d₀ 3 := h'.trans (ed2_8 hS)
        exact hz3 (W_injective hS h3)
    · rw [ed2_15 hS] at h
      exact Or.inr (Or.inr (Or.inr h))

/-- The trace of `F` on a face pair: the labels `a, b` are the only ones of `f_3` on `F` through the
common edge `s(a, b)`. -/
theorem trace_pair {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hN : H.Normal F) {m : Fin 4} (hFm : F ≠ H.ρ.face (Dm H d₀ m)) {a b : Fin 15}
    (hE : s(W H d₀ a, W H d₀ b) ∈ H.ρ.faceEdges F)
    (hD : s(W H d₀ a, W H d₀ b) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ m))) :
    ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF m c → c = a ∨ c = b :=
  fun _ hc hcm => sym_label hS (trace_mem hS hN hFm hE hD hc hcm)

/-- Presence on `f_1`: a common vertex of `F` and `f_1` forces the edge `p00 p01` on `F`. -/
theorem present1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) (hN : H.Normal F)
    (hy3 : W H d₀ 3 ∉ H.ρ.faceVerts F) (hy4 : W H d₀ 4 ∉ H.ρ.faceVerts F)
    (hw : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1))) :
    s(W H d₀ 6, W H d₀ 7) ∈ H.ρ.faceEdges F ∧
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 1 c → c = 6 ∨ c = 7 := by
  obtain ⟨w, hwF, hwD⟩ := hw
  obtain ⟨e1, he1F, he1D, hwe1⟩ := H.ρ.exists_common_edge H.cubic (hF 1) hwF hwD
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hwe1
  have hzF : z ∈ H.ρ.faceVerts F :=
    H.mem_faceVerts_of_mem_faceEdges (hz ▸ he1F) (Sym2.mem_mk_right _ _)
  have hzD : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)) :=
    H.mem_faceVerts_of_mem_faceEdges (hz ▸ he1D) (Sym2.mem_mk_right _ _)
  obtain ⟨c, rfl, hcI⟩ := vert_label hS hwD
  obtain ⟨c', rfl, hcI'⟩ := vert_label hS hzD
  have hlab : ∀ d : Fin 15, InF 1 d → W H d₀ d ∈ H.ρ.faceVerts F → d = 6 ∨ d = 7 := by
    intro d hdI hdF
    rcases inF1_cases d hdI with h | h | h | h | h | h
    · subst h
      exact absurd hdF (x_not_mem hS hF (i := 1) (by decide))
    · subst h
      exact absurd hdF (x_not_mem hS hF (i := 0) (by decide))
    · subst h
      exact absurd hdF hy3
    · exact Or.inl h
    · exact Or.inr h
    · subst h
      exact absurd hdF hy4
  have hc := hlab c hcI hwF
  have hc' := hlab c' hcI' hzF
  have hcc' : c ≠ c' := by
    intro h
    subst h
    rw [hz] at he1F
    exact not_mem_diag he1F
  have hE : s(W H d₀ 6, W H d₀ 7) ∈ H.ρ.faceEdges F := by
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact absurd rfl hcc'
    · rw [hz] at he1F
      exact he1F
    · rw [hz, Sym2.eq_swap] at he1F
      exact he1F
    · exact absurd rfl hcc'
  have hD : s(W H d₀ 6, W H d₀ 7) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 1)) :=
    edge_mem_of_pos (d := S2.ed H d₀ 0) (j := 3) rfl rfl
  exact ⟨hE, fun d hd hdI => sym_label hS (trace_mem hS hN (hF 1) hE hD hd hdI)⟩

/-- Presence on `f_2`: a common vertex of `F` and `f_2` forces the edge `p10 p11` on `F`. -/
theorem present2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) (hN : H.Normal F)
    (hy4 : W H d₀ 4 ∉ H.ρ.faceVerts F) (hy5 : W H d₀ 5 ∉ H.ρ.faceVerts F)
    (hw : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))) :
    s(W H d₀ 8, W H d₀ 9) ∈ H.ρ.faceEdges F ∧
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 2 c → c = 8 ∨ c = 9 := by
  obtain ⟨w, hwF, hwD⟩ := hw
  obtain ⟨e2, he2F, he2D, hwe2⟩ := H.ρ.exists_common_edge H.cubic (hF 2) hwF hwD
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hwe2
  have hzF : z ∈ H.ρ.faceVerts F :=
    H.mem_faceVerts_of_mem_faceEdges (hz ▸ he2F) (Sym2.mem_mk_right _ _)
  have hzD : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)) :=
    H.mem_faceVerts_of_mem_faceEdges (hz ▸ he2D) (Sym2.mem_mk_right _ _)
  obtain ⟨c, rfl, hcI⟩ := vert_label hS hwD
  obtain ⟨c', rfl, hcI'⟩ := vert_label hS hzD
  have hlab : ∀ d : Fin 15, InF 2 d → W H d₀ d ∈ H.ρ.faceVerts F → d = 8 ∨ d = 9 := by
    intro d hdI hdF
    rcases inF2_cases d hdI with h | h | h | h | h | h
    · subst h
      exact absurd hdF (x_not_mem hS hF (i := 2) (by decide))
    · subst h
      exact absurd hdF (x_not_mem hS hF (i := 1) (by decide))
    · subst h
      exact absurd hdF hy4
    · exact Or.inl h
    · exact Or.inr h
    · subst h
      exact absurd hdF hy5
  have hc := hlab c hcI hwF
  have hc' := hlab c' hcI' hzF
  have hcc' : c ≠ c' := by
    intro h
    subst h
    rw [hz] at he2F
    exact not_mem_diag he2F
  have hE : s(W H d₀ 8, W H d₀ 9) ∈ H.ρ.faceEdges F := by
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact absurd rfl hcc'
    · rw [hz] at he2F
      exact he2F
    · rw [hz, Sym2.eq_swap] at he2F
      exact he2F
    · exact absurd rfl hcc'
  have hD : s(W H d₀ 8, W H d₀ 9) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 2)) :=
    edge_mem_of_pos (d := S2.ed H d₀ 1) (j := 3) rfl rfl
  exact ⟨hE, fun d hd hdI => sym_label hS (trace_mem hS hN (hF 2) hE hD hd hdI)⟩

/-- Presence on `f_3`: a common vertex of `F` and `f_3` forces one of the four consecutive pairs of
`p2`-labels on `F`, and then the trace of `F` on `f_3` is that pair. -/
theorem present3 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) (hN : H.Normal F)
    (hy0 : W H d₀ 0 ∉ H.ρ.faceVerts F) (hy2 : W H d₀ 2 ∉ H.ρ.faceVerts F)
    (hy3 : W H d₀ 3 ∉ H.ρ.faceVerts F) (hy5 : W H d₀ 5 ∉ H.ρ.faceVerts F)
    (hw : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))) :
    (s(W H d₀ 10, W H d₀ 11) ∈ H.ρ.faceEdges F ∧
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 3 c → c = 10 ∨ c = 11) ∨
    (s(W H d₀ 11, W H d₀ 12) ∈ H.ρ.faceEdges F ∧
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 3 c → c = 11 ∨ c = 12) ∨
    (s(W H d₀ 12, W H d₀ 13) ∈ H.ρ.faceEdges F ∧
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 3 c → c = 12 ∨ c = 13) ∨
    (s(W H d₀ 13, W H d₀ 14) ∈ H.ρ.faceEdges F ∧
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 3 c → c = 13 ∨ c = 14) := by
  obtain ⟨w, hwF, hwD⟩ := hw
  obtain ⟨e3, he3F, he3D, hwe3⟩ := H.ρ.exists_common_edge H.cubic (hF 3) hwF hwD
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hwe3
  have hzF : z ∈ H.ρ.faceVerts F :=
    H.mem_faceVerts_of_mem_faceEdges (hz ▸ he3F) (Sym2.mem_mk_right _ _)
  have hzD : z ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) :=
    H.mem_faceVerts_of_mem_faceEdges (hz ▸ he3D) (Sym2.mem_mk_right _ _)
  obtain ⟨c, rfl, hcI⟩ := vert_label hS hwD
  obtain ⟨c', rfl, hcI'⟩ := vert_label hS hzD
  have hlab : ∀ d : Fin 15, InF 3 d → W H d₀ d ∈ H.ρ.faceVerts F → 10 ≤ d.val ∧ d.val ≤ 14 := by
    intro d hdI hdF
    rcases inF3_cases d hdI with h | h | h | h | h
    · subst h
      exact absurd hdF hy0
    · subst h
      exact absurd hdF hy2
    · subst h
      exact absurd hdF hy5
    · subst h
      exact absurd hdF hy3
    · exact h
  have hc := hlab c hcI hwF
  have hc' := hlab c' hcI' hzF
  have hcc' : c ≠ c' := by
    intro h
    subst h
    rw [hz] at he3F
    exact not_mem_diag he3F
  have hc'3 : c' ≠ 3 := fun h => by
    subst h
    exact absurd hc'.1 (by decide)
  have hc'5 : c' ≠ 5 := fun h => by
    subst h
    exact absurd hc'.1 (by decide)
  have hcz := p3_cases c hc.1 hc.2
  rw [hz] at he3F he3D
  have hpair := f3_pair hS hcz hc'3 hc'5 hc' hcc' he3D
  rcases hpair with h | h | h | h
  · left
    rw [h] at he3F
    exact ⟨he3F, fun d hd hdI => trace_pair hS hN (hF 3) he3F
      (edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 3) rfl rfl) d hd hdI⟩
  · right; left
    rw [h] at he3F
    exact ⟨he3F, fun d hd hdI => trace_pair hS hN (hF 3) he3F
      (edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 4) rfl rfl) d hd hdI⟩
  · right; right; left
    rw [h] at he3F
    exact ⟨he3F, fun d hd hdI => trace_pair hS hN (hF 3) he3F
      (edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 5) rfl rfl) d hd hdI⟩
  · right; right; right
    rw [h] at he3F
    exact ⟨he3F, fun d hd hdI => trace_pair hS hN (hF 3) he3F
      (edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 6) rfl rfl) d hd hdI⟩


/-! ### Part 10: generic lemmas for case P (periodic positions, arcs at a position, covers) -/

theorem fvert_add_mul' {H : HK.HKData G} (e : G.Dart) (j : ℕ) (q : ℕ) :
    H.ρ.fvert e (j + H.ρ.faceLen (H.ρ.face e) * q) = H.ρ.fvert e j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := H.ρ.fvert_add_faceLen e (j + H.ρ.faceLen (H.ρ.face e) * q)
    rw [show j + H.ρ.faceLen (H.ρ.face e) * (q + 1) =
      j + H.ρ.faceLen (H.ρ.face e) * q + H.ρ.faceLen (H.ρ.face e) by ring, h, ih]

/-- The vertices of a face are periodic: `fvert e k = fvert e (k % length)`. -/
theorem fvert_mod' {H : HK.HKData G} (e : G.Dart) (k : ℕ) :
    H.ρ.fvert e k = H.ρ.fvert e (k % H.ρ.faceLen (H.ρ.face e)) := by
  conv_lhs => rw [← Nat.mod_add_div k (H.ρ.faceLen (H.ρ.face e))]
  rw [fvert_add_mul' e (k % H.ρ.faceLen (H.ρ.face e)) (k / H.ρ.faceLen (H.ρ.face e))]

/-- An arc of a `9`-face from the position `s` to the position `t` (the walk of `e`), closed by an
`S`-path whose inner labels avoid the trace `TF`: a cycle of length `(n + 2) + |I|`. -/
theorem arc_at_pos {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    {e : G.Dart} (he : H.ρ.face e = F) (hm : H.ρ.faceLen F = 9)
    {s t n : ℕ} (hst : (s + n + 1) % 9 = t) (hn : n + 1 < 9) {x y : Fin 15}
    (hx : H.ρ.fvert e s = W H d₀ x) (hy : H.ρ.fvert e t = W H d₀ y)
    (TF : List (Fin 15)) (hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c ∈ TF)
    (I : List (Fin 15)) (hI : ∀ c ∈ I, c ∉ TF)
    (hp : pathB669 (x :: (I ++ [y])) = true) (hpn : (x :: (I ++ [y])).Nodup)
    (hL : (n + 2) + I.length ∈ HK.U7) : False := by
  have hme : H.ρ.faceLen (H.ρ.face e) = 9 := by rw [he]; exact hm
  have hd' : H.ρ.face (H.ρ.fdart e s) = F := (H.ρ.face_fdart e s).trans he
  have hn' : n + 1 < H.ρ.faceLen (H.ρ.face (H.ρ.fdart e s)) := by rw [hd', hm]; omega
  have hs : H.ρ.fvert (H.ρ.fdart e s) 0 = W H d₀ x := by
    rw [fvert_fdart' H.ρ e s, Nat.add_zero]
    exact hx
  have ht : H.ρ.fvert (H.ρ.fdart e s) (n + 1) = W H d₀ y := by
    rw [fvert_fdart' H.ρ e s, fvert_mod' e (s + (n + 1)), hme,
      show s + (n + 1) = s + n + 1 by omega, hst]
    exact hy
  have hfree : ∀ c ∈ I, ∀ k, 1 ≤ k → k ≤ n → W H d₀ c ≠ H.ρ.fvert (H.ρ.fdart e s) k := by
    intro c hc k hk1 hkn heq
    have hmem : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart e s)) := by
      rw [heq, H.ρ.mem_faceVerts_iff_exists]
      exact ⟨k, by omega, rfl⟩
    rw [hd'] at hmem
    exact hI c hc (hT c hmem)
  have hlen3 : 3 ≤ (n + 2) + I.length := by
    unfold HK.U7 at hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    omega
  obtain ⟨l, hl, hlen⟩ := face_arc_cycle hS (H.ρ.fdart e s) hn' I (pathB669_spec _ hp) hpn
    hs ht hfree hlen3
  exact H.noU7 l hl (by rw [hlen]; exact hL)

/-- Trace cover: a vertex of `F` is a label of one of the four faces of the setup; the label lists
of the faces give the trace bound. -/
theorem trace_cover {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) (L1 L2 L3 : List (Fin 15))
    (t1 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 1 c → c ∈ L1)
    (t2 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 2 c → c ∈ L2)
    (t3 : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 3 c → c ∈ L3) :
    ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c ∈ L1 ++ L2 ++ L3 := by
  intro c hc
  obtain ⟨m', hm'⟩ := cover_all c
  fin_cases m'
  · exact absurd hc (x_not_mem hS hF (inF0_lt3 c hm'))
  · exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (t1 c hc hm'))))
  · exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (t2 c hc hm'))))
  · exact List.mem_append.2 (Or.inr (t3 c hc hm'))

/-- A pair of labels `a, b` gives the list `[a, b]` containing the labels of a trace. -/
theorem mem_of_or2 {c a b : Fin 15} (h : c = a ∨ c = b) : c ∈ ([a, b] : List (Fin 15)) := by
  rcases h with rfl | rfl <;> simp

/-- The `9`-face `F` shares an edge with the `9`-face `f_3`: contradiction (blueprint H'11). -/
theorem h9_contra {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) (hm : H.ρ.faceLen F = 9) {e : Sym2 V}
    (hE : e ∈ H.ρ.faceEdges F) (hD : e ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3))) : False :=
  absurd (show H.FaceAdj F (H.ρ.face (Dm H d₀ 3)) from ⟨e, hE, hD⟩)
    (H.item23_five F (H.ρ.face (Dm H d₀ 3)) hm hS.len9₂ (hF 3))

/-- The chord lemma for the labels `6`, `7` against `8`, `9`, `10, …, 14`. -/
theorem chord_67 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {u y : Fin 15}
    (hu : u = 6 ∨ u = 7) (hy : y = 8 ∨ y = 9 ∨ (10 ≤ y.val ∧ y.val ≤ 14)) :
    ¬ G.Adj (W H d₀ u) (W H d₀ y) := by
  rcases hy with rfl | rfl | hy
  · rcases hu with rfl | rfl
    · exact chord_gen hS (by decide)
    · exact chord_gen hS (by decide)
  · rcases hu with rfl | rfl
    · exact chord_gen hS (by decide)
    · exact chord_gen hS (by decide)
  · rcases hu with rfl | rfl
    · exact chord_p2 hS (by decide) hy
    · exact chord_p2 hS (by decide) hy

/-- A label at position `2` of a base dart whose position `1` is `6` or `7` is a chord. -/
theorem chord_at_two {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {e : G.Dart}
    (h1 : H.ρ.fvert e 1 = W H d₀ 6 ∨ H.ρ.fvert e 1 = W H d₀ 7) {y : Fin 15}
    (hy : y = 8 ∨ y = 9 ∨ (10 ≤ y.val ∧ y.val ≤ 14)) (hpy : H.ρ.fvert e 2 = W H d₀ y) : False := by
  have hadj : G.Adj (H.ρ.fvert e 1) (H.ρ.fvert e 2) := H.ρ.adj_fvert_succ e 1
  rw [hpy] at hadj
  rcases h1 with h | h
  · rw [h] at hadj
    exact chord_67 hS (u := 6) (by decide) hy hadj
  · rw [h] at hadj
    exact chord_67 hS (u := 7) (by decide) hy hadj

/-- Three edges of the trace on `F` in a face of length `5` or `6` (labels `8, 9, x1, x2` at distinct
positions `2 … m − 1` of the base dart along the edge `6 7`): a chord. -/
theorem three_edge_gen {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (_hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m)) {n : ℕ} (hm : H.ρ.faceLen F = n + 2)
    (hn : n = 3 ∨ n = 4) {x1 x2 : Fin 15} (hx1 : 10 ≤ x1.val ∧ x1.val ≤ 14)
    (hx2 : 10 ≤ x2.val ∧ x2.val ≤ 14) (hx12 : x1 ≠ x2)
    (hE1 : s(W H d₀ 6, W H d₀ 7) ∈ H.ρ.faceEdges F)
    (h8 : W H d₀ 8 ∈ H.ρ.faceVerts F) (h9 : W H d₀ 9 ∈ H.ρ.faceVerts F)
    (hW1 : W H d₀ x1 ∈ H.ρ.faceVerts F) (hW2 : W H d₀ x2 ∈ H.ρ.faceVerts F) : False := by
  obtain ⟨e, he, hdir⟩ := base_of_edge hE1
  have hme : H.ρ.faceLen (H.ρ.face e) = n + 2 := by rw [he]; exact hm
  have hpos : ∀ y : Fin 15, W H d₀ y ∈ H.ρ.faceVerts F →
      ∃ p, p < n + 2 ∧ H.ρ.fvert e p = W H d₀ y := by
    intro y hy
    rw [← he] at hy
    obtain ⟨p, hp, hpv⟩ := (H.ρ.mem_faceVerts_iff_exists e (W H d₀ y)).1 hy
    exact ⟨p, by omega, hpv⟩
  have h1' : H.ρ.fvert e 1 = W H d₀ 6 ∨ H.ρ.fvert e 1 = W H d₀ 7 :=
    hdir.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have h0' : H.ρ.fvert e 0 = W H d₀ 6 ∨ H.ρ.fvert e 0 = W H d₀ 7 :=
    hdir.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  -- the labels `8, 9, x1, x2` are not `6, 7`
  have hy67 : ∀ y : Fin 15, (y = 8 ∨ y = 9 ∨ (10 ≤ y.val ∧ y.val ≤ 14)) → y ≠ 6 ∧ y ≠ 7 := by
    decide
  have hyc : ∀ y : Fin 15, (y = 8 ∨ y = 9 ∨ (10 ≤ y.val ∧ y.val ≤ 14)) →
      ∀ p, H.ρ.fvert e p = W H d₀ y → 2 ≤ p := by
    intro y hy p hpy
    by_contra hcon
    have hp01 : p = 0 ∨ p = 1 := by omega
    rcases hp01 with rfl | rfl
    · rcases h0' with h | h
      · exact (hy67 y hy).1 (W_injective hS (hpy.symm.trans h))
      · exact (hy67 y hy).2 (W_injective hS (hpy.symm.trans h))
    · rcases h1' with h | h
      · exact (hy67 y hy).1 (W_injective hS (hpy.symm.trans h))
      · exact (hy67 y hy).2 (W_injective hS (hpy.symm.trans h))
  obtain ⟨p8, hp8b, hp8⟩ := hpos 8 h8
  obtain ⟨p9, hp9b, hp9⟩ := hpos 9 h9
  obtain ⟨p1, hp1b, hp1⟩ := hpos x1 hW1
  obtain ⟨p2, hp2b, hp2⟩ := hpos x2 hW2
  have hd : ∀ (y z : Fin 15) (p q : ℕ), y ≠ z → H.ρ.fvert e p = W H d₀ y →
      H.ρ.fvert e q = W H d₀ z → p ≠ q := by
    intro y z p q hyz hpy hqz hpq
    subst hpq
    exact hyz (W_injective hS (hpy.symm.trans hqz))
  have hy8 : (8 : Fin 15) ≠ 9 := by decide
  have hy8x1 : (8 : Fin 15) ≠ x1 := by
    intro h
    rw [← h] at hx1
    exact absurd hx1.1 (by decide)
  have hy9x1 : (9 : Fin 15) ≠ x1 := by
    intro h
    rw [← h] at hx1
    exact absurd hx1.1 (by decide)
  have hy8x2 : (8 : Fin 15) ≠ x2 := by
    intro h
    rw [← h] at hx2
    exact absurd hx2.1 (by decide)
  have hy9x2 : (9 : Fin 15) ≠ x2 := by
    intro h
    rw [← h] at hx2
    exact absurd hx2.1 (by decide)
  have d89 := hd 8 9 p8 p9 hy8 hp8 hp9
  have d81 := hd 8 x1 p8 p1 hy8x1 hp8 hp1
  have d82 := hd 8 x2 p8 p2 hy8x2 hp8 hp2
  have d91 := hd 9 x1 p9 p1 hy9x1 hp9 hp1
  have d92 := hd 9 x2 p9 p2 hy9x2 hp9 hp2
  have d12 := hd x1 x2 p1 p2 hx12 hp1 hp2
  have c8 := hyc 8 (Or.inl rfl) p8 hp8
  have c9 := hyc 9 (Or.inr (Or.inl rfl)) p9 hp9
  have c1 := hyc x1 (Or.inr (Or.inr hx1)) p1 hp1
  have c2 := hyc x2 (Or.inr (Or.inr hx2)) p2 hp2
  rcases hn with rfl | rfl
  · omega
  · have key : p8 = 2 ∨ p9 = 2 ∨ p1 = 2 ∨ p2 = 2 := by omega
    rcases key with h | h | h | h
    · subst h
      exact chord_at_two hS h1' (Or.inl rfl) hp8
    · subst h
      exact chord_at_two hS h1' (Or.inr (Or.inl rfl)) hp9
    · subst h
      exact chord_at_two hS h1' (Or.inr (Or.inr hx1)) hp1
    · subst h
      exact chord_at_two hS h1' (Or.inr (Or.inr hx2)) hp2


/-! ### Part 11: case P (presence patterns, cycle leaves, the two-edge case on a `9`-face) -/

/-- An edge `s(W u, W v)` of `F` with trace `Tf` and an `S`-path `I` from `u` to `v` whose inner
labels avoid `Tf`. The reversed path closes the other orientation of the face. Both cycles have
length `(n + 2) + |I|`, which lies in `U7`: contradiction. -/
theorem leaf_edge {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face} {n : ℕ}
    (hm : H.ρ.faceLen F = n + 2) {u v : Fin 15}
    (hE : s(W H d₀ u, W H d₀ v) ∈ H.ρ.faceEdges F)
    (Tf : List (Fin 15)) (hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c ∈ Tf)
    (I : List (Fin 15)) (hI : ∀ c ∈ I, c ∉ Tf)
    (hp : pathB669 (u :: (I ++ [v])) = true) (hpn : (u :: (I ++ [v])).Nodup)
    (hp' : pathB669 (v :: (I.reverse ++ [u])) = true)
    (hpn' : (v :: (I.reverse ++ [u])).Nodup)
    (hL : (n + 2) + I.length ∈ HK.U7) : False :=
  edge_cycle_contra hS hm hE Tf hT I I.reverse hI (fun c hc => hI c (List.mem_reverse.1 hc))
    hp hpn hp' hpn' hL (by rw [List.length_reverse]; exact hL)

/-- A position of the walk of `e` that carries `6` or `7` does not carry `8` or `9`. -/
theorem not_both_67_89 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {e : G.Dart} {k : ℕ}
    (hk : H.ρ.fvert e k = W H d₀ 6 ∨ H.ρ.fvert e k = W H d₀ 7) {y : Fin 15}
    (hy : y = 8 ∨ y = 9) (hky : H.ρ.fvert e k = W H d₀ y) : False := by
  rcases hk with h | h <;> rw [h] at hky <;> rcases hy with rfl | rfl <;>
    exact absurd (W_injective hS hky) (by decide)

/-- Position `8` is adjacent to position `0`: a chord to the `6 7` edge. -/
theorem chord_end {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {e : G.Dart}
    (h0 : H.ρ.fvert e 0 = W H d₀ 6 ∨ H.ρ.fvert e 0 = W H d₀ 7) {y : Fin 15}
    (hy : y = 8 ∨ y = 9 ∨ (10 ≤ y.val ∧ y.val ≤ 14)) (hpy : H.ρ.fvert e 8 = W H d₀ y)
    (hadj : G.Adj (H.ρ.fvert e 8) (H.ρ.fvert e 0)) : False := by
  rw [hpy] at hadj
  rcases h0 with h | h
  · rw [h] at hadj
    exact chord_67 hS (u := 6) (by decide) hy hadj.symm
  · rw [h] at hadj
    exact chord_67 hS (u := 7) (by decide) hy hadj.symm

/-- Traces `6 7` and `8 9` on a `9`-face `F` and no other labelled vertex of `F`. The edge `8 9`
sits at the positions `j, j + 1` of the walk of `e` (where `6, 7` sit at `0, 1`), and `j` lies in
`2 … 7`. Positions `2` and `7` are chords. For `j = 3 … 6` the arcs of `c9b.json` close the
cycle (16 configurations: `j`, the label at `j`, the label at `1`). -/
theorem two_edge_9 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hm : H.ρ.faceLen F = 9)
    (hE1 : s(W H d₀ 6, W H d₀ 7) ∈ H.ρ.faceEdges F)
    (hE2 : s(W H d₀ 8, W H d₀ 9) ∈ H.ρ.faceEdges F)
    (hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → c ∈ ([6, 7, 8, 9] : List (Fin 15))) :
    False := by
  obtain ⟨e, he, hdir⟩ := base_of_edge hE1
  have hme : H.ρ.faceLen (H.ρ.face e) = 9 := by rw [he]; exact hm
  have hE2' : s(W H d₀ 8, W H d₀ 9) ∈ H.ρ.faceEdges (H.ρ.face e) := by
    rw [he]; exact hE2
  obtain ⟨j, hj, hjE⟩ := (H.ρ.mem_faceEdges_iff_exists e _).1 hE2'
  have hs : s(H.ρ.fvert e j, H.ρ.fvert e (j + 1)) = s(W H d₀ 8, W H d₀ 9) := by
    rw [← H.ρ.edge_fdart]; exact hjE
  have hs' := Sym2.eq_iff.1 hs
  have h9 : H.ρ.fvert e 9 = H.ρ.fvert e 0 := by
    have h := H.ρ.fvert_faceLen e
    rw [hme] at h
    exact h
  have hpos0 : H.ρ.fvert e 0 = W H d₀ 6 ∨ H.ρ.fvert e 0 = W H d₀ 7 := by
    rcases hdir with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hpos1 : H.ρ.fvert e 1 = W H d₀ 6 ∨ H.ρ.fvert e 1 = W H d₀ 7 := by
    rcases hdir with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hadj8 : G.Adj (H.ρ.fvert e 8) (H.ρ.fvert e 0) := by
    rw [← h9]; exact H.ρ.adj_fvert_succ e 8
  rw [hme] at hj
  have hj9 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
    omega
  rcases hj9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨a, -⟩ | ⟨a, -⟩
    · exact not_both_67_89 hS hpos0 (by decide) a
    · exact not_both_67_89 hS hpos0 (by decide) a
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨a, -⟩ | ⟨a, -⟩
    · exact not_both_67_89 hS hpos1 (by decide) a
    · exact not_both_67_89 hS hpos1 (by decide) a
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨a, -⟩ | ⟨a, -⟩
    · exact chord_at_two hS hpos1 (by decide) a
    · exact chord_at_two hS hpos1 (by decide) a
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hdir with ⟨c0, c1⟩ | ⟨c0, c1⟩
    · exact arc_at_pos hS he hm (s := 0) (t := 3) (n := 2) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [3, 0, 1, 4]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 4) (n := 3) (by decide)
        (by decide) c0 b [6, 7, 8, 9] hT [4, 1, 2, 0, 3, 14, 13, 12, 11, 10, 5]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 3) (n := 2) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [3, 0, 2, 5]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 3) (n := 2) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [4, 1, 2, 5]
        (by decide) (by decide) (by decide) (by decide)
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hdir with ⟨c0, c1⟩ | ⟨c0, c1⟩
    · exact arc_at_pos hS he hm (s := 0) (t := 4) (n := 3) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [3, 14, 13, 12, 11, 10, 5, 2, 0, 1, 4]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 5) (n := 4) (by decide)
        (by decide) c0 b [6, 7, 8, 9] hT [4, 1, 0, 3, 14, 13, 12, 11, 10, 5]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 5) (n := 4) (by decide)
        (by decide) c0 b [6, 7, 8, 9] hT [3, 14, 13, 12, 11, 10, 5, 2, 1, 4]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 4) (n := 3) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [4, 1, 2, 0, 3, 14, 13, 12, 11, 10, 5]
        (by decide) (by decide) (by decide) (by decide)
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hdir with ⟨c0, c1⟩ | ⟨c0, c1⟩
    · exact arc_at_pos hS he hm (s := 0) (t := 5) (n := 4) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [3, 14, 13, 12, 11, 10, 5, 2, 1, 4]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 1) (t := 5) (n := 3) (by decide)
        (by decide) c1 a [6, 7, 8, 9] hT [3, 14, 13, 12, 11, 10, 5, 2, 0, 1, 4]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 1) (t := 5) (n := 3) (by decide)
        (by decide) c1 a [6, 7, 8, 9] hT [4, 1, 2, 0, 3, 14, 13, 12, 11, 10, 5]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 5) (n := 4) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [4, 1, 0, 3, 14, 13, 12, 11, 10, 5]
        (by decide) (by decide) (by decide) (by decide)
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hdir with ⟨c0, c1⟩ | ⟨c0, c1⟩
    · exact arc_at_pos hS he hm (s := 6) (t := 0) (n := 2) (by decide)
        (by decide) a c0 [6, 7, 8, 9] hT [4, 1, 0, 3]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 0) (t := 6) (n := 5) (by decide)
        (by decide) c0 a [6, 7, 8, 9] hT [4]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 1) (t := 6) (n := 4) (by decide)
        (by decide) c1 a [6, 7, 8, 9] hT [4, 1, 0, 3, 14, 13, 12, 11, 10, 5]
        (by decide) (by decide) (by decide) (by decide)
    · exact arc_at_pos hS he hm (s := 6) (t := 0) (n := 2) (by decide)
        (by decide) a c0 [6, 7, 8, 9] hT [5, 2, 1, 4]
        (by decide) (by decide) (by decide) (by decide)
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨-, b⟩ | ⟨-, b⟩
    · exact chord_end hS hpos0 (by decide) b hadj8
    · exact chord_end hS hpos0 (by decide) b hadj8
  · simp only [Nat.reduceAdd] at hs'
    rcases hs' with ⟨-, b⟩ | ⟨-, b⟩
    · exact not_both_67_89 hS hpos0 (by decide) (h9.symm.trans b)
    · exact not_both_67_89 hS hpos0 (by decide) (h9.symm.trans b)

/-- The edge `10 11` of `f_3` (position `3` of the walk of `Dm 3`). -/
theorem f3_edge10 {H : HK.HKData G} {d₀ : G.Dart} :
    s(W H d₀ 10, W H d₀ 11) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) :=
  edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 3) rfl rfl

/-- The edge `11 12` of `f_3` (position `4`). -/
theorem f3_edge11 {H : HK.HKData G} {d₀ : G.Dart} :
    s(W H d₀ 11, W H d₀ 12) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) :=
  edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 4) rfl rfl

/-- The edge `12 13` of `f_3` (position `5`). -/
theorem f3_edge12 {H : HK.HKData G} {d₀ : G.Dart} :
    s(W H d₀ 12, W H d₀ 13) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) :=
  edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 5) rfl rfl

/-- The edge `13 14` of `f_3` (position `6`). -/
theorem f3_edge13 {H : HK.HKData G} {d₀ : G.Dart} :
    s(W H d₀ 13, W H d₀ 14) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3)) :=
  edge_mem_of_pos (d := S2.ed H d₀ 2) (j := 6) rfl rfl

/-- All three traces present: a pair edge `a b` of `f_3` on `F`, the edges `6 7` and `8 9`
on `F`, and the `3`-, `5`-, `9`-, `6`-length cases (blueprint 2.11, case P, the three-edge lemma). -/
theorem fam_G {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hlen : H.ρ.faceLen F = 5 ∨ H.ρ.faceLen F = 6 ∨ H.ρ.faceLen F = 9)
    {a b : Fin 15} (ha : 10 ≤ a.val ∧ a.val ≤ 14) (hb : 10 ≤ b.val ∧ b.val ≤ 14)
    (hab : a ≠ b)
    (hE1 : s(W H d₀ 6, W H d₀ 7) ∈ H.ρ.faceEdges F)
    (hw8 : W H d₀ 8 ∈ H.ρ.faceVerts F) (hw9 : W H d₀ 9 ∈ H.ρ.faceVerts F)
    (hE3 : s(W H d₀ a, W H d₀ b) ∈ H.ρ.faceEdges F)
    (hD3 : s(W H d₀ a, W H d₀ b) ∈ H.ρ.faceEdges (H.ρ.face (Dm H d₀ 3))) : False := by
  have hA : W H d₀ a ∈ H.ρ.faceVerts F :=
    H.mem_faceVerts_of_mem_faceEdges hE3 (Sym2.mem_mk_left _ _)
  have hB : W H d₀ b ∈ H.ρ.faceVerts F :=
    H.mem_faceVerts_of_mem_faceEdges hE3 (Sym2.mem_mk_right _ _)
  rcases hlen with hm | hm | hm
  · exact three_edge_gen hS hF (n := 3) (by omega) (Or.inl rfl) ha hb hab hE1 hw8 hw9 hA hB
  · exact three_edge_gen hS hF (n := 4) (by omega) (Or.inr rfl) ha hb hab hE1 hw8 hw9 hA hB
  · exact h9_contra hS hF hm hE3 hD3

/-- Case P (blueprint 2.11): a `5`-, `6`- or `9`-face `F` other than the four faces `Dm m`, with
no labelled vertex among `3, 4, 5`, has no labelled vertex. -/
theorem case_p {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hlen : H.ρ.faceLen F = 5 ∨ H.ρ.faceLen F = 6 ∨ H.ρ.faceLen F = 9)
    (hy3 : W H d₀ 3 ∉ H.ρ.faceVerts F) (hy4 : W H d₀ 4 ∉ H.ρ.faceVerts F)
    (hy5 : W H d₀ 5 ∉ H.ρ.faceVerts F) :
    ∀ c : Fin 15, W H d₀ c ∉ H.ρ.faceVerts F := by
  have hN : H.Normal F := H.normal_of_faceLen_le (by rcases hlen with h | h | h <;> omega)
  have hy0 : W H d₀ 0 ∉ H.ρ.faceVerts F := x_not_mem hS hF (by decide)
  have hy2 : W H d₀ 2 ∉ H.ρ.faceVerts F := x_not_mem hS hF (by decide)
  have none_of : ∀ m : Fin 4,
      ¬ (∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m))) →
      ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF m c → c ∈ ([] : List (Fin 15)) :=
    fun m hm c hc hI => (hm ⟨W H d₀ c, hc, mem_of_InF hS hI⟩).elim
  by_cases h1 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1))
  · exfalso
    obtain ⟨hE1, t1⟩ := present1 hS hF hN hy3 hy4 h1
    have t1' : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 1 c →
        c ∈ ([6, 7] : List (Fin 15)) := fun c hc hI => mem_of_or2 (t1 c hc hI)
    by_cases h2 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))
    · obtain ⟨hE2, t2⟩ := present2 hS hF hN hy4 hy5 h2
      have t2' : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 2 c →
          c ∈ ([8, 9] : List (Fin 15)) := fun c hc hI => mem_of_or2 (t2 c hc hI)
      by_cases h3 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))
      · have hw8 : W H d₀ 8 ∈ H.ρ.faceVerts F :=
          H.mem_faceVerts_of_mem_faceEdges hE2 (Sym2.mem_mk_left _ _)
        have hw9 : W H d₀ 9 ∈ H.ρ.faceVerts F :=
          H.mem_faceVerts_of_mem_faceEdges hE2 (Sym2.mem_mk_right _ _)
        rcases present3 hS hF hN hy0 hy2 hy3 hy5 h3 with
          ⟨hE3, -⟩ | ⟨hE3, -⟩ | ⟨hE3, -⟩ | ⟨hE3, -⟩
        · exact fam_G hS hF hlen (by decide) (by decide) (by decide) hE1 hw8 hw9 hE3 f3_edge10
        · exact fam_G hS hF hlen (by decide) (by decide) (by decide) hE1 hw8 hw9 hE3 f3_edge11
        · exact fam_G hS hF hlen (by decide) (by decide) (by decide) hE1 hw8 hw9 hE3 f3_edge12
        · exact fam_G hS hF hlen (by decide) (by decide) (by decide) hE1 hw8 hw9 hE3 f3_edge13
      · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([6, 7, 8, 9] : List (Fin 15)) :=
          trace_cover hS hF [6, 7] [8, 9] [] t1' t2' (none_of 3 h3)
        rcases hlen with hm | hm | hm
        · exact leaf_edge hS (n := 3) (by omega) hE1 [6, 7, 8, 9] hT
            [3, 14, 13, 12, 11, 10, 5, 2, 0, 1, 4] (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact leaf_edge hS (n := 4) (by omega) hE1 [6, 7, 8, 9] hT
            [3, 14, 13, 12, 11, 10, 5, 2, 1, 4] (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact two_edge_9 hS hm hE1 hE2 hT
    · exfalso
      by_cases h3 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))
      · rcases present3 hS hF hN hy0 hy2 hy3 hy5 h3 with
          ⟨hE3, t3⟩ | ⟨hE3, t3⟩ | ⟨hE3, t3⟩ | ⟨hE3, t3⟩
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([6, 7, 10, 11] : List (Fin 15)) :=
            trace_cover hS hF [6, 7] [] [10, 11] t1' (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [6, 7, 10, 11] hT [5, 9, 8, 4, 1, 2, 0, 3, 14, 13, 12]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [6, 7, 10, 11] hT [5, 9, 8, 4, 1, 0, 3, 14, 13, 12]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge10
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([6, 7, 11, 12] : List (Fin 15)) :=
            trace_cover hS hF [6, 7] [] [11, 12] t1' (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [6, 7, 11, 12] hT [10, 5, 9, 8, 4, 1, 2, 0, 3, 14, 13]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [6, 7, 11, 12] hT [10, 5, 9, 8, 4, 1, 0, 3, 14, 13]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge11
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([6, 7, 12, 13] : List (Fin 15)) :=
            trace_cover hS hF [6, 7] [] [12, 13] t1' (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [6, 7, 12, 13] hT [11, 10, 5, 9, 8, 4, 1, 2, 0, 3, 14]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [6, 7, 12, 13] hT [11, 10, 5, 9, 8, 4, 1, 0, 3, 14]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge12
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([6, 7, 13, 14] : List (Fin 15)) :=
            trace_cover hS hF [6, 7] [] [13, 14] t1' (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [6, 7, 13, 14] hT [12, 11, 10, 5, 9, 8, 4, 1, 2, 0, 3]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [6, 7, 13, 14] hT [12, 11, 10, 5, 9, 8, 4, 1, 0, 3]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge13
      · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([6, 7] : List (Fin 15)) :=
          trace_cover hS hF [6, 7] [] [] t1' (none_of 2 h2) (none_of 3 h3)
        rcases hlen with hm | hm | hm
        · exact leaf_edge hS (n := 3) (by omega) hE1 [6, 7] hT
            [3, 14, 13, 12, 11, 10, 5, 2, 0, 1, 4] (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact leaf_edge hS (n := 4) (by omega) hE1 [6, 7] hT
            [3, 14, 13, 12, 11, 10, 5, 2, 1, 4] (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact leaf_edge hS (n := 7) (by omega) hE1 [6, 7] hT [3, 0, 2, 5, 9, 8, 4]
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · by_cases h2 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2))
    · exfalso
      obtain ⟨hE2, t2⟩ := present2 hS hF hN hy4 hy5 h2
      have t2' : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F → InF 2 c →
          c ∈ ([8, 9] : List (Fin 15)) := fun c hc hI => mem_of_or2 (t2 c hc hI)
      by_cases h3 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))
      · rcases present3 hS hF hN hy0 hy2 hy3 hy5 h3 with
          ⟨hE3, t3⟩ | ⟨hE3, t3⟩ | ⟨hE3, t3⟩ | ⟨hE3, t3⟩
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([8, 9, 10, 11] : List (Fin 15)) :=
            trace_cover hS hF [] [8, 9] [10, 11] (none_of 1 h1) t2'
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [8, 9, 10, 11] hT [5, 2, 0, 1, 4, 7, 6, 3, 14, 13, 12]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [8, 9, 10, 11] hT [5, 2, 1, 4, 7, 6, 3, 14, 13, 12]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge10
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([8, 9, 11, 12] : List (Fin 15)) :=
            trace_cover hS hF [] [8, 9] [11, 12] (none_of 1 h1) t2'
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [8, 9, 11, 12] hT [10, 5, 2, 0, 1, 4, 7, 6, 3, 14, 13]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [8, 9, 11, 12] hT [10, 5, 2, 1, 4, 7, 6, 3, 14, 13]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge11
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([8, 9, 12, 13] : List (Fin 15)) :=
            trace_cover hS hF [] [8, 9] [12, 13] (none_of 1 h1) t2'
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [8, 9, 12, 13] hT [11, 10, 5, 2, 0, 1, 4, 7, 6, 3, 14]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [8, 9, 12, 13] hT [11, 10, 5, 2, 1, 4, 7, 6, 3, 14]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge12
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([8, 9, 13, 14] : List (Fin 15)) :=
            trace_cover hS hF [] [8, 9] [13, 14] (none_of 1 h1) t2'
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [8, 9, 13, 14] hT [12, 11, 10, 5, 2, 0, 1, 4, 7, 6, 3]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [8, 9, 13, 14] hT [12, 11, 10, 5, 2, 1, 4, 7, 6, 3]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge13
      · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([8, 9] : List (Fin 15)) :=
          trace_cover hS hF [] [8, 9] [] (none_of 1 h1) t2' (none_of 3 h3)
        rcases hlen with hm | hm | hm
        · exact leaf_edge hS (n := 3) (by omega) hE2 [8, 9] hT
            [4, 1, 2, 0, 3, 14, 13, 12, 11, 10, 5] (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact leaf_edge hS (n := 4) (by omega) hE2 [8, 9] hT
            [4, 1, 0, 3, 14, 13, 12, 11, 10, 5] (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
        · exact leaf_edge hS (n := 7) (by omega) hE2 [8, 9] hT [4, 7, 6, 3, 0, 2, 5]
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · by_cases h3 : ∃ w, w ∈ H.ρ.faceVerts F ∧ w ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3))
      · exfalso
        rcases present3 hS hF hN hy0 hy2 hy3 hy5 h3 with
          ⟨hE3, t3⟩ | ⟨hE3, t3⟩ | ⟨hE3, t3⟩ | ⟨hE3, t3⟩
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([10, 11] : List (Fin 15)) :=
            trace_cover hS hF [] [] [10, 11] (none_of 1 h1) (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [10, 11] hT [5, 2, 0, 1, 4, 7, 6, 3, 14, 13, 12]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [10, 11] hT [5, 2, 1, 4, 7, 6, 3, 14, 13, 12]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge10
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([11, 12] : List (Fin 15)) :=
            trace_cover hS hF [] [] [11, 12] (none_of 1 h1) (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [11, 12] hT [10, 5, 2, 0, 1, 4, 7, 6, 3, 14, 13]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [11, 12] hT [10, 5, 2, 1, 4, 7, 6, 3, 14, 13]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge11
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([12, 13] : List (Fin 15)) :=
            trace_cover hS hF [] [] [12, 13] (none_of 1 h1) (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [12, 13] hT [11, 10, 5, 2, 0, 1, 4, 7, 6, 3, 14]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [12, 13] hT [11, 10, 5, 2, 1, 4, 7, 6, 3, 14]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge12
        · have hT : ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F →
            c ∈ ([13, 14] : List (Fin 15)) :=
            trace_cover hS hF [] [] [13, 14] (none_of 1 h1) (none_of 2 h2)
              (fun c hc hI => mem_of_or2 (t3 c hc hI))
          rcases hlen with hm | hm | hm
          · exact leaf_edge hS (n := 3) (by omega) hE3 [13, 14] hT [12, 11, 10, 5, 2, 0, 1, 4, 7, 6, 3]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact leaf_edge hS (n := 4) (by omega) hE3 [13, 14] hT [12, 11, 10, 5, 2, 1, 4, 7, 6, 3]
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact h9_contra hS hF hm hE3 f3_edge13
      · intro c hc
        obtain ⟨m, hmI⟩ := cover_all c
        fin_cases m
        · exact absurd hc (x_not_mem hS hF (inF0_lt3 c hmI))
        · exact h1 ⟨W H d₀ c, hc, mem_of_InF hS hmI⟩
        · exact h2 ⟨W H d₀ c, hc, mem_of_InF hS hmI⟩
        · exact h3 ⟨W H d₀ c, hc, mem_of_InF hS hmI⟩

/-- Item 2.11 (strong form), setting `S669`: a `5`-, `6`- or `9`-face `F` other than the four
faces `Dm m` either avoids all labelled vertices, or it is a `9`-face through `4` whose labelled
vertices are exactly `4, 7, 8`. -/
theorem item211_strong {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hlen : H.ρ.faceLen F = 5 ∨ H.ρ.faceLen F = 6 ∨ H.ρ.faceLen F = 9) :
    (∀ c : Fin 15, W H d₀ c ∉ H.ρ.faceVerts F) ∨
      (H.ρ.faceLen F = 9 ∧ W H d₀ 4 ∈ H.ρ.faceVerts F ∧
        ∀ c : Fin 15, W H d₀ c ∈ H.ρ.faceVerts F ↔ (c = 7 ∨ c = 4 ∨ c = 8)) := by
  by_cases h4 : W H d₀ 4 ∈ H.ρ.faceVerts F
  · obtain ⟨h9, hiff⟩ := case_y1 hS hF hlen h4
    exact Or.inr ⟨h9, h4, hiff⟩
  by_cases h3 : W H d₀ 3 ∈ H.ρ.faceVerts F
  · exact (case_y0 hS hF hlen h3).elim
  by_cases h5 : W H d₀ 5 ∈ H.ρ.faceVerts F
  · exact (case_y2 hS hF hlen h5).elim
  exact Or.inl (case_p hS hF hlen h3 h4 h5)

/-- The [HK] form of item 2.11: the labelled vertices on `F` form the empty set, or `F` is a
`9`-face whose labelled vertices form `{7, 4, 8}`. -/
theorem hk_2_11 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf9 H d₀) {F : H.ρ.Face}
    (hF : ∀ m : Fin 4, F ≠ H.ρ.face (Dm H d₀ m))
    (hlen : H.ρ.faceLen F = 5 ∨ H.ρ.faceLen F = 6 ∨ H.ρ.faceLen F = 9) :
    (Finset.univ.filter fun c : Fin 15 => W H d₀ c ∈ H.ρ.faceVerts F) = ∅ ∨
      (H.ρ.faceLen F = 9 ∧
        Finset.univ.filter (fun c : Fin 15 => W H d₀ c ∈ H.ρ.faceVerts F) = {7, 4, 8}) := by
  rcases item211_strong hS hF hlen with h | ⟨h9, -, hiff⟩
  · left
    ext c
    simp [h c]
  · right
    refine ⟨h9, ?_⟩
    ext c
    simp [hiff c]

end Erdos64.Planar.HK.S2.S669
