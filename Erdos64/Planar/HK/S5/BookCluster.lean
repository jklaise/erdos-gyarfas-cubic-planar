/-
Erdős Problem 64 for cubic planar graphs: the bookkeeping of [HK] Lemma 5.3 with clusters.
-/
module

public import Erdos64.Planar.HK.S5.Book
public import Erdos64.Planar.HK.S3.Cluster

/-!
# Bookkeeping with clusters ([HK] Lemma 5.3, identity (★))

Let `d₀` be a dart with `n = faceLen (face d₀)`, and let `R` be a finite set of clusters of the face
of `d₀`. A cluster `c` has its own first dart `c.d₀`, which lies on position `startOf c` of the face
of `d₀`. Its path vertices sit at the positions `startOf c + i` for `i < |P(c)|`, and its inner
edges at the positions `startOf c + i` for `i + 1 < |P(c)|`.

The charge of a cluster is `chf c`, written in the cluster's own coordinates. The main theorem
`chStar_le_clusters` takes three inputs from Section 3 of [HK]. They are stated dart by dart, so
that no reference dart of the face is needed.

* `hdisj` ([HK] 3.4(1)): distinct clusters of `R` have disjoint path vertices.
* `hcover` ([HK] 5.3(1)): a dart of the face whose neighbour sends to the face is an inner dart of
  the path of some cluster of `R`.
* `hvs` ([HK] 5.3(5)): a vertex of the face on no path of `R` sends at most `1/3`, counting the
  link it forwards.

The proof uses the length bound `|P(c)| ≤ 9` of the oriented types. It uses that the vertices of
the face are distinct (`fvert_injOn`, from `faceCycle`) only in the proof of `hvs`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The oriented types have at most `9` path vertices. -/
theorem path_length_le_nine : ∀ X ∈ S3.orientedTypes, X.path.length ≤ 9 := by
  decide

/-! ### Positions along a face -/

/-- Walking `j` steps along the face is periodic with the face length. -/
theorem fdart_mod_face (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.fdart d₀ (j % H.ρ.faceLen (H.ρ.face d₀)) = H.ρ.fdart d₀ j := by
  unfold RotationSystem.fdart
  rw [H.ρ.faceLen_face, Function.iterate_mod_minimalPeriod_eq]

/-- Walking `k` steps and then `i` steps along the face is walking `k + i` steps. -/
theorem fdart_fdart_face (H : HK.HKData G) (d₀ : G.Dart) (k i : ℕ) :
    H.ρ.fdart (H.ρ.fdart d₀ k) i = H.ρ.fdart d₀ (k + i) := by
  unfold RotationSystem.fdart
  rw [add_comm k i, Function.iterate_add_apply]

/-- The dart at position `s + i` is the `i`-th dart of the dart `c` at position `s`. -/
theorem fdart_block (H : HK.HKData G) (d₀ : G.Dart) {s : ℕ} {c : G.Dart}
    (hs : H.ρ.fdart d₀ s = c) (i : ℕ) :
    H.ρ.fdart d₀ ((s + i) % H.ρ.faceLen (H.ρ.face d₀)) = H.ρ.fdart c i := by
  rw [fdart_mod_face, ← hs, fdart_fdart_face]

theorem spoke_block (H : HK.HKData G) (d₀ : G.Dart) {s : ℕ} {c : G.Dart}
    (hs : H.ρ.fdart d₀ s = c) (i : ℕ) :
    H.ρ.spoke d₀ ((s + i) % H.ρ.faceLen (H.ρ.face d₀)) = H.ρ.spoke c i := by
  unfold RotationSystem.spoke
  rw [fdart_block H d₀ hs i]

theorem fvert_block (H : HK.HKData G) (d₀ : G.Dart) {s : ℕ} {c : G.Dart}
    (hs : H.ρ.fdart d₀ s = c) (i : ℕ) :
    H.ρ.fvert d₀ ((s + i) % H.ρ.faceLen (H.ρ.face d₀)) = H.ρ.fvert c i := by
  unfold RotationSystem.fvert
  rw [fdart_block H d₀ hs i]

/-- The position along the face of `d₀` of the first dart of a cluster. -/
noncomputable def startOf (H : HK.HKData G) (d₀ : G.Dart)
    (c : S3.Cluster H (H.ρ.face d₀)) : ℕ :=
  Classical.choose (H.ρ.exists_fdart_eq d₀ c.face_d₀)

theorem startOf_spec (H : HK.HKData G) (d₀ : G.Dart) (c : S3.Cluster H (H.ρ.face d₀)) :
    startOf H d₀ c < H.ρ.faceLen (H.ρ.face d₀) ∧ H.ρ.fdart d₀ (startOf H d₀ c) = c.d₀ :=
  Classical.choose_spec (H.ρ.exists_fdart_eq d₀ c.face_d₀)

/-! ### Path vertices of a cluster at positions -/

/-- The path vertex `i` of a cluster is the vertex at position `startOf c + i`. -/
theorem mem_pathVerts_block (H : HK.HKData G) (d₀ : G.Dart) (c : S3.Cluster H (H.ρ.face d₀))
    {i : ℕ} (hi : i < c.T.path.length) :
    H.ρ.fvert d₀ ((startOf H d₀ c + i) % H.ρ.faceLen (H.ρ.face d₀)) ∈ c.pathVerts := by
  rw [fvert_block H d₀ (startOf_spec H d₀ c).2 i]
  have h : c.φ (c.T.path.get ⟨i, hi⟩) = H.ρ.fvert c.d₀ i := c.path_eq ⟨i, hi⟩
  rw [← h]
  exact List.mem_map.2 ⟨c.T.path.get ⟨i, hi⟩, List.get_mem _ _, rfl⟩

/-- Every path vertex of a cluster is the vertex of some path position. -/
theorem exists_block_of_mem_pathVerts (H : HK.HKData G) (d₀ : G.Dart)
    (c : S3.Cluster H (H.ρ.face d₀)) {x : V} (hx : x ∈ c.pathVerts) :
    ∃ i, i < c.T.path.length ∧ x = H.ρ.fvert c.d₀ i := by
  unfold S3.Cluster.pathVerts at hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
  exact ⟨i.1, i.2, c.path_eq i⟩

/-- The vertex positions of distinct clusters of `R` are disjoint, by the disjointness of the paths
([HK] 3.4(1)). -/
theorem blockV_disjoint (H : HK.HKData G) (d₀ : G.Dart)
    (R : Finset (S3.Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' →
      Disjoint (blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)))
        (blockV (startOf H d₀ c') c'.T.path.length (H.ρ.faceLen (H.ρ.face d₀))) := by
  intro c hc c' hc' hne
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨i, hi, rfl⟩ := mem_blockV.1 hp
  obtain ⟨i', hi', hEq⟩ := mem_blockV.1 hp'
  apply hdisj c hc c' hc' hne _ (mem_pathVerts_block H d₀ c hi)
  rw [← hEq]
  exact mem_pathVerts_block H d₀ c' hi'

/-! ### The charge of a cluster -/

/-- The charge of a cluster `c` in its own coordinates ([HK] `chf(c)`): the vertex parts of its
`|P(c)|` path vertices and the edge parts of its `|P(c)| - 1` inner edges. -/
noncomputable def chf (H : HK.HKData G) {f : H.ρ.Face} (c : S3.Cluster H f) : ℚ :=
  ∑ i ∈ range c.T.path.length,
      (ownAmt H (H.ρ.fdart c.d₀ i) + lnk H (H.ρ.spoke c.d₀ i).symm) +
    ∑ i ∈ range (c.T.path.length - 1), dir H (H.ρ.fdart c.d₀ i).symm

/-- The charge per path vertex of a cluster ([HK] `frf(c)`). -/
noncomputable def frf (H : HK.HKData G) {f : H.ρ.Face} (c : S3.Cluster H f) : ℚ :=
  chf H c / (c.T.path.length : ℚ)

/-- The cluster charge is the block sum in positions. -/
theorem chf_eq_block (H : HK.HKData G) (d₀ : G.Dart) (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : S3.Cluster H (H.ρ.face d₀)) :
    chf H c = ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
        vpart H d₀ v +
      ∑ e ∈ blockE (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
        epart H d₀ e := by
  have hs : H.ρ.fdart d₀ (startOf H d₀ c) = c.d₀ := (startOf_spec H d₀ c).2
  have hlen : c.T.path.length ≤ H.ρ.faceLen (H.ρ.face d₀) :=
    (path_length_le_nine c.T c.mem).trans hn
  have hv : ∀ t, vpart H d₀ ((startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) =
      ownAmt H (H.ρ.fdart c.d₀ t) + lnk H (H.ρ.spoke c.d₀ t).symm := by
    intro t
    unfold vpart
    rw [fdart_block H d₀ hs t, spoke_block H d₀ hs t]
  have he : ∀ t, epart H d₀ ((startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) =
      dir H (H.ρ.fdart c.d₀ t).symm := by
    intro t
    unfold epart
    rw [fdart_block H d₀ hs t]
  unfold chf blockV blockE
  rw [Finset.sum_image (blockV_injOn (s := startOf H d₀ c) hlen),
    Finset.sum_image (blockV_injOn (s := startOf H d₀ c) (by omega : c.T.path.length - 1 ≤
      H.ρ.faceLen (H.ρ.face d₀)))]
  congr 1
  · exact Finset.sum_congr rfl (fun t _ => (hv t).symm)
  · exact Finset.sum_congr rfl (fun t _ => (he t).symm)

/-! ### The block bound for the clusters of a face -/

/-- [HK] (★) for the clusters of the face of `d₀`. The three inputs are `hdisj` (3.4(1)), `hcover`
(5.3(1)) and `hvs` (5.3(5)). The charge of the face is at most `4 - n` plus the cluster charges
plus `1/3` for each vertex outside the paths. -/
theorem chStar_le_clusters (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (S3.Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤
      4 - (H.ρ.faceLen (H.ρ.face d₀) : ℚ) + ∑ c ∈ R, chf H c +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R, (c.T.path.length : ℚ)) / 3 := by
  have hn0 : 0 < H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hlen : ∀ c ∈ R, c.T.path.length ≤ H.ρ.faceLen (H.ρ.face d₀) := fun c _ =>
    (path_length_le_nine c.T c.mem).trans hn
  have hBv : ∀ c ∈ R, blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)) ⊆
      range (H.ρ.faceLen (H.ρ.face d₀)) :=
    fun c _ => blockV_subset_range hn0
  have hBe : ∀ c ∈ R,
      blockE (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)) ⊆
        blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)) :=
    fun c _ => blockE_subset_blockV _ _ _
  -- Every charged edge is an inner edge of a cluster of `R`.
  have hcov : ∀ e ∈ range (H.ρ.faceLen (H.ρ.face d₀)), epart H d₀ e ≠ 0 →
      ∃ c ∈ R, e ∈ blockE (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)) := by
    intro e he hepos
    obtain ⟨c, hc, i, hi, hd⟩ := hcover (H.ρ.fdart d₀ e) (by rw [H.ρ.face_fdart]) hepos
    refine ⟨c, hc, ?_⟩
    have hdeq : H.ρ.fdart d₀ e =
        H.ρ.fdart d₀ ((startOf H d₀ c + i) % H.ρ.faceLen (H.ρ.face d₀)) := by
      rw [hd, fdart_block H d₀ (startOf_spec H d₀ c).2 i]
    have heq : e = (startOf H d₀ c + i) % H.ρ.faceLen (H.ρ.face d₀) :=
      H.ρ.fdart_injOn d₀ (mem_range.1 he) (Nat.mod_lt _ hn0) hdeq
    exact mem_blockE.2 ⟨i, by omega, heq.symm⟩
  -- Every vertex outside the paths sends at most `1/3`.
  have hvsB : ∀ v ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
      (∀ c ∈ R, v ∉ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))) →
      vpart H d₀ v ≤ 1 / 3 := by
    intro v hv hnot
    have hmem : ∀ c ∈ R, (H.ρ.fdart d₀ v).fst ∉ c.pathVerts := by
      intro c hc hx
      obtain ⟨i, hi, hfx⟩ := exists_block_of_mem_pathVerts H d₀ c hx
      have hfv : H.ρ.fvert d₀ v = H.ρ.fvert d₀ ((startOf H d₀ c + i) %
          H.ρ.faceLen (H.ρ.face d₀)) := by
        rw [fvert_block H d₀ (startOf_spec H d₀ c).2 i]
        exact hfx
      have heq : v = (startOf H d₀ c + i) % H.ρ.faceLen (H.ρ.face d₀) :=
        H.ρ.fvert_injOn d₀ (H.faceCycle _) (mem_range.1 hv) (Nat.mod_lt _ hn0) hfv
      exact hnot c hc (mem_blockV.2 ⟨i, hi, heq.symm⟩)
    exact hvs (H.ρ.fdart d₀ v) (by rw [H.ρ.face_fdart]) hmem
  have hcompl : chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤
      4 - (H.ρ.faceLen (H.ρ.face d₀) : ℚ) +
        ∑ c ∈ R, (∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
          vpart H d₀ v + ∑ e ∈ blockE (startOf H d₀ c) c.T.path.length
            (H.ρ.faceLen (H.ρ.face d₀)), epart H d₀ e) +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R,
          ((blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))).card : ℚ)) / 3 :=
    chStar_le_blocks H d₀ hn R (fun c => blockV (startOf H d₀ c) c.T.path.length
      (H.ρ.faceLen (H.ρ.face d₀))) (fun c => blockE (startOf H d₀ c) c.T.path.length
      (H.ρ.faceLen (H.ρ.face d₀))) hBv hBe (blockV_disjoint H d₀ R hdisj) hcov hvsB
  have hsum1 : ∑ c ∈ R, (∑ v ∈ blockV (startOf H d₀ c) c.T.path.length
        (H.ρ.faceLen (H.ρ.face d₀)), vpart H d₀ v + ∑ e ∈ blockE (startOf H d₀ c)
        c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), epart H d₀ e) = ∑ c ∈ R, chf H c :=
    Finset.sum_congr rfl (fun c _ => (chf_eq_block H d₀ hn c).symm)
  have hsum2 : ∑ c ∈ R, ((blockV (startOf H d₀ c) c.T.path.length
        (H.ρ.faceLen (H.ρ.face d₀))).card : ℚ) = ∑ c ∈ R, (c.T.path.length : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [card_blockV (hlen c hc)])
  rw [hsum1, hsum2] at hcompl
  exact hcompl

/-- The path lengths of the clusters of `R` add up to at most `n`. -/
theorem blockV_sum_length_le (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 9 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (S3.Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :
    ∑ c ∈ R, (c.T.path.length : ℚ) ≤ (H.ρ.faceLen (H.ρ.face d₀) : ℚ) := by
  have hlen : ∀ c ∈ R, c.T.path.length ≤ H.ρ.faceLen (H.ρ.face d₀) := fun c _ =>
    (path_length_le_nine c.T c.mem).trans hn
  have hcard := blockV_sum_card_le R (H.ρ.faceLen (H.ρ.face d₀))
    (fun c => blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)))
    (fun c _ => blockV_subset_range (by omega)) (blockV_disjoint H d₀ R hdisj)
  have hsumN : ∑ c ∈ R, (blockV (startOf H d₀ c) c.T.path.length
        (H.ρ.faceLen (H.ρ.face d₀))).card = ∑ c ∈ R, c.T.path.length :=
    Finset.sum_congr rfl (fun c hc => card_blockV (hlen c hc))
  have hN : ∑ c ∈ R, c.T.path.length ≤ H.ρ.faceLen (H.ρ.face d₀) := by
    rw [← hsumN]
    exact hcard
  exact_mod_cast hN

end Erdos64.Planar.HK.S5

end
