/-
Erdős Problem 64 for cubic planar graphs: the M-row from route compatibility (Form A of the MROW2 design), and the
M-row at faces of length 20 to 24 from the R3 pairs (agent MROW2, Step 1, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.Brg2024
public import Erdos64.Planar.HK.S4.MrowCompose
public import Erdos64.Planar.HK.S4.MrowKeyTab

/-!
# The M-row from route compatibility

* `RouteCompat R` (**named input**, R3 as the M-row consumes it): distinct `=P` members of the family `R` have no
  common vertex off `f`. `RouteCompatAt H n`: this for every path-disjoint family `R ⊆ Π_f` of a face of length
  `n`.
* `mrowAt_of_routeCompat` (Form A, `9 ≤ n ≤ 127`): `RouteCompatAt H n → MRowAt H n`. Proof: if `Σ M ≥ α(n) - n`,
  Lemma 4.2' (`HK.S4.exists_values_alpha`) gives values `ω` of the `=P` members (in their text sets) with
  `Σ ω = α(n) - n`; the key table (`HK.S4.rtabK`) gives a route of each value; the routes are blocks on the face
  (`clusterBlock`), sorted by position; blocks of distinct members do not overlap (disjoint paths) and their
  routes are disjoint (on `f` by the positions, off `f` by `RouteCompat`); R2 (`HKData.blocks_false`) gives a cycle
  of length `α(n)`, which `noU7` forbids.
* `R3PairAt H n k1 k2` (the R3 production unit, `TdxPairAt` with P-disjoint placements) and
  `routeCompatAt_of_pairs`: the R3 pairs of all sorted `=P` key pairs give `RouteCompatAt H n`.
* `mrowAt_of_r3`: `MRowAt H n` from the R3 pairs (`9 ≤ n ≤ 127`); `brg_face20to24_of_r3`: `brg_face20to24` with
  the M-row input replaced by the R3 pairs at `20..24`; `mrowAt_of_r3_25to31`, `mrowAt_of_r3_57to63`: the same
  M-row at the sizes `25..31`, `57..63`, where no open R3 leaf is known.
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Key glue -/

theorem mrow_keyIsP_mem : ∀ k < 37, keyIsP k = true → k ∈ HK.S4.mrowPKeys := by
  decide +kernel

theorem mrow_keyM_fIdx : ∀ k < 37, keyIsP k = true → keyM k = HK.S4.extM (HK.S4.fIdx k) := by
  decide +kernel

theorem mrow_tdxM_two : ∀ k < 37, 1 ≤ k → 2 ≤ Tree.tdxM k := by
  decide +kernel

theorem mrow_two_le_path {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : 2 ≤ c.T.path.length := by
  obtain ⟨h1, h36, -⟩ := keyOf_spec c
  rw [pathLen_keyOf c]
  exact mrow_tdxM_two (keyOf c) (by omega) h1

/-- The orientation of a cluster: `c.T = Tree.tdxKeyT (keyOf c) (mirOf c)`. -/
noncomputable def mirOf {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : Bool :=
  Classical.choose (keyOf_spec c).2.2

theorem mirOf_spec {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    c.T = Tree.tdxKeyT (keyOf c) (mirOf c) :=
  Classical.choose_spec (keyOf_spec c).2.2

/-- The route of the key table for the cluster `c` and the value `ω` (empty if the table has none). -/
noncomputable def tabRoute {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (ω : ℕ) : List ℕ :=
  if h : ∃ e ∈ HK.S4.rtabK (keyOf c), e.1 = (mirOf c, ω) then (Classical.choose h).2 else []

/-- The route of the table is a route of `c` of value `ω`, for every positive text value of a `=P` key. -/
theorem tabRoute_spec {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (ω : ℕ)
    (hP : keyIsP (keyOf c) = true) (hω : ω ∈ HK.S4.extSet (HK.S4.fIdx (keyOf c))) (h0 : 0 < ω) :
    c.T.routeOK (ClusterType.toFin c.T (tabRoute c ω)) = true ∧
      (ClusterType.toFin c.T (tabRoute c ω)).length = c.T.path.length + ω := by
  obtain ⟨hk1, hk36, -⟩ := keyOf_spec c
  have hk : keyOf c ∈ HK.S4.mrowPKeys := mrow_keyIsP_mem (keyOf c) (by omega) hP
  have hω' : ω ≤ HK.S4.extM (HK.S4.fIdx (keyOf c)) ∧ ω ∉ (HK.S4.shape (HK.S4.fIdx (keyOf c))).2 := hω
  have hcov := HK.S4.rtabK_cover (keyOf c) hk (mirOf c) ω hω'.1 hω'.2 h0
  obtain ⟨e, he, he1⟩ := List.mem_map.1 hcov
  have hex : ∃ e ∈ HK.S4.rtabK (keyOf c), e.1 = (mirOf c, ω) := ⟨e, he, he1⟩
  unfold tabRoute
  rw [dif_pos hex]
  obtain ⟨he', he1'⟩ := Classical.choose_spec hex
  obtain ⟨hok, hlen⟩ := HK.S4.rtabK_ok (keyOf c) hk _ he'
  rw [he1'] at hok hlen
  rw [mirOf_spec c]
  exact ⟨hok, hlen⟩

/-! ### Positions on the face -/

/-- The position of `c.d₀` on the face of `D` (when `D` lies on the face of `c`). -/
noncomputable def offOf {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (c : Cluster H f) : ℕ :=
  if h : ∃ j < H.ρ.faceLen (H.ρ.face D), H.ρ.fdart D j = c.d₀ then Classical.choose h else 0

theorem offOf_spec {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f) (c : Cluster H f) :
    offOf D c < H.ρ.faceLen (H.ρ.face D) ∧ H.ρ.fdart D (offOf D c) = c.d₀ := by
  have h : ∃ j < H.ρ.faceLen (H.ρ.face D), H.ρ.fdart D j = c.d₀ :=
    H.ρ.exists_fdart_eq D (by rw [c.face_d₀, hD])
  unfold offOf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem offOf_self {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : offOf c.d₀ c = 0 := by
  obtain ⟨hoff, hfd⟩ := offOf_spec c.d₀ c.face_d₀ c
  exact H.ρ.fdart_injOn c.d₀ hoff (H.ρ.faceLen_pos c.d₀) (hfd.trans rfl)

theorem fvert_off {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f) (c : Cluster H f)
    (i : ℕ) : H.ρ.fvert c.d₀ i = H.ρ.fvert D (offOf D c + i) := by
  rw [← (offOf_spec D hD c).2, Tree.tdx_fvert_fdart_shift, Nat.add_comm]

/-- The path vertex `i` of `c` is the vertex at the position `offOf D c + i` of the face of `D`. -/
theorem path_vert_off {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f)
    (c : Cluster H f) (i : ℕ) (hi : i < c.T.path.length) :
    c.φ (c.T.path[i]) = H.ρ.fvert D (offOf D c + i) ∧ c.φ (c.T.path[i]) ∈ c.pathVerts := by
  refine ⟨?_, List.mem_map_of_mem (List.getElem_mem hi)⟩
  have h := c.path_eq ⟨i, hi⟩
  simp only [List.get_eq_getElem] at h
  rw [h]
  exact fvert_off D hD c i

/-- Paths of distinct members do not share a position (positions taken on the face of `D`). -/
theorem off_disj {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f)
    (c c' : Cluster H f) (hdisj : ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) (q : ℕ)
    (h1 : offOf D c ≤ q) (h2 : q < offOf D c + c.T.path.length)
    (h1' : offOf D c' ≤ q) (h2' : q < offOf D c' + c'.T.path.length) : False := by
  obtain ⟨hv, hm⟩ := path_vert_off D hD c (q - offOf D c) (by omega)
  obtain ⟨hv', hm'⟩ := path_vert_off D hD c' (q - offOf D c') (by omega)
  rw [show offOf D c + (q - offOf D c) = q by omega] at hv
  rw [show offOf D c' + (q - offOf D c') = q by omega] at hv'
  exact hdisj _ hm (by rw [hv, ← hv']; exact hm')

/-- A member's path does not wrap around the position `0` of the face of another member `c₀`. -/
theorem off_add_le {H : HK.HKData G} {f : H.ρ.Face} (c₀ c : Cluster H f)
    (hdisj : c ≠ c₀ → ∀ x ∈ c.pathVerts, x ∉ c₀.pathVerts) :
    offOf c₀.d₀ c + c.T.path.length ≤ H.ρ.faceLen f := by
  have hD : H.ρ.face c₀.d₀ = f := c₀.face_d₀
  obtain ⟨hoff, -⟩ := offOf_spec c₀.d₀ hD c
  rw [hD] at hoff
  by_cases hcc : c = c₀
  · subst hcc
    rw [offOf_self, Nat.zero_add]
    exact Tree.tdx_path_le c
  · by_contra hlt
    push_neg at hlt
    have h2 := mrow_two_le_path c₀
    obtain ⟨hv, hm⟩ := path_vert_off c₀.d₀ hD c (H.ρ.faceLen f - offOf c₀.d₀ c) (by omega)
    obtain ⟨hv0, hm0⟩ := path_vert_off c₀.d₀ hD c₀ 0 (by omega)
    rw [show offOf c₀.d₀ c + (H.ρ.faceLen f - offOf c₀.d₀ c) = H.ρ.faceLen (H.ρ.face c₀.d₀) by rw [hD]; omega,
      H.ρ.fvert_faceLen c₀.d₀] at hv
    rw [offOf_self, Nat.zero_add] at hv0
    exact hdisj hcc _ hm (by rw [hv, ← hv0]; exact hm0)

/-! ### Blocks of clusters -/

/-- The block of `c` with the route `Q` on the face of `D`. -/
noncomputable def clusterBlock {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (c : Cluster H f) (Q : List ℕ) :
    FaceBlock V :=
  ⟨offOf D c, c.T.path.length, (ClusterType.toFin c.T Q).map c.φ⟩

theorem clusterBlock_ok {H : HK.HKData G} {f : H.ρ.Face} (D : G.Dart) (hD : H.ρ.face D = f)
    (c : Cluster H f) (Q : List ℕ) (hQ : c.T.routeOK (ClusterType.toFin c.T Q) = true)
    (hle : c.T.path.length ≤ (ClusterType.toFin c.T Q).length) : (clusterBlock D c Q).OK H D := by
  obtain ⟨hpath, hnd, hhead, hlast, hon⟩ := c.routePath _ hQ
  have h2 := mrow_two_le_path c
  refine ⟨h2, ?_, hpath, hnd, ?_, ?_, ?_⟩
  · show c.T.path.length ≤ ((ClusterType.toFin c.T Q).map c.φ).length
    rw [List.length_map]
    exact hle
  · show ((ClusterType.toFin c.T Q).map c.φ).head? = some (H.ρ.fvert D (offOf D c))
    rw [hhead, fvert_off D hD c, Nat.add_zero]
  · show ((ClusterType.toFin c.T Q).map c.φ).getLast? =
      some (H.ρ.fvert D (offOf D c + c.T.path.length - 1))
    rw [hlast, fvert_off D hD c, Nat.add_sub_assoc (show 1 ≤ c.T.path.length by omega)]
  · intro x hx hxf
    rw [hD] at hxf
    obtain ⟨i, hi, rfl⟩ := hon x hx hxf
    exact ⟨i, hi, fvert_off D hD c i⟩

/-- Sorted blocks that do not overlap give `BlocksFrom`. -/
theorem blocksFrom_of_pairwise {n : ℕ} : ∀ {t : ℕ} (B : List (FaceBlock V)),
    B.Pairwise (fun b b' => b.s + b.p ≤ b'.s) → (∀ b ∈ B, t ≤ b.s ∧ b.s + b.p ≤ n) → t ≤ n →
    BlocksFrom n t B
  | _, [], _, _, h => h
  | _, b :: B, hP, hB, _ => by
    obtain ⟨hb, hP'⟩ := List.pairwise_cons.1 hP
    exact And.intro (hB b List.mem_cons_self).1 (blocksFrom_of_pairwise B hP'
      (fun b' hb' => ⟨hb b' hb', (hB b' (List.mem_cons_of_mem _ hb')).2⟩) (hB b List.mem_cons_self).2)

/-- The sum of the second entries over the entries with a positive second entry. -/
theorem sum_snd_filter_pos {α : Type*} : ∀ l : List (α × ℕ),
    ((l.filter fun a => decide (0 < a.2)).map Prod.snd).sum = (l.map Prod.snd).sum
  | [] => rfl
  | a :: l => by
    by_cases ha : 0 < a.2
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        sum_snd_filter_pos l]
    · rw [List.filter_cons_of_neg (by simpa using ha), List.map_cons, List.sum_cons, sum_snd_filter_pos l]
      omega

/-! ### The M-row from route compatibility -/

/-- **RouteCompat** (named input of the M-row; R3 as the M-row consumes it): distinct `=P` members of the family
have no common vertex off `f`. Routes lie in the vertex sets, so the routes of any table are then disjoint off
`f`. -/
def RouteCompat {H : HK.HKData G} {f : H.ρ.Face} (R : Finset (Cluster H f)) : Prop :=
  ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → keyIsP (keyOf c) = true → keyIsP (keyOf c') = true →
    ∀ (v : Fin c.T.n) (v' : Fin c'.T.n), c.φ v = c'.φ v' → c.φ v ∈ H.ρ.faceVerts f

/-- `RouteCompat` for every path-disjoint family `R ⊆ Π_f` of a face of length `n`. -/
def RouteCompatAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) → RouteCompat R

/-- The composition step: a list of distinct path-disjoint `=P` members with compatible routes and values in their
text sets, summing to `α(n) - n`, is absurd. -/
theorem mrow_compose_false (H : HK.HKData G) (d₀ : G.Dart) (n : ℕ) (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (h9 : 9 ≤ n) (h127 : n ≤ 127) (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) (hRC : RouteCompat R)
    (L : List (Cluster H (H.ρ.face d₀))) (hLnd : L.Nodup) (hLR : ∀ c ∈ L, c ∈ R)
    (hLP : ∀ c ∈ L, keyIsP (keyOf c) = true) (c₀ : Cluster H (H.ρ.face d₀)) (hc₀ : c₀ ∈ R)
    (w : List ℕ) (hlen : L.length = w.length)
    (hw : ∀ {c ω}, (c, ω) ∈ L.zip w → ω ∈ HK.S4.extSet (HK.S4.fIdx (keyOf c)))
    (hsum : w.sum = HK.S4.alpha n - n) : False := by
  set D := c₀.d₀ with hDdef
  have hD : H.ρ.face D = H.ρ.face d₀ := c₀.face_d₀
  have hDn : H.ρ.faceLen (H.ρ.face D) = n := by rw [hD]; exact hn
  set Z := (L.zip w).filter fun a => decide (0 < a.2) with hZ
  have hZmem : ∀ a ∈ Z, a.1 ∈ L ∧ a.2 ∈ HK.S4.extSet (HK.S4.fIdx (keyOf a.1)) ∧ 0 < a.2 := by
    intro a ha
    rw [hZ, List.mem_filter] at ha
    obtain ⟨ha, hpos⟩ := ha
    refine ⟨(List.of_mem_zip ha).1, hw ha, by simpa using hpos⟩
  have hroute : ∀ a ∈ Z, a.1.T.routeOK (ClusterType.toFin a.1.T (tabRoute a.1 a.2)) = true ∧
      (ClusterType.toFin a.1.T (tabRoute a.1 a.2)).length = a.1.T.path.length + a.2 := fun a ha =>
    tabRoute_spec a.1 a.2 (hLP _ (hZmem a ha).1) (hZmem a ha).2.1 (hZmem a ha).2.2
  set blk : Cluster H (H.ρ.face d₀) × ℕ → FaceBlock V := fun a => clusterBlock D a.1 (tabRoute a.1 a.2)
    with hblk
  set B := Z.map blk with hB
  -- the blocks
  have hBmem : ∀ b ∈ B, ∃ a ∈ Z, blk a = b := fun b hb => List.mem_map.1 hb
  have hBok : ∀ b ∈ B, b.OK H D := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hBmem b hb
    exact clusterBlock_ok D hD a.1 _ (hroute a ha).1 (by rw [(hroute a ha).2]; omega)
  have hBend : ∀ b ∈ B, b.s + b.p ≤ n := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hBmem b hb
    have := off_add_le c₀ a.1 (fun hne => hdisj a.1 (hLR _ (hZmem a ha).1) c₀ hc₀ hne)
    rw [hn] at this
    exact this
  -- distinct entries of `Z` carry distinct clusters
  have hZd : Z.Pairwise fun a a' => a.1 ≠ a'.1 := by
    have h1 : (L.zip w).map Prod.fst = L := List.map_fst_zip (by omega)
    have h2 : ((L.zip w).map Prod.fst).Nodup := by rw [h1]; exact hLnd
    exact (List.pairwise_map.1 h2).sublist List.filter_sublist
  -- relations on blocks
  let ID : FaceBlock V → FaceBlock V → Prop := fun b b' =>
    ∀ q, b.s ≤ q → q < b.s + b.p → b'.s ≤ q → q < b'.s + b'.p → False
  let WD : FaceBlock V → FaceBlock V → Prop := fun b b' => ∀ x ∈ b.W, x ∉ b'.W
  have hIDs : ∀ {b b'}, ID b b' → ID b' b := fun h q h1 h2 h3 h4 => h q h3 h4 h1 h2
  have hWDs : ∀ {b b'}, WD b b' → WD b' b := fun h x hx hx' => h x hx' hx
  have hBID : B.Pairwise ID := by
    rw [hB, List.pairwise_map]
    refine hZd.imp_of_mem fun {a a'} ha ha' hne => ?_
    intro q h1 h2 h3 h4
    exact off_disj D hD a.1 a'.1 (hdisj a.1 (hLR _ (hZmem a ha).1) a'.1 (hLR _ (hZmem a' ha').1) hne) q
      h1 h2 h3 h4
  have hBWD : B.Pairwise WD := by
    rw [hB, List.pairwise_map]
    refine hZd.imp_of_mem fun {a a'} ha ha' hne => ?_
    intro x hx hx'
    have hc := hLR _ (hZmem a ha).1
    have hc' := hLR _ (hZmem a' ha').1
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v', -, hvv⟩ := List.mem_map.1 hx'
    have hf : a.1.φ v ∈ H.ρ.faceVerts (H.ρ.face d₀) :=
      hRC a.1 hc a'.1 hc' hne (hLP _ (hZmem a ha).1) (hLP _ (hZmem a' ha').1) v v' hvv.symm
    have hok := hBok (blk a) (List.mem_map_of_mem ha)
    have hok' := hBok (blk a') (List.mem_map_of_mem ha')
    have hfD : a.1.φ v ∈ H.ρ.faceVerts (H.ρ.face D) := by rw [hD]; exact hf
    obtain ⟨i, hi, hxi⟩ := hok.2.2.2.2.2.2 _ hx hfD
    obtain ⟨i', hi', hxi'⟩ := hok'.2.2.2.2.2.2 _ hx' hfD
    have hend := hBend (blk a) (List.mem_map_of_mem ha)
    have hend' := hBend (blk a') (List.mem_map_of_mem ha')
    have hs : (blk a).s = offOf D a.1 := rfl
    have hp : (blk a).p = a.1.T.path.length := rfl
    have hs' : (blk a').s = offOf D a'.1 := rfl
    have hp' : (blk a').p = a'.1.T.path.length := rfl
    have hpos := H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hDn]; omega) (by rw [hDn]; omega) (hxi.symm.trans hxi')
    exact off_disj D hD a.1 a'.1 (hdisj a.1 hc a'.1 hc' hne) ((blk a).s + i) (by omega) (by omega) (by omega)
      (by omega)
  -- sort by position
  set S := B.mergeSort fun b b' => decide (b.s ≤ b'.s) with hS
  have hperm : S.Perm B := List.mergeSort_perm _ _
  have hSle : S.Pairwise fun b b' => decide (b.s ≤ b'.s) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) B
  have hSmem : ∀ b ∈ S, b ∈ B := fun b hb => hperm.mem_iff.1 hb
  have hSID : S.Pairwise ID := (hperm.pairwise_iff hIDs).2 hBID
  have hSWD : S.Pairwise WD := (hperm.pairwise_iff hWDs).2 hBWD
  have hSsort : S.Pairwise fun b b' => b.s + b.p ≤ b'.s := by
    refine (hSle.and hSID).imp_of_mem fun {b b'} hb hb' h => ?_
    obtain ⟨h1, h2⟩ := h
    simp only [decide_eq_true_eq] at h1
    have hp' := (hBok b' (hSmem b' hb')).1
    by_contra hlt
    exact h2 b'.s h1 (by omega) le_rfl (by omega)
  have hSB : BlocksFrom (H.ρ.faceLen (H.ρ.face D)) 0 S := by
    rw [hDn]
    exact blocksFrom_of_pairwise S hSsort (fun b hb => ⟨Nat.zero_le _, hBend b (hSmem b hb)⟩) (by omega)
  -- the length
  have hlenS : (S.map FaceBlock.p).sum = (B.map FaceBlock.p).sum := (hperm.map _).sum_eq
  have hlenW : (S.map fun b => b.W.length).sum = (B.map fun b => b.W.length).sum := (hperm.map _).sum_eq
  have hBW : (B.map fun b => b.W.length).sum = (B.map FaceBlock.p).sum + (Z.map Prod.snd).sum := by
    rw [hB, List.map_map, List.map_map]
    have : (Z.map ((fun b : FaceBlock V => b.W.length) ∘ blk)) =
        Z.map fun a => (FaceBlock.p ∘ blk) a + a.2 := by
      apply List.map_congr_left
      intro a ha
      show ((ClusterType.toFin a.1.T (tabRoute a.1 a.2)).map a.1.φ).length = a.1.T.path.length + a.2
      rw [List.length_map]
      exact (hroute a ha).2
    rw [this, List.sum_map_add]
  have hZsum : (Z.map Prod.snd).sum = w.sum := by
    rw [hZ, sum_snd_filter_pos, List.map_snd_zip (by omega)]
  have hαn : n < HK.S4.alpha n := HK.S4.lt_alpha n
  have hU : HK.S4.alpha n ∈ HK.U7 := by
    rcases HK.S4.alpha_mem h9 h127 with h | h | h | h <;> rw [h] <;> decide
  refine Erdos64.Planar.HK.S3.HKData.blocks_false H D S (fun b hb => hBok b (hSmem b hb)) hSB hSWD
    (HK.S4.alpha n) ?_ hU
  rw [hlenS, hlenW, hBW, hZsum, hsum, hDn]
  omega

/-- **Form A of the M-row** (`9 ≤ n ≤ 127`): route compatibility at `n` gives the M-row at `n`. -/
theorem mrowAt_of_routeCompat (H : HK.HKData G) (n : ℕ) (h9 : 9 ≤ n) (h127 : n ≤ 127)
    (hRC : RouteCompatAt H n) : MRowAt H n := by
  intro d₀ hn R hR hdisj h2
  have hRCR := hRC d₀ hn R hR hdisj
  set P := R.filter fun c => keyIsP (keyOf c) = true with hP
  have hcardP : ∑ c ∈ R, pForm (keyOf c) = ((P.card : ℕ) : ℤ) := by
    rw [hP, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold pForm
    split_ifs <;> simp_all
  have h2P : 2 ≤ P.card := by
    have : (2 : ℤ) ≤ ((P.card : ℕ) : ℤ) := hcardP ▸ h2
    exact_mod_cast this
  have hsumP : ∑ c ∈ R, keyM (keyOf c) = ∑ c ∈ P, keyM (keyOf c) := by
    rw [hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rfl
    · obtain ⟨h1, h36, -⟩ := keyOf_spec c
      exact keyM_of_not_P (keyOf c) (by omega) (by simpa using h)
  by_contra hcon
  push_neg at hcon
  have hS : HK.S4.alpha n - n ≤ ∑ c ∈ P, keyM (keyOf c) := by
    by_contra hlt
    push_neg at hlt
    have hαn : n < HK.S4.alpha n := HK.S4.lt_alpha n
    have h1 : ∑ c ∈ R, keyM (keyOf c) + n + 1 ≤ HK.S4.alpha n := by rw [hsumP]; omega
    have h1' : ((∑ c ∈ R, keyM (keyOf c) : ℕ) : ℚ) + n + 1 ≤ (HK.S4.alpha n : ℚ) := by exact_mod_cast h1
    push_cast at h1'
    linarith
  -- the list of `=P` members and their shape indices
  set L := P.toList with hL
  have hLnd : L.Nodup := Finset.nodup_toList P
  have hLlen : L.length = P.card := Finset.length_toList P
  have hLmem : ∀ c ∈ L, c ∈ P := fun c hc => Finset.mem_toList.1 hc
  have hLR : ∀ c ∈ L, c ∈ R := fun c hc => (Finset.mem_filter.1 (hLmem c hc)).1
  have hLP : ∀ c ∈ L, keyIsP (keyOf c) = true := fun c hc => (Finset.mem_filter.1 (hLmem c hc)).2
  have hsumL : (L.map fun c => HK.S4.extM (HK.S4.fIdx (keyOf c))).sum = ∑ c ∈ P, keyM (keyOf c) := by
    rw [← Finset.sum_map_toList P]
    congr 1
    apply List.map_congr_left
    intro c hc
    obtain ⟨h1, h36, -⟩ := keyOf_spec c
    exact (mrow_keyM_fIdx (keyOf c) (by omega) (hLP c hc)).symm
  obtain ⟨w, hw, hwsum⟩ := HK.S4.exists_values_alpha (n := n) (L.map fun c => HK.S4.fIdx (keyOf c))
    (by rw [List.length_map]; omega) (by rw [List.map_map]; exact hS.trans_eq hsumL.symm)
  have hw' := List.forall₂_map_left_iff.1 hw
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hw'
  have hLne : L ≠ [] := by
    intro h
    rw [h] at hLlen
    simp at hLlen
    omega
  obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil L hLne
  exact mrow_compose_false H d₀ n hn h9 h127 R hdisj hRCR L hLnd hLR hLP c₀ (hLR c₀ hc₀) w hlen
    (fun h => hzip h) hwsum

/-! ### R3 per key pair -/

/-- **R3 per key pair and length** (the production unit; `TdxPairAt` with P-disjoint placements): two clusters of
`Π_f` of the oriented types `tdxT1 k1 o`, `tdxT2 k2 o`, with `P(c2)` placed at `a` after `P(c1)` and before the
end of `f`, have no common vertex off `f`. -/
def R3PairAt (H : HK.HKData G) (n k1 k2 : ℕ) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = Tree.tdxT1 k1 o →
    c2.T = Tree.tdxT2 k2 o → H.ρ.faceLen f = n → Tree.tdxM k1 ≤ a → a + Tree.tdxM k2 ≤ n →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
    ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f

/-- The R3 pairs of all sorted `=P` key pairs at `n` give route compatibility at `n`. -/
theorem routeCompatAt_of_pairs (H : HK.HKData G) (n : ℕ)
    (hP : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H n k1 k2) :
    RouteCompatAt H n := by
  intro d₀ hn R hR hdisj
  have key : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → keyIsP (keyOf c) = true → keyIsP (keyOf c') = true →
      keyOf c ≤ keyOf c' → ∀ (v : Fin c.T.n) (v' : Fin c'.T.n), c.φ v = c'.φ v' →
      c.φ v ∈ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro c hc c' hc' hne hPc hPc' hle v v' heq
    obtain ⟨hoff, hfd⟩ := offOf_spec c.d₀ c.face_d₀ c'
    have hfl : H.ρ.faceLen (H.ρ.face c.d₀) = n := by rw [c.face_d₀]; exact hn
    have hle1 : Tree.tdxM (keyOf c) ≤ offOf c.d₀ c' := by
      rw [← pathLen_keyOf c]
      by_contra hlt
      push_neg at hlt
      have h2' := mrow_two_le_path c'
      exact off_disj c.d₀ c.face_d₀ c c' (hdisj c hc c' hc' hne) (offOf c.d₀ c') (by rw [offOf_self]; omega)
        (by rw [offOf_self]; omega) le_rfl (by omega)
    have hle2 : offOf c.d₀ c' + Tree.tdxM (keyOf c') ≤ n := by
      rw [← pathLen_keyOf c', ← hn]
      exact off_add_le c c' (fun hne' => hdisj c' hc' c hc hne')
    exact hP (keyOf c) (keyOf c') hPc hPc' hle (H.ρ.face d₀) c c' (Tree.tdxOrient (mirOf c) (mirOf c'))
      (offOf c.d₀ c') (Tree.tdxOrient_lt _ _) (by rw [Tree.tdxT1_orient]; exact mirOf_spec c)
      (by rw [Tree.tdxT2_orient]; exact mirOf_spec c') hn hle1 hle2 hfd.symm (hR c hc) (hR c' hc') v v' heq
  intro c hc c' hc' hne hPc hPc' v v' heq
  rcases le_total (keyOf c) (keyOf c') with hle | hle
  · exact key c hc c' hc' hne hPc hPc' hle v v' heq
  · rw [heq]
    exact key c' hc' c hc (Ne.symm hne) hPc' hPc hle v' v heq.symm

/-- **The M-row from the R3 pairs** (`9 ≤ n ≤ 127`). -/
theorem mrowAt_of_r3 (H : HK.HKData G) (n : ℕ) (h9 : 9 ≤ n) (h127 : n ≤ 127)
    (hP : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H n k1 k2) : MRowAt H n :=
  mrowAt_of_routeCompat H n h9 h127 (routeCompatAt_of_pairs H n hP)

/-- **The M-row at 20..24 from the R3 pairs.** -/
theorem mrowAt_of_r3_20to24 (H : HK.HKData G)
    (hP : ∀ n, 20 ≤ n → n ≤ 24 → ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 →
      R3PairAt H n k1 k2) : ∀ n, 20 ≤ n → n ≤ 24 → MRowAt H n :=
  fun n h20 h24 => mrowAt_of_r3 H n (by omega) (by omega) (hP n h20 h24)

/-- The same M-row at 25..31 (no open R3 leaf is known there). -/
theorem mrowAt_of_r3_25to31 (H : HK.HKData G)
    (hP : ∀ n, 25 ≤ n → n ≤ 31 → ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 →
      R3PairAt H n k1 k2) : ∀ n, 25 ≤ n → n ≤ 31 → MRowAt H n :=
  fun n h25 h31 => mrowAt_of_r3 H n (by omega) (by omega) (hP n h25 h31)

/-- The same M-row at 57..63 (no open R3 leaf is known there). -/
theorem mrowAt_of_r3_57to63 (H : HK.HKData G)
    (hP : ∀ n, 57 ≤ n → n ≤ 63 → ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 →
      R3PairAt H n k1 k2) : ∀ n, 57 ≤ n → n ≤ 63 → MRowAt H n :=
  fun n h57 h63 => mrowAt_of_r3 H n (by omega) (by omega) (hP n h57 h63)

/-- **Faces of length 20 to 24** (`brg_face20to24` with the M-row input replaced by the R3 pairs at `20..24`). -/
theorem brg_face20to24_of_r3 (H : HK.HKData G) (Lmin : ℕ) (hL : Lmin ≤ 20)
    (hCtc : ∀ p ∈ Tree.ctcOpenPairs, p ≠ (25, 25) → Tree.TdxPairOK H Lmin p.1 p.2)
    (h2525 : Tree.TdxPairOK H Lmin 25 25)
    (h27 : ∀ n, 20 ≤ n → n ≤ 24 → TdxPairAt H n 27 27)
    (hCP : ∀ n, 20 ≤ n → n ≤ 24 → ChainPosAt H n) (hV : ∀ n, 20 ≤ n → n ≤ 24 → VsAt H n)
    (hR3 : ∀ n, 20 ≤ n → n ≤ 24 → ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 →
      R3PairAt H n k1 k2)
    (hT : ∀ n, 20 ≤ n → n ≤ 24 → ChfTableAt H n allKeys t54max) :
    ∀ n, 20 ≤ n → n ≤ 24 → BoundMidLowAt H n :=
  brg_face20to24 H Lmin hL hCtc h2525 h27 hCP hV (mrowAt_of_r3_20to24 H hR3) hT

end Erdos64.Planar.Top.Brg

end

#print axioms Erdos64.Planar.Top.Brg.tabRoute_spec
#print axioms Erdos64.Planar.Top.Brg.clusterBlock_ok
#print axioms Erdos64.Planar.Top.Brg.mrow_compose_false
#print axioms Erdos64.Planar.Top.Brg.mrowAt_of_routeCompat
#print axioms Erdos64.Planar.Top.Brg.routeCompatAt_of_pairs
#print axioms Erdos64.Planar.Top.Brg.mrowAt_of_r3
#print axioms Erdos64.Planar.Top.Brg.mrowAt_of_r3_20to24
#print axioms Erdos64.Planar.Top.Brg.mrowAt_of_r3_25to31
#print axioms Erdos64.Planar.Top.Brg.mrowAt_of_r3_57to63
#print axioms Erdos64.Planar.Top.Brg.brg_face20to24_of_r3
