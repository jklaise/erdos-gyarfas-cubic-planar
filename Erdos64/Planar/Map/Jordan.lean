/-
Erdős Problem 64 for cubic planar graphs. Track M, target M3: the Jordan separation of a cycle by
the faces of a connected rotation system with Euler's formula. Also the bridge lemma (M4).
-/
module

public import Erdos64.Planar.Map.Cubic
public import Erdos64.Planar.Map.Duality
public import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# Jordan separation by the faces

Let `G` be connected, and let `ρ : RotationSystem G` satisfy Euler's formula
`#V + #faces = #E + 2`.

* `Erdos64.Planar.edgeIndicator c`: the indicator of the edges of a cycle `c`, as an edge vector.
* `Erdos64.Planar.sum_edgeIndicator_mul`: the parity of the number of edges of a closed trail at a
  vertex `w` is the sum of the indicator over the edges through `w`.
* `Erdos64.Planar.edgeIndicator_mem_cycleSpace`: the indicator of a cycle is in the cycle space.
* `Erdos64.Planar.RotationSystem.exists_faceSet_of_cycle` (M3): for each cycle `c` there is a finset
  `S` of faces with `d.edge ∈ c.edges ↔ (ρ.face d ∈ S ↔ ρ.face d.symm ∉ S)` for every dart `d`.
* `Erdos64.Planar.RotationSystem.OnSide`: the side of a vertex `x` with respect to `S`: all darts at
  `x` have their face in `S`. For vertices off the cycle, all darts at `x` are on the same side
  (`face_mem_iff_of_fst_eq`), and adjacent vertices off the cycle are on the same side
  (`onSide_iff_of_adj`). So a walk from one side to the other meets the cycle
  (`walk_meets_cycle`).
* `Erdos64.Planar.RotationSystem.isBridge_of_face_eq` (M4, bridge lemma): if the two darts of an
  edge have the same face, the edge is a bridge.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset Function

section CycleParity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The indicator, over `ZMod 2`, of the edges of a walk, as an edge vector of `G`. -/
def edgeIndicator {u : V} (c : G.Walk u u) : G.edgeSet → ZMod 2 :=
  fun e => if e.1 ∈ c.edges then 1 else 0

/-- For a closed trail `c` and a vertex `w`, the sum over the edges of `G` through `w` of the
indicator of the edges of `c` is the number of edges of `c` through `w`, modulo `2`. -/
theorem sum_edgeIndicator_mul {u : V} (c : G.Walk u u) (hc : c.edges.Nodup) (w : V) :
    ∑ e : G.edgeSet, (if e.1 ∈ c.edges then (1 : ZMod 2) else 0) * (if w ∈ e.1 then 1 else 0) =
      ((c.edges.countP fun e => decide (w ∈ e) : ℕ) : ZMod 2) := by
  let F : Sym2 V → ZMod 2 := fun s =>
    (if s ∈ c.edges then (1 : ZMod 2) else 0) * (if w ∈ s then 1 else 0)
  have h1 : ∑ e : G.edgeSet, F e.1 = ∑ s ∈ G.edgeFinset, F s :=
    (Finset.sum_subtype G.edgeFinset (fun x => G.mem_edgeFinset) F).symm
  have hsub : c.edges.toFinset ⊆ G.edgeFinset := fun s hs =>
    G.mem_edgeFinset.2 (c.edges_subset_edgeSet (List.mem_toFinset.1 hs))
  have h2 : ∑ s ∈ G.edgeFinset, F s = ∑ s ∈ c.edges.toFinset, F s := by
    refine (Finset.sum_subset hsub fun s _ hs => ?_).symm
    have hs' : s ∉ c.edges := fun h => hs (List.mem_toFinset.2 h)
    simp only [F]
    rw [if_neg hs', zero_mul]
  have h3 : ∑ s ∈ c.edges.toFinset, F s =
      ∑ s ∈ c.edges.toFinset, (if w ∈ s then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [F]
    rw [if_pos (List.mem_toFinset.1 hs), one_mul]
  have h4 : ∑ s ∈ c.edges.toFinset, (if w ∈ s then (1 : ZMod 2) else 0) =
      ((c.edges.toFinset.filter fun s => w ∈ s).card : ZMod 2) := by
    rw [Finset.sum_boole]
  have h5 : (c.edges.toFinset.filter fun s => w ∈ s).card =
      c.edges.countP fun e => decide (w ∈ e) := by
    have hset : c.edges.toFinset.filter (fun s => w ∈ s) =
        (c.edges.filter fun e => decide (w ∈ e)).toFinset := by
      ext s
      simp [List.mem_filter]
    rw [hset, List.toFinset_card_of_nodup (List.Nodup.filter _ hc),
      List.countP_eq_length_filter]
  calc ∑ e : G.edgeSet, (if e.1 ∈ c.edges then (1 : ZMod 2) else 0) * (if w ∈ e.1 then 1 else 0)
      = ∑ e : G.edgeSet, F e.1 := rfl
    _ = ∑ s ∈ G.edgeFinset, F s := h1
    _ = ∑ s ∈ c.edges.toFinset, F s := h2
    _ = ∑ s ∈ c.edges.toFinset, (if w ∈ s then (1 : ZMod 2) else 0) := h3
    _ = ((c.edges.toFinset.filter fun s => w ∈ s).card : ZMod 2) := h4
    _ = ((c.edges.countP fun e => decide (w ∈ e) : ℕ) : ZMod 2) := by rw [h5]

/-- The indicator of the edges of a cycle lies in the cycle space: every vertex meets an even number
of the edges of a closed trail. -/
theorem edgeIndicator_mem_cycleSpace {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    edgeIndicator c ∈ cycleSpace G := by
  refine LinearMap.mem_ker.2 ?_
  funext w
  rw [incidence_apply, Pi.zero_apply]
  unfold edgeIndicator
  have htrail : c.IsTrail := ((Walk.isCycle_def c).1 hc).1
  rw [sum_edgeIndicator_mul c htrail.edges_nodup w, ZMod.natCast_eq_zero_iff_even]
  exact (htrail.even_countP_edges_iff w).2 (fun h => absurd rfl h)

end CycleParity

namespace RotationSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (ρ : RotationSystem G)

/-- The value of `∑_f S f ∂f` at the edge of a dart `d` is `S (ρ.face d) + S (ρ.face d.symm)`. -/
theorem faceBoundaryMap_dart (S : ρ.Face → ZMod 2) (d : G.Dart) :
    faceBoundaryMap ρ S ⟨d.edge, d.edge_mem⟩ = S (ρ.face d) + S (ρ.face d.symm) := by
  simp only [faceBoundaryMap, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [sum_faceBoundary_apply]
  exact sum_edge_darts ρ S d

/-- In `ZMod 2`: if `[P] = a + b`, then `P` holds exactly when one of `a`, `b` is `1`. -/
theorem zmod_two_iff_aux (a b : ZMod 2) (P : Prop) [Decidable P]
    (h : (if P then (1 : ZMod 2) else 0) = a + b) : P ↔ (a = 1 ↔ ¬ b = 1) := by
  have key1 : ∀ a b : ZMod 2, (1 : ZMod 2) = a + b → (a = 1 ↔ ¬ b = 1) := by decide
  have key0 : ∀ a b : ZMod 2, (0 : ZMod 2) = a + b → ¬ (a = 1 ↔ ¬ b = 1) := by decide
  by_cases hP : P
  · rw [if_pos hP] at h
    exact iff_of_true hP (key1 a b h)
  · rw [if_neg hP] at h
    exact iff_of_false hP (key0 a b h)

/-- **Jordan separation by the faces (M3).** Let `G` be connected, and let `ρ` satisfy Euler's
formula with equality. For each cycle `c` of `G` there is a finset `S` of faces such that, for every
dart `d`, the edge of `d` lies on `c` if and only if exactly one of `ρ.face d` and `ρ.face d.symm`
lies in `S`. -/
theorem exists_faceSet_of_cycle (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (hE : G.edgeSet.Nonempty)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ S : Finset ρ.Face, ∀ d : G.Dart,
      d.edge ∈ c.edges ↔ (ρ.face d ∈ S ↔ ρ.face d.symm ∉ S) := by
  have hB : edgeIndicator c ∈ ρ.dualCutSpace := by
    rw [dualCutSpace_eq_cycleSpace ρ hconn hE heuler]
    exact edgeIndicator_mem_cycleSpace hc
  obtain ⟨S, hS⟩ := LinearMap.mem_range.1 hB
  refine ⟨Finset.univ.filter fun f => S f = 1, fun d => ?_⟩
  have hval := congrFun hS ⟨d.edge, d.edge_mem⟩
  rw [faceBoundaryMap_dart] at hval
  have hval' : (if d.edge ∈ c.edges then (1 : ZMod 2) else 0) =
      S (ρ.face d) + S (ρ.face d.symm) := hval.symm
  have key := zmod_two_iff_aux (S (ρ.face d)) (S (ρ.face d.symm)) (d.edge ∈ c.edges) hval'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact key

/-- Jordan separation by the faces (M3), with the nonemptiness of the edge set derived from
the cycle: a cycle has at least three edges. -/
theorem exists_faceSet_of_isCycle (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ S : Finset ρ.Face, ∀ d : G.Dart,
      d.edge ∈ c.edges ↔ (ρ.face d ∈ S ↔ ρ.face d.symm ∉ S) := by
  have hlen : 0 < c.edges.length := by
    rw [Walk.length_edges]
    have := hc.three_le_length
    omega
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hlen
  exact exists_faceSet_of_cycle ρ hconn heuler ⟨e, c.edges_subset_edgeSet he⟩ hc

/-- The side of a vertex `x` with respect to a finset `S` of faces: all darts at `x` have their face
in `S`. For a vertex off the cycle, either all darts at `x` have their face in `S`, or none has. -/
def OnSide (S : Finset ρ.Face) (x : V) : Prop := ∀ d : G.Dart, d.fst = x → ρ.face d ∈ S

/-- Off the cycle, the faces of the darts at a vertex `x` are either all in `S` or all outside
`S`: the rotation at `x` moves between the two faces of each edge at `x`, and the two faces of an
edge not on the cycle are on the same side. -/
theorem face_mem_iff_of_fst_eq {u : V} {c : G.Walk u u} {S : Finset ρ.Face}
    (hS : ∀ d : G.Dart, d.edge ∈ c.edges ↔ (ρ.face d ∈ S ↔ ρ.face d.symm ∉ S))
    {x : V} (hx : x ∉ c.support) {d e : G.Dart} (hd : d.fst = x) (he : e.fst = x) :
    ρ.face d ∈ S ↔ ρ.face e ∈ S := by
  have hstep : ∀ y : G.Dart, y.fst = x → (ρ.face (ρ.rot y) ∈ S ↔ ρ.face y ∈ S) := by
    intro y hy
    have hnot : y.edge ∉ c.edges := fun h => hx (hy ▸ c.fst_mem_support_of_mem_edges h)
    have hiff : ρ.face y ∈ S ↔ ρ.face y.symm ∈ S := by
      have h := hS y
      tauto
    rw [ρ.face_rot]
    exact hiff.symm
  have hiter : ∀ n : ℕ, (ρ.face ((⇑ρ.rot)^[n] d) ∈ S ↔ ρ.face d ∈ S) := by
    intro n
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hfix : ((⇑ρ.rot)^[n] d).fst = x := by
        rw [fst_rot_iterate, hd]
      exact (hstep _ hfix).trans ih
  obtain ⟨n, hn⟩ := (ρ.sameCycle_of_fst_eq d e (hd.trans he.symm)).exists_nat_pow_eq
  rw [← hn, ← Equiv.Perm.iterate_eq_pow]
  exact (hiter n).symm

/-- Adjacent vertices off the cycle are on the same side. -/
theorem onSide_iff_of_adj {u : V} {c : G.Walk u u} {S : Finset ρ.Face}
    (hS : ∀ d : G.Dart, d.edge ∈ c.edges ↔ (ρ.face d ∈ S ↔ ρ.face d.symm ∉ S))
    {x y : V} (hxy : G.Adj x y) (hx : x ∉ c.support) (hy : y ∉ c.support) :
    ρ.OnSide S x ↔ ρ.OnSide S y := by
  let d₀ : G.Dart := ⟨(x, y), hxy⟩
  have hd₀ : d₀.fst = x := rfl
  have hd₀' : d₀.symm.fst = y := rfl
  have h1 : ρ.OnSide S x ↔ ρ.face d₀ ∈ S :=
    ⟨fun h => h d₀ hd₀, fun h d hd => (face_mem_iff_of_fst_eq ρ hS hx hd hd₀).2 h⟩
  have h2 : ρ.OnSide S y ↔ ρ.face d₀.symm ∈ S :=
    ⟨fun h => h d₀.symm hd₀', fun h d hd => (face_mem_iff_of_fst_eq ρ hS hy hd hd₀').2 h⟩
  have hnot : d₀.edge ∉ c.edges := fun h => hx (hd₀ ▸ c.fst_mem_support_of_mem_edges h)
  have h3 : ρ.face d₀ ∈ S ↔ ρ.face d₀.symm ∈ S := by
    have h := hS d₀
    tauto
  rw [h1, h2]
  exact h3

/-- A walk whose vertices are all off the cycle stays on one side. -/
theorem onSide_iff_of_walk {u : V} {c : G.Walk u u} {S : Finset ρ.Face}
    (hS : ∀ d : G.Dart, d.edge ∈ c.edges ↔ (ρ.face d ∈ S ↔ ρ.face d.symm ∉ S))
    {x y : V} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∉ c.support) :
    ρ.OnSide S x ↔ ρ.OnSide S y := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b e h p ih =>
    have ha : a ∉ c.support := hp a (by simp)
    have hb : b ∉ c.support := hp b (by simp)
    have hp' : ∀ z ∈ p.support, z ∉ c.support := fun z hz => hp z (by simp [hz])
    exact (onSide_iff_of_adj ρ hS h ha hb).trans (ih hp')

/-- Every walk from a vertex of one side to a vertex of the other side meets the cycle. -/
theorem walk_meets_cycle {u : V} {c : G.Walk u u} {S : Finset ρ.Face}
    (hS : ∀ d : G.Dart, d.edge ∈ c.edges ↔ (ρ.face d ∈ S ↔ ρ.face d.symm ∉ S))
    {x y : V} (p : G.Walk x y) (hxy : ¬ (ρ.OnSide S x ↔ ρ.OnSide S y)) :
    ∃ z ∈ p.support, z ∈ c.support := by
  by_contra hcon
  have hp : ∀ z ∈ p.support, z ∉ c.support := fun z hz hzc => hcon ⟨z, hz, hzc⟩
  exact hxy (onSide_iff_of_walk ρ hS p hp)

/-- **Bridge lemma (M4).** If the two darts of an edge have the same face, the edge is a bridge. -/
theorem isBridge_of_face_eq (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (d : G.Dart)
    (h : ρ.face d = ρ.face d.symm) : G.IsBridge d.edge := by
  rw [isBridge_iff_forall_cycle_notMem d.edge_mem]
  intro u p hp hmem
  obtain ⟨S, hS⟩ := exists_faceSet_of_cycle ρ hconn heuler ⟨d.edge, d.edge_mem⟩ hp
  have h1 := (hS d).1 hmem
  rw [h] at h1
  tauto

/-- The sum of all face boundaries is zero: each edge has two darts, one face on each side. -/
theorem faceBoundaryMap_const_one :
    faceBoundaryMap ρ (fun _ => (1 : ZMod 2)) = 0 := by
  funext e
  have hd : ∃ d : G.Dart, d.edge = e.1 := by
    obtain ⟨x, he⟩ := e
    induction x using Sym2.ind with
    | h a b => exact ⟨⟨(a, b), he⟩, rfl⟩
  obtain ⟨d, hdE⟩ := hd
  have hEe : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext hdE.symm
  rw [hEe, faceBoundaryMap_dart]
  show (1 : ZMod 2) + 1 = 0
  decide

/-- **Exact dual cut space dimension.** For a connected graph with a dart `d₀`,
`finrank B(D) + 1 = #faces`. -/
theorem finrank_dualCutSpace_eq (hconn : G.Connected) (d₀ : G.Dart) :
    Module.finrank (ZMod 2) ρ.dualCutSpace + 1 = Fintype.card ρ.Face := by
  have hne : (fun _ : ρ.Face => (1 : ZMod 2)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (ρ.face d₀))
  have hle : Submodule.span (ZMod 2) {(fun _ : ρ.Face => (1 : ZMod 2))} ≤
      LinearMap.ker (faceBoundaryMap ρ) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact faceBoundaryMap_const_one ρ
  have hge := Submodule.finrank_mono hle
  rw [finrank_span_singleton hne] at hge
  have hle2 := finrank_ker_faceBoundaryMap_le ρ hconn d₀
  have h := LinearMap.finrank_range_add_finrank_ker (faceBoundaryMap ρ)
  rw [Module.finrank_fintype_fun_eq_card] at h
  unfold dualCutSpace
  omega

/-- The edge of a dart that is not a bridge has its two faces distinct. -/
theorem face_ne_symm_of_not_isBridge (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (d : G.Dart)
    (hb : ¬ G.IsBridge d.edge) : ρ.face d ≠ ρ.face d.symm :=
  fun h => hb (isBridge_of_face_eq ρ hconn heuler d h)

end RotationSystem

end Erdos64.Planar
