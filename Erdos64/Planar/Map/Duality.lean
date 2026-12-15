/-
Erdős Problem 64 for cubic planar graphs. Track M, target M2: the cycle space and the dual cut
space of a rotation system, over `ZMod 2`.
-/
module

public import Erdos64.Planar.Map.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Duality over `ZMod 2`: the cycle space and the dual cut space

For a simple graph `G` on a finite type `V`, the edges are the elements of `G.edgeSet`, and the
edge vectors are the functions `G.edgeSet → ZMod 2`.

* `Erdos64.Planar.incidence G` is the incidence map. `Erdos64.Planar.cycleSpace G` is its kernel:
  the edge vectors with even degree at every vertex.
* `Erdos64.Planar.RotationSystem.faceBoundary ρ f` is the boundary `∂f` of a face `f`: the parity
  of the number of darts of each edge in `f`. `Erdos64.Planar.RotationSystem.dualCutSpace ρ` is
  the span of the face boundaries.

The results, for a connected graph `G` and a rotation system `ρ` of `G`:

* `ρ.dualCutSpace_le_cycleSpace`: `B(D) ≤ Z(G)`, with no planarity hypothesis.
* `Erdos64.Planar.finrank_cycleSpace_add`: `finrank Z(G) + #V ≤ #E + 1`.
* `ρ.card_faces_le_finrank_dualCutSpace_add_one`: `#faces ≤ finrank B(D) + 1`.
* `ρ.genus_inequality`: `#V + #faces ≤ #E + 2` (Euler's inequality).
* `ρ.dualCutSpace_eq_cycleSpace`: if Euler's formula holds with equality, then `B(D) = Z(G)`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset Function

section EdgeSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The incidence map of `G` over `ZMod 2`: an edge vector `x` goes to the vector whose entry at a
vertex `w` is the sum of the entries of `x` at the edges through `w`. -/
def incidence : (G.edgeSet → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  Fintype.linearCombination (ZMod 2)
    (fun e : G.edgeSet => fun w : V => if w ∈ (e : Sym2 V) then (1 : ZMod 2) else 0)

/-- The cycle space of `G` over `ZMod 2`: the edge vectors with even degree at every vertex. -/
def cycleSpace : Submodule (ZMod 2) (G.edgeSet → ZMod 2) := LinearMap.ker (incidence G)

/-- The incidence map at a vertex `w`: the sum of the entries of `x` at the edges through `w`. -/
theorem incidence_apply (x : G.edgeSet → ZMod 2) (w : V) :
    incidence G x w = ∑ e : G.edgeSet, x e * (if w ∈ (e : Sym2 V) then (1 : ZMod 2) else 0) := by
  simp [incidence, Fintype.linearCombination_apply, Finset.sum_apply]

/-- A sum over the edges of a function that is nonzero only on the edge of a dart. -/
theorem sum_ite_edge (d : G.Dart) (X : G.edgeSet → ZMod 2) :
    ∑ e : G.edgeSet, (if d.edge = e.1 then X e else 0) = X ⟨d.edge, d.edge_mem⟩ := by
  rw [Finset.sum_eq_single ⟨d.edge, d.edge_mem⟩]
  · simp
  · intro e _ he
    rw [if_neg]
    intro h
    exact he (Subtype.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The push of a function on the darts to the edges: the sum over the darts of each edge. -/
def pushEdge (g : G.Dart → ZMod 2) : G.edgeSet → ZMod 2 :=
  fun e => ∑ d : G.Dart, if d.edge = e.1 then g d else 0

/-- Adjointness of the push: the sum of `pushEdge g` against `h` is the sum of `g` against `h` at
the edges of the darts. -/
theorem sum_pushEdge_mul (g : G.Dart → ZMod 2) (h : G.edgeSet → ZMod 2) :
    ∑ e : G.edgeSet, pushEdge G g e * h e = ∑ d : G.Dart, g d * h ⟨d.edge, d.edge_mem⟩ := by
  simp only [pushEdge, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact sum_ite_edge G d (fun e => g d * h e)

/-- In characteristic `2`: `x + x = 0` for a vertex vector `x`. -/
theorem self_add_self_fun (x : V → ZMod 2) : x + x = 0 := by
  funext w
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h2 (x w)

/-- The incidence of the single edge `s(u, v)` is the sum of the two vertex vectors `u` and `v`. -/
theorem incidence_single_edge {u v : V} (h : G.Adj u v) :
    incidence G (Pi.single (⟨s(u, v), h⟩ : G.edgeSet) 1) = Pi.single u 1 + Pi.single v 1 := by
  have huv : u ≠ v := h.ne
  funext w
  rw [incidence_apply]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
    if_true, Pi.add_apply]
  by_cases hu : w = u <;> by_cases hv : w = v <;> simp_all [Sym2.mem_iff]

/-- Along a walk from `u` to `v`, the vector `δ u + δ v` is in the image of the incidence map. -/
theorem pair_mem_range {u v : V} (p : G.Walk u v) :
    (Pi.single u (1 : ZMod 2) + Pi.single v (1 : ZMod 2) : V → ZMod 2) ∈
      LinearMap.range (incidence G) := by
  induction p with
  | nil =>
    rw [self_add_self_fun]
    exact Submodule.zero_mem _
  | @cons a b c h p ih =>
    have hab : (Pi.single a (1 : ZMod 2) + Pi.single b (1 : ZMod 2) : V → ZMod 2) ∈
        LinearMap.range (incidence G) :=
      LinearMap.mem_range.2 ⟨_, incidence_single_edge G h⟩
    have h2 : (Pi.single b (1 : ZMod 2) + Pi.single b (1 : ZMod 2) : V → ZMod 2) = 0 :=
      self_add_self_fun _
    have heq : (Pi.single a (1 : ZMod 2) + Pi.single c (1 : ZMod 2) : V → ZMod 2) =
        (Pi.single a (1 : ZMod 2) + Pi.single b (1 : ZMod 2) : V → ZMod 2) +
          (Pi.single b (1 : ZMod 2) + Pi.single c (1 : ZMod 2) : V → ZMod 2) := by
      rw [show (Pi.single a (1 : ZMod 2) + Pi.single b (1 : ZMod 2) : V → ZMod 2) +
          (Pi.single b (1 : ZMod 2) + Pi.single c (1 : ZMod 2) : V → ZMod 2) =
          (Pi.single a (1 : ZMod 2) + Pi.single c (1 : ZMod 2) : V → ZMod 2) +
          (Pi.single b (1 : ZMod 2) + Pi.single b (1 : ZMod 2) : V → ZMod 2) by abel,
        h2, add_zero]
    rw [heq]
    exact Submodule.add_mem _ hab ih

/-- The total sum of the entries, as a linear map to `ZMod 2`. -/
def vertexSum : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Fintype.linearCombination (ZMod 2) (fun _ : V => (1 : ZMod 2))

/-- The total sum map is the sum of the entries. -/
theorem vertexSum_apply (w : V → ZMod 2) : vertexSum w = ∑ v, w v := by
  simp [vertexSum, Fintype.linearCombination_apply]

/-- For a connected graph, the vectors of even total sum lie in the image of the incidence map. -/
theorem ker_vertexSum_le_range (hconn : G.Connected) :
    LinearMap.ker (vertexSum (V := V)) ≤ LinearMap.range (incidence G) := by
  intro w hw
  rw [LinearMap.mem_ker, vertexSum_apply] at hw
  obtain ⟨v₀⟩ := hconn.nonempty
  have key : w = ∑ v, w v • (Pi.single v (1 : ZMod 2) + Pi.single v₀ 1) := by
    funext x
    rw [Finset.sum_apply]
    have h1 : ∑ v, w v * (if x = v then (1 : ZMod 2) else 0) = w x := by
      simp [mul_ite]
    have h2 : ∑ v, w v * (if x = v₀ then (1 : ZMod 2) else 0) = 0 := by
      rw [← Finset.sum_mul, hw, zero_mul]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply, mul_add,
      Finset.sum_add_distrib]
    rw [h1, h2, add_zero]
  rw [key]
  refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
  obtain ⟨p⟩ := hconn.preconnected v v₀
  exact pair_mem_range G p

/-- For a connected graph, the rank of the incidence map is at least `#V - 1`. -/
theorem card_sub_one_le_finrank_range (hconn : G.Connected) :
    Fintype.card V - 1 ≤ Module.finrank (ZMod 2) (LinearMap.range (incidence G)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (vertexSum (V := V))
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank (ZMod 2) (LinearMap.range (vertexSum (V := V))) ≤ 1 := by
    have h := Submodule.finrank_le (LinearMap.range (vertexSum (V := V)))
    rwa [Module.finrank_self] at h
  have h3 := Submodule.finrank_mono (ker_vertexSum_le_range G hconn)
  omega

/-- Euler's inequality for the cycle space: for a connected graph,
`finrank Z(G) + #V ≤ #E + 1`. -/
theorem finrank_cycleSpace_add (hconn : G.Connected) :
    Module.finrank (ZMod 2) (cycleSpace G) + Fintype.card V ≤ Fintype.card G.edgeSet + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (incidence G)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := card_sub_one_le_finrank_range G hconn
  unfold cycleSpace
  omega

/-- An edge has two vertices: `∑_w [w ∈ e] = 0` in `ZMod 2`. -/
theorem sum_mem_edge_eq_zero (e : G.edgeSet) :
    ∑ w : V, (if w ∈ (e : Sym2 V) then (1 : ZMod 2) else 0) = 0 := by
  obtain ⟨x, he⟩ := e
  induction x using Sym2.ind with
  | h a b =>
    show ∑ w : V, (if w ∈ s(a, b) then (1 : ZMod 2) else 0) = 0
    have hab : a ≠ b := ((SimpleGraph.mem_edgeSet G).1 he).ne
    have hpt : ∀ w : V, (if w ∈ s(a, b) then (1 : ZMod 2) else 0) =
        (if w = a then (1 : ZMod 2) else 0) + (if w = b then (1 : ZMod 2) else 0) := by
      intro w
      by_cases h1 : w = a <;> by_cases h2 : w = b <;> simp_all [Sym2.mem_iff]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h2

/-- The incidence of an edge vector has even total sum: `∑_w (incidence x) w = 0`. -/
theorem vertexSum_incidence (x : G.edgeSet → ZMod 2) : vertexSum (incidence G x) = 0 := by
  rw [vertexSum_apply]
  simp only [incidence_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum, sum_mem_edge_eq_zero, mul_zero]

/-- For a connected graph, the rank of the incidence map is `#V - 1`. -/
theorem finrank_range_incidence (hconn : G.Connected) :
    Module.finrank (ZMod 2) (LinearMap.range (incidence G)) + 1 = Fintype.card V := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hrange1 : LinearMap.range (vertexSum (V := V)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Pi.single v₀ c, by rw [vertexSum_apply]; simp⟩
  have hfin1 : Module.finrank (ZMod 2) (LinearMap.range (vertexSum (V := V))) = 1 := by
    rw [hrange1, finrank_top, Module.finrank_self]
  have hrk := LinearMap.finrank_range_add_finrank_ker (vertexSum (V := V))
  rw [Module.finrank_fintype_fun_eq_card, hfin1] at hrk
  have hle : LinearMap.range (incidence G) ≤ LinearMap.ker (vertexSum (V := V)) := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.2 (vertexSum_incidence G x)
  have hle' := Submodule.finrank_mono hle
  have hge := card_sub_one_le_finrank_range G hconn
  omega

/-- **Exact cycle space dimension.** For a connected graph,
`finrank Z(G) = #E - #V + 1`. -/
theorem finrank_cycleSpace_eq (hconn : G.Connected) :
    Module.finrank (ZMod 2) (cycleSpace G) + Fintype.card V = Fintype.card G.edgeSet + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (incidence G)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := finrank_range_incidence G hconn
  unfold cycleSpace
  omega

/-- A nonempty edge set has a dart. -/
theorem nonempty_dart_of_edgeSet (hE : G.edgeSet.Nonempty) : Nonempty G.Dart := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | h a b => exact ⟨⟨(a, b), he⟩⟩

end EdgeSpace

namespace RotationSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (ρ : RotationSystem G)

/-- The boundary `∂f` of the face `f` as an edge vector over `ZMod 2`: the parity of the number of
darts of `f` on each edge. -/
noncomputable def faceBoundary (f : ρ.Face) : G.edgeSet → ZMod 2 :=
  pushEdge G (fun d => if ρ.face d = f then 1 else 0)

/-- The linear map `S ↦ ∑ f, S f • ∂f` from the face vectors to the edge vectors. -/
noncomputable def faceBoundaryMap : (ρ.Face → ZMod 2) →ₗ[ZMod 2] (G.edgeSet → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (faceBoundary ρ)

/-- The dual cut space `B(D)` of the rotation system: the span of the face boundaries over
`ZMod 2`. -/
noncomputable def dualCutSpace : Submodule (ZMod 2) (G.edgeSet → ZMod 2) :=
  LinearMap.range (faceBoundaryMap ρ)

/-- The two darts of an edge contribute `[v ∈ e] = [d.fst = v] + [d.snd = v]`. -/
theorem mem_edge_indicator (d : G.Dart) (w : V) :
    (if w ∈ d.edge then (1 : ZMod 2) else 0) =
      (if d.fst = w then 1 else 0) + (if d.snd = w then 1 else 0) := by
  have hne : d.fst ≠ d.snd := d.fst_ne_snd
  by_cases h1 : d.fst = w
  · have h2 : d.snd ≠ w := fun h => hne (h1.trans h.symm)
    have hm : w ∈ d.edge := Sym2.mem_iff.2 (Or.inl h1.symm)
    simp [hm, h1, h2]
  · by_cases h2 : d.snd = w
    · have hm : w ∈ d.edge := Sym2.mem_iff.2 (Or.inr h2.symm)
      simp [hm, h1, h2]
    · have hm : w ∉ d.edge := fun hm =>
        (Sym2.mem_iff.1 hm).elim (fun h => h1 h.symm) (fun h => h2 h.symm)
      simp [hm, h1, h2]

/-- Reversing the darts: the sum of `g d · [d.snd = w]` equals the sum of `g d · [d.fst = w]`, when
`g` is constant on the faces of the rotation. -/
theorem sum_snd_eq_sum_fst (f : ρ.Face) (w : V) :
    ∑ d : G.Dart, (if ρ.face d = f then (1 : ZMod 2) else 0) * (if d.snd = w then 1 else 0) =
      ∑ d : G.Dart, (if ρ.face d = f then (1 : ZMod 2) else 0) * (if d.fst = w then 1 else 0) := by
  let σ : Equiv.Perm G.Dart := Function.Involutive.toPerm _ Dart.symm_involutive
  have hσ : ∀ d : G.Dart, σ d = d.symm := fun d => rfl
  have hs : ∀ d : G.Dart, d.symm.snd = d.fst := fun d => rfl
  calc ∑ d : G.Dart, (if ρ.face d = f then (1 : ZMod 2) else 0) * (if d.snd = w then 1 else 0)
      = ∑ d : G.Dart, (if ρ.face (σ d) = f then (1 : ZMod 2) else 0) *
          (if (σ d).snd = w then 1 else 0) :=
        (Equiv.sum_comp σ (fun e : G.Dart =>
          (if ρ.face e = f then (1 : ZMod 2) else 0) * (if e.snd = w then 1 else 0))).symm
    _ = ∑ d : G.Dart, (if ρ.face (ρ.rot d) = f then (1 : ZMod 2) else 0) *
          (if d.fst = w then 1 else 0) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hσ, ρ.face_rot, hs]
    _ = ∑ d : G.Dart, (if ρ.face (ρ.rot d) = f then (1 : ZMod 2) else 0) *
          (if (ρ.rot d).fst = w then 1 else 0) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [ρ.fst_rot]
    _ = ∑ d : G.Dart, (if ρ.face d = f then (1 : ZMod 2) else 0) *
          (if d.fst = w then 1 else 0) :=
        Equiv.sum_comp ρ.rot (fun e : G.Dart =>
          (if ρ.face e = f then (1 : ZMod 2) else 0) * (if e.fst = w then 1 else 0))

/-- The parity of the darts of a face at a vertex: `∑_d [d ∈ f] [w ∈ d.edge] = 0`. -/
theorem sum_face_mem_edge (f : ρ.Face) (w : V) :
    ∑ d : G.Dart, (if ρ.face d = f then (1 : ZMod 2) else 0) *
      (if w ∈ d.edge then 1 else 0) = 0 := by
  simp only [mem_edge_indicator, mul_add, Finset.sum_add_distrib, sum_snd_eq_sum_fst ρ f w]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

/-- The boundary of a face is a cycle: every vertex meets an even number of its edges. -/
theorem incidence_faceBoundary (f : ρ.Face) : incidence G (faceBoundary ρ f) = 0 := by
  funext w
  rw [incidence_apply, Pi.zero_apply]
  unfold faceBoundary
  rw [sum_pushEdge_mul]
  exact sum_face_mem_edge ρ f w

/-- The boundary of a face lies in the cycle space. -/
theorem faceBoundary_mem_cycleSpace (f : ρ.Face) : faceBoundary ρ f ∈ cycleSpace G :=
  LinearMap.mem_ker.2 (incidence_faceBoundary ρ f)

/-- `B(D) ≤ Z(G)`: the dual cut space is contained in the cycle space. -/
theorem dualCutSpace_le_cycleSpace : ρ.dualCutSpace ≤ cycleSpace G := by
  intro x hx
  obtain ⟨S, rfl⟩ := LinearMap.mem_range.1 hx
  unfold faceBoundaryMap
  rw [Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (faceBoundary_mem_cycleSpace ρ f)

/-- The edge sum of the boundaries: at an edge `e`, `∑_f S f ∂f(e) = ∑_{d on e} S (face d)`. -/
theorem sum_faceBoundary_apply (S : ρ.Face → ZMod 2) (e : G.edgeSet) :
    ∑ f : ρ.Face, S f * faceBoundary ρ f e =
      ∑ d : G.Dart, (if d.edge = e.1 then S (ρ.face d) else 0) := by
  simp only [faceBoundary, pushEdge, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hde : d.edge = e.1
  · simp [hde]
  · simp [hde]

/-- The two darts of an edge: `∑_{d' on the edge of d} S (face d')`
`= S (face d) + S (face d.symm)`. -/
theorem sum_edge_darts (S : ρ.Face → ZMod 2) (d : G.Dart) :
    ∑ d' : G.Dart, (if d'.edge = d.edge then S (ρ.face d') else 0) =
      S (ρ.face d) + S (ρ.face d.symm) := by
  rw [Fintype.sum_eq_add d d.symm (Dart.symm_ne d).symm]
  · simp
  · rintro x ⟨hx1, hx2⟩
    rw [if_neg]
    intro hxe
    rcases (dart_edge_eq_iff x d).1 hxe with h | h
    · exact hx1 h
    · exact hx2 h

/-- If `∑_f S f ∂f = 0`, the two faces of the two darts of an edge have equal coefficients. -/
theorem coeff_symm_of_faceBoundaryMap_eq_zero (S : ρ.Face → ZMod 2)
    (hS : faceBoundaryMap ρ S = 0) (d : G.Dart) : S (ρ.face d) = S (ρ.face d.symm) := by
  have h0 := congrFun hS ⟨d.edge, d.edge_mem⟩
  have h1 : ∑ f : ρ.Face, S f * faceBoundary ρ f ⟨d.edge, d.edge_mem⟩ = 0 := by
    simpa [faceBoundaryMap, Fintype.linearCombination_apply, Finset.sum_apply] using h0
  rw [sum_faceBoundary_apply] at h1
  have h1' : ∑ d' : G.Dart, (if d'.edge = d.edge then S (ρ.face d') else 0) = 0 := h1
  rw [sum_edge_darts] at h1'
  have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h2 _ _ h1'

/-- For a connected graph, a coefficient vector `S` with `∑_f S f ∂f = 0` is constant on
the faces. -/
theorem const_of_faceBoundaryMap_eq_zero (hconn : G.Connected) (d₀ : G.Dart)
    (S : ρ.Face → ZMod 2) (hS : faceBoundaryMap ρ S = 0) (f : ρ.Face) :
    S f = S (ρ.face d₀) := by
  have hsym := coeff_symm_of_faceBoundaryMap_eq_zero ρ S hS
  have hrot : ∀ x : G.Dart, S (ρ.face (ρ.rot x)) = S (ρ.face x) := by
    intro x
    rw [ρ.face_rot]
    exact (hsym x).symm
  have hiter : ∀ (n : ℕ) (x : G.Dart), S (ρ.face ((⇑ρ.rot)^[n] x)) = S (ρ.face x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hrot, ih]
  have hfst : ∀ d e : G.Dart, d.fst = e.fst → S (ρ.face d) = S (ρ.face e) := by
    intro d e h
    obtain ⟨n, hn⟩ := (ρ.sameCycle_of_fst_eq d e h).exists_nat_pow_eq
    rw [← hn, ← Equiv.Perm.iterate_eq_pow]
    exact (hiter n d).symm
  have hwalk : ∀ {x y : V} (p : G.Walk x y) (d e : G.Dart), d.fst = x → e.fst = y →
      S (ρ.face d) = S (ρ.face e) := by
    intro x y p
    induction p with
    | nil =>
      intro d e hd he
      exact hfst d e (hd.trans he.symm)
    | @cons a b c h p ih =>
      intro d e hd he
      have h1 : S (ρ.face d) = S (ρ.face (⟨(a, b), h⟩ : G.Dart)) := hfst d _ hd
      have h2 := hsym (⟨(a, b), h⟩ : G.Dart)
      have h3 := ih (⟨(a, b), h⟩ : G.Dart).symm e rfl he
      exact h1.trans (h2.trans h3)
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  have hdf : ρ.face d = f := hd
  rw [← hdf]
  obtain ⟨p⟩ := hconn.preconnected d.fst d₀.fst
  exact hwalk p d d₀ rfl rfl

/-- For a connected graph, the coefficient vectors with zero boundary form a subspace of
dimension at most one. -/
theorem finrank_ker_faceBoundaryMap_le (hconn : G.Connected) (d₀ : G.Dart) :
    Module.finrank (ZMod 2) (LinearMap.ker (faceBoundaryMap ρ)) ≤ 1 := by
  have hle : LinearMap.ker (faceBoundaryMap ρ) ≤
      Submodule.span (ZMod 2) {fun _ : ρ.Face => (1 : ZMod 2)} := by
    intro S hS
    rw [LinearMap.mem_ker] at hS
    rw [Submodule.mem_span_singleton]
    refine ⟨S (ρ.face d₀), ?_⟩
    funext f
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact (const_of_faceBoundaryMap_eq_zero ρ hconn d₀ S hS f).symm
  have hne : (fun _ : ρ.Face => (1 : ZMod 2)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (ρ.face d₀))
  exact (Submodule.finrank_mono hle).trans (le_of_eq (finrank_span_singleton hne))

/-- The number of faces is at most `finrank B(D) + 1` for a connected graph. -/
theorem card_faces_le_finrank_dualCutSpace_add_one (hconn : G.Connected) (d₀ : G.Dart) :
    Fintype.card ρ.Face ≤ Module.finrank (ZMod 2) ρ.dualCutSpace + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (faceBoundaryMap ρ)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hk := finrank_ker_faceBoundaryMap_le ρ hconn d₀
  unfold dualCutSpace
  omega

/-- Euler's inequality: for a connected graph with an edge, `#V + #faces ≤ #E + 2`. The genus of
the rotation system is at least `0`. -/
theorem genus_inequality (hconn : G.Connected) (hE : G.edgeSet.Nonempty) :
    Nat.card V + ρ.numFaces ≤ Nat.card G.edgeSet + 2 := by
  obtain ⟨d₀⟩ := nonempty_dart_of_edgeSet G hE
  have h1 := card_faces_le_finrank_dualCutSpace_add_one ρ hconn d₀
  have h2 := Submodule.finrank_mono (dualCutSpace_le_cycleSpace ρ)
  have h3 := finrank_cycleSpace_add G hconn
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ρ.numFaces_eq_card]
  omega

/-- Duality: if Euler's formula holds with equality, the dual cut space equals the cycle space. -/
theorem dualCutSpace_eq_cycleSpace (hconn : G.Connected) (hE : G.edgeSet.Nonempty)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) :
    ρ.dualCutSpace = cycleSpace G := by
  obtain ⟨d₀⟩ := nonempty_dart_of_edgeSet G hE
  apply Submodule.eq_of_le_of_finrank_eq (dualCutSpace_le_cycleSpace ρ)
  have h1 := card_faces_le_finrank_dualCutSpace_add_one ρ hconn d₀
  have h2 := Submodule.finrank_mono (dualCutSpace_le_cycleSpace ρ)
  have h3 := finrank_cycleSpace_add G hconn
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ρ.numFaces_eq_card] at heuler
  omega

end RotationSystem

end Erdos64.Planar
