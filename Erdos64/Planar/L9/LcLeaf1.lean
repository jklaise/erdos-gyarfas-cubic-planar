/-
Erdős Problem 64 for cubic planar graphs: LcSound, the leaves t7 and t3 (agent R3P, 2026-12-11): at a complete node
the classes of face labels have distinct images, so a t7 witness is a cycle of `G` with its length in U7, and a t3
witness gives a vertex with four neighbours.
-/
module

public import Erdos64.Planar.L9.LcInvX2

/-!
# Leaves t7 and t3

* `inj_leaf`: at a complete node, face labels with one image are in one class.
* `FaceMem`, `edgeWP_mem`: the two classes of an edge witness have face labels.
* `psi_inj_leaf`: classes with face labels and one image are equal.
* `adj_of_faceEdge`, `edgeWP_adj`.
* `t7_false`, `t3_false`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- **At a complete node, face labels with one image are in one class.** -/
theorem inj_leaf (Rl : LmReal H m) {k : ℕ} {s : PS} (h : TInv Rl k s) (hk : m.order.length ≤ k) {i j x y : ℕ}
    (hi : i < m.faces.length) (hj : j < m.faces.length) (hx : x ∈ m.faces.getD i []) (hy : y ∈ m.faces.getD j [])
    (hxy : Rl.psi x = Rl.psi y) : fnd s x = fnd s y := by
  have hd : ∀ q : ℕ × ℕ, q ∉ m.order.drop k := by
    intro q hq
    rw [List.drop_eq_nil_of_le hk] at hq
    exact List.not_mem_nil hq
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact h.dec i j hij hj (hd _) x hx y hy hxy
  · rw [same_face Rl hi hx hy hxy]
  · exact (h.dec j i hij hi (hd _) y hy x hx hxy.symm).symm

/-- A class with a face label. -/
def FaceMem (m : LModel) (s : PS) (A : ℕ) : Prop := ∃ i < m.faces.length, ∃ x ∈ m.faces.getD i [], fnd s x = A

theorem lmWC_face (hwc : lmWC m = true) {x p : ℕ} (h : (x, p) ∈ m.fpos) :
    ∃ i < m.faces.length, x ∈ m.faces.getD i [] := by
  unfold lmWC at hwc
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hwc
  obtain ⟨f, hf, hc⟩ := hwc.1 _ h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
  refine ⟨i, hi, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.contains_iff_mem.1 hc

theorem fmem_of_pair {s : PS} {x y A B : ℕ} (hx : ∃ i < m.faces.length, x ∈ m.faces.getD i [])
    (hy : ∃ i < m.faces.length, y ∈ m.faces.getD i []) (hp : pairEq (fnd s x) (fnd s y) A B = true) :
    FaceMem m s A ∧ FaceMem m s B := by
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨j, hj, hyj⟩ := hy
  rcases pairEq_spec hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨⟨i, hi, x, hxi, e1⟩, ⟨j, hj, y, hyj, e2⟩⟩
  · exact ⟨⟨j, hj, y, hyj, e2⟩, ⟨i, hi, x, hxi, e1⟩⟩

/-- **The classes of an edge witness have face labels.** -/
theorem edgeWP_mem (hwc : lmWC m = true) {s : PS} {A B t p : ℕ} (h : edgeWP m s A B t p = true) :
    FaceMem m s A ∧ FaceMem m s B := by
  unfold edgeWP at h
  by_cases ht : t = 0
  · rw [if_pos (by simp [ht])] at h
    split at h
    · rename_i lp lq hlp hlq
      exact fmem_of_pair (lmWC_face hwc (fLabAt_mem hlp)) (lmWC_face hwc (fLabAt_mem hlq)) h
    · cases h
  · rw [if_neg (by simp [ht])] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hti, hpl⟩, hpe⟩ := h
    have hpl' : p < (m.faces.getD (t - 1) []).length := hpl
    have hp1 : (p + 1) % (m.faces.getD (t - 1) []).length < (m.faces.getD (t - 1) []).length :=
      Nat.mod_lt _ (by omega)
    exact fmem_of_pair ⟨_, hti, getD_mem_of_lt hpl'⟩ ⟨_, hti, getD_mem_of_lt hp1⟩ hpe

/-- **Classes with face labels and one image are equal** (complete node). -/
theorem psi_inj_leaf (Rl : LmReal H m) (hwb : lmWB m = true) {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hk : m.order.length ≤ k) {A B : ℕ} (hA : FaceMem m s A) (hB : FaceMem m s B) (hAB : Rl.psi A = Rl.psi B) :
    A = B := by
  obtain ⟨i, hi, x, hx, rfl⟩ := hA
  obtain ⟨j, hj, y, hy, rfl⟩ := hB
  rw [h.sinv.psi_fnd (lab_lt hwb hx), h.sinv.psi_fnd (lab_lt hwb hy)] at hAB
  exact inj_leaf Rl h hk hi hj hx hy hAB

theorem adj_of_faceEdge {f : H.ρ.Face} {x y : V} (he : s(x, y) ∈ H.ρ.faceEdges f) : G.Adj x y := by
  obtain ⟨d, -, hd⟩ := Finset.mem_image.1 he
  have h := d.edge_mem
  rw [hd] at h
  exact (SimpleGraph.mem_edgeSet G).1 h

theorem edgeWP_adj (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) {s : PS} (hs : SInv Rl s)
    {A B t p : ℕ} (h : edgeWP m s A B t p = true) : G.Adj (Rl.psi A) (Rl.psi B) := by
  obtain ⟨-, -, -, -, -, he⟩ := edgeWP_sound Rl hwf hwb hs h
  exact adj_of_faceEdge he

theorem getD_inj_of_nodup {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (h : l.getD a 0 = l.getD b 0) : a = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff hl).1 h

theorem inU7_mem {n : ℕ} (h : inU7 n = true) : n ∈ HK.U7 := by
  unfold inU7 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  unfold HK.U7
  rcases h with ((((h | h) | h) | h) | h) | h <;> simp [h]

/-- **No t7 leaf at a complete node.** -/
theorem t7_false (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true) {k : ℕ}
    {s : PS} (h : TInv Rl k s) (hk : m.order.length ≤ k) (cyc : List ℕ) (ed : List (ℕ × ℕ)) :
    t7Ok m s cyc ed = false := by
  rw [Bool.eq_false_iff]
  intro ht
  unfold t7Ok at ht
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨⟨⟨hu7, -⟩, hnd⟩, hall⟩ := ht
  have hL7 := inU7_mem hu7
  have hL4 : 4 ≤ cyc.length := by
    unfold HK.U7 at hL7
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL7
    omega
  have hR : (cyc.map (fnd s)).length = cyc.length := List.length_map _
  have hRn := nodupN_nodup hnd
  have hL0 : 0 < cyc.length := by omega
  have hmem : ∀ q < cyc.length, FaceMem m s ((cyc.map (fnd s)).getD q 0) := fun q hq => (edgeWP_mem hwc (hall q hq)).1
  have hadj : ∀ q < cyc.length, G.Adj (Rl.psi ((cyc.map (fnd s)).getD q 0))
      (Rl.psi ((cyc.map (fnd s)).getD ((q + 1) % cyc.length) 0)) :=
    fun q hq => edgeWP_adj Rl hwf hwb h.sinv (hall q hq)
  let g : ℕ → V := fun j => Rl.psi ((cyc.map (fnd s)).getD (j % cyc.length) 0)
  have hg : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j
    have hj := hadj (j % cyc.length) (Nat.mod_lt _ hL0)
    have he : (j % cyc.length + 1) % cyc.length = (j + 1) % cyc.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [he] at hj
    exact hj
  have hcyc : Erdos64.IsCyc G.Adj ((List.range cyc.length).map g) := by
    refine ⟨by rw [List.length_map, List.length_range]; omega, ?_, RotationSystem.isPath_map_range G.Adj g hg _, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      have ha' := List.mem_range.1 ha
      have hb' := List.mem_range.1 hb
      simp only [g, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
      have e := psi_inj_leaf Rl hwb h hk (hmem a ha') (hmem b hb') hab
      exact getD_inj_of_nodup hRn (by rw [hR]; exact ha') (by rw [hR]; exact hb') e
    · intro a b ha hb
      obtain ⟨n, hn⟩ : ∃ n, cyc.length = n + 1 := ⟨cyc.length - 1, by omega⟩
      have ha' : a = g 0 := by
        rw [hn, List.range_succ_eq_map] at ha
        simpa using ha.symm
      have hb' : b = g n := by
        rw [hn, List.range_succ] at hb
        simpa using hb.symm
      rw [ha', hb']
      have := hg n
      have hg0 : g (n + 1) = g 0 := by
        simp only [g]
        rw [← hn, Nat.mod_self, Nat.zero_mod]
      rwa [hg0] at this
  have hlen := H.noU7 _ hcyc
  rw [List.length_map, List.length_range] at hlen
  exact hlen hL7

/-- **No t3 leaf at a complete node.** -/
theorem t3_false (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true) {k : ℕ}
    {s : PS} (h : TInv Rl k s) (hk : m.order.length ≤ k) (v : ℕ) (ws : List ℕ) (ed : List (ℕ × ℕ)) :
    t3Ok m s v ws ed = false := by
  classical
  rw [Bool.eq_false_iff]
  intro ht
  unfold t3Ok at ht
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨⟨⟨hws, -⟩, hnd⟩, hall⟩ := ht
  have hRn := nodupN_nodup hnd
  have hR : ((v :: ws).map (fnd s)).length = 5 := by simp [hws]
  have hmem0 : FaceMem m s (((v :: ws).map (fnd s)).getD 0 0) := (edgeWP_mem hwc (hall 0 (by omega))).1
  have hmem : ∀ q < 4, FaceMem m s (((v :: ws).map (fnd s)).getD (q + 1) 0) :=
    fun q hq => (edgeWP_mem hwc (hall q hq)).2
  have hadj : ∀ q < 4, G.Adj (Rl.psi (((v :: ws).map (fnd s)).getD 0 0))
      (Rl.psi (((v :: ws).map (fnd s)).getD (q + 1) 0)) :=
    fun q hq => edgeWP_adj Rl hwf hwb h.sinv (hall q hq)
  let f : ℕ → V := fun q => Rl.psi (((v :: ws).map (fnd s)).getD (q + 1) 0)
  have hinj : Set.InjOn f (Finset.range 4 : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < 4 := Finset.mem_range.1 ha
    have hb' : b < 4 := Finset.mem_range.1 hb
    have e := psi_inj_leaf Rl hwb h hk (hmem a ha') (hmem b hb') hab
    have := getD_inj_of_nodup hRn (by rw [hR]; omega) (by rw [hR]; omega) e
    omega
  have hsub : (Finset.range 4).image f ⊆ G.neighborFinset (Rl.psi (((v :: ws).map (fnd s)).getD 0 0)) := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj q (Finset.mem_range.1 hq)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, SimpleGraph.card_neighborFinset_eq_degree,
    H.cubic.degree_eq] at hc
  omega

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.t7_false
#print axioms Erdos64.Planar.L9.t3_false
