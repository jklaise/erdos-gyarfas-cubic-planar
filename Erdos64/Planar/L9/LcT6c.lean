/-
Erdős Problem 64 for cubic planar graphs: LcSound, linked vertices (agent R3P, 2026-12-11): at a complete node, a
linked class has a third face that holds its two single-tag edges and is none of their tag faces.
-/
module

public import Erdos64.Planar.L9.LcT6b

/-!
# Linked vertices

* `three_le_length_of`, `two_le_length_of`: distinct members bound the length of a list.
* `three_tags_false`: a class on exactly two known faces has no three distinct known tags.
* `nbr_edge`: a neighbour in `nbrsV` is a root with face labels joined by an image edge on the face of a tag.
* `linked_third`: the third face of a linked class.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem two_le_length_of {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact absurd ha List.not_mem_nil
  · rw [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · simp

theorem three_le_length_of {l : List ℕ} {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ l.length := by
  classical
  have hs : ({a, b, c} : Finset ℕ) ⊆ l.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le l
  have h3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  omega

/-- A known tag of a class: f-entry for tag 0, mask bit `g - 1` otherwise. -/
def KnownTag (m : LModel) (s : PS) (A g : ℕ) : Prop :=
  (g = 0 → pg 7 s.fl A ≠ 0) ∧ (g ≠ 0 → g - 1 < m.faces.length ∧ (pg 16 s.msk A).testBit (g - 1) = true)

/-- **A class on exactly two known faces has no three distinct known tags.** -/
theorem three_tags_false {s : PS} {A g1 g2 g3 : ℕ} (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h23 : g2 ≠ g3)
    (k1 : KnownTag m s A g1) (k2 : KnownTag m s A g2) (k3 : KnownTag m s A g3)
    (hcnt : popc (pg 16 s.msk A) m.faces.length + (if pg 7 s.fl A != 0 then 1 else 0) = 2) : False := by
  rw [popc_eq] at hcnt
  have mem : ∀ g, KnownTag m s A g → g ≠ 0 →
      g - 1 ∈ (List.range m.faces.length).filter (fun i => (pg 16 s.msk A).testBit i) := by
    intro g hg h0
    exact List.mem_filter.2 ⟨List.mem_range.2 (hg.2 h0).1, (hg.2 h0).2⟩
  have flag : ∀ g, KnownTag m s A g → g = 0 → (if pg 7 s.fl A != 0 then 1 else 0) = 1 := by
    intro g hg h0
    rw [if_pos (by simpa using hg.1 h0)]
  by_cases z1 : g1 = 0
  · have f := flag g1 k1 z1
    have := two_le_length_of (mem g2 k2 (by omega)) (mem g3 k3 (by omega)) (by omega)
    omega
  · by_cases z2 : g2 = 0
    · have f := flag g2 k2 z2
      have := two_le_length_of (mem g1 k1 z1) (mem g3 k3 (by omega)) (by omega)
      omega
    · by_cases z3 : g3 = 0
      · have f := flag g3 k3 z3
        have := two_le_length_of (mem g1 k1 z1) (mem g2 k2 z2) (by omega)
        omega
      · have := three_le_length_of (mem g1 k1 z1) (mem g2 k2 z2) (mem g3 k3 z3) (by omega) (by omega) (by omega)
        omega

/-- **A neighbour in `nbrsV`**: a root with face labels, joined to the class by an image edge on a tag face. -/
theorem nbr_edge (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {pre : Prep} {s : PS} (hs : SInv Rl s) (hX : XInv m pre s) {A W g : ℕ} (hA : fnd s A = A)
    (ht : (ordP A W, g) ∈ leafEdges m s) :
    FaceMem m s A ∧ FaceMem m s W ∧ fnd s W = W ∧ W < m.nl ∧ (g = 0 ∨ g - 1 < m.faces.length) ∧
      s(Rl.psi A, Rl.psi W) ∈ H.ρ.faceEdges (tagFace Rl g) ∧ KnownTag m s A g := by
  obtain ⟨A', B', he, fA, fB, lA, lB, rA, rB, hv, hedge⟩ := leafEdge_sound Rl hwf hwb hwc hs ht
  have hk := leafEdge_known hwf hwb hX ht
  rcases ordP_eq he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2] at hedge
    rw [← e1] at fA
    rw [← e2] at fB rB lB
    exact ⟨fA, fB, rB, lB, hv, hedge, hk⟩
  · rw [← e1, ← e2, Sym2.eq_swap] at hedge
    rw [← e1] at fB
    rw [← e2] at fA rA lA
    exact ⟨fB, fA, rA, lA, hv, hedge, hk⟩

/-- **The third face of a linked class.** -/
theorem linked_third (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {pre : Prep} {k : ℕ} {s : PS} (h : TInv Rl k s) (hX : XInv m pre s) (hk : m.order.length ≤ k) {A W2 W3 : ℕ}
    (hA : fnd s A = A) (hlink : linkedV m s (leafEdges m s) A = true)
    (h2 : W2 ∈ nbrsV (leafEdges m s) A) (h3 : W3 ∈ nbrsV (leafEdges m s) A) (h23 : W2 ≠ W3)
    (o2 : (tagsE (leafEdges m s) A W2).length = 1) (o3 : (tagsE (leafEdges m s) A W3).length = 1) :
    ∃ dC : G.Dart, dC.fst = Rl.psi A ∧ s(Rl.psi A, Rl.psi W2) ∈ H.ρ.faceEdges (H.ρ.face dC) ∧
      s(Rl.psi A, Rl.psi W3) ∈ H.ρ.faceEdges (H.ρ.face dC) ∧
      (∀ g ∈ tagsE (leafEdges m s) A W2, tagFace Rl g ≠ H.ρ.face dC) ∧
      (∀ g ∈ tagsE (leafEdges m s) A W3, tagFace Rl g ≠ H.ρ.face dC) ∧
      (∀ g, KnownTag m s A g → tagFace Rl g ≠ H.ρ.face dC) := by
  have hord := leafEdges_ord m s
  unfold linkedV at hlink
  simp only [Bool.and_eq_true, beq_iff_eq] at hlink
  obtain ⟨⟨hn3, hcnt⟩, hf2⟩ := hlink
  -- the third neighbour
  have hnd : (nbrsV (leafEdges m s) A).Nodup := dedupN_nodup _
  obtain ⟨W1, h1, h12, h13⟩ : ∃ W1 ∈ nbrsV (leafEdges m s) A, W1 ≠ W2 ∧ W1 ≠ W3 := by
    by_contra hno
    push_neg at hno
    have hsub : nbrsV (leafEdges m s) A ⊆ [W2, W3] := by
      intro x hx
      by_cases e2 : x = W2
      · rw [e2]; simp
      · rw [hno x hx e2]; simp
    have := List.Nodup.length_le_of_subset hnd hsub
    simp at this
    omega
  -- the tags of the edge to W1: at least two
  have nt1 : (tagsE (leafEdges m s) A W1).length ≠ 1 := by
    intro e
    have m1 : W1 ∈ (nbrsV (leafEdges m s) A).filter (fun W => (tagsE (leafEdges m s) A W).length == 1) :=
      List.mem_filter.2 ⟨h1, by simp [e]⟩
    have m2 : W2 ∈ (nbrsV (leafEdges m s) A).filter (fun W => (tagsE (leafEdges m s) A W).length == 1) :=
      List.mem_filter.2 ⟨h2, by simp [o2]⟩
    have m3 : W3 ∈ (nbrsV (leafEdges m s) A).filter (fun W => (tagsE (leafEdges m s) A W).length == 1) :=
      List.mem_filter.2 ⟨h3, by simp [o3]⟩
    have := three_le_length_of m1 m2 m3 h12 h13 h23
    omega
  obtain ⟨g0, hg0⟩ := nbrsV_spec hord h1
  have hg0m : g0 ∈ tagsE (leafEdges m s) A W1 := mem_tagsE.2 hg0
  obtain ⟨g, hg, g', hg', hgg⟩ : ∃ g ∈ tagsE (leafEdges m s) A W1, ∃ g' ∈ tagsE (leafEdges m s) A W1, g ≠ g' := by
    have hnd' : (tagsE (leafEdges m s) A W1).Nodup := dedupN_nodup _
    match tagsE (leafEdges m s) A W1, hg0m, nt1, hnd' with
    | [], hm, _, _ => exact absurd hm List.not_mem_nil
    | [x], _, hn, _ => exact absurd rfl hn
    | x :: y :: r, _, _, hn => exact ⟨x, by simp, y, by simp, fun e => (List.nodup_cons.1 hn).1 (by rw [e]; simp)⟩
  obtain ⟨-, fW1, rW1, lW1, v1, e1, k1⟩ := nbr_edge Rl hwf hwb hwc h.sinv hX hA (mem_tagsE.1 hg)
  obtain ⟨-, -, -, -, v1', e1', k1'⟩ := nbr_edge Rl hwf hwb hwc h.sinv hX hA (mem_tagsE.1 hg')
  obtain ⟨g2, hg2⟩ := nbrsV_spec hord h2
  obtain ⟨g3, hg3⟩ := nbrsV_spec hord h3
  obtain ⟨fA, fW2, rW2, lW2, -, e2, -⟩ := nbr_edge Rl hwf hwb hwc h.sinv hX hA hg2
  obtain ⟨-, fW3, rW3, lW3, -, e3, -⟩ := nbr_edge Rl hwf hwb hwc h.sinv hX hA hg3
  -- distinct neighbours
  have d12 : Rl.psi W1 ≠ Rl.psi W2 := fun e => h12 (psi_inj_leaf Rl hwb h hk fW1 fW2 e)
  have d13 : Rl.psi W1 ≠ Rl.psi W3 := fun e => h13 (psi_inj_leaf Rl hwb h hk fW1 fW3 e)
  have d23 : Rl.psi W2 ≠ Rl.psi W3 := fun e => h23 (psi_inj_leaf Rl hwb h hk fW2 fW3 e)
  obtain ⟨dC, hdC, n1, n2, eC2, eC3⟩ := third_face (H := H) d12 d13 d23 (adj_of_faceEdge e1) (adj_of_faceEdge e2)
    (adj_of_faceEdge e3) e1 e1' (tagFace_ne Rl v1 v1' hgg)
  refine ⟨dC, hdC, eC2, eC3, ?_, ?_, ?_⟩
  · intro g2' hm he
    obtain ⟨-, -, -, -, -, -, k2⟩ := nbr_edge Rl hwf hwb hwc h.sinv hX hA (mem_tagsE.1 hm)
    exact three_tags_false (fun e => n1 (by rw [← he, ← e])) (fun e => n2 (by rw [← he, ← e]))
      hgg k2 k1 k1' hcnt
  · intro g3' hm he
    obtain ⟨-, -, -, -, -, -, k3⟩ := nbr_edge Rl hwf hwb hwc h.sinv hX hA (mem_tagsE.1 hm)
    exact three_tags_false (fun e => n1 (by rw [← he, ← e])) (fun e => n2 (by rw [← he, ← e]))
      hgg k3 k1 k1' hcnt
  · intro g4 k4 he
    exact three_tags_false (fun e => n1 (by rw [← he, ← e])) (fun e => n2 (by rw [← he, ← e]))
      hgg k4 k1 k1' hcnt

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.linked_third
