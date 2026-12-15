/-
Erdős Problem 64 for cubic planar graphs: LcSound, leaf edges (agent R3P, 2026-12-11): the class edges of a leaf
state are image edges on the faces of their tags, their tags are known faces of their classes, and the helpers
`tagsE`, `oneTag`, `nbrsV`.
-/
module

public import Erdos64.Planar.L9.LcT6a

/-!
# Leaf edges

* `ordP_le`, `ordP_cases`: class pairs are ordered.
* `leafEdge_sound`: an entry `(ordP A B, g)` of `leafEdges` has roots `A`, `B` with face labels, and the image edge
  lies on `tagFace g`.
* `leafEdge_known`: the tag of an entry at a root `V` is a known face of `V` (mask bit or f-entry).
* `mem_tagsE`, `oneTag_spec`, `nbrsV_spec`.
* `common_two_d`: two distinct faces, one normal, meet in at most two vertices.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem ordP_le (a b : ℕ) : (ordP a b).1 ≤ (ordP a b).2 := by
  unfold ordP
  split_ifs with h <;> simp <;> omega

theorem ordP_cases (a b : ℕ) : ordP a b = (a, b) ∨ ordP a b = (b, a) := by
  unfold ordP
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Leaf edges are image edges on the faces of their tags.** -/
theorem leafEdge_sound (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {s : PS} (hs : SInv Rl s) {t : (ℕ × ℕ) × ℕ} (ht : t ∈ leafEdges m s) :
    ∃ A B, t.1 = ordP A B ∧ FaceMem m s A ∧ FaceMem m s B ∧ A < m.nl ∧ B < m.nl ∧ fnd s A = A ∧ fnd s B = B ∧
      (t.2 = 0 ∨ t.2 - 1 < m.faces.length) ∧ s(Rl.psi A, Rl.psi B) ∈ H.ρ.faceEdges (tagFace Rl t.2) := by
  unfold leafEdges at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.1 ht
    have hi' := List.mem_range.1 hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    have hq' : q < (m.faces.getD i []).length := List.mem_range.1 hq
    have hq1 : (q + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
    have hx := getD_mem_of_lt hq'
    have hy := getD_mem_of_lt hq1
    have hxl := lab_lt hwb hx
    have hyl := lab_lt hwb hy
    refine ⟨_, _, rfl, ⟨i, hi', _, hx, rfl⟩, ⟨i, hi', _, hy, rfl⟩, hs.fnd_lt hxl, hs.fnd_lt hyl, hs.fnd_fnd hxl,
      hs.fnd_fnd hyl, Or.inr (by simpa using hi'), ?_⟩
    rw [show faceAt m i = m.faces.getD i [] from rfl]
    unfold tagFace
    rw [if_neg (by omega), Nat.add_sub_cancel, hs.psi_fnd hxl, hs.psi_fnd hyl]
    exact face_edge Rl hi' hq'
  · obtain ⟨⟨f1, f2⟩, hf, rfl⟩ := List.mem_map.1 ht
    obtain ⟨l1, l2⟩ := fedge_lt hwf hwb hf
    obtain ⟨p, hp, hp1, q, hq, hq1, -⟩ := (lmWF_parts hwf).2.2 _ hf
    have hp1' : p.1 = f1 := hp1
    have hq1' : q.1 = f2 := hq1
    obtain ⟨i1, hi1, hm1⟩ := lmWC_face hwc (x := f1) (p := p.2) (by rw [← hp1']; exact hp)
    obtain ⟨i2, hi2, hm2⟩ := lmWC_face hwc (x := f2) (p := q.2) (by rw [← hq1']; exact hq)
    refine ⟨_, _, rfl, ⟨i1, hi1, _, hm1, rfl⟩, ⟨i2, hi2, _, hm2, rfl⟩, hs.fnd_lt l1, hs.fnd_lt l2, hs.fnd_fnd l1,
      hs.fnd_fnd l2, Or.inl rfl, ?_⟩
    unfold tagFace
    rw [if_pos rfl, hs.psi_fnd l1, hs.psi_fnd l2]
    exact fedge_edge Rl hwf hf

/-- **The tag of a leaf edge at a class is a known face of the class.** -/
theorem leafEdge_known (hwf : lmWF m = true) (hwb : lmWB m = true) {pre : Prep} {s : PS} (hX : XInv m pre s)
    {A B g : ℕ} (ht : (ordP A B, g) ∈ leafEdges m s) :
    (g = 0 → pg 7 s.fl A ≠ 0) ∧ (g ≠ 0 → g - 1 < m.faces.length ∧ (pg 16 s.msk A).testBit (g - 1) = true) := by
  unfold leafEdges at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨i, hi, ht⟩ := List.mem_flatMap.1 ht
    have hi' := List.mem_range.1 hi
    obtain ⟨q, hq, he⟩ := List.mem_map.1 ht
    have hq' : q < (m.faces.getD i []).length := List.mem_range.1 hq
    have hq1 : (q + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, rfl⟩ := he
    refine ⟨fun h => absurd h (by omega), fun _ => ⟨by simpa using hi', ?_⟩⟩
    rw [Nat.add_sub_cancel]
    rcases ordP_eq he1 with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [← h1]
      exact hX.mskC i hi' _ (getD_mem_of_lt hq')
    · rw [← h2]
      exact hX.mskC i hi' _ (getD_mem_of_lt hq1)
  · obtain ⟨⟨f1, f2⟩, hf, he⟩ := List.mem_map.1 ht
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, rfl⟩ := he
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    obtain ⟨p, hp, hp1, q, hq, hq1, -⟩ := (lmWF_parts hwf).2.2 _ hf
    have hp1' : p.1 = f1 := hp1
    have hq1' : q.1 = f2 := hq1
    rcases ordP_eq he1 with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [← h1]
      exact hX.flC f1 p.2 (by rw [← hp1']; exact hp)
    · rw [← h2]
      exact hX.flC f2 q.2 (by rw [← hq1']; exact hq)

theorem mem_tagsE {ae : List ((ℕ × ℕ) × ℕ)} {A B g : ℕ} : g ∈ tagsE ae A B ↔ (ordP A B, g) ∈ ae := by
  unfold tagsE
  rw [mem_dedupN, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, he⟩
    split_ifs at he with h
    · simp only [Option.some.injEq] at he
      rw [beq_iff_eq] at h
      rw [← h, ← he]
      exact ht
  · intro h
    exact ⟨_, h, by simp⟩

theorem oneTag_spec {ae : List ((ℕ × ℕ) × ℕ)} {A B : ℕ} (h : (oneTag ae A B).isSome = true) :
    ∃ g, tagsE ae A B = [g] ∧ oneTag ae A B = some g := by
  unfold oneTag at h ⊢
  split at h
  · rename_i g hg
    exact ⟨g, hg, rfl⟩
  · cases h

theorem nbrsV_spec {ae : List ((ℕ × ℕ) × ℕ)} (hord : ∀ t ∈ ae, t.1.1 ≤ t.1.2) {A W : ℕ} (h : W ∈ nbrsV ae A) :
    ∃ g, (ordP A W, g) ∈ ae := by
  unfold nbrsV at h
  rw [mem_dedupN, List.mem_filterMap] at h
  obtain ⟨t, ht, he⟩ := h
  have hle := hord t ht
  split_ifs at he with h1 h2
  · simp only [Option.some.injEq] at he
    rw [beq_iff_eq] at h1
    refine ⟨t.2, ?_⟩
    have : ordP A W = t.1 := by
      unfold ordP
      rw [if_pos (by omega)]
      rw [← h1, ← he]
    rw [this]
    exact ht
  · simp only [Option.some.injEq] at he
    rw [beq_iff_eq] at h2
    have h1' : t.1.1 ≠ A := by simpa using h1
    refine ⟨t.2, ?_⟩
    have : ordP A W = t.1 := by
      unfold ordP
      rw [if_neg (by omega)]
      rw [← h2, ← he]
    rw [this]
    exact ht

theorem leafEdges_ord (m : LModel) (s : PS) : ∀ t ∈ leafEdges m s, t.1.1 ≤ t.1.2 := by
  intro t ht
  unfold leafEdges at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨i, -, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 ht
    exact ordP_le _ _
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
    exact ordP_le _ _

/-- **Two distinct faces, one normal, meet in at most two vertices.** -/
theorem common_two_d (dA dB : G.Dart) (hne : H.ρ.face dA ≠ H.ρ.face dB) (hn : H.ρ.face dA ∉ H.exc) {u v w : V}
    (hu1 : u ∈ H.ρ.faceVerts (H.ρ.face dA)) (hu2 : u ∈ H.ρ.faceVerts (H.ρ.face dB))
    (hv1 : v ∈ H.ρ.faceVerts (H.ρ.face dA)) (hv2 : v ∈ H.ρ.faceVerts (H.ρ.face dB)) (huv : u ≠ v)
    (hw1 : w ∈ H.ρ.faceVerts (H.ρ.face dA)) (hw2 : w ∈ H.ρ.faceVerts (H.ρ.face dB)) : w = u ∨ w = v := by
  obtain ⟨k, m', hk, hm, -, -, hall⟩ := HK.S2.pair_cross H hne hn dA dB rfl rfl hu1 hu2
  have hend : ∀ z, z ∈ H.ρ.faceVerts (H.ρ.face dA) → z ∈ H.ρ.faceVerts (H.ρ.face dB) →
      z = H.ρ.fvert dA k ∨ z = H.ρ.fvert dA (HK.S2.wrapN (H.ρ.faceLen (H.ρ.face dA)) k) := by
    intro z hz1 hz2
    obtain ⟨p, hp, hpz⟩ := (H.ρ.mem_faceVerts_iff_exists dA z).1 hz1
    obtain ⟨q, hq, hqz⟩ := (H.ρ.mem_faceVerts_iff_exists dB z).1 hz2
    rcases hall p q hp hq (hpz.trans hqz.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl hpz.symm
    · exact Or.inr hpz.symm
  rcases hend u hu1 hu2 with eu | eu <;> rcases hend v hv1 hv2 with ev | ev <;>
    rcases hend w hw1 hw2 with ew | ew
  all_goals first
    | exact absurd (eu.trans ev.symm) huv
    | exact Or.inl (ew.trans eu.symm)
    | exact Or.inr (ew.trans ev.symm)

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.leafEdge_sound
#print axioms Erdos64.Planar.L9.leafEdge_known
#print axioms Erdos64.Planar.L9.common_two_d
