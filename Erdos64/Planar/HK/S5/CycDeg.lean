/-
Erdős Problem 64 for cubic planar graphs: the two cycle-neighbours of an entry of a cycle list.
-/
module

public import Erdos64.Planar.CycleList

/-!
# Cycle lists: the two cycle-neighbours of an entry

For an `IsCyc r l` list and an entry `v`, exactly two entries `u ≠ w` satisfy `s(v,u) ∈ cycEdges l`
and `s(v,w) ∈ cycEdges l`. Both are `r`-related to `v`, and every entry `x` with
`s(v,x) ∈ cycEdges l` is one of them.

`cycDeg_edges_of_nbrs` is the cubic corollary: if a cycle through `v` contains two of the three
neighbours of `v`, and the third neighbour is off the cycle, then the cycle uses the two edges.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open Erdos64.Planar.CycleList

variable {α : Type*}

/-- The pair `s(w, z)` is the last pair of `Y ++ [z]`, where `w` is the last entry of `Y`. -/
theorem cycDeg_pathEdges_last (z : α) : ∀ (Y : List α) (w : α), Y.getLast? = some w →
    s(w, z) ∈ pathEdges (Y ++ [z])
  | [], w, h => by simp at h
  | [y], w, h => by
    simp at h
    subst h
    simp [pathEdges]
  | y :: y' :: Y, w, h => by
    have h' : (y' :: Y).getLast? = some w := by simpa using h
    have ih := cycDeg_pathEdges_last z (y' :: Y) w h'
    simp only [List.cons_append, pathEdges_cons_cons]
    exact List.mem_cons_of_mem _ (by simpa using ih)

/-- The two cycle-neighbours of the head `v` of a cycle list `v :: B`. -/
theorem cycDeg_two_nbrs_head {r : α → α → Prop} (hs : Std.Symm r) {v : α} {B : List α}
    (hc : Erdos64.IsCyc r (v :: B)) :
    ∃ u w : α, u ≠ w ∧ r v u ∧ r v w ∧ s(v, u) ∈ cycEdges (v :: B) ∧
      s(v, w) ∈ cycEdges (v :: B) ∧ ∀ x, s(v, x) ∈ cycEdges (v :: B) → x = u ∨ x = w := by
  obtain ⟨hlen, hnd, hpath, hlast⟩ := hc
  rcases B with _ | ⟨b, _ | ⟨c, C⟩⟩
  · simp at hlen
  · simp at hlen
  obtain ⟨w, hw⟩ : ∃ w, (b :: c :: C).getLast? = some w :=
    ⟨(b :: c :: C).getLast (by simp), List.getLast?_eq_getLast (by simp)⟩
  have hvb : r v b := hpath.1
  have hrw : r w v := hlast v w rfl (by simpa using hw)
  have hwC : w ∈ c :: C := List.mem_of_getLast? (by simpa using hw)
  have hbC : b ∉ c :: C := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hbw : b ≠ w := fun h => hbC (h ▸ hwC)
  have hcyc : cycEdges (v :: b :: c :: C) = s(v, b) :: pathEdges ((b :: c :: C) ++ [v]) := rfl
  have hnd' : ((b :: c :: C) ++ [v]).Nodup := List.perm_append_comm.nodup_iff.mpr hnd
  have hmem_b : s(v, b) ∈ cycEdges (v :: b :: c :: C) := by
    rw [hcyc]
    exact List.mem_cons_self
  have hmem_w : s(v, w) ∈ cycEdges (v :: b :: c :: C) := by
    rw [hcyc]
    apply List.mem_cons_of_mem
    have h := cycDeg_pathEdges_last v (b :: c :: C) w hw
    rwa [Sym2.eq_swap] at h
  refine ⟨b, w, hbw, hvb, hs.symm w v hrw, hmem_b, hmem_w, ?_⟩
  intro x hx
  rw [hcyc] at hx
  rcases List.mem_cons.mp hx with h | h
  · exact Or.inl (Sym2.congr_right.mp h)
  · have hx' := getLast?_eq_of_mem_pathEdges v x (b :: c :: C) hnd' h
    exact Or.inr (Option.some.inj (hx'.symm.trans hw))

/-- The two cycle-neighbours of an entry `v` of an `IsCyc r l` list. -/
theorem cycDeg_two_nbrs {r : α → α → Prop} (hs : Std.Symm r) {l : List α}
    (hl : Erdos64.IsCyc r l) {v : α} (hv : v ∈ l) :
    ∃ u w : α, u ≠ w ∧ r v u ∧ r v w ∧ s(v, u) ∈ cycEdges l ∧ s(v, w) ∈ cycEdges l ∧
      ∀ x, s(v, x) ∈ cycEdges l → x = u ∨ x = w := by
  obtain ⟨s', t, rfl⟩ := List.append_of_mem hv
  have hL : (s' ++ v :: t).rotate s'.length = v :: (t ++ s') := by
    rw [List.rotate_append_length_eq]
    simp
  have hc : Erdos64.IsCyc r (v :: (t ++ s')) := by
    rw [← hL]
    exact isCyc_rotate _ _ hl
  have hE : ∀ e, e ∈ cycEdges (v :: (t ++ s')) ↔ e ∈ cycEdges (s' ++ v :: t) := by
    intro e
    have h := cycEdges_rotate s'.length (s' ++ v :: t)
    rw [hL] at h
    rw [h, List.mem_rotate]
  obtain ⟨u, w, huw, hvu, hvw, hu, hw, hx⟩ := cycDeg_two_nbrs_head hs hc
  exact ⟨u, w, huw, hvu, hvw, (hE _).1 hu, (hE _).1 hw, fun x hx' => hx x ((hE _).2 hx')⟩

/-- Cubic corollary: if a cycle through `v` contains the two neighbours `b`, `c` of `v`, and the
third neighbour `a'` is off the cycle, then the cycle uses the edges `v b` and `v c`. -/
theorem cycDeg_edges_of_nbrs {r : α → α → Prop} (hs : Std.Symm r) {l : List α}
    (hl : Erdos64.IsCyc r l) {v b c a' : α} (hv : v ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (ha : a' ∉ l) (hbc : b ≠ c) (hnb : ∀ y, r v y → y = b ∨ y = c ∨ y = a') :
    s(v, b) ∈ cycEdges l ∧ s(v, c) ∈ cycEdges l := by
  obtain ⟨u, w, huw, hvu, hvw, hu, hw, -⟩ := cycDeg_two_nbrs hs hl hv
  have hu_l : u ∈ l := (mem_of_mem_cycEdges hu).2
  have hw_l : w ∈ l := (mem_of_mem_cycEdges hw).2
  have hu' : u = b ∨ u = c := by
    rcases hnb u hvu with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have : a' ∈ l := by rw [← h]; exact hu_l
      exact absurd this ha
  have hw' : w = b ∨ w = c := by
    rcases hnb w hvw with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have : a' ∈ l := by rw [← h]; exact hw_l
      exact absurd this ha
  rcases hu' with h1 | h1 <;> rcases hw' with h2 | h2
  · exact absurd (h1.trans h2.symm) huw
  · rw [h1] at hu
    rw [h2] at hw
    exact ⟨hu, hw⟩
  · rw [h1] at hu
    rw [h2] at hw
    exact ⟨hw, hu⟩
  · exact absurd (h1.trans h2.symm) huw

end Erdos64.Planar.HK.S5

end
