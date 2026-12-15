/-
Erdős Problem 64 for cubic planar graphs: item 2.4 of Heckman–Krakovski §2 (pilot track).
-/
module

public import Erdos64.Planar.HK.S2.Setup666
public import Erdos64.Planar.CycleList.Path

/-!
# Item 2.4: a path between two `p`-vertices has length `4` or at least `12`

Let `Q` be a path of `G` from `p i j` to `p (i+1) j` (`i < 3`, `j < 2`) whose inner vertices are not
vertices of the setup `S` (`Setup666.lean`). Then `Q.length = 4` or `12 ≤ Q.length` (the blueprint's
`|Q| = 5` or `|Q| ≥ 13` in vertices).

Proof (blueprint 2.4). For each length `ℓ` in `badL` (`ℓ = 1, 2, 3, 5, …, 11`) and each pair
`(i, j)`, the table `arcList` gives a path `A` of `S` from `p i j` to `p (i+1) j`, with
`ℓ + (|A| - 1) ∈ {4, 8, 16}` (the table is found by a search of the simple paths of `S`, and it is
checked by the kernel, `arcOK_all`). Then `A` and `Q` give a cycle of `G` of length
`ℓ + (|A| - 1)` (`isCyc_arc`), which contradicts `H.noU7`. The length `0` is excluded because
the endpoints are distinct (`W_injective`).

Lean notes. The arcs are lists over `Fin 12`; `pathB` is the Boolean path check, so `decide` does
the whole finite part. The rotation `(i, j) ↦ (i+1, j)` is not used as a lemma: all six pairs are
in the table.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The label of the vertex `p i j` (`i < 3`, `j < 2`): `p i j = 6 + 2 i + j` in `Fin 12`. -/
def P (i : Fin 3) (j : Fin 2) : Fin 12 :=
  ⟨6 + 2 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- The arcs of item 2.4. `arcList i j ℓ` lists the vertices of a path of `S` from `P i j` to
`P (i+1) j` whose length plus `ℓ` is `4`, `8` or `16`, for each bad length `ℓ` (`badL`). The rows
with `i = 0` are the rows of the blueprint (item 2.4, its pairs `j = 1, 2`). The rows with
`i = 1, 2` are the first rows found by a search over the simple paths of `S` (script described in
`TRACK_PILOT_REPORT.md`); the blueprint gives them only by rotation. The kernel checks every
row (`arcOK_all`). Entries not listed give the empty list. -/
def arcList : ℕ → ℕ → ℕ → List (Fin 12)
  | 0, 0, 1 => [6, 7, 4, 8]
  | 0, 0, 2 => [6, 3, 11, 10, 5, 9, 8]
  | 0, 0, 3 => [6, 3, 0, 1, 4, 8]
  | 0, 0, 5 => [6, 7, 4, 8]
  | 0, 0, 6 => [6, 7, 4, 1, 0, 3, 11, 10, 5, 9, 8]
  | 0, 0, 7 => [6, 3, 11, 10, 5, 2, 0, 1, 4, 8]
  | 0, 0, 8 => [6, 3, 11, 10, 5, 2, 1, 4, 8]
  | 0, 0, 9 => [6, 3, 0, 1, 2, 5, 9, 8]
  | 0, 0, 10 => [6, 3, 11, 10, 5, 9, 8]
  | 0, 0, 11 => [6, 3, 0, 1, 4, 8]
  | 0, 1, 1 => [7, 4, 8, 9]
  | 0, 1, 2 => [7, 4, 1, 0, 2, 5, 9]
  | 0, 1, 3 => [7, 4, 1, 2, 5, 9]
  | 0, 1, 5 => [7, 4, 8, 9]
  | 0, 1, 6 => [7, 6, 3, 11, 10, 5, 2, 1, 4, 8, 9]
  | 0, 1, 7 => [7, 4, 1, 2, 0, 3, 11, 10, 5, 9]
  | 0, 1, 8 => [7, 4, 1, 0, 3, 11, 10, 5, 9]
  | 0, 1, 9 => [7, 6, 3, 0, 1, 4, 8, 9]
  | 0, 1, 10 => [7, 4, 1, 0, 2, 5, 9]
  | 0, 1, 11 => [7, 4, 1, 2, 5, 9]
  | 1, 0, 1 => [8, 9, 5, 10]
  | 1, 0, 2 => [8, 4, 1, 0, 2, 5, 10]
  | 1, 0, 3 => [8, 4, 1, 2, 5, 10]
  | 1, 0, 5 => [8, 9, 5, 10]
  | 1, 0, 6 => [8, 9, 5, 2, 1, 4, 7, 6, 3, 11, 10]
  | 1, 0, 7 => [8, 4, 7, 6, 3, 0, 1, 2, 5, 10]
  | 1, 0, 8 => [8, 4, 7, 6, 3, 0, 2, 5, 10]
  | 1, 0, 9 => [8, 4, 1, 2, 0, 3, 11, 10]
  | 1, 0, 10 => [8, 4, 1, 0, 2, 5, 10]
  | 1, 0, 11 => [8, 4, 1, 2, 5, 10]
  | 1, 1, 1 => [9, 5, 10, 11]
  | 1, 1, 2 => [9, 5, 2, 1, 0, 3, 11]
  | 1, 1, 3 => [9, 5, 2, 0, 3, 11]
  | 1, 1, 5 => [9, 5, 10, 11]
  | 1, 1, 6 => [9, 8, 4, 7, 6, 3, 0, 2, 5, 10, 11]
  | 1, 1, 7 => [9, 5, 2, 0, 1, 4, 7, 6, 3, 11]
  | 1, 1, 8 => [9, 5, 2, 1, 4, 7, 6, 3, 11]
  | 1, 1, 9 => [9, 8, 4, 1, 2, 0, 3, 11]
  | 1, 1, 10 => [9, 5, 2, 1, 0, 3, 11]
  | 1, 1, 11 => [9, 5, 2, 0, 3, 11]
  | 2, 0, 1 => [10, 11, 3, 6]
  | 2, 0, 2 => [10, 5, 2, 1, 0, 3, 6]
  | 2, 0, 3 => [10, 5, 2, 0, 3, 6]
  | 2, 0, 5 => [10, 11, 3, 6]
  | 2, 0, 6 => [10, 11, 3, 0, 2, 5, 9, 8, 4, 7, 6]
  | 2, 0, 7 => [10, 5, 9, 8, 4, 1, 2, 0, 3, 6]
  | 2, 0, 8 => [10, 5, 9, 8, 4, 1, 0, 3, 6]
  | 2, 0, 9 => [10, 5, 2, 0, 1, 4, 7, 6]
  | 2, 0, 10 => [10, 5, 2, 1, 0, 3, 6]
  | 2, 0, 11 => [10, 5, 2, 0, 3, 6]
  | 2, 1, 1 => [11, 3, 6, 7]
  | 2, 1, 2 => [11, 3, 0, 2, 1, 4, 7]
  | 2, 1, 3 => [11, 3, 0, 1, 4, 7]
  | 2, 1, 5 => [11, 3, 6, 7]
  | 2, 1, 6 => [11, 10, 5, 9, 8, 4, 1, 0, 3, 6, 7]
  | 2, 1, 7 => [11, 3, 0, 1, 2, 5, 9, 8, 4, 7]
  | 2, 1, 8 => [11, 3, 0, 2, 5, 9, 8, 4, 7]
  | 2, 1, 9 => [11, 10, 5, 2, 0, 1, 4, 7]
  | 2, 1, 10 => [11, 3, 0, 2, 1, 4, 7]
  | 2, 1, 11 => [11, 3, 0, 1, 4, 7]
  | _, _, _ => []

/-- The lengths of paths that item 2.4 excludes (apart from the length `0`). -/
def badL : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11]

theorem bad_mem : ∀ ℓ : ℕ, ℓ < 12 → ℓ ≠ 0 → ℓ ≠ 4 → ℓ ∈ badL := by decide

/-- The Boolean path check for the relation `adjS` of `S`. -/
def pathB : List (Fin 12) → Bool
  | a :: b :: l => adjS a b && pathB (b :: l)
  | _ => true

theorem pathB_spec : ∀ l : List (Fin 12), pathB l = true →
    Erdos64.IsPath (fun a b => adjS a b = true) l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have h' : adjS a b = true ∧ pathB (b :: l) = true := by
      simpa [pathB] using h
    exact CycleList.isPath_cons_cons.mpr ⟨h'.1, pathB_spec (b :: l) h'.2⟩

/-- The row `arcList i j ℓ` is an arc from `P i j` to `P (i+1) j` (the equation says that its first
entry is `P i j` and its last entry is `P (i+1) j`), it is a path of `S`, its entries are distinct,
and `ℓ + (length - 1)` is in `{4, 8, 16}`. -/
abbrev ArcOK (i : Fin 3) (j : Fin 2) (ℓ : ℕ) : Prop :=
  arcList i.val j.val ℓ = P i j :: ((arcList i.val j.val ℓ).tail.dropLast ++ [P (i + 1) j]) ∧
  pathB (arcList i.val j.val ℓ) = true ∧
  (arcList i.val j.val ℓ).Nodup ∧
  2 ≤ (arcList i.val j.val ℓ).length ∧
  (ℓ + ((arcList i.val j.val ℓ).length - 1) = 4 ∨
    ℓ + ((arcList i.val j.val ℓ).length - 1) = 8 ∨
    ℓ + ((arcList i.val j.val ℓ).length - 1) = 16)

/-- The finite part of item 2.4, checked by the kernel (`decide`). -/
theorem arcOK_all : ∀ i : Fin 3, ∀ j : Fin 2, ∀ ℓ ∈ badL, ArcOK i j ℓ := by decide

theorem P_ne_succ : ∀ (i : Fin 3) (j : Fin 2), P i j ≠ P (i + 1) j := by decide

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A path with at least one edge: its vertex list is `u :: (I ++ [v])`. -/
theorem support_split {u v : V} : ∀ (Q : G.Walk u v), 1 ≤ Q.length →
    ∃ I : List V, Q.support = u :: (I ++ [v]) ∧ I.length + 1 = Q.length
  | .nil, h => by simp at h
  | .cons _ .nil, _ => ⟨[], by simp, by simp⟩
  | .cons (v := w) _ (.cons h' p'), _ => by
    obtain ⟨I, hI, hlen⟩ := support_split (.cons h' p') (by simp)
    exact ⟨w :: I, by simp [hI], by simp only [Walk.length_cons, List.length_cons] at hlen ⊢; omega⟩

/-- A list of adjacent entries is a path (for the relation of `G`). -/
theorem isPath_of_isChain {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α}, List.IsChain r l → Erdos64.IsPath r l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    obtain ⟨hab, h'⟩ := List.isChain_cons_cons.mp h
    exact CycleList.isPath_cons_cons.mpr ⟨hab, isPath_of_isChain h'⟩

/-- The image of a path under a map that preserves the relation is a path. -/
theorem isPath_map' {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → r' (f a) (f b)) :
    ∀ l : List α, Erdos64.IsPath r l → Erdos64.IsPath r' (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have h' := CycleList.isPath_cons_cons.mp h
    change Erdos64.IsPath r' (f a :: f b :: l.map f)
    exact CycleList.isPath_cons_cons.mpr ⟨hf a b h'.1, isPath_map' f hf (b :: l) h'.2⟩

/-- Gluing an arc `s, B, t` with the path `s, I, t` reversed: a cycle, when the inner vertices of
the path avoid the arc. Its length is `|B| + 2 + |I|`. -/
theorem isCyc_arc {α : Type*} {r : α → α → Prop} (hs : Std.Symm r) {s t : α} {B I : List α}
    (hA : Erdos64.IsPath r (s :: (B ++ [t]))) (hAn : (s :: (B ++ [t])).Nodup)
    (hq : Erdos64.IsPath r (s :: (I ++ [t]))) (hqn : (s :: (I ++ [t])).Nodup)
    (hdisj : ∀ x ∈ I, x ∉ s :: (B ++ [t])) (hlen : 3 ≤ (B.length + 2) + I.length) :
    Erdos64.IsCyc r ((s :: (B ++ [t])) ++ I.reverse) := by
  have hrev : Erdos64.IsPath r (t :: (I.reverse ++ [s])) := by
    have h := CycleList.isPath_reverse hs _ hq
    simpa using h
  have hclose : Erdos64.IsPath r ((s :: (B ++ [t])) ++ I.reverse ++ [s]) := by
    have e : (s :: (B ++ [t])) ++ I.reverse ++ [s] = (s :: B) ++ (t :: (I.reverse ++ [s])) := by
      simp
    have e2 : (s :: B) ++ [t] = s :: (B ++ [t]) := by simp
    rw [e, CycleList.isPath_append_cons t (I.reverse ++ [s]) (s :: B), e2]
    exact ⟨hA, hrev⟩
  have hIn : I.Nodup :=
    List.Nodup.sublist (List.sublist_append_left I [t]) (List.nodup_cons.mp hqn).2
  have hcn : ((s :: (B ++ [t])) ++ I.reverse).Nodup := by
    rw [List.nodup_append]
    refine ⟨hAn, List.nodup_reverse.mpr hIn, ?_⟩
    intro a ha b hb hab
    subst hab
    exact hdisj a (List.mem_reverse.mp hb) ha
  have hcl : ((s :: (B ++ [t])) ++ I.reverse).length = (B.length + 2) + I.length := by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  change Erdos64.IsCyc r (s :: ((B ++ [t]) ++ I.reverse))
  rw [CycleList.isCyc_cons_iff]
  refine ⟨?_, hcn, hclose⟩
  change 3 ≤ ((B ++ [t]) ++ I.reverse).length + 1
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at hcl ⊢
  omega

/-- Item 2.4 for one bad length: a path `Q` of length `ℓ ∈ badL` between `p i j` and `p (i+1) j`
has an inner vertex in `S`, or a cycle of length `4, 8, 16` (contradiction with `noU7`). -/
theorem contra_of_arc {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (i : Fin 3) (j : Fin 2)
    {ℓ : ℕ} (hℓ : ℓ ∈ badL) (Q : G.Walk (W H d₀ (P i j)) (W H d₀ (P (i + 1) j)))
    (hQ : Q.IsPath) (hl : Q.length = ℓ)
    (hout : ∀ z ∈ Q.support, z ∈ Set.range (W H d₀) →
      z = W H d₀ (P i j) ∨ z = W H d₀ (P (i + 1) j)) : False := by
  have hℓ1 : 1 ≤ ℓ := by
    simp only [badL, List.mem_cons, List.mem_nil_iff, or_false] at hℓ
    omega
  obtain ⟨hsplit, hpB, hnd, hlen2, hlenc⟩ := arcOK_all i j ℓ hℓ
  generalize arcList i.val j.val ℓ = A at hsplit hpB hnd hlen2 hlenc
  obtain ⟨B, rfl⟩ : ∃ B, A = P i j :: (B ++ [P (i + 1) j]) := ⟨_, hsplit⟩
  obtain ⟨I, hI, hIlen⟩ := support_split Q (by omega)
  have hqnodup : (W H d₀ (P i j) :: (I ++ [W H d₀ (P (i + 1) j)])).Nodup := by
    rw [← hI]
    exact hQ.support_nodup
  have hqpath : Erdos64.IsPath G.Adj (W H d₀ (P i j) :: (I ++ [W H d₀ (P (i + 1) j)])) := by
    rw [← hI]
    exact isPath_of_isChain Q.isChain_adj_support
  have hApath : Erdos64.IsPath G.Adj
      (W H d₀ (P i j) :: (B.map (W H d₀) ++ [W H d₀ (P (i + 1) j)])) := by
    have h := isPath_map' (W H d₀) (fun a b hab => W_adj hS hab) _ (pathB_spec _ hpB)
    simpa [List.map_append] using h
  have hAn : (W H d₀ (P i j) :: (B.map (W H d₀) ++ [W H d₀ (P (i + 1) j)])).Nodup := by
    have h := hnd.map (W_injective hS)
    simpa [List.map_append] using h
  have hdisj : ∀ x ∈ I,
      x ∉ W H d₀ (P i j) :: (B.map (W H d₀) ++ [W H d₀ (P (i + 1) j)]) := by
    intro x hx hmem
    have hxr : x ∈ Set.range (W H d₀) := by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff, or_false]
        at hmem
      rcases hmem with h | ⟨a, -, ha⟩ | h
      · exact ⟨_, h.symm⟩
      · exact ⟨a, ha⟩
      · exact ⟨_, h.symm⟩
    have hxQ : x ∈ Q.support := by
      rw [hI]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    have hne := List.nodup_cons.mp hqnodup
    have hxt : x ≠ W H d₀ (P (i + 1) j) :=
      (List.nodup_append.mp hne.2).2.2 x hx _ (List.mem_singleton_self _)
    have hxs : x ≠ W H d₀ (P i j) := fun h => hne.1 (by rw [← h]; exact List.mem_append_left _ hx)
    rcases hout x hxQ hxr with h | h
    · exact hxs h
    · exact hxt h
  have hlen3 : 3 ≤ ((B.map (W H d₀)).length + 2) + I.length := by
    simp only [List.length_map]
    simp only [List.length_cons, List.length_append, List.length_nil] at hlenc
    omega
  have hcyc := isCyc_arc G.symm hApath hAn hqpath hqnodup hdisj hlen3
  have hU : ((W H d₀ (P i j) :: (B.map (W H d₀) ++ [W H d₀ (P (i + 1) j)])) ++
      I.reverse).length ∈ U7 := by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_map,
      List.length_nil] at hlenc ⊢
    simp only [U7, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact H.noU7 _ hcyc hU

/-- **Item 2.4 of Heckman–Krakovski §2** in the setup `S666`. Let `Q` be a path of `G` from
`p i j` to `p (i+1) j` whose inner vertices are not vertices of `S`. Then `Q` has length `4` or at
least `12` (that is, `|Q| = 5` or `|Q| ≥ 13` vertices). -/
theorem item24 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (i : Fin 3) (j : Fin 2)
    (Q : G.Walk (W H d₀ (P i j)) (W H d₀ (P (i + 1) j))) (hQ : Q.IsPath)
    (hout : ∀ z ∈ Q.support, z ∈ Set.range (W H d₀) →
      z = W H d₀ (P i j) ∨ z = W H d₀ (P (i + 1) j)) :
    Q.length = 4 ∨ 12 ≤ Q.length := by
  by_cases h4 : Q.length = 4
  · exact Or.inl h4
  by_cases h12 : 12 ≤ Q.length
  · exact Or.inr h12
  exfalso
  by_cases h0 : Q.length = 0
  · have heq : W H d₀ (P i j) = W H d₀ (P (i + 1) j) :=
      SimpleGraph.Walk.eq_of_length_eq_zero h0
    exact P_ne_succ i j (W_injective hS heq)
  · exact contra_of_arc hS i j (bad_mem Q.length (by omega) h0 h4) Q hQ rfl hout

end Erdos64.Planar.HK.S2
