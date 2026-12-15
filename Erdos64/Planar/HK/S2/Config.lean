/-
Erdős Problem 64 for cubic planar graphs: a Boolean cycle check on integer-labelled
configurations (track H2b1). The items 2.5–2.10 of Heckman–Krakovski §2 each refute a finite list
of configurations. A configuration is an edge list `E` on labels `ℕ`, and a witness is a list `C`
of labels. The check `cycB E C` is decidable; if a map `φ : ℕ → V` sends the edges of `E` to
edges of `G` and is injective on the labels of `C`, then `C` gives a cycle of `G`, which `noU7`
forbids when its length is in `U7`.
-/
module

public import Erdos64.Planar.HK.Interface
public import Erdos64.Planar.CycleList.Path

/-!
# Boolean cycle checks on labelled configurations

* `adjE E a b`: the labels `a` and `b` are adjacent in the edge list `E` (either orientation).
* `pathE E C`: consecutive labels of `C` are adjacent in `E`.
* `cycB E C`: `C` has at least three labels, no label twice, consecutive labels adjacent, and the
  last label adjacent to the first.
* `contra_of_cycB`: such a cycle, under an injective map to the vertices of `G` that sends the edges
  of `E` to edges of `G`, contradicts `noU7` when its length is in `U7`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

/-- The labels `a` and `b` are adjacent in the edge list `E` (in either orientation). -/
def adjE (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Consecutive labels of the list are adjacent in `E`. -/
def pathE (E : List (ℕ × ℕ)) : List ℕ → Bool
  | a :: b :: l => adjE E a b && pathE E (b :: l)
  | _ => true

/-- A labelled cycle of `E`: at least three labels, no label twice, consecutive labels adjacent,
and the last label adjacent to the first. -/
def cycB (E : List (ℕ × ℕ)) (C : List ℕ) : Bool :=
  decide (3 ≤ C.length) && decide C.Nodup && pathE E C &&
    adjE E (C.getLast?.getD 0) (C.head?.getD 0)

theorem adjE_iff {E : List (ℕ × ℕ)} {a b : ℕ} :
    adjE E a b = true ↔ ∃ e ∈ E, (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
  simp [adjE, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem pathE_spec (E : List (ℕ × ℕ)) : ∀ l : List ℕ, pathE E l = true →
    Erdos64.IsPath (fun a b => adjE E a b = true) l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have h' : adjE E a b = true ∧ pathE E (b :: l) = true := by
      simpa [pathE] using h
    exact CycleList.isPath_cons_cons.mpr ⟨h'.1, pathE_spec E (b :: l) h'.2⟩

/-- The image of a path under a map that preserves the relation is a path. -/
theorem isPath_map_cfg {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → r' (f a) (f b)) :
    ∀ l : List α, Erdos64.IsPath r l → Erdos64.IsPath r' (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have h' := CycleList.isPath_cons_cons.mp h
    change Erdos64.IsPath r' (f a :: f b :: l.map f)
    exact CycleList.isPath_cons_cons.mpr ⟨hf a b h'.1, isPath_map_cfg f hf (b :: l) h'.2⟩

/-- **The configuration lemma.** A `cycB` cycle of `E` whose labels are sent injectively to the
vertices of `G`, with the edges of `E` sent to edges of `G`, is a cycle of `G`; if its length is
in `U7`, this contradicts `noU7`. -/
theorem contra_of_cycB {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) (φ : ℕ → V) (E : List (ℕ × ℕ)) (C : List ℕ)
    (hE : ∀ e ∈ E, G.Adj (φ e.1) (φ e.2))
    (hinj : ∀ a ∈ C, ∀ b ∈ C, φ a = φ b → a = b)
    (hC : cycB E C = true) (hU : C.length ∈ HK.U7) : False := by
  have hsplit : ((3 ≤ C.length ∧ C.Nodup) ∧ pathE E C = true) ∧
      adjE E (C.getLast?.getD 0) (C.head?.getD 0) = true := by
    simpa [cycB, Bool.and_eq_true, decide_eq_true_iff] using hC
  obtain ⟨⟨⟨h3, hnd⟩, hpath⟩, hclose⟩ := hsplit
  have hadj : ∀ a b, adjE E a b = true → G.Adj (φ a) (φ b) := by
    intro a b hab
    obtain ⟨e, he, h⟩ := adjE_iff.1 hab
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hE e he
      rw [h1, h2] at this
      exact this
    · have := hE e he
      rw [h1, h2] at this
      exact this.symm
  have hr : Erdos64.IsPath (fun a b => adjE E a b = true) C := pathE_spec E C hpath
  have hr' : Erdos64.IsPath G.Adj (C.map φ) :=
    isPath_map_cfg φ (fun a b hab => hadj a b hab) C hr
  have hnd' : (C.map φ).Nodup := List.Nodup.map_on (fun a ha b hb hab => hinj a ha b hb hab) hnd
  have hlen : (C.map φ).length = C.length := List.length_map ..
  obtain ⟨a, t, rfl⟩ : ∃ a t, C = a :: t := by
    cases C with
    | nil => simp at h3
    | cons a t => exact ⟨a, t, rfl⟩
  have hcl : ∀ x y, ((a :: t).map φ).head? = some x → ((a :: t).map φ).getLast? = some y →
      G.Adj y x := by
    intro x y hx hy
    simp only [List.head?_map, List.head?_cons, Option.map_some, Option.some.injEq] at hx
    rw [List.getLast?_map] at hy
    obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 hy
    simp only [hz, Option.getD_some, List.head?_cons] at hclose
    subst hx
    subst hzy
    exact hadj z a hclose
  have hcyc : Erdos64.IsCyc G.Adj ((a :: t).map φ) :=
    ⟨by rw [hlen]; exact h3, hnd', hr', hcl⟩
  exact H.noU7 _ hcyc (by rw [hlen]; exact hU)

end Erdos64.Planar.HK.S2
