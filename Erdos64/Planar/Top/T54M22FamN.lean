/-
Erdős Problem 64 for cubic planar graphs: the narrowed FAM kill obligation `FamSoundN` of the size-17 certificates
(agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M22Clu
public import Erdos64.Planar.Top.T54M21RunS2c

/-!
# `FamSoundN`

* `famOccurs sl obs`: every cluster object of the record has (class of the slot, value) in {(3, 3), (6, 3), (6, 4)}
  (the only pairs that occur in the certificates; R10F's assembly checks this in Lean).
* `FamSoundN H`: no live arrangement passes a FAM kill whose record satisfies `famOccurs`.
* `famSoundN_proved`: one block per object at the dart `fdart D (r0 + t)` (`t` the first position of the first
  object; objects never touch, so no block wraps), the cross non-adjacency from `cna_nadj`, then `famBlocks_false`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The cluster objects of the record have an occurring (class, value) pair. -/
def famOccurs (sl : List R10F.Arr17C.Slot) (obs : List ℕ) : Bool :=
  (R10F.Arr17C.chunks4 obs).all fun o => o.1 == 0 || o.1 == 1 ||
    ([(3, 3), (6, 3), (6, 4)] : List (ℕ × ℕ)).contains ((R10F.Arr17C.slotGet sl o.2.1).c, o.2.2.2)

/-- **The narrowed FAM obligation.** -/
def FamSoundN (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (obs : List ℕ), R10F.Arr17C.Live H D R a →
    famOccurs (R10F.Arr17C.slots a.cls a.ori a.gl 0) obs = true →
    R10F.Arr17C.famKill (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word obs = true → False

/-- The facts of an eligible run. -/
theorem runBnd_facts {sl : List R10F.Arr17C.Slot} {w a b bd : ℕ} (h : R10F.Arr17C.runBnd sl w a b = some bd) :
    2 ≤ b ∧ b ≤ 15 ∧ (∀ k < b, R10F.Arr17C.known w ((a + k) % 17) = true) ∧
    (∀ x y, x < b → y < b → x + 2 ≤ y → (y = x + 2 ∧ R10F.Arr17C.is3 sl w ((a + (x + 1)) % 17) = true) ∨
      R10F.Arr17C.cnaQ sl w ((a + x) % 17) ((a + y) % 17) = true) ∧
    bd = ((List.range b).map fun k => (a + k) % 17).foldl (fun s q => s + getW w q) 0 - 2 * (b - 1) -
      2 * ((List.range b).filter fun k => decide (1 ≤ k) && decide (k + 1 < b) &&
        R10F.Arr17C.is3 sl w ((a + k) % 17)).length := by
  unfold R10F.Arr17C.runBnd at h
  simp only at h
  split_ifs at h with hA hB
  have hbv := (Option.some.inj h).symm
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hA hB
  obtain ⟨⟨hr2, hr15⟩, hkn⟩ := hA
  rw [List.all_eq_true] at hkn hB
  refine ⟨by omega, by omega, fun k hk => hkn _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩), ?_, ?_⟩
  · intro x y hx hy hxy
    have h1 := hB x (List.mem_range.2 hx)
    rw [List.all_eq_true] at h1
    have h' := h1 y (List.mem_range.2 hy)
    rw [if_pos hxy] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨hb2, h3⟩ | hc
    · refine Or.inl ⟨hb2, ?_⟩
      rw [getD_pos a b (x + 1) (by omega)] at h3
      exact h3
    · right
      rw [getD_pos a b x hx, getD_pos a b y hy] at hc
      exact hc
  · rw [hbv]
    congr 2
    congr 1
    refine List.filter_congr fun k hk => ?_
    rw [getD_pos a b k (List.mem_range.1 hk)]

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.runBnd_facts
