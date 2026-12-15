/-
Erdős Problem 64 for cubic planar graphs: the leaf tests of the bitmask checker equal the list
tests (Track S3T, layer two of the equality proof of `chkTopB`).

A word `S` represents a state `st` when each valid vertex has the field `enc (lkp st key)`. The
leaf tests read the fields, and they agree with the list tests on such words.
-/
module

public import Erdos64.Planar.HK.S3.TreeBitsDig

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- The field value of an optional label: zero for none, the label plus one otherwise. -/
def enc : Option ℕ → ℕ
  | none => 0
  | some ℓ => ℓ + 1

/-- A vertex `(s, v)` of one of the two clusters. -/
def ValidV (P : Pair) (s v : ℕ) : Prop := (s = 1 ∧ v < P.n1) ∨ (s = 2 ∧ v < P.n2)

theorem kid_inj {P : Pair} {s v s' v' : ℕ} (h : ValidV P s v) (h' : ValidV P s' v')
    (hk : kid P s v = kid P s' v') : s = s' ∧ v = v' := by
  unfold ValidV kid at *
  rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> rcases h' with ⟨rfl, hv'⟩ | ⟨rfl, hv'⟩ <;>
    simp_all <;> omega

theorem lkp_none_iff (st : State) (key : ℕ × ℕ) :
    lkp st key = none ↔ key ∉ st.map Prod.fst := by
  induction st with
  | nil => simp [lkp]
  | cons e st ih =>
    obtain ⟨k, x⟩ := e
    unfold lkp
    by_cases hk : k = key
    · simp [hk]
    · simp only [hk, if_false, List.map_cons, List.mem_cons]
      rw [ih]
      constructor
      · rintro h (h1 | h2)
        · exact hk (h1.symm)
        · exact h h2
      · intro h h2
        exact h (Or.inr h2)

/-- The label of the first entry with key `key`, when keys are distinct. -/
theorem lkp_some_of_mem (st : State) (key : ℕ × ℕ) (ℓ : ℕ)
    (hnd : (st.map Prod.fst).Nodup) (h : (key, ℓ) ∈ st) : lkp st key = some ℓ := by
  induction st with
  | nil => simp at h
  | cons e st ih =>
    obtain ⟨k, x⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold lkp
    rcases List.mem_cons.1 h with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp
    · have hk : k ≠ key := by
        intro hkey
        apply hnd.1
        rw [hkey]
        exact List.mem_map.2 ⟨(key, ℓ), h1, rfl⟩
      rw [if_neg hk]
      exact ih hnd.2 h1

/-- Field `k` after storing `ℓ` is the encoding of the label. -/
theorem labB_eq {P : Pair} {S : ℕ} {st : State} {s v : ℕ} (hs : s ≠ 0)
    (hF : fld S (kid P s v) = enc (lkp st (s, v))) :
    labB P S s v = lkp st (s, v) := by
  unfold labB
  rw [if_neg hs, hF]
  cases h : lkp st (s, v) with
  | none => simp [enc]
  | some ℓ => simp [enc]

/-- Edges of a range face: the labels are the positions. -/
theorem edgeAtL_range (L p : ℕ) :
    edgeAtL ((List.range L).map some) p = if p < L then some (p, (p + 1) % L) else none := by
  unfold edgeAtL
  by_cases hp : p < L
  · have hL : 0 < L := by omega
    have hlt : (p + 1) % L < L := Nat.mod_lt _ hL
    simp [hp, hlt]
  · simp [hp]

end Erdos64.Planar.HK.S3.Tree
