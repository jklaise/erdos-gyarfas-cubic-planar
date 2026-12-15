/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 6a: list facts of the extraction (gaps from the slot starts, `spos`, the total length 17,
counts of a list that lists a finite set once) and the converse of `validArr_spec`.
-/
module

public import Erdos64.Planar.Top.R10FWordA2
public import Erdos64.Planar.Top.R10FArrReal

/-!
# Lists of the extraction

* `gapsF ln ss`: the gaps after the slot starts `ss` (chain lengths `ln`), the last one up to 17; `SepOK ln ss`: every
  chain ends before the next start (the last before 17). `gapsF_length`, `gapsF_pos` (gaps at least 1),
  `spos_gapsF` (the start of slot `i` is `ss[i]` minus the first start).
* `sum_spos`: the two sums of `validArr` are `spos` at the end.
* `count_map_perm`: counts of a list that lists a finite set once.
* `validArr_of`: the conjuncts of `validArr` give `validArr p a = true`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open Erdos64.Planar.Top.R10F.Arr17K

/-- The gaps after the slot starts `ss` (chain lengths `ln`); the last gap runs to 17. -/
def gapsF (ln : ℕ → ℕ) : List ℕ → List ℕ
  | s :: s' :: ss => (s' - s - ln s) :: gapsF ln (s' :: ss)
  | [s] => [17 - s - ln s]
  | [] => []

/-- The slot starts are separated: every chain ends before the next start, the last one before 17. -/
def SepOK (ln : ℕ → ℕ) : List ℕ → Prop
  | s :: s' :: ss => s + ln s < s' ∧ SepOK ln (s' :: ss)
  | [s] => s + ln s < 17
  | [] => True

theorem gapsF_length (ln : ℕ → ℕ) : ∀ ss : List ℕ, (gapsF ln ss).length = ss.length
  | s :: s' :: ss => by
    have ih := gapsF_length ln (s' :: ss)
    show (gapsF ln (s' :: ss)).length + 1 = (s' :: ss).length + 1
    omega
  | [_] => rfl
  | [] => rfl

theorem gapsF_pos (ln : ℕ → ℕ) : ∀ ss : List ℕ, SepOK ln ss → ∀ g ∈ gapsF ln ss, 1 ≤ g
  | s :: s' :: ss, h, g, hg => by
    have hsep : s + ln s < s' := h.1
    rcases List.mem_cons.1 hg with rfl | hg'
    · omega
    · exact gapsF_pos ln (s' :: ss) h.2 g hg'
  | [s], h, g, hg => by
    have hsep : s + ln s < 17 := h
    have hg' : g = 17 - s - ln s := List.mem_singleton.1 hg
    omega
  | [], _, g, hg => by simp [gapsF] at hg

/-- **The slot starts**: `spos` of the slots at the starts `ss` with the gaps `gapsF` is the start (minus the first
start); at the end it is 17 (minus the first start). -/
theorem spos_gapsF (cl ln : ℕ → ℕ) (hln : ∀ k, (chainOf (cl k)).length = ln k) :
    ∀ (ss : List ℕ), ss ≠ [] → SepOK ln ss → ∀ i ≤ ss.length,
      spos (ss.map cl) (gapsF ln ss) i + ss.getD 0 0 = ss.getD i 17
  | s :: s' :: ss, _, _, 0, _ => by
    show spos (cl s :: (s' :: ss).map cl) ((s' - s - ln s) :: gapsF ln (s' :: ss)) 0 + s = s
    rw [spos_zero]
    omega
  | s :: s' :: ss, _, h, i + 1, hi => by
    have hsep : s + ln s < s' := h.1
    have ih := spos_gapsF cl ln hln (s' :: ss) (List.cons_ne_nil _ _) h.2 i
      (by simp only [List.length_cons] at hi ⊢; omega)
    have ih' : spos ((s' :: ss).map cl) (gapsF ln (s' :: ss)) i + s' = (s' :: ss).getD i 17 := ih
    show spos (cl s :: (s' :: ss).map cl) ((s' - s - ln s) :: gapsF ln (s' :: ss)) (i + 1) + s =
      (s' :: ss).getD i 17
    rw [spos_succ, hln]
    omega
  | [s], _, _, 0, _ => by
    show spos [cl s] [17 - s - ln s] 0 + s = s
    rw [spos_zero]
    omega
  | [s], _, h, i + 1, hi => by
    have hsep : s + ln s < 17 := h
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    show spos [cl s] [17 - s - ln s] (0 + 1) + s = 17
    rw [spos_succ, hln, spos_zero]
    omega
  | [], hne, _, _, _ => absurd rfl hne

theorem foldl_len_init : ∀ (l : List ℕ) (a : ℕ),
    l.foldl (fun s c => s + (chainOf c).length) a = a + l.foldl (fun s c => s + (chainOf c).length) 0
  | [], a => by simp
  | c :: l, a => by
    show l.foldl (fun s c => s + (chainOf c).length) (a + (chainOf c).length) =
      a + l.foldl (fun s c => s + (chainOf c).length) (0 + (chainOf c).length)
    rw [foldl_len_init l (a + (chainOf c).length), foldl_len_init l (0 + (chainOf c).length)]
    omega

theorem foldl_add_init : ∀ (l : List ℕ) (a : ℕ), l.foldl (· + ·) a = a + l.foldl (· + ·) 0
  | [], a => by simp
  | g :: l, a => by
    show l.foldl (· + ·) (a + g) = a + l.foldl (· + ·) (0 + g)
    rw [foldl_add_init l (a + g), foldl_add_init l (0 + g)]
    omega

/-- The two sums of `validArr` are `spos` at the end. -/
theorem sum_spos : ∀ (cs gs : List ℕ), cs.length = gs.length →
    cs.foldl (fun s c => s + (chainOf c).length) 0 + gs.foldl (· + ·) 0 = spos cs gs cs.length
  | [], [], _ => by simp [spos_zero]
  | c :: cs, g :: gs, h => by
    have ih := sum_spos cs gs (by simpa using h)
    show cs.foldl (fun s c => s + (chainOf c).length) (0 + (chainOf c).length) + gs.foldl (· + ·) (0 + g) =
      spos (c :: cs) (g :: gs) (cs.length + 1)
    rw [foldl_len_init cs (0 + (chainOf c).length), foldl_add_init gs (0 + g), spos_succ, ← ih]
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Counts of a list that lists a finite set once.** -/
theorem count_map_perm {α : Type*} {R : Finset α} {l : List α} (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ R)
    (g : α → ℕ) (k : ℕ) : (l.map g).count k = (R.filter (fun x => g x = k)).card := by
  classical
  have hl : (l : Multiset α) = R.val := by
    have h1 : l.toFinset = R := by
      ext x
      rw [List.mem_toFinset]
      exact hmem x
    rw [← h1, List.toFinset_val, List.Nodup.dedup hnd]
  rw [← Multiset.coe_count, ← Multiset.map_coe, hl, Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr (fun x _ => eq_comm))

/-- **The conjuncts of `validArr`** give `validArr p a = true` (converse of R10F's `validArr_spec`). -/
theorem validArr_of {p : List ℕ} {a : Arr} (h1 : a.cls.head? = p.head?)
    (h2 : ∀ k < 23, a.cls.count k = p.count k) (h3 : a.cls.length = a.ori.length)
    (h4 : a.cls.length = a.gl.length) (h5 : ∀ g ∈ a.gl, 1 ≤ g)
    (h6 : a.cls.foldl (fun s c => s + (chainOf c).length) 0 + a.gl.foldl (· + ·) 0 = 17)
    (h7 : a.word < 2 ^ 68)
    (h8g : ∀ j < 17, getW (build a.cls a.ori a.gl).w j = 1 → isGapVal (getW a.word j) = true)
    (h8c : ∀ j < 17, getW (build a.cls a.ori a.gl).w j ≠ 1 →
      getW a.word j = getW (build a.cls a.ori a.gl).w j)
    (h9 : ∀ con ∈ (build a.cls a.ori a.gl).cons, con.ok a.word = true) : validArr p a = true := by
  unfold validArr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · first
    | exact h1
    | simpa using h1
  · first
    | exact h2
    | (intro k hk; simpa using h2 k hk)
  · first
    | exact h3
    | simpa using h3
  · first
    | exact h4
    | simpa using h4
  · first
    | exact h5
    | (intro g hg; simpa using h5 g hg)
  · first
    | exact h6
    | simpa using h6
  · first
    | exact h7
    | simpa using h7
  · intro j hj
    by_cases hw : getW (build a.cls a.ori a.gl).w j = 1
    · simp [hw, h8g j hj hw]
    · simp [hw, h8c j hj hw]
  · first
    | exact h9
    | (intro con hcon; simpa using h9 con hcon)

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.gapsF_length
#print axioms Erdos64.Planar.Top.ARRC.gapsF_pos
#print axioms Erdos64.Planar.Top.ARRC.spos_gapsF
#print axioms Erdos64.Planar.Top.ARRC.sum_spos
#print axioms Erdos64.Planar.Top.ARRC.count_map_perm
#print axioms Erdos64.Planar.Top.ARRC.validArr_of
