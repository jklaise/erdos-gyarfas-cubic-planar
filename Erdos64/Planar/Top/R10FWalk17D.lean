/-
Erdős Problem 64 for cubic planar graphs: the tree walk of the size-17 certificates, part D (agent R10F, 2026-12-11).
The templates of a cyclic order are complete: a live normalised arrangement of the order has its orientation vector
in `orientsP` and its gap lengths in `comps`, so its template is in `tplList`. With `order_sound` this gives
`certOrder_sound`: if every template of the order is closed, no live normalised arrangement of the order exists.
-/
module

public import Erdos64.Planar.Top.R10FWalk17C2

/-!
# Tree walk, part D: `certOrder_sound`

* `mem_foldr_app`: membership in a `foldr` of appends.
* `mem_orientsP`: a normalised orientation vector is in `orientsP`.
* `mem_comps`: gap lengths at least 1 with the right sum are in `comps`.
* `validArr_gl`, `mem_tplList`.
* `certOrder_sound`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_foldr_app {α β : Type} (f : α → List β) : ∀ (l : List α) (x : β),
    x ∈ l.foldr (fun a acc => f a ++ acc) [] ↔ ∃ a ∈ l, x ∈ f a
  | [], x => by simp
  | a :: l, x => by
    show x ∈ f a ++ l.foldr (fun a acc => f a ++ acc) [] ↔ ∃ b ∈ a :: l, x ∈ f b
    rw [List.mem_append, mem_foldr_app f l x]
    constructor
    · rintro (h | ⟨b, hb, hx⟩)
      · exact ⟨a, List.mem_cons_self, h⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩
    · rintro ⟨b, hb, hx⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl hx
      · exact Or.inr ⟨b, hb, hx⟩

/-- **A normalised orientation vector is in `orientsP`.** -/
theorem mem_orientsP : ∀ (cs : List ℕ) (os : List Bool), cs.length = os.length →
    (∀ s < cs.length, palin (cs.getD s 99) = true → os.getD s true = true) → os ∈ orientsP cs
  | [], [], _, _ => List.mem_singleton.2 rfl
  | c :: cs, o :: os, hl, hp => by
    have ih := mem_orientsP cs os (by simpa using hl)
      (fun s hs h => hp (s + 1) (by simp only [List.length_cons]; omega) h)
    refine (mem_foldr_app (fun o' => if palin c then [true :: o'] else [true :: o', false :: o'])
      (orientsP cs) (o :: os)).2 ⟨os, ih, ?_⟩
    show o :: os ∈ (if palin c then [true :: os] else [true :: os, false :: os])
    by_cases hpc : palin c = true
    · have ho : o = true := hp 0 (by simp) hpc
      rw [if_pos hpc, ho]
      exact List.mem_singleton.2 rfl
    · rw [if_neg hpc]
      cases o
      · exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
      · exact List.mem_cons_self
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

/-- **Gap lengths at least 1 with sum `t` are a composition of `t`.** -/
theorem mem_comps : ∀ (k t : ℕ) (gl : List ℕ), gl.length = k → (∀ g ∈ gl, 1 ≤ g) →
    gl.foldl (· + ·) 0 = t → gl ∈ comps t k
  | 0, t, [], _, _, ht => by
    have ht0 : t = 0 := by simpa using ht.symm
    subst ht0
    simp [comps]
  | k + 1, t, g :: gl, hl, hg, ht => by
    have hg1 := hg g List.mem_cons_self
    have ht' : g + gl.foldl (· + ·) 0 = t := by
      rw [List.foldl_cons, foldl_add_acc gl (0 + g)] at ht
      omega
    have ih := mem_comps k (t - g) gl (by simpa using hl) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (by omega)
    show g :: gl ∈ (List.range t).foldr (fun i acc => (comps (t - (i + 1)) k).map ((i + 1) :: ·) ++ acc) []
    refine (mem_foldr_app (fun i => (comps (t - (i + 1)) k).map ((i + 1) :: ·)) _ _).2
      ⟨g - 1, List.mem_range.2 (by omega), ?_⟩
    show g :: gl ∈ (comps (t - (g - 1 + 1)) k).map ((g - 1 + 1) :: ·)
    rw [show g - 1 + 1 = g by omega]
    exact List.mem_map.2 ⟨gl, ih, rfl⟩
  | 0, _, _ :: _, hl, _, _ => absurd hl (by simp)
  | _ + 1, _, [], hl, _, _ => absurd hl (by simp)

theorem validArr_gl {p : List ℕ} {a : Arr} (h : validArr p a = true) : ∀ g ∈ a.gl, 1 ≤ g := by
  simp only [validArr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h5⟩, -⟩, -⟩, -⟩, -⟩ := h
  intro g hg
  have := List.all_eq_true.1 h5 g hg
  simpa using this

theorem mem_tplList (first : ℕ) (perm : List ℕ) (o : List Bool) (gl : List ℕ) (ho : o ∈ orientsP (first :: perm))
    (hg : gl ∈ comps (17 - (first :: perm).foldl (fun s c => s + (chainOf c).length) 0) (first :: perm).length) :
    (o, gl) ∈ tplList first perm :=
  (mem_foldr_app (fun o => (comps (17 - (first :: perm).foldl (fun s c => s + (chainOf c).length) 0)
    (first :: perm).length).map (fun gl => (o, gl))) _ _).2 ⟨o, ho, List.mem_map.2 ⟨gl, hg, rfl⟩⟩

/-- **`certOrder_sound`**: if every template of the cyclic order `first :: perm` is closed, no live normalised
arrangement has this order. -/
theorem certOrder_sound {H : HK.HKData G} (first : ℕ) (perm : List ℕ)
    (hall : ∀ t ∈ tplList first perm, TplClosed H (first :: perm) t.1 t.2) (D : G.Dart)
    (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (hL : Live H D R a) (hN : Normal a)
    (hc : a.cls = first :: perm) : False := by
  obtain ⟨p, hv⟩ := hL.2.1
  obtain ⟨hlo, hlg, -, -⟩ := validArr_spec hv
  have hsum := (validArr_more hv).1
  have hg1 := validArr_gl hv
  have hmem : (a.ori, a.gl) ∈ tplList first perm := by
    apply mem_tplList
    · rw [← hc]
      exact mem_orientsP a.cls a.ori hlo hN
    · rw [← hc]
      exact mem_comps _ _ a.gl hlg.symm hg1 (by omega)
  exact hall _ hmem D R a hL hN hc rfl rfl

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.mem_orientsP
#print axioms Erdos64.Planar.Top.R10F.Arr17C.mem_comps
#print axioms Erdos64.Planar.Top.R10F.Arr17C.mem_tplList
#print axioms Erdos64.Planar.Top.R10F.Arr17C.certOrder_sound
