/-
Erdős Problem 64 for cubic planar graphs: Form B of the M-row (`MRowAtW`) at the sizes with overlap classes, from
narrow named inputs (agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Glue

/-!
# Form B: `MRowAtW` from R3 pairs, class route tables and the triple exclusion

At the sizes 33..56 and 65..71 S3R's open R3 leaves survive for four sorted `=P` key pairs (`survS`): (2,5), (2,8),
(5,5), (28,30). Two members of such a pair can share a vertex off `f`, so route compatibility (Form A) is not
available. Form B treats an overlapping pair as one item with the value set `[0, keyMW k1 + keyMW k2]`.

Named inputs at one size `n`:
* `R3PairsNSAt H n`: `R3PairAt H n k1 k2` for the 402 sorted `=P` pairs that are not survivor pairs.
* `ClsRoutesAt H n`: `ClsRouteAt H n k1 k2` for the four survivor pairs (the class route tables). In every
  P-disjoint placement, every `t ≤ keyMW k1 + keyMW k2` is `ω1 + ω2` with routes whose vertices are disjoint off `f`.
* `TripleExclAt H n`: no member of `Π_f` shares a vertex off `f` with two other members (S3R section 14).

Proof of `mrowAtW_formB` (`9 ≤ n ≤ 127`). If the M-row fails, the `=P` members split into items
(`exists_items_aux`: overlapping pairs and singletons, partners stay inside an item). Lemma 4.2' with interval items
(`exists_values_items`) gives item values with the sum `α(n) - n`. The routes of the items (`item_entries`:
`tabRoute` for a singleton, `ClsRouteAt` for a pair) are disjoint off `f`: inside a pair by `ClsRouteAt`, across items
because members of distinct items do not overlap. `compose_routes_false` (R2) then gives a cycle of length `α(n)`,
which `noU7` forbids.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Lemma 4.2' with interval items -/

/-- The value set of an item: a text set (index `inl`) or an interval `[0, m + 1]` (index `inr m`). -/
def itSet : Fin 30 ⊕ ℕ → Set ℕ
  | Sum.inl i => HK.S4.extSet i
  | Sum.inr m => Set.Icc 0 (m + 1)

/-- The top of an item. -/
def itM : Fin 30 ⊕ ℕ → ℕ
  | Sum.inl i => HK.S4.extM i
  | Sum.inr m => m + 1

theorem admissible_Icc_succ (m : ℕ) : HK.S4.Admissible (Set.Icc 0 (m + 1)) (m + 1) where
  one_le := Nat.succ_le_succ (Nat.zero_le m)
  zero_mem := Set.mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩
  top_mem := Set.mem_Icc.2 ⟨Nat.zero_le _, le_rfl⟩
  subset_Icc := fun _ hx => hx
  gap := fun _ hx => Or.inl (Set.mem_Icc.2 ⟨Nat.zero_le _, hx.le⟩)

theorem admissible_it : ∀ X, HK.S4.Admissible (itSet X) (itM X)
  | Sum.inl i => HK.S4.admissible_extSet i
  | Sum.inr m => admissible_Icc_succ m

theorem pair_it : ∀ X Y, itSet X + itSet Y = Set.Icc 0 (itM X + itM Y)
  | Sum.inl i, Sum.inl j => HK.S4.pair_extSet i j
  | Sum.inl i, Sum.inr m => by
    show HK.S4.extSet i + Set.Icc 0 (m + 1) = Set.Icc 0 (HK.S4.extM i + (m + 1))
    rw [add_comm (HK.S4.extSet i), (HK.S4.admissible_extSet i).add_Icc (s := m + 1) (by omega),
      Nat.add_comm (m + 1)]
  | Sum.inr m, Sum.inl i => (HK.S4.admissible_extSet i).add_Icc (s := m + 1) (by omega)
  | Sum.inr m, Sum.inr m' => (admissible_Icc_succ m').add_Icc (s := m + 1) (by omega)

/-- **Lemma 4.2' with interval items**: for at least two items, or one interval item, whose tops sum to at least
`α(n) - n`, some values in the item sets sum to `α(n) - n`. -/
theorem exists_values_items (Xs : List (Fin 30 ⊕ ℕ)) (h : 2 ≤ Xs.length ∨ ∃ m, Xs = [Sum.inr m]) {n : ℕ}
    (hL : HK.S4.alpha n - n ≤ (Xs.map itM).sum) :
    ∃ w : List ℕ, List.Forall₂ (fun X ω => ω ∈ itSet X) Xs w ∧ w.sum = HK.S4.alpha n - n := by
  rcases h with h | ⟨m, rfl⟩
  · have hS := HK.S4.sum_eq_Icc_of_admissible admissible_it pair_it Xs h
    obtain ⟨d, hd, hnd⟩ := HK.S4.exists_add_eq_alpha (S := (Xs.map itSet).sum) (by rw [hS]) hL
    obtain ⟨w, hw, hwd⟩ := (HK.S4.mem_list_sum_iff _ d).1 hd
    exact ⟨w, List.forall₂_map_left_iff.1 hw, by omega⟩
  · refine ⟨[HK.S4.alpha n - n], List.Forall₂.cons ?_ List.Forall₂.nil, by simp⟩
    have hL' : HK.S4.alpha n - n ≤ m + 1 := by simpa [itM] using hL
    show HK.S4.alpha n - n ∈ Set.Icc 0 (m + 1)
    exact Set.mem_Icc.2 ⟨Nat.zero_le _, hL'⟩

/-! ### Entries: clusters with a value and a route -/

/-- An entry `(c, ω, Q)`: a positive value `ω` and a valid route `Q` of `c` of length `|P| + ω`. -/
abbrev EntOK {H : HK.HKData G} {f : H.ρ.Face} (e : Cluster H f × ℕ × List ℕ) : Prop :=
  0 < e.2.1 ∧ e.1.T.routeOK (ClusterType.toFin e.1.T e.2.2) = true ∧
    (ClusterType.toFin e.1.T e.2.2).length = e.1.T.path.length + e.2.1

/-- Two entries: distinct clusters, and routes with no common vertex off `f`. -/
abbrev EntRel {H : HK.HKData G} {f : H.ρ.Face} (e e' : Cluster H f × ℕ × List ℕ) : Prop :=
  e.1 ≠ e'.1 ∧ ∀ v ∈ ClusterType.toFin e.1.T e.2.2, ∀ v' ∈ ClusterType.toFin e'.1.T e'.2.2,
    e.1.φ v = e'.1.φ v' → e.1.φ v ∈ H.ρ.faceVerts f

/-- **The composition step with given routes**: entries of distinct path-disjoint clusters of `R`, with routes
disjoint off `f` and values summing to `α(n) - n`, are absurd (R2, `blocks_false`, and `noU7`). -/
theorem compose_routes_false (H : HK.HKData G) (d₀ : G.Dart) (n : ℕ) (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (h9 : 9 ≤ n) (h127 : n ≤ 127) (R : Finset (Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (c₀ : Cluster H (H.ρ.face d₀)) (hc₀ : c₀ ∈ R) (Z : List (Cluster H (H.ρ.face d₀) × ℕ × List ℕ))
    (hZR : ∀ a ∈ Z, a.1 ∈ R) (hZok : ∀ a ∈ Z, EntOK a) (hZd : Z.Pairwise EntRel)
    (hsum : (Z.map fun a => a.2.1).sum = HK.S4.alpha n - n) : False := by
  set D := c₀.d₀ with hDdef
  have hD : H.ρ.face D = H.ρ.face d₀ := c₀.face_d₀
  have hDn : H.ρ.faceLen (H.ρ.face D) = n := by rw [hD]; exact hn
  set blk : Cluster H (H.ρ.face d₀) × ℕ × List ℕ → FaceBlock V := fun a => clusterBlock D a.1 a.2.2 with hblk
  set B := Z.map blk with hB
  have hBmem : ∀ b ∈ B, ∃ a ∈ Z, blk a = b := fun b hb => List.mem_map.1 hb
  have hBok : ∀ b ∈ B, b.OK H D := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hBmem b hb
    exact clusterBlock_ok D hD a.1 _ (hZok a ha).2.1 (by rw [(hZok a ha).2.2]; omega)
  have hBend : ∀ b ∈ B, b.s + b.p ≤ n := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hBmem b hb
    have := off_add_le c₀ a.1 (fun hne => hdisj a.1 (hZR a ha) c₀ hc₀ hne)
    rw [hn] at this
    exact this
  let ID : FaceBlock V → FaceBlock V → Prop := fun b b' =>
    ∀ q, b.s ≤ q → q < b.s + b.p → b'.s ≤ q → q < b'.s + b'.p → False
  let WD : FaceBlock V → FaceBlock V → Prop := fun b b' => ∀ x ∈ b.W, x ∉ b'.W
  have hIDs : ∀ {b b'}, ID b b' → ID b' b := fun h q h1 h2 h3 h4 => h q h3 h4 h1 h2
  have hWDs : ∀ {b b'}, WD b b' → WD b' b := fun h x hx hx' => h x hx' hx
  have hBID : B.Pairwise ID := by
    rw [hB, List.pairwise_map]
    refine hZd.imp_of_mem fun {a a'} ha ha' hne => ?_
    intro q h1 h2 h3 h4
    exact off_disj D hD a.1 a'.1 (hdisj a.1 (hZR a ha) a'.1 (hZR a' ha') hne.1) q h1 h2 h3 h4
  have hBWD : B.Pairwise WD := by
    rw [hB, List.pairwise_map]
    refine hZd.imp_of_mem fun {a a'} ha ha' hne => ?_
    intro x hx hx'
    have hc := hZR a ha
    have hc' := hZR a' ha'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v', hv', hvv⟩ := List.mem_map.1 hx'
    have hf : a.1.φ v ∈ H.ρ.faceVerts (H.ρ.face d₀) := hne.2 v hv v' hv' hvv.symm
    have hok := hBok (blk a) (List.mem_map_of_mem ha)
    have hok' := hBok (blk a') (List.mem_map_of_mem ha')
    have hfD : a.1.φ v ∈ H.ρ.faceVerts (H.ρ.face D) := by rw [hD]; exact hf
    obtain ⟨i, hi, hxi⟩ := hok.2.2.2.2.2.2 _ hx hfD
    obtain ⟨i', hi', hxi'⟩ := hok'.2.2.2.2.2.2 _ hx' hfD
    have hend := hBend (blk a) (List.mem_map_of_mem ha)
    have hend' := hBend (blk a') (List.mem_map_of_mem ha')
    have hs : (blk a).s = offOf D a.1 := rfl
    have hp : (blk a).p = a.1.T.path.length := rfl
    have hs' : (blk a').s = offOf D a'.1 := rfl
    have hp' : (blk a').p = a'.1.T.path.length := rfl
    have hpos := H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hDn]; omega) (by rw [hDn]; omega) (hxi.symm.trans hxi')
    exact off_disj D hD a.1 a'.1 (hdisj a.1 hc a'.1 hc' hne.1) ((blk a).s + i) (by omega) (by omega) (by omega)
      (by omega)
  -- sort by position
  set S := B.mergeSort fun b b' => decide (b.s ≤ b'.s) with hS
  have hperm : S.Perm B := List.mergeSort_perm _ _
  have hSle : S.Pairwise fun b b' => decide (b.s ≤ b'.s) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) B
  have hSmem : ∀ b ∈ S, b ∈ B := fun b hb => hperm.mem_iff.1 hb
  have hSID : S.Pairwise ID := (hperm.pairwise_iff hIDs).2 hBID
  have hSWD : S.Pairwise WD := (hperm.pairwise_iff hWDs).2 hBWD
  have hSsort : S.Pairwise fun b b' => b.s + b.p ≤ b'.s := by
    refine (hSle.and hSID).imp_of_mem fun {b b'} hb hb' h => ?_
    obtain ⟨h1, h2⟩ := h
    simp only [decide_eq_true_eq] at h1
    have hp' := (hBok b' (hSmem b' hb')).1
    by_contra hlt
    exact h2 b'.s h1 (by omega) le_rfl (by omega)
  have hSB : BlocksFrom (H.ρ.faceLen (H.ρ.face D)) 0 S := by
    rw [hDn]
    exact blocksFrom_of_pairwise S hSsort (fun b hb => ⟨Nat.zero_le _, hBend b (hSmem b hb)⟩) (by omega)
  -- the length
  have hlenS : (S.map FaceBlock.p).sum = (B.map FaceBlock.p).sum := (hperm.map _).sum_eq
  have hlenW : (S.map fun b => b.W.length).sum = (B.map fun b => b.W.length).sum := (hperm.map _).sum_eq
  have hBW : (B.map fun b => b.W.length).sum = (B.map FaceBlock.p).sum + (Z.map fun a => a.2.1).sum := by
    rw [hB, List.map_map, List.map_map]
    have : (Z.map ((fun b : FaceBlock V => b.W.length) ∘ blk)) =
        Z.map fun a => (FaceBlock.p ∘ blk) a + a.2.1 := by
      apply List.map_congr_left
      intro a ha
      show ((ClusterType.toFin a.1.T a.2.2).map a.1.φ).length = a.1.T.path.length + a.2.1
      rw [List.length_map]
      exact (hZok a ha).2.2
    rw [this, List.sum_map_add]
  have hαn : n < HK.S4.alpha n := HK.S4.lt_alpha n
  have hU : HK.S4.alpha n ∈ HK.U7 := by
    rcases HK.S4.alpha_mem h9 h127 with h | h | h | h <;> rw [h] <;> decide
  refine Erdos64.Planar.HK.S3.HKData.blocks_false H D S (fun b hb => hBok b (hSmem b hb)) hSB hSWD
    (HK.S4.alpha n) ?_ hU
  rw [hlenS, hlenW, hBW, hsum, hDn]
  omega

/-! ### Items: singletons and overlapping pairs -/

/-- The members of an item: a singleton `a` or a pair `(a, b)`. -/
def itMem {C : Type*} : C ⊕ (C × C) → List C
  | Sum.inl a => [a]
  | Sum.inr p => [p.1, p.2]

theorem nodup_append_mem {α : Type*} {l1 l2 : List α} {a : α} (h : (l1 ++ l2).Nodup) (h1 : a ∈ l1)
    (h2 : a ∈ l2) : False :=
  (List.nodup_append.1 h).2.2 a h1 a h2 rfl

/-- **The item decomposition**: if every element overlaps at most one other (`huniq`), a finite set closed under
the overlap relation is the disjoint union of overlapping pairs and singletons, and the partners of a member lie in
its item. -/
theorem exists_items_aux {C : Type*} [DecidableEq C] (ov : C → C → Prop)
    (hsymm : ∀ a b, ov a b → ov b a) (hirr : ∀ a, ¬ ov a a)
    (huniq : ∀ a b b', ov a b → ov a b' → b = b') (m : ℕ) :
    ∀ P : Finset C, P.card = m → (∀ a ∈ P, ∀ b, ov a b → b ∈ P) →
      ∃ L : List (C ⊕ (C × C)), (L.flatMap itMem).Nodup ∧ (∀ a, a ∈ L.flatMap itMem ↔ a ∈ P) ∧
        (∀ x ∈ L, ∀ a ∈ itMem x, ∀ b, ov a b → b ∈ itMem x) ∧
        (∀ p : C × C, Sum.inr p ∈ L → ov p.1 p.2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P hm hcl
    rcases P.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · refine ⟨[], List.nodup_nil, fun x => ?_, fun x hx => absurd hx List.not_mem_nil,
        fun p hp => absurd hp List.not_mem_nil⟩
      rw [h0]
      simp
    · have hpos : 0 < P.card := Finset.card_pos.2 ⟨a, ha⟩
      by_cases hb : ∃ b, ov a b
      · obtain ⟨b, hab⟩ := hb
        have hbP : b ∈ P := hcl a ha b hab
        have hne : a ≠ b := by
          rintro rfl
          exact hirr _ hab
        have hba : ov b a := hsymm a b hab
        have hpa : ∀ y, ov a y → y = b := fun y hy => huniq a y b hy hab
        have hpb : ∀ y, ov b y → y = a := fun y hy => huniq b y a hy hba
        have hmem' : ∀ x, x ∈ (P.erase a).erase b ↔ x ≠ b ∧ x ≠ a ∧ x ∈ P := by
          intro x
          rw [Finset.mem_erase, Finset.mem_erase]
        have hcard : ((P.erase a).erase b).card < m := by
          have h1 : (P.erase a).card = P.card - 1 := Finset.card_erase_of_mem ha
          have h2 : ((P.erase a).erase b).card = (P.erase a).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hbP⟩)
          omega
        have hcl' : ∀ x ∈ (P.erase a).erase b, ∀ y, ov x y → y ∈ (P.erase a).erase b := by
          intro x hx y hxy
          rw [hmem'] at hx ⊢
          refine ⟨fun hyb => ?_, fun hya => ?_, hcl x hx.2.2 y hxy⟩
          · rw [hyb] at hxy
            exact hx.2.1 (hpb x (hsymm x b hxy))
          · rw [hya] at hxy
            exact hx.1 (hpa x (hsymm x a hxy))
        obtain ⟨L, hnd, hmem, hpart, hpair⟩ := ih _ hcard _ rfl hcl'
        refine ⟨Sum.inr (a, b) :: L, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_cons]
          show (a :: b :: L.flatMap itMem).Nodup
          refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, hnd⟩⟩
          · rcases List.mem_cons.1 h with h | h
            · exact hne h
            · exact ((hmem' a).1 ((hmem a).1 h)).2.1 rfl
          · exact ((hmem' b).1 ((hmem b).1 h)).1 rfl
        · intro x
          rw [List.flatMap_cons]
          show x ∈ a :: b :: L.flatMap itMem ↔ x ∈ P
          rw [List.mem_cons, List.mem_cons, hmem x, hmem' x]
          constructor
          · rintro (rfl | rfl | h)
            · exact ha
            · exact hbP
            · exact h.2.2
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · by_cases hxb : x = b
              · exact Or.inr (Or.inl hxb)
              · exact Or.inr (Or.inr ⟨hxb, hxa, hx⟩)
        · intro x hx c hc y hcy
          rcases List.mem_cons.1 hx with rfl | hx
          · have hc' : c = a ∨ c = b := by simpa [itMem] using hc
            show y ∈ [a, b]
            rcases hc' with hc' | hc'
            · rw [hc'] at hcy
              rw [hpa y hcy]
              simp
            · rw [hc'] at hcy
              rw [hpb y hcy]
              simp
          · exact hpart x hx c hc y hcy
        · intro p hp
          rcases List.mem_cons.1 hp with h | h
          · cases h
            exact hab
          · exact hpair p h
      · push_neg at hb
        have hcard : (P.erase a).card < m := by
          have h1 : (P.erase a).card = P.card - 1 := Finset.card_erase_of_mem ha
          omega
        have hcl' : ∀ x ∈ P.erase a, ∀ y, ov x y → y ∈ P.erase a := by
          intro x hx y hxy
          rw [Finset.mem_erase] at hx ⊢
          refine ⟨fun hya => ?_, hcl x hx.2 y hxy⟩
          rw [hya] at hxy
          exact hb x (hsymm x a hxy)
        obtain ⟨L, hnd, hmem, hpart, hpair⟩ := ih _ hcard _ rfl hcl'
        refine ⟨Sum.inl a :: L, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_cons]
          show (a :: L.flatMap itMem).Nodup
          refine List.nodup_cons.2 ⟨fun h => ?_, hnd⟩
          exact (Finset.mem_erase.1 ((hmem a).1 h)).1 rfl
        · intro x
          rw [List.flatMap_cons]
          show x ∈ a :: L.flatMap itMem ↔ x ∈ P
          rw [List.mem_cons, hmem x, Finset.mem_erase]
          constructor
          · rintro (rfl | h)
            · exact ha
            · exact h.2
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hxa, hx⟩
        · intro x hx c hc y hcy
          rcases List.mem_cons.1 hx with rfl | hx
          · have hc' : c = a := by simpa [itMem] using hc
            rw [hc'] at hcy
            exact absurd hcy (hb y)
          · exact hpart x hx c hc y hcy
        · intro p hp
          rcases List.mem_cons.1 hp with h | h
          · cases h
          · exact hpair p h

/-- Sums over the members of the items. -/
theorem sum_flatMap_le {C : Type*} (g : C → ℕ) (h : C ⊕ (C × C) → ℕ) :
    ∀ L : List (C ⊕ (C × C)), (∀ x ∈ L, ((itMem x).map g).sum ≤ h x) →
      ((L.flatMap itMem).map g).sum ≤ (L.map h).sum
  | [], _ => by simp
  | x :: L, hL => by
    have h1 := hL x List.mem_cons_self
    have h2 := sum_flatMap_le g h L (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

/-! ### Named inputs -/

/-- The survivor sorted pairs of S3R's open R3 leaves at 33..56 and 65..71: (2,5), (2,8), (5,5), (28,30). -/
def survS (k1 k2 : ℕ) : Bool :=
  (k1 == 2 && k2 == 5) || (k1 == 2 && k2 == 8) || (k1 == 5 && k2 == 5) || (k1 == 28 && k2 == 30)

/-- The survivor pairs, unsorted. -/
def survU (k k' : ℕ) : Bool := survS (min k k') (max k k')

/-- Two clusters of `Π_f` share a vertex off `f`. -/
abbrev OvOff {H : HK.HKData G} {f : H.ρ.Face} (c c' : Cluster H f) : Prop :=
  ∃ (v : Fin c.T.n) (v' : Fin c'.T.n), c.φ v = c'.φ v' ∧ c.φ v ∉ H.ρ.faceVerts f

theorem ovOff_symm {H : HK.HKData G} {f : H.ρ.Face} {c c' : Cluster H f} (h : OvOff c c') : OvOff c' c := by
  obtain ⟨v, v', heq, hnot⟩ := h
  exact ⟨v', v, heq.symm, by rw [← heq]; exact hnot⟩

/-- The overlap relation on a set `P` of members: distinct members of `P` with a common vertex off `f`. -/
abbrev ovIn {H : HK.HKData G} {f : H.ρ.Face} (P : Finset (Cluster H f)) (a b : Cluster H f) : Prop :=
  a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ OvOff a b

/-- **Named input: the R3 pairs of the 402 sorted `=P` pairs that are not survivor pairs, at one size.** -/
def R3PairsNSAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → survS k1 k2 = false → R3PairAt H n k1 k2

/-- **Named input: the class route table of one survivor pair at one size.** In every P-disjoint placement of two
clusters of `Π_f` (the placement of `R3PairAt`), every `t ≤ keyMW k1 + keyMW k2` is `ω1 + ω2` with routes `Q1` of `c1`
and `Q2` of `c2` (valid, of lengths `|P| + ω`, when `ω > 0`), whose vertices are disjoint off `f` when both values
are positive. -/
def ClsRouteAt (H : HK.HKData G) (n k1 k2 : ℕ) : Prop :=
  ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = Tree.tdxT1 k1 o →
    c2.T = Tree.tdxT2 k2 o → H.ρ.faceLen f = n → Tree.tdxM k1 ≤ a → a + Tree.tdxM k2 ≤ n →
    c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
    ∀ t ≤ keyMW k1 + keyMW k2, ∃ (ω1 ω2 : ℕ) (Q1 Q2 : List ℕ), ω1 + ω2 = t ∧
      (0 < ω1 → c1.T.routeOK (ClusterType.toFin c1.T Q1) = true ∧
        (ClusterType.toFin c1.T Q1).length = c1.T.path.length + ω1) ∧
      (0 < ω2 → c2.T.routeOK (ClusterType.toFin c2.T Q2) = true ∧
        (ClusterType.toFin c2.T Q2).length = c2.T.path.length + ω2) ∧
      (0 < ω1 → 0 < ω2 → ∀ v ∈ ClusterType.toFin c1.T Q1, ∀ w ∈ ClusterType.toFin c2.T Q2,
        c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f)

/-- **Named input: the class route tables of the four survivor pairs at one size.** -/
def ClsRoutesAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ClsRouteAt H n 2 5 ∧ ClsRouteAt H n 2 8 ∧ ClsRouteAt H n 5 5 ∧ ClsRouteAt H n 28 30

/-- **Named input: the triple exclusion at one size** (S3R section 14, COMPUTED there: no triple). No member `c` of
`Π_f` shares a vertex off `f` with two other members `c1`, `c2` (pairwise distinct and path-disjoint) when
`(key c, key c1)` and `(key c, key c2)` are survivor pairs. -/
def TripleExclAt (H : HK.HKData G) (n : ℕ) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = n → ∀ c c1 c2 : Cluster H (H.ρ.face d₀),
    c ∈ PiF H (H.ρ.face d₀) → c1 ∈ PiF H (H.ρ.face d₀) → c2 ∈ PiF H (H.ρ.face d₀) →
    c ≠ c1 → c ≠ c2 → c1 ≠ c2 →
    (∀ x ∈ c.pathVerts, x ∉ c1.pathVerts) → (∀ x ∈ c.pathVerts, x ∉ c2.pathVerts) →
    (∀ x ∈ c1.pathVerts, x ∉ c2.pathVerts) →
    survU (keyOf c) (keyOf c1) = true → survU (keyOf c) (keyOf c2) = true → OvOff c c1 → OvOff c c2 → False

theorem clsRoute_of (H : HK.HKData G) (n : ℕ) (h : ClsRoutesAt H n) (k1 k2 : ℕ) (hs : survS k1 k2 = true) :
    ClsRouteAt H n k1 k2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hk : (k1 = 2 ∧ k2 = 5) ∨ (k1 = 2 ∧ k2 = 8) ∨ (k1 = 5 ∧ k2 = 5) ∨ (k1 = 28 ∧ k2 = 30) := by
    unfold survS at hs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    tauto
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem keyMW_of_not_P : ∀ k < 37, keyIsP k = false → keyMW k = 0 := by
  decide +kernel

theorem surv_pos : ∀ k < 37, ∀ k' < 37, survU k k' = true → 1 ≤ keyMW k + keyMW k' := by
  decide +kernel

/-! ### Placements -/

/-- The placement of two path-disjoint clusters of `Π_f` in the form of `R3PairAt` (as in
`routeCompatAt_of_pairs`). -/
theorem exists_place {H : HK.HKData G} {d₀ : G.Dart} {n : ℕ} (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (c c' : Cluster H (H.ρ.face d₀)) (hd : ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hd' : ∀ x ∈ c'.pathVerts, x ∉ c.pathVerts) :
    ∃ o a : ℕ, o < 4 ∧ c.T = Tree.tdxT1 (keyOf c) o ∧ c'.T = Tree.tdxT2 (keyOf c') o ∧
      Tree.tdxM (keyOf c) ≤ a ∧ a + Tree.tdxM (keyOf c') ≤ n ∧ c'.d₀ = H.ρ.fdart c.d₀ a := by
  obtain ⟨hoff, hfd⟩ := offOf_spec c.d₀ c.face_d₀ c'
  refine ⟨Tree.tdxOrient (mirOf c) (mirOf c'), offOf c.d₀ c', Tree.tdxOrient_lt _ _, ?_, ?_, ?_, ?_, hfd.symm⟩
  · rw [Tree.tdxT1_orient]
    exact mirOf_spec c
  · rw [Tree.tdxT2_orient]
    exact mirOf_spec c'
  · rw [← pathLen_keyOf c]
    by_contra hlt
    push_neg at hlt
    have h2' := mrow_two_le_path c'
    exact off_disj c.d₀ c.face_d₀ c c' hd (offOf c.d₀ c') (by rw [offOf_self]; omega)
      (by rw [offOf_self]; omega) le_rfl (by omega)
  · rw [← pathLen_keyOf c', ← hn]
    exact off_add_le c c' (fun _ => hd')

/-- **An overlap of two `=P` members is a survivor pair** (R3 for the other pairs). -/
theorem surv_of_ov (H : HK.HKData G) (n : ℕ) (hR3 : R3PairsNSAt H n) {d₀ : G.Dart}
    (hn : H.ρ.faceLen (H.ρ.face d₀) = n) (c c' : Cluster H (H.ρ.face d₀))
    (hc : c ∈ PiF H (H.ρ.face d₀)) (hc' : c' ∈ PiF H (H.ρ.face d₀))
    (hd : ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) (hd' : ∀ x ∈ c'.pathVerts, x ∉ c.pathVerts)
    (hPc : keyIsP (keyOf c) = true) (hPc' : keyIsP (keyOf c') = true) (hov : OvOff c c') :
    survU (keyOf c) (keyOf c') = true := by
  by_contra hs
  rw [Bool.not_eq_true] at hs
  obtain ⟨v, v', heq, hnot⟩ := hov
  rcases le_total (keyOf c) (keyOf c') with hle | hle
  · have hsS : survS (keyOf c) (keyOf c') = false := by
      unfold survU at hs
      rwa [min_eq_left hle, max_eq_right hle] at hs
    obtain ⟨o, a, ho, hT1, hT2, ha1, ha2, hfd⟩ := exists_place hn c c' hd hd'
    exact hnot (hR3 _ _ hPc hPc' hle hsS _ c c' o a ho hT1 hT2 hn ha1 ha2 hfd hc hc' v v' heq)
  · have hsS : survS (keyOf c') (keyOf c) = false := by
      unfold survU at hs
      rwa [min_eq_right hle, max_eq_left hle] at hs
    obtain ⟨o, a, ho, hT1, hT2, ha1, ha2, hfd⟩ := exists_place hn c' c hd' hd
    have h := hR3 _ _ hPc' hPc hle hsS _ c' c o a ho hT1 hT2 hn ha1 ha2 hfd hc' hc v' v heq.symm
    rw [← heq] at h
    exact hnot h

/-! ### The routes of the items -/

/-- The index of an item: the text shape of a singleton, the interval `[0, keyMW + keyMW]` of a pair. -/
noncomputable def itIdx {H : HK.HKData G} {f : H.ρ.Face} : Cluster H f ⊕ (Cluster H f × Cluster H f) → Fin 30 ⊕ ℕ
  | Sum.inl c => Sum.inl (HK.S4.fIdx (keyOf c))
  | Sum.inr p => Sum.inr (keyMW (keyOf p.1) + keyMW (keyOf p.2) - 1)

/-- The entries of a pair item from the values and routes of `ClsRouteAt`. -/
theorem pair_entries {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (hne : c1 ≠ c2)
    (ω1 ω2 : ℕ) (Q1 Q2 : List ℕ)
    (h1 : 0 < ω1 → c1.T.routeOK (ClusterType.toFin c1.T Q1) = true ∧
      (ClusterType.toFin c1.T Q1).length = c1.T.path.length + ω1)
    (h2 : 0 < ω2 → c2.T.routeOK (ClusterType.toFin c2.T Q2) = true ∧
      (ClusterType.toFin c2.T Q2).length = c2.T.path.length + ω2)
    (hd : 0 < ω1 → 0 < ω2 → ∀ v ∈ ClusterType.toFin c1.T Q1, ∀ w ∈ ClusterType.toFin c2.T Q2,
      c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f) :
    ∃ E : List (Cluster H f × ℕ × List ℕ), (∀ e ∈ E, e.1 = c1 ∨ e.1 = c2) ∧ (∀ e ∈ E, EntOK e) ∧
      (E.map fun e => e.2.1).sum = ω1 + ω2 ∧ E.Pairwise EntRel := by
  by_cases p1 : 0 < ω1 <;> by_cases p2 : 0 < ω2
  · refine ⟨[(c1, ω1, Q1), (c2, ω2, Q2)], ?_, ?_, ?_, List.pairwise_pair.2 ⟨hne, hd p1 p2⟩⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨p1, h1 p1⟩
      · exact ⟨p2, h2 p2⟩
    · show ω1 + (ω2 + 0) = ω1 + ω2
      omega
  · refine ⟨[(c1, ω1, Q1)], ?_, ?_, ?_, List.pairwise_singleton _ _⟩
    · intro e he
      rw [List.mem_singleton] at he
      rw [he]
      exact Or.inl rfl
    · intro e he
      rw [List.mem_singleton] at he
      rw [he]
      exact ⟨p1, h1 p1⟩
    · show ω1 + 0 = ω1 + ω2
      omega
  · refine ⟨[(c2, ω2, Q2)], ?_, ?_, ?_, List.pairwise_singleton _ _⟩
    · intro e he
      rw [List.mem_singleton] at he
      rw [he]
      exact Or.inr rfl
    · intro e he
      rw [List.mem_singleton] at he
      rw [he]
      exact ⟨p2, h2 p2⟩
    · show ω2 + 0 = ω1 + ω2
      omega
  · refine ⟨[], fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil, ?_,
      List.Pairwise.nil⟩
    show 0 = ω1 + ω2
    omega

/-- **The entries of one item with value `ω`**: `tabRoute` for a singleton, `ClsRouteAt` for a pair. -/
theorem item_entries (H : HK.HKData G) (n : ℕ) {d₀ : G.Dart} (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (hCls : ClsRoutesAt H n) (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (x : Cluster H (H.ρ.face d₀) ⊕ (Cluster H (H.ρ.face d₀) × Cluster H (H.ρ.face d₀)))
    (hxR : ∀ c ∈ itMem x, c ∈ R ∧ keyIsP (keyOf c) = true)
    (hxpair : ∀ p, x = Sum.inr p → p.1 ≠ p.2 ∧ survU (keyOf p.1) (keyOf p.2) = true)
    (ω : ℕ) (hω : ω ∈ itSet (itIdx x)) :
    ∃ E : List (Cluster H (H.ρ.face d₀) × ℕ × List ℕ), (∀ e ∈ E, e.1 ∈ itMem x) ∧ (∀ e ∈ E, EntOK e) ∧
      (E.map fun e => e.2.1).sum = ω ∧ E.Pairwise EntRel := by
  rcases x with c | ⟨a, b⟩
  · have hcP := (hxR c (List.mem_singleton.2 rfl)).2
    by_cases h0 : 0 < ω
    · have hω' : ω ∈ HK.S4.extSet (HK.S4.fIdx (keyOf c)) := hω
      refine ⟨[(c, ω, tabRoute c ω)], ?_, ?_, ?_, List.pairwise_singleton _ _⟩
      · intro e he
        rw [List.mem_singleton] at he
        rw [he]
        exact List.mem_singleton.2 rfl
      · intro e he
        rw [List.mem_singleton] at he
        rw [he]
        exact ⟨h0, tabRoute_spec c ω hcP hω' h0⟩
      · show ω + 0 = ω
        omega
    · refine ⟨[], fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil, ?_,
        List.Pairwise.nil⟩
      show 0 = ω
      omega
  · obtain ⟨hne, hsu⟩ := hxpair (a, b) rfl
    have haR := hxR a (by simp [itMem])
    have hbR := hxR b (by simp [itMem])
    have hpos : 1 ≤ keyMW (keyOf a) + keyMW (keyOf b) := by
      obtain ⟨-, h36, -⟩ := keyOf_spec a
      obtain ⟨-, h36', -⟩ := keyOf_spec b
      exact surv_pos (keyOf a) (by omega) (keyOf b) (by omega) hsu
    have hωle : ω ≤ keyMW (keyOf a) + keyMW (keyOf b) := by
      have h : ω ∈ Set.Icc 0 (keyMW (keyOf a) + keyMW (keyOf b) - 1 + 1) := hω
      have h' := (Set.mem_Icc.1 h).2
      omega
    rcases le_total (keyOf a) (keyOf b) with hle | hle
    · have hsS : survS (keyOf a) (keyOf b) = true := by
        unfold survU at hsu
        rwa [min_eq_left hle, max_eq_right hle] at hsu
      obtain ⟨o, off, ho, hT1, hT2, ha1, ha2, hfd⟩ :=
        exists_place hn a b (hdisj a haR.1 b hbR.1 hne) (hdisj b hbR.1 a haR.1 (Ne.symm hne))
      obtain ⟨ω1, ω2, Q1, Q2, hs, h1, h2, hd⟩ := clsRoute_of H n hCls _ _ hsS _ a b o off ho hT1 hT2 hn ha1 ha2
        hfd (hR a haR.1) (hR b hbR.1) ω hωle
      obtain ⟨E, hE1, hE2, hE3, hE4⟩ := pair_entries a b hne ω1 ω2 Q1 Q2 h1 h2 hd
      refine ⟨E, fun e he => ?_, hE2, hE3.trans hs, hE4⟩
      rcases hE1 e he with h | h <;> rw [h] <;> simp [itMem]
    · have hsS : survS (keyOf b) (keyOf a) = true := by
        unfold survU at hsu
        rwa [min_eq_right hle, max_eq_left hle] at hsu
      obtain ⟨o, off, ho, hT1, hT2, ha1, ha2, hfd⟩ :=
        exists_place hn b a (hdisj b hbR.1 a haR.1 (Ne.symm hne)) (hdisj a haR.1 b hbR.1 hne)
      obtain ⟨ω1, ω2, Q1, Q2, hs, h1, h2, hd⟩ := clsRoute_of H n hCls _ _ hsS _ b a o off ho hT1 hT2 hn ha1 ha2
        hfd (hR b hbR.1) (hR a haR.1) ω (by rw [Nat.add_comm]; exact hωle)
      obtain ⟨E, hE1, hE2, hE3, hE4⟩ := pair_entries b a (Ne.symm hne) ω1 ω2 Q1 Q2 h1 h2 hd
      refine ⟨E, fun e he => ?_, hE2, hE3.trans hs, hE4⟩
      rcases hE1 e he with h | h <;> rw [h] <;> simp [itMem]

/-- **The entries of all items**: routes of members of distinct items are disjoint off `f` (no overlap across
items), inside an item by `item_entries`. -/
theorem exists_Z (H : HK.HKData G) (n : ℕ) {d₀ : G.Dart} (hn : H.ρ.faceLen (H.ρ.face d₀) = n)
    (hCls : ClsRoutesAt H n) (R : Finset (Cluster H (H.ρ.face d₀))) (hR : ∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :
    ∀ (L : List (Cluster H (H.ρ.face d₀) ⊕ (Cluster H (H.ρ.face d₀) × Cluster H (H.ρ.face d₀))))
      (w : List ℕ), List.Forall₂ (fun x ω => ω ∈ itSet (itIdx x)) L w → (L.flatMap itMem).Nodup →
      (∀ x ∈ L, ∀ c ∈ itMem x, c ∈ R ∧ keyIsP (keyOf c) = true) →
      (∀ x ∈ L, ∀ p, x = Sum.inr p → p.1 ≠ p.2 ∧ survU (keyOf p.1) (keyOf p.2) = true) →
      (∀ x ∈ L, ∀ c ∈ itMem x, ∀ c' ∈ R, c ≠ c' → keyIsP (keyOf c') = true → OvOff c c' → c' ∈ itMem x) →
      ∃ Z : List (Cluster H (H.ρ.face d₀) × ℕ × List ℕ), (∀ e ∈ Z, e.1 ∈ L.flatMap itMem) ∧
        (∀ e ∈ Z, EntOK e) ∧ (Z.map fun e => e.2.1).sum = w.sum ∧ Z.Pairwise EntRel := by
  intro L w hw
  induction hw with
  | nil =>
    intro _ _ _ _
    exact ⟨[], fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil, rfl,
      List.Pairwise.nil⟩
  | @cons x ω L' w' hxω hrest ih =>
    intro hnd hLR hpair hpart
    rw [List.flatMap_cons] at hnd
    have hnd' : (L'.flatMap itMem).Nodup := List.Nodup.sublist (List.sublist_append_right _ _) hnd
    obtain ⟨Z', hZ1, hZ2, hZ3, hZ4⟩ := ih hnd' (fun y hy => hLR y (List.mem_cons_of_mem _ hy))
      (fun y hy => hpair y (List.mem_cons_of_mem _ hy)) (fun y hy => hpart y (List.mem_cons_of_mem _ hy))
    obtain ⟨E, hE1, hE2, hE3, hE4⟩ := item_entries H n hn hCls R hR hdisj x (hLR x List.mem_cons_self)
      (hpair x List.mem_cons_self) ω hxω
    refine ⟨E ++ Z', ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [List.flatMap_cons]
      rcases List.mem_append.1 he with he | he
      · exact List.mem_append_left _ (hE1 e he)
      · exact List.mem_append_right _ (hZ1 e he)
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hE2 e he
      · exact hZ2 e he
    · rw [List.map_append, List.sum_append, hE3, hZ3, List.sum_cons]
    · refine List.pairwise_append.2 ⟨hE4, hZ4, fun e he e' he' => ⟨fun h => ?_, ?_⟩⟩
      · exact nodup_append_mem hnd (hE1 e he) (by rw [h]; exact hZ1 e' he')
      · intro v hv v' hv' heq
        by_contra hnot
        obtain ⟨y, hy, hc'y⟩ := List.mem_flatMap.1 (hZ1 e' he')
        have hc' := hLR y (List.mem_cons_of_mem _ hy) e'.1 hc'y
        have hne : e.1 ≠ e'.1 := fun h => nodup_append_mem hnd (hE1 e he) (by rw [h]; exact hZ1 e' he')
        have hin := hpart x List.mem_cons_self e.1 (hE1 e he) e'.1 hc'.1 hne hc'.2 ⟨v, v', heq, hnot⟩
        exact nodup_append_mem hnd hin (hZ1 e' he')

/-! ### Form B -/

/-- **Form B of the M-row** (`9 ≤ n ≤ 127`): the R3 pairs of the non-survivor pairs, the class route tables of the
four survivor pairs and the triple exclusion give `MRowAtW H n`. -/
theorem mrowAtW_formB (H : HK.HKData G) (n : ℕ) (h9 : 9 ≤ n) (h127 : n ≤ 127) (hR3 : R3PairsNSAt H n)
    (hCls : ClsRoutesAt H n) (hTri : TripleExclAt H n) : MRowAtW H n := by
  intro d₀ hn R hR hdisj h2
  set P := R.filter fun c => keyIsP (keyOf c) = true with hP
  have hcardP : ∑ c ∈ R, pForm (keyOf c) = ((P.card : ℕ) : ℤ) := by
    rw [hP, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold pForm
    split_ifs <;> simp_all
  have h2P : 2 ≤ P.card := by
    have : (2 : ℤ) ≤ ((P.card : ℕ) : ℤ) := hcardP ▸ h2
    exact_mod_cast this
  have hsumP : ∑ c ∈ R, keyMW (keyOf c) = ∑ c ∈ P, keyMW (keyOf c) := by
    rw [hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rfl
    · obtain ⟨h1, h36, -⟩ := keyOf_spec c
      exact keyMW_of_not_P (keyOf c) (by omega) (by simpa using h)
  by_contra hcon
  push_neg at hcon
  have hS : HK.S4.alpha n - n ≤ ∑ c ∈ P, keyMW (keyOf c) := by
    by_contra hlt
    push_neg at hlt
    have hαn : n < HK.S4.alpha n := HK.S4.lt_alpha n
    have h1 : ∑ c ∈ R, keyMW (keyOf c) + n + 1 ≤ HK.S4.alpha n := by rw [hsumP]; omega
    have h1' : ((∑ c ∈ R, keyMW (keyOf c) : ℕ) : ℚ) + n + 1 ≤ (HK.S4.alpha n : ℚ) := by exact_mod_cast h1
    push_cast at h1'
    linarith
  have hPR : ∀ c ∈ P, c ∈ R ∧ keyIsP (keyOf c) = true := fun c hc => Finset.mem_filter.1 hc
  -- the overlap relation on `P`
  have hsymm : ∀ a b, ovIn P a b → ovIn P b a := fun a b h =>
    ⟨h.2.1, h.1, Ne.symm h.2.2.1, ovOff_symm h.2.2.2⟩
  have hirr : ∀ a, ¬ ovIn P a a := fun a h => h.2.2.1 rfl
  have hsurv : ∀ a b, ovIn P a b → survU (keyOf a) (keyOf b) = true := fun a b h =>
    surv_of_ov H n hR3 hn a b (hR a (hPR a h.1).1) (hR b (hPR b h.2.1).1)
      (hdisj a (hPR a h.1).1 b (hPR b h.2.1).1 h.2.2.1)
      (hdisj b (hPR b h.2.1).1 a (hPR a h.1).1 (Ne.symm h.2.2.1)) (hPR a h.1).2 (hPR b h.2.1).2 h.2.2.2
  have huniq : ∀ a b b', ovIn P a b → ovIn P a b' → b = b' := by
    intro a b b' h h'
    by_contra hbb
    have haR := (hPR a h.1).1
    have hbR := (hPR b h.2.1).1
    have hb'R := (hPR b' h'.2.1).1
    exact hTri d₀ hn a b b' (hR a haR) (hR b hbR) (hR b' hb'R) h.2.2.1 h'.2.2.1 hbb
      (hdisj a haR b hbR h.2.2.1) (hdisj a haR b' hb'R h'.2.2.1) (hdisj b hbR b' hb'R hbb)
      (hsurv a b h) (hsurv a b' h') h.2.2.2 h'.2.2.2
  classical
  obtain ⟨L, hLnd, hLmem, hLpart, hLpair⟩ :=
    exists_items_aux (ovIn P) hsymm hirr huniq P.card P rfl (fun a _ b h => h.2.1)
  have hLP : ∀ x ∈ L, ∀ c ∈ itMem x, c ∈ R ∧ keyIsP (keyOf c) = true := fun x hx c hc =>
    hPR c ((hLmem c).1 (List.mem_flatMap.2 ⟨x, hx, hc⟩))
  -- the tops of the items
  have htop : ∀ x ∈ L, ((itMem x).map fun c => keyMW (keyOf c)).sum ≤ itM (itIdx x) := by
    intro x hx
    rcases x with c | ⟨a, b⟩
    · have hcP := (hLP _ hx c (List.mem_singleton.2 rfl)).2
      obtain ⟨h1, h36, -⟩ := keyOf_spec c
      show keyMW (keyOf c) + 0 ≤ HK.S4.extM (HK.S4.fIdx (keyOf c))
      rw [← mrow_keyM_fIdx (keyOf c) (by omega) hcP]
      have := keyMW_le (keyOf c)
      omega
    · show keyMW (keyOf a) + (keyMW (keyOf b) + 0) ≤ keyMW (keyOf a) + keyMW (keyOf b) - 1 + 1
      omega
  have hLsum : ∑ c ∈ P, keyMW (keyOf c) ≤ ((L.map itIdx).map itM).sum := by
    have e1 : ∑ c ∈ P, keyMW (keyOf c) = ((L.flatMap itMem).map fun c => keyMW (keyOf c)).sum := by
      have hP' : P = (L.flatMap itMem).toFinset := by
        ext c
        rw [List.mem_toFinset, hLmem c]
      rw [hP', List.sum_toFinset _ hLnd]
    rw [e1, List.map_map]
    exact sum_flatMap_le _ _ L htop
  -- one item at least two, or one pair item
  have hlen : 2 ≤ (L.map itIdx).length ∨ ∃ m, L.map itIdx = [Sum.inr m] := by
    rcases L with _ | ⟨x, _ | ⟨y, L'⟩⟩
    · exfalso
      have hP0 : P = ∅ := by
        ext c
        rw [← hLmem c]
        simp
      rw [hP0] at h2P
      simp at h2P
    · rcases x with c | ⟨a, b⟩
      · exfalso
        have hsub : P ⊆ {c} := by
          intro d hd
          have h := (hLmem d).2 hd
          simp [itMem] at h
          simp [h]
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      · exact Or.inr ⟨keyMW (keyOf a) + keyMW (keyOf b) - 1, rfl⟩
    · left
      rw [List.length_map]
      show 2 ≤ L'.length + 1 + 1
      omega
  obtain ⟨w, hw, hwsum⟩ := exists_values_items (L.map itIdx) hlen (n := n) (hS.trans hLsum)
  have hw' := List.forall₂_map_left_iff.1 hw
  obtain ⟨Z, hZmem, hZok, hZsum, hZpw⟩ := exists_Z H n hn hCls R hR hdisj L w hw' hLnd hLP
    (fun x hx p hxp => by
      subst hxp
      have h := hLpair p hx
      exact ⟨h.2.2.1, hsurv _ _ h⟩)
    (fun x hx c hc c' hc' hne hP' hov =>
      hLpart x hx c hc c' ⟨(hLmem c).1 (List.mem_flatMap.2 ⟨x, hx, hc⟩), Finset.mem_filter.2 ⟨hc', hP'⟩, hne,
        hov⟩)
  obtain ⟨c₀, hc₀⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
  exact compose_routes_false H d₀ n hn h9 h127 R hdisj c₀ (hPR c₀ hc₀).1 Z
    (fun e he => (hPR e.1 ((hLmem e.1).1 (hZmem e he))).1) hZok hZpw (hZsum.trans hwsum)

/-- **`MRowAtW` at 33..56 and 65..71 from the Form B inputs.** -/
theorem mrowAtW_formB_mid (H : HK.HKData G)
    (hNS : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → R3PairsNSAt H n)
    (hCls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → ClsRoutesAt H n)
    (hTri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → TripleExclAt H n) :
    ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → MRowAtW H n :=
  fun n hn => mrowAtW_formB H n (by omega) (by omega) (hNS n hn) (hCls n hn) (hTri n hn)

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.exists_values_items
#print axioms Erdos64.Planar.Top.BR10.compose_routes_false
#print axioms Erdos64.Planar.Top.BR10.exists_items_aux
#print axioms Erdos64.Planar.Top.BR10.item_entries
#print axioms Erdos64.Planar.Top.BR10.exists_Z
#print axioms Erdos64.Planar.Top.BR10.mrowAtW_formB
#print axioms Erdos64.Planar.Top.BR10.mrowAtW_formB_mid
