/-
Erdős Problem 64 for cubic planar graphs: the path cut of a cycle (for the run blocks of the FAM kill; agent T54M,
2026-12-10; second version: T54M22Cut failed in round ek).
-/
module

public import Erdos64.Planar.Top.T54M20Runc

/-!
# Cutting a path out of a cycle

* `cyc_nbr2`: an entry of a cycle list has at most two neighbours on the cycle.
* `exists_path_cut`: a cycle that holds the edges of a path `x 0, …, x b` (`b ≥ 1`, injective, at least two more
  entries) gives the complementary path from `x 0` to `x b`: no interior vertex of the path, `b - 1` entries fewer,
  and its edges are cycle edges that are not edges of the path.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

theorem cyc_split {α : Type*} {r : α → α → Prop} (hs : Std.Symm r) {l : List α} {v a : α}
    (hl : Erdos64.IsCyc r l) (ha : s(v, a) ∈ CycleList.cycEdges l) :
    ∃ rest' z, Erdos64.IsCyc r (v :: a :: (rest' ++ [z])) ∧ (v :: a :: (rest' ++ [z])).Perm l ∧
      (∀ e, e ∈ CycleList.cycEdges l ↔
        e = s(v, a) ∨ e ∈ CycleList.pathEdges (a :: (rest' ++ [z])) ∨ e = s(z, v)) := by
  obtain ⟨rest, hc, hperm, hE⟩ := CycleList.exists_isCyc_front hs hl ha
  rcases List.eq_nil_or_concat rest with hnil | ⟨rest', z, hrz⟩
  · subst hnil
    have := hc.1
    simp at this
  rw [List.concat_eq_append] at hrz
  subst hrz
  refine ⟨rest', z, hc, hperm, fun e => ?_⟩
  have hsplit : CycleList.pathEdges (a :: (rest' ++ [z] ++ [v])) =
      CycleList.pathEdges (a :: (rest' ++ [z])) ++ [s(z, v)] := by
    have h := CycleList.pathEdges_append_pair (a :: rest') z v
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using h
  rw [← hE.mem_iff, CycleList.cycEdges_cons_cons, hsplit, List.mem_cons, List.mem_append, List.mem_singleton]

/-- **An entry of a cycle has at most two neighbours on it.** -/
theorem cyc_nbr2 {α : Type*} {r : α → α → Prop} (hs : Std.Symm r) {l : List α} (hl : Erdos64.IsCyc r l)
    {v a b c : α} (ha : s(v, a) ∈ CycleList.cycEdges l) (hb : s(v, b) ∈ CycleList.cycEdges l)
    (hc : s(v, c) ∈ CycleList.cycEdges l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨rest', z, hcy, -, hE⟩ := cyc_split hs hl ha
  have hnd := hcy.2.1
  have hvn : v ∉ a :: (rest' ++ [z]) := (List.nodup_cons.1 hnd).1
  have hva : v ≠ a := fun h => hvn (by rw [h]; exact List.mem_cons_self)
  have key : ∀ y, s(v, y) ∈ CycleList.cycEdges l → y = a ∨ y = z := by
    intro y hy
    rcases (hE _).1 hy with h | h | h
    · rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Or.inl h2
      · exact absurd h1 hva
    · exact absurd (CycleList.mem_of_mem_pathEdges _ h).1 hvn
    · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd (by rw [h1]; simp) hvn
      · exact Or.inr h2
  rcases key b hb with h | h
  · exact hab h.symm
  rcases key c hc with h' | h'
  · exact hac h'.symm
  · exact hbc (h.trans h'.symm)

/-- **The path cut.** -/
theorem exists_path_cut {α : Type*} {r : α → α → Prop} (hs : Std.Symm r) {l : List α} (hl : Erdos64.IsCyc r l)
    (x : ℕ → α) : ∀ b, 1 ≤ b → b + 1 < l.length → (∀ i ≤ b, ∀ j ≤ b, x i = x j → i = j) →
      (∀ j < b, s(x j, x (j + 1)) ∈ CycleList.cycEdges l) →
      ∃ W : List α, Erdos64.IsPath r W ∧ W.Nodup ∧ W.head? = some (x 0) ∧ W.getLast? = some (x b) ∧
        W.length + b = l.length + 1 ∧ (∀ y ∈ W, y ∈ l) ∧ (∀ y ∈ W, ∀ j, 0 < j → j < b → y ≠ x j) ∧
        (∀ e ∈ CycleList.pathEdges W, e ∈ CycleList.cycEdges l ∧ ∀ j < b, e ≠ s(x j, x (j + 1)))
  | 0, h1, _, _, _ => absurd h1 (by norm_num)
  | 1, _, hlen, hinj, hed => by
    have he : s(x 1, x 0) ∈ CycleList.cycEdges l := by
      rw [Sym2.eq_swap]
      exact hed 0 (by norm_num)
    obtain ⟨rest', z, hcy, hperm, hE⟩ := cyc_split hs hl he
    refine ⟨x 0 :: (rest' ++ [z]) ++ [x 1], ?_, ?_, by simp, List.getLast?_concat, ?_, ?_, ?_, ?_⟩
    · rw [CycleList.isPath_append_singleton]
      refine ⟨CycleList.isPath_of_cons hcy.2.2.1, fun w hw => ?_⟩
      have hz : (x 0 :: (rest' ++ [z])).getLast? = some z := by
        rw [← List.cons_append]
        exact List.getLast?_concat
      rw [hz] at hw
      obtain rfl := Option.some.inj hw
      exact hcy.2.2.2 _ _ rfl (by rw [← List.cons_append, ← List.cons_append]; exact List.getLast?_concat)
    · have hnd := hcy.2.1
      rw [List.nodup_append]
      refine ⟨(List.nodup_cons.1 hnd).2, List.nodup_singleton _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      rw [hb]
      intro h
      exact (List.nodup_cons.1 hnd).1 (by rw [← h]; exact ha)
    · have := hperm.length_eq
      simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at this ⊢
      omega
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hperm.mem_iff.1 (List.mem_cons_of_mem _ h)
      · rw [List.mem_singleton] at h
        rw [h]
        exact hperm.mem_iff.1 List.mem_cons_self
    · intro y _ j hj0 hj1
      omega
    · intro e he'
      have hsplit : CycleList.pathEdges (x 0 :: (rest' ++ [z]) ++ [x 1]) =
          CycleList.pathEdges (x 0 :: (rest' ++ [z])) ++ [s(z, x 1)] := by
        have h := CycleList.pathEdges_append_pair (x 0 :: rest') z (x 1)
        simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using h
      have hcy' : (CycleList.cycEdges (x 1 :: x 0 :: (rest' ++ [z]))).Nodup :=
        CycleList.nodup_cycEdges hcy.2.1 hcy.1
      rw [CycleList.cycEdges_cons_cons] at hcy'
      have hsp2 : CycleList.pathEdges (x 0 :: (rest' ++ [z] ++ [x 1])) =
          CycleList.pathEdges (x 0 :: (rest' ++ [z])) ++ [s(z, x 1)] := by
        have h := CycleList.pathEdges_append_pair (x 0 :: rest') z (x 1)
        simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using h
      rw [hsp2] at hcy'
      rw [hsplit] at he'
      have hin : e ∈ CycleList.cycEdges l := by
        rw [hE]
        rcases List.mem_append.1 he' with h | h
        · exact Or.inr (Or.inl h)
        · rw [List.mem_singleton] at h
          exact Or.inr (Or.inr (by rw [h, Sym2.eq_swap]))
      refine ⟨hin, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      intro h
      have hn := (List.nodup_cons.1 hcy').1
      apply hn
      rw [show s(x 1, x 0) = e by rw [h, Sym2.eq_swap]]
      exact he'
  | b + 2, _, hlen, hinj, hed => by
    obtain ⟨W, hW, hnd, hh, hlast, hlen', hmem, hint, hedge⟩ :=
      exists_path_cut hs hl x (b + 1) (by omega) (by omega) (fun i hi j hj h => hinj i (by omega) j (by omega) h)
        (fun j hj => hed j (by omega))
    have hWne : W ≠ [] := fun h => by rw [h] at hh; simp at hh
    obtain ⟨W', w, rfl⟩ : ∃ W' w, W = W' ++ [w] := ⟨W.dropLast, W.getLast hWne, (List.dropLast_append_getLast hWne).symm⟩
    have hw : w = x (b + 1) := by
      have : (W' ++ [w]).getLast? = some w := List.getLast?_concat
      rw [this] at hlast
      exact Option.some.inj hlast
    subst hw
    have hW'ne : W' ≠ [] := fun h => by
      rw [h] at hlen'
      simp at hlen'
      omega
    obtain ⟨W'', z, rfl⟩ : ∃ W'' z, W' = W'' ++ [z] :=
      ⟨W'.dropLast, W'.getLast hW'ne, (List.dropLast_append_getLast hW'ne).symm⟩
    have hlastE : CycleList.pathEdges (W'' ++ [z] ++ [x (b + 1)]) =
        CycleList.pathEdges (W'' ++ [z]) ++ [s(z, x (b + 1))] := by
      have h := CycleList.pathEdges_append_pair W'' z (x (b + 1))
      simpa only [List.append_assoc, List.singleton_append] using h
    have hzE := hedge (s(z, x (b + 1))) (by rw [hlastE]; exact List.mem_append_right _ (List.mem_singleton_self _))
    -- `z` is the third neighbour `x (b + 2)` of `x (b + 1)`
    have hz : z = x (b + 2) := by
      by_contra hne
      have h1 : s(x (b + 1), x b) ∈ CycleList.cycEdges l := by
        rw [Sym2.eq_swap]
        exact hed b (by omega)
      have h2 : s(x (b + 1), x (b + 2)) ∈ CycleList.cycEdges l := hed (b + 1) (by omega)
      have h3 : s(x (b + 1), z) ∈ CycleList.cycEdges l := by
        rw [Sym2.eq_swap]
        exact hzE.1
      refine cyc_nbr2 hs hl h1 h2 h3 (fun h => by have := hinj b (by omega) (b + 2) le_rfl h; omega) ?_
        (fun h => hne h.symm)
      intro h
      apply hzE.2 b (by omega)
      rw [← h, Sym2.eq_swap]
    subst hz
    have hnd' : (W'' ++ [x (b + 2)]).Nodup := (List.nodup_append.1 hnd).1
    have hx1 : x (b + 1) ∉ W'' ++ [x (b + 2)] := fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    refine ⟨W'' ++ [x (b + 2)], ?_, hnd', ?_, List.getLast?_concat, ?_, fun y hy => hmem y (List.mem_append_left _ hy),
      ?_, ?_⟩
    · exact ((CycleList.isPath_append_singleton _ _).1 hW).1
    · rw [← hh]
      rcases W'' with _ | ⟨w0, W0⟩
      · rfl
      · rfl
    · simp only [List.length_append, List.length_singleton] at hlen' ⊢
      omega
    · intro y hy j hj0 hj1
      rcases Nat.lt_or_ge j (b + 1) with hj | hj
      · exact hint y (List.mem_append_left _ hy) j hj0 hj
      · obtain rfl : j = b + 1 := by omega
        intro h
        exact hx1 (by rw [← h]; exact hy)
    · intro e he
      have he' : e ∈ CycleList.pathEdges (W'' ++ [x (b + 2)] ++ [x (b + 1)]) := by
        rw [hlastE]
        exact List.mem_append_left _ he
      refine ⟨(hedge e he').1, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (b + 1) with hj' | hj'
      · exact (hedge e he').2 j hj'
      · obtain rfl : j = b + 1 := by omega
        intro h
        rw [h] at he
        exact hx1 (CycleList.mem_of_mem_pathEdges _ he).1

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.cyc_nbr2
#print axioms Erdos64.Planar.Top.T54M.exists_path_cut
