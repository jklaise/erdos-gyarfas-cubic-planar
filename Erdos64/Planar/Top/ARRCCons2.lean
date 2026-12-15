/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 4 (second version of `ARRCCons`: in `mem_clusterCons` the `split_ifs` also split the
orientation; replaced by `by_cases` and `if_pos` / `if_neg`): the constraints of a template (membership in `globalCons`, `buildAux`, `clusterCons`), the
`ok` test of a constraint from a face fact, and the global constraints (R-a, R-b, R-c) of a realised word.
-/
module

public import Erdos64.Planar.Top.ARRCGeo2

/-!
# The constraints of a template

* `mem_globalCons`, `mem_buildAux_cons`, `mem_clusterCons`: the constraints of `build` (R-a, R-b at every position,
  R-c at the template 3-faces; the cluster constraints of every slot at its start position).
* `WRep H D r w`: the digit `j` of `w` is the length of the face across the edge `r + j` (exact when not 0, at least
  11 when 0); `wrep_mod`.
* `ok_pair`, `ok_tri`, `ok_arc`, `ok_arc9`: the test of one constraint from a face fact.
* `global_ok`: every global constraint of the template word `tw` holds on a word that represents the faces and has
  the digit 3 at the template 3-faces (`pair_succ17`, `rb17`, `rc_pair17`, `rc_tri17`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open SimpleGraph Finset HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Membership -/

/-- **The global constraints**: R-a at `(i, i + 1)`, R-b at `(i - 1, i, i + 1)`, and at a template 3-face `i` the
R-c pair and apex constraints of its flanks. -/
theorem mem_globalCons {w : ℕ} {con : ACon} (h : con ∈ globalCons w) : ∃ i < 17,
    con = ACon.pair i ((i + 1) % 17) ∨ con = ACon.rb ((i + 16) % 17) i ((i + 1) % 17) ∨
    (getW w i = 3 ∧ (con = ACon.pair ((i + 16) % 17) ((i + 1) % 17) ∨
      con = ACon.tri ((i + 16) % 17) ((i + 1) % 17) 3)) := by
  have key : ∀ l : List ℕ, con ∈ l.foldr (fun i acc =>
      ACon.pair i ((i + 1) % 17) :: ACon.rb ((i + 16) % 17) i ((i + 1) % 17) ::
        ((if getW w i == 3 then [ACon.pair ((i + 16) % 17) ((i + 1) % 17),
          ACon.tri ((i + 16) % 17) ((i + 1) % 17) 3] else []) ++ acc)) [] →
      ∃ i ∈ l, con = ACon.pair i ((i + 1) % 17) ∨ con = ACon.rb ((i + 16) % 17) i ((i + 1) % 17) ∨
        (getW w i = 3 ∧ (con = ACon.pair ((i + 16) % 17) ((i + 1) % 17) ∨
          con = ACon.tri ((i + 16) % 17) ((i + 1) % 17) 3)) := by
    intro l
    induction l with
    | nil => intro hc; simp at hc
    | cons i l ih =>
      intro hc
      rw [List.foldr_cons] at hc
      rcases List.mem_cons.1 hc with h1 | h1
      · exact ⟨i, by simp, Or.inl h1⟩
      rcases List.mem_cons.1 h1 with h2 | h2
      · exact ⟨i, by simp, Or.inr (Or.inl h2)⟩
      rcases List.mem_append.1 h2 with h3 | h3
      · split_ifs at h3 with h33
        · exact ⟨i, by simp, Or.inr (Or.inr ⟨by simpa using h33, by simpa using h3⟩)⟩
        · simp at h3
      · obtain ⟨j, hj, hj'⟩ := ih h3
        exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩
  obtain ⟨i, hi, hc⟩ := key (List.range 17) h
  exact ⟨i, List.mem_range.1 hi, hc⟩

/-- **The cluster constraints of `buildAux`**: the constraints of the accumulator, or the cluster constraints of a
slot `s` at its start position. -/
theorem mem_buildAux_cons : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p w : ℕ) (gp : List ℕ)
    (cons : List ACon) (con : ACon), con ∈ (buildAux cs os gs p w gp cons).cons →
    con ∈ cons ∨ ∃ s, s < cs.length ∧ s < os.length ∧ s < gs.length ∧
      con ∈ clusterCons (cs.getD s 99) (os.getD s true) (p + spos cs gs s)
  | c :: cs, o :: os, g :: gs, p, w, gp, cons, con, h => by
    have h' := mem_buildAux_cons cs os gs (p + (chainOf c).length + g)
      (writeChain o p (chainOf c).length (chainOf c) 0 w)
      (gp ++ (List.range g).map (fun j => (p + (chainOf c).length + j) % 17)) (cons ++ clusterCons c o p) con h
    rcases h' with h1 | ⟨s, hs1, hs2, hs3, hs⟩
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact Or.inl h2
      · right
        refine ⟨0, by simp, by simp, by simp, ?_⟩
        simpa [spos_zero] using h2
    · right
      refine ⟨s + 1, by simp; omega, by simp; omega, by simp; omega, ?_⟩
      rw [spos_succ, show p + ((chainOf c).length + g + spos cs gs s) =
        p + (chainOf c).length + g + spos cs gs s by omega]
      simpa using hs
  | [], _, _, _, _, _, _, _, h => Or.inl h
  | _ :: _, [], _, _, _, _, _, _, h => Or.inl h
  | _ :: _, _ :: _, [], _, _, _, _, _, h => Or.inl h

/-- **The cluster constraints of one slot** (class `x`, orientation `o`, start `p`): R-d (`fl1` for the flank kinds
1-3, `fl2` for 4-5), R-e (arcs at the two ends) and R-f (common end). -/
theorem mem_clusterCons {x : ℕ} {o : Bool} {p : ℕ} {con : ACon} (h : con ∈ clusterCons x o p) :
    (1 ≤ flankKind x ∧ flankKind x ≤ 3 ∧
      con = ACon.fl1 ((p + 16) % 17) ((p + (chainOf x).length) % 17) (flankKind x)) ∨
    ((flankKind x = 4 ∨ flankKind x = 5) ∧
      con = ACon.fl2 (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17) (flankKind x)) ∨
    (∃ s ∈ arcL x, con = ACon.arc (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17) s) ∨
    (∃ s ∈ arcR x, con = ACon.arc (if o then (p + (chainOf x).length) % 17 else (p + 16) % 17) s) ∨
    (ceOf x ≠ 0 ∧
      (con = ACon.pair (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17)
          (if o then (p + (chainOf x).length) % 17 else (p + 16) % 17) ∨
        con = ACon.tri (if o then (p + 16) % 17 else (p + (chainOf x).length) % 17)
          (if o then (p + (chainOf x).length) % 17 else (p + 16) % 17) (ceOf x))) := by
  unfold clusterCons at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · split_ifs at h with hk
    · exact Or.inl ⟨hk.1, hk.2, by simpa using h⟩
    · simp at h
  · by_cases hk : (flankKind x == 4 || flankKind x == 5) = true
    · rw [if_pos hk] at h
      exact Or.inr (Or.inl ⟨by simpa using hk, List.mem_singleton.1 h⟩)
    · rw [if_neg hk] at h
      simp at h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    exact Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩)))
  · by_cases hce : (ceOf x == 0) = true
    · rw [if_pos hce] at h
      simp at h
    · rw [if_neg hce] at h
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using hce, ?_⟩)))
      rcases List.mem_cons.1 h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_singleton.1 h1)

/-! ### The test of one constraint from a face fact -/

/-- The word `w` represents the faces across the edges `r + j` of `D`. -/
def WRep (H : HK.HKData G) (D : G.Dart) (r w : ℕ) : Prop :=
  ∀ j < 17, (getW w j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r + j)) = getW w j) ∧
    (getW w j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r + j)))

theorem wrep_mod {H : HK.HKData G} {D : G.Dart} (hf : H.ρ.faceLen (H.ρ.face D) = 17) {r w : ℕ}
    (hW : WRep H D r w) (q : ℕ) :
    getW w (q % 17) ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r + q)) = getW w (q % 17) := by
  have e : H.ρ.nbr D (r + q % 17) = H.ρ.nbr D (r + q) := Arr17S.nbr_congr H D (by rw [hf]; omega)
  rw [← e]
  exact (hW (q % 17) (Nat.mod_lt _ (by norm_num))).1

theorem two_pow_ge4 {m : ℕ} (hm2 : 2 ≤ m) : 4 ≤ 2 ^ m := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2

/-- The pair test from the pair rule of the two faces. -/
theorem ok_pair {w a b n1 n2 : ℕ} (hd1 : getW w a ≠ 0 → n1 = getW w a) (hd2 : getW w b ≠ 0 → n2 = getW w b)
    (h : ∀ m, 2 ≤ m → m ≤ 7 → n1 + n2 ≠ 2 + 2 ^ m) : (ACon.pair a b).ok w = true := by
  show (getW w a == 0 || getW w b == 0 || !inU7 (getW w a + getW w b - 2)) = true
  by_cases h1 : getW w a = 0
  · simp [h1]
  by_cases h2 : getW w b = 0
  · simp [h2]
  have hu : inU7 (getW w a + getW w b - 2) = false := by
    apply inU7_false
    intro m hm2 hm7 heq
    have h4 := two_pow_ge4 hm2
    apply h m hm2 hm7
    rw [hd1 h1, hd2 h2]
    omega
  simp [hu]

/-- The apex test from the apex rule of the two faces with a third face of length `s`. -/
theorem ok_tri {w a b s n1 n2 : ℕ} (hd1 : getW w a ≠ 0 → n1 = getW w a) (hd2 : getW w b ≠ 0 → n2 = getW w b)
    (h : ∀ m, 2 ≤ m → m ≤ 7 → n1 + n2 + s ≠ 6 + 2 ^ m) : (ACon.tri a b s).ok w = true := by
  show (getW w a == 0 || getW w b == 0 || !inU7 (getW w a + getW w b + s - 6)) = true
  by_cases h1 : getW w a = 0
  · simp [h1]
  by_cases h2 : getW w b = 0
  · simp [h2]
  have hu : inU7 (getW w a + getW w b + s - 6) = false := by
    apply inU7_false
    intro m hm2 hm7 heq
    have h4 := two_pow_ge4 hm2
    apply h m hm2 hm7
    rw [hd1 h1, hd2 h2]
    omega
  simp [hu]

/-- The arc test from the rule of the three faces at an arc vertex (two type faces of total length `s`). -/
theorem ok_arc {w e s n : ℕ} (hd : getW w e ≠ 0 → n = getW w e)
    (h : ∀ m, 2 ≤ m → m ≤ 7 → n + s ≠ 6 + 2 ^ m) : (ACon.arc e s).ok w = true := by
  show (getW w e == 0 || !inU7 (getW w e + s - 6)) = true
  by_cases h1 : getW w e = 0
  · simp [h1]
  have hu : inU7 (getW w e + s - 6) = false := by
    apply inU7_false
    intro m hm2 hm7 heq
    have h4 := two_pow_ge4 hm2
    apply h m hm2 hm7
    rw [hd h1]
    omega
  simp [hu]

theorem arc9_table : ∀ d < 16, isGapVal d = true → (d == 0 || !inU7 (d + 9 - 6)) = true := by
  decide

/-- An arc with the sum 9 never fails on a gap value. -/
theorem ok_arc9 {w e : ℕ} (hg : isGapVal (getW w e) = true) : (ACon.arc e 9).ok w = true :=
  arc9_table _ (getW_lt w e) hg

/-! ### The global constraints of a realised word -/

/-- **R-a, R-b, R-c**: every global constraint of the template word `tw` holds on a word `w` that represents the
faces across `f` from the offset `r` and has the digit 3 at the template 3-faces. -/
theorem global_ok (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (r w tw : ℕ)
    (hW : WRep H D r w) (h3 : ∀ i < 17, getW tw i = 3 → getW w i = 3) :
    (globalCons tw).all (fun con => con.ok w) = true := by
  rw [List.all_eq_true]
  intro con hcon
  obtain ⟨i, hi, hc⟩ := mem_globalCons hcon
  have hWi : getW w i ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r + i)) = getW w i := (hW i hi).1
  rcases hc with rfl | rfl | ⟨h33, rfl | rfl⟩
  · apply ok_pair hWi (wrep_mod hf hW (i + 1))
    intro m hm2 hm7
    have := pair_succ17 H D hf (r + i) m hm2 hm7
    rwa [show r + i + 1 = r + (i + 1) by omega] at this
  · show (!(getW w i == 6 && getW w ((i + 16) % 17) == 3 && getW w ((i + 1) % 17) == 3)) = true
    cases hx : (getW w i == 6 && getW w ((i + 16) % 17) == 3 && getW w ((i + 1) % 17) == 3)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨e6, e3a⟩, e3b⟩ := hx
      have f6 : H.ρ.faceLen (H.ρ.nbr D (r + i)) = 6 := by rw [hWi (by omega), e6]
      have f3a : H.ρ.faceLen (H.ρ.nbr D (r + i + 16)) = 3 := by
        rw [show r + i + 16 = r + (i + 16) by omega, wrep_mod hf hW (i + 16) (by omega), e3a]
      have f3b : H.ρ.faceLen (H.ρ.nbr D (r + i + 1)) = 3 := by
        rw [show r + i + 1 = r + (i + 1) by omega, wrep_mod hf hW (i + 1) (by omega), e3b]
      exact rb17 H D hf (r + i) f6 f3a f3b
  · have e3 := h3 i hi h33
    have hT : H.ρ.faceLen (H.ρ.nbr D (r + i)) = 3 := by rw [hWi (by omega), e3]
    apply ok_pair (wrep_mod hf hW (i + 16)) (wrep_mod hf hW (i + 1))
    intro m hm2 hm7
    have := rc_pair17 H D hf (r + i) hT m hm2 hm7
    rwa [show r + i + 16 = r + (i + 16) by omega, show r + i + 1 = r + (i + 1) by omega] at this
  · have e3 := h3 i hi h33
    have hT : H.ρ.faceLen (H.ρ.nbr D (r + i)) = 3 := by rw [hWi (by omega), e3]
    apply ok_tri (wrep_mod hf hW (i + 16)) (wrep_mod hf hW (i + 1))
    intro m hm2 hm7
    have := rc_tri17 H D hf (r + i) hT m hm2 hm7
    rwa [show r + i + 16 = r + (i + 16) by omega, show r + i + 1 = r + (i + 1) by omega] at this

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.mem_globalCons
#print axioms Erdos64.Planar.Top.ARRC.mem_buildAux_cons
#print axioms Erdos64.Planar.Top.ARRC.mem_clusterCons
#print axioms Erdos64.Planar.Top.ARRC.wrep_mod
#print axioms Erdos64.Planar.Top.ARRC.ok_pair
#print axioms Erdos64.Planar.Top.ARRC.ok_tri
#print axioms Erdos64.Planar.Top.ARRC.ok_arc
#print axioms Erdos64.Planar.Top.ARRC.ok_arc9
#print axioms Erdos64.Planar.Top.ARRC.global_ok
