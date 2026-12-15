/-
Erdős Problem 64 for cubic planar graphs: with five 3-rows on a face of length 10 no single 3-face has a flank of
length 10 (agent R10F, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.R10FTrees10
public import Erdos64.Planar.Top.R10FDisc16

/-!
# The row S3C5 at length 10

Let `f` have length `10` and `R ⊆ Π_f` have disjoint paths, with at least five `3`-rows. Their positions on `f`
(taken from `D = c₀.d₀`) are distinct, at most `8`, and never consecutive (two `3`-faces across consecutive edges are
adjacent, `item23_one`), so they are exactly `0, 2, 4, 6, 8` (`five_pos`, by `decide`). A single `3`-face of `R` with
a flank of length `10` has its `3`-face at an even position `o` and the flank at `o + 1` or `o - 1`; that flank lies
between two `3`-faces, and `disc16` gives a `16`-cycle. So no member of `R` has the variable `1` (`S3_c`).

* `S3C5Row10`: the named row; `s3c5Row10_proved`: PROVED.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The row S3C5 at length 10**: with at least five `3`-rows, no `S3_c`. -/
def S3C5Row10 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 10 → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) →
    5 ≤ ∑ c ∈ R, t310 (v10 c) → ∑ c ∈ R, s3c10 (v10 c) = 0

/-- Five positions in `0..8` with no two consecutive are `0, 2, 4, 6, 8`. -/
theorem five_pos : ∀ S ∈ (range 9).powerset, (∀ a ∈ S, a + 1 ∉ S) → 5 ≤ S.card →
    S = {0, 2, 4, 6, 8} := by
  decide +kernel

theorem s3c10_ne_zero : ∀ j, s3c10 j ≠ 0 → j = 1 := by
  intro j hj
  cases j with
  | zero => exact absurd rfl hj
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => exact absurd rfl hj

theorem key1_data : ∀ m : Bool, (Tree.tdxKeyT 1 m).path.length = 2 ∧ 0 ∈ rowsOf (Tree.tdxKeyT 1 m) 3 := by
  decide +kernel

/-- The face across the edge `a + k` is the face across the edge `k` of the dart `a`. -/
theorem nbr_shift (H : HK.HKData G) (D : G.Dart) (a k : ℕ) :
    H.ρ.nbr (H.ρ.fdart D a) k = H.ρ.nbr D (a + k) := by
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart D a) k).symm = H.ρ.face (H.ρ.fdart D (a + k)).symm
  rw [fdart_fdart_face H]

theorem nbr_add_ten (H : HK.HKData G) (D : G.Dart) (h10 : H.ρ.faceLen (H.ρ.face D) = 10) (k : ℕ) :
    H.ρ.nbr D (k + 10) = H.ρ.nbr D k := by
  show H.ρ.face (H.ρ.fdart D (k + 10)).symm = H.ρ.face (H.ρ.fdart D k).symm
  rw [← h10, H.ρ.fdart_add_faceLen]

/-- **The row S3C5**, PROVED. -/
theorem s3c5Row10_proved (H : HK.HKData G) : S3C5Row10 H := by
  intro d₀ hf R hR hdisj ht
  have hkey : ∀ c ∈ R, keyOf c ∈ allowed10 := fun c _ => keyOf_mem10 H hf c
  have hrw := fun c (hc : c ∈ R) => v10_rows c (hkey c hc)
  have h3 : ∑ c ∈ R, t310 (v10 c) = (R.sigma (fun c => rowsOf c.T 3)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun c hc => (hrw c hc).2.1)
  rw [h3] at ht
  rcases R.eq_empty_or_nonempty with h0 | ⟨c₀, hc₀⟩
  · subst h0
    simp at ht
  set D := c₀.d₀ with hD0
  have hD : H.ρ.face D = H.ρ.face d₀ := c₀.face_d₀
  have hLD : H.ρ.faceLen (H.ρ.face D) = 10 := by rw [hD]; exact hf
  have hne : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have h3D : 3 ≤ H.ρ.faceLen (H.ρ.face D) := by omega
  have hfact : ∀ (x : (_ : Cluster H (H.ρ.face d₀)) × ℕ), x ∈ R.sigma (fun c => rowsOf c.T 3) →
      offOf D x.1 + x.2 + 2 ≤ 10 ∧ H.ρ.faceLen (H.ρ.nbr D (offOf D x.1 + x.2)) = 3 := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨-, h1, h2, -⟩ :=
      row_facts D hD hf c₀ hD0 x.1 (fun h' => hdisj x.1 hx.1 c₀ hc₀ h') (hrw x.1 hx.1).1 hx.2
    exact ⟨h1, h2⟩
  -- the positions of the `3`-rows
  set pos : (_ : Cluster H (H.ρ.face d₀)) × ℕ → ℕ := fun x => offOf D x.1 + x.2 with hpos
  set P := (R.sigma (fun c => rowsOf c.T 3)).image pos with hP
  have hinj : Set.InjOn pos (R.sigma (fun c => rowsOf c.T 3) : Set _) := by
    intro x hx y hy hxy
    by_contra hne'
    have hx' : x ∈ R.sigma (fun c => rowsOf c.T 3) := hx
    have hy' : y ∈ R.sigma (fun c => rowsOf c.T 3) := hy
    rw [Finset.mem_sigma] at hx' hy'
    by_cases h1 : x.1 = y.1
    · apply hne'
      have h2 : x.2 = y.2 := by
        have e : offOf D x.1 + x.2 = offOf D y.1 + y.2 := hxy
        rw [h1] at e
        omega
      exact Sigma.ext h1 (heq_of_eq h2)
    · have hxj := (row_facts D hD hf c₀ hD0 x.1 (fun h' => hdisj x.1 hx'.1 c₀ hc₀ h') (hrw x.1 hx'.1).1
        hx'.2).1
      have hyj := (row_facts D hD hf c₀ hD0 y.1 (fun h' => hdisj y.1 hy'.1 c₀ hc₀ h') (hrw y.1 hy'.1).1
        hy'.2).1
      have hs := row_sep D hD x.1 y.1 (hdisj x.1 hx'.1 y.1 hy'.1 h1) hxj hyj
      have e : offOf D x.1 + x.2 = offOf D y.1 + y.2 := hxy
      omega
  have hPcard : 5 ≤ P.card := by
    rw [hP, Finset.card_image_of_injOn hinj]
    exact ht
  have hPsub : P ∈ (range 9).powerset := by
    rw [Finset.mem_powerset]
    intro p hp
    rw [hP, Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [Finset.mem_range]
    have := (hfact x hx).1
    show offOf D x.1 + x.2 < 9
    omega
  have hP3 : ∀ p ∈ P, H.ρ.faceLen (H.ρ.nbr D p) = 3 := by
    intro p hp
    rw [hP, Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (hfact x hx).2
  have hPnc : ∀ a ∈ P, a + 1 ∉ P := by
    intro a ha ha1
    have hA := hP3 a ha
    have hB := hP3 (a + 1) ha1
    have ha9 : a + 1 < 9 := by
      have := Finset.mem_powerset.1 hPsub ha1
      simpa using this
    have hneq : H.ρ.nbr D (a + 1) ≠ H.ρ.nbr D a :=
      (nbr_ne_of_lt H D h3D hne (Nat.lt_succ_self a) (by omega)).symm
    exact H.item23_one _ _ hB hA hneq (S12.faceAdj_spoke H D a)
  have hPeq : P = {0, 2, 4, 6, 8} := five_pos P hPsub hPnc hPcard
  have hevn : ∀ e, e = 0 ∨ e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8 → H.ρ.faceLen (H.ρ.nbr D e) = 3 := by
    intro e he
    apply hP3
    rw [hPeq]
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  -- no `S3_c`
  by_contra hs3
  obtain ⟨c, hc, hcs⟩ : ∃ c ∈ R, s3c10 (v10 c) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hs3 (Finset.sum_eq_zero hall)
  have hv1 : v10 c = 1 := s3c10_ne_zero _ hcs
  have hk1 : keyOf c = 1 := key_of_v10 c 1 (by norm_num) hv1
  have hfl : Flank10 c := by
    by_contra hnf
    have : v10 c = 37 := by
      unfold v10
      rw [if_pos ⟨hk1, hnf⟩]
    omega
  obtain ⟨-, -, m, hm⟩ := keyOf_spec c
  rw [hk1] at hm
  obtain ⟨hpl, h03⟩ := key1_data m
  rw [← hm] at hpl h03
  have hx : (⟨c, 0⟩ : (_ : Cluster H (H.ρ.face d₀)) × ℕ) ∈ R.sigma (fun c => rowsOf c.T 3) :=
    Finset.mem_sigma.2 ⟨hc, h03⟩
  have ho : offOf D c + 0 ∈ P := by
    rw [hP, Finset.mem_image]
    exact ⟨_, hx, rfl⟩
  rw [hPeq] at ho
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_zero] at ho
  have hcD : H.ρ.face c.d₀ = H.ρ.face d₀ := c.face_d₀
  unfold Flank10 at hfl
  rw [hpl, hf] at hfl
  rw [nbr_off H D hD c, nbr_off H D hD c] at hfl
  rcases hfl with hq | hq
  · -- the flank after the path, at `o + 1`
    apply disc16 H (H.ρ.fdart D (offOf D c))
    · rw [H.ρ.face_fdart]
      exact hLD
    · rw [nbr_shift, Nat.add_zero]
      exact hevn _ (by omega)
    · rw [nbr_shift]
      exact hq
    · rw [nbr_shift]
      rcases ho with h | h | h | h | h
      · rw [h]; exact hevn 2 (by omega)
      · rw [h]; exact hevn 4 (by omega)
      · rw [h]; exact hevn 6 (by omega)
      · rw [h]; exact hevn 8 (by omega)
      · rw [h, show 8 + 2 = 0 + 10 by norm_num, nbr_add_ten H D hLD]
        exact hevn 0 (by omega)
  · -- the flank before the path, at `o + 9`
    apply disc16 H (H.ρ.fdart D (offOf D c + 8))
    · rw [H.ρ.face_fdart]
      exact hLD
    · rw [nbr_shift, Nat.add_zero]
      rcases ho with h | h | h | h | h
      · rw [h]; exact hevn 8 (by omega)
      · rw [h, show 2 + 8 = 0 + 10 by norm_num, nbr_add_ten H D hLD]; exact hevn 0 (by omega)
      · rw [h, show 4 + 8 = 2 + 10 by norm_num, nbr_add_ten H D hLD]; exact hevn 2 (by omega)
      · rw [h, show 6 + 8 = 4 + 10 by norm_num, nbr_add_ten H D hLD]; exact hevn 4 (by omega)
      · rw [h, show 8 + 8 = 6 + 10 by norm_num, nbr_add_ten H D hLD]; exact hevn 6 (by omega)
    · rw [nbr_shift, show offOf D c + 8 + 1 = offOf D c + (10 - 1) by omega]
      exact hq
    · rw [nbr_shift, show offOf D c + 8 + 2 = offOf D c + 10 by omega, nbr_add_ten H D hLD]
      rcases ho with h | h | h | h | h <;> rw [h] <;> exact hevn _ (by omega)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.five_pos
#print axioms Erdos64.Planar.Top.R10F.s3c5Row10_proved
