/-
Erdős Problem 64 for cubic planar graphs: the faces of the necklace graph `N_k` (Track N).
-/
module

public import Erdos64.Planar.Necklace.Rotation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The faces of the necklace

Two darts of the necklace lie in one face iff their labels agree (`face_eq_iff_labN`). This gives
the face count `numFaces_necklace`, and Euler's formula for the necklace (`euler_necklace`).
The exceptional faces are the faces of the darts `dst` and `dst.symm` of `R` (`excF`).
-/

-- The linters `unusedDecidableInType` and `unusedFintypeInType` flag the instance binders that
-- the proofs use internally (finite sums over darts and decidable membership). Removing them
-- from the statements would change the statements, so the linters are off in this file.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

@[expose] public section

namespace Erdos64.Planar.Necklace

open SimpleGraph Finset Function Erdos64.Planar

variable {W : Type*} [DecidableEq W] {R : SimpleGraph W} {k : ℕ} (s t : W)

theorem sameCycle_of_iterate {α : Type*} (f : Equiv.Perm α) {x y : α} (n : ℕ)
    (h : (⇑f)^[n] x = y) : f.SameCycle x y :=
  ⟨(n : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact h⟩

section Basic

/-- The label of a dart of the necklace. -/
noncomputable def labN (hst : R.Adj s t) (ρR : RotationSystem R) (d : (necklace R s t k).Dart) :
    ρR.Face × ZMod k :=
  lab s t hst ρR (dartDec s t d)

theorem labN_dartOf (hst : R.Adj s t) (ρR : RotationSystem R) (δ : R.Dart) (i : ZMod k) :
    labN s t hst ρR (dartOf s t δ i) = lab s t hst ρR (δ, i) := by
  unfold labN
  rw [dartDec_dartOf]

/-- Along a normal face, the sheet does not change. -/
theorem iter_twist_zero (hst : R.Adj s t) (ρR : RotationSystem R) {δ : R.Dart}
    (hE : ρR.face δ ∉ excF s t hst ρR) (n : ℕ) :
    ∑ m ∈ range n, dtwist s t k ((⇑ρR.facePerm)^[m] δ) = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  apply dtwist_eq_zero_of_not_mem s t hst ρR
  rw [ρR.face_facePerm_iterate m δ]
  exact hE

omit [DecidableEq W] in
theorem card_excF (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) :
    (excF s t hst ρR).card = 2 :=
  Finset.card_pair hbr

theorem dtwist_dst (hst : R.Adj s t) : dtwist s t k (dst s t hst) = 1 := by
  change twist s t k s t = 1
  unfold twist
  rw [ite_eq_left ⟨rfl, rfl⟩]

theorem dtwist_symm_dst (hst : R.Adj s t) :
    dtwist s t k (dst s t hst).symm = -1 := by
  rw [dtwist_symm, dtwist_dst]

/-- Over `ZMod k` with `σ * σ = 1`, every element is a multiple of `σ` by a natural number. -/
theorem exists_nat_mul_eq_of_mul_self [NeZero k] (σ c : ZMod k) (hσ : σ * σ = 1) :
    ∃ q : ℕ, (q : ZMod k) * σ = c :=
  ⟨(c * σ).val, by rw [ZMod.natCast_zmod_val, mul_assoc, hσ, mul_one]⟩

end Basic

section Fin

variable [Fintype W] [DecidableRel R.Adj]

omit [Fintype W] [DecidableRel R.Adj] in
theorem labN_facePerm (hst : R.Adj s t) (ρR : RotationSystem R) (d : (necklace R s t k).Dart) :
    labN s t hst ρR ((rotSys s t ρR).facePerm d) = labN s t hst ρR d := by
  obtain ⟨⟨δ, i⟩, rfl⟩ := (dartEquiv R s t k).surjective d
  change labN s t hst ρR ((rotSys s t ρR).facePerm (dartOf s t δ i)) =
    labN s t hst ρR (dartOf s t δ i)
  rw [facePerm_dartOf, labN_dartOf, labN_dartOf]
  exact lab_step s t hst ρR δ i

omit [Fintype W] [DecidableRel R.Adj] in
theorem labN_iter (hst : R.Adj s t) (ρR : RotationSystem R) (d : (necklace R s t k).Dart)
    (n : ℕ) : labN s t hst ρR ((⇑(rotSys s t ρR).facePerm)^[n] d) = labN s t hst ρR d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', labN_facePerm, ih]

theorem labN_eq_of_sameCycle [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    {d e : (necklace R s t k).Dart} (h : (rotSys s t ρR).facePerm.SameCycle d e) :
    labN s t hst ρR d = labN s t hst ρR e := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn, ← Equiv.Perm.iterate_eq_pow, labN_iter]

/-- The darts `s → t` and `t → s` lie in different faces: the sum of the twists over the darts of
the
face of `s → t` is `1`. -/
theorem sum_darts_dst (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) :
    ∑ e ∈ ρR.darts (ρR.face (dst s t hst)), dtwist s t k e = 1 := by
  rw [Finset.sum_eq_single (dst s t hst)]
  · exact dtwist_dst s t hst
  · intro e he hne
    rw [ρR.mem_darts] at he
    by_contra h0
    rcases dtwist_ne_zero_mem s t hst h0 with h1 | h1
    · exact hne h1
    · subst h1
      exact hbr he.symm
  · intro h
    exact absurd (ρR.mem_darts.2 rfl) h

theorem sum_darts_dst_symm (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) :
    ∑ e ∈ ρR.darts (ρR.face (dst s t hst).symm), dtwist s t k e = -1 := by
  rw [Finset.sum_eq_single (dst s t hst).symm]
  · exact dtwist_symm_dst s t hst
  · intro e he hne
    rw [ρR.mem_darts] at he
    by_contra h0
    rcases dtwist_ne_zero_mem s t hst h0 with h1 | h1
    · subst h1
      exact hbr he
    · exact hne h1
  · intro h
    exact absurd (ρR.mem_darts.2 rfl) h

/-- The total twist of an exceptional face is `1` or `-1`, so its square is `1`. -/
theorem sum_mul_self_of_exc (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) {δ : R.Dart}
    (hE : ρR.face δ ∈ excF s t hst ρR) :
    (∑ e ∈ ρR.darts (ρR.face δ), dtwist s t k e) *
      (∑ e ∈ ρR.darts (ρR.face δ), dtwist s t k e) = 1 := by
  simp only [excF, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with h | h
  · rw [h, sum_darts_dst s t hst ρR hbr]
    norm_num
  · rw [h, sum_darts_dst_symm s t hst ρR hbr]
    norm_num

/-- Two darts with the same label lie in one orbit of the face permutation of the necklace. -/
theorem sameCycle_of_lab [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) (δ δ' : R.Dart) (i i' : ZMod k)
    (h : lab s t hst ρR (δ, i) = lab s t hst ρR (δ', i')) :
    (rotSys s t ρR).facePerm.SameCycle (dartOf s t δ i) (dartOf s t δ' i') := by
  have hface : ρR.face δ = ρR.face δ' := congrArg Prod.fst h
  have hsheet : (if ρR.face δ ∈ excF s t hst ρR then 0 else i) =
      (if ρR.face δ' ∈ excF s t hst ρR then 0 else i') := congrArg Prod.snd h
  by_cases hE : ρR.face δ ∈ excF s t hst ρR
  · obtain ⟨j, -, hjeq⟩ := ρR.exists_fdart_eq δ hface.symm
    have hjeq' : (⇑ρR.facePerm)^[j] δ = δ' := hjeq
    have hσ := sum_mul_self_of_exc (k := k) s t hst ρR hbr hE
    have hfull : ∀ x, (⇑(rotSys s t ρR).facePerm)^[ρR.faceLen (ρR.face δ)] (dartOf s t δ' x) =
        dartOf s t δ' (x + ∑ e ∈ ρR.darts (ρR.face δ), dtwist s t k e) := by
      intro x
      have := facePerm_faceLen_dartOf s t ρR δ' x
      rw [← hface] at this
      exact this
    have hq : ∀ q : ℕ, ∀ x, (⇑(rotSys s t ρR).facePerm)^[ρR.faceLen (ρR.face δ) * q]
        (dartOf s t δ' x) =
          dartOf s t δ' (x + (q : ZMod k) * ∑ e ∈ ρR.darts (ρR.face δ), dtwist s t k e) := by
      intro q
      induction q with
      | zero => intro x; simp
      | succ q ih =>
        intro x
        rw [Nat.mul_succ, Function.iterate_add_apply, hfull, ih]
        congr 1
        push_cast
        ring
    have hj : (⇑(rotSys s t ρR).facePerm)^[j] (dartOf s t δ i) =
        dartOf s t δ' (i + ∑ m ∈ range j, dtwist s t k ((⇑ρR.facePerm)^[m] δ)) := by
      rw [facePerm_iter_dartOf, hjeq']
    obtain ⟨q, hq'⟩ := exists_nat_mul_eq_of_mul_self (∑ e ∈ ρR.darts (ρR.face δ), dtwist s t k e)
      (i' - (i + ∑ m ∈ range j, dtwist s t k ((⇑ρR.facePerm)^[m] δ))) hσ
    refine sameCycle_of_iterate _ (ρR.faceLen (ρR.face δ) * q + j) ?_
    rw [Function.iterate_add_apply, hj, hq]
    congr 1
    rw [hq']
    ring
  · have hE' : ρR.face δ' ∉ excF s t hst ρR := by rw [← hface]; exact hE
    rw [ite_eq_right hE, ite_eq_right hE'] at hsheet
    subst hsheet
    obtain ⟨j, -, hjeq⟩ := ρR.exists_fdart_eq δ hface.symm
    have hjeq' : (⇑ρR.facePerm)^[j] δ = δ' := hjeq
    refine sameCycle_of_iterate _ j ?_
    rw [facePerm_iter_dartOf, hjeq', iter_twist_zero s t hst ρR hE j, add_zero]

theorem face_eq_iff_labN [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) (d e : (necklace R s t k).Dart) :
    (rotSys s t ρR).face d = (rotSys s t ρR).face e ↔
      labN s t hst ρR d = labN s t hst ρR e := by
  rw [RotationSystem.face_eq_iff]
  constructor
  · exact labN_eq_of_sameCycle s t hst ρR
  · intro h
    obtain ⟨⟨δ, i⟩, rfl⟩ := (dartEquiv R s t k).surjective d
    obtain ⟨⟨δ', i'⟩, rfl⟩ := (dartEquiv R s t k).surjective e
    change labN s t hst ρR (dartOf s t δ i) = labN s t hst ρR (dartOf s t δ' i') at h
    rw [labN_dartOf, labN_dartOf] at h
    exact sameCycle_of_lab s t hst ρR hbr δ δ' i i' h

/-- The number of faces of the necklace is the number of labels. -/
theorem numFaces_necklace [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) :
    (rotSys (k := k) s t ρR).numFaces = Nat.card (Set.range (lab (k := k) s t hst ρR)) := by
  have h := RotationSystem.numFaces_eq_natCard_range (rotSys (k := k) s t ρR)
    (labN (k := k) s t hst ρR) (fun d => labN_facePerm s t hst ρR d)
    (fun d e h => (RotationSystem.face_eq_iff _ _ _).1 ((face_eq_iff_labN s t hst ρR hbr d e).2 h))
  rw [h]
  have hcomp : labN (k := k) s t hst ρR = lab (k := k) s t hst ρR ∘ (dartEquiv R s t k).symm := rfl
  rw [hcomp, Function.Surjective.range_comp (dartEquiv R s t k).symm.surjective]

omit [DecidableEq W] in
/-- The labels: the faces other than the two exceptional ones, with all sheets, and the two
exceptional faces with sheet `0`. -/
theorem card_range_lab [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm) :
    Nat.card (Set.range (lab (k := k) s t hst ρR)) = (Fintype.card ρR.Face - 2) * k + 2 := by
  classical
  set T : Finset (ρR.Face × ZMod k) :=
    ((univ \ excF s t hst ρR) ×ˢ (univ : Finset (ZMod k))) ∪
      (excF s t hst ρR).image (fun g => (g, (0 : ZMod k))) with hT
  have hrange : Set.range (lab (k := k) s t hst ρR) = (T : Set (ρR.Face × ZMod k)) := by
    ext ⟨g, j⟩
    constructor
    · rintro ⟨⟨δ, i⟩, hp⟩
      have hg : g = ρR.face δ := (congrArg Prod.fst hp).symm
      have hj : j = if ρR.face δ ∈ excF s t hst ρR then 0 else i := (congrArg Prod.snd hp).symm
      subst hg
      subst hj
      rw [Finset.mem_coe, hT, Finset.mem_union]
      by_cases hE : ρR.face δ ∈ excF s t hst ρR
      · right
        rw [Finset.mem_image]
        exact ⟨ρR.face δ, hE, by rw [ite_eq_left hE]⟩
      · left
        rw [Finset.mem_product]
        exact ⟨Finset.mem_sdiff.2 ⟨mem_univ _, hE⟩, mem_univ _⟩
    · intro hmem
      rw [Finset.mem_coe, hT, Finset.mem_union] at hmem
      obtain ⟨δ, rfl⟩ : ∃ δ : R.Dart, ρR.face δ = g := by
        obtain ⟨δ, h⟩ := Quotient.exists_rep g
        exact ⟨δ, h⟩
      refine ⟨(δ, j), ?_⟩
      rcases hmem with hmem | hmem
      · rw [Finset.mem_product, Finset.mem_sdiff] at hmem
        change (ρR.face δ, if ρR.face δ ∈ excF s t hst ρR then 0 else j) = (ρR.face δ, j)
        rw [ite_eq_right hmem.1.2]
      · obtain ⟨a, ha, hEq⟩ := Finset.mem_image.1 hmem
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        change (ρR.face δ, if ρR.face δ ∈ excF s t hst ρR then 0 else 0) = (ρR.face δ, 0)
        rw [ite_eq_left ha]
  rw [hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : Disjoint ((univ \ excF s t hst ρR) ×ˢ (univ : Finset (ZMod k)))
      ((excF s t hst ρR).image (fun g => (g, (0 : ZMod k)))) := by
    rw [Finset.disjoint_left]
    rintro ⟨g, j⟩ h1 h2
    rw [Finset.mem_product, Finset.mem_sdiff] at h1
    obtain ⟨a, ha, hEq⟩ := Finset.mem_image.1 h2
    simp only [Prod.mk.injEq] at hEq
    exact h1.1.2 (hEq.1 ▸ ha)
  rw [hT, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_image_of_injective _
    (fun a b h => congrArg Prod.fst h), Finset.card_univ_sdiff, card_excF s t hst ρR hbr,
    Finset.card_univ, ZMod.card]

/-- Euler's formula for the necklace: `#V + #faces = #E + 2`. -/
theorem euler_necklace [NeZero k] (hst : R.Adj s t) (ρR : RotationSystem R)
    (hbr : ρR.face (dst s t hst) ≠ ρR.face (dst s t hst).symm)
    (heuler : Nat.card W + ρR.numFaces = Nat.card R.edgeSet + 2) :
    Fintype.card (W × ZMod k) + (rotSys (k := k) s t ρR).numFaces =
      Fintype.card (necklace R s t k).edgeSet + 2 := by
  have hX : Fintype.card (necklace R s t k).edgeSet = (necklace R s t k).edgeFinset.card :=
    card_edgeSet
  have hY : Fintype.card R.edgeSet = R.edgeFinset.card := card_edgeSet
  have hdN := dart_card_eq_twice_card_edges (necklace R s t k)
  have hdR := dart_card_eq_twice_card_edges R
  have hcard : Fintype.card (necklace R s t k).Dart = Fintype.card R.Dart * k := by
    rw [Fintype.card_congr (dartEquiv R s t k).symm, Fintype.card_prod, ZMod.card]
  have hXY : (necklace R s t k).edgeFinset.card = R.edgeFinset.card * k := by
    have h1 : 2 * (necklace R s t k).edgeFinset.card = 2 * (R.edgeFinset.card * k) := by
      rw [← hdN, hcard, hdR]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hY, ρR.numFaces_eq_card] at heuler
  have h2 := Finset.card_le_univ (excF s t hst ρR)
  rw [card_excF s t hst ρR hbr] at h2
  obtain ⟨F', hF'⟩ : ∃ F', Fintype.card ρR.Face = F' + 2 := ⟨Fintype.card ρR.Face - 2, by omega⟩
  have hY' : Fintype.card W + F' = R.edgeFinset.card := by omega
  rw [numFaces_necklace s t hst ρR hbr, card_range_lab s t hst ρR hbr, hX, hXY, Fintype.card_prod,
    ZMod.card, hF', Nat.add_sub_cancel, ← hY']
  ring

end Fin

end Erdos64.Planar.Necklace
