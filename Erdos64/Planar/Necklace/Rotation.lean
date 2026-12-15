/-
Erdős Problem 64 for cubic planar graphs: the rotation system of the necklace `N_k` (Track N).
-/
module

public import Erdos64.Planar.Necklace.Graph
public import Erdos64.Planar.HK.Local

/-!
# The rotation system of the necklace, and its faces

Let `ρR` be a rotation system of `R`. The necklace has the rotation `rotN`: in each sheet, the
rotation of `R`, with the connectors in the places of `s t`. Transporting `ρR.rot × id` along
`dartEquiv` gives `rotSys`, a rotation system of `necklace R s t k`.

The face permutation of the necklace moves `dartOf δ i` to `dartOf (facePerm δ) (i + twist δ)`
(`facePerm_dartOf`). So the faces of the necklace are described by the label
`lab (δ, i) = (face δ, if face δ is exceptional then 0 else i)`, where the exceptional faces are the
faces of the two darts `s → t` and `t → s` (`excF`). The orbit of a dart over a normal face stays
in its sheet; the orbit over an exceptional face runs through all the sheets
(`facePerm_faceLen_dartOf`).
-/

@[expose] public section

namespace Erdos64.Planar.Necklace

open SimpleGraph Finset Function Erdos64.Planar

variable {W : Type*} [DecidableEq W] {R : SimpleGraph W} {k : ℕ} (s t : W)

/-- The rotation of the necklace: in each sheet, the rotation of `R`. -/
def rotN (ρR : RotationSystem R) : Equiv.Perm (necklace R s t k).Dart :=
  (dartEquiv R s t k).permCongr (Equiv.prodCongr ρR.rot (Equiv.refl (ZMod k)))

section Rot

theorem rotN_dartOf (ρR : RotationSystem R) (δ : R.Dart) (i : ZMod k) :
    rotN s t ρR (dartOf s t δ i) = dartOf s t (ρR.rot δ) i := by
  have h : (dartEquiv R s t k).symm (dartOf s t δ i) = (δ, i) := dartDec_dartOf s t δ i
  unfold rotN
  rw [Equiv.permCongr_apply, h]
  rfl

theorem rotN_inv_dartOf (ρR : RotationSystem R) (δ : R.Dart) (i : ZMod k) :
    (rotN s t ρR)⁻¹ (dartOf s t δ i) = dartOf s t (ρR.rot⁻¹ δ) i := by
  rw [Equiv.Perm.inv_eq_iff_eq, rotN_dartOf]
  simp

/-- The twist of a dart of `R`. -/
abbrev dtwist (s t : W) (k : ℕ) (δ : R.Dart) : ZMod k := twist s t k δ.fst δ.snd

theorem dtwist_symm (δ : R.Dart) : dtwist s t k δ.symm = -dtwist s t k δ :=
  twist_antisymm δ.adj

/-- The integer powers of the rotation of the necklace act on the darts `dartOf δ i` as the
powers of the rotation of `R`, in the same sheet. -/
theorem rotN_zpow_dartOf (ρR : RotationSystem R) (i : ZMod k) (n : ℤ) :
    ∀ δ : R.Dart, ((rotN s t ρR) ^ n) (dartOf s t δ i) = dartOf s t ((ρR.rot ^ n) δ) i := by
  induction n using Int.induction_on with
  | zero => intro δ; simp
  | succ m ih =>
    intro δ
    rw [zpow_add_one, Equiv.Perm.mul_apply, rotN_dartOf, ih, zpow_add_one, Equiv.Perm.mul_apply]
  | pred m ih =>
    intro δ
    rw [zpow_sub_one, Equiv.Perm.mul_apply, rotN_inv_dartOf, ih, zpow_sub_one, Equiv.Perm.mul_apply]

/-- The rotation of the necklace preserves the cycles of the rotation of `R`, in each sheet. -/
theorem sameCycle_rotN (ρR : RotationSystem R) {δ δ' : R.Dart} (h : ρR.rot.SameCycle δ δ')
    (i : ZMod k) : (rotN s t ρR).SameCycle (dartOf s t δ i) (dartOf s t δ' i) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [rotN_zpow_dartOf, hn]⟩

/-- The rotation system of the necklace. -/
def rotSys (ρR : RotationSystem R) : RotationSystem (necklace R s t k) where
  rot := rotN s t ρR
  fst_rot d := by
    obtain ⟨⟨δ, i⟩, rfl⟩ := (dartEquiv R s t k).surjective d
    change (rotN s t ρR (dartOf s t δ i)).fst = (dartOf s t δ i).fst
    rw [rotN_dartOf, fst_dartOf, fst_dartOf, ρR.fst_rot]
  sameCycle_of_fst_eq d d' h := by
    obtain ⟨⟨δ, i⟩, rfl⟩ := (dartEquiv R s t k).surjective d
    obtain ⟨⟨δ', i'⟩, rfl⟩ := (dartEquiv R s t k).surjective d'
    change (dartOf s t δ i).fst = (dartOf s t δ' i').fst at h
    rw [fst_dartOf, fst_dartOf, Prod.mk.injEq] at h
    obtain ⟨hδ, rfl⟩ := h
    exact sameCycle_rotN s t ρR (ρR.sameCycle_of_fst_eq δ δ' hδ) i

/-- The face permutation of the necklace on the darts `dartOf δ i`. -/
theorem facePerm_dartOf (ρR : RotationSystem R) (δ : R.Dart) (i : ZMod k) :
    (rotSys s t ρR).facePerm (dartOf s t δ i) =
      dartOf s t (ρR.facePerm δ) (i + dtwist s t k δ) := by
  rw [RotationSystem.facePerm_apply]
  change rotN s t ρR (dartOf s t δ i).symm = _
  rw [symm_dartOf, rotN_dartOf]
  rfl

/-- The iterates of the face permutation: the sheet changes by the sum of the twists. -/
theorem facePerm_iter_dartOf (ρR : RotationSystem R) (δ : R.Dart) (i : ZMod k) (n : ℕ) :
    (⇑(rotSys s t ρR).facePerm)^[n] (dartOf s t δ i) =
      dartOf s t ((⇑ρR.facePerm)^[n] δ)
        (i + ∑ m ∈ range n, dtwist s t k ((⇑ρR.facePerm)^[m] δ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, facePerm_dartOf, Function.iterate_succ_apply',
      Finset.sum_range_succ, add_assoc]

section Fin

variable [Fintype W] [DecidableRel R.Adj]

/-- Along the face of `δ`, the sheet changes by the sum of the twists over the darts of the face. -/
theorem sum_fdart_eq (ρR : RotationSystem R) (δ : R.Dart) :
    ∑ m ∈ range (ρR.faceLen (ρR.face δ)), dtwist s t k ((⇑ρR.facePerm)^[m] δ) =
      ∑ e ∈ ρR.darts (ρR.face δ), dtwist s t k e := by
  have himg : (range (ρR.faceLen (ρR.face δ))).image (fun m => (⇑ρR.facePerm)^[m] δ) =
      ρR.darts (ρR.face δ) := by
    ext e
    rw [mem_image, RotationSystem.mem_darts]
    constructor
    · rintro ⟨m, _, rfl⟩
      exact ρR.face_facePerm_iterate m δ
    · intro he
      obtain ⟨j, hj, hjeq⟩ := ρR.exists_fdart_eq δ he
      exact ⟨j, mem_range.2 hj, hjeq⟩
  rw [← himg, Finset.sum_image]
  intro a ha b hb hab
  exact ρR.fdart_injOn δ (mem_range.1 ha) (mem_range.1 hb) hab

/-- One full turn around the face of `δ` moves the sheet by the sum of the twists of the face. -/
theorem facePerm_faceLen_dartOf (ρR : RotationSystem R) (δ : R.Dart) (i : ZMod k) :
    (⇑(rotSys s t ρR).facePerm)^[ρR.faceLen (ρR.face δ)] (dartOf s t δ i) =
      dartOf s t δ (i + ∑ e ∈ ρR.darts (ρR.face δ), dtwist s t k e) := by
  have h1 : (⇑ρR.facePerm)^[ρR.faceLen (ρR.face δ)] δ = δ := ρR.fdart_faceLen δ
  rw [facePerm_iter_dartOf, h1, sum_fdart_eq]

end Fin

end Rot

section Labels

/-- The dart `s → t` of `R`. -/
def dst (hst : R.Adj s t) : R.Dart := ⟨(s, t), hst⟩

/-- The exceptional faces: the faces of the darts `s → t` and `t → s`. -/
noncomputable def excF (hst : R.Adj s t) (ρR : RotationSystem R) : Finset ρR.Face :=
  {ρR.face (dst s t hst), ρR.face (dst s t hst).symm}

/-- The label of a pair (dart of `R`, sheet): the face of the dart, and the sheet unless the face is
exceptional. -/
noncomputable def lab (hst : R.Adj s t) (ρR : RotationSystem R) (p : R.Dart × ZMod k) :
    ρR.Face × ZMod k :=
  (ρR.face p.1, if ρR.face p.1 ∈ excF s t hst ρR then 0 else p.2)

theorem dtwist_ne_zero_mem (hst : R.Adj s t) {δ : R.Dart} (h : dtwist s t k δ ≠ 0) :
    δ = dst s t hst ∨ δ = (dst s t hst).symm := by
  unfold dtwist twist at h
  by_cases h1 : δ.fst = s ∧ δ.snd = t
  · left
    apply Dart.ext
    exact Prod.ext h1.1 h1.2
  · by_cases h2 : δ.fst = t ∧ δ.snd = s
    · right
      apply Dart.ext
      exact Prod.ext h2.1 h2.2
    · exfalso
      apply h
      rw [ite_eq_right h1, ite_eq_right h2]

theorem mem_excF_of_dtwist_ne_zero (hst : R.Adj s t) (ρR : RotationSystem R) {δ : R.Dart}
    (h : dtwist s t k δ ≠ 0) : ρR.face δ ∈ excF s t hst ρR := by
  rcases dtwist_ne_zero_mem s t hst h with rfl | rfl
  · simp [excF]
  · simp [excF]

theorem dtwist_eq_zero_of_not_mem (hst : R.Adj s t) (ρR : RotationSystem R) {δ : R.Dart}
    (h : ρR.face δ ∉ excF s t hst ρR) : dtwist s t k δ = 0 := by
  by_contra h'
  exact h (mem_excF_of_dtwist_ne_zero s t hst ρR h')

/-- The label is invariant under the face permutation of `R` on pairs (dart, sheet). -/
theorem lab_step (hst : R.Adj s t) (ρR : RotationSystem R) (δ : R.Dart) (i : ZMod k) :
    lab s t hst ρR (ρR.facePerm δ, i + dtwist s t k δ) = lab s t hst ρR (δ, i) := by
  unfold lab
  simp only [ρR.face_facePerm]
  by_cases h : ρR.face δ ∈ excF s t hst ρR
  · simp [h]
  · rw [dtwist_eq_zero_of_not_mem s t hst ρR h, add_zero]

end Labels

end Erdos64.Planar.Necklace
