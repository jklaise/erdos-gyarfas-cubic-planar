/-
Erdős Problem 64 for cubic planar graphs: BR10's `Repl27Fam` and `Repl27BndA` at every face length `n ≥ 12`
(agent RP27).
-/
module

public import Erdos64.Planar.Top.RP27Repl
public import Erdos64.Planar.Top.BR10Repl
public import Erdos64.Planar.Top.BR10Key

/-!
# The (27,27) replacement at one face length (BR10's mid-size form)

* `p27_repl27Fam`: `BR10.Repl27Fam H n` (BR10 memo 5.1b, eleven fields) for every `n ≥ 12`: the witness of
  `RP27Repl.lean` (`R0` from `cns_exists_reps2`, `D = p27D R0`, `A` = the `T3R'` clusters), with the key fields
  through `BR10.keyOf_eq_of_T`.
* `p27_repl27BndA`: `BR10.Repl27BndA H n (11/6)` for every `n ≥ 12`, given `Exc10`: for EVERY witness, a replacement
  cluster has key 1 and its face lies in a removed key-27 cluster `e ∈ Π_f`; its 3-face is the 3-row of `e` (first
  row of the mirror type, last row of the plain type, by `m2_core`), and the windows of `RP27Bridge.lean` exclude
  the lengths 6 and 9 at the end face of that row.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset Erdos64.Planar HK.S3 HK.S3.Tree HK.S5 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem hk01_eq : tdxKeyT 1 false = hk01 := rfl

/-- The face across a path edge of a cluster is a face of the cluster. -/
theorem nbr_mem_faceSet {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hchk : S1315.rowChkP c.T) (k : ℕ)
    (hk : k + 1 < c.T.path.length) : H.ρ.nbr c.d₀ k ∈ c.faceSet := by
  obtain ⟨r, -, i, i', hii, h1, h2⟩ := hchk ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
  rw [← S1315.row_face_nbr_w c r i i' hii ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl h1 h2]
  exact c.face_dart_mem_faceSet r

open scoped Classical in
/-- **BR10's `Repl27Fam H n`** for every face length `n ≥ 12`. -/
theorem p27_repl27Fam (H : HK.HKData G) (n : ℕ) (h12 : 12 ≤ n) : BR10.Repl27Fam H n := by
  intro d₀ hn
  have h12' : 12 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  obtain ⟨R0, h1, h2, h3⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  obtain ⟨h4, h5, h6, h7⟩ := p27_fam_of H d₀ h12' R0 h1 h3
  refine ⟨R0, p27D R0, (p27D R0).image t3rOf, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨haT, -, -⟩ := t3rOf_spec e (mem_p27D.1 he).2.1
    exact BR10.keyOf_eq_of_T (t3rOf e) le_rfl (by norm_num) (haT.trans hk01_eq.symm)
  · refine (p27_card R0).trans (Finset.card_le_card ?_)
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.1, BR10.keyOf_eq_of_T c (by norm_num) (by norm_num) hc.2.2⟩
  · intro e _ he
    exact BR10.keyOf_eq_of_T e (by norm_num) (by norm_num) (mem_p27D.1 he).2.1
  · intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨heR, heT, -⟩ := mem_p27D.1 he
    obtain ⟨haT, had, haf⟩ := t3rOf_spec e heT
    refine ⟨e, heR, he, ?_, ?_⟩
    · rw [haf, Finset.singleton_subset_iff]
      exact nbr_mem_faceSet e (by rw [heT]; exact rowChk27 true) 0 (by rw [path_len27 e heT]; norm_num)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := (mem_pathVerts_iff' _).1 hx
      rw [haT, hk01_len] at hi
      rw [had]
      exact S12.fvert_mem_pathVerts e i (by rw [path_len27 e heT]; omega)

/-! ### `Repl27BndA` -/

/-- The finite check with the end face before the path a 6-face (the plain orientation of the 3-row). -/
theorem t3r_tab_fin' : ∀ a < 9, a + 3 ≠ 6 → a + 3 ≠ 9 →
    L72.tabR [3] 2 [false, false] [false] 6 (a + 3) ≤ 11 / 6 := by
  decide +kernel

theorem t3r_tab' (X : ℕ) (h3 : 3 ≤ X) (h6 : X ≠ 6) (h9 : X ≠ 9) :
    L72.tabR [3] 2 [false, false] [false] (L72.cl 6) (L72.cl X) ≤ 11 / 6 := by
  have hc : L72.cl 6 = 6 := rfl
  rw [hc]
  have hcl : L72.cl X - 3 < 9 := by unfold L72.cl; omega
  have hcl3 : L72.cl X - 3 + 3 = L72.cl X := by unfold L72.cl; omega
  have h1 := t3r_tab_fin' (L72.cl X - 3) hcl (by rw [hcl3]; unfold L72.cl; omega)
    (by rw [hcl3]; unfold L72.cl; omega)
  rwa [hcl3] at h1

/-- **The bound of a key-1 cluster on the 3-row of a key-27 cluster of `Π_f`** (either orientation of both):
`chf + R10 block weight ≤ 11/6`, given `Exc10`. -/
theorem p27_key1_bnd (H : HK.HKData G) (hE : L72.Exc10 H) (d₀ : G.Dart) (h12 : 12 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (e a : Cluster H (H.ρ.face d₀)) (he : e ∈ PiF H (H.ρ.face d₀)) (me : Bool) (heT : e.T = tdxKeyT 27 me)
    (ma : Bool) (haT : a.T = tdxKeyT 1 ma) (hsub : a.faceSet ⊆ e.faceSet) :
    chf H a + ∑ v ∈ blockV (startOf H d₀ a) a.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      11 / 6 := by
  have hoff : Pair27Off H (H.ρ.faceLen (H.ρ.face d₀)) := Tree.p27_off_all H _
  have hp : a.T.path.length = 2 := by rw [haT]; cases ma <;> decide +kernel
  have hrs : a.T.rowSizes = [3] := by rw [haT]; cases ma <;> decide +kernel
  have hrow : S1315.rowChkP a.T := by rw [haT]; cases ma <;> decide +kernel
  have hel := path_len27 e heT
  -- the face of `a` is a 3-face of `e` across the dart `a.d₀`: a path dart of `e`
  have h3a : H.ρ.faceLen (H.ρ.nbr a.d₀ 0) = 3 := by
    rw [S1315.nbr_len_row a hrow 0 (by omega), hrs]
    rfl
  have hmem : H.ρ.nbr a.d₀ 0 ∈ e.faceSet := hsub (nbr_mem_faceSet a hrow 0 (by omega))
  have hdf : H.ρ.face (H.ρ.fdart a.d₀ 0) = H.ρ.face d₀ := (H.ρ.face_fdart a.d₀ 0).trans a.face_d₀
  obtain ⟨i, hi, hai⟩ := Tree.m2_core e (by omega) hdf hmem (Or.inl h3a)
  have hai' : a.d₀ = H.ρ.fdart e.d₀ i := hai
  have h3e : H.ρ.faceLen (H.ρ.nbr e.d₀ i) = 3 := by
    have e1 : H.ρ.nbr a.d₀ 0 = H.ρ.nbr e.d₀ i := by
      show H.ρ.face (H.ρ.fdart a.d₀ 0).symm = H.ρ.face (H.ρ.fdart e.d₀ i).symm
      rw [hai]
    rw [← e1]
    exact h3a
  have hrow27 := row27 e heT i (by omega)
  rw [h3e] at hrow27
  have hg := L72.i72_gen H hE d₀ (by omega) a [false, false] [false] (by omega) hrow
    (fun j hj => by
      rw [hrs]
      rw [hp] at hj
      obtain rfl : j = 0 := by omega
      decide)
    (fun k hk h => by
      rw [hp] at hk
      exfalso
      interval_cases k <;> simp at h)
    (fun k hk _ h => by
      rw [hp] at hk
      exfalso
      obtain rfl : k = 0 := by omega
      simp at h)
  refine le_trans hg ?_
  have hfL : H.ρ.faceLen (H.ρ.face e.d₀) = H.ρ.faceLen (H.ρ.face d₀) := by rw [e.face_d₀]
  rw [hrs, hp, show (2 : ℕ) - 1 = 1 from rfl]
  cases me
  · -- plain: the 3-row is row 3, so `a.d₀ = fdart e.d₀ 3`
    rw [keyT27_rows_false] at hrow27
    have hi3 : i = 3 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h | h | h | h <;> subst h <;>
        first | rfl | (exfalso; revert hrow27; decide)
    subst hi3
    have hX0 : H.ρ.nbr a.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1) = H.ρ.nbr e.d₀ 2 := by
      show H.ρ.face (H.ρ.fdart a.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm = H.ρ.face (H.ρ.fdart e.d₀ 2).symm
      rw [hai', S12.fdart_fdart', show H.ρ.faceLen (H.ρ.face d₀) - 1 + 3 = 2 + H.ρ.faceLen (H.ρ.face e.d₀) by
        rw [hfL]; omega, H.ρ.fdart_add_faceLen]
    have hXk : H.ρ.nbr a.d₀ 1 = H.ρ.nbr e.d₀ 4 := by
      show H.ρ.face (H.ρ.fdart a.d₀ 1).symm = H.ρ.face (H.ρ.fdart e.d₀ 4).symm
      rw [hai', S12.fdart_fdart'] <;> rfl
    have h6 : H.ρ.faceLen (H.ρ.nbr e.d₀ 2) = 6 := by
      rw [row27 e heT 2 (by norm_num), keyT27_rows_false]
      rfl
    have hne6 := p27_end_ne6 H h12 hoff e he heT
    have hne9 := p27_end_ne9 H h12 hoff e he heT
    rw [hel, show (5 : ℕ) - 1 = 4 from rfl] at hne6 hne9
    rw [hX0, hXk, h6]
    exact t3r_tab' _ (H.three_le_faceLen _) hne6 hne9
  · -- mirror: the 3-row is row 0, so `a.d₀ = e.d₀`
    rw [keyT27_rows_true] at hrow27
    have hi0 : i = 0 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h | h | h | h <;> subst h <;>
        first | rfl | (exfalso; revert hrow27; decide)
    subst hi0
    have had : a.d₀ = e.d₀ := hai'
    have h6 : H.ρ.faceLen (H.ρ.nbr e.d₀ 1) = 6 := by
      rw [row27 e heT 1 (by norm_num), keyT27_rows_true]
      rfl
    rw [had, h6]
    exact t3r_tab _ (H.three_le_faceLen _) (p27_start_ne6 H h12 hoff e he heT)
      (p27_start_ne9 H h12 hoff e he heT)

/-- **BR10's `Repl27BndA H n (11/6)`** for every face length `n ≥ 12`, given `Exc10`. -/
theorem p27_repl27BndA (H : HK.HKData G) (hE : L72.Exc10 H) (n : ℕ) (h12 : 12 ≤ n) :
    BR10.Repl27BndA H n (11 / 6) := by
  intro d₀ hn R0 D A hfam a ha
  subst hn
  obtain ⟨h1, -, -, -, -, -, -, h8, -, h10, h11⟩ := hfam
  obtain ⟨e, heR, heD, hsub, -⟩ := h11 a ha
  obtain ⟨-, -, me, heT⟩ := keyOf_spec e
  obtain ⟨-, -, ma, haT⟩ := keyOf_spec a
  rw [h10 e heR heD] at heT
  rw [h8 a ha] at haT
  exact p27_key1_bnd H hE d₀ h12 e a (h1 e heR) me heT ma haT hsub

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.p27_repl27Fam
#print axioms Erdos64.Planar.Top.RP27.p27_key1_bnd
#print axioms Erdos64.Planar.Top.RP27.p27_repl27BndA
