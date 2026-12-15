/-
Erdős Problem 64 for cubic planar graphs: the leaf h234 under shortening (Track TDX, Tier A).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortT1Full
public import Erdos64.Planar.HK.S3.TdxShortH23

/-!
# The leaf h234 under shortening

`tdx_t234Chk_transfer`: the check `t234Chk` (HK 2.3 (4), `LeafItems.lean`) on the shortened pair and the shortened
state, with three cluster faces, gives the same check on the real pair and the real state, for the decided real
label of the shortened label. The three labels read on the three faces have the same shortened label, so they are
one real label (`shortLab_inj_D`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {used : ℕ → Bool}

/-- `labAtF` on a cluster face: a shortened label at a position is the image of a decided real label there. -/
theorem tdx_labAtF_short (P : Pair) (st : State) {i p x' : ℕ} (hi : i ≠ 0)
    (h : labAtF (shortPair used P) (shortState used P.L st) i p x' = true) :
    ∃ x, shortLab used P.L x = x' ∧ x ∈ st.map Prod.snd ∧ labAtF P st i p x = true := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  cases hfc : (faceList P)[n + 1]? with
  | none =>
    have hfe : faceEntry (shortPair used P) (n + 1) = none := by
      unfold faceEntry
      rw [faceList_short_succ, hfc]
    unfold labAtF at h
    rw [hfe] at h
    simp at h
  | some fc =>
    obtain ⟨s, F⟩ := fc
    have hs : s ≠ 0 := faceList_side_ne0 hfc
    have hfe : faceEntry (shortPair used P) (n + 1) = some (s, F) := by
      unfold faceEntry
      rw [faceList_short_succ, hfc]
    have hfe' : faceEntry P (n + 1) = some (s, F) := hfc
    have h1 : (labFace (shortState used P.L st) (s, F))[p]? = some (some x') := by
      unfold labAtF at h
      rw [hfe] at h
      simpa using h
    rw [labFace_shortState P.L st hs F, List.getElem?_map] at h1
    cases hA : (labFace st (s, F))[p]? with
    | none =>
      rw [hA] at h1
      simp at h1
    | some oa =>
      cases oa with
      | none =>
        rw [hA] at h1
        simp at h1
      | some a =>
        rw [hA] at h1
        have ha : shortLab used P.L a = x' := by simpa using h1
        refine ⟨a, ha, tdx_entry_mem hs hA, ?_⟩
        unfold labAtF
        rw [hfe']
        simpa using hA

/-- **Transfer of `t234Chk`.** On three cluster faces, the shortened check gives the real check for one decided
real label. -/
theorem tdx_t234Chk_transfer (P : Pair) (st : State) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {x' i1 p1 i2 p2 i3 p3 : ℕ} (h1 : i1 ≠ 0) (h2 : i2 ≠ 0) (h3 : i3 ≠ 0)
    (h : t234Chk (shortPair used P) (shortState used P.L st) x' i1 p1 i2 p2 i3 p3 = true) :
    ∃ x, t234Chk P st x i1 p1 i2 p2 i3 p3 = true := by
  unfold t234Chk at h
  rw [tdx_faceLenP_short P h1, tdx_faceLenP_short P h2, tdx_faceLenP_short P h3] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hl1, hl2⟩, hl3⟩, hx1⟩, hx2⟩, hx3⟩ := h
  obtain ⟨a1, ha1, hm1, hr1⟩ := tdx_labAtF_short P st h1 hx1
  obtain ⟨a2, ha2, hm2, hr2⟩ := tdx_labAtF_short P st h2 hx2
  obtain ⟨a3, ha3, hm3, hr3⟩ := tdx_labAtF_short P st h3 hx3
  have e12 : a2 = a1 :=
    shortLab_inj_D (L := P.L) (tdx_used_of_mem hD hm2) (tdx_used_of_mem hD hm1) (by rw [ha1, ha2])
  have e13 : a3 = a1 :=
    shortLab_inj_D (L := P.L) (tdx_used_of_mem hD hm3) (tdx_used_of_mem hD hm1) (by rw [ha1, ha3])
  rw [e12] at hr2
  rw [e13] at hr3
  refine ⟨a1, ?_⟩
  unfold t234Chk
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hl1, hl2⟩, hl3⟩, hr1⟩, hr2⟩, hr3⟩

/-- The field `h234` of the leaf transfers: HK 2.3 (4) through the shortening. -/
theorem tdx_h234_field {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) :
    ∀ (st : State) (x i1 p1 i2 p2 i3 p3 : ℕ), Good Rl st →
      (∀ e ∈ st, e.2 < P.L → used e.2 = true) → (i1 != 0 && i2 != 0 && i3 != 0) = true →
      t234Chk (shortPair used P) (shortState used P.L st) x i1 p1 i2 p2 i3 p3 = true → False := by
  intro st x i1 p1 i2 p2 i3 p3 hG hD hne h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
  obtain ⟨⟨h1, h2⟩, h3⟩ := hne
  obtain ⟨y, hy⟩ := tdx_t234Chk_transfer P st hD h1 h2 h3 h
  exact t234_sound Rl hI hG hy

#print axioms tdx_h234_field

end Erdos64.Planar.HK.S3.Tree.Shorten
