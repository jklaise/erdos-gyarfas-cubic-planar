/-
Erdős Problem 64 for cubic planar graphs: the MAX record (class 0, pattern 34 `[(-3,6), (-2,3), (-1,9)]`) of the
size-17 certificates (agent MAX9, 2026-12-11). 91 records (run 109). Forward orientation only (class 0 is
palindromic). The mirror of R10F's pair (0, 33): the 6-face and the 3-face before the gap 9-face form a cluster of type
`hk11.mirror` (`cluster63_at`); with the 9-face and the S3a face it lies in a cluster of type `hk20.mirror`
(`x20t_cl`), whose face set strictly contains the face set of the S3a cluster. Same proof as R10F's `max_c0p26`
(`R10FMax0p26.lean`) with these two lemmas.
-/
module

public import Erdos64.Planar.Top.R10FMax0p25
public import Erdos64.Planar.Top.MX9Cl63
public import Erdos64.Planar.Top.MX9X20T

/-!
# MAX pair (0, 34)

`max_c0p34`: no live normalised arrangement fires the MAX record `22 s 34` at a slot `s` of class 0.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX pair (0, 34): class 0 (S3a, key 1), pattern `[(-3,6), (-2,3), (-1,9)]`**, forward orientation
(normalised arrangements). -/
theorem max_c0p34 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) (hN : Normal a) {s : ℕ} (hc0 : a.cls.getD s 99 = 0)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 34 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc0 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hori : a.ori.getD s true = true := hN s hs (by rw [hc0]; decide)
  have hk : keyOf c = 1 := key_class0 c (hclass.trans hc0)
  have hmem : ∀ e, e = (5, 6) ∨ e = (6, 3) ∨ e = (7, 9) → e ∈ (maxPats (a.cls.getD s 99)).getD 34 [] := by
    intro e he
    rw [hc0]
    rcases he with rfl | rfl | rfl <;> decide
  have hm6 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 5 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 5) % 17) = 6 :=
    maxKill_pat h hslot (5, 6) (hmem _ (Or.inl rfl))
  have hm3 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 6 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 6) % 17) = 3 :=
    maxKill_pat h hslot (6, 3) (hmem _ (Or.inr (Or.inl rfl)))
  have hm9 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 7 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 7) % 17) = 9 :=
    maxKill_pat h hslot (7, 9) (hmem _ (Or.inr (Or.inr rfl)))
  rw [hori, if_pos (show true = true from rfl)] at hm6 hm3 hm9
  have hj6 := hword ((spos a.cls a.gl s + 5 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm6]; norm_num)
  have hj3 := hword ((spos a.cls a.gl s + 6 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm3]; norm_num)
  have hj9 := hword ((spos a.cls a.gl s + 7 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm9]; norm_num)
  rw [hm6] at hj6
  rw [hm3] at hj3
  rw [hm9] at hj9
  -- the `(6,3)` cluster of the previous slot
  have h6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 14)) 0) = 6 := by
    rw [nbr_fdart, nbr_congr H D (a := 0 + (r + spos a.cls a.gl s + 14)) (b := r + (spos a.cls a.gl s + 5 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj6
  have h3' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 14)) 1) = 3 := by
    rw [nbr_fdart, nbr_congr H D (a := 1 + (r + spos a.cls a.gl s + 14)) (b := r + (spos a.cls a.gl s + 6 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj3
  obtain ⟨c2, hT2, hd2, -⟩ := Max9.cluster63_at H (H.ρ.fdart D (r + spos a.cls a.gl s + 14))
    (H.ρ.face_fdart D _) h6' h3'
  have hT2' : c2.T = Tree.tdxKeyT 11 true := by
    rw [hT2]
    rfl
  -- the S3a face, a 3-face
  have hS3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 := by
    have hk17 : keyOf c ∈ keys17 := by rw [hk]; decide
    have hT := mirOf_spec c
    rw [hk] at hT
    have hpl : 0 + 1 < c.T.path.length := by
      rw [hT]
      generalize mirOf c = m
      cases m <;> decide
    rw [nbr_len_row17 c hk17 0 hpl, hT]
    generalize mirOf c = m
    cases m <;> decide
  have hS : H.ρ.nbr c2.d₀ 3 = H.ρ.nbr c.d₀ 0 := by
    rw [hd2, hd0, nbr_fdart, nbr_fdart]
    exact nbr_congr H D (by rw [h17]; omega)
  have hX9 : H.ρ.faceLen (H.ρ.nbr c2.d₀ 2) = 9 := by
    rw [hd2, nbr_fdart, nbr_congr H D (a := 2 + (r + spos a.cls a.gl s + 14))
      (b := r + (spos a.cls a.gl s + 7 + 9) % 17) (by rw [h17]; omega)]
    exact hj9
  have hT3 : H.ρ.faceLen (H.ρ.nbr c2.d₀ 3) = 3 := by
    rw [hS]
    exact hS3
  obtain ⟨c', hin3, hin9⟩ := Max9.x20t_cl H c2 (by omega) hT2' hX9 hT3
  -- the face set of the S3a cluster lies strictly in that of `c'`
  have hfs := key1_faceSet c hk
  have hsub : c.faceSet ⊆ c'.faceSet := by
    rw [hfs, Finset.singleton_subset_iff, ← hS]
    exact hin3
  have hne : c.faceSet ≠ c'.faceSet := by
    intro he
    rw [← he, hfs, Finset.mem_singleton] at hin9
    have h' := congrArg H.ρ.faceLen hin9
    rw [hX9, hS3] at h'
    omega
  exact not_ssubset_of_mem_piF hc (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c0p34
