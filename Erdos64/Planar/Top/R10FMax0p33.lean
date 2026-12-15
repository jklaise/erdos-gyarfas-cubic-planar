/-
Erdős Problem 64 for cubic planar graphs: the MAX record (class 0, pattern 33 `[(1,9), (2,3), (3,6)]`) of the size-17
certificates (agent R10F, 2026-12-10). 486 records (run 109). Forward orientation only (class 0 is palindromic). The
3-face and the 6-face after the gap 9-face form a cluster of type `hk11` (`r10f_cluster36_at`); with the 9-face and
the S3a face it lies in a cluster of type `hk20` (`r10f_x20_cl`), whose face set strictly contains the face set of
the S3a cluster.
-/
module

public import Erdos64.Planar.Top.R10FMax0p25
public import Erdos64.Planar.Top.R10FCl36
public import Erdos64.Planar.Top.R10FX20Cl2

/-!
# MAX pair (0, 33)

`max_c0p33`: no live normalised arrangement fires the MAX record `22 s 33` at a slot `s` of class 0.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **MAX pair (0, 33): class 0 (S3a, key 1), pattern `[(1,9), (2,3), (3,6)]`**, forward orientation (normalised
arrangements). -/
theorem max_c0p33 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hL : Live H D R a) (hN : Normal a) {s : ℕ} (hc0 : a.cls.getD s 99 = 0)
    (h : maxKill (slots a.cls a.ori a.gl 0) a.word s 33 = true) : False := by
  have hs : s < a.cls.length := slot_lt hc0 (by decide)
  obtain ⟨r, c, hc, h17, hclass, hmir, hd0, hslot, hword⟩ := live_slot hL hs
  have hori : a.ori.getD s true = true := hN s hs (by rw [hc0]; decide)
  have hk : keyOf c = 1 := key_class0 c (hclass.trans hc0)
  have hmem : ∀ e, e = (9, 9) ∨ e = (10, 3) ∨ e = (11, 6) → e ∈ (maxPats (a.cls.getD s 99)).getD 33 [] := by
    intro e he
    rw [hc0]
    rcases he with rfl | rfl | rfl <;> decide
  have hm9 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 9 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 9) % 17) = 9 :=
    maxKill_pat h hslot (9, 9) (hmem _ (Or.inl rfl))
  have hm3 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 10 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 10) % 17) = 3 :=
    maxKill_pat h hslot (10, 3) (hmem _ (Or.inr (Or.inl rfl)))
  have hm6 : getW a.word (if a.ori.getD s true then (spos a.cls a.gl s + 11 + 9) % 17
      else (spos a.cls a.gl s + (chainOf (a.cls.getD s 99)).length + 24 - 11) % 17) = 6 :=
    maxKill_pat h hslot (11, 6) (hmem _ (Or.inr (Or.inr rfl)))
  rw [hori, if_pos (show true = true from rfl)] at hm9 hm3 hm6
  have hj9 := hword ((spos a.cls a.gl s + 9 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm9]; norm_num)
  have hj3 := hword ((spos a.cls a.gl s + 10 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm3]; norm_num)
  have hj6 := hword ((spos a.cls a.gl s + 11 + 9) % 17) (Nat.mod_lt _ (by norm_num)) (by rw [hm6]; norm_num)
  rw [hm9] at hj9
  rw [hm3] at hj3
  rw [hm6] at hj6
  -- the `(3,6)` cluster of the next slot
  have h3' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 2)) 0) = 3 := by
    rw [nbr_fdart, nbr_congr H D (a := 0 + (r + spos a.cls a.gl s + 2)) (b := r + (spos a.cls a.gl s + 10 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj3
  have h6' : H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r + spos a.cls a.gl s + 2)) 1) = 6 := by
    rw [nbr_fdart, nbr_congr H D (a := 1 + (r + spos a.cls a.gl s + 2)) (b := r + (spos a.cls a.gl s + 11 + 9) % 17)
      (by rw [h17]; omega)]
    exact hj6
  obtain ⟨c2, hT2, hd2, -⟩ := Max17.r10f_cluster36_at H (H.ρ.fdart D (r + spos a.cls a.gl s + 2))
    (H.ρ.face_fdart D _) h3' h6'
  have hT2' : c2.T = Tree.tdxKeyT 11 false := by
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
  have hS : H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 2) = H.ρ.nbr c.d₀ 0 := by
    rw [hd2, hd0, nbr_fdart, nbr_fdart, h17]
    exact nbr_congr H D (by rw [h17]; omega)
  have hX9 : H.ρ.faceLen (H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 1)) = 9 := by
    rw [hd2, h17, nbr_fdart, nbr_congr H D (a := 17 - 1 + (r + spos a.cls a.gl s + 2))
      (b := r + (spos a.cls a.gl s + 9 + 9) % 17) (by rw [h17]; omega)]
    exact hj9
  have hT3 : H.ρ.faceLen (H.ρ.nbr c2.d₀ (H.ρ.faceLen (H.ρ.face D) - 2)) = 3 := by
    rw [hS]
    exact hS3
  obtain ⟨c', hin3, hin9⟩ := Max17.r10f_x20_cl H c2 (by omega) hT2' hX9 hT3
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

#print axioms Erdos64.Planar.Top.R10F.Arr17C.max_c0p33
