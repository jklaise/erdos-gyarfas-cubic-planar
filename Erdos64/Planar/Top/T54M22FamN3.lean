/-
Erdős Problem 64 for cubic planar graphs: the block of a run object of the FAM kill (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M22FamN2b

/-!
# The block of a run object

`obj_run`: an eligible run at `a` of length `b` with boundary `bd` (`2 b ≤ bd`) gives a block at the dart
`fdart D (r0 + t)` with `s = (a + 17 - t) % 17`, `p = b + 1`, value `bd - 2 b`, and its path on the run faces.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sumF_congr (H : HK.HKData G) (D1 D2 : G.Dart) (i1 i2 : ℕ) : ∀ n,
    (∀ k < n, H.ρ.faceLen (H.ρ.nbr D1 (i1 + k)) = H.ρ.faceLen (H.ρ.nbr D2 (i2 + k))) →
    sumF H D1 i1 n = sumF H D2 i2 n
  | 0, _ => rfl
  | n + 1, h => by
    show sumF H D1 i1 n + H.ρ.faceLen (H.ρ.nbr D1 (i1 + n)) = sumF H D2 i2 n + H.ρ.faceLen (H.ρ.nbr D2 (i2 + n))
    rw [sumF_congr H D1 D2 i1 i2 n (fun k hk => h k (by omega)), h n (by omega)]

/-- **The block of a run object.** -/
theorem obj_run (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (r0 : ℕ)
    (sl : List R10F.Arr17C.Slot) (w : ℕ) (hW : WordOK H D r0 w) (hS : SlotOK H D r0 sl w) (t a b bd : ℕ)
    (ht : t < 17)
    (hb : R10F.Arr17C.runBnd sl w a b = some bd) (h2b : 2 * b ≤ bd) :
    ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (a + 17 - t) % 17 ∧ B.p = b + 1 ∧
      B.W.length - B.p = bd - 2 * b ∧
      ∀ x ∈ B.W, ∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k) := by
  obtain ⟨hb2, hb15, hkn, hpair, hbd⟩ := runBnd_facts hb
  have hf2 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D (r0 + t))) = 17 := by rw [H.ρ.face_fdart]; exact hf
  have htr : ∀ k, H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17 + k) = H.ρ.nbr D (r0 + (a + k) % 17) :=
    fun k => nbr_rebase H D hf r0 t _ _ (by omega)
  have htr2 : ∀ k, H.ρ.nbr D (r0 + (a + k) % 17) = H.ρ.nbr D (r0 + a + k) := by
    intro k
    rw [← nbr_mod17 H D hf (r0 + (a + k) % 17), ← nbr_mod17 H D hf (r0 + a + k)]
    congr 1
    omega
  have hlen : ∀ k < b, H.ρ.faceLen (H.ρ.nbr D (r0 + (a + k) % 17)) = getW w ((a + k) % 17) :=
    fun k hk => (hW _ (hkn k hk)).2
  set t3 : ℕ → Bool := fun k => decide (1 ≤ k) && decide (k + 1 < b) && R10F.Arr17C.is3 sl w ((a + k) % 17)
    with ht3def
  have ht3 : ∀ k, t3 k = true → 1 ≤ k ∧ k + 1 < b ∧
      H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17 + k)) = 3 := by
    intro k hk
    simp only [ht3def, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    refine ⟨hk1, hk2, ?_⟩
    rw [htr, hlen k (by omega)]
    exact is3_getW hk3
  have hnorm : ∀ k < b, H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17 + k) ∉ H.exc := by
    intro k hk
    rw [htr]
    refine H.normal_of_faceLen_le ?_
    rw [hlen k hk]
    have := getW_le w ((a + k) % 17)
    omega
  have hna : ∀ x y, x + 2 ≤ y → y < b → (y = x + 2 ∧ t3 (x + 1) = true) ∨
      ¬ H.FaceAdj (H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17 + x))
        (H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17 + y)) := by
    intro x y hxy hy
    rcases hpair x y (by omega) hy hxy with ⟨hy2, h3⟩ | hc
    · refine Or.inl ⟨hy2, ?_⟩
      simp only [ht3def, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, h3⟩
    · right
      rw [htr, htr]
      exact cna_nadj H D hf r0 sl w hW hS _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hc
  have hfold := foldl_sumF H D r0 a w b (fun k hk => by rw [← htr2 k]; exact hlen k hk)
  have hcong : sumF H D (r0 + a) b = sumF H (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17) b :=
    sumF_congr H _ _ _ _ b (fun k _ => by rw [htr, htr2])
  have hcnt := filter_len_cnt3 t3 b
  have hsum : bd + 2 * (b - 1) + 2 * cnt3 t3 b = sumF H (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17) b := by
    rw [← hcong, ← hfold, ← hcnt]
    omega
  obtain ⟨W, hok, hWl, hWv⟩ := runBlk H (H.ρ.fdart D (r0 + t)) hf2 ((a + 17 - t) % 17) b hb2 hb15 t3 ht3 hnorm hna
    bd hsum h2b
  refine ⟨⟨(a + 17 - t) % 17, b + 1, W⟩, hok, rfl, rfl, ?_, fun x hx => ?_⟩
  · show W.length - (b + 1) = bd - 2 * b
    omega
  · obtain ⟨k, hk, hxk⟩ := hWv x hx
    refine ⟨(a + 17 - t) % 17 + k, ?_, hxk⟩
    rw [List.mem_range'_1]
    show (a + 17 - t) % 17 ≤ (a + 17 - t) % 17 + k ∧ (a + 17 - t) % 17 + k < (a + 17 - t) % 17 + (b + 1 - 1)
    omega

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.obj_run
