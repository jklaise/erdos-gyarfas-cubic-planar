/-
Erdős Problem 64 for cubic planar graphs: the named input `Exc10` and the even-split weight of a block
(agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.CnsLarge

/-!
# `Exc10` and the R10 weight of a block

`CnsI72 H d₀ c` (`Top/CnsLarge.lean`) adds to `chf H c` the even-split R10 weights `r10Split` over the block of
positions of the path of `c`. The weight of a position is half the R10 receipt across each of the two edges of `f`
at it. An R10 receipt is non-zero only across a dart of a face of length `10` (`r10_ne_zero`). So, when no face
across an inner path edge has length `10` (true for all 72 types: their rows have lengths 3, 5, 6, 9), only the two
faces across the edges of `f` just before and just after the path can contribute, each by half its receipt.

* `Exc10` (named input, size-10 content): every face of length `10` has R10 excess at most `1/3`.
* `wv x`: `1/6` if `x = 10`, else `0`.
* `block_le`: the block weight is at most `wv |X0| + wv |Xk|`, where `X0 = nbr c.d₀ (|f| - 1)` and
  `Xk = nbr c.d₀ (|P| - 1)` are the faces across the edges of `f` before and after the path.
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input `Exc10`** (the size-10 content of the leaf analysis; R10D report sections 6 and 9, PK17
leaf scan; OPEN in Lean). Every face of length `10` has R10 excess `r10Exc` at most `1/3`. It speaks only about
faces of length `10`. It is not `R10ExcLe` (which bounds the excess of every face, also of the faces of length at
least `72`, whose bound uses I-72). -/
def Exc10 (H : HK.HKData G) : Prop := ∀ f : H.ρ.Face, H.ρ.faceLen f = 10 → r10Exc H f ≤ 1 / 3

/-- The end weight bound for a face of length `x`: `1/6` if `x = 10`, else `0`. -/
def wv (x : ℕ) : ℚ := if x = 10 then 1 / 6 else 0

theorem wv_nonneg (x : ℕ) : 0 ≤ wv x := by
  unfold wv
  split_ifs <;> norm_num

/-- Half an R10 amount is at most the end weight of the sending face (given `Exc10`). -/
theorem r10_half_le_wv (H : HK.HKData G) (hE : Exc10 H) (d : G.Dart) :
    r10 H d / 2 ≤ wv (H.ρ.faceLen (H.ρ.face d)) := by
  by_cases h0 : r10 H d = 0
  · rw [h0]
    have := wv_nonneg (H.ρ.faceLen (H.ρ.face d))
    linarith
  · have h10 : H.ρ.faceLen (H.ρ.face d) = 10 := (r10_ne_zero H h0).1
    have h1 := r10_le_exc H d
    have h2 := hE _ h10
    unfold wv
    rw [if_pos h10]
    linarith

/-- An R10 amount across a dart of a face of length other than `10` is zero. -/
theorem r10_zero_of_len (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) ≠ 10) :
    r10 H d = 0 := by
  by_contra h0
  exact h (r10_ne_zero H h0).1

/-- The weight of the position `startOf c + t`, written with the darts of `c`. -/
theorem r10Split_block (H : HK.HKData G) (d₀ : G.Dart) (c : Cluster H (H.ρ.face d₀)) (t : ℕ) :
    r10Split H d₀ ((startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) =
      (r10 H (H.ρ.fdart c.d₀ t).symm +
        r10 H (H.ρ.fdart c.d₀ (t + (H.ρ.faceLen (H.ρ.face d₀) - 1))).symm) / 2 := by
  have hs : H.ρ.fdart d₀ (startOf H d₀ c) = c.d₀ := (startOf_spec H d₀ c).2
  have e1 : H.ρ.fdart d₀ ((startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) = H.ρ.fdart c.d₀ t :=
    fdart_block H d₀ hs t
  have e2 : H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1 +
      (startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) =
      H.ρ.fdart c.d₀ (t + (H.ρ.faceLen (H.ρ.face d₀) - 1)) := by
    rw [Nat.add_comm (H.ρ.faceLen (H.ρ.face d₀) - 1), ← fdart_fdart_face, e1, fdart_fdart_face]
  unfold r10Split
  rw [e1, e2]

/-- **The block weight** is at most the end weights of the faces across the edges of `f` just before and just
after the path, when no face across an inner path edge has length `10` (given `Exc10`). -/
theorem block_le (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart) (c : Cluster H (H.ρ.face d₀))
    (hp : 1 ≤ c.T.path.length) (hn : 1 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (hin : ∀ k, k + 1 < c.T.path.length → H.ρ.faceLen (H.ρ.nbr c.d₀ k) ≠ 10) :
    ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      wv (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1))) +
        wv (H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1))) := by
  have hcf : H.ρ.face c.d₀ = H.ρ.face d₀ := c.face_d₀
  -- the image sum is at most the sum over the positions
  have h1 : ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ v ≤
      ∑ t ∈ range c.T.path.length,
        r10Split H d₀ ((startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) := by
    unfold blockV
    exact Finset.sum_image_le_of_nonneg (fun v _ => cns_r10Split_nonneg H d₀ v)
  -- each position: only the last edge and the edge before the path count
  have h2 : ∀ t ∈ range c.T.path.length,
      r10Split H d₀ ((startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) =
        (if t = c.T.path.length - 1 then r10 H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm / 2 else 0) +
        (if t = 0 then r10 H (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm / 2 else 0) := by
    intro t ht
    have ht' : t < c.T.path.length := Finset.mem_range.1 ht
    rw [r10Split_block H d₀ c t]
    have ha : t ≠ c.T.path.length - 1 → r10 H (H.ρ.fdart c.d₀ t).symm = 0 := by
      intro hne
      apply r10_zero_of_len
      exact hin t (by omega)
    have hb : t ≠ 0 → r10 H (H.ρ.fdart c.d₀ (t + (H.ρ.faceLen (H.ρ.face d₀) - 1))).symm = 0 := by
      intro hne
      obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      have e : H.ρ.fdart c.d₀ (j + 1 + (H.ρ.faceLen (H.ρ.face d₀) - 1)) = H.ρ.fdart c.d₀ j := by
        rw [show j + 1 + (H.ρ.faceLen (H.ρ.face d₀) - 1) = j + H.ρ.faceLen (H.ρ.face c.d₀) by
          rw [hcf]; omega]
        exact H.ρ.fdart_add_faceLen c.d₀ j
      rw [e]
      apply r10_zero_of_len
      exact hin j (by omega)
    by_cases hl : t = c.T.path.length - 1
    · by_cases h0 : t = 0
      · rw [if_pos hl, if_pos h0]
        have e1 : t = c.T.path.length - 1 := hl
        rw [← e1, h0, Nat.zero_add]
        ring
      · rw [if_pos hl, if_neg h0, hb h0, ← hl]
        ring
    · by_cases h0 : t = 0
      · rw [if_neg hl, if_pos h0, ha hl, h0, Nat.zero_add]
        ring
      · rw [if_neg hl, if_neg h0, ha hl, hb h0]
        ring
  have h3 : ∑ t ∈ range c.T.path.length,
      r10Split H d₀ ((startOf H d₀ c + t) % H.ρ.faceLen (H.ρ.face d₀)) =
      r10 H (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm / 2 +
        r10 H (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm / 2 := by
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega))]
  have h4 := r10_half_le_wv H hE (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
  have h5 := r10_half_le_wv H hE (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm
  have e4 : H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm = H.ρ.nbr c.d₀ (c.T.path.length - 1) := rfl
  have e5 : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)).symm =
      H.ρ.nbr c.d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1) := rfl
  rw [e4] at h4
  rw [e5] at h5
  linarith

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.r10_half_le_wv
#print axioms Erdos64.Planar.Top.L72.r10Split_block
#print axioms Erdos64.Planar.Top.L72.block_le
