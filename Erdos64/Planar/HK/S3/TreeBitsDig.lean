/-
Erdős Problem 64 for cubic planar graphs: digit lemmas for the bitmask checker (Track S3T).

Layer one of the equality proof of `chkTopB` and `chkTop`. The digit `dig b S k` is `S / b ^ k % b`.
The lemmas say how adding `d * b ^ k` changes the digits of `S`, when the digit `k` of `S` is zero.
-/
module

public import Erdos64.Planar.HK.S3.TreeBits

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

theorem pow_split_le {b k j : ℕ} (hkj : k ≤ j) : b ^ j = b ^ k * b ^ (j - k) := by
  rw [← pow_add]
  congr 1
  omega

/-- Adding `d * b ^ k` sets digit `k`, when that digit was zero. -/
theorem dig_self {b S k d : ℕ} (hb : 0 < b) (h0 : dig b S k = 0) (hd : d < b) :
    dig b (S + d * b ^ k) k = d := by
  unfold dig at *
  have hP : 0 < b ^ k := pow_pos hb k
  rw [Nat.add_mul_div_right _ _ hP, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]

/-- Adding `d * b ^ k` does not change a digit below `k`. -/
theorem dig_lt {b S d j k : ℕ} (hb : 2 ≤ b) (hjk : j < k) :
    dig b (S + d * b ^ k) j = dig b S j := by
  unfold dig
  have hk : b ^ k = b ^ j * b ^ (k - j) := pow_split_le hjk.le
  rw [hk]
  have hPj : 0 < b ^ j := pow_pos (by omega) j
  have e : S + d * (b ^ j * b ^ (k - j)) = S + (d * b ^ (k - j)) * b ^ j := by
    rw [Nat.mul_comm (b ^ j) (b ^ (k - j)), ← Nat.mul_assoc]
  rw [e, Nat.add_mul_div_right _ _ hPj]
  have hdvd : b ∣ d * b ^ (k - j) := Dvd.dvd.mul_left (dvd_pow_self b (by omega)) d
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, Nat.add_mul_mod_self_left]

/-- The remainder of `S` modulo `b ^ k * b` is below `b ^ k`, when digit `k` of `S` is zero. -/
theorem mod_succ_lt {b S k : ℕ} (hb : 0 < b) (h0 : dig b S k = 0) :
    S % (b ^ k * b) < b ^ k := by
  unfold dig at h0
  have hP : 0 < b ^ k := pow_pos hb k
  have h1 : b ^ k * (S / b ^ k) + S % b ^ k = S := Nat.div_add_mod S (b ^ k)
  have h2 : b * (S / b ^ k / b) + S / b ^ k % b = S / b ^ k := Nat.div_add_mod (S / b ^ k) b
  rw [h0, add_zero] at h2
  have e1 : b ^ k * b * (S / b ^ k / b) = b ^ k * (S / b ^ k) := by
    rw [mul_assoc, h2]
  have hr : S % b ^ k < b ^ k := Nat.mod_lt _ hP
  have hS : S = S % b ^ k + b ^ k * b * (S / b ^ k / b) := by
    rw [e1]
    omega
  have hmod : S % (b ^ k * b) = S % b ^ k := by
    have hS' : S % (b ^ k * b) = (S % b ^ k + b ^ k * b * (S / b ^ k / b)) % (b ^ k * b) := by
      rw [← hS]
    rw [hS', Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have : b ^ k ≤ b ^ k * b := Nat.le_mul_of_pos_right _ hb
    omega
  rw [hmod]
  exact hr

/-- Adding `d * b ^ k` (with digit `k` zero, `d < b`) does not carry past digit `k`. -/
theorem div_succ_add {b S k d : ℕ} (hb : 0 < b) (h0 : dig b S k = 0) (hd : d < b) :
    (S + d * b ^ k) / (b ^ k * b) = S / (b ^ k * b) := by
  have hR := mod_succ_lt hb h0
  have hP : 0 < b ^ k := pow_pos hb k
  have hPb : 0 < b ^ k * b := Nat.mul_pos hP hb
  have h1 := Nat.div_add_mod S (b ^ k * b)
  have hbound : S % (b ^ k * b) + d * b ^ k < b ^ k * b := by
    have hdb : (d + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ (by omega)
    have hexp : (d + 1) * b ^ k = d * b ^ k + b ^ k := by rw [Nat.add_mul, Nat.one_mul]
    have hcomm : b * b ^ k = b ^ k * b := Nat.mul_comm b (b ^ k)
    omega
  have hS : S + d * b ^ k = (b ^ k * b) * (S / (b ^ k * b)) + (S % (b ^ k * b) + d * b ^ k) := by
    omega
  rw [hS, Nat.mul_add_div hPb, Nat.div_eq_of_lt hbound]
  simp

/-- Adding `d * b ^ k` (with digit `k` zero) leaves every digit above `k` unchanged. -/
theorem dig_gt {b S d j k : ℕ} (hb : 0 < b) (hkj : k < j) (h0 : dig b S k = 0) (hd : d < b) :
    dig b (S + d * b ^ k) j = dig b S j := by
  unfold dig
  have hj : b ^ j = (b ^ k * b) * b ^ (j - (k + 1)) := by
    rw [← Nat.pow_succ, ← pow_add]
    congr 1
    omega
  rw [hj]
  have hA := Nat.div_div_eq_div_mul (S + d * b ^ k) (b ^ k * b) (b ^ (j - (k + 1)))
  have hB := Nat.div_div_eq_div_mul S (b ^ k * b) (b ^ (j - (k + 1)))
  rw [← hA, ← hB, div_succ_add hb h0 hd]

theorem dig_zero_of_hasBit_false {U ℓ : ℕ} (h : hasBit U ℓ = false) : dig 2 U ℓ = 0 := by
  unfold hasBit at h
  have hlt : dig 2 U ℓ < 2 := Nat.mod_lt _ (by decide)
  rcases (show dig 2 U ℓ = 0 ∨ dig 2 U ℓ = 1 by omega) with e | e
  · exact e
  · rw [e] at h
    simp at h

/-- Field `k` after storing `ℓ` at `k`. -/
theorem fld_setFld_self {S k ℓ : ℕ} (h0 : fld S k = 0) (hℓ : ℓ < 255) :
    fld (setFld S k ℓ) k = ℓ + 1 := by
  unfold fld setFld at *
  exact dig_self (by decide) h0 (by omega)

/-- Other fields are unchanged by storing at `k`, when field `k` was zero. -/
theorem fld_setFld_ne {S k ℓ j : ℕ} (hjk : j ≠ k) (h0 : fld S k = 0) (hℓ : ℓ < 255) :
    fld (setFld S k ℓ) j = fld S j := by
  unfold fld setFld at *
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · exact dig_lt (by decide) h
  · exact dig_gt (by decide) h h0 (by omega)

theorem fld_lt (S k : ℕ) : fld S k < 256 := Nat.mod_lt _ (by decide)

/-- Storing the label `ℓ` (not yet in `U`) makes `ℓ` a member. -/
theorem hasBit_addBit_self {U ℓ : ℕ} (h : hasBit U ℓ = false) :
    hasBit (addBit U ℓ) ℓ = true := by
  have h0 := dig_zero_of_hasBit_false h
  have := dig_self (b := 2) (S := U) (k := ℓ) (d := 1) (by decide) h0 (by decide)
  unfold hasBit addBit
  rw [show U + 2 ^ ℓ = U + 1 * 2 ^ ℓ by rw [Nat.one_mul], this]
  rfl

/-- Storing `ℓ` leaves the other memberships unchanged. -/
theorem hasBit_addBit_ne {U ℓ j : ℕ} (h : hasBit U ℓ = false) (hj : j ≠ ℓ) :
    hasBit (addBit U ℓ) j = hasBit U j := by
  have h0 := dig_zero_of_hasBit_false h
  unfold hasBit addBit
  rw [show U + 2 ^ ℓ = U + 1 * 2 ^ ℓ by rw [Nat.one_mul]]
  rcases Nat.lt_or_gt_of_ne hj with hl | hg
  · rw [dig_lt (b := 2) (S := U) (d := 1) (j := j) (k := ℓ) (by decide) hl]
  · rw [dig_gt (b := 2) (S := U) (d := 1) (j := j) (k := ℓ) (by decide) hg h0 (by decide)]

end Erdos64.Planar.HK.S3.Tree
