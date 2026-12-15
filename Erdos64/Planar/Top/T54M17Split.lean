/-
Erdős Problem 64 for cubic planar graphs: the point list at 17 split into the IP (arithmetic) and the rows (agent T54M,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17Eng
public import Erdos64.Planar.Top.T54M17IPData

/-!
# The point list at 17: the IP and the rows

* `vars17`, `keyOfVar`: the 39 IP variables (the 23 class codes, `100 + k` for the 16 keys without a class code) and
  their keys; `v17_facts`: the variable of a cluster is one of them, with the key of the cluster.
* `IP17` (named input, arithmetic, no graph; R10F's P1): every vector `x` over `vars17` with capacity at most 17,
  Form C and total above 13 (values `u17`) is one of the 624 points `ptsIP17` (as counts).
* `Rows17At H` (named input, geometric; R10F's P2): a family of `brg_family` whose counts are one of the 624 points has
  one of the 120 points as its class vector (the rows R1, R5, R35, MX of S17R).
* `pts17_of`: `IP17 → Rows17At H → Pts17At H`.
* `boundMidLowAt17_split`: `BoundMidLowAt H 17` from `N1RestAt H 17`, `N2S H 17`, `TdxPairAt H 17 27 27`, `IP17`,
  `Rows17At H`, `Arr17Closed H`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The 39 IP variables at 17: the 23 class codes, then `100 + k` for the 16 keys without a class code. -/
def vars17 : List ℕ :=
  List.range 23 ++ [113, 114, 117, 118, 119, 120, 122, 123, 127, 128, 129, 130, 133, 134, 135, 136]

/-- The key of an IP variable. -/
def keyOfVar (v : ℕ) : ℕ :=
  if v < 23 then ([1, 1, 1, 2, 2, 3, 21, 4, 5, 6, 8, 10, 11, 16, 26, 12, 7, 15, 31, 32, 9, 24, 25] : List ℕ).getD v 0
  else v - 100

theorem vars17_nodup : vars17.Nodup := by decide

theorem code_key_facts : ∀ k ∈ allKeys, k ≠ 1 → k ≠ 2 →
    (R10F.Arr17K.codeOfKey k < 23 → keyOfVar (R10F.Arr17K.codeOfKey k) = k) ∧
      (¬ R10F.Arr17K.codeOfKey k < 23 → 100 + k ∈ vars17) := by
  decide +kernel

/-- The variable of a cluster is an IP variable, and its key is the key of the cluster. -/
theorem v17_facts {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    v17 c ∈ vars17 ∧ keyOfVar (v17 c) = keyOf c := by
  have hkey := keyOf_mem_allKeys c
  by_cases h1 : keyOf c = 1
  · have hcl : R10F.Arr17K.classOf c = 0 ∨ R10F.Arr17K.classOf c = 1 ∨ R10F.Arr17K.classOf c = 2 := by
      rw [cls_k1 c h1]
      split_ifs <;> simp
    rcases hcl with h | h | h <;> (rw [v17_lt c (by rw [h]; norm_num), h, h1]; decide)
  · by_cases h2 : keyOf c = 2
    · have hcl : R10F.Arr17K.classOf c = 3 ∨ R10F.Arr17K.classOf c = 4 := by
        rw [cls_k2 c h2]
        split_ifs <;> simp
      rcases hcl with h | h <;> (rw [v17_lt c (by rw [h]; norm_num), h, h2]; decide)
    · have hcl := cls_other c h1 h2
      obtain ⟨hA, hB⟩ := code_key_facts (keyOf c) hkey h1 h2
      by_cases hlt : R10F.Arr17K.codeOfKey (keyOf c) < 23
      · rw [v17_lt c (by rw [hcl]; exact hlt), hcl]
        exact ⟨List.mem_append_left _ (List.mem_range.2 hlt), hA hlt⟩
      · rw [v17_ge c (by rw [hcl]; exact hlt)]
        refine ⟨hB hlt, ?_⟩
        unfold keyOfVar
        rw [if_neg (by omega)]
        omega

/-- A sum over a family by the variables of its members. -/
theorem sum_v17 {H : HK.HKData G} {f : H.ρ.Face} (R : Finset (Cluster H f)) (g : ℕ → ℚ) :
    ∑ c ∈ R, g (v17 c) = (vars17.map fun v => g v * ((R.filter fun c => v17 c = v).card : ℚ)).sum := by
  rw [← List.sum_toFinset _ vars17_nodup,
    ← Finset.sum_fiberwise_of_maps_to (t := vars17.toFinset) (g := v17)
      (fun c _ => List.mem_toFinset.2 (v17_facts c).1) (fun c => g (v17 c))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∀ c ∈ R.filter (fun c => v17 c = v), g (v17 c) = g v := fun c hc => by
    rw [(Finset.mem_filter.1 hc).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The sum `∑ a(v) x(v)` over the IP variables. -/
def ipSum17 (x : ℕ → ℕ) (a : ℕ → ℚ) : ℚ := (vars17.map fun v => a v * (x v : ℚ)).sum

/-- **Named input (arithmetic): the no-case IP at 17** (R10F's P1). Every vector `x` over the IP variables with
capacity at most 17, Form C (if at least two `=F` members) and total `17/3 + ∑ (u17 - |P|/3) x` above 13 is one of the
624 points `ptsIP17`. COMPUTED (CA's enumerator, `T54M/scripts/s39_pts17check.py`); a certificate is still to be
written. -/
def IP17 : Prop :=
  ∀ x : ℕ → ℕ,
    ipSum17 x (fun v => (Tree.tdxM (keyOfVar v) : ℚ)) ≤ 17 →
    (2 ≤ ipSum17 x (fun v => (keyFN (keyOfVar v) : ℚ)) →
      ipSum17 x (fun v => (keyMF (keyOfVar v) : ℚ)) +
        6 * min (ipSum17 x (fun v => (keySix (keyOfVar v) : ℚ))) 2 ≤ 14) →
    22 / 3 < ipSum17 x (fun v => u17 v - (Tree.tdxM (keyOfVar v) : ℚ) / 3) →
    ∃ q ∈ ptsIP17, ∀ v ∈ vars17, x v = q.count v

/-- **Named input (geometric): the rows R1, R5, R35, MX at 17** (S17R; R10F's P2). A family of `brg_family` at a face
of length 17 whose counts by IP variable are one of the 624 points has one of the 120 points as its class vector. -/
def Rows17At (H : HK.HKData G) : Prop :=
  ∀ D : G.Dart, H.ρ.faceLen (H.ρ.face D) = 17 → ∀ R : Finset (Cluster H (H.ρ.face D)),
    R10F.Arr17K.FamOK H D R → FamRest17 H D R →
    (∃ q ∈ ptsIP17, ∀ v ∈ vars17, (R.filter fun c => v17 c = v).card = q.count v) →
    ∃ p ∈ pts120, R10F.Arr17K.ClassVec R p

/-- **The point list at 17 from the IP and the rows.** -/
theorem pts17_of (H : HK.HKData G) (hIP : IP17) (hRows : Rows17At H) : Pts17At H := by
  intro D hD R hfam hrest hM hsurv
  set x : ℕ → ℕ := fun v => (R.filter fun c => v17 c = v).card with hx
  have hs : ∀ a : ℕ → ℚ, ipSum17 x a = ∑ c ∈ R, a (v17 c) := fun a => (sum_v17 R a).symm
  have hkey : ∀ c : Cluster H (H.ρ.face D), keyOfVar (v17 c) = keyOf c := fun c => (v17_facts c).2
  have hcap : ipSum17 x (fun v => (Tree.tdxM (keyOfVar v) : ℚ)) ≤ 17 := by
    have e : ipSum17 x (fun v => (Tree.tdxM (keyOfVar v) : ℚ)) = ∑ c ∈ R, (c.T.path.length : ℚ) := by
      rw [hs]
      exact Finset.sum_congr rfl fun c _ => by simp only [hkey, pathLen_keyOf]
    have h := blockV_sum_length_le H D (by omega) R hfam.2
    rw [hD] at h
    rw [e]
    exact_mod_cast h
  have eFN : ipSum17 x (fun v => (keyFN (keyOfVar v) : ℚ)) = ((∑ c ∈ R, keyFN (keyOf c) : ℕ) : ℚ) := by
    rw [hs, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ => by simp only [hkey]
  have eMF : ipSum17 x (fun v => (keyMF (keyOfVar v) : ℚ)) = ∑ c ∈ R, (keyMF (keyOf c) : ℚ) := by
    rw [hs]
    exact Finset.sum_congr rfl fun c _ => by simp only [hkey]
  have eSX : ipSum17 x (fun v => (keySix (keyOfVar v) : ℚ)) = ∑ c ∈ R, (keySix (keyOf c) : ℚ) := by
    rw [hs]
    exact Finset.sum_congr rfl fun c _ => by simp only [hkey]
  have hMx : 2 ≤ ipSum17 x (fun v => (keyFN (keyOfVar v) : ℚ)) →
      ipSum17 x (fun v => (keyMF (keyOfVar v) : ℚ)) +
        6 * min (ipSum17 x (fun v => (keySix (keyOfVar v) : ℚ))) 2 ≤ 14 := by
    intro h2
    rw [eMF, eSX]
    apply hM
    rw [eFN] at h2
    exact_mod_cast h2
  have hsx : 22 / 3 < ipSum17 x (fun v => u17 v - (Tree.tdxM (keyOfVar v) : ℚ) / 3) := by
    have e : ipSum17 x (fun v => u17 v - (Tree.tdxM (keyOfVar v) : ℚ) / 3) =
        ∑ c ∈ R, (u17 (v17 c) - (c.T.path.length : ℚ) / 3) := by
      rw [hs]
      exact Finset.sum_congr rfl fun c _ => by simp only [hkey, pathLen_keyOf]
    rw [e]
    exact hsurv
  obtain ⟨q, hq, hqx⟩ := hIP x hcap hMx hsx
  exact hRows D hD R hfam hrest ⟨q, hq, fun v hv => hqx v hv⟩

/-- **Faces of length 17 (skeleton, split form)** from N1RestAt, N2S, the pair `(27, 27)` at 17, the IP, the rows and
the engine. -/
theorem boundMidLowAt17_split (H : HK.HKData G) (hRest : N1RestAt H 17) (hN2 : N2S H 17)
    (h27 : TdxPairAt H 17 27 27) (hIP : IP17) (hRows : Rows17At H) (hA : Arr17Closed H) :
    BoundMidLowAt H 17 :=
  boundMidLowAt17_rest H hRest hN2 h27 (pts17_of H hIP hRows) hA

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.code_key_facts
#print axioms Erdos64.Planar.Top.T54M.v17_facts
#print axioms Erdos64.Planar.Top.T54M.sum_v17
#print axioms Erdos64.Planar.Top.T54M.pts17_of
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt17_split
