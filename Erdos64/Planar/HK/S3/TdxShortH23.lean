/-
Erdős Problem 64 for cubic planar graphs: the leaves h231 and h232 under shortening (Track TDX, fourth
experiment).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortX

/-!
# The leaves h231 and h232 under shortening

`tdx_t23Chk_transfer`: the check `t23Chk` (HK 2.3 (1) and (2), `LeafItems.lean`) on the shortened pair and
the shortened state implies the same check, with the same witness, on the real pair and the real state,
when both faces are cluster faces (index not `0`). Cluster faces are not shortened (`edgeAt_cluster_some`),
their lengths do not change (`tdx_faceLenP_short`), and the shortened labels of decided labels are
injective (`UEq_inj_D`).

`tdx_h231_field`, `tdx_h232_field`: the fields `h231` and `h232` of `XLeafTransfers` (`TdxShortX.lean`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {used : ℕ → Bool}

/-- A cluster face has the same number of positions on the shortened pair. -/
theorem tdx_faceLenP_short (P : Pair) {i : ℕ} (hi : i ≠ 0) :
    faceLenP (shortPair used P) i = faceLenP P i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  unfold faceLenP faceEntry
  rw [faceList_short_succ]

/-- **Transfer of `t23Chk`.** On cluster faces, the shortened check gives the real check with the same
witness. -/
theorem tdx_t23Chk_transfer (P : Pair) (st : State) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {n i j p q : ℕ} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : t23Chk (shortPair used P) (shortState used P.L st) n i j p q = true) :
    t23Chk P st n i j p q = true := by
  unfold t23Chk at h ⊢
  rw [distinctChk_short, tdx_faceLenP_short P hi, tdx_faceLenP_short P hj] at h
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hd, hli⟩, hlj⟩, hm⟩ := h
  refine ⟨⟨⟨hd, hli⟩, hlj⟩, ?_⟩
  rcases hE' : edgeAt (shortPair used P) (shortState used P.L st) i p with _ | ⟨x', y'⟩
  · rw [hE'] at hm
    simp at hm
  · rw [hE'] at hm
    have hm' : edgeHas (shortPair used P) (shortState used P.L st) x' y' j q = true := hm
    obtain ⟨x, y, hE, hx', hy'⟩ := edgeAt_cluster_some P st hi hE'
    obtain ⟨hxD, hyD⟩ := cluster_label_D hD hi hE
    rw [hE]
    show edgeHas P st x y j q = true
    obtain ⟨a', b', hE2', hU'⟩ := (edgeHas_iff _ _ _ _ _ _).1 hm'
    obtain ⟨a, b, hE2, ha', hb'⟩ := edgeAt_cluster_some P st hj hE2'
    obtain ⟨haD, hbD⟩ := cluster_label_D hD hj hE2
    apply (edgeHas_iff _ _ _ _ _ _).2
    refine ⟨a, b, hE2, ?_⟩
    rw [← ha', ← hb', ← hx', ← hy'] at hU'
    exact UEq_inj_D haD hbD hxD hyD hU'

/-- The field `h231` of `XLeafTransfers`: HK 2.3 (1) through the shortening. -/
theorem tdx_h231_field {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) :
    ∀ (st : State) (i j p q : ℕ), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      (i != 0 && j != 0) = true →
      t23Chk (shortPair used P) (shortState used P.L st) 3 i j p q = true → False := by
  intro st i j p q hG hD hij h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hij
  exact t231_sound Rl hI hG (tdx_t23Chk_transfer P st hD hij.1 hij.2 h)

/-- The field `h232` of `XLeafTransfers`: HK 2.3 (2) through the shortening. -/
theorem tdx_h232_field {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (hI : HKItems H) :
    ∀ (st : State) (i j p q : ℕ), Good Rl st → (∀ e ∈ st, e.2 < P.L → used e.2 = true) →
      (i != 0 && j != 0) = true →
      t23Chk (shortPair used P) (shortState used P.L st) 5 i j p q = true → False := by
  intro st i j p q hG hD hij h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hij
  exact t232_sound Rl hI hG (tdx_t23Chk_transfer P st hD hij.1 hij.2 h)

#print axioms tdx_h231_field
#print axioms tdx_h232_field

end Erdos64.Planar.HK.S3.Tree.Shorten
