/-
Erdős Problem 64 for cubic planar graphs: the triple exclusion at one face length, from class completeness, the
per-size data checks and R3 (agent BR10, 2026-12-08).
-/
module

public import Erdos64.Planar.Top.BR10TriPats

/-!
# `TripleExclAt H n` from the class data

`tri_of`: for a face length `n` and class lists `cls k1 k2 n` of the four survivor pairs, class completeness
(`R3PairAtCls`), the per-size data checks (`entryOK`: no common f-label, both patterns listed) and R3 of the
non-survivor pairs (`R3PairsNSAt`) give `TripleExclAt H n`. Proof: the two partners of the center give patterns of
`triPats` (`attach_pat`); the table check `triTabOK` and `pairChk_sound` refute the pair.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem survS_cases {k1 k2 : ℕ} (hs : survS k1 k2 = true) :
    (k1 = 2 ∧ k2 = 5) ∨ (k1 = 2 ∧ k2 = 8) ∨ (k1 = 5 ∧ k2 = 5) ∨ (k1 = 28 ∧ k2 = 30) := by
  unfold survS at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  tauto

theorem entryOK_spec {k1 k2 n : ℕ} {e : ℕ × ℕ × State} (h : entryOK k1 k2 n e = true) :
    noCommonF n (tdxKeyT k1 (decide (2 ≤ e.1))).n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n e.2.2 = true ∧
      patOf k1 k2 n e 1 ∈ triPats ∧ patOf k1 k2 n e 2 ∈ triPats := by
  unfold entryOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  exact h

/-- The partner keys of the listed patterns. -/
theorem triPats_pk : ∀ p ∈ triPats, 1 ≤ patPk p ∧ patPk p ≤ 36 ∧ keyIsP (patPk p) = true := by
  decide +kernel

/-- **A survivor overlap gives a listed pattern and its attachment.** -/
theorem attach_pat (H : HK.HKData G) (n : ℕ) (cls : ℕ → ℕ → ℕ → List (ℕ × ℕ × State))
    (hcls : ∀ k1 k2, survS k1 k2 = true → R3PairAtCls H n k1 k2 (cls k1 k2 n))
    (hdat : ∀ k1 k2, survS k1 k2 = true → ∀ e ∈ cls k1 k2 n, entryOK k1 k2 n e = true)
    {d₀ : G.Dart} (hfn : H.ρ.faceLen (H.ρ.face d₀) = n) (c c' : Cluster H (H.ρ.face d₀))
    (hc : c ∈ PiF H (H.ρ.face d₀)) (hc' : c' ∈ PiF H (H.ρ.face d₀))
    (hd : ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) (hs : survU (keyOf c) (keyOf c') = true) (hov : OvOff c c') :
    ∃ p ∈ triPats, Attach c c' p := by
  have hd' : ∀ x ∈ c'.pathVerts, x ∉ c.pathVerts := fun x hx hx' => hd x hx' hx
  by_cases hle : keyOf c ≤ keyOf c'
  · have hsS : survS (keyOf c) (keyOf c') = true := by
      unfold survU at hs
      rwa [min_eq_left hle, max_eq_right hle] at hs
    have hok := hdat _ _ hsS
    obtain ⟨e, he, ha⟩ := attach_of_ov1 hfn _ _ _ (hcls _ _ hsS) (fun e he => (entryOK_spec (hok e he)).1)
      c c' hc hc' hd hd' rfl rfl hov
    exact ⟨_, (entryOK_spec (hok e he)).2.1, ha⟩
  · have hle' : keyOf c' ≤ keyOf c := by omega
    have hsS : survS (keyOf c') (keyOf c) = true := by
      unfold survU at hs
      rwa [min_eq_right hle', max_eq_left hle'] at hs
    have hok := hdat _ _ hsS
    obtain ⟨e, he, ha⟩ := attach_of_ov2 hfn _ _ _ (hcls _ _ hsS) (fun e he => (entryOK_spec (hok e he)).1)
      c c' hc hc' hd hd' rfl rfl hov
    exact ⟨_, (entryOK_spec (hok e he)).2.2, ha⟩

/-- **R3 between the two partners** when their keys are not a survivor pair. -/
theorem r3_fact (H : HK.HKData G) (n : ℕ) (hR3 : R3PairsNSAt H n) {d₀ : G.Dart}
    (hfn : H.ρ.faceLen (H.ρ.face d₀) = n) (c c1 c2 : Cluster H (H.ρ.face d₀))
    (hc1 : c1 ∈ PiF H (H.ρ.face d₀)) (hc2 : c2 ∈ PiF H (H.ρ.face d₀))
    (hd12 : ∀ x ∈ c1.pathVerts, x ∉ c2.pathVerts) (p1 p2 : Pat) (ha1 : Attach c c1 p1) (ha2 : Attach c c2 p2)
    (hp1 : p1 ∈ triPats) (hp2 : p2 ∈ triPats) :
    survU (patPk p1) (patPk p2) = false → ∀ (w1 : Fin c1.T.n) (w2 : Fin c2.T.n), c1.φ w1 = c2.φ w2 →
      c1.φ w1 ∈ H.ρ.faceVerts (H.ρ.face d₀) := by
  intro hns w1 w2 heq
  by_contra hoff
  have hov : OvOff c1 c2 := ⟨w1, w2, heq, hoff⟩
  obtain ⟨k11, k136, kP1⟩ := triPats_pk p1 hp1
  obtain ⟨k21, k236, kP2⟩ := triPats_pk p2 hp2
  have hk1 : keyOf c1 = patPk p1 := keyOf_eq_of_T c1 k11 k136 ha1.2.1
  have hk2 : keyOf c2 = patPk p2 := keyOf_eq_of_T c2 k21 k236 ha2.2.1
  have hd21 : ∀ x ∈ c2.pathVerts, x ∉ c1.pathVerts := fun x hx hx' => hd12 x hx' hx
  have hs := surv_of_ov H n hR3 hfn c1 c2 hc1 hc2 hd12 hd21 (by rw [hk1]; exact kP1) (by rw [hk2]; exact kP2) hov
  rw [hk1, hk2, hns] at hs
  exact Bool.false_ne_true hs

/-- **The triple exclusion at one face length** from class completeness, the data checks and R3. -/
theorem tri_of (H : HK.HKData G) (n : ℕ) (cls : ℕ → ℕ → ℕ → List (ℕ × ℕ × State))
    (hcls : ∀ k1 k2, survS k1 k2 = true → R3PairAtCls H n k1 k2 (cls k1 k2 n))
    (hdat : ∀ k1 k2, survS k1 k2 = true → ∀ e ∈ cls k1 k2 n, entryOK k1 k2 n e = true)
    (hR3 : R3PairsNSAt H n) : TripleExclAt H n := by
  intro d₀ hfn c c1 c2 hc hc1 hc2 _ _ _ hd1 hd2 hd12 hs1 hs2 hov1 hov2
  obtain ⟨p1, hp1, ha1⟩ := attach_pat H n cls hcls hdat hfn c c1 hc hc1 hd1 hs1 hov1
  obtain ⟨p2, hp2, ha2⟩ := attach_pat H n cls hcls hdat hfn c c2 hc hc2 hd2 hs2 hov2
  have ctx : TriCtx c c1 c2 p1 p2 := ⟨ha1, ha2, triPatsOK p1 hp1, triPatsOK p2 hp2, hd12,
    r3_fact H n hR3 hfn c c1 c2 hc1 hc2 hd12 p1 p2 ha1 ha2 hp1 hp2⟩
  exact triPats_pair_false ctx hp1 hp2

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.attach_pat
#print axioms Erdos64.Planar.Top.BR10.r3_fact
#print axioms Erdos64.Planar.Top.BR10.tri_of
