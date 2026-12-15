/-
Erdős Problem 64 for cubic planar graphs: Lemma OT4-C, Rule 10 on a 5-row of a cluster (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Clo26
public import Erdos64.Planar.Top.S1315Spoke
public import Erdos64.Planar.Top.M2ChainPosTop

/-!
# Lemma OT4-C (OT4 report §2)

Let `c ∈ Π_f`, `|f| = n ≥ 10`, and let the face `C` across the path edge `k` of `c` be a `5`-face where Rule 10
fires (no `3`-face next to `C`, its neighbours `1..4` are `6`-faces). The type-26 closure of `C` (`clo26`) lies
in a cluster `Y ∈ Π_f` (`exists_mem_piF`). `C` sends a direct amount to `f`, so by M-2 (`m2_cnsChainPos`) the
path edge `k` of `c` is a path edge of `Y`. With the pairs of [HK] 3.4(1) at `n` for the key of `c`
(`brg_bridge_S`), `F(c) = F(Y)`, so the five faces of the closure are faces of `c` (`ot4c_sub`).

The type check `ot4ChkB T k`: every `5`-face `r` of `T` through `p_k` and `p_{k+1}` has a vertex `t`, other than
these two, such that any two type faces other than `r` through `t` are equal. In `G`, `t` is a vertex `x 2`,
`x 3` or `x 4` of `C`, which lies on two closure faces other than `C`; both are faces of `c`, a contradiction
(`ot4_type_contra`). So Rule 10 does not fire, and the direct amount across the edge `k` is at most `1/3`
(`ot4_dir_le`). The check holds for every 5-row of every key except key 26 (`scripts/ot4chk.py`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset Erdos64.Planar HK.S5 HK.S3 HK.S3.Tree Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The type check -/

/-- **The OT4 check at the path edge `k`** (Boolean form). -/
def ot4ChkB (T : ClusterType) (k : ℕ) : Bool :=
  (List.finRange T.faces.length).all fun r =>
    (List.finRange T.path.length).all fun j =>
      (List.finRange T.path.length).all fun j' =>
        (decide (j.val ≠ k) || decide (j'.val ≠ k + 1) || decide ((T.faces.get r).length ≠ 5) ||
          decide (T.path.get j ∉ T.faces.get r) || decide (T.path.get j' ∉ T.faces.get r)) ||
        (T.faces.get r).any fun t =>
          decide (t ≠ T.path.get j) && decide (t ≠ T.path.get j') &&
            (List.finRange T.faces.length).all fun m1 => (List.finRange T.faces.length).all fun m2 =>
              decide (m1 = r) || decide (m2 = r) || decide (m1 = m2) || decide (t ∉ T.faces.get m1) ||
                decide (t ∉ T.faces.get m2)

theorem ot4ChkB_spec {T : ClusterType} {k : ℕ} (hB : ot4ChkB T k = true) (r : Fin T.faces.length)
    (j j' : Fin T.path.length) (hj : j.val = k) (hj' : j'.val = k + 1) (h5 : (T.faces.get r).length = 5)
    (hjr : T.path.get j ∈ T.faces.get r) (hj'r : T.path.get j' ∈ T.faces.get r) :
    ∃ t ∈ T.faces.get r, t ≠ T.path.get j ∧ t ≠ T.path.get j' ∧
      ∀ m1 m2 : Fin T.faces.length, m1 ≠ r → m2 ≠ r → t ∈ T.faces.get m1 → t ∈ T.faces.get m2 → m1 = m2 := by
  unfold ot4ChkB at hB
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hB
  rcases hB r (List.mem_finRange r) j (List.mem_finRange j) j' (List.mem_finRange j') with
    ((((h | h) | h) | h) | h) | ⟨t, ht, ⟨htj, htj'⟩, hall⟩
  · exact absurd hj h
  · exact absurd hj' h
  · exact absurd h5 h
  · exact absurd hjr h
  · exact absurd hj'r h
  · refine ⟨t, ht, htj, htj', fun m1 m2 h1 h2 ht1 ht2 => ?_⟩
    rcases hall m1 (List.mem_finRange m1) m2 (List.mem_finRange m2) with ((((h | h) | h) | h) | h)
    · exact absurd h h1
    · exact absurd h h2
    · exact h
    · exact absurd ht1 h
    · exact absurd ht2 h

/-! ### Lemma OT4-C -/

/-- **Lemma OT4-C.** If Rule 10 fires on the face across the path edge `k` of `c ∈ Π_f`, then the five faces of
its type-26 closure are faces of `c`, given the pairs `(kc, k')` of [HK] 3.4(1) at the length `n ≥ 10` of `f`
for the key `kc` of `c`. -/
theorem ot4c_sub (H : HK.HKData G) (n : ℕ) (h10 : 10 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      cnsSort kc k' ∈ S)
    (k : ℕ) (hk : k < c.T.path.length) (hdf : H.ρ.face (H.ρ.fdart c.d₀ k) = f)
    (hP : HK.S2.Setup5.Pent H (H.ρ.fdart c.d₀ k).symm)
    (hL6 : ∀ j, 1 ≤ j → j ≤ 4 → H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ k).symm j) = 6)
    (hf : 7 ≤ H.ρ.faceLen f) (hdir : dir H (H.ρ.fdart c.d₀ k).symm ≠ 0) :
    (clo26 H (H.ρ.fdart c.d₀ k) hdf hP hL6 hf).faceSet ⊆ c.faceSet := by
  obtain ⟨d0, rfl⟩ : ∃ d0, H.ρ.face d0 = f := ⟨c.d₀, c.face_d₀⟩
  obtain ⟨Y, hY, hsub⟩ := exists_mem_piF H _ (clo26 H (H.ρ.fdart c.d₀ k) hdf hP hL6 hf)
  have hC : H.ρ.face (H.ρ.fdart c.d₀ k).symm ∈ Y.faceSet := by
    apply hsub
    rw [← clo26_face1 H (H.ρ.fdart c.d₀ k) hdf hP hL6 hf]
    exact Cluster.face_dart_mem_faceSet _ _
  have hCP : ChainPosAt H n := chainPosAt_of_cns H (m2_cnsChainPos H 4 le_rfl) (by omega)
  obtain ⟨i, hi, hdi⟩ := hCP d0 hL Y hY (H.ρ.fdart c.d₀ k) hdf hdir hC
  have hx : H.ρ.fvert c.d₀ k ∈ c.pathVerts := S12.fvert_mem_pathVerts c k hk
  have hx' : H.ρ.fvert c.d₀ k ∈ Y.pathVerts := by
    have e : H.ρ.fvert c.d₀ k = H.ρ.fvert Y.d₀ i := congrArg (fun x : G.Dart => x.fst) hdi
    rw [e]
    exact S12.fvert_mem_pathVerts Y i (by omega)
  obtain ⟨kY, hk1, hk36, mY, hTY⟩ := tdx_type_cases Y.T Y.mem
  have hfs := brg_bridge_S H n S hS hL c Y hc hY _ hx hx' kc kY mc mY hT hTY (hcov Y kY mY hTY hk1 hk36)
  rw [hfs]
  exact hsub

theorem hk26_mem11 : (⟨1, by decide⟩ : Fin hk26.n) ∈ hk26.faces.get (⟨1, by decide⟩ : Fin hk26.faces.length) := by
  decide

theorem hk26_mem21 : (⟨2, by decide⟩ : Fin hk26.n) ∈ hk26.faces.get (⟨1, by decide⟩ : Fin hk26.faces.length) := by
  decide

/-- **The type contradiction.** If the closure of the face of `d.symm` (`d` the path edge from `p_j` to `p_j'`)
lies in `c`, the type of `c` fails the OT4 check at that edge. -/
theorem ot4_type_contra {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (d : G.Dart)
    (hdf : H.ρ.face d = f) (hP : HK.S2.Setup5.Pent H d.symm)
    (hL6 : ∀ j, 1 ≤ j → j ≤ 4 → H.ρ.faceLen (H.ρ.nbr d.symm j) = 6) (hf : 7 ≤ H.ρ.faceLen f)
    (hsub : (clo26 H d hdf hP hL6 hf).faceSet ⊆ c.faceSet) (j j' : Fin c.T.path.length)
    (hjx : c.φ (c.T.path.get j) = d.fst) (hj'x : c.φ (c.T.path.get j') = d.snd)
    (hchk : ∀ r : Fin c.T.faces.length, (c.T.faces.get r).length = 5 → c.T.path.get j ∈ c.T.faces.get r →
      c.T.path.get j' ∈ c.T.faces.get r →
      ∃ t ∈ c.T.faces.get r, t ≠ c.T.path.get j ∧ t ≠ c.T.path.get j' ∧
        ∀ m1 m2 : Fin c.T.faces.length, m1 ≠ r → m2 ≠ r → t ∈ c.T.faces.get m1 → t ∈ c.T.faces.get m2 →
          m1 = m2) : False := by
  have hC : H.ρ.face ((clo26 H d hdf hP hL6 hf).dart (⟨1, by decide⟩ : Fin hk26.faces.length)) ∈
      c.faceSet := hsub (Cluster.face_dart_mem_faceSet _ _)
  obtain ⟨r, hr⟩ := (c.mem_faceSet_iff _).1 hC
  have hr5 : (c.T.faces.get r).length = 5 := by
    rw [← c.dart_len r, hr]
    exact (clo26 H d hdf hP hL6 hf).dart_len (⟨1, by decide⟩ : Fin hk26.faces.length)
  have hv1 : d.fst ∈ H.ρ.faceVerts (H.ρ.face ((clo26 H d hdf hP hL6 hf).dart
      (⟨1, by decide⟩ : Fin hk26.faces.length))) := by
    rw [← clo26_phi1 H d hdf hP hL6 hf]
    exact ((clo26 H d hdf hP hL6 hf).mem_face_iff _ _).1 hk26_mem11
  have hv2 : d.snd ∈ H.ρ.faceVerts (H.ρ.face ((clo26 H d hdf hP hL6 hf).dart
      (⟨1, by decide⟩ : Fin hk26.faces.length))) := by
    rw [← clo26_phi2 H d hdf hP hL6 hf]
    exact ((clo26 H d hdf hP hL6 hf).mem_face_iff _ _).1 hk26_mem21
  have hjr : c.T.path.get j ∈ c.T.faces.get r := by
    rw [c.mem_face_iff r, hjx, hr]
    exact hv1
  have hj'r : c.T.path.get j' ∈ c.T.faces.get r := by
    rw [c.mem_face_iff r, hj'x, hr]
    exact hv2
  obtain ⟨t, ht, htj, htj', hall⟩ := hchk r hr5 hjr hj'r
  have hφt : c.φ t ∈ H.ρ.faceVerts (H.ρ.face ((clo26 H d hdf hP hL6 hf).dart
      (⟨1, by decide⟩ : Fin hk26.faces.length))) := by
    rw [← hr]
    exact (c.mem_face_iff r t).1 ht
  obtain ⟨s, hs, hst⟩ := S1315.mem_face_dart (clo26 H d hdf hP hL6 hf) _ hφt
  have hs1 : s ≠ (⟨1, by decide⟩ : Fin hk26.n) := by
    intro e
    apply htj
    apply c.inj
    rw [← hst, hjx]
    have h1 := clo26_phi1 H d hdf hP hL6 hf
    rw [← e] at h1
    exact h1
  have hs2 : s ≠ (⟨2, by decide⟩ : Fin hk26.n) := by
    intro e
    apply htj'
    apply c.inj
    rw [← hst, hj'x]
    have h2 := clo26_phi2 H d hdf hP hL6 hf
    rw [← e] at h2
    exact h2
  obtain ⟨a, b, hab, ha1, hb1, hsa, hsb⟩ := hk26_inner s hs hs1 hs2
  obtain ⟨m1, hm1⟩ := (c.mem_faceSet_iff _).1
    (hsub (Cluster.face_dart_mem_faceSet (clo26 H d hdf hP hL6 hf) a))
  obtain ⟨m2, hm2⟩ := (c.mem_faceSet_iff _).1
    (hsub (Cluster.face_dart_mem_faceSet (clo26 H d hdf hP hL6 hf) b))
  have ht1 : t ∈ c.T.faces.get m1 := by
    rw [c.mem_face_iff m1, hm1, ← hst]
    exact ((clo26 H d hdf hP hL6 hf).mem_face_iff a s).1 hsa
  have ht2 : t ∈ c.T.faces.get m2 := by
    rw [c.mem_face_iff m2, hm2, ← hst]
    exact ((clo26 H d hdf hP hL6 hf).mem_face_iff b s).1 hsb
  have hm1r : m1 ≠ r := by
    intro e
    apply ha1
    apply (clo26 H d hdf hP hL6 hf).dart_face_injective
    show H.ρ.face ((clo26 H d hdf hP hL6 hf).dart a) =
      H.ρ.face ((clo26 H d hdf hP hL6 hf).dart (⟨1, by decide⟩ : Fin hk26.faces.length))
    rw [← hm1, e, hr]
  have hm2r : m2 ≠ r := by
    intro e
    apply hb1
    apply (clo26 H d hdf hP hL6 hf).dart_face_injective
    show H.ρ.face ((clo26 H d hdf hP hL6 hf).dart b) =
      H.ρ.face ((clo26 H d hdf hP hL6 hf).dart (⟨1, by decide⟩ : Fin hk26.faces.length))
    rw [← hm2, e, hr]
  have hm12 : m1 = m2 := hall m1 m2 hm1r hm2r ht1 ht2
  apply hab
  apply (clo26 H d hdf hP hL6 hf).dart_face_injective
  show H.ρ.face ((clo26 H d hdf hP hL6 hf).dart a) = H.ρ.face ((clo26 H d hdf hP hL6 hf).dart b)
  rw [← hm1, ← hm2, hm12]

/-- **Rule 10 does not fire on a 5-row that passes the OT4 check** (Lemma OT4-C with the type check): the
direct amount across the path edge `k` is at most `1/3`. -/
theorem ot4_dir_le (H : HK.HKData G) (n : ℕ) (h10 : 10 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      cnsSort kc k' ∈ S)
    (k : ℕ) (hk : k + 1 < c.T.path.length) (h5 : H.ρ.faceLen (H.ρ.nbr c.d₀ k) = 5)
    (hchk : ot4ChkB c.T k = true) :
    dir H (H.ρ.fdart c.d₀ k).symm ≤ 1 / 3 := by
  have h5' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ k).symm) = 5 := h5
  have hn3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ k).symm) ≠ 3 := by
    rw [h5']
    norm_num
  unfold dir
  rw [if_neg hn3, if_pos h5']
  unfold dir5
  split_ifs with h9 hR
  · norm_num
  · exfalso
    obtain ⟨hno3, hf10, h1, h2, h3, h4⟩ := hR
    have hP : HK.S2.Setup5.Pent H (H.ρ.fdart c.d₀ k).symm := by
      refine ⟨h5', fun i => ?_⟩
      have hm := nz_mod H (H.ρ.fdart c.d₀ k).symm h5' i
      have h0 := hno3 (i % 5) (Nat.mod_lt _ (by norm_num))
      show nz H (H.ρ.fdart c.d₀ k).symm i ≠ 3
      omega
    have hL6 : ∀ j, 1 ≤ j → j ≤ 4 → H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart c.d₀ k).symm j) = 6 := by
      intro j hj1 hj4
      obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    have hdf : H.ρ.face (H.ρ.fdart c.d₀ k) = f := (H.ρ.face_fdart c.d₀ k).trans c.face_d₀
    have hf0 : H.ρ.faceLen f = nz H (H.ρ.fdart c.d₀ k).symm 0 := by
      show H.ρ.faceLen f = H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ k).symm 0).symm)
      have e : (H.ρ.fdart (H.ρ.fdart c.d₀ k).symm 0).symm = H.ρ.fdart c.d₀ k :=
        SimpleGraph.Dart.symm_symm _
      rw [e, hdf]
    have hf : 7 ≤ H.ρ.faceLen f := by omega
    have hdir : dir H (H.ρ.fdart c.d₀ k).symm ≠ 0 := by
      unfold dir
      rw [if_neg hn3, if_pos h5']
      unfold dir5
      rw [if_neg h9, if_pos ⟨hno3, hf10, h1, h2, h3, h4⟩]
      norm_num
    have hsub := ot4c_sub H n h10 S hS hL c hc kc mc hT hcov k (by omega) hdf hP hL6 hf hdir
    have hjx : c.φ (c.T.path.get ⟨k, by omega⟩) = (H.ρ.fdart c.d₀ k).fst := c.path_eq ⟨k, by omega⟩
    have hj'x : c.φ (c.T.path.get ⟨k + 1, hk⟩) = (H.ρ.fdart c.d₀ k).snd := by
      rw [c.path_eq ⟨k + 1, hk⟩]
      exact (H.ρ.snd_fdart c.d₀ k).symm
    exact ot4_type_contra c (H.ρ.fdart c.d₀ k) hdf hP hL6 hf hsub ⟨k, by omega⟩ ⟨k + 1, hk⟩ hjx hj'x
      (fun r hr5 hjr hj'r => ot4ChkB_spec hchk r ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl rfl hr5 hjr hj'r)
  · norm_num

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.ot4ChkB_spec
#print axioms Erdos64.Planar.Top.S14.ot4c_sub
#print axioms Erdos64.Planar.Top.S14.ot4_type_contra
#print axioms Erdos64.Planar.Top.S14.ot4_dir_le
