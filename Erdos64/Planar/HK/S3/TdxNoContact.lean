/-
Erdős Problem 64 for cubic planar graphs: no non-path vertex of a row face lies on f (Track TDX, Tier A).
-/
module

public import Erdos64.Planar.HK.S3.TreeSound

/-!
# No contact on a row face

A *row face* of a cluster is a face of the cluster that contains an edge of the cluster path. The path lies on
the face `f`. A row face `R` has length at most `9`, so it is normal, and Lemma 1.3 (`HKData.lemma13`) applies to
`R` and `f`: two common vertices are adjacent on `f`. Since `R` already contains the two f-vertices of its path
edge, a third common vertex would be adjacent on `f` to both, which a face of length at least `4` forbids. So a
non-path vertex of a row face is never a vertex of `f`.

* `tdx_noContact_face`: the statement for one face of a realization.
* `tdxRowCovT`: a Boolean check on a cluster type: every non-path vertex lies on a row face (true for 28 of the 36
  types, among them `hk06` and `hk12`).
* `tdx_noContact_pair`: for a realization of `pairOf T1 T2 L a order` with two row-covered types, a cluster vertex
  whose real vertex is an f-position is a path vertex.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tdx_succ_mod {L x : ℕ} (hx : x < L) :
    ((x + 1) % L = x + 1 ∧ x + 1 < L) ∨ ((x + 1) % L = 0 ∧ x + 1 = L) := by
  rcases Nat.lt_or_ge (x + 1) L with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have h' : x + 1 = L := by omega
    exact Or.inr ⟨by rw [h', Nat.mod_self], h'⟩

/-- **No contact on one face.** The face `i` of side `s ≠ 0` contains `v` and two vertices `u1`, `u2` that are the
f-positions `k1` and `k2 = k1 + 1 (mod L)`. Then the real vertex of `v` is no third f-position. -/
theorem tdx_noContact_face {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    (h4 : 4 ≤ P.L) {i s : ℕ} {F : List ℕ} (hi : (faceList P)[i]? = some (s, F)) (hs : s ≠ 0)
    {v u1 u2 k1 k2 : ℕ} (hv : v ∈ F) (hu1 : u1 ∈ F) (hu2 : u2 ∈ F)
    (hk1 : k1 < P.L) (hk2 : k2 = (k1 + 1) % P.L)
    (hr1 : Rl.Vr s u1 = Rl.R k1) (hr2 : Rl.Vr s u2 = Rl.R k2)
    {j : ℕ} (hj : j < P.L) (hjk1 : j ≠ k1) (hjk2 : j ≠ k2) :
    Rl.Vr s v ≠ Rl.R j := by
  intro hvj
  have hF0 : (faceList P)[0]? = some (0, List.range P.L) := by simp [faceList]
  have hlen0 : H.ρ.faceLen (H.ρ.face (Rl.Dr 0)) = P.L := by
    rw [Rl.hlen 0 0 (List.range P.L) hF0]
    simp
  have hne : H.ρ.face (Rl.Dr i) ≠ H.ρ.face (Rl.Dr 0) := by
    rw [Rl.face0]
    exact Rl.hdistF i s F hi hs
  have hnorm : H.Normal (H.ρ.face (Rl.Dr i)) := by
    apply H.normal_of_faceLen_le
    rw [Rl.hlen i s F hi]
    exact Rl.hnorm i s F hi
  have memF : ∀ w ∈ F, Rl.Vr s w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := List.mem_iff_getElem.1 hw
    have h1 := Rl.hface i s F hi q hq
    have h2 : F.getD q 0 = w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
      simpa using hqw
    rw [h2] at h1
    rw [← h1]
    exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr i) q
  have hfp : ∀ p, p < P.L → H.ρ.fvert (Rl.Dr 0) p = Rl.R p := by
    intro p hp
    have h1 := Rl.hface 0 0 (List.range P.L) hF0 p (by simpa using hp)
    rw [h1, Rl.hR0 p hp]
    simp [List.getD_eq_getElem?_getD, hp]
  have mem0 : ∀ p, p < P.L → Rl.R p ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr 0)) := by
    intro p hp
    rw [← hfp p hp]
    exact H.ρ.fvert_mem_faceVerts_ex (Rl.Dr 0) p
  have hRinj : ∀ p q, p < P.L → q < P.L → p ≠ q → Rl.R p ≠ Rl.R q := by
    intro p q hp hq hpq
    rw [Rl.hR0 p hp, Rl.hR0 q hq]
    exact Rl.hV0inj p q hp hq hpq
  have adj0 : ∀ p q, p < P.L → q < P.L → p ≠ q →
      Rl.R p ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) → Rl.R q ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) →
      q = (p + 1) % P.L ∨ p = (q + 1) % P.L := by
    intro p q hp hq hpq hpF hqF
    obtain ⟨-, -, he⟩ := H.lemma13 _ _ hne (Or.inl hnorm) (Rl.R p) (Rl.R q) (hRinj p q hp hq hpq)
      hpF hqF (mem0 p hp) (mem0 q hq)
    have := adj_pos_of_edge H (Rl.Dr 0) (p := p) (q := q) (by rw [hlen0]; exact hp)
      (by rw [hlen0]; exact hq) (by rw [hfp p hp, hfp q hq]; exact he)
    rw [hlen0] at this
    exact this
  have hk2L : k2 < P.L := by rw [hk2]; exact Nat.mod_lt _ (by omega)
  have hjF : Rl.R j ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by rw [← hvj]; exact memF v hv
  have hk1F : Rl.R k1 ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by rw [← hr1]; exact memF u1 hu1
  have hk2F : Rl.R k2 ∈ H.ρ.faceVerts (H.ρ.face (Rl.Dr i)) := by rw [← hr2]; exact memF u2 hu2
  have a1 := adj0 j k1 hj hk1 hjk1 hjF hk1F
  have a2 := adj0 j k2 hj hk2L hjk2 hjF hk2F
  rcases tdx_succ_mod hj with ⟨ej, hj1⟩ | ⟨ej, hj1⟩ <;>
  rcases tdx_succ_mod hk1 with ⟨e1, hk11⟩ | ⟨e1, hk11⟩ <;>
  rcases tdx_succ_mod hk2L with ⟨e2, hk21⟩ | ⟨e2, hk21⟩ <;>
  (rw [ej, e1] at a1; rw [ej, e2] at a2; rw [e1] at hk2; omega)

/-! ### Row-covered cluster types -/

/-- The vertex `v` lies on the internal face `k` of the type, together with the path vertices `t` and `t + 1`. -/
def tdxRowWitT (T : ClusterType) (v k t : ℕ) : Bool :=
  match T.faces[k]? with
  | some F => (F.map Fin.val).contains v &&
      (F.map Fin.val).contains ((T.path.map Fin.val).getD t 0) &&
      (F.map Fin.val).contains ((T.path.map Fin.val).getD (t + 1) 0) &&
      decide (t + 1 < T.path.length)
  | none => false

/-- Every vertex of the type is a path vertex or lies on a row face (a face with a path edge). -/
def tdxRowCovT (T : ClusterType) : Bool :=
  (List.range T.n).all (fun v => (T.path.map Fin.val).contains v ||
    (List.range T.faces.length).any (fun k =>
      (List.range T.path.length).any (fun t => tdxRowWitT T v k t)))

theorem tdx_rowCov_06 : tdxRowCovT hk06 = true := by decide
theorem tdx_rowCov_06m : tdxRowCovT hk06.mirror = true := by decide
theorem tdx_rowCov_12 : tdxRowCovT hk12 = true := by decide
theorem tdx_rowCov_12m : tdxRowCovT hk12.mirror = true := by decide

theorem tdx_rowCov_spec {T : ClusterType} (h : tdxRowCovT T = true) {v : ℕ} (hv : v < T.n)
    (hnp : v ∉ T.path.map Fin.val) :
    ∃ k t, tdxRowWitT T v k t = true := by
  unfold tdxRowCovT at h
  rw [List.all_eq_true] at h
  have h1 := h v (List.mem_range.2 hv)
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at h1
  rcases h1 with h1 | ⟨k, -, t, -, ht⟩
  · exact absurd (by simpa using h1) hnp
  · exact ⟨k, t, ht⟩

theorem tdx_rowWit_spec {T : ClusterType} {v k t : ℕ} (h : tdxRowWitT T v k t = true) :
    ∃ F, T.faces[k]? = some F ∧ v ∈ F.map Fin.val ∧
      (T.path.map Fin.val).getD t 0 ∈ F.map Fin.val ∧
      (T.path.map Fin.val).getD (t + 1) 0 ∈ F.map Fin.val ∧ t + 1 < T.path.length := by
  unfold tdxRowWitT at h
  cases hF : T.faces[k]? with
  | none => rw [hF] at h; simp at h
  | some F =>
    rw [hF] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨F, rfl, by simpa using h1, by simpa using h2, by simpa using h3, h4⟩

theorem tdx_faceList_side1 (T1 T2 : ClusterType) (L a : ℕ) (order : List (ℕ × ℕ)) {k : ℕ}
    {F : List (Fin T1.n)} (hF : T1.faces[k]? = some F) :
    (faceList (pairOf T1 T2 L a order))[k + 1]? = some (1, F.map Fin.val) := by
  have hk : k < T1.faces.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hF
    simp at hF
  have hFk : T1.faces[k] = F := by
    have h2 := hF
    rw [List.getElem?_eq_getElem hk] at h2
    exact Option.some.inj h2
  simp [faceList, pairOf, List.getElem?_append_left, hk, hFk]

theorem tdx_faceList_side2 (T1 T2 : ClusterType) (L a : ℕ) (order : List (ℕ × ℕ)) {k : ℕ}
    {F : List (Fin T2.n)} (hF : T2.faces[k]? = some F) :
    (faceList (pairOf T1 T2 L a order))[k + T1.faces.length + 1]? = some (2, F.map Fin.val) := by
  simp [faceList, pairOf, List.getElem?_append_right, hF, List.getElem?_map]

/-- **No contact for two row-covered types.** In a realization of `pairOf T1 T2 L a order`, a cluster vertex whose
real vertex is an f-position is a path vertex. -/
theorem tdx_noContact_pair {H : HK.HKData G} {f : H.ρ.Face} {T1 T2 : ClusterType} {L a : ℕ}
    {order : List (ℕ × ℕ)} (Rl : Realization H (pairOf T1 T2 L a order) f) (h4 : 4 ≤ L)
    (hc1 : tdxRowCovT T1 = true) (hc2 : tdxRowCovT T2 = true) :
    ∀ s v j, (s = 1 ∧ v < T1.n ∨ s = 2 ∧ v < T2.n) → j < L → Rl.Vr s v = Rl.R j →
      (s = 1 ∧ v ∈ T1.path.map Fin.val) ∨ (s = 2 ∧ v ∈ T2.path.map Fin.val) := by
  intro s v j hsv hj hvj
  have h4' : 4 ≤ (pairOf T1 T2 L a order).L := h4
  have hPL : (pairOf T1 T2 L a order).L = L := rfl
  rcases hsv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · by_cases hnp : v ∈ T1.path.map Fin.val
    · exact Or.inl ⟨rfl, hnp⟩
    exfalso
    obtain ⟨k, t, hw⟩ := tdx_rowCov_spec hc1 hv hnp
    obtain ⟨F, hF, hvF, hu1F, hu2F, ht⟩ := tdx_rowWit_spec hw
    have hlen : t + 1 < (pairOf T1 T2 L a order).path1.length := by simpa [pairOf] using ht
    have hm : (pairOf T1 T2 L a order).path1.length ≤ L := Rl.hm1
    have hr1 := Rl.hpath1 t (by omega)
    have hr2 := Rl.hpath1 (t + 1) hlen
    have hk2 : t + 1 = (t + 1) % L := (Nat.mod_eq_of_lt (by omega)).symm
    have hrange : ∀ w ∈ (pairOf T1 T2 L a order).path1, w < (pairOf T1 T2 L a order).n1 :=
      Rl.hrange1
    have hjt : j ≠ t := by
      intro hjt
      rw [hjt] at hvj
      have hu : (pairOf T1 T2 L a order).path1.getD t 0 < (pairOf T1 T2 L a order).n1 :=
        hrange _ (getD_mem_list _ (by omega))
      have hne : v ≠ (pairOf T1 T2 L a order).path1.getD t 0 := by
        intro he
        apply hnp
        show v ∈ (pairOf T1 T2 L a order).path1
        rw [he]
        exact getD_mem_list _ (by omega)
      exact Rl.hVinj 1 v _ (Or.inl ⟨rfl, hv, hu⟩) hne (hvj.trans hr1.symm)
    have hjt1 : j ≠ t + 1 := by
      intro hjt
      rw [hjt] at hvj
      have hu : (pairOf T1 T2 L a order).path1.getD (t + 1) 0 < (pairOf T1 T2 L a order).n1 :=
        hrange _ (getD_mem_list _ hlen)
      have hne : v ≠ (pairOf T1 T2 L a order).path1.getD (t + 1) 0 := by
        intro he
        apply hnp
        show v ∈ (pairOf T1 T2 L a order).path1
        rw [he]
        exact getD_mem_list _ hlen
      exact Rl.hVinj 1 v _ (Or.inl ⟨rfl, hv, hu⟩) hne (hvj.trans hr2.symm)
    exact tdx_noContact_face Rl h4' (tdx_faceList_side1 T1 T2 L a order hF) one_ne_zero hvF hu1F hu2F
      (by omega) hk2 hr1 hr2 hj hjt hjt1 hvj
  · by_cases hnp : v ∈ T2.path.map Fin.val
    · exact Or.inr ⟨rfl, hnp⟩
    exfalso
    obtain ⟨k, t, hw⟩ := tdx_rowCov_spec hc2 hv hnp
    obtain ⟨F, hF, hvF, hu1F, hu2F, ht⟩ := tdx_rowWit_spec hw
    have hlen : t + 1 < (pairOf T1 T2 L a order).path2.length := by simpa [pairOf] using ht
    have hL0 : 0 < L := by omega
    have hr1 := Rl.hpath2 t (by omega)
    have hr2 := Rl.hpath2 (t + 1) hlen
    have hk1 : (a + t) % L < L := Nat.mod_lt _ hL0
    have hk2 : (a + (t + 1)) % L = ((a + t) % L + 1) % L := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hrange : ∀ w ∈ (pairOf T1 T2 L a order).path2, w < (pairOf T1 T2 L a order).n2 :=
      Rl.hrange2
    have hjt : j ≠ (a + t) % L := by
      intro hjt
      have hu : (pairOf T1 T2 L a order).path2.getD t 0 < (pairOf T1 T2 L a order).n2 :=
        hrange _ (getD_mem_list _ (by omega))
      have hne : v ≠ (pairOf T1 T2 L a order).path2.getD t 0 := by
        intro he
        apply hnp
        show v ∈ (pairOf T1 T2 L a order).path2
        rw [he]
        exact getD_mem_list _ (by omega)
      apply Rl.hVinj 2 v _ (Or.inr ⟨rfl, hv, hu⟩) hne
      rw [hvj, hjt]
      exact hr1.symm
    have hjt1 : j ≠ (a + (t + 1)) % L := by
      intro hjt
      have hu : (pairOf T1 T2 L a order).path2.getD (t + 1) 0 < (pairOf T1 T2 L a order).n2 :=
        hrange _ (getD_mem_list _ hlen)
      have hne : v ≠ (pairOf T1 T2 L a order).path2.getD (t + 1) 0 := by
        intro he
        apply hnp
        show v ∈ (pairOf T1 T2 L a order).path2
        rw [he]
        exact getD_mem_list _ hlen
      apply Rl.hVinj 2 v _ (Or.inr ⟨rfl, hv, hu⟩) hne
      rw [hvj, hjt]
      exact hr2.symm
    exact tdx_noContact_face Rl h4' (tdx_faceList_side2 T1 T2 L a order hF) two_ne_zero hvF hu1F hu2F
      hk1 hk2 hr1 hr2 hj hjt hjt1 hvj

#print axioms tdx_noContact_pair

end Erdos64.Planar.HK.S3.Tree
