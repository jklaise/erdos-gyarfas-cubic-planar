/-
Erdős Problem 64 for cubic planar graphs: the realized labels of a T4 witness (Track S3T, item 2, layer four).

Layer four starts from the decided cycles of the configuration. A decided cycle position carries a label
`ℓ`. The label is decided in the state, and its real vertex is the vertex of the configuration position.
These facts let the vertices of a constructed cluster be read as real vertices.
-/
module

public import Erdos64.Planar.HK.S3.TreeT4Phi
public import Erdos64.Planar.HK.S3.TreeT4Sound

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A position of a decided cycle carries a label, and the decided cycle has that label there. -/
theorem decidedCycle_get : ∀ (c : List (Option ℕ)) (x : List ℕ), decidedCycle c = some x →
    ∀ (p : ℕ) (hp : p < c.length), ∃ ℓ, c[p]? = some (some ℓ) ∧ x[p]? = some ℓ
  | [], x, h, p, hp => by simp at hp
  | none :: _, x, h, p, hp => by simp [decidedCycle] at h
  | some ℓ :: cs, x, h, p, hp => by
    simp only [decidedCycle, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    cases p with
    | zero => exact ⟨ℓ, by simp, by simp⟩
    | succ p =>
      obtain ⟨ℓ', h1, h2⟩ := decidedCycle_get cs r hr p (by simpa using hp)
      exact ⟨ℓ', by simpa using h1, by simpa using h2⟩

/-- A decided list of cycles gives a decided cycle at each position. -/
theorem decidedCycles_get' : ∀ (cs : List (List (Option ℕ))) (cfg : List (List ℕ)),
    decidedCycles cs = some cfg → ∀ (ci : ℕ) (c : List (Option ℕ)), cs[ci]? = some c →
      ∃ x, cfg[ci]? = some x ∧ decidedCycle c = some x
  | [], cfg, h, ci, c, hc => by simp at hc
  | c0 :: cs, cfg, h, ci, c, hc => by
    simp only [decidedCycles, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x0, hx0, r, hr, rfl⟩ := h
    cases ci with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨x0, by simp, hx0⟩
    | succ ci =>
      simp only [List.getElem?_cons_succ] at hc
      obtain ⟨y, hy, hdy⟩ := decidedCycles_get' cs r hr ci c hc
      exact ⟨y, by simpa using hy, hdy⟩

/-- Layer four, the realized label. A configuration position of a cluster face is realized by `R` of its
decided label, and that label is in the state. -/
theorem cfg_real {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) {st : State}
    (hG : Good Rl st) {cfg : List (List ℕ)} (hcfg : decidedCycles (cfgLabels P st) = some cfg)
    {ci side : ℕ} {cyc : List ℕ} (hcf : (clusterFaces P)[ci]? = some (side, cyc)) (hs : side ≠ 0)
    {x : List ℕ} (hx : cfg[ci]? = some x) {p : ℕ} (hp : p < cyc.length) :
    ∃ ℓ, x[p]? = some ℓ ∧ H.ρ.fvert (Rl.Dr (ci + 1)) p = Rl.R ℓ ∧ ℓ ∈ st.map Prod.snd := by
  have hc : (cfgLabels P st)[ci]? = some (labFace st (side, cyc)) := by
    simp [cfgLabels, hcf]
  obtain ⟨x', hx', hdec⟩ := decidedCycles_get' _ _ hcfg ci _ hc
  have hxx : x' = x := by
    rw [hx'] at hx
    exact Option.some.inj hx
  subst hxx
  have hlab : (labFace st (side, cyc))[p]? = some (labOfVert st side (cyc.getD p 0)) := by
    simp [labFace, List.getElem?_map, List.getD_eq_getElem?_getD, hp]
  obtain ⟨ℓ, h1, h2⟩ := decidedCycle_get _ _ hdec p (by simp [labFace]; exact hp)
  have hv : labOfVert st side (cyc.getD p 0) = some ℓ := by
    rw [hlab] at h1
    exact Option.some.inj h1
  have hlk : lkp st (side, cyc.getD p 0) = some ℓ := by
    unfold labOfVert at hv
    rw [if_neg hs] at hv
    exact hv
  have hmem : ((side, cyc.getD p 0), ℓ) ∈ st := lkp_mem' _ _ _ hlk
  have hface := Rl.hface (ci + 1) side cyc (by
    rw [faceList_getElem?_succ]
    exact hcf) p hp
  refine ⟨ℓ, h2, ?_, List.mem_map.2 ⟨_, hmem, rfl⟩⟩
  rw [hface]
  exact hG.1 (side, cyc.getD p 0) ℓ hmem

/-- The entries added by reading one face are read at a position of the face. -/
theorem addFace_fold_entries (cyc F : List ℕ) (r : ℕ) : ∀ (n : ℕ) (phi acc : List (ℕ × ℕ)),
    (List.range n).foldlM (fun acc i =>
      let v := F.getD i 0
      let x := cyc.getD ((r + i) % F.length) 0
      match List.lookup v acc with
      | some y => if y = x then some acc else none
      | none => some ((v, x) :: acc)) phi = some acc →
    ∀ e ∈ acc, e ∈ phi ∨ ∃ i < n, e = (F.getD i 0, cyc.getD ((r + i) % F.length) 0)
  | 0, phi, acc, h, e, he => by
    simp only [List.range_zero, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact Or.inl he
  | n + 1, phi, acc, h, e, he => by
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    have hgb : (match List.lookup (F.getD n 0) a with
        | some y => if y = cyc.getD ((r + n) % F.length) 0 then some a else none
        | none => some ((F.getD n 0, cyc.getD ((r + n) % F.length) 0) :: a)) = some acc := by
      simpa [List.foldlM_cons, List.foldlM_nil] using hb
    have ih := addFace_fold_entries cyc F r n phi a ha
    cases hl : List.lookup (F.getD n 0) a with
    | some y =>
      simp only [hl] at hgb
      split at hgb
      · cases hgb
        rcases ih e he with h1 | ⟨i, hi, hie⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, by omega, hie⟩
      · cases hgb
    | none =>
      simp only [hl] at hgb
      cases hgb
      rcases List.mem_cons.1 he with rfl | he'
      · exact Or.inr ⟨n, by omega, rfl⟩
      · rcases ih e he' with h1 | ⟨i, hi, hie⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, by omega, hie⟩

/-- The entries of the witness map come from the path or from a position of an internal face. -/
theorem zip_fold_entries (cfg : List (List ℕ)) : ∀ (L : List (List ℕ × (ℕ × ℕ)))
    (phi0 phi' : List (ℕ × ℕ)),
    L.foldlM (fun (acc : List (ℕ × ℕ)) (p : List ℕ × (ℕ × ℕ)) =>
      match cfg[p.2.1]? with
      | none => none
      | some cyc => if cyc.length = p.1.length then addFace cyc p.1 p.2.2 acc else none) phi0 =
        some phi' →
    ∀ e ∈ phi', e ∈ phi0 ∨ ∃ p ∈ L, ∃ cyc, cfg[p.2.1]? = some cyc ∧ cyc.length = p.1.length ∧
      ∃ i < p.1.length, e = (p.1.getD i 0, cyc.getD ((p.2.2 + i) % p.1.length) 0)
  | [], phi0, phi', h, e, he => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact Or.inl he
  | p :: L', phi0, phi', h, e, he => by
    rw [List.foldlM_cons] at h
    obtain ⟨b, hb, hrest⟩ := Option.bind_eq_some_iff.1 h
    have hp : ∃ cyc, cfg[p.2.1]? = some cyc ∧ cyc.length = p.1.length ∧
        addFace cyc p.1 p.2.2 phi0 = some b := by
      split at hb
      · simp at hb
      · rename_i cyc hcyc
        split at hb
        · rename_i hlen
          exact ⟨cyc, hcyc, hlen, hb⟩
        · simp at hb
    obtain ⟨cyc, hcyc, hlen, hadd⟩ := hp
    have hent := zip_fold_entries cfg L' b phi' hrest e he
    rcases hent with h1 | ⟨q, hq, cyc', hcq, hl', i, hi, hie⟩
    · -- the entry is in `b`
      unfold addFace at hadd
      rcases addFace_fold_entries cyc p.1 p.2.2 p.1.length phi0 b hadd e h1 with h2 | ⟨i, hi, hie⟩
      · exact Or.inl h2
      · exact Or.inr ⟨p, List.mem_cons_self, cyc, hcyc, hlen, i, hi, hie⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, cyc', hcq, hl', i, hi, hie⟩

/-- Every label of the witness map is below `L`, or is decided in the state. -/
theorem phi_valid {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) {st : State}
    (hG : Good Rl st) {cfg : List (List ℕ)} (hcfg : decidedCycles (cfgLabels P st) = some cfg)
    {T : ClusterType} {w : T4Witness} (hpath : (natPath T).length ≤ P.L)
    {phi : List (ℕ × ℕ)} (hphi : t4Fold P cfg T w = some phi) :
    ∀ e ∈ phi, e.2 < P.L ∨ e.2 ∈ st.map Prod.snd := by
  intro e he
  unfold t4Fold at hphi
  rcases zip_fold_entries cfg _ _ phi hphi e he with h1 | ⟨p, hp, cyc, hcyc, hlen, i, hi, hie⟩
  · left
    obtain ⟨i, hi, hie⟩ := List.mem_map.1 h1
    rw [← hie]
    have hi' : i < (natPath T).length := List.mem_range.1 hi
    change (w.a + i) % P.L < P.L
    exact Nat.mod_lt _ (by omega)
  · right
    obtain ⟨hcfgLen, hcfgEl⟩ := decidedCycles_spec _ _ hcfg
    have hlt : p.2.1 < cfg.length := (List.getElem?_eq_some_iff.1 hcyc).1
    have hcfl : p.2.1 < (clusterFaces P).length := by
      have : (cfgLabels P st).length = (clusterFaces P).length := by simp [cfgLabels]
      omega
    have hcf : (clusterFaces P)[p.2.1]? = some ((clusterFaces P)[p.2.1]) :=
      List.getElem?_eq_getElem hcfl
    have hmemfc : (clusterFaces P)[p.2.1] ∈ clusterFaces P := List.getElem_mem hcfl
    have hside : ((clusterFaces P)[p.2.1]).1 ≠ 0 := by
      have hmem' : (((clusterFaces P)[p.2.1]).1, ((clusterFaces P)[p.2.1]).2) ∈ clusterFaces P := by
        simpa using hmemfc
      rcases clusterFaces_side hmem' with h | h <;> omega
    have hlabEl : (cfgLabels P st)[p.2.1]? = some (labFace st (clusterFaces P)[p.2.1]) := by
      simp [cfgLabels, hcf]
    have hcycLen : cyc.length = ((clusterFaces P)[p.2.1]).2.length := by
      have := hcfgEl p.2.1 _ cyc hlabEl hcyc
      simpa [labFace] using this
    have hidx : (p.2.2 + i) % p.1.length < ((clusterFaces P)[p.2.1]).2.length := by
      have hlenpos : 0 < cyc.length := by omega
      rw [← hcycLen, ← hlen]
      exact Nat.mod_lt _ hlenpos
    obtain ⟨ℓ, hℓ, _, hmem⟩ := cfg_real Rl hG hcfg hcf (by simpa using hside) hcyc hidx
    rw [hie]
    have hval : cyc.getD ((p.2.2 + i) % p.1.length) 0 = ℓ := by
      rw [List.getD_eq_getElem?_getD, hℓ]
      rfl
    change cyc.getD ((p.2.2 + i) % p.1.length) 0 ∈ st.map Prod.snd
    rw [hval]
    exact hmem

end Erdos64.Planar.HK.S3.Tree
