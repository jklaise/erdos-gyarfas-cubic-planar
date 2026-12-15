/-
Erdős Problem 64 for cubic planar graphs: from a passing T4 check to the face data (Track S3T, item 2).

Layer two of the T4 soundness. A passing check `t4Check P st w = true` gives, for every internal face `k` of
the type, a cluster face index `ci` (the first component of `w.img[k]`) with a decided cycle of the same
length as the internal face. These facts are the input of the darts of `TreeT4Sound`.
-/
module

public import Erdos64.Planar.HK.S3.TreeT4

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

theorem decidedCycle_length : ∀ (c : List (Option ℕ)) (x : List ℕ),
    decidedCycle c = some x → x.length = c.length
  | [], x, h => by
    simp only [decidedCycle, Option.some.injEq] at h
    subst h
    rfl
  | none :: _, x, h => by simp [decidedCycle] at h
  | some ℓ :: cs, x, h => by
    simp only [decidedCycle, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    simp [decidedCycle_length cs r hr]

/-- The decided cycles keep the list length, and the length of each cycle. -/
theorem decidedCycles_spec : ∀ (cs : List (List (Option ℕ))) (cfg : List (List ℕ)),
    decidedCycles cs = some cfg → cfg.length = cs.length ∧
      ∀ (i : ℕ) (c : List (Option ℕ)) (x : List ℕ), cs[i]? = some c → cfg[i]? = some x →
        x.length = c.length
  | [], cfg, h => by
    simp only [decidedCycles, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i c x hc _ => by simp at hc⟩
  | c :: cs, cfg, h => by
    simp only [decidedCycles, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := decidedCycles_spec cs r hr
    refine ⟨by simp [hlen], fun i c' y hc hy => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hy
      subst hc
      subst hy
      exact decidedCycle_length c _ hx
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc hy
      exact hall i c' y hc hy

/-- A passing check on the decided cycles: the image list has one entry per internal face, and each
matched cycle has the length of its internal face. -/
theorem t4CheckCore_img (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness)
    (h : t4CheckCore P cfg T w = true) :
    w.img.length = (natFaces T).length ∧
      ∀ (k : ℕ) (F : List ℕ) (p : ℕ × ℕ), (natFaces T)[k]? = some F → w.img[k]? = some p →
        ∃ cyc, cfg[p.1]? = some cyc ∧ cyc.length = F.length := by
  unfold t4CheckCore at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨_, hlen⟩, hlenOK⟩, _⟩, _⟩ := hc
    refine ⟨hlen, fun k F p hF hp => ?_⟩
    have hmem : (F, p) ∈ (natFaces T).zip w.img := by
      exact List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hF, hp⟩)
    have := hlenOK (F, p) hmem
    simp only at this
    split at this
    · rename_i cyc hcyc
      exact ⟨cyc, hcyc, by simpa using this⟩
    · simp at this
  · simp at h

/-- A passing `t4Check` splits into the decided cycles and the type, and the core check passes. -/
theorem t4Check_split {P : Pair} {st : State} {w : T4Witness} (h : t4Check P st w = true) :
    ∃ cfg T, decidedCycles (cfgLabels P st) = some cfg ∧ orientedTypes[w.t]? = some T ∧
      t4CheckCore P cfg T w = true := by
  unfold t4Check at h
  cases hc : decidedCycles (cfgLabels P st) with
  | none => simp [hc] at h
  | some cfg =>
    cases hT : orientedTypes[w.t]? with
    | none => simp [hc, hT] at h
    | some T => exact ⟨cfg, T, rfl, rfl, by simpa [hc, hT] using h⟩

/-- Layer two. Each internal face `k` of the witness type is sent to a cluster face `(clusterFaces P)[p.1]`
with the same cycle length. -/
theorem t4_cluster_face_of_check {P : Pair} {st : State} {w : T4Witness} (h : t4Check P st w = true)
    {T : ClusterType} (hT : orientedTypes[w.t]? = some T) {k : ℕ} {F : List ℕ} {p : ℕ × ℕ}
    (hF : (natFaces T)[k]? = some F) (hp : w.img[k]? = some p) :
    ∃ side cyc, (clusterFaces P)[p.1]? = some (side, cyc) ∧ cyc.length = F.length := by
  obtain ⟨cfg, T', hcfg, hT', hcore⟩ := t4Check_split h
  rw [hT] at hT'
  cases hT'
  obtain ⟨_, himg⟩ := t4CheckCore_img P cfg T w hcore
  obtain ⟨cyc', hcyc', hlen'⟩ := himg k F p hF hp
  obtain ⟨hsp, hall⟩ := decidedCycles_spec _ _ hcfg
  have hlt0 : p.1 < cfg.length := (List.getElem?_eq_some_iff.1 hcyc').1
  have hlt : p.1 < (cfgLabels P st).length := by omega
  obtain ⟨lab, hlab⟩ : ∃ lab, (cfgLabels P st)[p.1]? = some lab :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  have hlen2 : cyc'.length = lab.length := hall p.1 _ _ hlab hcyc'
  simp only [cfgLabels, List.getElem?_map] at hlab
  obtain ⟨fc, hfc, hlabfc⟩ := Option.map_eq_some_iff.1 hlab
  have hlabLen : lab.length = fc.2.length := by
    rw [← hlabfc]
    simp [labFace]
  refine ⟨fc.1, fc.2, ?_, ?_⟩
  · rw [hfc]
  · omega

/-- The label map of a passing check: the fold of the faces gives `phi`, with distinct vertices, distinct
labels, every vertex of the type labelled, the path lengths and the anchoring as in `t4CheckCore`. -/
theorem t4CheckCore_phi (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness)
    (h : t4CheckCore P cfg T w = true) :
    ∃ phi, t4Fold P cfg T w = some phi ∧ (phi.map Prod.fst).Nodup ∧ (phi.map Prod.snd).Nodup ∧
      (∀ v < T.n, (List.lookup v phi).isSome) := by
  unfold t4CheckCore at h
  dsimp only at h
  rcases hF : t4Fold P cfg T w with _ | phi
  · rw [hF] at h
    split at h <;> simp at h
  · rw [hF] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
      obtain ⟨⟨⟨⟨hfst, hsnd⟩, hall⟩, _⟩, _⟩ := h
      exact ⟨phi, rfl, hfst, hsnd, fun v hv => hall v hv⟩
    · simp at h

/-- The path of a passing check is no longer than `L` and has distinct vertices. -/
theorem t4CheckCore_path (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness)
    (h : t4CheckCore P cfg T w = true) : (natPath T).length ≤ P.L ∧ (natPath T).Nodup := by
  unfold t4CheckCore at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1.1, hc.1.2⟩
  · simp at h

end Erdos64.Planar.HK.S3.Tree
