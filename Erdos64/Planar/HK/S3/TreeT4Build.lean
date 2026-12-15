/-
Erdős Problem 64 for cubic planar graphs: the soundness of a T4 witness (Track S3T, item 2, layers four
and five).

Layer four builds the `Cluster` of the witness type from a passing check and a realization. The vertex
map sends a type vertex to the real vertex of its label, and the base dart is the shift of `Dr 0` by the
anchor. Layer five compares label lists of two configuration faces on one real face (`label_sub`). The
main theorem `t4_sound` says that a passing check on two realized clusters contradicts `c1 ∈ PiF`.
-/
module

public import Erdos64.Planar.HK.S3.TreeT4Cluster
public import Erdos64.Planar.HK.S3.TreeReal
public import Erdos64.Planar.HK.S3.TreeBridge

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A found value of `lookup` is a member of the list. -/
theorem lookup_mem_of : ∀ (phi : List (ℕ × ℕ)) (v ℓ : ℕ), List.lookup v phi = some ℓ → (v, ℓ) ∈ phi
  | [], v, ℓ, h => by simp at h
  | (k, x) :: rest, v, ℓ, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hvk
      cases h
      have hkv : v = k := by simpa using hvk
      subst hkv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem_of rest v ℓ h)

/-- The initial map of the path: the label of the `i`-th path vertex is `(a + i) mod L`. -/
theorem lookup_range_map (l : List ℕ) (g : ℕ → ℕ) (hnd : l.Nodup) :
    ∀ (n : ℕ), ∀ i < n, i < l.length →
      List.lookup (l.getD i 0) ((List.range n).map (fun j => (l.getD j 0, g j))) = some (g i)
  | 0, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, hi, hil => by
    rw [List.range_succ, List.map_append, List.lookup_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
    · rw [lookup_range_map l g hnd n i hlt hil]
      rfl
    · subst heq
      have hpre : List.lookup (l.getD i 0) ((List.range i).map (fun j => (l.getD j 0, g j))) = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        have hji : j < i := List.mem_range.1 hj
        have hne : l.getD i 0 ≠ l.getD j 0 := fun heq => by
          have := getD_inj_of_nodup hnd hil (by omega : j < l.length) heq
          omega
        simpa [bne_iff_ne] using hne
      rw [hpre]
      simp [List.lookup]

/-- The vertex numbers of the path, read by position. -/
theorem natPath_getD (T : ClusterType) (i : Fin T.path.length) :
    (natPath T).getD i.val 0 = (T.path.get i).val := by
  simp [natPath, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]

/-- The labels of the path in a passing fold: path vertex `i` carries the label `(a + i) mod L`. -/
theorem lookup_path_of_fold (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness)
    {phi : List (ℕ × ℕ)} (hphi : t4Fold P cfg T w = some phi) (hnd : (natPath T).Nodup) (i : ℕ)
    (hi : i < (natPath T).length) :
    List.lookup ((natPath T).getD i 0) phi = some ((w.a + i) % P.L) := by
  unfold t4Fold at hphi
  have h1 := lookup_range_map (natPath T) (fun j => (w.a + j) % P.L) hnd (natPath T).length i hi hi
  exact (zip_fold_spec cfg _ _ phi hphi).2 _ _ h1

/-- A label below `L` is the real vertex of the first face. -/
theorem real_path_label {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {p : ℕ} (hp : p < P.L) : H.ρ.fvert (Rl.Dr 0) p = Rl.R p := by
  have hf : (faceList P)[0]? = some (0, List.range P.L) := rfl
  have hpl : p < (List.range P.L).length := by simpa using hp
  rw [Rl.hR0 p hp, Rl.hface 0 0 (List.range P.L) hf p hpl]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hp]

/-- The length of the cluster face with index `i` is the length of its real face. -/
theorem clus_len {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f) {i s : ℕ}
    {cyc : List ℕ} (hi : (clusterFaces P)[i]? = some (s, cyc)) :
    H.ρ.faceLen (H.ρ.face (Rl.Dr (i + 1))) = cyc.length :=
  Rl.hlen (i + 1) s cyc ((faceList_getElem?_succ P i).trans hi)

/-- A decided cycle has the length of its cluster face. -/
theorem cfg_face_len {P : Pair} {st : State} {cfg : List (List ℕ)}
    (hcfg : decidedCycles (cfgLabels P st) = some cfg) {i s : ℕ} {cyc : List ℕ}
    (hi : (clusterFaces P)[i]? = some (s, cyc)) {x : List ℕ} (hx : cfg[i]? = some x) :
    x.length = cyc.length := by
  have hc : (cfgLabels P st)[i]? = some (labFace st (s, cyc)) := by
    simp [cfgLabels, hi]
  have := (decidedCycles_spec _ _ hcfg).2 i _ x hc hx
  simpa [labFace] using this

/-- A passing check gives, for each internal face, a cluster face of the same length. -/
theorem clus_face_core {P : Pair} {st : State} {cfg : List (List ℕ)}
    (hcfg : decidedCycles (cfgLabels P st) = some cfg) {T : ClusterType} {w : T4Witness}
    (hcore : t4CheckCore P cfg T w = true) {k : ℕ} {F : List ℕ} {p : ℕ × ℕ}
    (hF : (natFaces T)[k]? = some F) (hp : w.img[k]? = some p) :
    ∃ side cyc, (clusterFaces P)[p.1]? = some (side, cyc) ∧ cyc.length = F.length := by
  obtain ⟨cyc', hcyc', hlen'⟩ := (t4CheckCore_img P cfg T w hcore).2 k F p hF hp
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

/-- The cluster faces of a passing check: each matched face has a side different from `0`. -/
theorem img_facts {P : Pair} {st : State} {cfg : List (List ℕ)}
    (hcfg : decidedCycles (cfgLabels P st) = some cfg) {T : ClusterType} {w : T4Witness}
    (hcore : t4CheckCore P cfg T w = true) :
    ∀ q ∈ w.img, ∃ s cyc x, (clusterFaces P)[q.1]? = some (s, cyc) ∧ s ≠ 0 ∧
      cfg[q.1]? = some x := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
  have hkT : k < (natFaces T).length := by
    rw [← (t4CheckCore_img P cfg T w hcore).1]
    exact hk
  obtain ⟨F, hF⟩ : ∃ F, (natFaces T)[k]? = some F := ⟨_, List.getElem?_eq_getElem hkT⟩
  have hp : w.img[k]? = some w.img[k] := List.getElem?_eq_getElem hk
  obtain ⟨x, hx, -⟩ := (t4CheckCore_img P cfg T w hcore).2 k F _ hF hp
  obtain ⟨side, cyc, hcf, -⟩ := clus_face_core hcfg hcore hF hp
  have hmem : (side, cyc) ∈ clusterFaces P := List.mem_of_getElem? hcf
  have hs : side ≠ 0 := by
    rcases clusterFaces_side hmem with h | h <;> omega
  exact ⟨side, cyc, x, hcf, hs, hx⟩

/-- Layer four. A passing check, with a realization of the labels, gives a real `Cluster` of the
witness type whose faces contain the faces of all matched configuration faces. The vertex map sends
a type vertex to the real vertex of its label. The base dart is the shift of `Dr 0` by the anchor. -/
theorem t4_cluster {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {cfg : List (List ℕ)}
    (hcfg : decidedCycles (cfgLabels P st) = some cfg) {T : ClusterType} {w : T4Witness}
    (hT : orientedTypes[w.t]? = some T) (hcore : t4CheckCore P cfg T w = true) :
    ∃ cl : Cluster H f, ∀ q ∈ w.img, H.ρ.face (Rl.Dr (q.1 + 1)) ∈ cl.faceSet := by
  have hnatLen : (natFaces T).length = T.faces.length := by simp [natFaces]
  have himgLen : w.img.length = (natFaces T).length := (t4CheckCore_img P cfg T w hcore).1
  have hFget : ∀ m : Fin T.faces.length,
      (natFaces T)[m.1]? = some ((T.faces.get m).map Fin.val) := by
    intro m
    simp [natFaces, List.getElem?_map, List.getElem?_eq_getElem m.2]
  have hdat : ∀ m : Fin T.faces.length, ∃ q : ℕ × ℕ, w.img[m.1]? = some q ∧ ∃ side cyc x,
      (clusterFaces P)[q.1]? = some (side, cyc) ∧ side ≠ 0 ∧ cfg[q.1]? = some x ∧
        cyc.length = (T.faces.get m).length := by
    intro m
    have hk : m.1 < w.img.length := by rw [himgLen, hnatLen]; exact m.2
    obtain ⟨q, hq⟩ : ∃ q, w.img[m.1]? = some q := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨side, cyc, hcf, hlenc⟩ := clus_face_core hcfg hcore (hFget m) hq
    have hmem : (side, cyc) ∈ clusterFaces P := List.mem_of_getElem? hcf
    have hs : side ≠ 0 := by
      rcases clusterFaces_side hmem with h | h <;> omega
    obtain ⟨x, hx, -⟩ := (t4CheckCore_img P cfg T w hcore).2 m.1 _ q (hFget m) hq
    exact ⟨q, hq, side, cyc, x, hcf, hs, hx, by rw [hlenc, List.length_map]⟩
  choose pq hpq side cyc x hcf hs hx hlen using hdat
  have hTmem : T ∈ orientedTypes := List.mem_of_getElem? hT
  obtain ⟨phi, hphi, _, hsnd, hlab⟩ := t4CheckCore_phi P cfg T w hcore
  have hpathLen : (natPath T).length ≤ P.L := (t4CheckCore_path P cfg T w hcore).1
  have hnd : (natPath T).Nodup := (t4CheckCore_path P cfg T w hcore).2
  have hvalid := phi_valid Rl hG hcfg hpathLen hphi
  have hlabEx : ∀ v < T.n, ∃ ℓ, List.lookup v phi = some ℓ := by
    intro v hv
    cases hl : List.lookup v phi with
    | none =>
      have := hlab v hv
      simp [hl] at this
    | some ℓ => exact ⟨ℓ, rfl⟩
  have hinj : Function.Injective (fun v : Fin T.n => Rl.R ((List.lookup v.val phi).getD 0)) := by
    intro v v' hvv
    obtain ⟨ℓ, hℓ⟩ := hlabEx v.val v.isLt
    obtain ⟨ℓ', hℓ'⟩ := hlabEx v'.val v'.isLt
    simp only [hℓ, hℓ', Option.getD_some] at hvv
    have hm1 := lookup_mem_of phi _ _ hℓ
    have hm2 := lookup_mem_of phi _ _ hℓ'
    have heq : ℓ = ℓ' := hG.2.2 ℓ ℓ' (hvalid _ hm1) (hvalid _ hm2) hvv
    subst heq
    have hpair := List.inj_on_of_nodup_map hsnd hm1 hm2 rfl
    exact Fin.ext (congrArg Prod.fst hpair)
  have hpathEq : ∀ i : Fin T.path.length, Rl.R ((List.lookup (T.path.get i).val phi).getD 0)
      = H.ρ.fvert (H.ρ.fdart (Rl.Dr 0) w.a) i.val := by
    intro i
    have hi : i.val < (natPath T).length := by simp [natPath]
    have hv := natPath_getD T i
    have hlk := lookup_path_of_fold P cfg T w hphi hnd i.val hi
    rw [hv] at hlk
    have hL : 0 < P.L := by omega
    have hmod : H.ρ.fvert (Rl.Dr 0) ((w.a + i.val) % P.L)
        = H.ρ.fvert (Rl.Dr 0) (w.a + i.val) := by
      rw [fvert_mod_faceLen H (Rl.Dr 0) (w.a + i.val), Rl.face0, Rl.len0]
    rw [hlk, Option.getD_some, ← real_path_label Rl (Nat.mod_lt (w.a + i.val) hL), hmod,
      fvert_fdart_shift H (Rl.Dr 0) w.a i.val, Nat.add_comm i.val w.a]
  have hdne : ∀ m : Fin T.faces.length,
      H.ρ.face (H.ρ.fdart (Rl.Dr ((pq m).1 + 1)) (pq m).2) ≠ f :=
    fun m => t4_shift_face_ne Rl (hcf m) (hs m) (pq m).2
  have hdlen : ∀ m : Fin T.faces.length,
      H.ρ.faceLen (H.ρ.face (H.ρ.fdart (Rl.Dr ((pq m).1 + 1)) (pq m).2)) = (T.faces.get m).length :=
    fun m => (t4_shift_face_len Rl (hcf m) (pq m).2).trans (hlen m)
  have hdvert : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
      H.ρ.fvert (H.ρ.fdart (Rl.Dr ((pq m).1 + 1)) (pq m).2) i.val
        = Rl.R ((List.lookup ((T.faces.get m).get i).val phi).getD 0) := by
    intro m i
    have hmemz : ((T.faces.get m).map Fin.val, pq m) ∈ (natFaces T).zip w.img :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hFget m, hpq m⟩)
    obtain ⟨cyc', hcyc', hlook⟩ := (zip_fold_spec cfg _ _ phi hphi).1 _ hmemz
    have hcyc2 : cfg[(pq m).1]? = some cyc' := hcyc'
    have hlook2 : ∀ i < ((T.faces.get m).map Fin.val).length,
        List.lookup (((T.faces.get m).map Fin.val).getD i 0) phi
          = some (cyc'.getD (((pq m).2 + i) % ((T.faces.get m).map Fin.val).length) 0) := hlook
    have hxeq : cyc' = x m := by
      have h3 : some (x m) = some cyc' := (hx m).symm.trans hcyc2
      exact (Option.some.inj h3).symm
    have hval : ((T.faces.get m).map Fin.val).getD i.val 0 = ((T.faces.get m).get i).val := by
      simp [List.getD_eq_getElem?_getD]
    have hl := hlook2 i.val (by simpa using i.isLt)
    rw [hval, hxeq] at hl
    simp only [List.length_map] at hl
    rw [hl, Option.getD_some]
    have hNpos : 0 < (T.faces.get m).length := by
      have := i.isLt
      omega
    have hq : ((pq m).2 + i.val) % (T.faces.get m).length < (cyc m).length := by
      rw [hlen m]
      exact Nat.mod_lt _ hNpos
    obtain ⟨ℓ, hℓ, hfv, -⟩ := cfg_real Rl hG hcfg (hcf m) (hs m) (hx m) hq
    rw [fvert_fdart_shift H (Rl.Dr ((pq m).1 + 1)) (pq m).2 i.val, Nat.add_comm i.val (pq m).2,
      fvert_mod_faceLen H (Rl.Dr ((pq m).1 + 1)) ((pq m).2 + i.val), clus_len Rl (hcf m), hlen m,
      hfv, List.getD_eq_getElem?_getD, hℓ, Option.getD_some]
  have hface0 : H.ρ.face (H.ρ.fdart (Rl.Dr 0) w.a) = f := by
    rw [H.ρ.face_fdart]
    exact Rl.face0
  refine ⟨⟨T, hTmem, H.ρ.fdart (Rl.Dr 0) w.a, hface0,
    fun v => Rl.R ((List.lookup v.val phi).getD 0), hinj, hpathEq,
    fun m => H.ρ.fdart (Rl.Dr ((pq m).1 + 1)) (pq m).2, hdne, hdlen, hdvert⟩, ?_⟩
  intro r hr
  obtain ⟨k, hk, hrk⟩ := List.mem_iff_getElem.1 hr
  have hkT : k < T.faces.length := by
    rw [← hnatLen, ← himgLen]
    exact hk
  have hqk : pq ⟨k, hkT⟩ = r := by
    have h1 : w.img[k]? = some (pq ⟨k, hkT⟩) := hpq ⟨k, hkT⟩
    rw [List.getElem?_eq_getElem hk] at h1
    exact (Option.some.inj h1).symm.trans hrk
  refine (Cluster.mem_faceSet_iff _ _).2 ⟨⟨k, hkT⟩, ?_⟩
  show H.ρ.face (H.ρ.fdart (Rl.Dr ((pq ⟨k, hkT⟩).1 + 1)) (pq ⟨k, hkT⟩).2) = _
  rw [H.ρ.face_fdart, hqk]

/-- Two lists of labels with the same members have equal label sets. -/
theorem setEq_of_mem {A B : List ℕ} (h1 : ∀ ℓ ∈ A, ℓ ∈ B) (h2 : ∀ ℓ ∈ B, ℓ ∈ A) :
    setEq A B = true := by
  unfold setEq
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun ℓ hℓ => by simpa using h1 ℓ hℓ, fun ℓ hℓ => by simpa using h2 ℓ hℓ⟩

/-- Layer five, the key step. Two configuration faces on one real face have decided labels that
form the same list: each label of the first face is a label of the second. -/
theorem label_sub {H : HK.HKData G} {P : Pair} {f : H.ρ.Face} (Rl : Realization H P f)
    {st : State} (hG : Good Rl st) {cfg : List (List ℕ)}
    (hcfg : decidedCycles (cfgLabels P st) = some cfg) {i s : ℕ} {cyc : List ℕ}
    (hi : (clusterFaces P)[i]? = some (s, cyc)) (hs : s ≠ 0)
    {i' s' : ℕ} {cyc' : List ℕ} (hi' : (clusterFaces P)[i']? = some (s', cyc')) (hs' : s' ≠ 0)
    {x x' : List ℕ} (hx : cfg[i]? = some x) (hx' : cfg[i']? = some x')
    (hface : H.ρ.face (Rl.Dr (i + 1)) = H.ρ.face (Rl.Dr (i' + 1))) :
    ∀ ℓ ∈ x, ℓ ∈ x' := by
  obtain ⟨j, -, hfd⟩ := H.ρ.exists_fdart_eq (Rl.Dr (i' + 1)) hface
  have hlen1 := clus_len Rl hi
  have hlen2 := clus_len Rl hi'
  have hxlen := cfg_face_len hcfg hi hx
  have hlenEq : cyc.length = cyc'.length := by
    rw [← hlen1, ← hlen2, hface]
  intro ℓ hℓ
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hℓ
  have hq' : q < cyc.length := by
    rw [← hxlen]
    exact hq
  have hN : 0 < cyc'.length := by omega
  obtain ⟨ℓ1, hℓ1, hfv1, hd1⟩ := cfg_real Rl hG hcfg hi hs hx hq'
  have hpos : (j + q) % cyc'.length < cyc'.length := Nat.mod_lt _ hN
  obtain ⟨ℓ2, hℓ2, hfv2, hd2⟩ := cfg_real Rl hG hcfg hi' hs' hx' hpos
  have hEq : H.ρ.fvert (Rl.Dr (i + 1)) q
      = H.ρ.fvert (Rl.Dr (i' + 1)) ((j + q) % cyc'.length) := by
    rw [← hfd, fvert_fdart_shift H (Rl.Dr (i' + 1)) j q, Nat.add_comm q j,
      fvert_mod_faceLen H (Rl.Dr (i' + 1)) (j + q), hlen2]
  have hR : Rl.R ℓ1 = Rl.R ℓ2 := by
    rw [← hfv1, ← hfv2, hEq]
  have hgood : ℓ1 = ℓ2 := hG.2.2 ℓ1 ℓ2 (Or.inr hd1) (Or.inr hd2) hR
  have h1 : x[q] = ℓ1 := by
    rw [List.getElem?_eq_getElem hq] at hℓ1
    exact Option.some.inj hℓ1
  rw [h1, hgood]
  exact List.mem_of_getElem? hℓ2

/-- The cover and the extra clauses of a passing check. Every cluster-1 face index is matched, and
some matched face of cluster 2 has a label set different from every cluster-1 face. -/
theorem t4CheckCore_cover (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness)
    (h : t4CheckCore P cfg T w = true) :
    (∀ j < P.faces1.length, ∃ p ∈ w.img, p.1 = j) ∧
      ∃ p ∈ w.img, P.faces1.length ≤ p.1 ∧
        ∀ j < P.faces1.length, ¬ (setEq (cfg.getD p.1 []) (cfg.getD j []) = true) := by
  unfold t4CheckCore at h
  dsimp only at h
  rcases hF : t4Fold P cfg T w with _ | phi
  · rw [hF] at h
    split at h <;> simp at h
  · rw [hF] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        List.any_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false] at h
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, hcov⟩, hext⟩ := h
      exact ⟨hcov, hext⟩
    · simp at h

/-- The soundness of a T4 witness. A passing check on the labels of a realized pair of clusters gives
a cluster of the witness type that strictly contains the faces of `c1`. This contradicts `c1 ∈ PiF`. -/
theorem t4_sound {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128) {st : State}
    (hG : Good (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) st) {w : T4Witness}
    (h : t4Check (pairOf c1.T c2.T L a order) st w = true) (hPi : c1 ∈ PiF H f) : False := by
  obtain ⟨cfg, T, hcfg, hT, hcore⟩ := t4Check_split h
  obtain ⟨cl, hcl⟩ := t4_cluster (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hcfg hT hcore
  obtain ⟨hcov, p0, hp0, _, hext⟩ := t4CheckCore_cover _ cfg T w hcore
  have hent := img_facts hcfg hcore
  have hn1 : (pairOf c1.T c2.T L a order).faces1.length = c1.T.faces.length := by
    simp [pairOf]
  have hD : ∀ m : Fin c1.T.faces.length,
      (realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Dr (m.1 + 1) = c1.dart m :=
    fun m => drOf_one H c1 c2 m.1 m.2
  have hsub : c1.faceSet ⊆ cl.faceSet := by
    intro g hg
    obtain ⟨m, rfl⟩ := (c1.mem_faceSet_iff _).1 hg
    obtain ⟨q, hq, hq1⟩ := hcov m.1 (by rw [hn1]; exact m.2)
    have h1 := hcl q hq
    rw [hq1, hD m] at h1
    exact h1
  have hstrict : ∃ g ∈ cl.faceSet, g ∉ c1.faceSet := by
    refine ⟨H.ρ.face ((realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Dr (p0.1 + 1)),
      hcl p0 hp0, ?_⟩
    intro hg
    obtain ⟨m, hm⟩ := (c1.mem_faceSet_iff _).1 hg
    have hmP : m.1 < (pairOf c1.T c2.T L a order).faces1.length := by
      rw [hn1]
      exact m.2
    obtain ⟨q, hq, hq1⟩ := hcov m.1 hmP
    obtain ⟨s0, cyc0, x0, hcf0, hs0, hx0⟩ := hent p0 hp0
    obtain ⟨s1, cyc1, x1, hcf1, hs1, hx1⟩ := hent q hq
    have hface : H.ρ.face ((realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Dr (p0.1 + 1))
        = H.ρ.face ((realOf H c1 c2 L a order hL hd hm1 hm2 hL128).Dr (q.1 + 1)) := by
      rw [hq1, hD m, hm]
    have hx1' : cfg[m.1]? = some x1 := by
      rw [← hq1]
      exact hx1
    have hA := label_sub (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hcfg hcf0 hs0 hcf1 hs1
      hx0 hx1 hface
    have hB := label_sub (realOf H c1 c2 L a order hL hd hm1 hm2 hL128) hG hcfg hcf1 hs1 hcf0 hs0
      hx1 hx0 hface.symm
    have e0 : cfg.getD p0.1 [] = x0 := by
      simp [List.getD_eq_getElem?_getD, hx0]
    have e1 : cfg.getD m.1 [] = x1 := by
      simp [List.getD_eq_getElem?_getD, hx1']
    have hs' : setEq (cfg.getD p0.1 []) (cfg.getD m.1 []) = true := by
      rw [e0, e1]
      exact setEq_of_mem hA hB
    exact hext m.1 hmP hs'
  have hss : c1.faceSet ⊂ cl.faceSet := by
    obtain ⟨g, hgc, hg1⟩ := hstrict
    exact Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => hg1 (by rw [heq]; exact hgc)⟩
  exact not_ssubset_of_mem_piF hPi hss


end Erdos64.Planar.HK.S3.Tree
