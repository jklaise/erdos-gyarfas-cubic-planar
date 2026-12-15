/-
Erdős Problem 64 for cubic planar graphs: the T4 leaf transfer under shortening, main statement (Track TDX).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortT4

/-!
# The T4 transfer, main statement

`tdx_t4Check_transfer`: a T4 witness that passes on the shortened pair gives a witness with the same type and face
images and a real anchor that passes on the real pair. See `TdxShortT4.lean` for the parts.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {used : ℕ → Bool}

/-- The condition part of `t4CheckCore`. -/
def tdxT4Cond (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness) : Bool :=
  decide ((natPath T).length ≤ P.L) && decide (w.img.length = (natFaces T).length) &&
    ((natFaces T).zip w.img).all (fun p =>
      match cfg[p.2.1]? with
      | some cyc => decide (cyc.length = p.1.length)
      | none => false) &&
    decide (natPath T).Nodup &&
    (List.range (natPath T).length).all (fun i => cfg.flatten.contains ((w.a + i) % P.L))

/-- The final part of `t4CheckCore`. -/
def tdxT4Final (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness)
    (phi : List (ℕ × ℕ)) : Bool :=
  decide (phi.map Prod.fst).Nodup && decide (phi.map Prod.snd).Nodup &&
    (List.range T.n).all (fun v => (List.lookup v phi).isSome) &&
    (List.range P.faces1.length).all (fun j => w.img.any (fun p => p.1 == j)) &&
    w.img.any (fun p => decide (P.faces1.length ≤ p.1) &&
      !((List.range P.faces1.length).any (fun j => setEq (cfg.getD p.1 []) (cfg.getD j []))))

theorem tdx_t4CheckCore_eq (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness) :
    t4CheckCore P cfg T w = if tdxT4Cond P cfg T w = true then
      (match t4Fold P cfg T w with
        | none => false
        | some phi => tdxT4Final P cfg T w phi) else false := rfl

theorem tdx_t4CheckCore_iff (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness) :
    t4CheckCore P cfg T w = true ↔ tdxT4Cond P cfg T w = true ∧
      ∃ phi, t4Fold P cfg T w = some phi ∧ tdxT4Final P cfg T w phi = true := by
  rw [tdx_t4CheckCore_eq]
  constructor
  · intro h
    split at h
    · rename_i hc
      refine ⟨hc, ?_⟩
      revert h
      cases t4Fold P cfg T w with
      | none => intro h; simp at h
      | some phi => intro h; exact ⟨phi, rfl, h⟩
    · exact absurd h (by decide)
  · rintro ⟨hc, phi, hf, hfin⟩
    rw [if_pos hc, hf]
    exact hfin

theorem tdx_getD_cfg_map (g : ℕ → ℕ) (cfg : List (List ℕ)) (j : ℕ) :
    (cfg.map (List.map g)).getD j [] = (cfg.getD j []).map g := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cfg[j]? <;> rfl

theorem tdx_getD_cfg_adm (Adm : ℕ → Prop) {cfg : List (List ℕ)} (hcfg : ∀ c ∈ cfg, ∀ x ∈ c, Adm x)
    (j : ℕ) : ∀ x ∈ cfg.getD j [], Adm x := by
  intro x hx
  rw [List.getD_eq_getElem?_getD] at hx
  rcases hc : cfg[j]? with _ | c
  · rw [hc] at hx
    simp at hx
  · rw [hc] at hx
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hc
    apply hcfg c (by rw [← hget]; exact List.getElem_mem hlt)
    simpa using hx

/-- **Transfer of `t4CheckCore`.** -/
theorem tdx_t4CheckCore_transfer (P P' : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness)
    (g : ℕ → ℕ) (Adm : ℕ → Prop) (hinj : ∀ x y, Adm x → Adm y → g x = g y → x = y)
    (hcfg : ∀ c ∈ cfg, ∀ x ∈ c, Adm x) (hP1 : P'.faces1 = P.faces1) (hKL : P'.L ≤ P.L) (A : ℕ)
    (hpath : ∀ i, i < (natPath T).length →
      (A + i) % P.L ∈ cfg.flatten ∧ g ((A + i) % P.L) = (w.a + i) % P'.L)
    (h : t4CheckCore P' (cfg.map (List.map g)) T w = true) :
    t4CheckCore P cfg T { w with a := A } = true := by
  rw [tdx_t4CheckCore_iff] at h ⊢
  obtain ⟨hc, phi', hf', hfin'⟩ := h
  have hphi0 : (List.range (natPath T).length).map (fun i => ((natPath T).getD i 0, (w.a + i) % P'.L)) =
      ((List.range (natPath T).length).map (fun i => ((natPath T).getD i 0, (A + i) % P.L))).map
        (Prod.map id g) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    show ((natPath T).getD i 0, (w.a + i) % P'.L) = ((natPath T).getD i 0, g ((A + i) % P.L))
    rw [(hpath i (List.mem_range.1 hi)).2]
  have hadm0 : ∀ p ∈ (List.range (natPath T).length).map
      (fun i => ((natPath T).getD i 0, (A + i) % P.L)), Adm p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hmem, -⟩ := hpath i (List.mem_range.1 hi)
    obtain ⟨c, hc', hxc⟩ := List.mem_flatten.1 hmem
    exact hcfg c hc' _ hxc
  have hfold := tdx_foldT4_map g Adm hinj cfg hcfg ((natFaces T).zip w.img) _ hadm0
  rw [tdx_t4Fold_eq, hphi0, hfold] at hf'
  obtain ⟨phi, hphi, rfl⟩ := Option.map_eq_some_iff.1 hf'
  refine ⟨?_, phi, ?_, ?_⟩
  · unfold tdxT4Cond at hc ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    obtain ⟨⟨⟨⟨hlen, himg⟩, hlenOK⟩, hnd⟩, -⟩ := hc
    refine ⟨⟨⟨⟨by omega, himg⟩, ?_⟩, hnd⟩, ?_⟩
    · rw [List.all_eq_true] at hlenOK ⊢
      intro p hp
      have h1 := hlenOK p hp
      rw [List.getElem?_map] at h1
      rcases hcp : cfg[p.2.1]? with _ | cyc
      · rw [hcp] at h1
        simp at h1
      · rw [hcp] at h1
        simpa using h1
    · rw [List.all_eq_true]
      intro i hi
      rw [List.contains_iff_mem]
      exact (hpath i (List.mem_range.1 hi)).1
  · rw [tdx_t4Fold_eq]
    exact hphi
  · unfold tdxT4Final at hfin' ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin' ⊢
    obtain ⟨⟨⟨⟨hn1, hn2⟩, hlk⟩, hcov⟩, hext⟩ := hfin'
    have e1 : (phi.map (Prod.map id g)).map Prod.fst = phi.map Prod.fst := by
      rw [List.map_map]
      rfl
    have e2 : (phi.map (Prod.map id g)).map Prod.snd = (phi.map Prod.snd).map g := by
      rw [List.map_map, List.map_map]
      rfl
    rw [e1] at hn1
    rw [e2] at hn2
    refine ⟨⟨⟨⟨hn1, List.Nodup.of_map g hn2⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa only [tdx_lookup_map, Option.isSome_map] using hlk
    · rw [hP1] at hcov
      exact hcov
    · have hse : ∀ p j, setEq ((cfg.map (List.map g)).getD p []) ((cfg.map (List.map g)).getD j []) =
          setEq (cfg.getD p []) (cfg.getD j []) := by
        intro p j
        rw [tdx_getD_cfg_map, tdx_getD_cfg_map]
        exact tdx_setEq_map g Adm hinj (tdx_getD_cfg_adm Adm hcfg p) (tdx_getD_cfg_adm Adm hcfg j)
      simp only [hse, hP1] at hext
      exact hext

/-- **The T4 transfer.** -/
theorem tdx_t4Check_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {w : T4Witness}
    (h : t4Check (shortPair used P) (shortState used P.L st) w = true) :
    ∃ A, t4Check P st { w with a := A } = true := by
  obtain ⟨cfg', T, hcfg', hT, hcore⟩ := t4Check_split h
  rw [tdx_cfgLabels_short, tdx_decidedCycles_map] at hcfg'
  obtain ⟨cfg, hcfg, rfl⟩ := Option.map_eq_some_iff.1 hcfg'
  have hadm : ∀ c ∈ cfg, ∀ x ∈ c, (x < P.L → used x = true) := by
    intro c hc x hx hxL
    obtain ⟨e, he, rfl⟩ := tdx_cfg_label_mem P st hcfg c hc x hx
    exact hD e he hxL
  have hinj : ∀ x y, (x < P.L → used x = true) → (y < P.L → used y = true) →
      shortLab used P.L x = shortLab used P.L y → x = y :=
    fun x y hx hy hxy => shortLab_inj_D hx hy hxy
  have hcond := ((tdx_t4CheckCore_iff _ _ _ _).1 hcore).1
  unfold tdxT4Cond at hcond
  simp only [Bool.and_eq_true] at hcond
  have hpl := hcond.2
  have hpath : ∀ i, i < (natPath T).length →
      (w.a + i) % sig used P.L ∈ cfg.flatten.map (shortLab used P.L) := by
    intro i hi
    have h1 := List.all_eq_true.1 hpl i (List.mem_range.2 hi)
    rw [List.contains_iff_mem] at h1
    rw [List.map_flatten]
    exact h1
  obtain ⟨A, hA⟩ := tdx_t4_path_labels P.L h0 hL cfg.flatten
    (fun x hx hxL => by
      obtain ⟨c, hc, hxc⟩ := List.mem_flatten.1 hx
      exact hadm c hc x hxc hxL) w.a (natPath T).length hpath
  refine ⟨A, ?_⟩
  have hcore' := tdx_t4CheckCore_transfer P (shortPair used P) cfg T w (shortLab used P.L)
    (fun x => x < P.L → used x = true) hinj hadm rfl (tdx_sig_le_self P.L) A hA hcore
  unfold t4Check
  rw [hcfg, hT]
  exact hcore'

#print axioms tdx_t4Check_transfer

end Erdos64.Planar.HK.S3.Tree.Shorten
