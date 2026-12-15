/-
Erdős Problem 64 for cubic planar graphs: the T4 leaf transfer under shortening (Track TDX).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortSub1H22

/-!
# The T4 transfer

`tdx_t4Check_transfer`: a T4 witness that passes `t4Check` on the shortened pair and state gives a witness with the
same type and the same face images, and a real anchor `A`, that passes `t4Check` on the real pair and state.

* The configuration cycles of the shortened state are the real ones relabelled by `shortLab`
  (`tdx_cfgLabels_short`, `tdx_decidedCycles_map`).
* The path labels of the witness are images of consecutive real positions `(A + i) % L` (`tdx_t4_path_labels`): a
  gap of unused positions costs at least one extra shortened label, and the wrap `K - 1 → 0` comes from `L - 1 → 0`.
* `addFace` and `t4Fold` commute with the relabelling (`tdx_foldAdd_map`, `tdx_foldT4_map`), because `shortLab` is
  injective on decided labels (`shortLab_inj_D`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {used : ℕ → Bool}

/-! ### The configuration cycles under shortening -/

theorem tdx_cfgLabels_short (P : Pair) (st : State) :
    cfgLabels (shortPair used P) (shortState used P.L st) =
      (cfgLabels P st).map (List.map (Option.map (shortLab used P.L))) := by
  unfold cfgLabels
  rw [List.map_map]
  have hcf : clusterFaces (shortPair used P) = clusterFaces P := rfl
  rw [hcf]
  apply List.map_congr_left
  intro fc hfc
  have hs : fc.1 ≠ 0 := by
    unfold clusterFaces at hfc
    rcases List.mem_append.1 hfc with h | h
    · obtain ⟨F, -, rfl⟩ := List.mem_map.1 h
      simp
    · obtain ⟨F, -, rfl⟩ := List.mem_map.1 h
      simp
  obtain ⟨s, F⟩ := fc
  show labFace (shortState used P.L st) (s, F) =
    List.map (Option.map (shortLab used P.L)) (labFace st (s, F))
  exact labFace_shortState P.L st hs F

theorem tdx_decidedCycle_map (g : ℕ → ℕ) : ∀ c : List (Option ℕ),
    decidedCycle (c.map (Option.map g)) = (decidedCycle c).map (List.map g)
  | [] => rfl
  | none :: _ => rfl
  | some ℓ :: cs => by
    show (decidedCycle (cs.map (Option.map g))).map (fun r => g ℓ :: r) =
      ((decidedCycle cs).map (fun r => ℓ :: r)).map (List.map g)
    rw [tdx_decidedCycle_map g cs]
    cases decidedCycle cs <;> rfl

theorem tdx_decidedCycles_map (g : ℕ → ℕ) : ∀ cs : List (List (Option ℕ)),
    decidedCycles (cs.map (List.map (Option.map g))) = (decidedCycles cs).map (List.map (List.map g))
  | [] => rfl
  | c :: cs => by
    show (decidedCycle (c.map (Option.map g))).bind
        (fun x => (decidedCycles (cs.map (List.map (Option.map g)))).map (fun r => x :: r)) =
      ((decidedCycle c).bind (fun x => (decidedCycles cs).map (fun r => x :: r))).map
        (List.map (List.map g))
    rw [tdx_decidedCycle_map g c, tdx_decidedCycles_map g cs]
    cases decidedCycle c <;> cases decidedCycles cs <;> rfl

theorem tdx_decidedCycle_mem : ∀ (c : List (Option ℕ)) (r : List ℕ), decidedCycle c = some r →
    ∀ x ∈ r, some x ∈ c
  | [], r, h, x, hx => by
    have : r = [] := by simpa [decidedCycle] using h.symm
    subst this
    simp at hx
  | none :: _, r, h, x, hx => by simp [decidedCycle] at h
  | some ℓ :: cs, r, h, x, hx => by
    have h' : (decidedCycle cs).map (fun r => ℓ :: r) = some r := h
    rcases hc : decidedCycle cs with _ | r'
    · rw [hc] at h'
      simp at h'
    · rw [hc] at h'
      simp only [Option.map_some, Option.some.injEq] at h'
      subst h'
      rcases List.mem_cons.1 hx with h1 | h1
      · rw [h1]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (tdx_decidedCycle_mem cs r' hc x h1)

theorem tdx_decidedCycles_mem : ∀ (cs : List (List (Option ℕ))) (rs : List (List ℕ)),
    decidedCycles cs = some rs → ∀ r ∈ rs, ∃ c ∈ cs, decidedCycle c = some r
  | [], rs, h, r, hr => by
    have : rs = [] := by simpa [decidedCycles] using h.symm
    subst this
    simp at hr
  | c :: cs, rs, h, r, hr => by
    have h' : (decidedCycle c).bind (fun x => (decidedCycles cs).map (fun r => x :: r)) = some rs := h
    rcases hc : decidedCycle c with _ | x
    · rw [hc] at h'
      simp at h'
    · rw [hc] at h'
      rcases hcs : decidedCycles cs with _ | rs'
      · rw [hcs] at h'
        simp at h'
      · rw [hcs] at h'
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h'
        subst h'
        rcases List.mem_cons.1 hr with h1 | h1
        · exact ⟨c, List.mem_cons_self, by rw [h1]; exact hc⟩
        · obtain ⟨c', hc', hd⟩ := tdx_decidedCycles_mem cs rs' hcs r h1
          exact ⟨c', List.mem_cons_of_mem _ hc', hd⟩

/-- Every label of a decided configuration cycle is the label of a state entry. -/
theorem tdx_cfg_label_mem (P : Pair) (st : State) {cfg : List (List ℕ)}
    (h : decidedCycles (cfgLabels P st) = some cfg) : ∀ c ∈ cfg, ∀ x ∈ c, ∃ e ∈ st, e.2 = x := by
  intro c hc x hx
  obtain ⟨c0, hc0, hd⟩ := tdx_decidedCycles_mem _ cfg h c hc
  have hsx := tdx_decidedCycle_mem c0 c hd x hx
  unfold cfgLabels at hc0
  obtain ⟨fc, hfc, rfl⟩ := List.mem_map.1 hc0
  have hs : fc.1 ≠ 0 := by
    unfold clusterFaces at hfc
    rcases List.mem_append.1 hfc with h1 | h1
    · obtain ⟨F, -, rfl⟩ := List.mem_map.1 h1
      simp
    · obtain ⟨F, -, rfl⟩ := List.mem_map.1 h1
      simp
  unfold labFace at hsx
  obtain ⟨v, -, hv⟩ := List.mem_map.1 hsx
  unfold labOfVert at hv
  rw [if_neg hs] at hv
  exact lkp_mem st hv

/-! ### Shortened positions -/

theorem tdx_sig_le_self : ∀ p : ℕ, sig used p ≤ p
  | 0 => le_of_eq sig_zero
  | p + 1 => by
    rw [sig_succ]
    have h1 : sig used p ≤ p := tdx_sig_le_self p
    have h2 : wt used p ≤ 1 := wt_le_one p
    omega

theorem tdx_sig_next {y y' : ℕ} (hy : used y = true) (hy' : used y' = true)
    (h : sig used y' = sig used y + 1) : y' = y + 1 := by
  rcases lt_trichotomy y' y with hlt | heq | hgt
  · have := sig_strict hy' hlt
    omega
  · subst heq
    omega
  · by_contra hne
    have h2 : y + 2 ≤ y' := by omega
    have h3 := sig_mono (used := used) h2
    rw [sig_add_two hy] at h3
    omega

theorem tdx_sig_eq_zero {y : ℕ} (h0 : used 0 = true) (h : sig used y = 0) (hy : used y = true) :
    y = 0 := by
  by_contra hne
  have := sig_strict h0 (show 0 < y by omega)
  rw [sig_zero] at this
  omega

theorem tdx_sig_last {L y : ℕ} (hy : used y = true) (hyL : y < L)
    (h : sig used y + 1 = sig used L) : y + 1 = L := by
  by_contra hne
  have h2 : y + 2 ≤ L := by omega
  have h3 := sig_mono (used := used) h2
  rw [sig_add_two hy] at h3
  omega

/-- A label below the shortened length comes from a real f-label. -/
theorem tdx_lt_of_shortLab_lt {L y : ℕ} (h : shortLab used L y < sig used L) : y < L := by
  by_contra hge
  push_neg at hge
  rw [shortLab_of_ge hge] at h
  omega

theorem tdx_mod_succ_of_lt {x K : ℕ} (h : x % K + 1 < K) : (x + 1) % K = x % K + 1 := by
  have hK1 : 1 < K := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hK1, Nat.mod_eq_of_lt h]

theorem tdx_mod_succ_of_eq {x K : ℕ} (hK : 0 < K) (h : x % K + 1 = K) : (x + 1) % K = 0 := by
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 K with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have hK1 : K = 1 := by omega
    subst hK1
    simp [Nat.mod_one]

/-- **The path labels of a T4 witness** are images of consecutive real positions. -/
theorem tdx_t4_path_labels (L : ℕ) (h0 : used 0 = true) (hL : 0 < L) (S : List ℕ)
    (hS : ∀ x ∈ S, x < L → used x = true) (a m : ℕ)
    (hpath : ∀ i, i < m → (a + i) % sig used L ∈ S.map (shortLab used L)) :
    ∃ A, ∀ i, i < m → (A + i) % L ∈ S ∧ shortLab used L ((A + i) % L) = (a + i) % sig used L := by
  have hK : 0 < sig used L := sig_pos_of_len hL h0
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exact ⟨0, fun i hi => absurd hi (by omega)⟩
  obtain ⟨y0, hy0S, hy0⟩ := List.mem_map.1 (hpath 0 hm)
  have hy0L : y0 < L := tdx_lt_of_shortLab_lt (by rw [hy0]; exact Nat.mod_lt _ hK)
  refine ⟨y0, ?_⟩
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.add_zero, Nat.mod_eq_of_lt hy0L]
    exact ⟨hy0S, hy0⟩
  | succ i ih =>
    intro hi
    obtain ⟨hzS, hz⟩ := ih (by omega)
    have hzL : (y0 + i) % L < L := Nat.mod_lt _ hL
    obtain ⟨y', hy'S, hy'⟩ := List.mem_map.1 (hpath (i + 1) hi)
    have hy'L : y' < L := tdx_lt_of_shortLab_lt (by rw [hy']; exact Nat.mod_lt _ hK)
    have huz : used ((y0 + i) % L) = true := hS _ hzS hzL
    have huy : used y' = true := hS _ hy'S hy'L
    rw [shortLab_of_lt hzL] at hz
    rw [shortLab_of_lt hy'L] at hy'
    have hstep : (y0 + (i + 1)) % L = ((y0 + i) % L + 1) % L := by
      rw [← Nat.add_assoc, Nat.add_mod (y0 + i) 1 L]
      rcases Nat.lt_or_ge 1 L with h1 | h1
      · rw [Nat.mod_eq_of_lt h1]
      · have : L = 1 := by omega
        subst this
        simp [Nat.mod_one]
    have hy'eq : y' = (y0 + (i + 1)) % L := by
      rw [hstep]
      rcases Nat.lt_or_ge ((a + i) % sig used L + 1) (sig used L) with hlt | hge
      · have hk : (a + (i + 1)) % sig used L = (a + i) % sig used L + 1 := by
          rw [← Nat.add_assoc]
          exact tdx_mod_succ_of_lt hlt
        rw [hk, ← hz] at hy'
        have hnext := tdx_sig_next huz huy hy'
        generalize hzz : (y0 + i) % L = z at hnext ⊢
        rw [hnext, Nat.mod_eq_of_lt (by omega)]
      · have heq : (a + i) % sig used L + 1 = sig used L := by
          have := Nat.mod_lt (a + i) hK
          omega
        have hk : (a + (i + 1)) % sig used L = 0 := by
          rw [← Nat.add_assoc]
          exact tdx_mod_succ_of_eq hK heq
        rw [hk] at hy'
        have hy'0 := tdx_sig_eq_zero h0 hy' huy
        rw [← hz] at heq
        have hzl := tdx_sig_last huz hzL heq
        generalize hzz : (y0 + i) % L = z at hzl ⊢
        rw [hy'0, hzl, Nat.mod_self]
    refine ⟨by rw [← hy'eq]; exact hy'S, ?_⟩
    rw [← hy'eq, shortLab_of_lt hy'L]
    exact hy'

/-! ### `addFace` and `t4Fold` under an injective relabelling -/

/-- One step of `addFace`. -/
def tdxAddStep (cyc F : List ℕ) (r : ℕ) (acc : List (ℕ × ℕ)) (i : ℕ) : Option (List (ℕ × ℕ)) :=
  match List.lookup (F.getD i 0) acc with
  | some y => if y = cyc.getD ((r + i) % F.length) 0 then some acc else none
  | none => some ((F.getD i 0, cyc.getD ((r + i) % F.length) 0) :: acc)

theorem tdx_addFace_eq (cyc F : List ℕ) (r : ℕ) (phi : List (ℕ × ℕ)) :
    addFace cyc F r phi = (List.range F.length).foldlM (tdxAddStep cyc F r) phi := rfl

theorem tdx_lookup_map (g : ℕ → ℕ) (v : ℕ) : ∀ acc : List (ℕ × ℕ),
    List.lookup v (acc.map (Prod.map id g)) = (List.lookup v acc).map g
  | [] => rfl
  | (k, x) :: acc => by
    simp only [List.map_cons, Prod.map, id, List.lookup_cons]
    split <;> simp_all [tdx_lookup_map g v acc]

theorem tdx_lookup_mem {v y : ℕ} : ∀ acc : List (ℕ × ℕ), List.lookup v acc = some y → (v, y) ∈ acc
  | [], h => by simp at h
  | (k, x) :: acc, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      have : v = k := by simpa using hk
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (tdx_lookup_mem acc h)

theorem tdx_getD_map_lt (g : ℕ → ℕ) {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    (l.map g).getD j 0 = g (l.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj]
  rfl

theorem tdx_addStep_map (g : ℕ → ℕ) (Adm : ℕ → Prop)
    (hinj : ∀ x y, Adm x → Adm y → g x = g y → x = y) (cyc F : List ℕ) (r : ℕ)
    (hlen : cyc.length = F.length) (hcyc : ∀ x ∈ cyc, Adm x) (acc : List (ℕ × ℕ)) (i : ℕ)
    (hi : i < F.length) (hacc : ∀ p ∈ acc, Adm p.2) :
    tdxAddStep (cyc.map g) F r (acc.map (Prod.map id g)) i =
        (tdxAddStep cyc F r acc i).map (List.map (Prod.map id g)) ∧
      ∀ acc', tdxAddStep cyc F r acc i = some acc' → ∀ p ∈ acc', Adm p.2 := by
  have hj : (r + i) % F.length < cyc.length := by
    rw [hlen]
    exact Nat.mod_lt _ (by omega)
  have hx : Adm (cyc.getD ((r + i) % F.length) 0) := by
    apply hcyc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  unfold tdxAddStep
  rw [tdx_lookup_map, tdx_getD_map_lt g hj]
  rcases hl : List.lookup (F.getD i 0) acc with _ | y
  · refine ⟨rfl, ?_⟩
    intro acc' h p hp
    simp only [Option.some.injEq] at h
    subst h
    rcases List.mem_cons.1 hp with h1 | h1
    · rw [h1]
      exact hx
    · exact hacc p h1
  · have hy : Adm y := hacc _ (tdx_lookup_mem acc hl)
    simp only [Option.map_some]
    by_cases hxy : y = cyc.getD ((r + i) % F.length) 0
    · have hgxy : g y = g (cyc.getD ((r + i) % F.length) 0) := by rw [hxy]
      rw [if_pos hgxy, if_pos hxy]
      refine ⟨rfl, ?_⟩
      intro acc' h
      simp only [Option.some.injEq] at h
      subst h
      exact hacc
    · have hgxy : ¬ g y = g (cyc.getD ((r + i) % F.length) 0) := fun h => hxy (hinj _ _ hy hx h)
      rw [if_neg hgxy, if_neg hxy]
      refine ⟨rfl, ?_⟩
      intro acc' h
      exact absurd h (by simp)

theorem tdx_foldAdd_map (g : ℕ → ℕ) (Adm : ℕ → Prop)
    (hinj : ∀ x y, Adm x → Adm y → g x = g y → x = y) (cyc F : List ℕ) (r : ℕ)
    (hlen : cyc.length = F.length) (hcyc : ∀ x ∈ cyc, Adm x) :
    ∀ (is : List ℕ) (acc : List (ℕ × ℕ)), (∀ i ∈ is, i < F.length) → (∀ p ∈ acc, Adm p.2) →
      is.foldlM (tdxAddStep (cyc.map g) F r) (acc.map (Prod.map id g)) =
          (is.foldlM (tdxAddStep cyc F r) acc).map (List.map (Prod.map id g)) ∧
        ∀ acc', is.foldlM (tdxAddStep cyc F r) acc = some acc' → ∀ p ∈ acc', Adm p.2
  | [], acc, _, hacc => by
    refine ⟨rfl, ?_⟩
    intro acc' h
    simp only [List.foldlM_nil] at h
    cases h
    exact hacc
  | i :: is, acc, his, hacc => by
    obtain ⟨hst, hadm⟩ := tdx_addStep_map g Adm hinj cyc F r hlen hcyc acc i
      (his i List.mem_cons_self) hacc
    simp only [List.foldlM_cons]
    rw [hst]
    rcases hs : tdxAddStep cyc F r acc i with _ | acc2
    · refine ⟨rfl, ?_⟩
      intro acc' h
      simp at h
    · have hacc2 := hadm acc2 hs
      obtain ⟨ih1, ih2⟩ := tdx_foldAdd_map g Adm hinj cyc F r hlen hcyc is acc2
        (fun j hj => his j (List.mem_cons_of_mem _ hj)) hacc2
      simp only [Option.map_some, Option.bind_some]
      exact ⟨ih1, ih2⟩

/-- One step of `t4Fold`. -/
def tdxFoldStep (cfg : List (List ℕ)) (acc : List (ℕ × ℕ)) (p : List ℕ × (ℕ × ℕ)) :
    Option (List (ℕ × ℕ)) :=
  match cfg[p.2.1]? with
  | none => none
  | some cyc => if cyc.length = p.1.length then addFace cyc p.1 p.2.2 acc else none

theorem tdx_t4Fold_eq (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness) :
    t4Fold P cfg T w = ((natFaces T).zip w.img).foldlM (tdxFoldStep cfg)
      ((List.range (natPath T).length).map (fun i => ((natPath T).getD i 0, (w.a + i) % P.L))) := rfl

theorem tdx_foldT4_map (g : ℕ → ℕ) (Adm : ℕ → Prop)
    (hinj : ∀ x y, Adm x → Adm y → g x = g y → x = y) (cfg : List (List ℕ))
    (hcfg : ∀ c ∈ cfg, ∀ x ∈ c, Adm x) :
    ∀ (ps : List (List ℕ × (ℕ × ℕ))) (acc : List (ℕ × ℕ)), (∀ p ∈ acc, Adm p.2) →
      ps.foldlM (tdxFoldStep (cfg.map (List.map g))) (acc.map (Prod.map id g)) =
        (ps.foldlM (tdxFoldStep cfg) acc).map (List.map (Prod.map id g))
  | [], acc, _ => rfl
  | p :: ps, acc, hacc => by
    simp only [List.foldlM_cons]
    have hstep : tdxFoldStep (cfg.map (List.map g)) (acc.map (Prod.map id g)) p =
        (tdxFoldStep cfg acc p).map (List.map (Prod.map id g)) ∧
        ∀ acc', tdxFoldStep cfg acc p = some acc' → ∀ q ∈ acc', Adm q.2 := by
      unfold tdxFoldStep
      rw [List.getElem?_map]
      rcases hc : cfg[p.2.1]? with _ | cyc
      · exact ⟨rfl, fun acc' h => by simp at h⟩
      · have hcyc : ∀ x ∈ cyc, Adm x := by
          obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hc
          rw [← hget]
          exact hcfg _ (List.getElem_mem hlt)
        simp only [Option.map_some, List.length_map]
        by_cases hl : cyc.length = p.1.length
        · rw [if_pos hl, if_pos hl, tdx_addFace_eq, tdx_addFace_eq]
          exact tdx_foldAdd_map g Adm hinj cyc p.1 p.2.2 hl hcyc _ acc
            (fun i hi => List.mem_range.1 hi) hacc
        · rw [if_neg hl, if_neg hl]
          exact ⟨rfl, fun acc' h => by simp at h⟩
    obtain ⟨h1, h2⟩ := hstep
    rw [h1]
    rcases hs : tdxFoldStep cfg acc p with _ | acc2
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      exact tdx_foldT4_map g Adm hinj cfg hcfg ps acc2 (h2 acc2 hs)

/-! ### `setEq` under an injective relabelling -/

theorem tdx_contains_map (g : ℕ → ℕ) (Adm : ℕ → Prop)
    (hinj : ∀ x y, Adm x → Adm y → g x = g y → x = y) {B : List ℕ} (hB : ∀ x ∈ B, Adm x) {x : ℕ}
    (hx : Adm x) : (B.map g).contains (g x) = B.contains x := by
  apply Bool.eq_iff_iff.2
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [hinj y x (hB y hy) hx hxy] at hy
    exact hy
  · intro h
    exact ⟨x, h, rfl⟩

theorem tdx_setEq_map (g : ℕ → ℕ) (Adm : ℕ → Prop)
    (hinj : ∀ x y, Adm x → Adm y → g x = g y → x = y) {A B : List ℕ} (hA : ∀ x ∈ A, Adm x)
    (hB : ∀ x ∈ B, Adm x) : setEq (A.map g) (B.map g) = setEq A B := by
  unfold setEq
  have h1 : ((A.map g).all fun x => (B.map g).contains x) = A.all fun x => B.contains x := by
    rw [List.all_map]
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, Function.comp]
    constructor
    · intro h x hx
      rw [← tdx_contains_map g Adm hinj hB (hA x hx)]
      exact h x hx
    · intro h x hx
      rw [tdx_contains_map g Adm hinj hB (hA x hx)]
      exact h x hx
  have h2 : ((B.map g).all fun x => (A.map g).contains x) = B.all fun x => A.contains x := by
    rw [List.all_map]
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, Function.comp]
    constructor
    · intro h x hx
      rw [← tdx_contains_map g Adm hinj hA (hB x hx)]
      exact h x hx
    · intro h x hx
      rw [tdx_contains_map g Adm hinj hA (hB x hx)]
      exact h x hx
  rw [h1, h2]

#print axioms tdx_t4_path_labels
#print axioms tdx_foldT4_map
#print axioms tdx_setEq_map

end Erdos64.Planar.HK.S3.Tree.Shorten
