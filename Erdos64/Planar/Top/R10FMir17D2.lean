/-
Erdős Problem 64 for cubic planar graphs: the proof of the mirror normalisation `MirrorNormAt` at length 17 (agent
R10F, 2026-12-11; second version: the first, `R10FMir17D`, failed in `mirPart_spec`, where `split_ifs` left one
dependent occurrence). A live arrangement whose palindromic slots have classes in `symCls` has a normalised live partner:
the same classes, gap lengths and word, the forward orientation at the palindromic slots, and the same kill outcomes.
The family `R'` replaces the cluster of each backward palindromic slot by its mirror partner (`Mir17.mir_partner`:
the same start dart, face set and path vertices, the plain type of its key).
-/
module

public import Erdos64.Planar.Top.R10FMir17A
public import Erdos64.Planar.Top.R10FMir17C2

/-!
# `MirrorNormAt` (PROVED)

* `key_mir`: a cluster whose class is in `symCls` has a key of `Mir17.mirKeys`.
* `mirPart`, `mirPart_spec`, `classOf_mirPart`, `mirPart_piF`, `mem_pathVerts_mirPart`: the partner of a cluster.
* `selPart`: the partner at a palindromic slot, the cluster itself at the other slots.
* `mirrorNormAt_proved : MirrorNormAt H`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Keys of the classes of `symCls` -/

theorem code_mir : ∀ k < 37, k = 1 ∨ k = 2 ∨ codeOfKey k ∉ symCls ∨ k ∈ Mir17.mirKeys := by
  decide +kernel

theorem key_mir {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h : classOf c ∈ symCls) :
    keyOf c ∈ Mir17.mirKeys := by
  obtain ⟨-, h36, -⟩ := keyOf_spec c
  simp only [classOf] at h
  by_cases k1 : keyOf c = 1
  · rw [k1]
    decide
  · rw [if_neg k1] at h
    by_cases k2 : keyOf c = 2
    · rw [if_pos k2] at h
      exfalso
      split_ifs at h <;> exact absurd h (by decide)
    · rw [if_neg k2] at h
      rcases code_mir (keyOf c) (by omega) with h' | h' | h' | h'
      · exact absurd h' k1
      · exact absurd h' k2
      · exact absurd h h'
      · exact h'

theorem path_pos {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : 0 < c.T.path.length := by
  rw [pathLen_keyOf c]
  obtain ⟨h1, h36, -⟩ := keyOf_spec c
  have key : ∀ k < 37, 1 ≤ k → 0 < Tree.tdxM k := by decide +kernel
  exact key _ (by omega) h1

/-! ### The partner of a cluster -/

/-- The mirror partner of a cluster: the cluster itself unless its key is in `mirKeys` and its orientation is the
mirror one. -/
noncomputable def mirPart {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : Cluster H f :=
  if h : keyOf c ∈ Mir17.mirKeys ∧ mirOf c = true then Classical.choose (Mir17.mir_partner H c h.1 h.2) else c

theorem mirPart_spec {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) :
    (mirPart c).d₀ = c.d₀ ∧ (mirPart c).faceSet = c.faceSet ∧ (mirPart c).T.path.length = c.T.path.length ∧
      keyOf (mirPart c) = keyOf c ∧ (keyOf c ∈ Mir17.mirKeys → mirOf (mirPart c) = false) := by
  by_cases h : keyOf c ∈ Mir17.mirKeys ∧ mirOf c = true
  · have e : mirPart c = Classical.choose (Mir17.mir_partner H c h.1 h.2) := dif_pos h
    obtain ⟨hT, hd, hfs⟩ := Classical.choose_spec (Mir17.mir_partner H c h.1 h.2)
    obtain ⟨h1, h36, -⟩ := keyOf_spec c
    have hTc : c.T = Tree.tdxKeyT (keyOf c) true := by rw [mirOf_spec c, h.2]
    rw [e]
    refine ⟨hd, hfs, ?_, BR10.keyOf_eq_of_T _ h1 h36 hT, fun _ => Mir17.mirOf_of_T _ h1 h36 hT⟩
    rw [hT, hTc, Mir17.pathLen_mirror]
  · have e : mirPart c = c := dif_neg h
    rw [e]
    refine ⟨rfl, rfl, rfl, rfl, fun hk => ?_⟩
    cases hm : mirOf c
    · rfl
    · exact absurd ⟨hk, hm⟩ h

theorem classOf_eq_of {H : HK.HKData G} {f : H.ρ.Face} (c c' : Cluster H f) (hk : keyOf c' = keyOf c)
    (hd : c'.d₀ = c.d₀) (h2 : keyOf c ≠ 2) : classOf c' = classOf c := by
  simp only [classOf, hk, hd]
  by_cases h1 : keyOf c = 1
  · simp only [if_pos h1]
  · simp only [if_neg h1, if_neg h2]

theorem classOf_mirPart {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : classOf (mirPart c) = classOf c := by
  obtain ⟨hd, -, -, hk, -⟩ := mirPart_spec c
  by_cases h2 : keyOf c = 2
  · have e : mirPart c = c := by
      unfold mirPart
      rw [dif_neg (fun h => absurd (h2 ▸ h.1) (by decide))]
    rw [e]
  · exact classOf_eq_of c (mirPart c) hk hd h2

theorem mirPart_piF {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f) :
    mirPart c ∈ PiF H f := by
  obtain ⟨-, hfs, -, -, -⟩ := mirPart_spec c
  have hc' : ∀ c'' : Cluster H f, c.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c.faceSet := hc
  show ∀ c'' : Cluster H f, (mirPart c).faceSet ⊆ c''.faceSet → c''.faceSet ⊆ (mirPart c).faceSet
  intro c'' h''
  rw [hfs] at h'' ⊢
  exact hc' c'' h''

theorem mem_pathVerts_mirPart {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (x : V) :
    x ∈ (mirPart c).pathVerts ↔ x ∈ c.pathVerts := by
  obtain ⟨hd, -, hl, -, -⟩ := mirPart_spec c
  rw [mem_pathVerts_iff, mem_pathVerts_iff, hd, hl]

/-- The partner at a palindromic slot (`b = true`), the cluster itself otherwise. -/
noncomputable def selPart {H : HK.HKData G} {f : H.ρ.Face} (b : Bool) (c : Cluster H f) : Cluster H f :=
  if b = true then mirPart c else c

theorem selPart_true {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : selPart true c = mirPart c := rfl

theorem selPart_false {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : selPart false c = c := rfl

theorem selPart_d0 {H : HK.HKData G} {f : H.ρ.Face} (b : Bool) (c : Cluster H f) : (selPart b c).d₀ = c.d₀ := by
  cases b
  · rfl
  · exact (mirPart_spec c).1

theorem selPart_fs {H : HK.HKData G} {f : H.ρ.Face} (b : Bool) (c : Cluster H f) :
    (selPart b c).faceSet = c.faceSet := by
  cases b
  · rfl
  · exact (mirPart_spec c).2.1

theorem selPart_len {H : HK.HKData G} {f : H.ρ.Face} (b : Bool) (c : Cluster H f) :
    (selPart b c).T.path.length = c.T.path.length := by
  cases b
  · rfl
  · exact (mirPart_spec c).2.2.1

theorem selPart_class {H : HK.HKData G} {f : H.ρ.Face} (b : Bool) (c : Cluster H f) :
    classOf (selPart b c) = classOf c := by
  cases b
  · rfl
  · exact classOf_mirPart c

theorem selPart_pv {H : HK.HKData G} {f : H.ρ.Face} (b : Bool) (c : Cluster H f) (x : V) :
    x ∈ (selPart b c).pathVerts ↔ x ∈ c.pathVerts := by
  cases b
  · exact Iff.rfl
  · exact mem_pathVerts_mirPart c x

theorem selPart_piF {H : HK.HKData G} {f : H.ρ.Face} (b : Bool) (c : Cluster H f) (hc : c ∈ PiF H f) :
    selPart b c ∈ PiF H f := by
  cases b
  · exact hc
  · exact mirPart_piF c hc

/-! ### The proof of `MirrorNormAt` -/

/-- **The mirror normalisation at length 17 (PROVED).** -/
theorem mirrorNormAt_proved (H : HK.HKData G) : MirrorNormAt H := by
  classical
  intro D R a hL hsym
  obtain ⟨hctx, ⟨p, hv⟩, r, cm, hR⟩ := hL
  obtain ⟨hmemR, hinj, hsurj, hdata, hgap⟩ := hR
  obtain ⟨h17, hF, hcov, hvs, hreps, hgc⟩ := hctx
  obtain ⟨hlo, -, -, -⟩ := validArr_spec hv
  have hsc : ∀ c ∈ a.cls, palin c = true → c ∈ symCls := by
    intro c hc hp
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hc
    have e : a.cls.getD s 99 = a.cls[s] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
      rfl
    rw [← e] at hp ⊢
    exact hsym s hs hp
  obtain ⟨cm', e_cm⟩ : ∃ g : ℕ → Cluster H (H.ρ.face D), ∀ s, g s = selPart (palin (a.cls.getD s 99)) (cm s) :=
    ⟨fun s => selPart (palin (a.cls.getD s 99)) (cm s), fun _ => rfl⟩
  have hpv : ∀ s x, x ∈ (cm' s).pathVerts ↔ x ∈ (cm s).pathVerts := fun s x => by
    rw [e_cm]
    exact selPart_pv _ _ x
  have hd0 : ∀ s, (cm' s).d₀ = (cm s).d₀ := fun s => by
    rw [e_cm]
    exact selPart_d0 _ _
  have hlen : ∀ s, (cm' s).T.path.length = (cm s).T.path.length := fun s => by
    rw [e_cm]
    exact selPart_len _ _
  have hfs : ∀ s, (cm' s).faceSet = (cm s).faceSet := fun s => by
    rw [e_cm]
    exact selPart_fs _ _
  have hcls : ∀ s, classOf (cm' s) = classOf (cm s) := fun s => by
    rw [e_cm]
    exact selPart_class _ _
  have hpi : ∀ s, cm s ∈ PiF H (H.ρ.face D) → cm' s ∈ PiF H (H.ρ.face D) := fun s h => by
    rw [e_cm]
    exact selPart_piF _ _ h
  obtain ⟨R', hR'⟩ : ∃ R' : Finset (Cluster H (H.ρ.face D)), R' = (Finset.range a.cls.length).image cm' :=
    ⟨_, rfl⟩
  have memR' : ∀ x, x ∈ R' ↔ ∃ s < a.cls.length, cm' s = x := by
    intro x
    rw [hR', Finset.mem_image]
    simp only [Finset.mem_range]
  have hcm_ne : ∀ s < a.cls.length, ∀ t < a.cls.length, s ≠ t → cm s ≠ cm t :=
    fun s hs t ht hne h => hne (hinj s hs t ht h)
  have hinj' : ∀ s < a.cls.length, ∀ s' < a.cls.length, cm' s = cm' s' → s = s' := by
    intro s hs s' hs' he
    by_contra hne
    have hx : H.ρ.fvert (cm s).d₀ 0 ∈ (cm s).pathVerts :=
      (mem_pathVerts_iff (cm s) _).2 ⟨0, path_pos (cm s), rfl⟩
    have hx' : H.ρ.fvert (cm s).d₀ 0 ∈ (cm s').pathVerts := by
      rw [← hpv s', ← he, hpv s]
      exact hx
    exact hF.2 (cm s) (hmemR s hs) (cm s') (hmemR s' hs') (hcm_ne s hs s' hs' hne) _ hx hx'
  have hF' : FamOK H D R' := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy v hv1 hv2 => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := (memR' x).1 hx
      exact hpi s (hF.1 _ (hmemR s hs))
    · obtain ⟨s, hs, rfl⟩ := (memR' x).1 hx
      obtain ⟨t, ht, rfl⟩ := (memR' y).1 hy
      have hst : s ≠ t := fun h => hxy (by rw [h])
      exact hF.2 (cm s) (hmemR s hs) (cm t) (hmemR t ht) (hcm_ne s hs t ht hst) v ((hpv s v).1 hv1)
        ((hpv t v).1 hv2)
  have hreps' : Reps H D R' := by
    intro c hc
    obtain ⟨c'', hc'', hfs'', hpv''⟩ := hreps c hc
    obtain ⟨s, hs, rfl⟩ := hsurj c'' hc''
    refine ⟨cm' s, (memR' _).2 ⟨s, hs, rfl⟩, by rw [hfs]; exact hfs'', ?_⟩
    rw [← hpv'']
    ext v
    simp only [List.mem_toFinset]
    exact hpv s v
  have hgc' : GapCover H D R' := by
    intro j hj
    obtain ⟨c, hc, i, hi, he⟩ := hgc j hj
    obtain ⟨s, hs, rfl⟩ := hsurj c hc
    exact ⟨cm' s, (memR' _).2 ⟨s, hs, rfl⟩, i, by rw [hlen]; exact hi, by rw [hd0]; exact he⟩
  refine ⟨R', ⟨a.cls, oriN a.cls a.ori, a.gl, a.word⟩,
    ⟨⟨h17, hF', ?_, ?_, hreps', hgc'⟩, ⟨p, by rw [validArr_oriN p a hlo hsc]; exact hv⟩, r, cm', ?_⟩,
    ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- the path darts with `dir ≠ 0`
    intro d hd hdir
    obtain ⟨c, hc, i, hi, he⟩ := hcov d hd hdir
    obtain ⟨s, hs, rfl⟩ := hsurj c hc
    exact ⟨cm' s, (memR' _).2 ⟨s, hs, rfl⟩, i, by rw [hlen]; exact hi, by rw [hd0]; exact he⟩
  · -- the vertex slack
    intro d hd hno
    apply hvs d hd
    intro c hc hmem
    obtain ⟨s, hs, rfl⟩ := hsurj c hc
    exact hno (cm' s) ((memR' _).2 ⟨s, hs, rfl⟩) ((hpv s _).2 hmem)
  · -- the realisation
    refine ⟨fun s hs => (memR' _).2 ⟨s, hs, rfl⟩, hinj', fun x hx => (memR' x).1 hx, fun s hs => ?_,
      fun j hj h1 => ?_⟩
    · obtain ⟨hcl, hmi, hdd⟩ := hdata s hs
      refine ⟨by rw [hcls]; exact hcl, ?_, by rw [hd0]; exact hdd⟩
      show mirOf (cm' s) = !((oriN a.cls a.ori).getD s true)
      rw [oriN_getD a.cls a.ori s hs (hlo ▸ hs), e_cm]
      cases hpc : palin (a.cls.getD s 99)
      · rw [selPart_false, Bool.false_or]
        exact hmi
      · have hk : keyOf (cm s) ∈ Mir17.mirKeys := key_mir (cm s) (by rw [hcl]; exact hsym s hs hpc)
        rw [selPart_true, (mirPart_spec (cm s)).2.2.2.2 hk, Bool.true_or]
        rfl
    · show gapClass (H.ρ.faceLen (H.ρ.nbr D (r + j))) = getW a.word j
      exact hgap j hj (by rw [← getW_build_oriN a.cls a.ori a.gl j]; exact h1)
  · -- normalised
    intro s hs hp
    show (oriN a.cls a.ori).getD s true = true
    rw [oriN_getD a.cls a.ori s hs (hlo ▸ hs)]
    change palin (a.cls.getD s 99) = true at hp
    rw [hp, Bool.true_or]
  · -- the other slots keep their orientation
    intro s hs hp
    show (oriN a.cls a.ori).getD s true = a.ori.getD s true
    rw [oriN_getD a.cls a.ori s hs (hlo ▸ hs), hp, Bool.false_or]
  · -- RUN
    intro i r'
    show runKill (slots a.cls (oriN a.cls a.ori) a.gl 0) a.word i r' = runKill (slots a.cls a.ori a.gl 0) a.word i r'
    rw [slots_oriN]
    exact runKill_map _ (symSlots_of a.cls a.ori a.gl 0 hsc) a.word i r'
  · -- FAM
    intro obs
    show famKill (slots a.cls (oriN a.cls a.ori) a.gl 0) a.word obs = famKill (slots a.cls a.ori a.gl 0) a.word obs
    rw [slots_oriN]
    exact famKill_map _ (symSlots_of a.cls a.ori a.gl 0 hsc) a.word obs
  · -- MAX
    intro s
    show (∃ pid, maxKill (slots a.cls a.ori a.gl 0) a.word s pid = true) ↔
      ∃ pid, maxKill (slots a.cls (oriN a.cls a.ori) a.gl 0) a.word s pid = true
    rw [slots_oriN]
    exact (maxKill_map_iff _ (symSlots_of a.cls a.ori a.gl 0 hsc) a.word s).symm
  · -- the placeholder tasks
    intro w
    exact ⟨fun h => ⟨rfl, rfl, rfl, h.2.2.2⟩, fun h => ⟨rfl, rfl, rfl, h.2.2.2⟩⟩

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.key_mir
#print axioms Erdos64.Planar.Top.R10F.Arr17C.mirPart_spec
#print axioms Erdos64.Planar.Top.R10F.Arr17C.classOf_mirPart
#print axioms Erdos64.Planar.Top.R10F.Arr17C.mirrorNormAt_proved
