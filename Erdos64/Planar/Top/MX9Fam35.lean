/-
Erdős Problem 64 for cubic planar graphs: the FAM core with the S35b cluster objects (agent MAX9, 2026-12-11).
T54M's `famOccurs` admits the cluster objects (class code, value) = (3, 3), (6, 3), (6, 4) only; R3P's FAM2 families
also use S35b objects (code 4, values 1, 2, 3). The only use of the pair in T54M's proof is `c1_occ` (a route of the
key's route table, `c1OK code m v`) inside `obj_clu` / `objData`; for the key-2 codes 3 and 4 this is T54M's `to_c3`,
`to_c4` (PROVED in `T54M21TOb`, all values of `omegaOf`, both orientations). This file copies `obj_clu`, `objData`,
`famCore` and `famSoundN_of_core` (`T54M22FamN4b`, `T54M22FamN5`, `T54M22FamCore`) with the extended list `occ35`.
-/
module

public import Erdos64.Planar.Top.T54M22FamCore

/-!
# FAM with the S35b cluster objects

* `occ35`: the occurring (class code, value) pairs: (3, v) and (4, v) for v = 1, 2, 3 (S35a, S35b), (6, 3), (6, 4).
* `famOccurs35`: every cluster object of the record has a pair of `occ35`; `famOccurs35_of_famOccurs`.
* `c1_occ35`: check 1 (`c1OK`) for every pair of `occ35`, both orientations.
* `obj_clu35`, `objData35`, `famCore35`: T54M's `obj_clu`, `objData`, `famCore` under `occ35` / `famOccurs35`.
* `FamSoundN35`, `famSoundN35_of_core`: the FAM obligation under `famOccurs35`, PROVED.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The occurring (class code, value) pairs of the cluster objects, with S35b (code 4) and S35a (code 3) at all their
FAM values. -/
def occ35 : List (ℕ × ℕ) := [(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (6, 3), (6, 4)]

theorem occ35_code : ∀ p ∈ occ35, p.1 ≤ 6 ∧ 1 ≤ (chainOf p.1).length := by
  decide

/-- The cluster objects of the record have a pair of `occ35`. -/
def famOccurs35 (sl : List R10F.Arr17C.Slot) (obs : List ℕ) : Bool :=
  (R10F.Arr17C.chunks4 obs).all fun o => o.1 == 0 || o.1 == 1 ||
    occ35.contains ((R10F.Arr17C.slotGet sl o.2.1).c, o.2.2.2)

theorem occ35_of_occ : ∀ p ∈ ([(3, 3), (6, 3), (6, 4)] : List (ℕ × ℕ)), p ∈ occ35 := by
  decide

/-- `famOccurs` implies `famOccurs35`. -/
theorem famOccurs35_of_famOccurs (sl : List R10F.Arr17C.Slot) (obs : List ℕ) (h : famOccurs sl obs = true) :
    famOccurs35 sl obs = true := by
  unfold famOccurs at h
  unfold famOccurs35
  rw [List.all_eq_true] at h ⊢
  intro o ho
  have h1 := h o ho
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h1 ⊢
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (occ35_of_occ _ h1)

theorem c1_of_to {c v : ℕ} (h : toOK c false v = true ∧ toOK c true v = true) (m : Bool) : c1OK c m v = true := by
  cases m
  · exact c1OK_of_toOK h.1
  · exact c1OK_of_toOK h.2

/-- **Check 1 for every pair of `occ35`.** -/
theorem c1_occ35 (code v : ℕ) (m : Bool) (hocc : (code, v) ∈ occ35) : c1OK code m v = true := by
  have h3 := to_c3
  have h4 := to_c4
  simp only [List.all_eq_true, Bool.and_eq_true] at h3 h4
  simp only [occ35, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hocc
  rcases hocc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact c1_of_to (h3 1 (by decide)) m
  · exact c1_of_to (h3 2 (by decide)) m
  · exact c1_of_to (h3 3 (by decide)) m
  · exact c1_of_to (h4 1 (by decide)) m
  · exact c1_of_to (h4 2 (by decide)) m
  · exact c1_of_to (h4 3 (by decide)) m
  · cases m
    · exact c1_6_3.1
    · exact c1_6_3.2
  · cases m
    · exact c1_6_4.1
    · exact c1_6_4.2

/-- **The block of a cluster object** (T54M's `obj_clu` under `occ35`). -/
theorem obj_clu35 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hf : H.ρ.faceLen (H.ρ.face D) = 17) {r0 : ℕ} {c : ℕ → Cluster H (H.ρ.face D)}
    (hR : R10F.Arr17C.RealisesWith H D R a r0 c) (t s v : ℕ) (ht : t < 17) (hs : s < a.cls.length)
    (hsp : spos a.cls a.gl s < 17) (hocc : (a.cls.getD s 99, v) ∈ occ35) :
    ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (spos a.cls a.gl s + 17 - t) % 17 ∧
      B.p = (chainOf (a.cls.getD s 99)).length + 1 ∧ B.W.length - B.p = v ∧
      ∀ x ∈ B.W, (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
        ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) := by
  obtain ⟨-, -, -, hcls, -⟩ := hR
  obtain ⟨hclass, -, hd0⟩ := hcls s hs
  have hd0' : (c s).d₀ = H.ρ.fdart D (r0 + spos a.cls a.gl s) := hd0
  have hc6 : a.cls.getD s 99 ≤ 6 := (occ35_code _ hocc).1
  have hc23 : a.cls.getD s 99 < 23 := by omega
  have hkey : keyOf (c s) = taKey (a.cls.getD s 99) := by
    have h := (v17_facts (c s)).2
    rw [v17_lt (c s) (by rw [hclass]; exact hc23), hclass] at h
    rw [← h]
    unfold keyOfVar taKey
    rw [if_pos hc23]
  have hT : (c s).T = Tree.tdxKeyT (taKey (a.cls.getD s 99)) (mirOf (c s)) := by
    rw [mirOf_spec (c s), hkey]
  have hpl : (c s).T.path.length = (chainOf (a.cls.getD s 99)).length + 1 := by
    have h := taChain_check
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, -⟩, hpf⟩, hpt⟩ := h _ hc23
    rw [hT]
    cases mirOf (c s)
    · exact hpf
    · exact hpt
  have hc1 := c1_occ35 _ v (mirOf (c s)) hocc
  unfold c1OK at hc1
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc1
  obtain ⟨e, -, ⟨⟨-, hroute⟩, hlen⟩, hlab⟩ := hc1
  rw [← hT] at hroute hlen hlab
  have hD2 : H.ρ.face (H.ρ.fdart D (r0 + t)) = H.ρ.face D := H.ρ.face_fdart D _
  have hok := clusterBlock_ok (H.ρ.fdart D (r0 + t)) hD2 (c s) e.2 hroute (by rw [hlen]; omega)
  -- the offset of `c s` at the rebased dart
  have hcomp : ∀ x y, H.ρ.fdart (H.ρ.fdart D x) y = H.ρ.fdart D (x + y) := by
    intro x y
    unfold RotationSystem.fdart
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have hoff : offOf (H.ρ.fdart D (r0 + t)) (c s) = (spos a.cls a.gl s + 17 - t) % 17 := by
    obtain ⟨hlt, hfd⟩ := offOf_spec (H.ρ.fdart D (r0 + t)) hD2 (c s)
    rw [hD2, hf] at hlt
    rw [hd0', hcomp] at hfd
    have hv := congrArg (fun d : G.Dart => d.fst) hfd
    have hm := (fvert_eq_iff_mod H D _ _).1 hv
    rw [hf] at hm
    omega
  have hshift : ∀ k, H.ρ.nbr (c s).d₀ k =
      H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((spos a.cls a.gl s + 17 - t) % 17 + k) := by
    intro k
    rw [nbr_offP H D (c s) hd0' k, nbr_rebase H D hf r0 t ((spos a.cls a.gl s + 17 - t) % 17 + k)
      (spos a.cls a.gl s + k) (by omega)]
    congr 1
    omega
  refine ⟨clusterBlock (H.ρ.fdart D (r0 + t)) (c s) e.2, hok, hoff, by rw [← hpl]; rfl, ?_, ?_⟩
  · show ((ClusterType.toFin (c s).T e.2).map (c s).φ).length - (c s).T.path.length = v
    rw [List.length_map, hlen]
    omega
  · intro x hx
    have hx' : x ∈ (ClusterType.toFin (c s).T e.2).map (c s).φ := hx
    have hmem : ∀ k, k + 1 < (c s).T.path.length → ((spos a.cls a.gl s + 17 - t) % 17 + k) ∈
        List.range' (clusterBlock (H.ρ.fdart D (r0 + t)) (c s) e.2).s
          ((clusterBlock (H.ρ.fdart D (r0 + t)) (c s) e.2).p - 1) := by
      intro k hk
      show _ ∈ List.range' (offOf (H.ρ.fdart D (r0 + t)) (c s)) ((c s).T.path.length - 1)
      rw [hoff, List.mem_range'_1]
      omega
    rcases route_ctl (c s) e.2 hlab x hx' with ⟨k, hk, hxk⟩ | ⟨y1, y2, h12, h1, h2, ⟨k1, hk1, hy1⟩, ⟨k2, hk2, hy2⟩⟩
    · left
      exact ⟨_, hmem k hk, by rw [← hshift]; exact hxk⟩
    · right
      exact ⟨y1, y2, h12, h1, h2, ⟨_, hmem k1 hk1, by rw [← hshift]; exact hy1⟩,
        ⟨_, hmem k2 hk2, by rw [← hshift]; exact hy2⟩⟩

/-- **The data of a FAM object** (T54M's `objData` under `occ35`). -/
theorem objData35 {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hf : H.ρ.faceLen (H.ρ.face D) = 17) {r0 : ℕ} {c : ℕ → Cluster H (H.ρ.face D)}
    (hR : R10F.Arr17C.RealisesWith H D R a r0 c) {p : List ℕ} (hv : validArr p a = true)
    (hW : WordOK H D r0 a.word) (hS : SlotOK H D r0 (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word)
    (k a' b v' v : ℕ)
    (hov : R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word (k, a', b, v') = some v)
    (hocc : (k == 0 || k == 1 ||
      occ35.contains ((R10F.Arr17C.slotGet (R10F.Arr17C.slots a.cls a.ori a.gl 0) a').c, v')) = true) :
    ∃ st len, st < 17 ∧ 1 ≤ len ∧ len ≤ 16 ∧
      (∀ i < len, (st + i) % 17 ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) (k, a', b, v')) ∧
      ∀ t < 17, ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (st + 17 - t) % 17 ∧
        B.p = len + 1 ∧ B.W.length - B.p = v ∧ ∀ x ∈ B.W,
          (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
          ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [objVal_face, Option.ite_none_right_eq_some] at hov
    obtain ⟨hkn, hv'⟩ := hov
    have hv2 := Option.some.inj hv'
    have ha17 : a' < 17 := by
      by_contra hc
      have h0 := getW_big (word_lt hv) (show 17 ≤ a' by omega)
      unfold R10F.Arr17C.known at hkn
      rw [h0] at hkn
      exact absurd hkn (by decide)
    refine ⟨a', 1, ha17, le_rfl, by norm_num, fun i hi => ?_, fun t ht => ?_⟩
    · rw [objPos_face, show i = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt ha17]
      exact List.mem_singleton_self _
    · obtain ⟨B, hok, hs, hp, hval, hctl⟩ := obj_face H D hf r0 a.word hW t a' ht hkn
      exact ⟨B, hok, hs, by rw [hp], by rw [hval, hv2], fun x hx => Or.inl (hctl x hx)⟩
  by_cases hk1 : k = 1
  · subst hk1
    rw [objVal_run, Option.bind_eq_some_iff] at hov
    obtain ⟨bd, hbd, hv'⟩ := hov
    rw [Option.ite_none_right_eq_some] at hv'
    obtain ⟨h2b, hv''⟩ := hv'
    have hv2 := Option.some.inj hv''
    obtain ⟨hb2, hb15, -, -, -⟩ := runBnd_facts hbd
    refine ⟨a' % 17, b, Nat.mod_lt _ (by norm_num), by omega, by omega, fun i hi => ?_, fun t ht => ?_⟩
    · rw [objPos_run, List.mem_map]
      exact ⟨i, List.mem_range.2 hi, by omega⟩
    · obtain ⟨B, hok, hs, hp, hval, hctl⟩ := obj_run H D hf r0 _ a.word hW hS t a' b bd ht hbd h2b
      exact ⟨B, hok, by rw [hs]; omega, hp, by rw [hval, hv2], fun x hx => Or.inl (hctl x hx)⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [objVal_clu, Option.ite_none_right_eq_some] at hov
  obtain ⟨hcond, hv'⟩ := hov
  have hv2 := Option.some.inj hv'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨ha', -⟩ := hcond
  obtain ⟨hlo, hlg, hgl1, h17⟩ := arr_facts hv
  have hsp := slots_spec a.cls a.ori a.gl 0 hlo hlg
  have ha'c : a' < a.cls.length := by rw [← hsp.1]; exact ha'
  obtain ⟨hcl, -, -, -⟩ := hsp.2 a' ha'c
  rw [show (k' + 2 == 0) = false from rfl, show (k' + 2 == 1) = false from rfl, Bool.false_or, Bool.false_or,
    hcl, List.contains_iff_mem] at hocc
  have hocc' : (a.cls.getD a' 99, v) ∈ occ35 := by
    rw [← hv2]
    exact hocc
  have htot := spos_total a.cls a.gl a' hlg ha'c
  have hg1 : 1 ≤ a.gl.getD a' 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hgl1 _ (List.getElem_mem _)
  have hL1 : 1 ≤ (chainOf (a.cls.getD a' 99)).length := (occ35_code _ hocc').2
  refine ⟨spos a.cls a.gl a', (chainOf (a.cls.getD a' 99)).length, by omega, hL1, by omega,
    fun i hi => ?_, fun t ht => ?_⟩
  · rw [objPos_clu, Nat.mod_eq_of_lt (show spos a.cls a.gl a' + i < 17 by omega), List.mem_filter,
      List.mem_range]
    refine ⟨by omega, ?_⟩
    rw [slotOf_eq a.cls a.ori a.gl hlo hlg a' i ha'c hi]
    exact beq_self_eq_true _
  · exact obj_clu35 hf hR t a' v ht ha'c (by omega) hocc'

/-- **The FAM core under `famOccurs35`** (T54M's `famCore`; cross non-adjacency as the parameter `hNA`). -/
theorem famCore35 (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr)
    (hL : R10F.Arr17C.Live H D R a) {r0 : ℕ} {c : ℕ → Cluster H (H.ρ.face D)}
    (hR : R10F.Arr17C.RealisesWith H D R a r0 c) (obs : List ℕ)
    (hocc : famOccurs35 (R10F.Arr17C.slots a.cls a.ori a.gl 0) obs = true)
    (hval : ∀ o ∈ R10F.Arr17C.chunks4 obs, ∃ v,
      R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o = some v)
    (hsum : ((R10F.Arr17C.chunks4 obs).map fun o =>
        (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0).sum = 15 ∨
      ((R10F.Arr17C.chunks4 obs).map fun o =>
        (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0).sum = 47)
    (hNA : (R10F.Arr17C.chunks4 obs).Pairwise fun o o' =>
      ∀ p ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o,
      ∀ q ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o', p ≠ q ∧ (q + 17 - p) % 17 ≠ 1 ∧
        (q + 17 - p) % 17 ≠ 16 ∧ ¬ H.FaceAdj (H.ρ.nbr D (r0 + p)) (H.ρ.nbr D (r0 + q))) : False := by
  obtain ⟨⟨hf, -⟩, ⟨p, hv⟩, -⟩ := hL
  have hW0 : ∀ j < 17, (getW a.word j ≠ 0 → H.ρ.faceLen (H.ρ.nbr D (r0 + j)) = getW a.word j) ∧
      (getW a.word j = 0 → 11 ≤ H.ρ.faceLen (H.ρ.nbr D (r0 + j))) :=
    fun j hj => R10F.Arr17C.wordAt hv hR j hj
  have hW := wordOK_live hv hW0
  have hS := slotOK_live hf hv hR hW0
  unfold famOccurs35 at hocc
  rw [List.all_eq_true] at hocc
  generalize hos : R10F.Arr17C.chunks4 obs = os at hval hsum hNA hocc
  have hdata : ∀ o ∈ os, ∃ st len, st < 17 ∧ 1 ≤ len ∧ len ≤ 16 ∧
      (∀ i < len, (st + i) % 17 ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o) ∧
      ∀ t < 17, ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (st + 17 - t) % 17 ∧
        B.p = len + 1 ∧
        B.W.length - B.p = (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0 ∧
        ∀ x ∈ B.W, (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
          ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
            (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) := by
    intro o ho
    obtain ⟨v, hov⟩ := hval o ho
    obtain ⟨st, len, h1, h2, h3, h4, h5⟩ :=
      objData35 hf hR hv hW hS o.1 o.2.1 o.2.2.1 o.2.2.2 v hov (hocc o ho)
    refine ⟨st, len, h1, h2, h3, h4, fun t ht => ?_⟩
    obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ := h5 t ht
    refine ⟨B, hB1, hB2, hB3, ?_, hB5⟩
    rw [hB4, hov, Option.getD_some]
  choose! ST LEN hSL using hdata
  have hne : os ≠ [] := by
    intro h
    rw [h] at hsum
    simp at hsum
  obtain ⟨o0, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have ho0 : o0 ∈ os := by rw [hcons]; exact List.mem_cons_self
  obtain ⟨t, ht_def⟩ : ∃ t, t = ST o0 := ⟨_, rfl⟩
  obtain ⟨ht, h20, h30, h40, -⟩ := hSL o0 ho0
  rw [← ht_def] at ht
  have hp0 : (ST o0 + 0) % 17 ∈ R10F.Arr17C.objPos (R10F.Arr17C.slots a.cls a.ori a.gl 0) o0 :=
    h40 0 (by omega)
  have hP' := hNA
  rw [hcons] at hP'
  have hP0 := (List.pairwise_cons.1 hP').1
  -- no block passes the position 16
  have hendo : ∀ o ∈ os, (ST o + 17 - t) % 17 + LEN o ≤ 16 := by
    intro o ho
    obtain ⟨h1, h2, h3, h4, -⟩ := hSL o ho
    have ho' := ho
    rw [hcons] at ho'
    rcases List.mem_cons.1 ho' with h0 | hr
    · rw [h0]
      rw [h0] at h3
      omega
    · by_contra hcon
      have hi : 16 - (ST o + 17 - t) % 17 < LEN o := by omega
      have hq := h4 _ hi
      have := (hP0 o hr _ hp0 _ hq).2.2.1
      apply this
      omega
  have hB : ∀ o ∈ os, ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (ST o + 17 - t) % 17 ∧
      B.p = LEN o + 1 ∧
      B.W.length - B.p = (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0 ∧
      ∀ x ∈ B.W, (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
        ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) :=
    fun o ho => (hSL o ho).2.2.2.2 t ht
  haveI : Nonempty (FaceBlock V) := ⟨⟨0, 0, []⟩⟩
  choose! BL hBL using hB
  have hf2 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D (r0 + t))) = 17 := by rw [H.ρ.face_fdart]; exact hf
  refine famBlocks_false H (H.ρ.fdart D (r0 + t)) hf2 (os.map BL) (fun b => List.range' b.s (b.p - 1))
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
    exact (hBL o ho).1
  · intro b hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
    obtain ⟨-, hs, hp, -⟩ := hBL o ho
    rw [hs, hp]
    have := hendo o ho
    omega
  · intro b hb x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
    exact (hBL o ho).2.2.2.2 x hx
  · rw [List.pairwise_map]
    refine hNA.imp_of_mem fun {o o'} ho ho' hR0 => ⟨?_, ?_⟩
    · obtain ⟨-, hs, hp, -⟩ := hBL o ho
      obtain ⟨-, hs', hp', -⟩ := hBL o' ho'
      rw [hs, hp, hs', hp']
      obtain ⟨h1, h2, h3, h4, -⟩ := hSL o ho
      obtain ⟨h1', h2', h3', h4', -⟩ := hSL o' ho'
      have e1 := hendo o ho
      have e2 := hendo o' ho'
      by_cases hle : (ST o + 17 - t) % 17 ≤ (ST o' + 17 - t) % 17
      · left
        by_contra hcon
        by_cases hin : (ST o' + 17 - t) % 17 < (ST o + 17 - t) % 17 + LEN o
        · have := (hR0 _ (h4 ((ST o' + 17 - t) % 17 - (ST o + 17 - t) % 17) (by omega)) _
            (h4' 0 (by omega))).1
          apply this
          omega
        · have := (hR0 _ (h4 (LEN o - 1) (by omega)) _ (h4' 0 (by omega))).2.1
          apply this
          omega
      · right
        by_contra hcon
        by_cases hin : (ST o + 17 - t) % 17 < (ST o' + 17 - t) % 17 + LEN o'
        · have := (hR0 _ (h4 0 (by omega)) _
            (h4' ((ST o + 17 - t) % 17 - (ST o' + 17 - t) % 17) (by omega))).1
          apply this
          omega
        · have := (hR0 _ (h4 0 (by omega)) _ (h4' (LEN o' - 1) (by omega))).2.2.1
          apply this
          omega
    · intro k hk k' hk'
      obtain ⟨-, hs, hp, -⟩ := hBL o ho
      obtain ⟨-, hs', hp', -⟩ := hBL o' ho'
      have hk2 : k ∈ List.range' (BL o).s ((BL o).p - 1) := hk
      have hk2' : k' ∈ List.range' (BL o').s ((BL o').p - 1) := hk'
      rw [hs, hp, List.mem_range'_1] at hk2
      rw [hs', hp', List.mem_range'_1] at hk2'
      obtain ⟨h1, -, -, h4, -⟩ := hSL o ho
      obtain ⟨h1', -, -, h4', -⟩ := hSL o' ho'
      have hpk := h4 (k - (ST o + 17 - t) % 17) (by omega)
      have hqk := h4' (k' - (ST o' + 17 - t) % 17) (by omega)
      have hna := (hR0 _ hpk _ hqk).2.2.2
      rw [nbr_rebase H D hf r0 t k ((ST o + (k - (ST o + 17 - t) % 17)) % 17) (by omega),
        nbr_rebase H D hf r0 t k' ((ST o' + (k' - (ST o' + 17 - t) % 17)) % 17) (by omega)]
      exact hna
  · rw [List.map_map]
    have heq : os.map ((fun b : FaceBlock V => b.W.length - b.p) ∘ BL) =
        os.map fun o => (R10F.Arr17C.objVal (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word o).getD 0 :=
      List.map_congr_left fun o ho => (hBL o ho).2.2.2.1
    rw [heq]
    exact hsum

/-- **The FAM obligation under `famOccurs35`.** -/
def FamSoundN35 (H : HK.HKData G) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) (obs : List ℕ), R10F.Arr17C.Live H D R a →
    famOccurs35 (R10F.Arr17C.slots a.cls a.ori a.gl 0) obs = true →
    R10F.Arr17C.famKill (R10F.Arr17C.slots a.cls a.ori a.gl 0) a.word obs = true → False

/-- **`FamSoundN35` holds** (the CNA instance of `famCore35`, as T54M's `famSoundN_of_core`). -/
theorem famSoundN35_of_core (H : HK.HKData G) : FamSoundN35 H := by
  intro D R a obs hL hocc hk
  obtain ⟨r0, c, hR, hW0⟩ := R10F.Arr17C.wordAt_live hL
  have hL' := hL
  obtain ⟨⟨hf, -⟩, ⟨p0, hv⟩, -⟩ := hL'
  have hW := wordOK_live hv hW0
  have hS := slotOK_live hf hv hR hW0
  obtain ⟨hval, htot, hP⟩ := famKill_facts hk
  refine famCore35 H D R a hL hR obs hocc hval htot ?_
  refine hP.imp_of_mem fun {o o'} ho ho' h => fun p hp q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h p hp q hq
  obtain ⟨v, hov⟩ := hval o ho
  obtain ⟨v', hov'⟩ := hval o' ho'
  exact ⟨h1, h2, h3, cna_nadj H D hf r0 _ a.word hW hS p q (objPos_lt hv o v hov p hp) (objPos_lt hv o' v' hov' q hq) h4⟩

/-- `FamSoundN35` contains T54M's `FamSoundN`. -/
theorem famSoundN_of_35 (H : HK.HKData G) (h : FamSoundN35 H) : FamSoundN H :=
  fun D R a obs hL hocc hk => h D R a obs hL (famOccurs35_of_famOccurs _ obs hocc) hk

end Erdos64.Planar.Top.R10F.Max9

end

#print axioms Erdos64.Planar.Top.R10F.Max9.c1_occ35
#print axioms Erdos64.Planar.Top.R10F.Max9.obj_clu35
#print axioms Erdos64.Planar.Top.R10F.Max9.objData35
#print axioms Erdos64.Planar.Top.R10F.Max9.famCore35
#print axioms Erdos64.Planar.Top.R10F.Max9.famSoundN35_of_core
#print axioms Erdos64.Planar.Top.R10F.Max9.famOccurs35_of_famOccurs
