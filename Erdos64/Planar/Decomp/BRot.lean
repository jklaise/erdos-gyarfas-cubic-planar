/-
Erdős Problem 64 for cubic planar graphs. Track D: the rotation system of the induced subgraph
`G[S]` (the skip restriction).
-/
module

public import Erdos64.Planar.Decomp.Faces

/-!
# The rotation system of the induced subgraph `G[S]`

Let `ρ` be a rotation system of the cubic graph `G` and `S` a finset of vertices. The *skip* map
sends
a dart `δ` to the next dart of its rotation whose head lies in `S` (if one of the next two darts has
head in `S`), and to `δ` otherwise. On the darts of `G` with both ends in `S` it is a permutation,
and transported to the darts of the induced graph `G.induce S` it is a rotation system `skipRot`.

* `Erdos64.Planar.Decomp.skipG`, `predG`: the skip map and its inverse.
* `Erdos64.Planar.Decomp.skipE`: the skip map as a permutation of the darts with both ends in `S`.
* `Erdos64.Planar.Decomp.skipRot`: the rotation system of `G.induce S`.
-/

@[expose] public section

namespace Erdos64.Planar.Decomp

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The next dart of the rotation with head in `S`, among the next two darts; otherwise `δ`. -/
def skipG (ρ : RotationSystem G) (S : Finset V) (δ : G.Dart) : G.Dart :=
  if (ρ.rot δ).snd ∈ S then ρ.rot δ
  else if (ρ.rot (ρ.rot δ)).snd ∈ S then ρ.rot (ρ.rot δ)
  else δ

/-- The previous dart of the rotation with head in `S`, among the previous two darts; otherwise
`δ`. -/
def predG (ρ : RotationSystem G) (S : Finset V) (δ : G.Dart) : G.Dart :=
  if (ρ.rot (ρ.rot δ)).snd ∈ S then ρ.rot (ρ.rot δ)
  else if (ρ.rot δ).snd ∈ S then ρ.rot δ
  else δ

section Skip

variable (ρ : RotationSystem G) (S : Finset V)

omit [Fintype V] [DecidableRel G.Adj] in
theorem skipG_eq_of₁ {δ : G.Dart} (h : (ρ.rot δ).snd ∈ S) : skipG ρ S δ = ρ.rot δ :=
  ite_eq_left h

omit [Fintype V] [DecidableRel G.Adj] in
theorem skipG_eq_of₂ {δ : G.Dart} (h₁ : ¬ (ρ.rot δ).snd ∈ S)
    (h₂ : (ρ.rot (ρ.rot δ)).snd ∈ S) : skipG ρ S δ = ρ.rot (ρ.rot δ) := by
  unfold skipG
  rw [ite_eq_right h₁, ite_eq_left h₂]

omit [Fintype V] [DecidableRel G.Adj] in
theorem skipG_eq_of₃ {δ : G.Dart} (h₁ : ¬ (ρ.rot δ).snd ∈ S)
    (h₂ : ¬ (ρ.rot (ρ.rot δ)).snd ∈ S) : skipG ρ S δ = δ := by
  unfold skipG
  rw [ite_eq_right h₁, ite_eq_right h₂]

omit [Fintype V] [DecidableRel G.Adj] in
theorem predG_eq_of₁ {δ : G.Dart} (h : (ρ.rot (ρ.rot δ)).snd ∈ S) :
    predG ρ S δ = ρ.rot (ρ.rot δ) :=
  ite_eq_left h

omit [Fintype V] [DecidableRel G.Adj] in
theorem predG_eq_of₂ {δ : G.Dart} (h₁ : ¬ (ρ.rot (ρ.rot δ)).snd ∈ S)
    (h₂ : (ρ.rot δ).snd ∈ S) : predG ρ S δ = ρ.rot δ := by
  unfold predG
  rw [ite_eq_right h₁, ite_eq_left h₂]

omit [Fintype V] [DecidableRel G.Adj] in
theorem predG_eq_of₃ {δ : G.Dart} (h₁ : ¬ (ρ.rot (ρ.rot δ)).snd ∈ S)
    (h₂ : ¬ (ρ.rot δ).snd ∈ S) : predG ρ S δ = δ := by
  unfold predG
  rw [ite_eq_right h₁, ite_eq_right h₂]

omit [Fintype V] [DecidableRel G.Adj] in
theorem skipG_fst (δ : G.Dart) : (skipG ρ S δ).fst = δ.fst := by
  unfold skipG
  split_ifs with h₁ h₂
  · exact ρ.fst_rot δ
  · rw [ρ.fst_rot, ρ.fst_rot]
  · rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem predG_fst (δ : G.Dart) : (predG ρ S δ).fst = δ.fst := by
  unfold predG
  split_ifs with h₁ h₂
  · rw [ρ.fst_rot, ρ.fst_rot]
  · exact ρ.fst_rot δ
  · rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem skipG_snd_mem {δ : G.Dart} (h : δ.snd ∈ S) : (skipG ρ S δ).snd ∈ S := by
  unfold skipG
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂
  · exact h

omit [Fintype V] [DecidableRel G.Adj] in
theorem predG_snd_mem {δ : G.Dart} (h : δ.snd ∈ S) : (predG ρ S δ).snd ∈ S := by
  unfold predG
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂
  · exact h

/-- The previous dart undoes the skip map, on the darts with head in `S`. -/
theorem predG_skipG (hreg : G.IsRegularOfDegree 3) {δ : G.Dart} (hδ : δ.snd ∈ S) :
    predG ρ S (skipG ρ S δ) = δ := by
  have h3 : ρ.rot (ρ.rot (ρ.rot δ)) = δ := ρ.rot_rot_rot hreg δ
  by_cases ha : (ρ.rot δ).snd ∈ S
  · rw [skipG_eq_of₁ ρ S ha]
    have hh : (ρ.rot (ρ.rot (ρ.rot δ))).snd ∈ S := by rw [h3]; exact hδ
    exact (predG_eq_of₁ ρ S hh).trans h3
  by_cases hb : (ρ.rot (ρ.rot δ)).snd ∈ S
  · rw [skipG_eq_of₂ ρ S ha hb]
    have h4 : ρ.rot (ρ.rot (ρ.rot (ρ.rot δ))) = ρ.rot δ := ρ.rot_rot_rot hreg (ρ.rot δ)
    have h₁ : ¬ (ρ.rot (ρ.rot (ρ.rot (ρ.rot δ)))).snd ∈ S := by rw [h4]; exact ha
    have h₂ : (ρ.rot (ρ.rot (ρ.rot δ))).snd ∈ S := by rw [h3]; exact hδ
    exact (predG_eq_of₂ ρ S h₁ h₂).trans h3
  · rw [skipG_eq_of₃ ρ S ha hb]
    exact predG_eq_of₃ ρ S hb ha

/-- The skip map undoes the previous dart, on the darts with head in `S`. -/
theorem skipG_predG (hreg : G.IsRegularOfDegree 3) {δ : G.Dart} (hδ : δ.snd ∈ S) :
    skipG ρ S (predG ρ S δ) = δ := by
  have h3 : ρ.rot (ρ.rot (ρ.rot δ)) = δ := ρ.rot_rot_rot hreg δ
  by_cases hb : (ρ.rot (ρ.rot δ)).snd ∈ S
  · rw [predG_eq_of₁ ρ S hb]
    have hh : (ρ.rot (ρ.rot (ρ.rot δ))).snd ∈ S := by rw [h3]; exact hδ
    exact (skipG_eq_of₁ ρ S hh).trans h3
  by_cases ha : (ρ.rot δ).snd ∈ S
  · rw [predG_eq_of₂ ρ S hb ha]
    have hh : (ρ.rot (ρ.rot (ρ.rot δ))).snd ∈ S := by rw [h3]; exact hδ
    exact (skipG_eq_of₂ ρ S hb hh).trans h3
  · rw [predG_eq_of₃ ρ S hb ha]
    exact skipG_eq_of₃ ρ S ha hb

end Skip

/-- The darts of `G` with both ends in `S`. -/
abbrev DartIn (S : Finset V) : Type _ := {δ : G.Dart // δ.fst ∈ S ∧ δ.snd ∈ S}

section Ind

variable (ρ : RotationSystem G) (S : Finset V)

/-- The skip map as a permutation of the darts with both ends in `S`. -/
def skipE (hreg : G.IsRegularOfDegree 3) : DartIn (G := G) S ≃ DartIn (G := G) S where
  toFun δ := ⟨skipG ρ S δ.1, by rw [skipG_fst]; exact δ.2.1, skipG_snd_mem ρ S δ.2.2⟩
  invFun δ := ⟨predG ρ S δ.1, by rw [predG_fst]; exact δ.2.1, predG_snd_mem ρ S δ.2.2⟩
  left_inv δ := Subtype.ext (predG_skipG ρ S hreg δ.2.2)
  right_inv δ := Subtype.ext (skipG_predG ρ S hreg δ.2.2)

theorem skipE_val (hreg : G.IsRegularOfDegree 3) (δ : DartIn (G := G) S) :
    (skipE ρ S hreg δ).1 = skipG ρ S δ.1 :=
  rfl

/-- The darts of the induced subgraph `G.induce S`, as the darts of `G` with both ends in `S`. -/
def iotaS : (G.induce (S : Set V)).Dart ≃ DartIn (G := G) S where
  toFun h := ⟨⟨(h.fst.1, h.snd.1), h.adj⟩, h.fst.2, h.snd.2⟩
  invFun δ := ⟨(⟨δ.1.fst, δ.2.1⟩, ⟨δ.1.snd, δ.2.2⟩), δ.1.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The skip map on the darts of `G.induce S`. -/
def skipInd (hreg : G.IsRegularOfDegree 3) : Equiv.Perm (G.induce (S : Set V)).Dart :=
  (iotaS S).trans ((skipE ρ S hreg).trans (iotaS S).symm)

theorem skipInd_apply (hreg : G.IsRegularOfDegree 3) (h : (G.induce (S : Set V)).Dart) :
    skipInd ρ S hreg h = (iotaS S).symm (skipE ρ S hreg (iotaS S h)) :=
  rfl

theorem skipInd_iter (hreg : G.IsRegularOfDegree 3) (n : ℕ) (h : (G.induce (S : Set V)).Dart) :
    (⇑(skipInd ρ S hreg))^[n] h = (iotaS S).symm ((⇑(skipE ρ S hreg))^[n] (iotaS S h)) := by
  induction n with
  | zero => exact ((iotaS S).symm_apply_apply h).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', skipInd_apply,
      (iotaS S).apply_symm_apply]

/-- The darts of `G` with the same tail lie in one orbit of the skip map. -/
theorem exists_iter_skipE (hreg : G.IsRegularOfDegree 3) (δ δ' : DartIn (G := G) S)
    (hfst : δ.1.fst = δ'.1.fst) : ∃ n : ℕ, (⇑(skipE ρ S hreg))^[n] δ = δ' := by
  rcases ρ.eq_or_eq_rot_or_eq_rot_rot hreg δ.1 δ'.1 hfst.symm with h | h | h
  · exact ⟨0, Subtype.ext h.symm⟩
  · have hsnd : (ρ.rot δ.1).snd ∈ S := by rw [← h]; exact δ'.2.2
    refine ⟨1, Subtype.ext ?_⟩
    rw [Function.iterate_one, skipE_val, skipG_eq_of₁ ρ S hsnd]
    exact h.symm
  · have hb : (ρ.rot (ρ.rot δ.1)).snd ∈ S := by rw [← h]; exact δ'.2.2
    by_cases ha : (ρ.rot δ.1).snd ∈ S
    · refine ⟨2, Subtype.ext ?_⟩
      change (skipE ρ S hreg (skipE ρ S hreg δ)).1 = δ'.1
      rw [skipE_val, skipE_val, skipG_eq_of₁ ρ S ha, skipG_eq_of₁ ρ S hb]
      exact h.symm
    · refine ⟨1, Subtype.ext ?_⟩
      rw [Function.iterate_one, skipE_val, skipG_eq_of₂ ρ S ha hb]
      exact h.symm

/-- The rotation system of the induced subgraph `G.induce S`: the skip map. -/
def skipRot (hreg : G.IsRegularOfDegree 3) : RotationSystem (G.induce (S : Set V)) where
  rot := skipInd ρ S hreg
  fst_rot h := by
    apply Subtype.ext
    change (skipG ρ S (iotaS S h).1).fst = h.fst.1
    rw [skipG_fst]
    rfl
  sameCycle_of_fst_eq h h' hh := by
    have hfst : (iotaS S h).1.fst = (iotaS S h').1.fst := by
      change h.fst.1 = h'.fst.1
      exact congrArg Subtype.val hh
    obtain ⟨n, hn⟩ := exists_iter_skipE ρ S hreg (iotaS S h) (iotaS S h') hfst
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, skipInd_iter, hn,
      (iotaS S).symm_apply_apply]

end Ind

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The reachability inside an induced subgraph along a walk that stays inside the set. -/
theorem reachable_induce {S : Set V} {x y : V} (p : G.Walk x y) :
    ∀ (hx : x ∈ S) (hy : y ∈ S), (∀ z ∈ p.support, z ∈ S) →
      (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | nil =>
    intro hx hy _
    exact SimpleGraph.Reachable.refl _
  | cons h q ih =>
    intro hx hy hp
    have hv : _ ∈ S := hp _ (List.mem_cons_of_mem _ q.start_mem_support)
    have hadj : (G.induce S).Adj ⟨_, hx⟩ ⟨_, hv⟩ := h
    exact hadj.reachable.trans (ih hv hy fun z hz => hp z (List.mem_cons_of_mem _ hz))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The subgraph induced by a set inside which any two vertices are joined is connected. -/
theorem induce_connected (S : Finset V) (hin : InsideConn G S) (hne : S.Nonempty) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty ↥(S : Set V) := ⟨⟨x0, Finset.mem_coe.2 hx0⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, hp⟩ := hin a.1 (Finset.mem_coe.1 a.2) b.1 (Finset.mem_coe.1 b.2)
  exact reachable_induce p a.2 b.2 hp

namespace MinSplit

variable (M : MinSplit G)

/-- The face `d₁` is identified with the face `d₂`: the two faces of the cut meet both sides. -/
noncomputable def mergeF (ρ : RotationSystem G) (f : ρ.Face) : ρ.Face :=
  if f = ρ.face M.d₁ then ρ.face M.d₂ else f

theorem mergeF_of_ne (ρ : RotationSystem G) {f : ρ.Face} (h : f ≠ ρ.face M.d₁) :
    mergeF M ρ f = f := by
  unfold mergeF
  rw [ite_eq_right h]

theorem mergeF_d₁ (ρ : RotationSystem G) : mergeF M ρ (ρ.face M.d₁) = ρ.face M.d₂ := by
  unfold mergeF
  rw [ite_eq_left rfl]

/-- A dart leaving `Aᶜ` is the reverse of a cut dart. -/
theorem dart_eq_of_leaving {f : G.Dart} (h₁ : f.fst ∈ (M.A)ᶜ) (h₂ : f.snd ∉ (M.A)ᶜ) :
    f = M.d₁.symm ∨ f = M.d₂.symm := by
  have hs : f.snd ∈ M.A := by
    by_contra hc
    exact h₂ (Finset.mem_compl.2 hc)
  have hf : f.fst ∉ M.A := Finset.mem_compl.1 h₁
  rcases (M.out_iff f.symm).1 ⟨hs, hf⟩ with h | h
  · left
    rw [← h, Dart.symm_symm]
  · right
    rw [← h, Dart.symm_symm]

theorem mergeF_leaving (ρ : RotationSystem G) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) {f : G.Dart}
    (hf : f = M.d₁.symm ∨ f = M.d₂.symm) :
    mergeF M ρ (ρ.face f) = ρ.face M.d₂ ∧ mergeF M ρ (ρ.face f.symm) = ρ.face M.d₂ := by
  have hne : ρ.face M.d₂ ≠ ρ.face M.d₁ := fun h => M.face_d₁_ne_face_d₂ ρ hconn heuler h.symm
  rcases hf with rfl | rfl
  · refine ⟨?_, ?_⟩
    · rw [← M.face_d₂ ρ hconn heuler]
      exact mergeF_of_ne M ρ hne
    · rw [Dart.symm_symm]
      exact mergeF_d₁ M ρ
  · refine ⟨?_, ?_⟩
    · rw [← M.face_d₁ ρ hconn heuler]
      exact mergeF_d₁ M ρ
    · rw [Dart.symm_symm]
      exact mergeF_of_ne M ρ hne

/-- The skip map respects the merged faces: the faces of a dart and of its skip agree after the
identification of the two cut faces. -/
theorem mergeF_skip (ρ : RotationSystem G) (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) {δ : G.Dart}
    (_h₁ : δ.fst ∈ (M.A)ᶜ) (h₂ : δ.snd ∈ (M.A)ᶜ) :
    mergeF M ρ (ρ.face (skipG ρ (M.A)ᶜ δ.symm)) = mergeF M ρ (ρ.face δ) := by
  have hδf : ρ.face (ρ.rot δ.symm) = ρ.face δ := by
    rw [← ρ.facePerm_apply, ρ.face_facePerm]
  by_cases h1 : (ρ.rot δ.symm).snd ∈ (M.A)ᶜ
  · rw [skipG_eq_of₁ ρ _ h1, hδf]
  · have hf1 : (ρ.rot δ.symm).fst ∈ (M.A)ᶜ := by
      rw [ρ.fst_rot]
      exact h₂
    have hfl := mergeF_leaving M ρ hconn heuler (dart_eq_of_leaving M hf1 h1)
    by_cases h2' : (ρ.rot (ρ.rot δ.symm)).snd ∈ (M.A)ᶜ
    · rw [skipG_eq_of₂ ρ _ h1 h2', ρ.face_rot (ρ.rot δ.symm), ← hδf]
      exact hfl.2.trans hfl.1.symm
    · rw [skipG_eq_of₃ ρ _ h1 h2']
      have hg1 : (ρ.rot (ρ.rot δ.symm)).fst ∈ (M.A)ᶜ := by
        rw [ρ.fst_rot, ρ.fst_rot]
        exact h₂
      have hgl := mergeF_leaving M ρ hconn heuler (dart_eq_of_leaving M hg1 h2')
      have hL := ρ.face_rot (ρ.rot (ρ.rot δ.symm))
      rw [ρ.rot_rot_rot hreg δ.symm] at hL
      rw [hL, ← hδf]
      exact hgl.2.trans hfl.1.symm

theorem exists_dart_inS (ρ : RotationSystem G) (hreg : G.IsRegularOfDegree 3) :
    ∃ δ : G.Dart, δ.fst ∈ (M.A)ᶜ ∧ δ.snd ∈ (M.A)ᶜ ∧
      (ρ.face δ = ρ.face M.d₂ ∨ ρ.face δ = ρ.face M.d₁) := by
  have hx1 : (ρ.facePerm M.d₂).fst ∈ (M.A)ᶜ := by
    rw [ρ.fst_facePerm]
    exact Finset.mem_compl.2 M.not_mem_A_d₂snd
  have hy1 : (ρ.facePerm M.d₁).fst ∈ (M.A)ᶜ := by
    rw [ρ.fst_facePerm]
    exact Finset.mem_compl.2 M.not_mem_A_d₁snd
  by_cases hx2 : (ρ.facePerm M.d₂).snd ∈ (M.A)ᶜ
  · exact ⟨ρ.facePerm M.d₂, hx1, hx2, Or.inl (ρ.face_facePerm M.d₂)⟩
  by_cases hy2 : (ρ.facePerm M.d₁).snd ∈ (M.A)ᶜ
  · exact ⟨ρ.facePerm M.d₁, hy1, hy2, Or.inr (ρ.face_facePerm M.d₁)⟩
  exfalso
  have hx' := dart_eq_of_leaving M hx1 hx2
  have hy' := dart_eq_of_leaving M hy1 hy2
  have hxne : ρ.facePerm M.d₂ ≠ M.d₂.symm := by
    rw [ρ.facePerm_apply]
    exact ρ.rot_ne_self hreg M.d₂.symm
  have hyne : ρ.facePerm M.d₁ ≠ M.d₁.symm := by
    rw [ρ.facePerm_apply]
    exact ρ.rot_ne_self hreg M.d₁.symm
  have hx3 : ρ.facePerm M.d₂ = M.d₁.symm := hx'.resolve_right hxne
  have hy3 : ρ.facePerm M.d₁ = M.d₂.symm := hy'.resolve_left hyne
  have e1 : ρ.rot M.d₂.symm = M.d₁.symm := by
    rw [← ρ.facePerm_apply]
    exact hx3
  have e2 : ρ.rot M.d₁.symm = M.d₂.symm := by
    rw [← ρ.facePerm_apply]
    exact hy3
  have h3 := ρ.rot_rot_rot hreg M.d₂.symm
  rw [e1, e2, e1] at h3
  have h4 : M.d₁ = M.d₂ := by
    have h5 := congrArg Dart.symm h3
    rwa [Dart.symm_symm, Dart.symm_symm] at h5
  exact M.fst_ne (congrArg (fun e : G.Dart => e.fst) h4)

/-- The faces of `G` meeting `Aᶜ`, except the face of `d₁`, are at most the faces of the skip
rotation of `G[Aᶜ]`, plus one. -/
theorem card_facesOf_compl_le (ρ : RotationSystem G) (hreg : G.IsRegularOfDegree 3)
    (hconn : G.Connected) (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) :
    (facesOf ρ (fun x => x ∉ M.A)).card ≤ (skipRot ρ (M.A)ᶜ hreg).numFaces + 1 := by
  let pH : (G.induce (((M.A)ᶜ : Finset V) : Set V)).Dart → ρ.Face :=
    fun h => mergeF M ρ (ρ.face (iotaS (M.A)ᶜ h).1)
  have hp : ∀ h, pH ((skipRot ρ (M.A)ᶜ hreg).facePerm h) = pH h := by
    intro h
    have hfp : (iotaS (M.A)ᶜ ((skipRot ρ (M.A)ᶜ hreg).facePerm h)).1 =
        skipG ρ (M.A)ᶜ (iotaS (M.A)ᶜ h).1.symm := by
      rw [RotationSystem.facePerm_apply]
      change (iotaS (M.A)ᶜ ((iotaS (M.A)ᶜ).symm
        (skipE ρ (M.A)ᶜ hreg (iotaS (M.A)ᶜ h.symm)))).1 = _
      rw [(iotaS (M.A)ᶜ).apply_symm_apply, skipE_val]
      rfl
    change mergeF M ρ (ρ.face (iotaS (M.A)ᶜ ((skipRot ρ (M.A)ᶜ hreg).facePerm h)).1) =
      mergeF M ρ (ρ.face (iotaS (M.A)ᶜ h).1)
    rw [hfp]
    exact M.mergeF_skip ρ hreg hconn heuler (iotaS (M.A)ᶜ h).2.1 (iotaS (M.A)ᶜ h).2.2
  have hT : ∀ b ∈ (facesOf ρ (fun x => x ∉ M.A)).erase (ρ.face M.d₁), ∃ h, pH h = b := by
    intro b hb
    obtain ⟨hbne, hbmem⟩ := Finset.mem_erase.1 hb
    obtain ⟨δ, hδ, hfδ⟩ := (mem_facesOf ρ _ b).1 hbmem
    subst hfδ
    have hδ' : δ.fst ∈ (M.A)ᶜ := Finset.mem_compl.2 hδ
    by_cases hs : δ.snd ∈ (M.A)ᶜ
    · refine ⟨(iotaS (M.A)ᶜ).symm ⟨δ, hδ', hs⟩, ?_⟩
      change mergeF M ρ (ρ.face (iotaS (M.A)ᶜ ((iotaS (M.A)ᶜ).symm ⟨δ, hδ', hs⟩)).1) =
        ρ.face δ
      rw [(iotaS (M.A)ᶜ).apply_symm_apply]
      exact M.mergeF_of_ne ρ hbne
    · rcases dart_eq_of_leaving M hδ' hs with rfl | rfl
      · obtain ⟨δ₀, h₁, h₂, hf⟩ := M.exists_dart_inS ρ hreg
        refine ⟨(iotaS (M.A)ᶜ).symm ⟨δ₀, h₁, h₂⟩, ?_⟩
        change mergeF M ρ (ρ.face (iotaS (M.A)ᶜ ((iotaS (M.A)ᶜ).symm ⟨δ₀, h₁, h₂⟩)).1) =
          ρ.face M.d₁.symm
        rw [(iotaS (M.A)ᶜ).apply_symm_apply, ← M.face_d₂ ρ hconn heuler]
        rcases hf with hf | hf
        · rw [hf]
          exact M.mergeF_of_ne ρ (M.face_d₁_ne_face_d₂ ρ hconn heuler).symm
        · rw [hf]
          exact M.mergeF_d₁ ρ
      · exact absurd (M.face_d₁ ρ hconn heuler).symm hbne
  have hsub := card_le_numFaces_of_const (skipRot ρ (M.A)ᶜ hreg) pH hp _ hT
  have hmem : ρ.face M.d₁ ∈ facesOf ρ (fun x => x ∉ M.A) :=
    (mem_facesOf ρ _ _).2 ⟨M.d₂.symm, M.not_mem_A_d₂snd, (M.face_d₁ ρ hconn heuler).symm⟩
  have hc := Finset.card_erase_add_one hmem
  omega

theorem outD_A : outD G M.A = {M.d₁, M.d₂} := by
  ext e
  rw [mem_outD, Finset.mem_insert, Finset.mem_singleton]
  exact M.out_iff e

theorem card_outD_A : (outD G M.A).card = 2 := by
  rw [M.outD_A, Finset.card_pair]
  intro h
  exact M.fst_ne (congrArg (fun e : G.Dart => e.fst) h)

/-- The darts of the induced subgraph on `Aᶜ`: `3 |Aᶜ| - 2` of them. -/
theorem card_dart_induce (hreg : G.IsRegularOfDegree 3) :
    Fintype.card (G.induce (((M.A)ᶜ : Finset V) : Set V)).Dart + 2 = 3 * (M.A)ᶜ.card := by
  have key := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun δ : G.Dart => δ.fst ∈ (M.A)ᶜ) (p := fun δ : G.Dart => δ.snd ∈ (M.A)ᶜ)
  rw [Finset.filter_filter, Finset.filter_filter] at key
  have h1 := card_dart_fst_mem hreg ((M.A)ᶜ)
  have h2 := card_outD_compl (G := G) M.A
  rw [M.card_outD_A] at h2
  rw [Fintype.card_congr (iotaS (M.A)ᶜ), Fintype.card_subtype]
  have h3 : (univ.filter fun δ : G.Dart => δ.fst ∈ (M.A)ᶜ ∧ ¬ δ.snd ∈ (M.A)ᶜ).card = 2 := h2
  omega

theorem induce_nonempty : ((M.A)ᶜ).Nonempty :=
  ⟨M.d₁.snd, Finset.mem_compl.2 M.not_mem_A_d₁snd⟩

end MinSplit

end Erdos64.Planar.Decomp
