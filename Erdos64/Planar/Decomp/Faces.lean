/-
Erdős Problem 64 for cubic planar graphs. Track D: the faces of a rotation system at a split.
-/
module

public import Erdos64.Planar.Decomp.RGraph
public import Erdos64.Planar.Map.Jordan

/-!
# Faces at a split

Let `ρ` be a rotation system of `G` (Track M's `Erdos64.Planar.RotationSystem`). For a predicate `P`
on the vertices, `facesOf ρ P` is the finset of faces that contain a dart whose tail satisfies `P`.

* `Erdos64.Planar.Decomp.exists_leaving`: side switching along a face.
* `Erdos64.Planar.Decomp.card_le_numFaces_of_const`: a function on the darts that is constant on the
  orbits of the face permutation takes at most `numFaces` values.
* `Erdos64.Planar.Decomp.MinSplit.face_d₁`, `MinSplit.face_d₂`: each cut dart lies on the face
of the
  reversed other cut dart (from Track M's bridge lemma).
* `Erdos64.Planar.Decomp.MinSplit.card_facesOf_add`: the faces meeting `A` and the faces meeting
  `Aᶜ` number `numFaces + 2` together.
-/

@[expose] public section

namespace Erdos64.Planar.Decomp

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} {G : SimpleGraph V}

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- Side switching along a face: if `δ₁` and `δ₂` lie on one face, the tail of `δ₁` satisfies `P`
and the tail of `δ₂` does not, then that face contains a dart from `P` to outside `P`. -/
theorem exists_leaving [Fintype V] [DecidableRel G.Adj] (ρ : RotationSystem G) (P : V → Prop)
    {δ₁ δ₂ : G.Dart} (h : ρ.face δ₁ = ρ.face δ₂) (h1 : P δ₁.fst) (h2 : ¬ P δ₂.fst) :
    ∃ d : G.Dart, ρ.face d = ρ.face δ₁ ∧ P d.fst ∧ ¬ P d.snd := by
  classical
  have hsc : ρ.facePerm.SameCycle δ₁ δ₂ := (ρ.face_eq_iff δ₁ δ₂).1 h
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  have hex : ∃ k : ℕ, ¬ P ((⇑ρ.facePerm)^[k] δ₁).fst := ⟨n, by rw [hn]; exact h2⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, ¬ P ((⇑ρ.facePerm)^[m] δ₁).fst ∧
      ∀ k < m, P ((⇑ρ.facePerm)^[k] δ₁).fst :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨(⇑ρ.facePerm)^[k] δ₁, ρ.face_facePerm_iterate k δ₁, hmin k (Nat.lt_succ_self k), ?_⟩
  rw [Function.iterate_succ_apply', ρ.fst_facePerm] at hm
  exact hm

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- A function on the darts that is constant on the orbits of the face permutation takes at most
`numFaces` values on any finset of values that it hits. -/
theorem card_le_numFaces_of_const {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (ρ : RotationSystem H) {β : Type*}
    [DecidableEq β] (p : H.Dart → β) (hp : ∀ d, p (ρ.facePerm d) = p d) (T : Finset β)
    (hT : ∀ b ∈ T, ∃ d, p d = b) : T.card ≤ ρ.numFaces := by
  have hiter : ∀ (n : ℕ) (a : H.Dart), p ((⇑ρ.facePerm)^[n] a) = p a := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; rw [Function.iterate_succ_apply', hp, ih]
  have hconst : ∀ a b, ρ.facePerm.SameCycle a b → p a = p b := by
    intro a b hab
    obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hn
    rw [← hn, hiter]
  let g : ρ.Face → β := Quotient.lift p (fun a b hab => hconst a b hab)
  have hsub : T ⊆ univ.image g := by
    intro b hb
    obtain ⟨d, hd⟩ := hT b hb
    rw [Finset.mem_image]
    exact ⟨ρ.face d, Finset.mem_univ _, hd⟩
  calc T.card ≤ (univ.image g).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset ρ.Face).card := Finset.card_image_le
    _ = ρ.numFaces := by rw [Finset.card_univ, ρ.numFaces_eq_card]

section EdgeNe

/-- The edge of a dart with both ends in a set `X` differs from the edge of a dart leaving `X`. -/
theorem edge_ne_of_mem {X : Finset V} (d₁ : G.Dart) (hsnd : d₁.snd ∉ X) (d : G.Dart)
    (hd : d.fst ∈ X ∧ d.snd ∈ X) : d.edge ≠ d₁.edge := by
  intro h
  rcases (dart_edge_eq_iff d d₁).1 h with h' | h'
  · exact hsnd (h' ▸ hd.2)
  · exact hsnd (by rw [h'] at hd; exact hd.1)

end EdgeNe

section Faces

variable [Fintype V] [DecidableRel G.Adj]

open Classical in
/-- The faces of `ρ` that contain a dart whose tail satisfies `P`. -/
noncomputable def facesOf (ρ : RotationSystem G) (P : V → Prop) : Finset ρ.Face :=
  univ.filter fun f => ∃ δ : G.Dart, P δ.fst ∧ ρ.face δ = f

theorem mem_facesOf (ρ : RotationSystem G) (P : V → Prop) (f : ρ.Face) :
    f ∈ facesOf ρ P ↔ ∃ δ : G.Dart, P δ.fst ∧ ρ.face δ = f := by
  classical
  simp [facesOf]

end Faces

namespace MinSplit

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (M : MinSplit G)

/-- A cut dart `d` of the minimum split is not a bridge: the two sides are joined without its edge,
through the other cut dart `d'` (whose tail differs from the tail of `d`). -/
theorem not_isBridge_of_cut (d d' : G.Dart) (hd : d.fst ∈ M.A) (hd' : d.snd ∉ M.A)
    (hd'₁ : d'.fst ∈ M.A) (hd'₂ : d'.snd ∉ M.A) (hne : d'.fst ≠ d.fst) :
    ¬ G.IsBridge d.edge := by
  intro hb
  have hb' : G.IsBridge s(d.fst, d.snd) := hb
  rw [isBridge_iff] at hb'
  apply hb'
  -- from `d.fst` to `d'.fst` inside `A`, avoiding the edge of `d`
  obtain ⟨p, hp⟩ := M.conn_in d.fst hd d'.fst hd'₁
  have hpS : ∀ e ∈ p.edges, e ∉ ({d.edge} : Set (Sym2 V)) := by
    intro e he hes
    rw [Set.mem_singleton_iff] at hes
    have he' : e ∈ p.darts.map Dart.edge := he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
    have hxA : x.fst ∈ M.A ∧ x.snd ∈ M.A :=
      ⟨hp _ (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p hx),
        hp _ (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts p hx)⟩
    exact edge_ne_of_mem d hd' x hxA hes
  have h1 : (G.deleteEdges {d.edge}).Reachable d.fst d'.fst := ⟨p.toDeleteEdges _ hpS⟩
  -- the edge of `d'` is not the edge of `d`
  have hde : d'.edge ≠ d.edge := by
    intro h
    rcases (dart_edge_eq_iff d' d).1 h with h' | h'
    · exact hne (by rw [h'])
    · have hfs : d'.fst = d.snd := congrArg (fun x : G.Dart => x.fst) h'
      exact hd' (hfs ▸ hd'₁)
  have hadj : (G.deleteEdges {d.edge}).Adj d'.fst d'.snd := by
    rw [deleteEdges_adj]
    exact ⟨d'.adj, fun hmem => hde (Set.mem_singleton_iff.1 hmem)⟩
  -- from `d'.snd` to `d.snd` outside `A`, avoiding the edge of `d`
  have hsnd : d.symm.snd ∉ (M.A)ᶜ := fun h => (Finset.mem_compl.1 h) hd
  obtain ⟨q, hq⟩ := M.conn_out d'.snd (Finset.mem_compl.2 hd'₂) d.snd (Finset.mem_compl.2 hd')
  have hqS : ∀ e ∈ q.edges, e ∉ ({d.edge} : Set (Sym2 V)) := by
    intro e he hes
    rw [Set.mem_singleton_iff] at hes
    have he' : e ∈ q.darts.map Dart.edge := he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
    have hxC : x.fst ∈ (M.A)ᶜ ∧ x.snd ∈ (M.A)ᶜ :=
      ⟨hq _ (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts q hx),
        hq _ (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts q hx)⟩
    exact edge_ne_of_mem (X := (M.A)ᶜ) d.symm hsnd x hxC (hes.trans (Dart.edge_symm d).symm)
  have h2 : (G.deleteEdges {d.edge}).Reachable d'.snd d.snd := ⟨q.toDeleteEdges _ hqS⟩
  exact h1.trans (hadj.reachable.trans h2)

theorem not_isBridge_d₁ : ¬ G.IsBridge M.d₁.edge :=
  M.not_isBridge_of_cut M.d₁ M.d₂ M.mem_A_d₁fst M.not_mem_A_d₁snd M.mem_A_d₂fst
    M.not_mem_A_d₂snd M.fst_ne.symm

theorem not_isBridge_d₂ : ¬ G.IsBridge M.d₂.edge :=
  M.not_isBridge_of_cut M.d₂ M.d₁ M.mem_A_d₂fst M.not_mem_A_d₂snd M.mem_A_d₁fst
    M.not_mem_A_d₁snd M.fst_ne

/-- The face of the first cut dart is the face of the reverse of the second cut dart. -/
theorem face_d₁ (ρ : RotationSystem G) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) :
    ρ.face M.d₁ = ρ.face M.d₂.symm := by
  obtain ⟨e, he, hPe, hnPe⟩ := exists_leaving ρ (fun x => x ∉ M.A) (δ₁ := ρ.facePerm M.d₁)
    (δ₂ := M.d₁) (ρ.face_facePerm M.d₁)
    (by rw [ρ.fst_facePerm]; exact M.not_mem_A_d₁snd) (fun h => h M.mem_A_d₁fst)
  rw [ρ.face_facePerm] at he
  have hes : e.snd ∈ M.A := not_not.1 hnPe
  rcases (M.out_iff e.symm).1 ⟨hes, hPe⟩ with h' | h'
  · have he' : e = M.d₁.symm := by rw [← h', Dart.symm_symm]
    rw [he'] at he
    exact absurd he.symm (ρ.face_ne_symm_of_not_isBridge hconn heuler M.d₁ M.not_isBridge_d₁)
  · have he' : e = M.d₂.symm := by rw [← h', Dart.symm_symm]
    rw [he'] at he
    exact he.symm

/-- The face of the second cut dart is the face of the reverse of the first cut dart. -/
theorem face_d₂ (ρ : RotationSystem G) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) :
    ρ.face M.d₂ = ρ.face M.d₁.symm := by
  obtain ⟨e, he, hPe, hnPe⟩ := exists_leaving ρ (fun x => x ∉ M.A) (δ₁ := ρ.facePerm M.d₂)
    (δ₂ := M.d₂) (ρ.face_facePerm M.d₂)
    (by rw [ρ.fst_facePerm]; exact M.not_mem_A_d₂snd) (fun h => h M.mem_A_d₂fst)
  rw [ρ.face_facePerm] at he
  have hes : e.snd ∈ M.A := not_not.1 hnPe
  rcases (M.out_iff e.symm).1 ⟨hes, hPe⟩ with h' | h'
  · have he' : e = M.d₁.symm := by rw [← h', Dart.symm_symm]
    rw [he'] at he
    exact he.symm
  · have he' : e = M.d₂.symm := by rw [← h', Dart.symm_symm]
    rw [he'] at he
    exact absurd he.symm (ρ.face_ne_symm_of_not_isBridge hconn heuler M.d₂ M.not_isBridge_d₂)

/-- The two cut darts lie on different faces. -/
theorem face_d₁_ne_face_d₂ (ρ : RotationSystem G) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) :
    ρ.face M.d₁ ≠ ρ.face M.d₂ := by
  intro h
  have h2 := M.face_d₁ ρ hconn heuler
  rw [h] at h2
  exact ρ.face_ne_symm_of_not_isBridge hconn heuler M.d₂ M.not_isBridge_d₂ h2

/-- A face meeting both `A` and `Aᶜ` is one of the two faces of the cut darts. -/
theorem face_mem_cut (ρ : RotationSystem G) {f : ρ.Face}
    (hA : f ∈ facesOf ρ (· ∈ M.A)) (hB : f ∈ facesOf ρ (fun x => x ∉ M.A)) :
    f = ρ.face M.d₁ ∨ f = ρ.face M.d₂ := by
  obtain ⟨δ, hδ, hfδ⟩ := (mem_facesOf ρ _ f).1 hA
  obtain ⟨δ', hδ', hfδ'⟩ := (mem_facesOf ρ _ f).1 hB
  obtain ⟨d, hdf, hdA, hdB⟩ := exists_leaving ρ (· ∈ M.A) (δ₁ := δ) (δ₂ := δ')
    (hfδ.trans hfδ'.symm) hδ hδ'
  rcases (M.out_iff d).1 ⟨hdA, hdB⟩ with h | h
  · left
    rw [← hfδ, ← hdf, h]
  · right
    rw [← hfδ, ← hdf, h]

/-- The faces meeting `A` and the faces meeting `Aᶜ` number the faces plus `2`: together they cover
all faces, and they share exactly the two faces of the cut darts. -/
theorem card_facesOf_add (ρ : RotationSystem G) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) :
    (facesOf ρ (· ∈ M.A)).card + (facesOf ρ (fun x => x ∉ M.A)).card = ρ.numFaces + 2 := by
  classical
  have hunion : facesOf ρ (· ∈ M.A) ∪ facesOf ρ (fun x => x ∉ M.A) = univ := by
    rw [Finset.eq_univ_iff_forall]
    intro f
    obtain ⟨δ, rfl⟩ := Quotient.exists_rep f
    by_cases h : δ.fst ∈ M.A
    · exact Finset.mem_union_left _ ((mem_facesOf ρ _ _).2 ⟨δ, h, rfl⟩)
    · exact Finset.mem_union_right _ ((mem_facesOf ρ _ _).2 ⟨δ, h, rfl⟩)
  have hinter : facesOf ρ (· ∈ M.A) ∩ facesOf ρ (fun x => x ∉ M.A) =
      {ρ.face M.d₁, ρ.face M.d₂} := by
    ext f
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, hB⟩
      exact M.face_mem_cut ρ hA hB
    · rintro (rfl | rfl)
      · exact ⟨(mem_facesOf ρ _ _).2 ⟨M.d₁, M.mem_A_d₁fst, rfl⟩,
          (mem_facesOf ρ _ _).2 ⟨M.d₂.symm, M.not_mem_A_d₂snd, (M.face_d₁ ρ hconn heuler).symm⟩⟩
      · exact ⟨(mem_facesOf ρ _ _).2 ⟨M.d₂, M.mem_A_d₂fst, rfl⟩,
          (mem_facesOf ρ _ _).2 ⟨M.d₁.symm, M.not_mem_A_d₁snd, (M.face_d₂ ρ hconn heuler).symm⟩⟩
  have hc := Finset.card_union_add_card_inter (facesOf ρ (· ∈ M.A))
    (facesOf ρ (fun x => x ∉ M.A))
  rw [hunion, hinter, Finset.card_pair (M.face_d₁_ne_face_d₂ ρ hconn heuler), Finset.card_univ,
    ← ρ.numFaces_eq_card] at hc
  omega

end MinSplit

end Erdos64.Planar.Decomp
