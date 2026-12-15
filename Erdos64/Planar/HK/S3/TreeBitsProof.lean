/-
Erdős Problem 64 for cubic planar graphs: the bitmask checker equals the list checker (Track S3T).

Layer four and the top theorem of the equality proof of `chkTopB`. The mutual induction over `Cert`
has the shape of `chk_sound` and `kids_sound` in `TreeSound.lean`. Each step uses the invariant `Inv`
of `TreeBitsInv`. The top theorem `chkTopB_eq` needs the hypotheses `PairOK P` of `TreeBitsInit`.
-/
module

public import Erdos64.Planar.HK.S3.TreeBitsInv

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

mutual

/-- The bitmask tree check equals the list tree check, under the invariant. -/
theorem chkB_eq {P : Pair} (h : PairOK P) :
    ∀ (c : Cert) (D : State) (S U1 U2 : ℕ), Inv P D S U1 U2 →
      chkB P (clusterFaces P) D.length S U1 U2 c = chk P D.length (D ++ initState P) c
  | .node ch, D, S, U1, U2, hI => by
    rw [chkB, chk]
    rcases hsv : P.order[D.length]? with _ | sv
    · simp only [hsv]
    · simp only [hsv]
      by_cases hv : ValidV P sv.1 sv.2
      · have hs : sv.1 = 1 ∨ sv.1 = 2 := by
          rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have hz : (fld S (kid P sv.1 sv.2) == 0) =
            !((D ++ initState P).map Prod.fst).contains sv := by
          by_cases hf : fld S (kid P sv.1 sv.2) = 0
          · have hnot := (fld_zero_iff hI hv).1 hf
            have hc : ((D ++ initState P).map Prod.fst).contains sv = false := by
              cases hcc : ((D ++ initState P).map Prod.fst).contains sv
              · rfl
              · exact absurd (List.contains_iff_mem.1 hcc) hnot
            simp only [hf, hc, beq_self_eq_true, Bool.not_false]
          · have hin : sv ∈ (D ++ initState P).map Prod.fst := by
              by_contra hnot
              exact hf ((fld_zero_iff hI hv).2 hnot)
            have hc : ((D ++ initState P).map Prod.fst).contains sv = true :=
              List.contains_iff_mem.2 hin
            rw [hc]
            simp [hf]
        rw [hz, candsB_eq h hI hs]
        by_cases hf : fld S (kid P sv.1 sv.2) = 0
        · have hc : ((D ++ initState P).map Prod.fst).contains sv = false := by
            cases hcc : ((D ++ initState P).map Prod.fst).contains sv
            · rfl
            · exact absurd (List.contains_iff_mem.1 hcc) ((fld_zero_iff hI hv).1 hf)
          congr 1
          exact kids_eq h D S U1 U2 sv hI hsv hv hf (cands P (D ++ initState P) sv.1 D.length) ch
            (fun _ hℓ => hℓ)
        · have hc : ((D ++ initState P).map Prod.fst).contains sv = true := by
            have hin : sv ∈ (D ++ initState P).map Prod.fst := by
              by_contra hnot
              exact hf ((fld_zero_iff hI hv).2 hnot)
            exact List.contains_iff_mem.2 hin
          rw [hc]
          simp
      · have hd : decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) = false := by
          rw [decide_eq_false_iff_not]
          exact hv
        simp [hd]
  | .m2 i p j q k r, D, S, U1, U2, hI => by
    simp only [chkB, chk, leafOK]
    exact m2B_eq P S (D ++ initState P) hI.hfld (fv_of h) i p j q k r
  | .t3 x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4, D, S, U1, U2, hI => by
    simp only [chkB, chk, leafOK]
    exact t3B_eq P S (D ++ initState P) hI.hfld (fv_of h) x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4
  | .l13 i px py j qx qy, D, S, U1, U2, hI => by
    simp only [chkB, chk, leafOK]
    exact l13B_eq P S (D ++ initState P) hI.hfld (fv_of h) i px py j qx qy

/-- The children of a node: the bitmask children equal the list children. -/
theorem kids_eq {P : Pair} (h : PairOK P) :
    ∀ (D : State) (S U1 U2 : ℕ) (sv : ℕ × ℕ), Inv P D S U1 U2 →
      P.order[D.length]? = some sv → ValidV P sv.1 sv.2 → fld S (kid P sv.1 sv.2) = 0 →
      ∀ (ls : List ℕ) (cs : List Cert),
        (∀ ℓ ∈ ls, ℓ ∈ cands P (D ++ initState P) sv.1 D.length) →
        kidsB P (clusterFaces P) D.length S U1 U2 sv ls cs =
          chkKids P D.length (D ++ initState P) sv ls cs
  | _, _, _, _, _, _, _, _, _, [], [], _ => rfl
  | D, S, U1, U2, sv, hI, hsv, hv, hf, ℓ :: ls, c :: cs, hls => by
    have hℓ : ℓ ∈ cands P (D ++ initState P) sv.1 D.length := hls ℓ List.mem_cons_self
    have hI' := inv_step h hI hsv hv hf hℓ
    have hc := chkB_eq h c ((sv, ℓ) :: D) _ _ _ hI'
    have hrest := kids_eq h D S U1 U2 sv hI hsv hv hf ls cs
      (fun x hx => hls x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.cons_append] at hc
    simp only [kidsB, chkKids]
    rw [hc, hrest]
  | _, _, _, _, _, _, _, _, _, [], _ :: _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _ :: _, [], _ => rfl

end

/-- The top theorem: the bitmask checker equals the list checker, for a pair with `PairOK`. -/
theorem chkTopB_eq {P : Pair} (h : PairOK P) (c : Cert) : chkTopB P c = chkTop P c := by
  have hI := init_inv h
  have hc := chkB_eq h c [] _ _ _ hI
  simp only [List.length_nil, List.nil_append] at hc
  unfold chkTopB chkTop
  exact hc

end Erdos64.Planar.HK.S3.Tree
