/-
Erdős Problem 64 for cubic planar graphs: class route tables of Form B from class completeness (agent RP27).
-/
module

public import Erdos64.Planar.Top.BR10FormBR3
public import Erdos64.Planar.HK.S4.RP27CSound

/-!
# `ClsRouteAt` from `R3PairAtCls` and a static route check

`clsRouteAt_of_cls`: for a survivor pair `(k1, k2)` at the length `n`, class completeness `R3PairAtCls H n k1 k2 cl`
and a passing static check `clsTabChk k1 k2 n cl pats` give BR10's class route table `ClsRouteAt H n k1 k2`.

* No common vertex off `f`: the text routes (`tabRoute`), as in `clsRouteAt_of_r3`.
* A class state `κ`: a route pattern `q ∈ pats` with the orientation of the class and an identification list that
  contains every pair `(v, w)` with a common label `≥ n` in `κ` (`idsChk`). The rows of `q` give, for every
  `t ≤ keyMW k1 + keyMW k2`, values `ω1 + ω2 = t` and valid routes (`rtOK`) with no identified pair `(v, w)`,
  `v ∈ Q1`, `w ∈ Q2` (`patOK`). By `LabMatch`, a common vertex of the two routes has a common label; a label `≥ n`
  would be an identified pair, so the label is `< n` and the vertex is on `f`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset HK.S5 HK.S3 HK.S3.Tree Top.Brg Top.BR10
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A route entry of value `ω` for the type `T`: `ω = 0`, or a valid route of length `|P| + ω`. -/
def rtOK (T : ClusterType) (Q : List ℕ) (ω : ℕ) : Bool :=
  ω == 0 || (T.routeOK (ClusterType.toFin T Q) && (ClusterType.toFin T Q).length == T.path.length + ω)

/-- Every pair `(v, w)` (side-1 vertex `v`, side-2 vertex `w`) with a common label `≥ n` in `κ` is in `ids`. -/
def idsChk (n : ℕ) (κ : State) (ids : List (ℕ × ℕ)) : Bool :=
  κ.all fun e1 => e1.1.1 != 1 || decide (e1.2 < n) ||
    κ.all fun e2 => e2.1.1 != 2 || e2.2 != e1.2 || ids.contains (e1.1.2, e2.1.2)

/-- A route pattern: orientation `o`, identified pairs, rows `(ω1, ω2, Q1, Q2)`. -/
abbrev RPat := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × List ℕ × List ℕ)

/-- The rows of a pattern: for every `t ≤ M` a row with `ω1 + ω2 = t`, valid routes for the types of the
orientation, and (both values positive) no identified pair with `v ∈ Q1`, `w ∈ Q2`. -/
def patOK (k1 k2 M : ℕ) (q : RPat) : Bool :=
  (List.range (M + 1)).all fun t => q.2.2.any fun row =>
    (row.1 + row.2.1 == t) && rtOK (tdxT1 k1 q.1) row.2.2.1 row.1 && rtOK (tdxT2 k2 q.1) row.2.2.2 row.2.1 &&
      (row.1 == 0 || row.2.1 == 0 ||
        q.2.1.all fun vw => !(row.2.2.1.contains vw.1 && row.2.2.2.contains vw.2))

/-- The static class route check of one survivor pair at one length: all patterns pass, and every class state has a
pattern of its orientation whose identification list covers its common labels `≥ n`. -/
def clsTabChk (k1 k2 n : ℕ) (cl : List (ℕ × ℕ × State)) (pats : List RPat) : Bool :=
  pats.all (patOK k1 k2 (keyMW k1 + keyMW k2)) &&
    cl.all fun e => pats.any fun q => (q.1 == e.1) && idsChk n e.2.2 q.2.1

theorem mem_toFin_val {X : ClusterType} {l : List ℕ} {v : Fin X.n} (h : v ∈ ClusterType.toFin X l) :
    v.val ∈ l := by
  unfold ClusterType.toFin at h
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.1 h
  split at he
  · rename_i hlt
    have hv : v = ⟨i, hlt⟩ := (Option.some.inj he).symm
    rw [hv]
    exact hi
  · cases he

/-- **The class route table from class completeness.** -/
theorem clsRouteAt_of_cls (H : HK.HKData G) (n k1 k2 : ℕ) (h1 : 1 ≤ k1) (h1' : k1 ≤ 36) (h2 : 1 ≤ k2)
    (h2' : k2 ≤ 36) (hP1 : keyIsP k1 = true) (hP2 : keyIsP k2 = true) (cl : List (ℕ × ℕ × State))
    (h : R3PairAtCls H n k1 k2 cl) (pats : List RPat) (hchk : clsTabChk k1 k2 n cl pats = true) :
    ClsRouteAt H n k1 k2 := by
  intro f c1 c2 o a ho hT1 hT2 hn ha1 ha2 hd hc1 hc2 t ht
  rcases h f c1 c2 o a ho hT1 hT2 hn ha1 ha2 hd hc1 hc2 with hno | ⟨κ, hκ, hm⟩
  · -- no common vertex off `f`: the text routes
    have hk1 : keyOf c1 = k1 := keyOf_eq_of_T c1 h1 h1' hT1
    have hk2 : keyOf c2 = k2 := keyOf_eq_of_T c2 h2 h2' hT2
    have hM : t ≤ HK.S4.extM (HK.S4.fIdx k1) + HK.S4.extM (HK.S4.fIdx k2) := by
      rw [← mrow_keyM_fIdx k1 (by omega) hP1, ← mrow_keyM_fIdx k2 (by omega) hP2]
      have e1 := keyMW_le k1
      have e2 := keyMW_le k2
      omega
    have hmem : t ∈ HK.S4.extSet (HK.S4.fIdx k1) + HK.S4.extSet (HK.S4.fIdx k2) := by
      rw [HK.S4.pair_extSet]
      exact Set.mem_Icc.2 ⟨Nat.zero_le _, hM⟩
    obtain ⟨ω1, hω1, ω2, hω2, hsum⟩ := Set.mem_add.1 hmem
    refine ⟨ω1, ω2, tabRoute c1 ω1, tabRoute c2 ω2, hsum, fun hp => ?_, fun hp => ?_,
      fun _ _ v _ w _ hvw => hno v w hvw⟩
    · exact tabRoute_spec c1 ω1 (by rw [hk1]; exact hP1) (by rw [hk1]; exact hω1) hp
    · exact tabRoute_spec c2 ω2 (by rw [hk2]; exact hP2) (by rw [hk2]; exact hω2) hp
  · -- a class state: the rows of its pattern
    unfold clsTabChk at hchk
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hchk
    obtain ⟨hpats, hcl⟩ := hchk
    obtain ⟨q, hq, hqc⟩ := List.any_eq_true.1 (hcl _ hκ)
    rw [Bool.and_eq_true, beq_iff_eq] at hqc
    obtain ⟨hqo, hids⟩ := hqc
    have hqo' : q.1 = o := hqo
    have hpat := hpats q hq
    unfold patOK at hpat
    rw [List.all_eq_true] at hpat
    obtain ⟨row, -, hrc⟩ := List.any_eq_true.1 (hpat t (List.mem_range.2 (by omega)))
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hrc
    obtain ⟨⟨⟨hsum, hr1⟩, hr2⟩, hdis⟩ := hrc
    refine ⟨row.1, row.2.1, row.2.2.1, row.2.2.2, hsum, fun hp => ?_, fun hp => ?_,
      fun hp1 hp2 v hv w hw hvw => ?_⟩
    · unfold rtOK at hr1
      rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, beq_iff_eq] at hr1
      rcases hr1 with h0 | ⟨hok, hlen⟩
      · omega
      · rw [hT1, ← hqo']
        exact ⟨hok, hlen⟩
    · unfold rtOK at hr2
      rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, beq_iff_eq] at hr2
      rcases hr2 with h0 | ⟨hok, hlen⟩
      · omega
      · rw [hT2, ← hqo']
        exact ⟨hok, hlen⟩
    · obtain ⟨hm1, -, hm3⟩ := hm
      obtain ⟨ℓ, hl, hlt, -⟩ := hm1 v
      by_cases hln : ℓ < n
      · rw [hlt hln]
        have hfm := H.ρ.fvert_mem_faceVerts_ex c1.d₀ ℓ
        rwa [c1.face_d₀] at hfm
      · exfalso
        have heq := (hm3 v w).1 hvw
        rw [hl] at heq
        have m1 := lkp_mem κ (1, v.val) ℓ hl
        have m2 := lkp_mem κ (2, w.val) ℓ heq.symm
        unfold idsChk at hids
        have h1e : ((1 != 1) || decide (ℓ < n) || κ.all fun e2 => e2.1.1 != 2 || e2.2 != ℓ ||
            q.2.1.contains (v.val, e2.1.2)) = true := List.all_eq_true.1 hids _ m1
        rw [bne_self_eq_false, Bool.false_or, decide_eq_false hln, Bool.false_or] at h1e
        have h2e : ((2 != 2) || (ℓ != ℓ) || q.2.1.contains (v.val, w.val)) = true :=
          List.all_eq_true.1 h1e _ m2
        rw [bne_self_eq_false, bne_self_eq_false, Bool.false_or, Bool.false_or] at h2e
        have hvwm : (v.val, w.val) ∈ q.2.1 := List.contains_iff_mem.1 h2e
        rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hdis
        rcases hdis with (h0 | h0) | hall
        · omega
        · omega
        · have hx := List.all_eq_true.1 hall _ hvwm
          simp at hx
          rcases hx with hx | hx
          · exact hx (mem_toFin_val hv)
          · exact hx (mem_toFin_val hw)

/-- **The four class route tables at one length** from class completeness and the static checks. -/
theorem clsRoutesAt_of_cls (H : HK.HKData G) (n : ℕ) (cl25 cl28 cl55 cl2830 : List (ℕ × ℕ × State))
    (h25 : R3PairAtCls H n 2 5 cl25) (h28 : R3PairAtCls H n 2 8 cl28) (h55 : R3PairAtCls H n 5 5 cl55)
    (h2830 : R3PairAtCls H n 28 30 cl2830) (p25 p28 p55 p2830 : List RPat)
    (c25 : clsTabChk 2 5 n cl25 p25 = true) (c28 : clsTabChk 2 8 n cl28 p28 = true)
    (c55 : clsTabChk 5 5 n cl55 p55 = true) (c2830 : clsTabChk 28 30 n cl2830 p2830 = true) :
    ClsRoutesAt H n :=
  ⟨clsRouteAt_of_cls H n 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      cl25 h25 p25 c25,
    clsRouteAt_of_cls H n 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      cl28 h28 p28 c28,
    clsRouteAt_of_cls H n 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      cl55 h55 p55 c55,
    clsRouteAt_of_cls H n 28 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      cl2830 h2830 p2830 c2830⟩

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.clsRouteAt_of_cls
#print axioms Erdos64.Planar.Top.RP27.clsRoutesAt_of_cls
