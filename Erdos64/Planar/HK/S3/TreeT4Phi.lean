/-
Erdős Problem 64 for cubic planar graphs: the label map of a T4 witness (Track S3T, item 2, layer three).

`addFace` reads the labels of one internal face of the type from a configuration cycle, at a rotation, and
records them in a list of (vertex, label) pairs. Layer three says what a successful read gives: the
vertex at position `i` of the face has the label of the configuration cycle at `(r + i) mod length`, and
entries recorded earlier keep their labels.
-/
module

public import Erdos64.Planar.HK.S3.TreeT4Extract

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- One step of `addFace`: read the position `i` of the internal face. -/
theorem addFace_step_spec (cyc F : List ℕ) (r : ℕ) (phi : List (ℕ × ℕ)) (n : ℕ) (acc : List (ℕ × ℕ))
    (hstep : (match List.lookup (F.getD n 0) phi with
      | some y => if y = cyc.getD ((r + n) % F.length) 0 then some phi else none
      | none => some (((F.getD n 0), cyc.getD ((r + n) % F.length) 0) :: phi)) = some acc) :
    List.lookup (F.getD n 0) acc = some (cyc.getD ((r + n) % F.length) 0) ∧
      ∀ v y, List.lookup v phi = some y → List.lookup v acc = some y := by
  split at hstep
  · rename_i y hl
    split at hstep
    · rename_i hy
      cases hstep
      exact ⟨by rw [hl, hy], fun _ _ hz => hz⟩
    · simp at hstep
  · rename_i hl
    cases hstep
    refine ⟨by simp, fun v z hz => ?_⟩
    have hne : F.getD n 0 ≠ v := fun hv => by
      rw [← hv, hl] at hz
      cases hz
    have hb : (v == F.getD n 0) = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hne (beq_iff_eq.1 h).symm
    simp only [List.lookup_cons, hb]
    exact hz

/-- The fold of `addFace` over the first `n` positions: every position below `n` has its label, and the
entries recorded before the fold keep their labels. -/
theorem addFace_fold_spec (cyc F : List ℕ) (r : ℕ) : ∀ (n : ℕ) (phi acc : List (ℕ × ℕ)),
    (List.range n).foldlM (fun acc i =>
      let v := F.getD i 0
      let x := cyc.getD ((r + i) % F.length) 0
      match List.lookup v acc with
      | some y => if y = x then some acc else none
      | none => some ((v, x) :: acc)) phi = some acc →
    (∀ i < n, List.lookup (F.getD i 0) acc = some (cyc.getD ((r + i) % F.length) 0)) ∧
      ∀ v y, List.lookup v phi = some y → List.lookup v acc = some y
  | 0, phi, acc, h => by
    simp only [List.range_zero, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ hz => hz⟩
  | n + 1, phi, acc, h => by
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hIH1, hIH2⟩ := addFace_fold_spec cyc F r n phi a ha
    have hgb : (match List.lookup (F.getD n 0) a with
        | some y => if y = cyc.getD ((r + n) % F.length) 0 then some a else none
        | none => some ((F.getD n 0, cyc.getD ((r + n) % F.length) 0) :: a)) = some acc := by
      simpa [List.foldlM_cons, List.foldlM_nil] using hb
    have hstep := addFace_step_spec cyc F r a n acc hgb
    refine ⟨fun i hi => ?_, fun v y hv => hstep.2 v y (hIH2 v y hv)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
    · exact hstep.2 _ _ (hIH1 i hlt)
    · subst heq
      exact hstep.1

/-- `addFace` read at all positions, as a statement about the recorded labels. -/
theorem addFace_spec (cyc F : List ℕ) (r : ℕ) (phi acc : List (ℕ × ℕ))
    (h : addFace cyc F r phi = some acc) :
    (∀ i < F.length, List.lookup (F.getD i 0) acc = some (cyc.getD ((r + i) % F.length) 0)) ∧
      ∀ v y, List.lookup v phi = some y → List.lookup v acc = some y := by
  unfold addFace at h
  exact addFace_fold_spec cyc F r F.length phi acc h

/-- The faces of a witness are read in order. Every face has its labels in the final map, and the
entries recorded before the reading keep their labels. -/
theorem zip_fold_spec (cfg : List (List ℕ)) :
    ∀ (L : List (List ℕ × (ℕ × ℕ))) (phi0 phi' : List (ℕ × ℕ)),
    L.foldlM (fun (acc : List (ℕ × ℕ)) (p : List ℕ × (ℕ × ℕ)) =>
      match cfg[p.2.1]? with
      | none => none
      | some cyc => if cyc.length = p.1.length then addFace cyc p.1 p.2.2 acc else none) phi0 =
        some phi' →
    (∀ p ∈ L, ∃ cyc, cfg[p.2.1]? = some cyc ∧ ∀ i < p.1.length,
        List.lookup (p.1.getD i 0) phi' = some (cyc.getD ((p.2.2 + i) % p.1.length) 0)) ∧
      ∀ v y, List.lookup v phi0 = some y → List.lookup v phi' = some y
  | [], phi0, phi', h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun p hp => absurd hp List.not_mem_nil, fun _ _ hz => hz⟩
  | p :: L', phi0, phi', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨b, hb, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hIH1, hIH2⟩ := zip_fold_spec cfg L' b phi' hrest
    have hp : ∃ cyc, cfg[p.2.1]? = some cyc ∧ cyc.length = p.1.length ∧
        addFace cyc p.1 p.2.2 phi0 = some b := by
      split at hb
      · simp at hb
      · rename_i cyc hcyc
        split at hb
        · rename_i hlen
          exact ⟨cyc, hcyc, hlen, hb⟩
        · simp at hb
    obtain ⟨cyc, hcyc, _, hadd⟩ := hp
    obtain ⟨hA1, hA2⟩ := addFace_spec cyc p.1 p.2.2 phi0 b hadd
    refine ⟨fun q hq => ?_, fun v y hv => hIH2 v y (hA2 v y hv)⟩
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact ⟨cyc, hcyc, fun i hi => hIH2 _ _ (hA1 i hi)⟩
    · exact hIH1 q hq'

end Erdos64.Planar.HK.S3.Tree
