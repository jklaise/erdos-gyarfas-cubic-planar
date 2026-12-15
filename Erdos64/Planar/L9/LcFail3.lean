/-
Erdős Problem 64 for cubic planar graphs: LcSound, the node step for an adjacent pair (agent R3P, 2026-12-11): the
true chord is offered, none of its failure witnesses holds, and the invariant holds at the next node.
-/
module

public import Erdos64.Planar.L9.LcFail2
public import Erdos64.Planar.L9.LcFreeT2
public import Erdos64.Planar.L9.LcStepN
public import Erdos64.Planar.Top.RP27L11Bridge

/-!
# The chord step

* `fnd_umerge_ab`: an identification puts its two labels in one class.
* `chordFail_false`: no failure witness of the true chord (code 7, and the merge codes through `mergeFail_false`).
* `tinv_chordPre`: the relation slot of the pair names the true chord.
* `tinv_succ`: the invariant moves to the next node once the pair of the node is decided.
* `lmWC_fcp`: the f-positions of the faces are at most `K`.
* `stepA_adj`: property (A) of the tree induction for an adjacent pair.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem fnd_umerge_ab {s : PS} (hu : UFInv s.par m.nl) (hN : m.nl ≤ 128) {a b : ℕ} (ha : a < m.nl)
    (hb : b < m.nl) : fnd (umerge s a b) a = fnd (umerge s a b) b := by
  obtain ⟨-, hf⟩ := fnd_umerge hu hN ha hb
  rw [hf a ha, hf b hb]
  split_ifs <;> simp_all

/-- **No failure witness for the true chord.** -/
theorem chordFail_false (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) {k : ℕ} {s1 : PS}
    (h1 : TInv Rl k s1) {p : ℕ × ℕ} (hi : p.1 < m.faces.length) (hj : p.2 < m.faces.length)
    {ab : (ℕ × ℕ) × (ℕ × ℕ)} (ha0 : ab.1.1 ∈ m.faces.getD p.1 []) (ha1 : ab.1.2 ∈ m.faces.getD p.1 [])
    (hb0 : ab.2.1 ∈ m.faces.getD p.2 []) (hb1 : ab.2.2 ∈ m.faces.getD p.2 [])
    (e0 : Rl.psi ab.1.1 = Rl.psi ab.2.1) (e1 : Rl.psi ab.1.2 = Rl.psi ab.2.2)
    (hcom : ∀ w, w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df p.1)) → w ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df p.2)) →
      w = Rl.psi ab.1.1 ∨ w = Rl.psi ab.1.2)
    (code : ℕ) (d : List ℕ) : chordFail m s1 p ab code d = false := by
  have l0 := lab_lt hwb ha0
  have l1 := lab_lt hwb ha1
  have l2 := lab_lt hwb hb0
  have l3 := lab_lt hwb hb1
  unfold chordFail
  dsimp only
  by_cases c7 : code = 7
  · rw [if_pos (by simp [c7]), Bool.eq_false_iff]
    intro hX
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hX
    obtain ⟨⟨⟨⟨hd0, hd1⟩, hc⟩, hn0⟩, hn1⟩ := hX
    have hd0' : d.getD 0 0 ∈ m.faces.getD p.1 [] := List.contains_iff_mem.1 hd0
    have hd1' : d.getD 1 0 ∈ m.faces.getD p.2 [] := List.contains_iff_mem.1 hd1
    have hs3 : SInv Rl (chordPost s1 ab) := sinv_chordPost Rl h1.sinv l0 l2 l1 l3 e0 e1
    have hpsi := hs3.cls _ (lab_lt hwb hd0') _ (lab_lt hwb hd1') hc
    rcases hcom _ (psi_mem_face Rl hi hd0') (by rw [hpsi]; exact psi_mem_face Rl hj hd1') with e | e
    · exact hn0 (by rw [same_face Rl hi hd0' ha0 e])
    · exact hn1 (by rw [same_face Rl hi hd0' ha1 e])
  rw [if_neg (by simp [c7])]
  by_cases c1 : d.getD 0 0 = 1
  · rw [if_pos (by rw [c1]; rfl)]
    exact mergeFail_false Rl hwf hwb h1 l0 l2 e0 code _
  rw [if_neg (by simpa using c1)]
  by_cases c2 : d.getD 0 0 = 2
  · rw [if_pos (by rw [c2]; rfl)]
    exact mergeFail_false Rl hwf hwb (tinv_umerge hwb h1 l0 l2 e0) l1 l3 e1 code _
  rw [if_neg (by simpa using c2)]

/-- **The relation slot of the pair names the true chord.** -/
theorem tinv_chordPre (Rl : LmReal H m) (hwx : lmWX m = true) {k : ℕ} {s : PS} (h : TInv Rl k s)
    {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length) (hij : i ≠ j)
    (hadj : H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))) {ab : (ℕ × ℕ) × (ℕ × ℕ)}
    (ha0 : ab.1.1 < m.nl) (ha1 : ab.1.2 < m.nl)
    (hslot : ∀ r ∈ m.faces.getD i [], Rl.psi r ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) →
      fnd s r = fnd s ab.1.1 ∨ fnd s r = fnd s ab.1.2) :
    TInv Rl k (chordPre m s (i, j) ab) := by
  have hnf : m.faces.length ≤ 16 := (lmWX_parts hwx).1
  have hnl := h.sinv.nl
  have hv : (ab.1.1 + 1) + 128 * (ab.1.2 + 1) < 2 ^ 14 := by
    have h16 : (2 : ℕ) ^ 14 = 16384 := by norm_num
    rw [h16]
    omega
  refine ⟨sinv_chordPre Rl h.sinv _ _, chInv_chordPre Rl h.chinv ab hi hj hij hadj, h.relN, ?_, h.dec⟩
  intro i' j' hi' hj' hne
  dsimp only [chordPre] at hne ⊢
  by_cases hs : i' * 16 + j' = i * 16 + j
  · rw [hs, pg_ps_self _ _ hv]
    have hi'' : i' = i := by omega
    have hj'' : j' = j := by omega
    rw [hi'', hj'']
    have hm0 : ((ab.1.1 + 1) + 128 * (ab.1.2 + 1)) % 128 - 1 = ab.1.1 := by omega
    have hm1 : ((ab.1.1 + 1) + 128 * (ab.1.2 + 1)) / 128 - 1 = ab.1.2 := by omega
    rw [hm0, hm1]
    exact ⟨ha0, ha1, hslot⟩
  · rw [pg_ps_ne _ hv hs] at hne ⊢
    exact h.relE i' j' hi' hj' hne

/-- **The invariant moves to the next node** once the pair of the node is decided. -/
theorem tinv_succ {Rl : LmReal H m} {k : ℕ} {s : PS} (h : TInv Rl k s) (hk : k < m.order.length)
    (hq : ∀ x ∈ m.faces.getD (m.order[k]).1 [], ∀ y ∈ m.faces.getD (m.order[k]).2 [], Rl.psi x = Rl.psi y →
      fnd s x = fnd s y) :
    TInv Rl (k + 1) s := by
  refine ⟨h.sinv, h.chinv, h.relN, h.relE, ?_⟩
  intro i j hij hj hd x hx y hy hxy
  by_cases hq' : (i, j) = m.order[k]
  · rw [← hq'] at hq
    exact hq x hx y hy hxy
  · exact h.dec i j hij hj (not_mem_drop_succ hk hd hq') x hx y hy hxy

theorem lmWC_fcp (hwc : lmWC m = true) : ∀ k, k < m.faces.length → m.fcp.getD k 0 ≤ m.K := by
  intro k _
  unfold lmWC at hwc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwc
  rcases Nat.lt_or_ge k m.fcp.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact hwc.2 _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]
    exact Nat.zero_le _

set_option maxHeartbeats 1000000 in
/-- **Property (A) for an adjacent pair**: the true chord. -/
theorem stepA_adj (Rl : LmReal H m) (hwf : lmWF m = true) (hwx : lmWX m = true) (hwb : lmWB m = true)
    (hwc : lmWC m = true) {pre : Prep} (hp : lmPrep m = some pre) {k : ℕ} {s : PS} (h : TInv Rl k s)
    (hk : k < m.order.length) (hpij : (m.order[k]).1 < (m.order[k]).2) (hpj : (m.order[k]).2 < m.faces.length)
    (hadj : H.FaceAdj (H.ρ.face (Rl.Df (m.order[k]).1)) (H.ρ.face (Rl.Df (m.order[k]).2))) :
    ∃ o ∈ optsOf m pre s k, (∀ code d, chkOneLC m pre k s o (LC.fm code d) = false) ∧
      TInv Rl (k + 1) (nextPS m s k o) ∧
      ∀ ab, o = some ab → ab.1.1 < m.nl ∧ ab.2.1 < m.nl ∧ ab.1.2 < m.nl ∧ ab.2.2 < m.nl ∧
        Rl.psi ab.1.1 = Rl.psi ab.2.1 ∧ Rl.psi ab.1.2 = Rl.psi ab.2.2 := by
  obtain ⟨hst, hcomAll, hfree⟩ := prep_facts Rl hwx hwb hp
  have hcom := hcomAll _ (List.getElem_mem hk)
  have hq := order_getD hk
  generalize hpk : m.order[k] = p at hpij hpj hadj hcom hq
  obtain ⟨i, j⟩ := p
  dsimp only at hpij hpj hadj hcom
  have hi : i < m.faces.length := by omega
  have hij : i ≠ j := by omega
  have hnN : m.nl ≤ 128 := by have := h.sinv.nl; omega
  obtain ⟨kk, mm, hk', hm', e1, e2, hcv⟩ := true_chord Rl hi hpj hij hadj
  have hk1 : (kk + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
  have hm1 : (mm + 1) % (m.faces.getD j []).length < (m.faces.getD j []).length := Nat.mod_lt _ (by omega)
  have ma0 := getD_mem_of_lt hk'
  have ma1 := getD_mem_of_lt hk1
  have mb0 := getD_mem_of_lt hm1
  have mb1 := getD_mem_of_lt hm'
  have hmem := true_chord_mem Rl hwf hwb hst hfree hi hpj hij hcom hk' hm' e1 e2
  -- L11 does not block the chord
  have hch : ∀ cd ∈ s.ch, ∃ i' j', i' < m.faces.length ∧ j' < m.faces.length ∧ m.fcp.getD i' 0 ≠ 0 ∧
      m.fcp.getD j' 0 ≠ 0 ∧ cd = (m.fcp.getD i' 0, m.fcp.getD j' 0) ∧
      H.FaceAdj (H.ρ.face (Rl.Df i')) (H.ρ.face (Rl.Df j')) := by
    intro cd hcd
    obtain ⟨i', j', hi', hj', -, f1, f2, n1, n2, hadj'⟩ := h.chinv cd hcd
    exact ⟨i', j', hi', hj', by rw [f1]; exact n1, by rw [f2]; exact n2, by rw [f1, f2], hadj'⟩
  have hl11 : l11P m s i j = false := RP27.l11P_false Rl hwf (lmWC_fcp hwc) s hch hi hpj hadj
  refine ⟨some (((m.faces.getD i []).getD kk 0, (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0),
      ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0, (m.faces.getD j []).getD mm 0)),
    ?_, ?_, ?_, ?_⟩
  · -- the option is offered
    unfold optsOf
    dsimp only
    rw [hq]
    dsimp only
    refine List.mem_append_right _ ?_
    rw [if_neg (by rw [hl11]; simp)]
    exact List.mem_map.2 ⟨_, hmem, rfl⟩
  · -- no failure witness
    intro code d
    show chordFail m (chordPre m s (m.order.getD k (0, 0)) _) (m.order.getD k (0, 0)) _ code d = false
    rw [hq]
    have hslot : ∀ r ∈ m.faces.getD i [], Rl.psi r ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) →
        fnd s r = fnd s ((m.faces.getD i []).getD kk 0) ∨
          fnd s r = fnd s ((m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0) := by
      intro r hr hrj
      rcases hcv _ (psi_mem_face Rl hi hr) hrj with e | e
      · exact Or.inl (by rw [same_face Rl hi hr ma0 e])
      · exact Or.inr (by rw [same_face Rl hi hr ma1 e])
    exact chordFail_false (p := (i, j)) (ab := (((m.faces.getD i []).getD kk 0, (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0), ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0, (m.faces.getD j []).getD mm 0))) Rl hwf hwb
      (tinv_chordPre (ab := (((m.faces.getD i []).getD kk 0, (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0), ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0, (m.faces.getD j []).getD mm 0))) Rl hwx h hi hpj hij hadj (lab_lt hwb ma0) (lab_lt hwb ma1) hslot)
      hi hpj ma0 ma1 mb0 mb1 e1 e2 hcv code d
  · -- the invariant at the next node
    show TInv Rl (k + 1) (chordPost (chordPre m s (m.order.getD k (0, 0)) _) _)
    rw [hq]
    have hslot : ∀ r ∈ m.faces.getD i [], Rl.psi r ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) →
        fnd s r = fnd s ((m.faces.getD i []).getD kk 0) ∨
          fnd s r = fnd s ((m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0) := by
      intro r hr hrj
      rcases hcv _ (psi_mem_face Rl hi hr) hrj with e | e
      · exact Or.inl (by rw [same_face Rl hi hr ma0 e])
      · exact Or.inr (by rw [same_face Rl hi hr ma1 e])
    have h1 := tinv_chordPre (ab := (((m.faces.getD i []).getD kk 0, (m.faces.getD i []).getD ((kk + 1) % (m.faces.getD i []).length) 0), ((m.faces.getD j []).getD ((mm + 1) % (m.faces.getD j []).length) 0, (m.faces.getD j []).getD mm 0))) Rl hwx h hi hpj hij hadj (lab_lt hwb ma0) (lab_lt hwb ma1) hslot
    have h2 := tinv_umerge hwb h1 (lab_lt hwb ma0) (lab_lt hwb mb0) e1
    have h3 := tinv_umerge hwb h2 (lab_lt hwb ma1) (lab_lt hwb mb1) e2
    refine tinv_succ h3 hk ?_
    rw [hpk]
    intro x hx y hy hxy
    dsimp only at hx hy
    have hs1 := h1.sinv
    have hs2 := h2.sinv
    have m0 := fnd_umerge_ab hs1.uf hnN (lab_lt hwb ma0) (lab_lt hwb mb0)
    have m1 := fnd_umerge_ab hs2.uf hnN (lab_lt hwb ma1) (lab_lt hwb mb1)
    rcases hcv _ (psi_mem_face Rl hi hx) (by rw [hxy]; exact psi_mem_face Rl hpj hy) with e | e
    · have ex := same_face Rl hi hx ma0 e
      have ey := same_face Rl hpj hy mb0 (by rw [← hxy, e, e1])
      rw [ex, ey]
      exact fnd_umerge_eq hs2.uf hnN (lab_lt hwb ma1) (lab_lt hwb mb1) (lab_lt hwb ma0) (lab_lt hwb mb0) m0
    · have ex := same_face Rl hi hx ma1 e
      have ey := same_face Rl hpj hy mb1 (by rw [← hxy, e, e2])
      rw [ex, ey]
      exact m1
  · -- the chord merges are true
    intro ab hab
    rw [Option.some.injEq] at hab
    rw [← hab]
    exact ⟨lab_lt hwb ma0, lab_lt hwb mb0, lab_lt hwb ma1, lab_lt hwb mb1, e1, e2⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.chordFail_false
#print axioms Erdos64.Planar.L9.stepA_adj
