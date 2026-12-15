/-
Erdős Problem 64 for cubic planar graphs: LcSound, the node invariant at the root, part 3 (agent R3P, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.LcBaseT2

/-!
# The root invariant, part 3

* `base_common`: for a related pair `(i, j)` of the base with common classes `c0`, `c1`, the two classes have different
  images, and every label of face `i` (or `j`) on the other face is in class `c0` with the image of `c0`, or in `c1`.
* `tinv_root`: `TInv Rl 0 (toPS pre.st)`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem mem_classesOf {Rl : LmReal H m} {st : LS} (h : LSInv Rl st) (hwb : lmWB m = true) {i c : ℕ} (hc : c ∈ classesOf m st i) :
    ∃ x ∈ m.faces.getD i [], st.rep.getD x 0 = c ∧ c < m.nl ∧ st.rep.getD c 0 = c ∧ Rl.psi c = Rl.psi x := by
  unfold classesOf at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  have hx' : x ∈ m.faces.getD i [] := hx
  have hxl := lab_lt hwb hx'
  have hgr : gR st x = st.rep.getD x 0 := gR_eq (by rw [h.len]; exact hxl)
  rw [hgr]
  exact ⟨x, hx', rfl, h.rep_lt x hxl, h.rep_idem x hxl, h.cls x hxl⟩

theorem mem_prsOf_of {i j : ℕ} (hij : i < j) (hj : j < m.faces.length) : (i, j) ∈ prsOf m := by
  unfold prsOf
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl⟩

/-- **The common classes of a related base pair.** -/
theorem base_common (Rl : LmReal H m) (hwb : lmWB m = true) {st : LS} (h : LSInv Rl st) {i j c0 c1 : ℕ}
    (hi : i < m.faces.length) (hj : j < m.faces.length) (hij : i ≠ j) (hc : commonC m st i j = [c0, c1])
    (hk : consecC (classesOf m st i) c0 c1 = true) :
    Rl.psi c0 ≠ Rl.psi c1 ∧
      (∀ x ∈ m.faces.getD i [], Rl.psi x ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) →
        (st.rep.getD x 0 = c0 ∧ Rl.psi x = Rl.psi c0) ∨ (st.rep.getD x 0 = c1 ∧ Rl.psi x = Rl.psi c1)) ∧
      (∀ y ∈ m.faces.getD j [], Rl.psi y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) →
        (st.rep.getD y 0 = c0 ∧ Rl.psi y = Rl.psi c0) ∨ (st.rep.getD y 0 = c1 ∧ Rl.psi y = Rl.psi c1)) := by
  obtain ⟨hne, hc0i, hc0j, hc1i, hc1j⟩ := commonC_two hc
  obtain ⟨x0, hx0, hrx0, -, -, hp0⟩ := mem_classesOf h hwb hc0i
  obtain ⟨y0, hy0, hry0, -, -, hq0⟩ := mem_classesOf h hwb hc0j
  obtain ⟨x1, hx1, hrx1, -, -, hp1⟩ := mem_classesOf h hwb hc1i
  obtain ⟨y1, hy1, hry1, -, -, hq1⟩ := mem_classesOf h hwb hc1j
  -- the two classes have different images (they are consecutive on face `i`)
  have hpne : Rl.psi c0 ≠ Rl.psi c1 := by
    obtain ⟨k, hk', hkc⟩ := consecC_spec hk
    have hlen : (classesOf m st i).length = (m.faces.getD i []).length := by simp [classesOf, faceAt]
    rw [hlen] at hk' hkc
    have hk2 : (k + 1) % (m.faces.getD i []).length < (m.faces.getD i []).length := Nat.mod_lt _ (by omega)
    have hget : ∀ t < (m.faces.getD i []).length, (classesOf m st i).getD t 0 =
        st.rep.getD ((m.faces.getD i []).getD t 0) 0 := by
      intro t ht
      unfold classesOf faceAt
      rw [getD_map_lt ht]
      exact gR_eq (by rw [h.len]; exact lab_lt hwb (getD_mem_of_lt ht))
    have ha : (m.faces.getD i []).getD k 0 ∈ m.faces.getD i [] := getD_mem_of_lt hk'
    have hb : (m.faces.getD i []).getD ((k + 1) % (m.faces.getD i []).length) 0 ∈ m.faces.getD i [] :=
      getD_mem_of_lt hk2
    intro he
    rcases hkc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [hget k hk'] at e1
      rw [hget _ hk2] at e2
      have p1 : Rl.psi ((m.faces.getD i []).getD k 0) = Rl.psi c0 := by
        rw [← e1, h.cls _ (lab_lt hwb ha)]
      have p2 : Rl.psi ((m.faces.getD i []).getD ((k + 1) % (m.faces.getD i []).length) 0) = Rl.psi c1 := by
        rw [← e2, h.cls _ (lab_lt hwb hb)]
      have := same_face Rl hi ha hb (by rw [p1, p2, he])
      rw [this, e2] at e1
      exact hne e1.symm
    · rw [hget k hk'] at e1
      rw [hget _ hk2] at e2
      have p1 : Rl.psi ((m.faces.getD i []).getD k 0) = Rl.psi c1 := by
        rw [← e1, h.cls _ (lab_lt hwb ha)]
      have p2 : Rl.psi ((m.faces.getD i []).getD ((k + 1) % (m.faces.getD i []).length) 0) = Rl.psi c0 := by
        rw [← e2, h.cls _ (lab_lt hwb hb)]
      have := same_face Rl hi ha hb (by rw [p1, p2, he])
      rw [this, e2] at e1
      exact hne e1
  have u1 : Rl.psi c0 ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) := by rw [hp0]; exact psi_mem_face Rl hi hx0
  have u2 : Rl.psi c0 ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) := by rw [hq0]; exact psi_mem_face Rl hj hy0
  have v1 : Rl.psi c1 ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) := by rw [hp1]; exact psi_mem_face Rl hi hx1
  have v2 : Rl.psi c1 ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) := by rw [hq1]; exact psi_mem_face Rl hj hy1
  refine ⟨hpne, ?_, ?_⟩
  · intro x hx hxj
    rcases common_two Rl hi hj hij u1 u2 v1 v2 hpne (psi_mem_face Rl hi hx) hxj with e | e
    · left
      have := same_face Rl hi hx hx0 (e.trans hp0)
      exact ⟨by rw [this, hrx0], e⟩
    · right
      have := same_face Rl hi hx hx1 (e.trans hp1)
      exact ⟨by rw [this, hrx1], e⟩
  · intro y hy hyi
    rcases common_two Rl hj hi (Ne.symm hij) u2 u1 v2 v1 hpne (psi_mem_face Rl hj hy) hyi with e | e
    · left
      have := same_face Rl hj hy hy0 (e.trans hq0)
      exact ⟨by rw [this, hry0], e⟩
    · right
      have := same_face Rl hj hy hy1 (e.trans hq1)
      exact ⟨by rw [this, hry1], e⟩

/-- **The node invariant at the root.** -/
theorem tinv_root (Rl : LmReal H m) (hwx : lmWX m = true) (hwb : lmWB m = true) {pre : Prep}
    (hp : lmPrep m = some pre) : TInv Rl 0 (toPS pre.st) := by
  obtain ⟨st0, unc, hst0, hfold, hunc, -⟩ := prep_spec hp
  have hnf : m.faces.length ≤ 16 := (lmWX_parts hwx).1
  have h0 : LSInv Rl st0 :=
    mergeAll_inv Rl hwb m.forced (initLS m) st0 (fun p hp => hp) (initLS_inv Rl hwx) hst0
  have hrel0 : st0.rel = [] := mergeAll_rel m.forced (initLS m) st0 hst0
  have hsame := foldl_st_same (stepF m) ?_ (prsOf m) (some (st0, [])) pre.st unc hfold
  · obtain ⟨st, u, hacc, e1, e2, e3⟩ := hsame
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    have h1 : LSInv Rl pre.st := h0.of_eq e1 e2 e3
    obtain ⟨R1, -, R3, -, -⟩ := fold_cls (m := m) st0 (prsOf m) st0 [] pre.st unc (fun q hq => hq) rfl
      (by rw [hrel0]; simp) (by simp) hfold
    -- class bounds of the related entries
    have hcls : ∀ r ∈ pre.st.rel, ∀ c0 c1, r.2 = some (c0, c1) → commonC m st0 r.1.1 r.1.2 = [c0, c1] →
        c0 < m.nl ∧ c1 < m.nl ∧ st0.rep.getD c0 0 = c0 ∧ st0.rep.getD c1 0 = c1 := by
      intro r hr c0 c1 _ hcc
      obtain ⟨-, hc0i, -, hc1i, -⟩ := commonC_two hcc
      obtain ⟨-, -, -, l0, i0, -⟩ := mem_classesOf h0 hwb hc0i
      obtain ⟨-, -, -, l1, i1, -⟩ := mem_classesOf h0 hwb hc1i
      exact ⟨l0, l1, i0, i1⟩
    have hfnd : ∀ x < m.nl, fnd (toPS pre.st) x = st0.rep.getD x 0 := by
      intro x hx
      rw [h1.fnd_eq hx, e1]
    refine ⟨toPS_sinv h1, chInv_toPS Rl pre.st, ?_, ?_, ?_⟩
    · -- no-chord bits
      intro i j hi hj hbit
      rw [toPS_relN] at hbit
      rcases relN_fold pre.st.rel 0 _ hbit with h0b | ⟨r, hr, hr2, hrs⟩
      · simp at h0b
      · obtain ⟨hrp, hst⟩ := R1 r hr
        have hb := mem_prsOf hrp
        rcases hst with ⟨-, hcna⟩ | ⟨c0, c1, hrs2, -⟩
        · have hr1 : r.1 = (i, j) := by
            apply Prod.ext <;> simp <;> omega
          rw [hr1] at hcna
          exact Rl.hcna i j hcna
        · rw [hr2] at hrs2
          cases hrs2
    · -- edge slots
      intro i j hi hj hne
      rw [toPS_relE] at hne ⊢
      have hbd : ∀ r ∈ pre.st.rel, ∀ e, r.2 = some e → (e.1 + 1) + 128 * (e.2 + 1) < 2 ^ 14 := by
        intro r hr e he
        obtain ⟨-, hst⟩ := R1 r hr
        rcases hst with ⟨hn, -⟩ | ⟨c0, c1, hrs2, hcc, -⟩
        · rw [hn] at he
          cases he
        · rw [hrs2] at he
          cases he
          obtain ⟨l0, l1, -, -⟩ := hcls r hr c0 c1 hrs2 hcc
          have := h0.nl
          have h16 : (2 : ℕ) ^ 14 = 16384 := by norm_num
          rw [h16]
          simp only
          omega
      rcases relE_fold pre.st.rel hbd 0 (i * 16 + j) with h0e | ⟨r, hr, e, he, hrs, hv⟩
      · exfalso
        apply hne
        rw [h0e]
        simp [pg]
      · obtain ⟨hrp, hst⟩ := R1 r hr
        have hb := mem_prsOf hrp
        rcases hst with ⟨hn, -⟩ | ⟨c0, c1, hrs2, hcc, hk1, -⟩
        · rw [hn] at he
          cases he
        · rw [hrs2] at he
          cases he
          have hr1 : r.1 = (i, j) := by
            apply Prod.ext <;> simp <;> omega
          rw [hr1] at hcc hk1
          obtain ⟨l0, l1, i0, i1⟩ := hcls r hr c0 c1 hrs2 (hr1 ▸ hcc)
          have hnl := h0.nl
          have hm0 : ((c0, c1).1 + 1 + 128 * ((c0, c1).2 + 1)) % 128 - 1 = c0 := by simp only; omega
          have hm1 : ((c0, c1).1 + 1 + 128 * ((c0, c1).2 + 1)) / 128 - 1 = c1 := by simp only; omega
          rw [hv, hm0, hm1]
          refine ⟨l0, l1, ?_⟩
          intro x hx hxj
          obtain ⟨-, hxi, -⟩ := base_common Rl hwb h0 hi hj (by omega) hcc hk1
          rcases hxi x hx hxj with ⟨hr0, -⟩ | ⟨hr0, -⟩
          · left
            rw [hfnd x (lab_lt hwb hx), hfnd c0 l0, hr0, i0]
          · right
            rw [hfnd x (lab_lt hwb hx), hfnd c1 l1, hr0, i1]
    · -- decided pairs at the root
      intro i j hij hj hd x hx y hy hxy
      rw [List.drop_zero] at hd
      have hi : i < m.faces.length := by omega
      rcases R3 (i, j) (mem_prsOf_of hij hj) with ⟨r, hr, hr1⟩ | hu
      · obtain ⟨-, hst⟩ := R1 r hr
        rcases hst with ⟨-, hcna⟩ | ⟨c0, c1, -, hcc, hk1, -⟩
        · rw [hr1] at hcna
          exact absurd (adj_of_common Rl hi hj (by omega) hx hy hxy) (Rl.hcna i j hcna)
        · rw [hr1] at hcc hk1
          obtain ⟨hpne, hxi, hyj⟩ := base_common Rl hwb h0 hi hj (by omega) hcc hk1
          have hxj : Rl.psi x ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df j)) := hxy ▸ psi_mem_face Rl hj hy
          have hyi : Rl.psi y ∈ H.ρ.faceVerts (H.ρ.face (Rl.Df i)) := hxy.symm ▸ psi_mem_face Rl hi hx
          rw [hfnd x (lab_lt hwb hx), hfnd y (lab_lt hwb hy)]
          rcases hxi x hx hxj with ⟨rx, px⟩ | ⟨rx, px⟩ <;> rcases hyj y hy hyi with ⟨ry, py⟩ | ⟨ry, py⟩
          · rw [rx, ry]
          · exact absurd (px.symm.trans (hxy.trans py)) hpne
          · exact absurd (py.symm.trans (hxy.symm.trans px)) hpne
          · rw [rx, ry]
      · exact absurd (hunc _ hu) hd
  · intro acc q
    rcases acc with _ | ⟨st, u⟩
    · exact Or.inl rfl
    · rcases hs : stepF m (some (st, u)) q with _ | ⟨st', u'⟩
      · exact Or.inl rfl
      · rcases stepF_cases hs with ⟨_, _, _, _, _, hst, -⟩ | ⟨_, _, hst, -⟩ | ⟨_, hst, -⟩
        all_goals (right; exact ⟨st, u, st', u', rfl, rfl, by rw [hst], by rw [hst], by rw [hst]⟩)

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.base_common
#print axioms Erdos64.Planar.L9.tinv_root
