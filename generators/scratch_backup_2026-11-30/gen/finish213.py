import sys
sys.path.insert(0, '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/gen')
import gen213 as g
import build213 as b

HELPERS = r'''
theorem x_ne (hP : Pent H d₀) {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
    H.ρ.fvert d₀ i ≠ H.ρ.fvert d₀ j :=
  fun e => hij (fvert_inj hP hi hj e)

theorem fvert_mod (hP : Pent H d₀) (m : ℕ) : H.ρ.fvert d₀ m = H.ρ.fvert d₀ (m % 5) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 5 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have e : H.ρ.fvert d₀ m = H.ρ.fvert d₀ (m - 5) := by
        have h5 := fvert_add_five hP (m - 5)
        rwa [show m - 5 + 5 = m by omega] at h5
      rw [e, ih (m - 5) (by omega)]
      congr 1
      omega

theorem fvert_mod_eq (hP : Pent H d₀) {m i : ℕ} (h : m % 5 = i) :
    H.ρ.fvert d₀ m = H.ρ.fvert d₀ i := by
  rw [fvert_mod hP m, h]

/-- `y j` is not a vertex of `f` (all indices below `5`). -/
theorem y_ne_x_all (hP : Pent H d₀) {j i : ℕ} (hj : j < 5) (hi : i < 5) :
    yv H d₀ j ≠ H.ρ.fvert d₀ i := by
  obtain ⟨k, hk, hmod⟩ : ∃ k, k < 5 ∧ (j + k) % 5 = i := ⟨(i + 5 - j) % 5, by omega, by omega⟩
  rw [← fvert_mod_eq hP hmod]
  interval_cases k
  · exact y_ne_self_gen j
  · exact y_ne_next_gen j
  · exact y_ne_two_gen hP j
  · exact y_ne_three_gen hP j
  · exact y_ne_prev_gen hP j

theorem adjY0A0 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := by
  have h := (H.ρ.adj_fvert_succ (ed H d₀ 0) 2)
  rw [show H.ρ.fvert (ed H d₀ 0) (2 + 1) = P0 H d₀ 3 from rfl] at h
  rw [show H.ρ.fvert (ed H d₀ 0) 2 = yv H d₀ 0 from fvert_ed_two 0] at h
  exact h

'''

def facts(atoms):
    return g.nodup_simp(atoms)

def lst(atoms):
    return g.nodup_expr(atoms)

L1 = ['y3','y0','a0','b0','y1','x1','x2','x3']
L2 = ['y3','a0','b0','y1','x1','x0','x4','x3']
L3 = ['y3','b0','a0','y0','x0','x1','x2','x3']
L4 = ['x0','y0','a0','a2','y2','x2','x3','x4']
L5 = ['x0','y0','a0','b0','a2','y2','x2','x1']
L6 = ['x1','x2','y2','a2','y0','a0','b0','y1']

CASEB = f'''      rcases hb2c with hb' | hb' | hb'
      · -- leaf 6: `b2 = y 0`
        have N_y0_a2 : yv H d₀ 0 ≠ P2 H d₀ 3 := by
          rw [← hb']
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have N_a0_a2 : P0 H d₀ 3 ≠ P2 H d₀ 3 := by
          rw [hPP3]
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have N_b0_a2 : P0 H d₀ 4 ≠ P2 H d₀ 3 := by
          intro e
          exact three_contra hP h0 h2 (u := yv H d₀ 0) (v := P0 H d₀ 3) (w := P0 H d₀ 4)
            (by rw [← P0_2]; exact mem_P0 h0 (by norm_num))
            (by rw [← hb']; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [hPP3]; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [e]; exact mem_P2 h2 (by norm_num))
            N_y0_a0 N_y0_b0 N_a0_b0
        have hnd6 : {lst(L6)}.Nodup := by
          simp [List.nodup_cons, {facts(L6)}]
        have e1 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := adj_12
        have e2 : G.Adj (H.ρ.fvert d₀ 2) (yv H d₀ 2) := adj_spoke 2
        have e3 : G.Adj (yv H d₀ 2) (P2 H d₀ 3) := by
          have h := (adjP2_23 (H := H) (d₀ := d₀))
          rw [P2_2] at h
          exact h
        have e4 : G.Adj (P2 H d₀ 3) (yv H d₀ 0) := by
          have h := (adjP2_34 (H := H) (d₀ := d₀))
          rw [hb'] at h
          exact h
        have e5 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
        have e6 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
        have e7 : G.Adj (P0 H d₀ 4) (yv H d₀ 1) := by
          have h := (adjP0_45 (H := H) (d₀ := d₀))
          rw [P0_5 h0] at h
          exact h
        have e8 : G.Adj (yv H d₀ 1) (H.ρ.fvert d₀ 1) := (adj_spoke 1).symm
        exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd6
      · -- `b2 = a0` would give `b2 = y 3 = a0 `, contradicting positions `4 ≠ 5`
        exact absurd (P2_inj h2 (by norm_num) (by norm_num) (hb'.trans hPP3)) (by norm_num)
      · -- leaf 5: `b2 = b0`
        have N_y0_a2 : yv H d₀ 0 ≠ P2 H d₀ 3 := by
          intro e
          exact three_contra hP h0 h2 (u := yv H d₀ 0) (v := P0 H d₀ 3) (w := P0 H d₀ 4)
            (by rw [← P0_2]; exact mem_P0 h0 (by norm_num))
            (by rw [e]; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [hPP3]; exact mem_P2 h2 (by norm_num))
            (mem_P0 h0 (by norm_num))
            (by rw [← hb']; exact mem_P2 h2 (by norm_num))
            N_y0_a0 N_y0_b0 N_a0_b0
        have N_a0_a2 : P0 H d₀ 3 ≠ P2 H d₀ 3 := by
          rw [hPP3]
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have N_b0_a2 : P0 H d₀ 4 ≠ P2 H d₀ 3 := by
          rw [← hb']
          exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
        have hnd5 : {lst(L5)}.Nodup := by
          simp [List.nodup_cons, {facts(L5)}]
        have g1 : G.Adj (H.ρ.fvert d₀ 0) (yv H d₀ 0) := adj_spoke 0
        have g2 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
        have g3 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
        have g4 : G.Adj (P0 H d₀ 4) (P2 H d₀ 3) := by
          have h := (adjP2_34 (H := H) (d₀ := d₀))
          rw [hb'] at h
          exact h.symm
        have g5 : G.Adj (P2 H d₀ 3) (yv H d₀ 2) := by
          have h := (adjP2_23 (H := H) (d₀ := d₀))
          rw [P2_2] at h
          exact h.symm
        have g6 : G.Adj (yv H d₀ 2) (H.ρ.fvert d₀ 2) := (adj_spoke 2).symm
        have g7 : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 1) := adj_12.symm
        have g8 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 0) := adj_01.symm
        exact noU7_eight H g1 g2 g3 g4 g5 g6 g7 g8 hnd5'''

CASEA = f'''      have hyb : P0 H d₀ 4 = P2 H d₀ 5 := hA.symm.trans (P2_5 h2).symm
      have adj_y3_x3 : G.Adj (yv H d₀ 3) (H.ρ.fvert d₀ 3) := (adj_spoke 3).symm
      have adj_y3_a0 : G.Adj (yv H d₀ 3) (P0 H d₀ 3) := by
        have h := (adjP0_34 (H := H) (d₀ := d₀))
        rw [← hA] at h
        exact h.symm
      have adj_y3_y1 : G.Adj (yv H d₀ 3) (yv H d₀ 1) := by
        have h := (adjP0_45 (H := H) (d₀ := d₀))
        rw [P0_5 h0, ← hA] at h
        exact h
      have adj_y3_b2 : G.Adj (yv H d₀ 3) (P2 H d₀ 4) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [P2_5 h2] at h
        exact h.symm
      have hb2a : P2 H d₀ 4 = P0 H d₀ 3 := by
        rcases adj_three H.cubic adj_y3_x3 adj_y3_a0 adj_y3_y1 N_x3_a0 N_x3_y1
          (Ne.symm N_y1_a0) adj_y3_b2 with e | e | e
        · exact (P2_ne_x hP h2 (p := 4) (i := 3) (by norm_num) (by norm_num) (by norm_num) e).elim
        · exact e
        · exact (P2_ne_yv1 hP h2 (p := 4) (by norm_num) e).elim
      have N_a0_a2 : P0 H d₀ 3 ≠ P2 H d₀ 3 := by
        rw [← hb2a]
        exact ne_P2 h2 (by norm_num) (by norm_num) (by norm_num)
      have N_y0_a2 : yv H d₀ 0 ≠ P2 H d₀ 3 := by
        intro e
        exact three_contra hP h0 h2 (u := yv H d₀ 0) (v := P0 H d₀ 3) (w := P0 H d₀ 4)
          (by rw [← P0_2]; exact mem_P0 h0 (by norm_num))
          (by rw [e]; exact mem_P2 h2 (by norm_num))
          (mem_P0 h0 (by norm_num))
          (by rw [← hb2a]; exact mem_P2 h2 (by norm_num))
          (mem_P0 h0 (by norm_num))
          (by rw [hyb]; exact mem_P2 h2 (by norm_num))
          N_y0_a0 N_y0_b0 N_a0_b0
      have k2 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
      have k3 : G.Adj (P0 H d₀ 3) (P2 H d₀ 3) := by
        have h := (adjP2_34 (H := H) (d₀ := d₀))
        rw [hb2a] at h
        exact h.symm
      have k4 : G.Adj (P2 H d₀ 3) (yv H d₀ 2) := by
        have h := (adjP2_23 (H := H) (d₀ := d₀))
        rw [P2_2] at h
        exact h.symm
      have hnd4 : {lst(L4)}.Nodup := by
        simp [List.nodup_cons, {facts(L4)}]
      exact noU7_eight H (adj_spoke 0) k2 k3 k4 (adj_spoke 2).symm adj_23 adj_34 (adj_40 hP)
        hnd4'''

CASED1 = f'''    · -- leaf 1: `b2 = y 0`
      have e1 : G.Adj (yv H d₀ 3) (yv H d₀ 0) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [hb, P2_5 h2] at h
        exact h.symm
      have e2 : G.Adj (yv H d₀ 0) (P0 H d₀ 3) := adjY0A0
      have e3 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
      have e4 : G.Adj (P0 H d₀ 4) (yv H d₀ 1) := by
        have h := (adjP0_45 (H := H) (d₀ := d₀))
        rw [P0_5 h0] at h
        exact h
      have e5 : G.Adj (yv H d₀ 1) (H.ρ.fvert d₀ 1) := (adj_spoke 1).symm
      have e6 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := adj_12
      have e7 : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 3) := adj_23
      have e8 : G.Adj (H.ρ.fvert d₀ 3) (yv H d₀ 3) := adj_spoke 3
      have hnd1 : {lst(L1)}.Nodup := by
        simp [List.nodup_cons, {facts(L1)}]
      exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd1'''

CASED2 = f'''    · -- leaf 2: `b2 = a0`
      have e1 : G.Adj (yv H d₀ 3) (P0 H d₀ 3) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [hb, P2_5 h2] at h
        exact h.symm
      have e2 : G.Adj (P0 H d₀ 3) (P0 H d₀ 4) := adjP0_34
      have e3 : G.Adj (P0 H d₀ 4) (yv H d₀ 1) := by
        have h := (adjP0_45 (H := H) (d₀ := d₀))
        rw [P0_5 h0] at h
        exact h
      have e4 : G.Adj (yv H d₀ 1) (H.ρ.fvert d₀ 1) := (adj_spoke 1).symm
      have e5 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 0) := adj_01.symm
      have e6 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 4) := (adj_40 hP).symm
      have e7 : G.Adj (H.ρ.fvert d₀ 4) (H.ρ.fvert d₀ 3) := adj_34.symm
      have e8 : G.Adj (H.ρ.fvert d₀ 3) (yv H d₀ 3) := adj_spoke 3
      have hnd2 : {lst(L2)}.Nodup := by
        simp [List.nodup_cons, {facts(L2)}]
      exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd2'''

CASED3 = f'''    · -- leaf 3: `b2 = b0`
      have e1 : G.Adj (yv H d₀ 3) (P0 H d₀ 4) := by
        have h := (adjP2_45 (H := H) (d₀ := d₀))
        rw [hb, P2_5 h2] at h
        exact h.symm
      have e2 : G.Adj (P0 H d₀ 4) (P0 H d₀ 3) := adjP0_34.symm
      have e3 : G.Adj (P0 H d₀ 3) (yv H d₀ 0) := adjY0A0.symm
      have e4 : G.Adj (yv H d₀ 0) (H.ρ.fvert d₀ 0) := (adj_spoke 0).symm
      have e5 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 1) := adj_01
      have e6 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := adj_12
      have e7 : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 3) := adj_23
      have e8 : G.Adj (H.ρ.fvert d₀ 3) (yv H d₀ 3) := adj_spoke 3
      have hnd3 : {lst(L3)}.Nodup := by
        simp [List.nodup_cons, {facts(L3)}]
      exact noU7_eight H e1 e2 e3 e4 e5 e6 e7 e8 hnd3'''

def main():
    text = b.HEADER + b.MAIN.replace('@@GENERAL@@', g.general_block())
    text = text.replace('@@CASEB@@', CASEB).replace('@@CASEA@@', CASEA)
    text = text.replace('@@CASED1@@', CASED1).replace('@@CASED2@@', CASED2).replace('@@CASED3@@', CASED3)
    # helpers go right after the `section Item213` variable line
    marker = 'variable {H : HK.HKData G} {d₀ : G.Dart}\n'
    assert text.count(marker) == 1
    text = text.replace(marker, marker + HELPERS, 1)
    # the d-branch negative facts, defined before the case split on `hb`
    text = text.replace("    rcases hb2c with hb | hb | hb\n",
                        "    rcases hb2c with hb | hb | hb\n", 1)
    out = sys.argv[1]
    open(out, 'w').write(text)
    print('written', out, text.count('\n'), 'lines; placeholders left:', text.count('@@'))

if __name__ == '__main__':
    main()
