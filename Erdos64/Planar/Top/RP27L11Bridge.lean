/-
Erdős Problem 64 for cubic planar graphs: L11 for the local-model checker of R3P (agent RP27).
-/
module

public import Erdos64.Planar.L9.LmReal
public import Erdos64.Planar.HK.S4.RP27L11

/-!
# L11 in the local-model checker

* `l11_face_eq_nbr`: a model face `i` with the f-position `fcp i = p + 1` is the face across the f-edge `p`
  (`hfcp`, `hdistf`, `mem_faceEdges_iff`).
* `l11_nodupN`: the Boolean `nodupN` gives `List.Nodup`.
* `l11_chords_false`: the core of the two checks. Let every entry of a chord list be the pair of the `fcp` values (both
  nonzero) of two model faces that share an edge. Then for two model faces `i`, `j` with nonzero `fcp` that share an
  edge, no entry of the list passes the crossing test of `l11P` (`HK.S3.Tree.RP27.l11_core`).
* `l11P_false` (`LcCert.lean`, state `PS`) and `l11Blocked_false` (`LmCheck.lean`, state `LS`): the true chord is
  never blocked by L11.

The bound `fcp ≤ K` is a hypothesis (`hle`), until R3P's `lmOf_fcp_le` gives it for the `lmOf` models. The names
are in the namespace `Erdos64.Planar.L9.RP27`.
-/

@[expose] public section

namespace Erdos64.Planar.L9.RP27

open SimpleGraph Erdos64.Planar Erdos64.Planar.L9

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A model face with the f-position `fcp i = p + 1` is the face across the f-edge `p`. -/
theorem l11_face_eq_nbr {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) {i p : ℕ} (hi : i < m.faces.length)
    (hp : m.fcp.getD i 0 = p + 1) : H.ρ.face (Rl.Df i) = H.ρ.nbr Rl.D p := by
  have h1 := Rl.hfcp i p hi hp
  rw [← H.ρ.edge_fdart Rl.D p, H.ρ.mem_faceEdges_iff] at h1
  rcases h1 with h | h
  · exact absurd (h.trans (H.ρ.face_fdart Rl.D p)) (Rl.hdistf i hi)
  · exact h

theorem l11_nodupN : ∀ l : List ℕ, nodupN l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupN, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, l11_nodupN xs h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.2 hx
    rw [h.1] at hc
    exact absurd hc (by decide)

/-- **The crossing test of L11 is false for true chords.** -/
theorem l11_chords_false {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) (hwf : lmWF m = true)
    (hle : ∀ k, k < m.faces.length → m.fcp.getD k 0 ≤ m.K) (ch : List (ℕ × ℕ))
    (hch : ∀ cd ∈ ch, ∃ i' j', i' < m.faces.length ∧ j' < m.faces.length ∧ m.fcp.getD i' 0 ≠ 0 ∧
      m.fcp.getD j' 0 ≠ 0 ∧ cd = (m.fcp.getD i' 0, m.fcp.getD j' 0) ∧
      H.FaceAdj (H.ρ.face (Rl.Df i')) (H.ρ.face (Rl.Df j')))
    {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length) (hzi : m.fcp.getD i 0 ≠ 0)
    (hzj : m.fcp.getD j 0 ≠ 0) (hadj : H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j)))
    (h : ch.any (fun cd => nodupN [m.fcp.getD i 0, m.fcp.getD j 0, cd.1, cd.2] &&
      insideC m.K (m.fcp.getD i 0 - 1) (m.fcp.getD j 0 - 1) (cd.1 - 1) !=
        insideC m.K (m.fcp.getD i 0 - 1) (m.fcp.getD j 0 - 1) (cd.2 - 1)) = true) : False := by
  have hK17 : m.K = 17 := by
    simp only [lmWF, Bool.and_eq_true, beq_iff_eq] at hwf
    exact hwf.1.1.1.1
  obtain ⟨cd, hcd, hcond⟩ := List.any_eq_true.1 h
  obtain ⟨i', j', hi', hj', hz1, hz2, rfl, hadj'⟩ := hch cd hcd
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
  obtain ⟨hnd, hins⟩ := hcond
  have hKi := hle i hi
  have hKj := hle j hj
  have hKi' := hle i' hi'
  have hKj' := hle j' hj'
  have hFi : H.ρ.face (Rl.Df i) = H.ρ.nbr Rl.D (m.fcp.getD i 0 - 1) := l11_face_eq_nbr Rl hi (by omega)
  have hFj : H.ρ.face (Rl.Df j) = H.ρ.nbr Rl.D (m.fcp.getD j 0 - 1) := l11_face_eq_nbr Rl hj (by omega)
  have hFi' : H.ρ.face (Rl.Df i') = H.ρ.nbr Rl.D (m.fcp.getD i' 0 - 1) := l11_face_eq_nbr Rl hi' (by omega)
  have hFj' : H.ρ.face (Rl.Df j') = H.ρ.nbr Rl.D (m.fcp.getD j' 0 - 1) := l11_face_eq_nbr Rl hj' (by omega)
  have hnd4 : [m.fcp.getD i 0 - 1, m.fcp.getD j 0 - 1, m.fcp.getD i' 0 - 1, m.fcp.getD j' 0 - 1].Nodup := by
    have h4 := (l11_nodupN _ hnd).map_on (f := fun x => x - 1) (fun x hx y hy hxy => by
      have hxy' : x - 1 = y - 1 := hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> omega)
    simpa using h4
  have hin : ∀ x, insideC m.K (m.fcp.getD i 0 - 1) (m.fcp.getD j 0 - 1) x = true ↔
      (0 < (x + m.K - (m.fcp.getD i 0 - 1)) % m.K ∧
        (x + m.K - (m.fcp.getD i 0 - 1)) % m.K < (m.fcp.getD j 0 - 1 + m.K - (m.fcp.getD i 0 - 1)) % m.K) := by
    intro x
    simp [insideC]
  have hcross : (0 < (m.fcp.getD i' 0 - 1 + m.K - (m.fcp.getD i 0 - 1)) % m.K ∧
        (m.fcp.getD i' 0 - 1 + m.K - (m.fcp.getD i 0 - 1)) % m.K <
          (m.fcp.getD j 0 - 1 + m.K - (m.fcp.getD i 0 - 1)) % m.K) ↔
      ¬ (0 < (m.fcp.getD j' 0 - 1 + m.K - (m.fcp.getD i 0 - 1)) % m.K ∧
        (m.fcp.getD j' 0 - 1 + m.K - (m.fcp.getD i 0 - 1)) % m.K <
          (m.fcp.getD j 0 - 1 + m.K - (m.fcp.getD i 0 - 1)) % m.K) := by
    rw [← hin, ← hin]
    revert hins
    cases insideC m.K (m.fcp.getD i 0 - 1) (m.fcp.getD j 0 - 1) (m.fcp.getD i' 0 - 1) <;>
      cases insideC m.K (m.fcp.getD i 0 - 1) (m.fcp.getD j 0 - 1) (m.fcp.getD j' 0 - 1) <;> decide
  exact Erdos64.Planar.HK.S3.Tree.RP27.l11_core H Rl.D Rl.hK Rl.hnormf (by omega) (by omega) (by omega)
    (by omega) (by omega) hnd4 hcross (by rw [← hFi, ← hFj]; exact hadj) (by rw [← hFi', ← hFj']; exact hadj')

/-- **L11 does not block a true chord** (certificate check `l11P`, state `PS`). -/
theorem l11P_false {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) (hwf : lmWF m = true)
    (hle : ∀ k, k < m.faces.length → m.fcp.getD k 0 ≤ m.K) (s : PS)
    (hch : ∀ cd ∈ s.ch, ∃ i' j', i' < m.faces.length ∧ j' < m.faces.length ∧ m.fcp.getD i' 0 ≠ 0 ∧
      m.fcp.getD j' 0 ≠ 0 ∧ cd = (m.fcp.getD i' 0, m.fcp.getD j' 0) ∧
      H.FaceAdj (H.ρ.face (Rl.Df i')) (H.ρ.face (Rl.Df j')))
    {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length)
    (hadj : H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))) : l11P m s i j = false := by
  rw [← Bool.not_eq_true]
  intro hne
  unfold l11P at hne
  simp only at hne
  by_cases hz : (m.fcp.getD i 0 == 0 || m.fcp.getD j 0 == 0) = true
  · rw [if_pos hz] at hne
    exact absurd hne (by decide)
  · rw [if_neg hz] at hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    exact l11_chords_false Rl hwf hle s.ch hch hi hj hz.1 hz.2 hadj hne

/-- **L11 does not block a true chord** (search check `l11Blocked`, state `LS`). -/
theorem l11Blocked_false {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) (hwf : lmWF m = true)
    (hle : ∀ k, k < m.faces.length → m.fcp.getD k 0 ≤ m.K) (st : LS)
    (hch : ∀ cd ∈ st.ch, ∃ i' j', i' < m.faces.length ∧ j' < m.faces.length ∧ m.fcp.getD i' 0 ≠ 0 ∧
      m.fcp.getD j' 0 ≠ 0 ∧ cd = (m.fcp.getD i' 0, m.fcp.getD j' 0) ∧
      H.FaceAdj (H.ρ.face (Rl.Df i')) (H.ρ.face (Rl.Df j')))
    {i j : ℕ} (hi : i < m.faces.length) (hj : j < m.faces.length)
    (hadj : H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))) : l11Blocked m st i j = false := by
  rw [← Bool.not_eq_true]
  intro hne
  unfold l11Blocked at hne
  simp only at hne
  by_cases hz : (m.fcp.getD i 0 == 0 || m.fcp.getD j 0 == 0) = true
  · rw [if_pos hz] at hne
    exact absurd hne (by decide)
  · rw [if_neg hz] at hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    exact l11_chords_false Rl hwf hle st.ch hch hi hj hz.1 hz.2 hadj hne

end Erdos64.Planar.L9.RP27

end

#print axioms Erdos64.Planar.L9.RP27.l11_chords_false
#print axioms Erdos64.Planar.L9.RP27.l11P_false
#print axioms Erdos64.Planar.L9.RP27.l11Blocked_false
