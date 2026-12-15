/-
Erdős Problem 64 for cubic planar graphs: the face and run blocks of the FAM kill at length 17 (agent T54M,
2026-12-10; third version: T54M22Blk failed in round em, T54M22Blkb in round en).
-/
module

public import Erdos64.Planar.Top.T54M22Cutb
public import Erdos64.Planar.HK.S4.MrowCompose

/-!
# Face blocks and run blocks

For a base dart `E0` of `f`:
* `faceBlk`: the f-neighbour across the edge `q` gives the block `⟨q, 2, facePath H E0 q⟩` (the path around the face
  from `fvert E0 q` to `fvert E0 (q + 1)`), of length `|g|`, with its vertices on `g`.
* `runBlk`: a run (the hypotheses of L7) gives a block `⟨q, b + 1, W⟩` with `|W| + b = bd + 1` (`bd` the length of the
  boundary cycle), with its vertices on the run faces (`exists_path_cut` on `run_cycle17_end`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem isPath_map_range' {α : Type*} {r : α → α → Prop} (g : ℕ → α) (hg : ∀ j, r (g j) (g (j + 1))) :
    ∀ (n a : ℕ), Erdos64.IsPath r ((List.range' a n).map g)
  | 0, _ => by simp [Erdos64.IsPath]
  | 1, _ => by simp [Erdos64.IsPath]
  | n + 2, a => by
    rw [List.range'_succ, List.map_cons, List.range'_succ, List.map_cons]
    refine ⟨hg a, ?_⟩
    have h := isPath_map_range' g hg (n + 1) (a + 1)
    rw [List.range'_succ, List.map_cons] at h
    exact h

theorem getLast?_map_range' {α : Type*} (g : ℕ → α) : ∀ (n a : ℕ), 1 ≤ n →
    ((List.range' a n).map g).getLast? = some (g (a + n - 1))
  | 0, _, h => absurd h (by norm_num)
  | 1, a, _ => by simp
  | n + 2, a, _ => by
    rw [List.range'_succ, List.map_cons]
    have h := getLast?_map_range' g (n + 1) (a + 1) (by omega)
    rw [List.range'_succ, List.map_cons] at h
    rw [List.range'_succ, List.map_cons, List.getLast?_cons_cons, h]
    congr 2
    omega

/-- The path around the f-neighbour across the edge `q` of `E0`, from `fvert E0 q` to `fvert E0 (q + 1)`. -/
noncomputable def facePath (H : HK.HKData G) (E0 : G.Dart) (q : ℕ) : List V :=
  (List.range' 1 (H.ρ.faceLen (H.ρ.nbr E0 q))).map (H.ρ.fvert (H.ρ.fdart E0 q).symm)

/-- **The face block.** -/
theorem faceBlk (H : HK.HKData G) (E0 : G.Dart) (q : ℕ) (hn : H.ρ.nbr E0 q ∉ H.exc) :
    (⟨q, 2, facePath H E0 q⟩ : FaceBlock V).OK H E0 ∧
      (facePath H E0 q).length = H.ρ.faceLen (H.ρ.nbr E0 q) ∧
      ∀ z ∈ facePath H E0 q, z ∈ H.ρ.faceVerts (H.ρ.nbr E0 q) := by
  set E := (H.ρ.fdart E0 q).symm with hE
  have hL : H.ρ.faceLen (H.ρ.face E) = H.ρ.faceLen (H.ρ.nbr E0 q) := rfl
  have hL3 := H.three_le_faceLen (H.ρ.nbr E0 q)
  have hmem : ∀ z ∈ facePath H E0 q, z ∈ H.ρ.faceVerts (H.ρ.nbr E0 q) := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    exact H.ρ.fvert_mem_faceVerts_ex E j
  refine ⟨⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [facePath], hmem⟩
  · show 2 ≤ (facePath H E0 q).length
    simp only [facePath, List.length_map, List.length_range']
    omega
  · refine isPath_map_range' _ (fun j => ?_) _ _
    have h := (H.ρ.fdart E j).adj
    rw [show (H.ρ.fdart E j).snd = H.ρ.fvert E (j + 1) from H.ρ.snd_fdart E j] at h
    exact h
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range'
    rw [List.mem_range'] at hx hy
    have := (fvert_eq_iff_mod H E x y).1 hxy
    rw [hL] at this
    rcases Nat.lt_or_ge x (H.ρ.faceLen (H.ρ.nbr E0 q)) with h1 | h1 <;>
      rcases Nat.lt_or_ge y (H.ρ.faceLen (H.ρ.nbr E0 q)) with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
      exact this
    · have hy' : y = H.ρ.faceLen (H.ρ.nbr E0 q) := by omega
      rw [hy', Nat.mod_self, Nat.mod_eq_of_lt h1] at this
      omega
    · have hx' : x = H.ρ.faceLen (H.ρ.nbr E0 q) := by omega
      rw [hx', Nat.mod_self, Nat.mod_eq_of_lt h2] at this
      omega
    · omega
  · show (facePath H E0 q).head? = some (H.ρ.fvert E0 (q + 0))
    obtain ⟨L', hL'⟩ : ∃ L', H.ρ.faceLen (H.ρ.nbr E0 q) = L' + 1 := ⟨H.ρ.faceLen (H.ρ.nbr E0 q) - 1, by omega⟩
    simp only [facePath, hL', List.range'_succ, List.map_cons, List.head?_cons, Nat.add_zero]
    exact congrArg some (H.ρ.fvert_symm_one E0 q)
  · show ((List.range' 1 _).map (H.ρ.fvert E)).getLast? = some (H.ρ.fvert E0 (q + 2 - 1))
    rw [getLast?_map_range' _ _ 1 (by omega), show 1 + H.ρ.faceLen (H.ρ.nbr E0 q) - 1 =
      H.ρ.faceLen (H.ρ.face E) from by rw [hL]; omega, H.ρ.fvert_faceLen, show q + 2 - 1 = q + 1 by omega]
    exact congrArg some (H.ρ.fvert_symm_zero E0 q)
  · intro x hx hxf
    have hx2 := hmem x hx
    have hc := H.common_vertex_two_faces (H.ρ.fdart E0 q) (Or.inr hn)
      (by rw [H.ρ.face_fdart]; exact hxf) hx2
    rcases hc with h | h
    · exact ⟨0, by norm_num, by rw [h, Nat.add_zero]; rfl⟩
    · exact ⟨1, by norm_num, by rw [h, H.ρ.snd_fdart]⟩

/-- **The run block.** -/
theorem runBlk (H : HK.HKData G) (E0 : G.Dart) (hf : H.ρ.faceLen (H.ρ.face E0) = 17) (q b : ℕ) (hb2 : 2 ≤ b)
    (hb : b ≤ 15) (t3 : ℕ → Bool)
    (ht3 : ∀ k, t3 k = true → 1 ≤ k ∧ k + 1 < b ∧ H.ρ.faceLen (H.ρ.nbr E0 (q + k)) = 3)
    (hnorm : ∀ k < b, H.ρ.nbr E0 (q + k) ∉ H.exc)
    (hna : ∀ a c, a + 2 ≤ c → c < b → (c = a + 2 ∧ t3 (a + 1) = true) ∨
      ¬ H.FaceAdj (H.ρ.nbr E0 (q + a)) (H.ρ.nbr E0 (q + c)))
    (bd : ℕ) (hbd : bd + 2 * (b - 1) + 2 * cnt3 t3 b = sumF H E0 q b) (h2b : 2 * b ≤ bd) :
    ∃ W : List V, (⟨q, b + 1, W⟩ : FaceBlock V).OK H E0 ∧ W.length + b = bd + 1 ∧
      ∀ z ∈ W, ∃ k < b, z ∈ H.ρ.faceVerts (H.ρ.nbr E0 (q + k)) := by
  obtain ⟨l, hl, hll, hlv, hlf⟩ := run_cycle17_end H E0 hf q b (by omega) (by omega) t3 ht3 hnorm hna
  have hlb : l.length = bd := by omega
  have hinj : ∀ i ≤ b, ∀ j ≤ b, H.ρ.fvert E0 (q + i) = H.ρ.fvert E0 (q + j) → i = j := by
    intro i hi j hj h
    have := (fvert_eq_iff_mod H E0 _ _).1 h
    rw [hf] at this
    omega
  obtain ⟨W, hW, hnd, hh, hlast, hlen, hmem, -, -⟩ := exists_path_cut G.symm hl (fun j => H.ρ.fvert E0 (q + j)) b
    (by omega) (by omega) hinj (fun j hj => by
      have h := hlf j hj
      have e : (H.ρ.fdart E0 (q + j)).edge = s(H.ρ.fvert E0 (q + j), H.ρ.fvert E0 (q + (j + 1))) := by
        show s(H.ρ.fvert E0 (q + j), (H.ρ.fdart E0 (q + j)).snd) = _
        rw [H.ρ.snd_fdart, Nat.add_assoc]
      rw [e] at h
      exact h)
  refine ⟨W, ⟨?_, ?_, hW, hnd, ?_, ?_, ?_⟩, by omega, fun z hz => hlv z (hmem z hz)⟩
  · show 2 ≤ b + 1
    omega
  · show b + 1 ≤ W.length
    omega
  · show W.head? = some (H.ρ.fvert E0 (q + 0))
    rw [hh]
  · show W.getLast? = some (H.ρ.fvert E0 (q + (b + 1) - 1))
    rw [hlast, show q + (b + 1) - 1 = q + b by omega]
  show ∀ x ∈ W, x ∈ H.ρ.faceVerts (H.ρ.face E0) → ∃ i < b + 1, x = H.ρ.fvert E0 (q + i)
  intro x hx hxf
  obtain ⟨k, hk, hxk⟩ := hlv x (hmem x hx)
  have hc := H.common_vertex_two_faces (H.ρ.fdart E0 (q + k)) (Or.inr (hnorm k hk))
    (by rw [H.ρ.face_fdart]; exact hxf) hxk
  rcases hc with h | h
  · exact ⟨k, by omega, h⟩
  · exact ⟨k + 1, by omega, by rw [h, H.ρ.snd_fdart, Nat.add_assoc]⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.faceBlk
#print axioms Erdos64.Planar.Top.T54M.runBlk
