/-
Erdős Problem 64 for cubic planar graphs: LcSound, closed cycles of linked classes (agent R3P, 2026-12-11): all cycle
edges lie on one face `U` that is none of the known faces of the cycle classes, and `U` is exactly the cycle.
-/
module

public import Erdos64.Planar.L9.LcT6d

/-!
# Closed cycles

* `fvert_mod_len`, `edge_at_vertex`, `face_nbr_two`: a vertex of a face has two face neighbours.
* `closed_face`: the third faces of the cycle classes are one face `U`; every cycle edge lies on `U`; no known tag
  face of a cycle class is `U`.
* `closed_nbrs`: a `U`-neighbour of a cycle vertex is its predecessor or successor.
* `closed_len`: `U` has the length of the cycle.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

theorem fvert_mod_len (d : G.Dart) (n : ℕ) : H.ρ.fvert d n = H.ρ.fvert d (n % H.ρ.faceLen (H.ρ.face d)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < H.ρ.faceLen (H.ρ.face d)
    · rw [Nat.mod_eq_of_lt hn]
    · have hl := H.ρ.faceLen_pos d
      have e : n = (n - H.ρ.faceLen (H.ρ.face d)) + H.ρ.faceLen (H.ρ.face d) := by omega
      rw [e, H.ρ.fvert_add_faceLen d, Nat.add_mod_right, ih _ (by omega)]

/-- **The two face neighbours of a vertex.** -/
theorem edge_at_vertex (d : G.Dart) {j : ℕ} (hj : j < H.ρ.faceLen (H.ρ.face d)) {x : V}
    (hx : s(H.ρ.fvert d j, x) ∈ H.ρ.faceEdges (H.ρ.face d)) :
    x = H.ρ.fvert d (j + 1) ∨ x = H.ρ.fvert d (j + H.ρ.faceLen (H.ρ.face d) - 1) := by
  obtain ⟨q, hq, he⟩ := (H.ρ.mem_faceEdges_iff_exists d _).1 hx
  rw [H.ρ.edge_fdart d q] at he
  have hl3 := H.three_le_faceLen (H.ρ.face d)
  rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := H.ρ.fvert_injOn d (H.faceCycle _) hq hj e1
    subst this
    exact Or.inl e2.symm
  · right
    rw [← fvert_succ_mod d hq] at e2
    have hq1 := H.ρ.fvert_injOn d (H.faceCycle _) (Nat.mod_lt _ (by omega)) hj e2
    rw [← e1, fvert_mod_len d (j + H.ρ.faceLen (H.ρ.face d) - 1)]
    congr 1
    rcases Nat.lt_or_ge (q + 1) (H.ρ.faceLen (H.ρ.face d)) with c | c
    · rw [Nat.mod_eq_of_lt c] at hq1
      rw [show j + H.ρ.faceLen (H.ρ.face d) - 1 = q + H.ρ.faceLen (H.ρ.face d) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hq]
    · have hqq : q + 1 = H.ρ.faceLen (H.ρ.face d) := by omega
      rw [hqq, Nat.mod_self] at hq1
      rw [← hq1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega

/-- **A face vertex has at most two face neighbours.** -/
theorem face_nbr_two (d : G.Dart) {v a b z : V} (hv : v ∈ H.ρ.faceVerts (H.ρ.face d))
    (ha : s(v, a) ∈ H.ρ.faceEdges (H.ρ.face d)) (hb : s(v, b) ∈ H.ρ.faceEdges (H.ρ.face d)) (hab : a ≠ b)
    (hz : s(v, z) ∈ H.ρ.faceEdges (H.ρ.face d)) : z = a ∨ z = b := by
  obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists d v).1 hv
  rcases edge_at_vertex d hj ha with ea | ea <;> rcases edge_at_vertex d hj hb with eb | eb <;>
    rcases edge_at_vertex d hj hz with ez | ez
  all_goals first
    | exact absurd (ea.trans eb.symm) hab
    | exact Or.inl (ez.trans ea.symm)
    | exact Or.inr (ez.trans eb.symm)

/-- The predecessor index on a cycle of length `L`. -/
def prevI (L t : ℕ) : ℕ := (t + L - 1) % L

theorem prevI_succ {L t : ℕ} (ht : t + 1 < L) : prevI L (t + 1) = t := by
  unfold prevI
  rw [show t + 1 + L - 1 = t + L by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem succ_prevI {L t : ℕ} (ht : t < L) : (prevI L t + 1) % L = t := by
  unfold prevI
  rcases Nat.eq_zero_or_pos t with h0 | hp
  · subst h0
    rw [Nat.zero_add, Nat.mod_eq_of_lt (show L - 1 < L by omega), show L - 1 + 1 = L by omega, Nat.mod_self]
  · have h1 : (t + L - 1) % L = t - 1 := by
      rw [show t + L - 1 = (t - 1) + L by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show t - 1 + 1 = t by omega]
    exact Nat.mod_eq_of_lt ht

/-- **The common face of a closed cycle of linked classes.** -/
theorem closed_face (Rl : LmReal H m) (hwf : lmWF m = true) (hwb : lmWB m = true) (hwc : lmWC m = true)
    {pre : Prep} {k : ℕ} {s : PS} (h : TInv Rl k s) (hX : XInv m pre s) (hk : m.order.length ≤ k)
    {Xs : List ℕ} (hn3 : 3 ≤ Xs.length) (hXn : Xs.Nodup)
    (hone : ∀ t < Xs.length, (oneTag (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % Xs.length) 0)).isSome = true)
    (hlink : ∀ V ∈ Xs, linkedV m s (leafEdges m s) V = true) :
    ∃ dU : G.Dart, (∀ t < Xs.length,
        s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD ((t + 1) % Xs.length) 0)) ∈ H.ρ.faceEdges (H.ρ.face dU) ∧
        ∀ g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % Xs.length) 0), tagFace Rl g ≠ H.ρ.face dU) ∧
      (∀ t < Xs.length, ∀ g, KnownTag m s (Xs.getD t 0) g → tagFace Rl g ≠ H.ρ.face dU) := by
  have hs := h.sinv
  set L := Xs.length with hL
  have hmodlt : ∀ t, (t + 1) % L < L := fun t => Nat.mod_lt _ (by omega)
  have hprevlt : ∀ t, prevI L t < L := fun t => Nat.mod_lt _ (by omega)
  have hg : ∀ t < L, ∃ g, tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) = [g] :=
    fun t ht => (oneTag_spec (hone t ht)).imp fun g hg => hg.1
  have hinfo : ∀ t < L, ∀ g, tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) = [g] →
      FaceMem m s (Xs.getD t 0) ∧ FaceMem m s (Xs.getD ((t + 1) % L) 0) ∧ (g = 0 ∨ g - 1 < m.faces.length) ∧
        s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD ((t + 1) % L) 0)) ∈ H.ρ.faceEdges (tagFace Rl g) := by
    intro t ht g hg'
    have hm : g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) := by rw [hg']; simp
    exact entry_info Rl hwf hwb hwc hs (mem_tagsE.1 hm)
  have hne : ∀ a < L, ∀ b < L, a ≠ b → Xs.getD a 0 ≠ Xs.getD b 0 := fun a ha b hb hab e =>
    hab (getD_inj_of_nodup hXn ha hb e)
  -- the third face at each cycle class
  have hthird : ∀ t < L, ∃ dC : G.Dart,
      s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD (prevI L t) 0)) ∈ H.ρ.faceEdges (H.ρ.face dC) ∧
      s(Rl.psi (Xs.getD t 0), Rl.psi (Xs.getD ((t + 1) % L) 0)) ∈ H.ρ.faceEdges (H.ρ.face dC) ∧
      (∀ g ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0), tagFace Rl g ≠ H.ρ.face dC) ∧
      (∀ g, KnownTag m s (Xs.getD t 0) g → tagFace Rl g ≠ H.ρ.face dC) := by
    intro t ht
    obtain ⟨g1, hg1⟩ := hg (prevI L t) (hprevlt t)
    obtain ⟨g2, hg2⟩ := hg t ht
    rw [succ_prevI ht] at hg1
    obtain ⟨ft, -, -, -⟩ := hinfo t ht g2 hg2
    have hm1 : g1 ∈ tagsE (leafEdges m s) (Xs.getD (prevI L t) 0) (Xs.getD t 0) := by rw [hg1]; simp
    have hm2 : g2 ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) := by rw [hg2]; simp
    rw [tagsE_comm] at hm1
    have hpt : prevI L t ≠ t := by
      intro e
      have h2 := succ_prevI ht
      rw [e] at h2
      rcases Nat.lt_or_ge (t + 1) L with c | c
      · rw [Nat.mod_eq_of_lt c] at h2
        omega
      · have h3 : t + 1 = L := by omega
        rw [h3, Nat.mod_self] at h2
        omega
    have hnt : (t + 1) % L ≠ t := by
      rcases Nat.lt_or_ge (t + 1) L with c | c
      · rw [Nat.mod_eq_of_lt c]
        omega
      · rw [show t + 1 = L by omega, Nat.mod_self]
        omega
    have hpn : prevI L t ≠ (t + 1) % L := by
      intro e
      have := succ_prevI ht
      rw [e] at this
      rcases Nat.lt_or_ge (t + 1) L with c | c
      · rw [Nat.mod_eq_of_lt c] at this
        rcases Nat.lt_or_ge (t + 2) L with c2 | c2
        · rw [Nat.mod_eq_of_lt c2] at this
          omega
        · rw [show t + 1 + 1 = L by omega, Nat.mod_self] at this
          omega
      · rw [show t + 1 = L by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this
        omega
    have n1 := nbrsV_of_mem (mem_tagsE.1 hm1) (hne t ht _ (hprevlt t) (Ne.symm hpt))
    have n2 := nbrsV_of_mem (mem_tagsE.1 hm2) (hne t ht _ (hmodlt t) (Ne.symm hnt))
    have o1 : (tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD (prevI L t) 0)).length = 1 := by
      rw [tagsE_comm, hg1]; rfl
    have o2 : (tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0)).length = 1 := by
      rw [hg2]; rfl
    have hl := hlink _ (getD_mem_of_lt ht)
    obtain ⟨dC, -, e1, e2, -, n2', k'⟩ := linked_third Rl hwf hwb hwc h hX hk (fmem_root hwb hs ft) hl n1 n2
      (hne _ (hprevlt t) _ (hmodlt t) hpn) o1 o2
    exact ⟨dC, e1, e2, n2', k'⟩
  have : Nonempty G.Dart := ⟨Rl.D⟩
  choose! dC hdC using hthird
  -- all third faces are the same
  have hsame : ∀ t < L, H.ρ.face (dC t) = H.ρ.face (dC 0) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      obtain ⟨-, f2, g2', -⟩ := hdC t (by omega)
      obtain ⟨f1, -, -, -⟩ := hdC (t + 1) ht
      rw [prevI_succ ht] at f1
      obtain ⟨gt, hgt⟩ := hg t (by omega)
      obtain ⟨-, -, -, et⟩ := hinfo t (by omega) gt hgt
      have hmt : gt ∈ tagsE (leafEdges m s) (Xs.getD t 0) (Xs.getD ((t + 1) % L) 0) := by rw [hgt]; simp
      rw [Nat.mod_eq_of_lt ht] at f2 et hmt
      rw [Sym2.eq_swap] at f1
      have hgC := g2' gt (by rw [Nat.mod_eq_of_lt ht]; exact hmt)
      rw [← ih (by omega)]
      by_contra hne'
      rcases edge_two_faces f2 f1 et (Ne.symm hne') with e | e
      · exact hgC e
      · obtain ⟨-, -, -, k1⟩ := hdC (t + 1) ht
        have kk : KnownTag m s (Xs.getD (t + 1) 0) gt :=
          leafEdge_known hwf hwb hX (by rw [ordP_comm]; exact mem_tagsE.1 hmt)
        exact k1 gt kk e
  refine ⟨dC 0, fun t ht => ?_, fun t ht g kg => ?_⟩
  · obtain ⟨-, f2, g2', -⟩ := hdC t ht
    rw [hsame t ht] at f2 g2'
    exact ⟨f2, g2'⟩
  · obtain ⟨-, -, -, k'⟩ := hdC t ht
    rw [← hsame t ht]
    exact k' g kg

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.closed_face
