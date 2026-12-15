/-
Erdős Problem 64 for cubic planar graphs: the block of a cluster object of the FAM kill (agent T54M, 2026-12-10;
second version: T54M22FamN4 failed in round ev).
-/
module

public import Erdos64.Planar.Top.T54M22FamN3

/-!
# The block of a cluster object

`obj_clu`: the member of slot `s` with an occurring (class, value) pair (3, 3), (6, 3) or (6, 4) gives the block
`clusterBlock (fdart D (r0 + t)) (c s) Q` with the table route `Q` (`to_c3`, `c1_6_3`, `c1_6_4`): at
`s' = (spos + 17 - t) % 17`, `p = L + 1`, value `v`, with the vertex control of `route_ctl`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem c1OK_of_toOK {c : ℕ} {m : Bool} {v : ℕ} (h : toOK c m v = true) : c1OK c m v = true := by
  unfold toOK at h
  unfold c1OK
  simp only [List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨e, he, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨e, he, ⟨⟨h1, h2⟩, h3⟩, ?_⟩
  rw [List.all_eq_true] at h4 ⊢
  intro x hx
  rw [h4 x hx]
  rfl

theorem c1_occ (code v : ℕ) (m : Bool) (hocc : (code, v) = (3, 3) ∨ (code, v) = (6, 3) ∨ (code, v) = (6, 4)) :
    c1OK code m v = true := by
  rcases hocc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · have h3 := to_c3
    simp only [List.all_eq_true, Bool.and_eq_true] at h3
    have := h3 3 (by decide)
    cases m
    · exact c1OK_of_toOK this.1
    · exact c1OK_of_toOK this.2
  · cases m
    · exact c1_6_3.1
    · exact c1_6_3.2
  · cases m
    · exact c1_6_4.1
    · exact c1_6_4.2

/-- **The block of a cluster object.** -/
theorem obj_clu {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr}
    (hf : H.ρ.faceLen (H.ρ.face D) = 17) {r0 : ℕ} {c : ℕ → Cluster H (H.ρ.face D)}
    (hR : R10F.Arr17C.RealisesWith H D R a r0 c) (t s v : ℕ) (ht : t < 17) (hs : s < a.cls.length)
    (hsp : spos a.cls a.gl s < 17)
    (hocc : (a.cls.getD s 99, v) = (3, 3) ∨ (a.cls.getD s 99, v) = (6, 3) ∨ (a.cls.getD s 99, v) = (6, 4)) :
    ∃ B : FaceBlock V, B.OK H (H.ρ.fdart D (r0 + t)) ∧ B.s = (spos a.cls a.gl s + 17 - t) % 17 ∧
      B.p = (chainOf (a.cls.getD s 99)).length + 1 ∧ B.W.length - B.p = v ∧
      ∀ x ∈ B.W, (∃ k ∈ List.range' B.s (B.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∨
        ∃ y1 y2, y1 ≠ y2 ∧ G.Adj x y1 ∧ G.Adj x y2 ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y1 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) ∧
          (∃ k ∈ List.range' B.s (B.p - 1), y2 ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k)) := by
  obtain ⟨-, -, -, hcls, -⟩ := hR
  obtain ⟨hclass, -, hd0⟩ := hcls s hs
  have hd0' : (c s).d₀ = H.ρ.fdart D (r0 + spos a.cls a.gl s) := hd0
  have hc23 : a.cls.getD s 99 < 23 := by
    rcases hocc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hkey : keyOf (c s) = taKey (a.cls.getD s 99) := by
    have h := (v17_facts (c s)).2
    rw [v17_lt (c s) (by rw [hclass]; exact hc23), hclass] at h
    rw [← h]
    unfold keyOfVar taKey
    rw [if_pos hc23]
  have hT : (c s).T = Tree.tdxKeyT (taKey (a.cls.getD s 99)) (mirOf (c s)) := by
    rw [mirOf_spec (c s), hkey]
  have hpl : (c s).T.path.length = (chainOf (a.cls.getD s 99)).length + 1 := by
    have h := taChain_check
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, -⟩, hpf⟩, hpt⟩ := h _ hc23
    rw [hT]
    cases mirOf (c s)
    · exact hpf
    · exact hpt
  have hc1 := c1_occ _ v (mirOf (c s)) hocc
  unfold c1OK at hc1
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc1
  obtain ⟨e, -, ⟨⟨-, hroute⟩, hlen⟩, hlab⟩ := hc1
  rw [← hT] at hroute hlen hlab
  have hD2 : H.ρ.face (H.ρ.fdart D (r0 + t)) = H.ρ.face D := H.ρ.face_fdart D _
  have hok := clusterBlock_ok (H.ρ.fdart D (r0 + t)) hD2 (c s) e.2 hroute (by rw [hlen]; omega)
  -- the offset of `c s` at the rebased dart
  have hcomp : ∀ x y, H.ρ.fdart (H.ρ.fdart D x) y = H.ρ.fdart D (x + y) := by
    intro x y
    unfold RotationSystem.fdart
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have hoff : offOf (H.ρ.fdart D (r0 + t)) (c s) = (spos a.cls a.gl s + 17 - t) % 17 := by
    obtain ⟨hlt, hfd⟩ := offOf_spec (H.ρ.fdart D (r0 + t)) hD2 (c s)
    rw [hD2, hf] at hlt
    rw [hd0', hcomp] at hfd
    have hv := congrArg (fun d : G.Dart => d.fst) hfd
    have hm := (fvert_eq_iff_mod H D _ _).1 hv
    rw [hf] at hm
    omega
  have hshift : ∀ k, H.ρ.nbr (c s).d₀ k =
      H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((spos a.cls a.gl s + 17 - t) % 17 + k) := by
    intro k
    rw [nbr_offP H D (c s) hd0' k, nbr_rebase H D hf r0 t ((spos a.cls a.gl s + 17 - t) % 17 + k)
      (spos a.cls a.gl s + k) (by omega)]
    congr 1
    omega
  refine ⟨clusterBlock (H.ρ.fdart D (r0 + t)) (c s) e.2, hok, hoff, by rw [← hpl]; rfl, ?_, ?_⟩
  · show ((ClusterType.toFin (c s).T e.2).map (c s).φ).length - (c s).T.path.length = v
    rw [List.length_map, hlen]
    omega
  · intro x hx
    have hx' : x ∈ (ClusterType.toFin (c s).T e.2).map (c s).φ := hx
    have hmem : ∀ k, k + 1 < (c s).T.path.length → ((spos a.cls a.gl s + 17 - t) % 17 + k) ∈
        List.range' (clusterBlock (H.ρ.fdart D (r0 + t)) (c s) e.2).s
          ((clusterBlock (H.ρ.fdart D (r0 + t)) (c s) e.2).p - 1) := by
      intro k hk
      show _ ∈ List.range' (offOf (H.ρ.fdart D (r0 + t)) (c s)) ((c s).T.path.length - 1)
      rw [hoff, List.mem_range'_1]
      omega
    rcases route_ctl (c s) e.2 hlab x hx' with ⟨k, hk, hxk⟩ | ⟨y1, y2, h12, h1, h2, ⟨k1, hk1, hy1⟩, ⟨k2, hk2, hy2⟩⟩
    · left
      exact ⟨_, hmem k hk, by rw [← hshift]; exact hxk⟩
    · right
      exact ⟨y1, y2, h12, h1, h2, ⟨_, hmem k1 hk1, by rw [← hshift]; exact hy1⟩,
        ⟨_, hmem k2 hk2, by rw [← hshift]; exact hy2⟩⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.obj_clu
