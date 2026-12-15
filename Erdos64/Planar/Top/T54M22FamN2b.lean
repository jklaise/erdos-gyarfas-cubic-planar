/-
Erdős Problem 64 for cubic planar graphs: the blocks of the FAM objects at a rebased dart (agent T54M, 2026-12-10;
second version: T54M22FamN2 failed in round et).
-/
module

public import Erdos64.Planar.Top.T54M22FamN

/-!
# Blocks of the FAM objects

At the dart `D2 = fdart D (r0 + t)`:
* `nbr_rebase`: `nbr D2 j = nbr D (r0 + a)` when `(t + j) % 17 = a % 17`.
* `obj_face`: a face object at the position `a` gives a block at `s = (a + 17 - t) % 17` with `p = 2`, value
  `getW w a - 2`, and its path on `nbr D2 s`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem nbr_rebase (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (r0 t j a : ℕ)
    (h : (t + j) % 17 = a % 17) : H.ρ.nbr (H.ρ.fdart D (r0 + t)) j = H.ρ.nbr D (r0 + a) := by
  rw [R10F.Arr17C.nbr_fdart, ← nbr_mod17 H D hf (j + (r0 + t)), ← nbr_mod17 H D hf (r0 + a)]
  congr 1
  omega

theorem face_rebase (H : HK.HKData G) (D : G.Dart) (x : ℕ) :
    H.ρ.face (H.ρ.fdart D x) = H.ρ.face D := H.ρ.face_fdart D x

/-- **The block of a face object.** -/
theorem obj_face (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 17) (r0 w : ℕ)
    (hW : WordOK H D r0 w) (t a : ℕ) (ht : t < 17) (hk : R10F.Arr17C.known w a = true) :
    ∃ b : FaceBlock V, b.OK H (H.ρ.fdart D (r0 + t)) ∧ b.s = (a + 17 - t) % 17 ∧ b.p = 2 ∧
      b.W.length - b.p = getW w a - 2 ∧
      ∀ x ∈ b.W, ∃ k ∈ List.range' b.s (b.p - 1), x ∈ H.ρ.faceVerts (H.ρ.nbr (H.ρ.fdart D (r0 + t)) k) := by
  obtain ⟨ha, hlen⟩ := hW a hk
  have hnb : H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17) = H.ρ.nbr D (r0 + a) :=
    nbr_rebase H D hf r0 t _ a (by omega)
  have hn : H.ρ.nbr (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17) ∉ H.exc := by
    rw [hnb]
    refine H.normal_of_faceLen_le ?_
    rw [hlen]
    have := getW_le w a
    omega
  obtain ⟨hok, hl, hv⟩ := faceBlk H (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17) hn
  refine ⟨_, hok, rfl, rfl, ?_, fun x hx => ⟨(a + 17 - t) % 17, by simp, hv x hx⟩⟩
  show (facePath H (H.ρ.fdart D (r0 + t)) ((a + 17 - t) % 17)).length - 2 = getW w a - 2
  rw [hl, hnb, hlen]

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.obj_face
