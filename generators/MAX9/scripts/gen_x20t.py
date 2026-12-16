"""Generate Top/MX9X20T.lean (hk11.mirror into hk20.mirror, as a cluster) from R10F's Top/R10FX15tCl.lean
(hk02.mirror into hk15.mirror), agent MAX9, 2026-12-11. Model: R10F's scripts/r10f_gen_x20.py (plain case).

hk20 is hk15 with the last face a 6-face; hk11 is hk02 with a 6-face. The tables sinv20, pinv20, rr20 of R10F's
R10FX20Cl2 (namespace Max17) serve the mirror types too (mirroring keeps the labels and the alignment rr = 0).
hk11.mirror: F0 = [0,1,3], F1 = [1,2,4,5,6,3], path 2,1,0. The walk on X from E = v3 -> v2: q, 0, 3 (apex),
6 (F1 position 4), then the new labels 8..11 at positions 4..7 and 5 at position 8 (as for hk15.mirror).
Old vertices off X: 1 (F0 pos 1), 2, 4, 5 (F1 positions 1, 2, 3). Every replacement checks its count.
"""
import sys

TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
src = open(TOP + "R10FX15tCl.lean").read()


def rep(s, old, new, count=1):
    n = s.count(old)
    if n != count:
        sys.exit("count %d != %d for: %r" % (n, count, old[:140]))
    return s.replace(old, new)


NP = "[0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0]"
i0 = src.index("/-- **`hk02.mirror ⊂ hk15.mirror`, as a cluster.** -/")
s = src[i0:]
s = rep(s, "/-- **`hk02.mirror ⊂ hk15.mirror`, as a cluster.** -/", "/-- **`hk11.mirror ⊂ hk20.mirror`, as a cluster.** -/")
s = rep(s, "theorem r10f_x15t_cl", "theorem x20t_cl")
s = rep(s, "Tree.tdxKeyT 2 true", "Tree.tdxKeyT 11 true", s.count("Tree.tdxKeyT 2 true"))
s = rep(s, "Tree.tdxKeyT 15 true", "Tree.tdxKeyT 20 true", s.count("Tree.tdxKeyT 15 true"))
s = rep(s, "have hn6 : c.T.n = 6 := by rw [hT]; decide", "have hn7 : c.T.n = 7 := by rw [hT]; decide")
s = rep(s, "hn6", "hn7", s.count("hn6"))
s = rep(s, "have hv6 : v < 6 := by omega", "have hv7 : v < 7 := by omega", 2)
s = rep(s, "have L1 : (c.T.faces.getD 1 []).length = 5", "have L1 : (c.T.faces.getD 1 []).length = 6")
s = rep(s, "have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5", "have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 6")
# darts of F1 (the 6-face): the apex 3 is at position 5, the vertex 6 at position 4
s = rep(s, """  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 1""", """  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 5 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).symm :=
    L72.tdart_symm c 1 0 m1 m0 5 1""")
s = rep(s, "have rc : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4) = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by",
        "have rc : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 5) = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by")
s = rep(s, """  have rd : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 4 :=
    k19_rot_fdart_symm H _ 3""", """  have rd : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 5 :=
    k19_rot_fdart_symm H _ 4""")
s = rep(s, "have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by",
        "have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).symm := by")
s = rep(s, "have f2 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by",
        "have f2 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).symm := by")
s = rep(s, "have v3 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 3 = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 := by",
        "have v3 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 3 = H.ρ.fvert (c.dart ⟨1, m1⟩) 4 := by")
# the star at the apex 3 (position 5 of F1): neighbours 1 (F1 position 6 = 0), 0 (F0 position 3 = 0), 6
s = rep(s, """  -- the type vertex 3 (`t`) has the neighbours 1, 0, 5
  have nadj3 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 5 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 3 →
      x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 3 → ¬ G.Adj x (H.ρ.fvert (c.dart ⟨1, m1⟩) 4) := by
    intro x h0 h1 h2
    have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4)) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
      rw [← rd, H.ρ.rot_rot_rot H.cubic]
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 4) x ?_ ?_ ?_""",
        """  -- the type vertex 3 (`t`) has the neighbours 1, 0, 6
  have nadj3 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 6 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 3 →
      x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 4 → ¬ G.Adj x (H.ρ.fvert (c.dart ⟨1, m1⟩) 5) := by
    intro x h0 h1 h2
    have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 5)) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).symm := by
      rw [← rd, H.ρ.rot_rot_rot H.cubic]
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 5) x ?_ ?_ ?_""")
s = rep(s, """  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have e : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
      show (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).fst = _""", """  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 5 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have e : H.ρ.fvert (c.dart ⟨1, m1⟩) 5 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
      show (H.ρ.fdart (c.dart ⟨1, m1⟩) 5).fst = _""")
# off2 / off4 / off5
o2s = s.index("  have off2 :")
o4e = s.index("  -- `f`: its vertices")
cs = s.rindex("  --", 0, o2s)


def offblk(name, pos):
    return ("""  have %s : H.ρ.fvert (c.dart ⟨1, m1⟩) %d ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 %d 5 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 %d 6 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 %d 3 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 1 m1 m1 %d 4 (by omega) (by omega) (by rw [hT]; decide)))
""" % (name, pos, pos, pos, pos, pos))


newblk = ("  -- the type vertices 2, 4, 5 (positions 1, 2, 3 of `F`) are not on `X` (on `F` with `t`, not adjacent to "
          "`t`)\n" + offblk("off2", 1) + offblk("off4", 2) + offblk("off5", 3))
s = s[:cs] + newblk + s[o4e:]
# the old vertices: label 6 at F1 position 4
s = rep(s, """  have c5 : c.φ ⟨5, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 :=
    (fvert_tv_nat c 1 m1 3 ⟨5, by omega⟩ 5 rfl (by rw [hT]; decide)).symm""",
        """  have c5 : c.φ ⟨5, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 :=
    (fvert_tv_nat c 1 m1 3 ⟨5, by omega⟩ 5 rfl (by rw [hT]; decide)).symm
  have c6 : c.φ ⟨6, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 4 :=
    (fvert_tv_nat c 1 m1 4 ⟨6, by omega⟩ 6 rfl (by rw [hT]; decide)).symm""")
# hq for every vertex of F
s = rep(s, """  have hq : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ≠ H.ρ.fvert c.d₀ 4 := by
    intro h""", """  have hq : ∀ j, H.ρ.fvert (c.dart ⟨1, m1⟩) j ≠ H.ρ.fvert c.d₀ 4 := by
    intro j h""")
s = rep(s, """      rw [← h, ← hFn]
      exact H.ρ.fvert_mem_faceVerts_ex _ 2""", """      rw [← h, ← hFn]
      exact H.ρ.fvert_mem_faceVerts_ex _ j""")
# hw0
s = rep(s, """    · rw [c4]
      exact hq
    · rw [c5, ← v3]
      exact onE 3""", """    · rw [c4]
      exact hq 2
    · rw [c5]
      exact hq 3
    · rw [c6, ← v3]
      exact onE 3""")
# hno
s = rep(s, NP, "npos20t", s.count(NP))
s = rep(s, "rw [show (Tree.tdxKeyT 20 true).n = 13 from by decide] at ha",
        "rw [show (Tree.tdxKeyT 20 true).n = 14 from by decide] at ha")
s = rep(s, """    · exact hoff _ (by rw [c4]; exact off4)
    · exact hpE 3 (by norm_num) (by norm_num) _ (v3.trans c5.symm)""",
        """    · exact hoff _ (by rw [c4]; exact off4)
    · exact hoff _ (by rw [c5]; exact off5)
    · exact hpE 3 (by norm_num) (by norm_num) _ (v3.trans c6.symm)""")
# tables
s = rep(s, "sinv19", "Max17.sinv20", s.count("sinv19"))
s = rep(s, "pinv19", "Max17.pinv20", s.count("pinv19"))
s = rep(s, "rr19", "Max17.rr20", s.count("rr19"))
s = rep(s, "obtain ⟨s13, s4, s5, s03, s19, sl0, sl1, spath⟩ := x15t_shape",
        "obtain ⟨s14, s4, s5, s03, s19, sl0, sl1, spath⟩ := x20t_shape")
s = rep(s, "rw [s13] at ha", "rw [s14] at ha", s.count("rw [s13] at ha"))
s = rep(s, "npos15t_ok", "npos20t_ok", s.count("npos15t_ok"))
s = rep(s, "npos15t_inj", "npos20t_inj", s.count("npos15t_inj"))
s = rep(s, "have nw : ∀ l, c.T.n ≤ Max17.sinv20.getD l c.T.n ↔ 6 ≤ Max17.sinv20.getD l 6",
        "have nw : ∀ l, c.T.n ≤ Max17.sinv20.getD l c.T.n ↔ 7 ≤ Max17.sinv20.getD l 7")
s = rep(s, "have so : ∀ l k, Max17.sinv20.getD l 6 = k → Max17.sinv20.getD l c.T.n = k",
        "have so : ∀ l k, Max17.sinv20.getD l 7 = k → Max17.sinv20.getD l c.T.n = k")
s = rep(s, "have O7 : phiI c Max17.sinv20 NEWV 7 = c.φ ⟨5, by omega⟩ := phiI_old c Max17.sinv20 NEWV 7 _ (so 7 5 (by decide))",
        "have O7 : phiI c Max17.sinv20 NEWV 7 = c.φ ⟨6, by omega⟩ := phiI_old c Max17.sinv20 NEWV 7 _ (so 7 6 (by decide))")
s = rep(s, "rw [show labOf (Tree.tdxKeyT 20 true) 1 3 = 7 from by decide, O7, c5, ← v3]",
        "rw [show labOf (Tree.tdxKeyT 20 true) 1 3 = 7 from by decide, O7, c6, ← v3]")
s = rep(s, "x15t_mem", "x20t_mem", s.count("x15t_mem"))
s = rep(s, "x15t_sinj", "x20t_sinj", s.count("x15t_sinj"))
s = rep(s, "x15t_hold", "x20t_hold", s.count("x15t_hold"))
s = rep(s, "namespace Erdos64.Planar.Top.R10F.Max17", "namespace Erdos64.Planar.Top.R10F.Max9", s.count("namespace Erdos64.Planar.Top.R10F.Max17"))
s = rep(s, "end Erdos64.Planar.Top.R10F.Max17", "end Erdos64.Planar.Top.R10F.Max9")
s = rep(s, "#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_x15t_cl", "#print axioms Erdos64.Planar.Top.R10F.Max9.x20t_cl")
for bad in ["15 true", "2 true", "sinv19", "x15t", "hn6", "hv6", "c5.symm", "npos15t", "s13", "r10f_x15t"]:
    if bad in s:
        sys.exit("left: " + bad)

hdr = '''/-
Erdős Problem 64 for cubic planar graphs: the extension `hk11.mirror ⊂ hk20.mirror` as a cluster (agent MAX9,
2026-12-11). R10F's `r10f_x15t_cl` (`R10FX15tCl.lean`, T54M's `k2t_x15` construction without `c ∈ Π_f`) for the type
`hk11.mirror = (6,3)` in place of `hk02.mirror = (5,3)`: a key-11 cluster (mirror) with a 9-face after its path and a
3-face after that lies in a cluster of type `hk20.mirror = (6,3,9,3)` whose face set contains these two faces.
Generated by `fullproof/lean/MAX9/scripts/gen_x20t.py` (tables `sinv20`, `pinv20`, `rr20` of R10F's `R10FX20Cl2`).
Used for the MAX record (class 0, pattern 34).
-/
module

public import Erdos64.Planar.Top.T54M17X15Tb
public import Erdos64.Planar.Top.R10FX20Cl2

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The relabelling `hk11.mirror ⊂ hk20.mirror` -/

/-- The positions on `X` (from `E = v3 → v2`) of the new labels other than `0` (labels of `hk20.mirror`). -/
def npos20t : List ℕ := [0, 0, 0, 0, 0, 8, 0, 0, 4, 5, 6, 7, 0, 0]

theorem x20t_mem : Tree.tdxKeyT 20 true ∈ orientedTypes := tdx_keyT_mem_t (by norm_num) (by norm_num)

theorem x20t_sinj : ∀ a < (Tree.tdxKeyT 20 true).n, ∀ b < (Tree.tdxKeyT 20 true).n,
    Max17.sinv20.getD a (Tree.tdxKeyT 11 true).n < (Tree.tdxKeyT 11 true).n →
    Max17.sinv20.getD a (Tree.tdxKeyT 11 true).n = Max17.sinv20.getD b (Tree.tdxKeyT 11 true).n → a = b := by
  decide +kernel

theorem x20t_hold : ∀ m' < (Tree.tdxKeyT 20 true).faces.length,
    Max17.pinv20.getD m' (Tree.tdxKeyT 11 true).faces.length < (Tree.tdxKeyT 11 true).faces.length →
      faceLenOf (Tree.tdxKeyT 20 true) m' =
          faceLenOf (Tree.tdxKeyT 11 true) (Max17.pinv20.getD m' (Tree.tdxKeyT 11 true).faces.length) ∧
        ∀ i < faceLenOf (Tree.tdxKeyT 20 true) m',
          (L72.tv (Tree.tdxKeyT 11 true) (Max17.pinv20.getD m' (Tree.tdxKeyT 11 true).faces.length)
            (i + Max17.rr20.getD m' 0)).map Fin.val =
            some (Max17.sinv20.getD (labOf (Tree.tdxKeyT 20 true) m' i) (Tree.tdxKeyT 11 true).n) := by
  decide +kernel

theorem x20t_shape : (Tree.tdxKeyT 20 true).n = 14 ∧ (Tree.tdxKeyT 20 true).faces.length = 4 ∧
    (Tree.tdxKeyT 20 true).path.length = 5 ∧ faceLenOf (Tree.tdxKeyT 20 true) 0 = 3 ∧
    faceLenOf (Tree.tdxKeyT 20 true) 1 = 9 ∧
    (∀ i < 3, labOf (Tree.tdxKeyT 20 true) 0 i = [0, 1, 5].getD i 0) ∧
    (∀ i < 9, labOf (Tree.tdxKeyT 20 true) 1 i = [1, 2, 6, 7, 8, 9, 10, 11, 5].getD i 0) ∧
    (∀ i < 5, pathLab (Tree.tdxKeyT 20 true) i = [4, 3, 2, 1, 0].getD i 0) := by
  decide +kernel

theorem npos20t_ok : ∀ a < 14, 7 ≤ Max17.sinv20.getD a 7 → a ≠ 0 →
    (npos20t.getD a 0 = 0 ∨ 4 ≤ npos20t.getD a 0) ∧ npos20t.getD a 0 < 9 := by
  decide

theorem npos20t_inj : ∀ a < 14, ∀ b < 14, 7 ≤ Max17.sinv20.getD a 7 → 7 ≤ Max17.sinv20.getD b 7 → a ≠ 0 →
    b ≠ 0 → npos20t.getD a 0 = npos20t.getD b 0 → a = b := by
  have h : ∀ a < 14, ∀ b < 14, (7 ≤ Max17.sinv20.getD a 7 ∧ 7 ≤ Max17.sinv20.getD b 7 ∧ 0 < a ∧ 0 < b ∧
      npos20t.getD a 0 = npos20t.getD b 0) → a = b := by
    decide
  exact fun a ha b hb h1 h2 h3 h4 h5 =>
    h a ha b hb ⟨h1, h2, Nat.pos_of_ne_zero h3, Nat.pos_of_ne_zero h4, h5⟩

'''
tail_ax = '''#print axioms Erdos64.Planar.Top.R10F.Max9.x20t_sinj
#print axioms Erdos64.Planar.Top.R10F.Max9.x20t_hold
#print axioms Erdos64.Planar.Top.R10F.Max9.x20t_shape
#print axioms Erdos64.Planar.Top.R10F.Max9.npos20t_ok
#print axioms Erdos64.Planar.Top.R10F.Max9.npos20t_inj
'''
out = hdr + s + tail_ax
open(TOP + "MX9X20T.lean", "w").write(out)
print("written", len(out.split("\n")), "lines")
