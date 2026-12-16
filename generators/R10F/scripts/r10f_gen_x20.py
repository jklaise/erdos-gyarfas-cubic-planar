"""Generate Top/R10FX20Cl2.lean (first output R10FX20Cl.lean failed: npos20_inj Decidable) (hk11 into hk20, as a cluster) from Top/R10FX15Cl.lean (hk02 into hk15).

hk20 is hk15 with the last face a 6-face; hk11 is hk02 with a 6-face. Label map hk20 -> hk11:
2->0, 3->1, 4->2, 6->3, 7->6, 12->4, 13->5; new labels 0, 1, 5, 8, 9, 10, 11 (as in hk15).
F of hk11 = [3,6,5,4,2,1]: label 2 at F pos 4, 4 at pos 3, 5 at pos 2, 6 at pos 1.
Every replacement checks its count. Agent R10F, 2026-12-10.
"""
import sys

TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
src = open(TOP + "R10FX15Cl.lean").read()


def rep(s, old, new, count=1):
    n = s.count(old)
    if n != count:
        sys.exit("count %d != %d for: %r" % (n, count, old[:120]))
    return s.replace(old, new)


NP = "[0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0]"
s = src

# header and statement
i0 = s.index("/-- **`hk02 ⊂ hk15`, as a cluster.** -/")
pre_open = s[:i0]
s = s[i0:]
s = rep(s, "/-- **`hk02 ⊂ hk15`, as a cluster.** -/", "/-- **`hk11 ⊂ hk20`, as a cluster.** -/")
s = rep(s, "theorem r10f_x15_cl", "theorem r10f_x20_cl")
s = rep(s, "Tree.tdxKeyT 2 false", "Tree.tdxKeyT 11 false")
s = rep(s, "Tree.tdxKeyT 15 false", "Tree.tdxKeyT 20 false", s.count("Tree.tdxKeyT 15 false"))
s = rep(s, "have hn6 : c.T.n = 6 := by rw [hT]; decide", "have hn7 : c.T.n = 7 := by rw [hT]; decide")
s = rep(s, "hn6", "hn7", s.count("hn6"))
s = rep(s, "have hv6 : v < 6 := by omega", "have hv7 : v < 7 := by omega", 2)
s = rep(s, "have L1 : (c.T.faces.getD 1 []).length = 5", "have L1 : (c.T.faces.getD 1 []).length = 6")
s = rep(s, "have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5", "have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 6")
# darts
s = rep(s, """  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 0""", """  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 5 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 5 0""")
s = rep(s, """  have hS : H.ρ.fdart (c.dart ⟨1, m1⟩) 3 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 3 1""", """  have hS : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 4 1""")
s = rep(s, "have p1 : H.ρ.fdart (c.dart ⟨1, m1⟩) (4 + 1) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0",
        "have p1 : H.ρ.fdart (c.dart ⟨1, m1⟩) (5 + 1) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0")
s = rep(s, "have h := k19_rot_fdart_symm H (c.dart ⟨1, m1⟩) 4", "have h := k19_rot_fdart_symm H (c.dart ⟨1, m1⟩) 5")
# off2 / off4 / off5
o2s = s.index("  have off2 :")
o4e = s.index("  -- `f`: its vertices and its normality")
blk = s[o2s:o4e]
assert blk.count("have off2") == 1 and blk.count("have off4") == 1, blk


def offblk(name, pos):
    return ("""  have %s : H.ρ.fvert (c.dart ⟨1, m1⟩) %d ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 %d 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 %d 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 %d 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 %d 1 (by omega) (by omega) (by rw [hT]; decide)))
""" % (name, pos, pos, pos, pos, pos))


newblk = ("  -- the type vertices 2, 4 and 5 are not on `X0` (all lie on `F` with 3, and are not adjacent to 3)\n"
          + offblk("off2", 4) + offblk("off4", 3) + offblk("off5", 2))
# keep the comment line before off2 out: find the comment line start
cs = s.rindex("  --", 0, o2s)
s = s[:cs] + newblk + s[o4e:]
# vv2, hFn
s = rep(s, """  have vv2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 = H.ρ.fvert c.d₀ 2 := by
    show (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).fst = _""", """  have vv2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 = H.ρ.fvert c.d₀ 2 := by
    show (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).fst = _""")
# c2..c6
s = rep(s, """  have c2 : c.φ ⟨2, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 :=
    (fvert_tv_nat c 1 m1 3 ⟨2, by omega⟩ 2 rfl (by rw [hT]; decide)).symm""",
        """  have c2 : c.φ ⟨2, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 4 :=
    (fvert_tv_nat c 1 m1 4 ⟨2, by omega⟩ 2 rfl (by rw [hT]; decide)).symm""")
s = rep(s, """  have c4 : c.φ ⟨4, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 2 :=
    (fvert_tv_nat c 1 m1 2 ⟨4, by omega⟩ 4 rfl (by rw [hT]; decide)).symm
  have c5 : c.φ ⟨5, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 :=
    (fvert_tv_nat c 1 m1 1 ⟨5, by omega⟩ 5 rfl (by rw [hT]; decide)).symm""",
        """  have c4 : c.φ ⟨4, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 :=
    (fvert_tv_nat c 1 m1 3 ⟨4, by omega⟩ 4 rfl (by rw [hT]; decide)).symm
  have c5 : c.φ ⟨5, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 2 :=
    (fvert_tv_nat c 1 m1 2 ⟨5, by omega⟩ 5 rfl (by rw [hT]; decide)).symm
  have c6 : c.φ ⟨6, by omega⟩ = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 :=
    (fvert_tv_nat c 1 m1 1 ⟨6, by omega⟩ 6 rfl (by rw [hT]; decide)).symm""")
# hq for every vertex of F
s = rep(s, """  have hq : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) := by
    intro h""", """  have hq : ∀ j, H.ρ.fvert (c.dart ⟨1, m1⟩) j ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 2) := by
    intro j h""")
s = rep(s, """      rw [← h, ← hFn]
      exact H.ρ.fvert_mem_faceVerts_ex _ 2""", """      rw [← h, ← hFn]
      exact H.ρ.fvert_mem_faceVerts_ex _ j""")
# hw0
s = rep(s, """    · rw [c4]
      exact hq
    · rw [c5, ← e0]
      exact onE 0""", """    · rw [c4]
      exact hq 3
    · rw [c5]
      exact hq 2
    · rw [c6, ← e0]
      exact onE 0""")
# hno
s = rep(s, NP, "npos20", s.count(NP))
s = rep(s, "rw [show (Tree.tdxKeyT 20 false).n = 13 from by decide] at ha", "rw [show (Tree.tdxKeyT 20 false).n = 14 from by decide] at ha")
s = rep(s, "exact npos19_ok a ha hna ha0", "exact npos20_ok a ha hna ha0")
s = rep(s, """    · exact hoff _ (by rw [c4]; exact off4)
    · exact hpE 0 (by norm_num) _ (e0.trans c5.symm)""", """    · exact hoff _ (by rw [c4]; exact off4)
    · exact hoff _ (by rw [c5]; exact off5)
    · exact hpE 0 (by norm_num) _ (e0.trans c6.symm)""")
# tables
s = rep(s, "sinv19", "sinv20", s.count("sinv19"))
s = rep(s, "pinv19", "pinv20", s.count("pinv19"))
s = rep(s, "rr19", "rr20", s.count("rr19"))
s = rep(s, "obtain ⟨s13, s4, s5, s03, s19, sl0, sl1, spath, spath2⟩ := x15_shape",
        "obtain ⟨s14, s4, s5, s03, s19, spath⟩ := x20_shape")
s = rep(s, "rw [s13] at ha", "rw [s14] at ha", s.count("rw [s13] at ha"))
s = rep(s, "npos19_ok", "npos20_ok", s.count("npos19_ok"))
s = rep(s, "npos19_inj", "npos20_inj", s.count("npos19_inj"))
s = rep(s, "have nw : ∀ l, c.T.n ≤ sinv20.getD l c.T.n ↔ 6 ≤ sinv20.getD l 6",
        "have nw : ∀ l, c.T.n ≤ sinv20.getD l c.T.n ↔ 7 ≤ sinv20.getD l 7")
s = rep(s, "have so : ∀ l k, sinv20.getD l 6 = k → sinv20.getD l c.T.n = k",
        "have so : ∀ l k, sinv20.getD l 7 = k → sinv20.getD l c.T.n = k")
s = rep(s, "have O7 : phiI c sinv20 NEWV 7 = c.φ ⟨5, by omega⟩ := phiI_old c sinv20 NEWV 7 _ (so 7 5 (by decide))",
        "have O7 : phiI c sinv20 NEWV 7 = c.φ ⟨6, by omega⟩ := phiI_old c sinv20 NEWV 7 _ (so 7 6 (by decide))")
s = rep(s, "rw [show labOf (Tree.tdxKeyT 20 false) 1 5 = 7 from by decide, O7, c5, ← e0,",
        "rw [show labOf (Tree.tdxKeyT 20 false) 1 5 = 7 from by decide, O7, c6, ← e0,")
s = rep(s, "x15_mem", "x20_mem", s.count("x15_mem"))
s = rep(s, "x15_sinj", "x20_sinj", s.count("x15_sinj"))
s = rep(s, "x15_hold", "x20_hold", s.count("x15_hold"))
s = rep(s, "  -- the extension to `hk15`", "  -- the extension to `hk20`")
s = rep(s, "#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_x15_cl", "#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_x20_cl")
for bad in ["15 false", "hk15", "sinv19", "x15", "hn6", "hv6", "c5.symm", "npos19"]:
    if bad in s and bad not in ("hk15",):
        sys.exit("left: " + bad)

hdr = '''/-
Erdős Problem 64 for cubic planar graphs: the extension `hk11 ⊂ hk20` as a cluster (agent R10F, 2026-12-10). The
construction of T54M's `k2f_x15` (`T54M19Ext.lean`, via `R10FX15Cl.lean`) for the type `hk11 = (3,6)` in place of
`hk02 = (3,5)`: a key-11 cluster (plain) with a 9-face before its path and a 3-face before that lies in a cluster of
type `hk20 = (3,9,3,6)` whose face set contains these two faces. Generated by
`fullproof/lean/R10F/scripts/r10f_gen_x20.py`. Used for the MAX record (class 0, pattern 33).
-/
module

public import Erdos64.Planar.Top.T54M19Ext

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max17

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The relabelling `hk11 ⊂ hk20` (plain) -/

def sinv20 : List ℕ := [100, 101, 0, 1, 2, 105, 3, 6, 108, 109, 110, 111, 4, 5]
def pinv20 : List ℕ := [100, 101, 0, 1]
def rr20 : List ℕ := [0, 0, 0, 0]
/-- The positions on `X0` of the new labels other than `0` (labels of `hk20`). -/
def npos20 : List ℕ := [0, 3, 0, 0, 0, 4, 0, 0, 8, 7, 6, 5, 0, 0]

theorem x20_mem : Tree.tdxKeyT 20 false ∈ orientedTypes := tdx_keyT_mem_f (by norm_num) (by norm_num)

theorem x20_sinj : ∀ a < (Tree.tdxKeyT 20 false).n, ∀ b < (Tree.tdxKeyT 20 false).n,
    sinv20.getD a (Tree.tdxKeyT 11 false).n < (Tree.tdxKeyT 11 false).n →
    sinv20.getD a (Tree.tdxKeyT 11 false).n = sinv20.getD b (Tree.tdxKeyT 11 false).n → a = b := by
  decide +kernel

theorem x20_hold : ∀ m' < (Tree.tdxKeyT 20 false).faces.length,
    pinv20.getD m' (Tree.tdxKeyT 11 false).faces.length < (Tree.tdxKeyT 11 false).faces.length →
      faceLenOf (Tree.tdxKeyT 20 false) m' =
          faceLenOf (Tree.tdxKeyT 11 false) (pinv20.getD m' (Tree.tdxKeyT 11 false).faces.length) ∧
        ∀ i < faceLenOf (Tree.tdxKeyT 20 false) m',
          (L72.tv (Tree.tdxKeyT 11 false) (pinv20.getD m' (Tree.tdxKeyT 11 false).faces.length)
            (i + rr20.getD m' 0)).map Fin.val =
            some (sinv20.getD (labOf (Tree.tdxKeyT 20 false) m' i) (Tree.tdxKeyT 11 false).n) := by
  decide +kernel

theorem x20_shape : (Tree.tdxKeyT 20 false).n = 14 ∧ (Tree.tdxKeyT 20 false).faces.length = 4 ∧
    (Tree.tdxKeyT 20 false).path.length = 5 ∧ faceLenOf (Tree.tdxKeyT 20 false) 0 = 3 ∧
    faceLenOf (Tree.tdxKeyT 20 false) 1 = 9 ∧ (∀ i < 5, pathLab (Tree.tdxKeyT 20 false) i = i) := by
  decide +kernel

theorem npos20_ok : ∀ a < 14, 7 ≤ sinv20.getD a 7 → a ≠ 0 → 3 ≤ npos20.getD a 0 ∧ npos20.getD a 0 < 9 := by
  decide +kernel

theorem npos20_inj : ∀ a < 14, ∀ b < 14, 7 ≤ sinv20.getD a 7 → 7 ≤ sinv20.getD b 7 → a ≠ 0 → b ≠ 0 →
    npos20.getD a 0 = npos20.getD b 0 → a = b := by
  have h : ∀ a < 14, ∀ b < 14, 7 ≤ sinv20.getD a 7 → 7 ≤ sinv20.getD b 7 →
      npos20.getD a 0 = npos20.getD b 0 → a = b := by
    decide +kernel
  exact fun a ha b hb h1 h2 _ _ h5 => h a ha b hb h1 h2 h5

'''
tail_ax = '''#print axioms Erdos64.Planar.Top.R10F.Max17.x20_sinj
#print axioms Erdos64.Planar.Top.R10F.Max17.x20_hold
#print axioms Erdos64.Planar.Top.R10F.Max17.x20_shape
#print axioms Erdos64.Planar.Top.R10F.Max17.npos20_ok
#print axioms Erdos64.Planar.Top.R10F.Max17.npos20_inj
'''
out = hdr + s + tail_ax
open(TOP + "R10FX20Cl2.lean", "w").write(out)
print("written", len(out.split("\n")), "lines")
