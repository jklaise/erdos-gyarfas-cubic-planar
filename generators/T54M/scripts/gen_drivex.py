"""Generate Top/T54MDriveX.lean: chf_genX / chf_driveX = copies of chf_genW / chf_driveW with (1) link caps lc,
(2) Rule-5(b)-off flags r5 at 3-rows (T3W5 instead of T3Bd outside windows, given hr5), (3) the length bound 128
needed only when a window flag is set (agent T54M, Step 4)."""
import sys
L = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
gen = open(L + "T54MGen.lean").read()
drv = open(L + "T54MDrive.lean").read()


def grab(src, a, b):
    i = src.index(a)
    return src[i:src.index(b, i)]


def rep(s, old, new, count=1):
    n = s.count(old)
    if n != count:
        sys.exit("count %d != %d for %r" % (n, count, old[:90]))
    return s.replace(old, new)


g = grab(gen, "theorem chf_genW", "end Erdos64.Planar.Top.T54M")
g = rep(g, "theorem chf_genW", "theorem chf_genX")
g = rep(g, "    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (c : Cluster H (H.ρ.face d₀)) (sf o4 wn : List Bool)\n",
        "    (c : Cluster H (H.ρ.face d₀)) (sf o4 wn : List Bool) (lc : ℕ → ℚ) (r5 : List Bool)\n"
        "    (h128 : (∃ s, wn.getD s false = true) → H.ρ.faceLen (H.ρ.face d₀) ≤ 128)\n")
hsf = "    (hsf : ∀ i < c.T.path.length, sf.getD i false = true → lnk H (H.ρ.spoke c.d₀ i).symm = 0)\n"
g = rep(g, hsf, hsf + "    (hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ lc i)\n"
        "    (hr5 : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 3 → r5.getD j false = true →\n"
        "      ¬ R5bcond H (H.ρ.fdart c.d₀ j).symm)\n")
g = rep(g, "chf H c ≤ tabW c.T.rowSizes c.T.path.length sf o4 wn", "chf H c ≤ tabX c.T.rowSizes c.T.path.length sf o4 wn lc r5")
g = rep(g, "vBdW c.T.rowSizes c.T.path.length sf wn", "vBdL c.T.rowSizes c.T.path.length sf wn lc")
g = rep(g, "    unfold vBdW\n", "    unfold vBdL\n")
g = rep(g, "(own_win H d₀ hn h128 c hrow (i - 1) hs w1 w2 w3)", "(own_win H d₀ hn (h128 ⟨i - 1, hw⟩) c hrow (i - 1) hs w1 w2 w3)")
g = rep(g, "(own_win H d₀ hn h128 c hrow (i - 2) hs w1 w2 w3)", "(own_win H d₀ hn (h128 ⟨i - 2, hw⟩) c hrow (i - 2) hs w1 w2 w3)")
g = rep(g, "    rw [hA, hB] at h2\n    linarith", "    rw [hA, hB] at h2\n    have h2' := le_min h2 (hlc i hi')\n    linarith")
g = rep(g, "eBdW c.T.rowSizes c.T.path.length o4 wn", "eBdX c.T.rowSizes c.T.path.length o4 wn r5")
g = rep(g, "    unfold eBdW\n", "    unfold eBdX\n")
g = rep(g, "have hd := dir_T1W H _ _ hfe hn h128 e1 e2 e3", "have hd := dir_T1W H _ _ hfe hn (h128 ⟨k, hw⟩) e1 e2 e3")
g = rep(g, "have hd := dir_T3W H _ _ hfe hn h128 e1 e2 e3", "have hd := dir_T3W H _ _ hfe hn (h128 ⟨k - 2, hw⟩) e1 e2 e3")
old = """      · rw [if_neg ht, ← hDk]
        have h3' : H.ρ.faceLen (H.ρ.nbr D (j0 + 1)) = 3 := by rw [hLs, hs]; exact h3
        have := dir3_le H D hDL j0 h3'
        rw [hLD, hRs, hRk] at this
        exact this
"""
new = """      · rw [if_neg ht]
        have h3' : H.ρ.faceLen (H.ρ.nbr D (j0 + 1)) = 3 := by rw [hLs, hs]; exact h3
        by_cases h5r : r5.getD k false = true
        · rw [if_pos h5r, ← hDk]
          have hR := hr5 k hk' h3 h5r
          rw [← hDk] at hR
          have := T3_le_W5 (H.ρ.faceLen (H.ρ.face D)) (H.ρ.faceLen (H.ρ.nbr D j0))
            (H.ρ.faceLen (H.ρ.nbr D (j0 + 1 + 1))) _ _ hDL (S12.v4_le H (H.ρ.fdart D (j0 + 1)).symm) hR
          rw [hLD, hRs, hRk] at this
          rw [dir3_atN H D j0 h3', hRs]
          exact this
        · rw [if_neg h5r, ← hDk]
          have := dir3_le H D hDL j0 h3'
          rw [hLD, hRs, hRk] at this
          exact this
"""
g = rep(g, old, new)
g = rep(g, "  unfold tabW\n", "  unfold tabX\n")

d = grab(drv, "theorem chf_driveW", "end Erdos64.Planar.Top.T54M")
d = rep(d, "theorem chf_driveW", "theorem chf_driveX")
d = rep(d, "    (h128 : H.ρ.faceLen (H.ρ.face d₀) ≤ 128) (S : Set (ℕ × ℕ))", "    (S : Set (ℕ × ℕ))")
d = rep(d, "    (rs : List ℕ) (sf o4 wn w0 wk : List Bool) (u : ℚ)\n"
           "    (hdat : DatW (Tree.tdxKeyT k m) rs sf o4 wn w0 wk) (hfin : FinW rs sf o4 wn w0 wk u) :",
        "    (rs : List ℕ) (sf o4 wn w0 wk : List Bool) (lc : ℕ → ℚ) (r5 : List Bool) (u : ℚ)\n"
        "    (h128 : (∃ s, wn.getD s false = true) → H.ρ.faceLen (H.ρ.face d₀) ≤ 128)\n"
        "    (hlc : ∀ i < c.T.path.length, lnk H (H.ρ.spoke c.d₀ i).symm ≤ lc i)\n"
        "    (hr5 : ∀ j, j + 1 < c.T.path.length → c.T.rowSizes.getD j 0 = 3 → r5.getD j false = true →\n"
        "      ¬ R5bcond H (H.ρ.fdart c.d₀ j).symm)\n"
        "    (hdat : DatW (Tree.tdxKeyT k m) rs sf o4 wn w0 wk) (hfin : FinX rs sf o4 wn w0 wk lc r5 u) :")
d = rep(d, "  have hgen := chf_genW H d₀ hn h128 c sf o4 wn hp hrow hsf hO hwn",
        "  have hgen := chf_genX H d₀ hn c sf o4 wn lc r5 h128 hp hrow hsf hlc hr5 hO hwn")
d = rep(d, "  have htab : ∀ x y : ℕ, tabW c.T.rowSizes c.T.path.length sf o4 wn x y =\n"
           "      tabW rs (rs.length + 1) sf o4 wn x y := by",
        "  have htab : ∀ x y : ℕ, tabX c.T.rowSizes c.T.path.length sf o4 wn lc r5 x y =\n"
        "      tabX rs (rs.length + 1) sf o4 wn lc r5 x y := by")
d = rep(d, "    apply win_ends_c H d₀ hn h128 c hrow s hs3 a2 a3 a4", "    apply win_ends_c H d₀ hn (h128 ⟨s, hw⟩) c hrow s hs3 a2 a3 a4")
d = rep(d, "  unfold FinW at hfin", "  unfold FinX at hfin")

head = '''/-
Erdős Problem 64 for cubic planar graphs: the driver with link caps, Rule-5(b)-off flags at 3-rows, and the
length bound 128 only for windows (agent T54M, 2026-12-03). Generated by `fullproof/lean/T54M/scripts/gen_drivex.py`:
`chf_genX` and `chf_driveX` are copies of `chf_genW` and `chf_driveW` with these three changes.
-/
module

public import Erdos64.Planar.Top.T54MLink

/-!
# The driver X

`chf_genX`, `chf_driveX`: as `chf_genW`, `chf_driveW`, with
* a cap `lc i` on the link at the spoke `i` (`hlc`, as in `chf_genL`);
* flags `r5` at 3-rows: where `r5[k]` is set (and `k` is not in a window), Rule 5(b) is off at the row (`hr5`) and
  its direct amount is at most `T3W5` instead of `T3Bd` (`T3_le_W5`);
* the bound `|f| ≤ 128` only when some window flag is set (`h128`): with no window the driver holds at every length
  `≥ 11` (used for I-72).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The bound at the path edge `k` with the Rule-5(b)-off flags. -/
def eBdX (rs : List ℕ) (p : ℕ) (o4 wn r5 : List Bool) (x0 xk k : ℕ) : ℚ :=
  if rs.getD k 0 = 3 then
    (if triW wn k = true then T3W (bSz rs p x0 xk k) (eSz rs p xk (k + 1))
      else if r5.getD k false = true then T3W5 (bSz rs p x0 xk k) (eSz rs p xk (k + 1))
      else T3Bd (bSz rs p x0 xk k) (eSz rs p xk (k + 1)))
  else if rs.getD k 0 = 5 then d5Bd (bSz rs p x0 xk k) (eSz rs p xk (k + 1)) (o4.getD k false)
  else 0

/-- The bound of `chf` with link caps and Rule-5(b)-off flags. -/
def tabX (rs : List ℕ) (p : ℕ) (sf o4 wn : List Bool) (lc : ℕ → ℚ) (r5 : List Bool) (x0 xk : ℕ) : ℚ :=
  ((List.range p).map (vBdL rs p sf wn lc x0 xk)).sum + ((List.range (p - 1)).map (eBdX rs p o4 wn r5 x0 xk)).sum

/-- The finite check of the driver X. -/
def FinX (rs : List ℕ) (sf o4 wn w0 wk : List Bool) (lc : ℕ → ℚ) (r5 : List Bool) (u : ℚ) : Prop :=
  ∀ a < 9, ∀ b < 9, AllowW rs wn w0 wk (a + 3) (b + 3) →
    tabX rs (rs.length + 1) sf o4 wn lc r5 (a + 3) (b + 3) ≤ u

instance (rs : List ℕ) (sf o4 wn w0 wk : List Bool) (lc : ℕ → ℚ) (r5 : List Bool) (u : ℚ) :
    Decidable (FinX rs sf o4 wn w0 wk lc r5 u) := by
  unfold FinX
  infer_instance

/-! ### The general bound X (copy of `chf_genW`) -/

/-- **The general bound X.** -/
'''
mid = '''
/-! ### The driver X (copy of `chf_driveW`) -/

/-- **The driver X.** -/
'''
tail = '''
end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.chf_genX
#print axioms Erdos64.Planar.Top.T54M.chf_driveX
'''
out = head + g.rstrip() + "\n" + mid + d.rstrip() + "\n" + tail
open(L + "T54MDriveX.lean", "w").write(out)
print(len(out.splitlines()), "lines")
