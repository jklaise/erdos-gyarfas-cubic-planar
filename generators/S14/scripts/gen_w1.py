"""S14: generate the (6,3) and (3,6) cluster constructors from the (5,3) and (3,5) templates (read only)."""
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S14/wd/"
src53 = open(W + "src53.txt").read()
src35 = open(W + "src35.txt").read()
def rep(t, a, b, n=1):
    assert t.count(a) == n, (t.count(a), a[:80])
    return t.replace(a, b)
# ---------- (6,3) ----------
t = src53
t = rep(t, "theorem exists_cluster_five_three", "theorem exists_cluster_six_three")
t = rep(t, "(h5 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 5)", "(h6 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 6)")
t = rep(t, "have hlenF : H.ρ.faceLen (H.ρ.face dF) = 5 := by rw [← hfF]; exact h5",
        "have hlenF : H.ρ.faceLen (H.ρ.face dF) = 6 := by rw [← hfF]; exact h6")
t = rep(t, "have hapex : H.ρ.fvert dF 4 = H.ρ.fvert dm 2 := by\n    have e1 : H.ρ.fvert dF 4 = (H.ρ.spoke d₀ 1).snd := by",
        "have hapex : H.ρ.fvert dF 5 = H.ρ.fvert dm 2 := by\n    have e1 : H.ρ.fvert dF 5 = (H.ρ.spoke d₀ 1).snd := by")
t = rep(t, "show (H.ρ.fdart (H.ρ.fdart d₀ 0).symm 4).fst = _\n      rw [fdart_symm_last H d₀ 0 4 h5]",
        "show (H.ρ.fdart (H.ρ.fdart d₀ 0).symm 5).fst = _\n      rw [S12.fdart_symm_last H d₀ 0 5 h6]")
t = t.replace("ne_fvert (H := H) dF 5 hlenF", "ne_fvert (H := H) dF 6 hlenF")
hb3 = """  have hb3_notf : H.ρ.fvert dF 3 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv0 _ hb (H.ρ.fvert_mem_faceVerts_ex dF 3) with h | h
    · exact ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num) (h.trans g1.symm)
    · exact ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num) (h.trans g0.symm)
"""
t = rep(t, hb3, hb3 + hb3.replace("hb3_notf", "hb4_notf").replace("dF 3", "dF 4"))
eb32 = """  have eb32 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
"""
add = "".join("  have eb4%d : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ %d :=\n    ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ %d)\n" % (j, j, j) for j in range(3))
t = rep(t, eb32, eb32 + add)
eb23 = """  have eb23 : H.ρ.fvert dF 2 ≠ H.ρ.fvert dF 3 :=
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
"""
t = rep(t, eb23, eb23 + """  have ezb4 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 4 := fun h =>
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have eb24 : H.ρ.fvert dF 2 ≠ H.ρ.fvert dF 4 :=
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
  have eb34 : H.ρ.fvert dF 3 ≠ H.ρ.fvert dF 4 :=
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
""")
t = rep(t, "T := hk02.mirror", "T := hk11.mirror")
t = rep(t, "⟨hk02, by simp [typeList], rfl⟩", "⟨hk11, by simp [typeList], rfl⟩")
t = rep(t, """              H.ρ.fvert dF 2, H.ρ.fvert dF 3]""", """              H.ρ.fvert dF 2, H.ρ.fvert dF 3, H.ρ.fvert dF 4]""")
last = """      | exact absurd hij eb23
      | exact absurd hij eb23.symm
"""
t = rep(t, last, last + "".join("      | exact absurd hij %s\n      | exact absurd hij %s.symm\n" % (x, x) for x in ("eb40", "eb41", "eb42", "ezb4", "eb24", "eb34")))
t = rep(t, """      · change H.ρ.fvert dF 4 = H.ρ.fvert dm 2
        exact hapex""", """      · change H.ρ.fvert dF 4 = H.ρ.fvert dF 4
        rfl
      · change H.ρ.fvert dF 5 = H.ρ.fvert dm 2
        exact hapex""")
t = t.replace("hk02.mirror.faces.length", "hk11.mirror.faces.length")
assert "hk02" not in t and "h5" not in t, [l for l in t.split("\n") if "hk02" in l or "h5" in l][:5]
src63 = t
# ---------- (3,6) ----------
u = src35
u = rep(u, "theorem exists_cluster_three_five (H : HKData G)", "theorem exists_cluster_three_six (H : HK.HKData G)")
u = rep(u, """    (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 3) (h5 : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 5) :
    ∃ c : Cluster H (H.ρ.face d₀), c.T = hk02 ∧
      c.faceSet = {H.ρ.nbr d₀ 0, H.ρ.nbr d₀ 1} := by""",
"""    (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 3) (h6 : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 6) :
    ∃ c : Cluster H (H.ρ.face d₀), H.ρ.nbr d₀ 0 ∈ c.faceSet ∧ H.ρ.nbr d₀ 1 ∈ c.faceSet := by""")
u = rep(u, "  rw [hfm] at h3 ⊢\n", "  rw [hfm] at h3\n")
u = rep(u, "  rw [hfF] at h5 ⊢\n", "  rw [hfF] at h6\n")
u = rep(u, "have hlenF : H.ρ.faceLen (H.ρ.face dF) = 5 := h5", "have hlenF : H.ρ.faceLen (H.ρ.face dF) = 6 := h6")
u = u.replace("ne_fvert (H := H) dF 5 hlenF", "ne_fvert (H := H) dF 6 hlenF")
hb4 = """  have hb4_notf : H.ρ.fvert dF 4 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv1 _ hb (H.ρ.fvert_mem_faceVerts_ex dF 4) with h | h
    · exact ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
        (h.trans g1.symm)
    · exact ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
        (h.trans g0.symm)
"""
u = rep(u, hb4, hb4 + hb4.replace("hb4_notf", "hb5_notf").replace("dF 4", "dF 5"))
eb42 = """  have eb42 : H.ρ.fvert dF 4 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hb4_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
"""
u = rep(u, eb42, eb42 + "".join("  have eb5%d : H.ρ.fvert dF 5 ≠ H.ρ.fvert d₀ %d :=\n    ne_of_not_mem hb5_notf (H.ρ.fvert_mem_faceVerts_ex d₀ %d)\n" % (j, j, j) for j in range(3)))
eb43 = """  have eb43 : H.ρ.fvert dF 4 ≠ H.ρ.fvert dF 3 :=
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
"""
u = rep(u, eb43, eb43 + """  have ezb5 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 5 := fun h =>
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have eb53 : H.ρ.fvert dF 5 ≠ H.ρ.fvert dF 3 :=
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
  have eb54 : H.ρ.fvert dF 5 ≠ H.ρ.fvert dF 4 :=
    ne_fvert (H := H) dF 6 hlenF (by norm_num) (by norm_num) (by norm_num)
""")
u = rep(u, "  refine ⟨{ T := hk02\n", "  refine ⟨{ T := hk11\n")
u = rep(u, """              H.ρ.fvert dF 4, H.ρ.fvert dF 3]""", """              H.ρ.fvert dF 5, H.ρ.fvert dF 4, H.ρ.fvert dF 3]""")
u = rep(u, "dart_vert := ?_ }, rfl, ?_⟩", "dart_vert := ?_ }, ?_, ?_⟩")
last = """      | exact absurd hij eb43
      | exact absurd hij eb43.symm
"""
u = rep(u, last, last + "".join("      | exact absurd hij %s\n      | exact absurd hij %s.symm\n" % (x, x) for x in ("eb50", "eb51", "eb52", "ezb5", "eb53", "eb54")))
u = rep(u, """      · change H.ρ.fvert (H.ρ.fdart dF 2) 3 = H.ρ.fvert d₀ 2
        exact (H.ρ.fvert_fdart dF 2 3).trans ((H.ρ.fvert_add_len dF 5 hlenF 0).trans g0)
      · change H.ρ.fvert (H.ρ.fdart dF 2) 4 = H.ρ.fvert d₀ 1
        exact (H.ρ.fvert_fdart dF 2 4).trans ((H.ρ.fvert_add_len dF 5 hlenF 1).trans g1)""",
"""      · change H.ρ.fvert (H.ρ.fdart dF 2) 3 = H.ρ.fvert dF 5
        exact H.ρ.fvert_fdart dF 2 3
      · change H.ρ.fvert (H.ρ.fdart dF 2) 4 = H.ρ.fvert d₀ 2
        exact (H.ρ.fvert_fdart dF 2 4).trans ((H.ρ.fvert_add_len dF 6 hlenF 0).trans g0)
      · change H.ρ.fvert (H.ρ.fdart dF 2) 5 = H.ρ.fvert d₀ 1
        exact (H.ρ.fvert_fdart dF 2 5).trans ((H.ρ.fvert_add_len dF 6 hlenF 1).trans g1)""")
i0 = u.index("  · ext g\n")
u = u[:i0] + """  · rw [hfm, Cluster.mem_faceSet_iff]
    refine ⟨⟨0, by show 0 < hk11.faces.length; decide⟩, ?_⟩
    change H.ρ.face (H.ρ.fdart dm 2) = H.ρ.face dm
    exact H.ρ.face_fdart dm 2
  · rw [hfF, Cluster.mem_faceSet_iff]
    refine ⟨⟨1, by show 1 < hk11.faces.length; decide⟩, ?_⟩
    change H.ρ.face (H.ρ.fdart dF 2) = H.ρ.face dF
    exact H.ρ.face_fdart dF 2
"""
bad = [l for l in u.split("\n") if "hk02" in l or "h5" in l or "dF 5 hlenF" in l]
assert not bad, bad[:5]
src36 = u
head = '''/-
Erdős Problem 64 for cubic planar graphs: the window W1 at length 14, clusters (6,3) and (3,6) (agent S14,
2026-12-02). The two constructors are generated by `fullproof/lean/S14/scripts/gen_w1.py` from
`S12.exists_cluster_five_three` and `HK.S3.exists_cluster_three_five` (5 -> 6).
-/
module

public import Erdos64.Planar.Top.S14Chf14

/-!
# Window W1: a 6-face next to an end 3-row

* `exists_cluster_six_three`, `exists_cluster_three_six`: a 6-face and a 3-face adjacent to `f` across two
  consecutive edges form a cluster of type `(6,3)` (`hk11.mirror`) or `(3,6)` (`hk11`).
* `attr_via`: if a cluster `c1` of `f` contains a 3- or 5-face across a dart of `f` that touches the path of
  `c ∈ Π_f`, then `F(c1) ⊆ F(c)`, given the pairs at the length of `f` for the key of `c`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Attribution through a cluster.** -/
theorem attr_via (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (c1 : Cluster H f) (d : G.Dart) (hdf : H.ρ.face d = f) (hd1 : H.ρ.face d.symm ∈ c1.faceSet)
    (h35 : H.ρ.faceLen (H.ρ.face d.symm) = 3 ∨ H.ρ.faceLen (H.ρ.face d.symm) = 5)
    (hv : d.fst ∈ c.pathVerts ∨ d.snd ∈ c.pathVerts) : c1.faceSet ⊆ c.faceSet := by
  obtain ⟨Y, hY, hsub⟩ := exists_mem_piF H _ c1
  obtain ⟨i, hi, hdi⟩ := Tree.m2_core Y (by omega) hdf (hsub hd1) h35
  have hY0 : d.fst ∈ Y.pathVerts := by
    have e : d.fst = H.ρ.fvert Y.d₀ i := congrArg (fun x : G.Dart => x.fst) hdi
    rw [e]
    exact S12.fvert_mem_pathVerts Y i (by omega)
  have hY1 : d.snd ∈ Y.pathVerts := by
    have e : d.snd = (H.ρ.fdart Y.d₀ i).snd := congrArg (fun x : G.Dart => x.snd) hdi
    rw [e, H.ρ.snd_fdart]
    exact S12.fvert_mem_pathVerts Y (i + 1) hi
  obtain ⟨kY, hk1, hk36, mY, hTY⟩ := Tree.tdx_type_cases Y.T Y.mem
  have hcv := hcov Y kY mY hTY hk1 hk36
  rcases hv with hv | hv
  · rw [brg_bridge_S H n S hS hL c Y hc hY _ hv hY0 kc kY mc mY hT hTY hcv]
    exact hsub
  · rw [brg_bridge_S H n S hS hL c Y hc hY _ hv hY1 kc kY mc mY hT hTY hcv]
    exact hsub

/-- A 6-face and a 3-face adjacent to `f` across its consecutive edges `0` and `1` form a cluster of the type
`(6,3)` (the mirror of `(3,6)`). -/
'''
tail = '''

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.attr_via
#print axioms Erdos64.Planar.Top.S14.exists_cluster_six_three
#print axioms Erdos64.Planar.Top.S14.exists_cluster_three_six
'''
body = head + src63 + "\n\n/-- A 3-face and a 6-face adjacent to `f` across its consecutive edges `0` and `1` form a cluster of the type\n`(3,6)`. -/\n" + src36 + tail
open("/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/S14W1.lean", "w").write(body)
print(len(body.split("\n")), "lines")
