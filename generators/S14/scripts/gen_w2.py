"""S14: generate the (a,3,b) cluster constructors for W2: faces A (edge 0, length a), T (edge 1, 3), B (edge 2,
length b) of the dart d0 of f. (9,3,6) = hk19, (6,3,9) = hk19.mirror. Writes Top/S14W2.lean."""
import itertools

def gen(name, a, b, T, phi, darts, A_is_first_type_face):
    # vertex descriptors: (canon_expr, onf_index or None, {face: pos})
    V = []
    def q(i):
        return "H.ρ.fvert d₀ %d" % i
    # path vertices q0..q3 with memberships
    qm = {0: {"A": 1}, 1: {"A": 0, "T": 1}, 2: {"T": 0, "B": 1}, 3: {"B": 0}}
    verts = {}
    for i in range(4):
        verts["q%d" % i] = (q(i), i, qm[i])
    verts["w"] = ("H.ρ.fvert dm 2", None, {"T": 2, "A": a - 1, "B": 2})
    verts["wp"] = ("H.ρ.fvert dB 3", None, {"A": a - 2, "B": 3})
    for i in range(2, a - 2):
        verts["A%d" % i] = ("H.ρ.fvert dA %d" % i, None, {"A": i})
    for j in range(4, b):
        verts["B%d" % j] = ("H.ρ.fvert dB %d" % j, None, {"B": j})
    # equation canon = fvert dF p, as a term
    def eq_to(vn, F):
        ce, fi, mem = verts[vn]
        p = mem[F]
        d = {"A": "dA", "B": "dB", "T": "dm"}[F]
        if ce == "H.ρ.fvert %s %d" % (d, p):
            return "rfl"
        tbl = {("q0", "A"): "g1.symm", ("q1", "A"): "g0.symm", ("q1", "T"): "h1.symm", ("q2", "T"): "h0.symm",
               ("q2", "B"): "k1.symm", ("q3", "B"): "k0.symm", ("w", "A"): "hapA.symm", ("w", "B"): "hapB.symm",
               ("wp", "A"): "hwp.symm"}
        return tbl[(vn, F)]
    lenv = {"A": ("dA", a, "hlenA"), "B": ("dB", b, "hlenB"), "T": ("dm", 3, "hlen")}
    names = list(verts)
    facts = []
    for u, v in itertools.combinations(names, 2):
        cu, fu, mu = verts[u]
        cv, fv, mv = verts[v]
        nm = "ne_%s_%s" % (u, v)
        if fu is not None and fv is not None:
            pf = "hq%d%d" % (min(fu, fv), max(fu, fv))
            if fu > fv:
                pf += ".symm"
        elif fu is not None:
            pf = "(ne_of_not_mem %s_notf (H.ρ.fvert_mem_faceVerts_ex d₀ %d)).symm" % (v, fu)
        elif fv is not None:
            pf = "ne_of_not_mem %s_notf (H.ρ.fvert_mem_faceVerts_ex d₀ %d)" % (u, fv)
        else:
            common = [F for F in ("A", "B", "T") if F in mu and F in mv]
            if common:
                F = common[0]
                d, L, hl = lenv[F]
                pf = ("fun h => ne_fvert (H := H) %s %d %s (i := %d) (j := %d) (by norm_num) (by norm_num) (by norm_num) "
                      "((%s).symm.trans (h.trans (%s)))") % (d, L, hl, mu[F], mv[F], eq_to(u, F), eq_to(v, F))
            else:
                # one only in A, other only in B
                if "A" in mu:
                    ua, vb = u, v
                else:
                    ua, vb = v, u
                pa = verts[ua][2]["A"]
                pb = verts[vb][2]["B"]
                core = ("by\n    intro h\n    rcases hcvAB _ (H.ρ.fvert_mem_faceVerts_ex dB %d) (h ▸ H.ρ.fvert_mem_faceVerts_ex dA %d) with e | e\n"
                        "    · exact ne_fvert (H := H) dB %d hlenB (i := %d) (j := 2) (by norm_num) (by norm_num) (by norm_num) (e.trans hapB.symm)\n"
                        "    · exact ne_fvert (H := H) dB %d hlenB (i := %d) (j := 3) (by norm_num) (by norm_num) (by norm_num) e") % (pb, pa, b, pb, b, pb)
                # core : fvert dA pa ≠ fvert dB pb  (h : fvert dA pa = fvert dB pb)
                if ua == u:
                    pf = core
                else:
                    pf = "Ne.symm %s" % core
        facts.append((nm, cu, cv, pf))
    out = []
    out.append("theorem %s (H : HK.HKData G) (d₀ : G.Dart) (hf4 : 4 ≤ H.ρ.faceLen (H.ρ.face d₀))" % name)
    out.append("    (hA : H.ρ.faceLen (H.ρ.nbr d₀ 0) = %d) (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 3)" % a)
    out.append("    (hB : H.ρ.faceLen (H.ρ.nbr d₀ 2) = %d) :" % b)
    out.append("    ∃ c : Cluster H (H.ρ.face d₀), H.ρ.nbr d₀ 0 ∈ c.faceSet ∧ H.ρ.nbr d₀ 1 ∈ c.faceSet ∧")
    out.append("      H.ρ.nbr d₀ 2 ∈ c.faceSet := by")
    out.append("""  obtain ⟨dA, hdA⟩ : ∃ dA : G.Dart, dA = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 1).symm := ⟨_, rfl⟩
  obtain ⟨dB, hdB⟩ : ∃ dB : G.Dart, dB = (H.ρ.fdart d₀ 2).symm := ⟨_, rfl⟩
  have hfA : H.ρ.nbr d₀ 0 = H.ρ.face dA := by rw [hdA]; rfl
  have hfm : H.ρ.nbr d₀ 1 = H.ρ.face dm := by rw [hdm]; rfl
  have hfB : H.ρ.nbr d₀ 2 = H.ρ.face dB := by rw [hdB]; rfl
  have hlenA : H.ρ.faceLen (H.ρ.face dA) = AA := by rw [← hfA]; exact hA
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 3 := by rw [← hfm]; exact h3
  have hlenB : H.ρ.faceLen (H.ρ.face dB) = BB := by rw [← hfB]; exact hB
  have g0 : H.ρ.fvert dA 0 = H.ρ.fvert d₀ 1 := by rw [hdA]; exact H.ρ.fvert_symm_zero d₀ 0
  have g1 : H.ρ.fvert dA 1 = H.ρ.fvert d₀ 0 := by rw [hdA]; exact H.ρ.fvert_symm_one d₀ 0
  have h0 : H.ρ.fvert dm 0 = H.ρ.fvert d₀ 2 := by rw [hdm]; exact H.ρ.fvert_symm_zero d₀ 1
  have h1 : H.ρ.fvert dm 1 = H.ρ.fvert d₀ 1 := by rw [hdm]; exact H.ρ.fvert_symm_one d₀ 1
  have k0 : H.ρ.fvert dB 0 = H.ρ.fvert d₀ 3 := by rw [hdB]; exact H.ρ.fvert_symm_zero d₀ 2
  have k1 : H.ρ.fvert dB 1 = H.ρ.fvert d₀ 2 := by rw [hdB]; exact H.ρ.fvert_symm_one d₀ 2""".replace("AA", str(a)).replace("BB", str(b)))
    for i, j in itertools.combinations(range(4), 2):
        out.append("  have hq%d%d : H.ρ.fvert d₀ %d ≠ H.ρ.fvert d₀ %d :=\n    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)" % (i, j, i, j))
    for F, d, k in (("A", "dA", 0), ("", "dm", 1), ("B", "dB", 2)):
        out.append("""  have hne%s : H.ρ.face d₀ ≠ H.ρ.face %s := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ %d)
    rw [H.ρ.face_fdart] at h
    rw [hd%s]
    exact h""" % (F, d, k, "m" if F == "" else F))
    out.append("""  have hapA : H.ρ.fvert dA %d = H.ρ.fvert dm 2 := by
    have e1 : H.ρ.fvert dA %d = (H.ρ.spoke d₀ 1).snd := by
      rw [hdA]
      show (H.ρ.fdart (H.ρ.fdart d₀ 0).symm %d).fst = _
      rw [S12.fdart_symm_last H d₀ 0 %d hA]
      rfl
    have e2 : H.ρ.fvert dm 2 = (H.ρ.spoke d₀ 1).snd := by
      rw [hdm]
      exact H.ρ.fvert_symm_two d₀ 1
    rw [e1, e2]""" % (a - 1, a - 1, a - 1, a - 1))
    out.append("""  have hapB : H.ρ.fvert dB 2 = H.ρ.fvert dm 2 := by
    have e2 : H.ρ.fvert dB 2 = (H.ρ.spoke d₀ 2).snd := by
      rw [hdB]; exact H.ρ.fvert_symm_two d₀ 2
    have hface_e : H.ρ.face (H.ρ.spoke d₀ 2).symm = H.ρ.face dm := by
      rw [hdm]; exact H.ρ.face_spoke_succ_symm d₀ H.cubic 1
    obtain ⟨j, hj, hje⟩ := H.ρ.exists_fdart_eq dm hface_e
    rw [hlen] at hj
    have hsnd : H.ρ.fvert dm (j + 1) = H.ρ.fvert d₀ 2 := by
      have h : (H.ρ.fdart dm j).snd = (H.ρ.spoke d₀ 2).symm.snd :=
        congrArg (fun e : G.Dart => e.snd) hje
      rw [H.ρ.snd_fdart] at h
      rw [h, ← H.ρ.fst_spoke d₀ 2]
      rfl
    have hfst : H.ρ.fvert dm j = (H.ρ.spoke d₀ 2).snd :=
      congrArg (fun e : G.Dart => e.fst) hje
    interval_cases j
    · exact absurd (h1.symm.trans hsnd) hq12
    · exact absurd (hsnd.trans h0.symm)
        (ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num))
    · rw [e2, hfst]""")
    # common vertex lemmas
    for F, d, k, hl, L in (("A", "dA", 0, "hlenA", a), ("m", "dm", 1, "hlen", 3), ("B", "dB", 2, "hlenB", b)):
        out.append("""  have hcv%s : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face %s) →
      x = H.ρ.fvert d₀ %d ∨ x = H.ρ.fvert d₀ %d := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart d₀ %d) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart d₀ %d).symm ∉ H.exc := by
      right
      rw [← hd%s]
      exact H.normal_of_faceLen_le (by rw [%s]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ %d)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ %d).symm) := by
      rw [← hd%s]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart d₀ %d) hn hx1 hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact H.ρ.snd_fdart d₀ %d)""" % (F, d, k, k + 1, k, k, F, hl, k, k, F, k, k))
    # not on f
    def notf(vn, F, p):
        d, L, hl = lenv[F]
        cv = {"A": "hcvA", "B": "hcvB", "T": "hcvm"}[F]
        # the two f-vertices of F and their positions
        fpos = {"A": [(0, 1), (1, 0)], "B": [(2, 1), (3, 0)], "T": [(1, 1), (2, 0)]}[F]
        # hcv gives x = q_lo ∨ x = q_hi ; q_lo at position, q_hi at position
        lo, hi = fpos[0][0], fpos[1][0]
        plo = [pp for (qq, pp) in fpos if qq == lo][0]
        phi_ = [pp for (qq, pp) in fpos if qq == hi][0]
        eqlo = eq_to("q%d" % lo, F)
        eqhi = eq_to("q%d" % hi, F)
        ce = verts[vn][0]
        # canonical expression may not be fvert dF p; use membership of fvert dF p and eq
        e = eq_to(vn, F)
        return """  have %s_notf : %s ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hz
    have hz' : H.ρ.fvert %s %d ∈ H.ρ.faceVerts (H.ρ.face d₀) := %s
    rcases %s _ hz' (H.ρ.fvert_mem_faceVerts_ex %s %d) with h | h
    · exact ne_fvert (H := H) %s %d %s (i := %d) (j := %d) (by norm_num) (by norm_num) (by norm_num) (h.trans (%s))
    · exact ne_fvert (H := H) %s %d %s (i := %d) (j := %d) (by norm_num) (by norm_num) (by norm_num) (h.trans (%s))""" % (
            vn, ce, d, p, ("hz" if e == "rfl" else "(%s) ▸ hz" % e), cv, d, p, d, L, hl, p, plo, eqlo, d, L, hl, p, phi_, eqhi)
    out.append(notf("w", "T", 2))
    for vn in names:
        if vn.startswith("A"):
            out.append(notf(vn, "A", verts[vn][2]["A"]))
        if vn.startswith("B"):
            out.append(notf(vn, "B", verts[vn][2]["B"]))
    out.append(notf("Bw3", "B", 3).replace("Bw3_notf : H.ρ.fvert dB 3", "wp_notf : H.ρ.fvert dB 3") if False else
               notf("wp", "B", 3))
    # w' : A_{a-2} = B_3 by adj_three at w
    out.append("""  have hwp : H.ρ.fvert dA %d = H.ρ.fvert dB 3 := by
    have a1 : G.Adj (H.ρ.fvert dm 2) (H.ρ.fvert d₀ 1) := by
      have h := H.ρ.adj_fvert_succ dm 1
      rw [h1] at h
      exact h.symm
    have a2 : G.Adj (H.ρ.fvert dm 2) (H.ρ.fvert d₀ 2) := by
      have h := H.ρ.adj_fvert_succ dm 2
      rw [show H.ρ.fvert dm (2 + 1) = H.ρ.fvert d₀ 2 from (H.ρ.fvert_add_len dm 3 hlen 0).trans h0] at h
      exact h
    have a3 : G.Adj (H.ρ.fvert dm 2) (H.ρ.fvert dB 3) := by
      have h := H.ρ.adj_fvert_succ dB 2
      rw [hapB] at h
      exact h
    have a4 : G.Adj (H.ρ.fvert dm 2) (H.ρ.fvert dA %d) := by
      have h := H.ρ.adj_fvert_succ dA %d
      rw [show H.ρ.fvert dA (%d + 1) = H.ρ.fvert dm 2 from hapA] at h
      exact h.symm
    have hA_notf : H.ρ.fvert dA %d ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
      intro hz
      rcases hcvA _ hz (H.ρ.fvert_mem_faceVerts_ex dA %d) with h | h
      · exact ne_fvert (H := H) dA %d hlenA (i := %d) (j := 1) (by norm_num) (by norm_num) (by norm_num) (h.trans g1.symm)
      · exact ne_fvert (H := H) dA %d hlenA (i := %d) (j := 0) (by norm_num) (by norm_num) (by norm_num) (h.trans g0.symm)
    rcases HK.S2.adj_three H.cubic a1 a2 a3 hq12 (ne_of_not_mem wp_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)).symm
        (ne_of_not_mem wp_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)).symm a4 with h | h | h
    · exact absurd (h ▸ H.ρ.fvert_mem_faceVerts_ex d₀ 1) hA_notf
    · exact absurd (h ▸ H.ρ.fvert_mem_faceVerts_ex d₀ 2) hA_notf
    · exact h""" % (a - 2, a - 2, a - 2, a - 2, a - 2, a - 2, a, a - 2, a, a - 2))
    # the shared dart and hcvAB
    out.append("""  have hdart : (H.ρ.fdart dB 2).symm = H.ρ.fdart dA %d := by
    apply SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
    · change (H.ρ.fdart dB 2).snd = H.ρ.fvert dA %d
      rw [H.ρ.snd_fdart]
      exact hwp.symm
    · change H.ρ.fvert dB 2 = (H.ρ.fdart dA %d).snd
      rw [H.ρ.snd_fdart, show %d + 1 = %d from rfl, hapA, hapB]
  have hcvAB : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face dB) → x ∈ H.ρ.faceVerts (H.ρ.face dA) →
      x = H.ρ.fvert dm 2 ∨ x = H.ρ.fvert dB 3 := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart dB 2) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart dB 2).symm ∉ H.exc := by
      left
      rw [H.ρ.face_fdart]
      exact H.normal_of_faceLen_le (by rw [hlenB]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart dB 2)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart dB 2).symm) := by
      rw [hdart, H.ρ.face_fdart]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart dB 2) hn hx1 hx2 with h | h
    · exact Or.inl (h.trans hapB)
    · exact Or.inr (by rw [h, H.ρ.snd_fdart])""" % (a - 2, a - 2, a - 2, a - 2, a - 1))
    for nm, cu, cv, pf in facts:
        out.append("  have %s : %s ≠ %s := %s" % (nm, cu, cv, pf))
    # cluster
    phis = ", ".join(verts[x][0] for x in phi)
    out.append("  refine ⟨{ T := %s" % T)
    if T == "hk19":
        out.append("            mem := by simp [orientedTypes, typeList]")
    else:
        out.append("            mem := List.mem_append.2 (Or.inr (List.mem_map.2 ⟨hk19, by simp [typeList], rfl⟩))")
    out.append("            d₀ := d₀")
    out.append("            face_d₀ := rfl")
    out.append("            φ := ![%s]" % phis)
    out.append("            inj := ?_")
    out.append("            path_eq := ?_")
    dnm = {"A": "dA", "B": "dB", "T": "dm"}
    out.append("            dart := ![%s]" % ", ".join((dnm[F] if sh == 0 else "H.ρ.fdart %s %d" % (dnm[F], sh)) for _, (F, sh) in darts))
    out.append("            dart_face_ne := ?_")
    out.append("            dart_len := ?_")
    out.append("            dart_vert := ?_ }, ?_, ?_, ?_⟩")
    out.append("  · intro i j hij")
    out.append("    fin_cases i <;> fin_cases j")
    fnames = set(nm for nm, _, _, _ in facts)
    nv = len(phi)
    for i in range(nv):
        for j in range(nv):
            if i == j:
                out.append("    · rfl")
            else:
                u, v = phi[i], phi[j]
                if "ne_%s_%s" % (u, v) in fnames:
                    out.append("    · exact absurd hij ne_%s_%s" % (u, v))
                else:
                    assert "ne_%s_%s" % (v, u) in fnames, (u, v)
                    out.append("    · exact absurd hij ne_%s_%s.symm" % (v, u))
    out.append("  · intro i")
    out.append("    fin_cases i <;> rfl")
    # dart_face_ne
    out.append("  · intro m")
    out.append("    fin_cases m")
    for dd, (F, sh) in darts:
        dname = {"A": "dA", "B": "dB", "T": "dm"}[F]
        hn = {"A": "hneA", "B": "hneB", "T": "hne"}[F]
        if sh == 0:
            out.append("    · change H.ρ.face %s ≠ H.ρ.face d₀" % dname)
            out.append("      exact %s.symm" % hn)
        else:
            out.append("    · change H.ρ.face (H.ρ.fdart %s %d) ≠ H.ρ.face d₀" % (dname, sh))
            out.append("      rw [H.ρ.face_fdart]")
            out.append("      exact %s.symm" % hn)
    # dart_len
    out.append("  · intro m")
    out.append("    fin_cases m")
    for dd, (F, sh) in darts:
        dname = {"A": "dA", "B": "dB", "T": "dm"}[F]
        hl = lenv[F][2]
        if sh == 0:
            out.append("    · change H.ρ.faceLen (H.ρ.face %s) = _" % dname)
            out.append("      rw [%s]" % hl)
            out.append("      rfl")
        else:
            out.append("    · change H.ρ.faceLen (H.ρ.face (H.ρ.fdart %s %d)) = _" % (dname, sh))
            out.append("      rw [H.ρ.face_fdart, %s]" % hl)
            out.append("      rfl")
    # dart_vert: for each face m, position i: fvert (dart) i = φ (face[m][i])
    out.append("  · intro m i")
    out.append("    fin_cases m")
    return out, verts, facts


def finish(out, verts, facts, a, b, T, phi, darts, faces, faceidx):
    lens = {"A": a, "B": b, "T": 3}
    dn = {"A": "dA", "B": "dB", "T": "dm"}
    hl = {"A": "hlenA", "B": "hlenB", "T": "hlen"}
    def eq_to(vn, F):
        ce, fi, mem = verts[vn]
        p = mem[F]
        if ce == "H.ρ.fvert %s %d" % (dn[F], p):
            return "rfl"
        tbl = {("q0", "A"): "g1.symm", ("q1", "A"): "g0.symm", ("q1", "T"): "h1.symm", ("q2", "T"): "h0.symm",
               ("q2", "B"): "k1.symm", ("q3", "B"): "k0.symm", ("w", "A"): "hapA.symm", ("w", "B"): "hapB.symm",
               ("wp", "A"): "hwp.symm"}
        return tbl[(vn, F)]
    for m, (dd, (F, sh)) in enumerate(darts):
        L = lens[F]
        out.append("    · fin_cases i")
        for i, tv in enumerate(faces[m]):
            vn = phi[tv]
            p = verts[vn][2][F]
            assert p == (i + sh) % L, (m, i, vn, p, sh, L)
            canon = verts[vn][0]
            e = eq_to(vn, F)
            back = "rfl" if e == "rfl" else "(%s).symm" % e
            dart = dn[F] if sh == 0 else "(H.ρ.fdart %s %d)" % (dn[F], sh)
            out.append("      · change H.ρ.fvert %s %d = %s" % (dart, i, canon))
            if sh == 0:
                out.append("        exact %s" % back)
            elif i + sh < L:
                out.append("        exact (H.ρ.fvert_fdart %s %d %d).trans %s" % (dn[F], sh, i, back))
            else:
                out.append("        exact (H.ρ.fvert_fdart %s %d %d).trans ((H.ρ.fvert_add_len %s %d %s %d).trans %s)" % (
                    dn[F], sh, i, dn[F], L, hl[F], i + sh - L, back))
    # memberships: nbr d0 0 (A), nbr d0 1 (T), nbr d0 2 (B)
    for F, hf in (("A", "hfA"), ("T", "hfm"), ("B", "hfB")):
        m = faceidx[F]
        dd, (FF, sh) = darts[m]
        assert FF == F
        dart = dn[F] if sh == 0 else "H.ρ.fdart %s %d" % (dn[F], sh)
        out.append("  · rw [%s, Cluster.mem_faceSet_iff]" % hf)
        out.append("    refine ⟨⟨%d, by show %d < %s.faces.length; decide⟩, ?_⟩" % (m, m, T))
        out.append("    change H.ρ.face (%s) = H.ρ.face %s" % (dart, dn[F]))
        if sh == 0:
            out.append("    rfl")
        else:
            out.append("    exact H.ρ.face_fdart %s %d" % (dn[F], sh))
    return out

def build(name, a, b, T, phi, darts, faces, faceidx):
    out, verts, facts = gen(name, a, b, T, phi, darts, None)
    out = finish(out, verts, facts, a, b, T, phi, darts, faces, faceidx)
    return "\n".join(out)

# hk19 = (9,3,6): A = 9-face, B = 6-face
phi19 = ["q0", "q1", "q2", "q3", "w", "wp", "A6", "A5", "A4", "A3", "A2", "B5", "B4"]
faces19 = [[10, 9, 8, 7, 6, 5, 4, 1, 0], [4, 2, 1], [4, 5, 12, 11, 3, 2]]
darts19 = [("x", ("A", 2)), ("x", ("T", 2)), ("x", ("B", 2))]
s1 = build("exists_cluster_nine_three_six", 9, 6, "hk19", phi19, darts19, faces19, {"A": 0, "T": 1, "B": 2})
# hk19.mirror = (6,3,9): A = 6-face, B = 9-face
phi19m = ["q3", "q2", "q1", "q0", "w", "wp", "B4", "B5", "B6", "B7", "B8", "A2", "A3"]
faces19m = [[0, 1, 4, 5, 6, 7, 8, 9, 10], [1, 2, 4], [2, 3, 11, 12, 5, 4]]
darts19m = [("x", ("B", 0)), ("x", ("T", 0)), ("x", ("A", 0))]
s2 = build("exists_cluster_six_three_nine", 6, 9, "hk19.mirror", phi19m, darts19m, faces19m, {"A": 2, "T": 1, "B": 0})
head = '''/-
Erdős Problem 64 for cubic planar graphs: the window W2 at length 14, clusters (9,3,6) and (6,3,9) (agent S14,
2026-12-02). Generated by `fullproof/lean/S14/scripts/gen_w2.py`.
-/
module

public import Erdos64.Planar.Top.S14W1

/-!
# Window W2: a 9-face next to an end 3-row

A face `A` (length `a`), a 3-face `T` and a face `B` (length `b`) adjacent to `f` across three consecutive edges form
a cluster of type `(9,3,6)` (`hk19`, `a = 9`, `b = 6`) or `(6,3,9)` (`hk19.mirror`). The apex `w` of `T` is the last
vertex of `A` and the third vertex of `B`; `A` and `B` share the edge from `w` to its third neighbour (`adj_three`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

'''
tail = '''

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.exists_cluster_nine_three_six
#print axioms Erdos64.Planar.Top.S14.exists_cluster_six_three_nine
'''
body = head + "set_option maxHeartbeats 1000000 in\n/-- A 9-face, a 3-face and a 6-face across the edges `0, 1, 2` of `f`: a cluster of type `(9,3,6)`. -/\n" + s1 + \
    "\n\nset_option maxHeartbeats 1000000 in\n/-- A 6-face, a 3-face and a 9-face across the edges `0, 1, 2` of `f`: a cluster of type `(6,3,9)`. -/\n" + s2 + tail
open("/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/S14W2.lean", "w").write(body)
print(len(body.split("\n")), "lines")
