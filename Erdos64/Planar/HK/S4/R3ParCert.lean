/-
Erdős Problem 64 for cubic planar graphs: R3 certificates with the PAR leaf (agent R3P, definitions only).
-/
module

public import Erdos64.Planar.HK.S4.R3Cert

/-!
# R3 certificates with PAR: Boolean part

`RPCert` wraps `RCert` (`R3Cert.lean`, unchanged): a subtree `r c` is an `RCert` checked by `chkR`, the nodes `node`
and `nodeR` are the nodes of `RCert`, and the new leaf `par` is the bond-parity rule PAR of `HK/S3/RefutePar.lean`:

* three faces `a`, `b`, `c` of the pair, pairwise distinct (`parDist`: `distinctChk`, or a label of one face that is
  not on the other, complete face, as `dlDist`);
* a bond: a union edge on `a` and `b`, one on `a` and `c`, one on `b` and `c` (`edgeHas` at given positions);
* a union cycle (`parCycChk`: edge witnesses with free f-positions, as `t1fCheck`, length at least `3`) whose first
  edge is the bond edge of `a` and `b`, and that misses an end of each of the two other bond edges.

So the cycle contains exactly one bond edge, which PAR forbids. The soundness is in `R3ParSound.lean`.
`RPRun`, `rpRunChk` and `r3CoverAtP` are the run, the run check and the P-disjoint cover at one face length with two
run lists (plain `RRun` runs and `RPRun` runs).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3

/-- Two faces of the pair are distinct: by `distinctChk`, or by a label of one face that is not on the other
(complete) face (`dlDist`, either direction, position `k`). -/
def parDist (P : Pair) (st : State) (i j k : ℕ) : Bool :=
  distinctChk P i j || dlDist P st i j k || dlDist P st j i k

/-- A union cycle with one edge witness per edge (free f-positions, `edgeOKf`), of length at least `3`. -/
def parCycChk (P : Pair) (st : State) (w : T1Witness) : Bool :=
  decide (3 ≤ w.cyc.length) && decide w.cyc.Nodup && (w.edges.length == w.cyc.length) &&
    (List.range w.cyc.length).all (fun q =>
      edgeOKf P st (w.cyc.getD q 0) (w.cyc.getD ((q + 1) % w.cyc.length) 0) (w.edges.getD q (0, 0)))

/-- The PAR check. A bond edge is `(x, y, position on the first face, position on the second face)`. The cycle
starts with the bond edge of `a` and `b`; it misses an end of the bond edge of `a` and `c` and an end of the bond
edge of `b` and `c`. -/
def parChk (P : Pair) (st : State) (a b c kab kac kbc : ℕ) (eab eac ebc : ℕ × ℕ × ℕ × ℕ)
    (w : T1Witness) : Bool :=
  parDist P st a b kab && parDist P st a c kac && parDist P st b c kbc &&
    edgeHas P st eab.1 eab.2.1 a eab.2.2.1 && edgeHas P st eab.1 eab.2.1 b eab.2.2.2 &&
    edgeHas P st eac.1 eac.2.1 a eac.2.2.1 && edgeHas P st eac.1 eac.2.1 c eac.2.2.2 &&
    edgeHas P st ebc.1 ebc.2.1 b ebc.2.2.1 && edgeHas P st ebc.1 ebc.2.1 c ebc.2.2.2 &&
    parCycChk P st w && (w.cyc.take 2 == [eab.1, eab.2.1]) &&
    (!w.cyc.contains eac.1 || !w.cyc.contains eac.2.1) &&
    (!w.cyc.contains ebc.1 || !w.cyc.contains ebc.2.1)

/-- R3 certificates with the PAR leaf: `RCert` subtrees, the two node kinds, and `par`. -/
inductive RPCert where
  | r (c : RCert) : RPCert
  | node (ch : List RPCert) : RPCert
  | nodeR (i : ℕ) (ch : List RPCert) : RPCert
  | par (a b c kab kac kbc : ℕ) (eab eac ebc : ℕ × ℕ × ℕ × ℕ) (w : T1Witness) : RPCert

mutual
/-- The tree check of an `RPCert` (the nodes as in `chkR`). -/
def chkRP (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) : RPCert → Bool
  | .r c => chkR ac P nc depth st c
  | .node ch =>
    match P.order[depth]? with
    | none => false
    | some sv =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) &&
        chkKidsRP ac P nc depth st sv (ctcCandsN P st nc sv depth) ch
  | .nodeR i ch =>
    match P.order[depth]?, (faceList P)[i]? with
    | some sv, some F =>
      decide (sv.1 = 1 ∧ sv.2 < P.n1 ∨ sv.1 = 2 ∧ sv.2 < P.n2) &&
        !((st.map Prod.fst).contains sv) && ctcROK P st sv i &&
        chkKidsRP ac P nc depth st sv (ctcCandsR P st sv.1 depth F) ch
    | _, _ => false
  | .par a b c kab kac kbc eab eac ebc w => parChk P st a b c kab kac kbc eab eac ebc w

/-- The children of a node: one per candidate label, in order. -/
def chkKidsRP (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (depth : ℕ) (st : State) (sv : ℕ × ℕ) :
    List ℕ → List RPCert → Bool
  | [], [] => true
  | ℓ :: ls, c :: cs => chkRP ac P nc (depth + 1) ((sv, ℓ) :: st) c && chkKidsRP ac P nc depth st sv ls cs
  | _, _ => false
end

/-- The check of a whole `RPCert` for the placement of `P`: the no-contact list and the tree. -/
def chkTopRP (ac : Bool) (P : Pair) (nc : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : RPCert) : Bool :=
  ctcNcOK P nc && chkRP ac P nc 0 (initState P) c

/-- One R3 run with an `RPCert` tree. -/
structure RPRun where
  o : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  nc : List ((ℕ × ℕ) × (ℕ × ℕ))
  tree : RPCert

/-- The check of one `RPRun` of the ordered key pair `(k1, k2)` at the face length `n`. -/
def rpRunChk (k1 k2 n : ℕ) (r : RPRun) : Bool :=
  chkTopRP true (pairOf (tdxT1 k1 r.o) (tdxT2 k2 r.o) n r.a r.order) r.nc r.tree

/-- The P-disjoint cover at the length `n` by two run lists. -/
def r3CoverAtP (k1 k2 n : ℕ) (runs : List RRun) (runsP : List RPRun) : Bool :=
  (List.range 4).all fun o =>
    (List.range n).all fun a =>
      !(decide (tdxM k1 ≤ a) && decide (a + tdxM k2 ≤ n)) || runs.any (fun r => r.o == o && r.a == a) ||
        runsP.any (fun r => r.o == o && r.a == a)

theorem r3CoverAtP_spec {k1 k2 n : ℕ} {runs : List RRun} {runsP : List RPRun}
    (h : r3CoverAtP k1 k2 n runs runsP = true) (o : ℕ) (ho : o < 4) (a : ℕ) (ha1 : tdxM k1 ≤ a)
    (ha2 : a + tdxM k2 ≤ n) (han : a < n) :
    (∃ r ∈ runs, r.o = o ∧ r.a = a) ∨ (∃ r ∈ runsP, r.o = o ∧ r.a = a) := by
  unfold r3CoverAtP at h
  have h1 := List.all_eq_true.1 h o (List.mem_range.2 ho)
  have h2 := List.all_eq_true.1 h1 a (List.mem_range.2 han)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ((h2 | h2) | ⟨r, hr, hro, hra⟩) | ⟨r, hr, hro, hra⟩
  · omega
  · omega
  · exact Or.inl ⟨r, hr, hro, hra⟩
  · exact Or.inr ⟨r, hr, hro, hra⟩

end Erdos64.Planar.HK.S3.Tree

end
