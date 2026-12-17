# Notes on the printed proof of Heckman and Krakovski

These notes list the places where the printed argument of

> [HK13] C. C. Heckman and R. Krakovski, *Erdős–Gyárfás Conjecture for Cubic Planar Graphs*, Electron. J. Combin.
> 20(2) (2013), #P7,

is incomplete, or does not close as printed, as we found them while we formalized the proof in Lean 4 (this
repository). For each place they say how the formal proof handles it.

- **Not peer reviewed.** The notes come from the working notes of the formalization (2026-11-29 to 2026-12-15). No
  one outside the project has checked them.
- **The theorem is true.** The formal proof confirms the theorem of [HK13]: a 3-connected cubic planar graph has a
  cycle of length 2^k with 2 ≤ k ≤ 7 (`Erdos64.Planar.Top.Final.heckman_krakovski_vertex`,
  `Erdos64/Planar/Top/FinalHKVertex.lean`). The proof compiles, with only the standard axioms, in the development
  tree from which this repository was copied (2026-12-15); a clean build of the repository is in progress (see the
  `README.md` of the repository). Every item below is a statement about the printed argument only.
- Many items are small (misprints, steps left to the reader). They are listed so that a reader of the paper can find
  the place quickly.

## How to read the items

- **Classes.**
  - A: the argument does not close as printed; the conclusion does not follow from what is written, and a
    different argument or a new input is needed.
  - B: a statement is false or wrong as printed, but the proof survives with a corrected version.
  - C: a proof is omitted or only sketched ("similar", "by inspection", "routine", "clearly", "easily").
  - D: a misprint or a wrong citation with no effect on any value.
- **Place.** Section and lemma of [HK13]; "p." is the page of the journal PDF (PDF page N is journal page N);
  "text line" is the line number in a plain-text rendering of that PDF made with `pdftotext`. The rendering is not
  part of this repository, so the line numbers only help to find the passage (count about 54 lines per page). In the
  text rendering, stacked fractions and superscripts are lost; read the PDF for them.
- **Check.** "Re-read": the passage of the paper and our supporting notes were read again when this list was
  compiled (2026-12-01). "Located": the place was confirmed in the paper; the description comes from our working
  notes.
- **Formal proof.** Lean files are given relative to `Erdos64/Planar/`, with theorem names. The status is one of:
  - *follows*: the formal proof proves the printed statement along the lines of the printed proof, with the
    missing steps supplied;
  - *repairs*: the formal proof proves a corrected statement, or proves the statement that it needs by its own
    argument or by a computer-generated case analysis that the Lean kernel checks;
  - *another route*: the formal proof does not use the printed step (or lemma); it reaches the conclusion in another
    way;
  - *no effect*: a misprint or citation with no effect; nothing is needed.

  "Computer-generated" means: a program wrote the Lean data (trees of cases, certificates), and the Lean kernel checks
  it. The programs are in `generators/`; they are not part of the trusted base.
- **Terms.** Π_f is the family of clusters of the face f (Section 3 of [HK13]). In Lean a cluster type is numbered by
  a *key* 1 to 36, a numbering of the formalization (`HK/S3/TypeData.lean`), not the numbering of the items of
  Lemma 5.4; for example key 2 is (3,5), key 5 is (6,3,6), key 25 is (6^6 5^6 6), key 27 is (6^3 6, 6, 3).

## Summary

| Class | Items | follows | repairs | another route | no effect |
|---|---|---|---|---|---|
| A, does not close as printed | 14 | 0 | 4 | 10 | 0 |
| B, false statement, proof survives | 19 | 0 | 11 | 3 | 5 |
| C, proof omitted or sketched | 26 | 7 | 5 | 14 | 0 |
| D, misprints, no effect | 12 | 0 | 0 | 0 | 12 |
| total | 71 | 7 | 20 | 27 | 17 |

Item A8 was in class A in our first notes; on the later evidence given in the item it belongs to class C, and it is
counted there. Its ID is kept. An item with two statuses (for example "another route for one pair; repairs for
another pair") is counted under the first one. Many items group several printed places; the counts are counts of
items.

Where the formal proof leaves the printed route, the main changes are these. Faces of length 17 are closed with
certificates (A1). Faces of lengths 9, 10, 11, 18 and 19 are closed with integer programs whose rows are proved in
Lean (A5, A6, A9 to A12). The statements on pairs of clusters (Lemma 3.4) are proved pair of types by pair of types
with computer-generated case analyses, in place of Lemmas 3.2, 3.3 and 3.5 to 3.13 (A2, A3, A7, A13, A14, C8, C10 to
C17). The bounds of Lemma 5.4 are proved per type (A8, C21).

## Class A: the argument does not close as printed

**A1. Section 5, the case |f| ∈ {17, 18}, branch |f| = 17.** p. 37, text line 1988 (passage 1985–1992).
- As printed: the case is closed by a case tree whose leaves are 11 integer programs (pp. 37–41), each for |f| = 17
  and for |f| = 18. Our re-computation splits each program into two branches, one for each term of the minimum that
  defines β (β = σ, the number of six-step clusters, or β = ⌊(α(|f|) − |f|)/6⌋), so it has 44 leaf branches. In this
  re-computation (as we read the programs), 24 leaf branches (19 at |f| = 17 and 5 at |f| = 18) exceed the bound
  total(f) ≤ |f| − 4 with the printed constraints and the statement of Case 2.2.1 that the two 3-faces of the two
  (3,5)-clusters are the only 3-faces next to f (text lines 2156–2158, p. 40). 15 of them close with the corrections
  of B16 and B17 (if Lemma 3.4(2), (4) and (5) hold at 17 and 18): 10 at |f| = 17 and all 5 at |f| = 18. 9 at
  |f| = 17 stay above 13 even with every printed row. Some of the values of Lemma 5.4 and of the rows (27)–(58) that this
  case uses are not proved (A8, C21, C25).
- Formal proof: *another route.* Faces of length 17 are closed with certificates. An integer program with proved
  rows leaves 120 possible lists of cluster classes (`Top/T54M17IP.lean`, `ip17_proved`; `Top/T54M17RowsAtAb.lean`,
  `rows17At_proved`; `Top/T54M17Pts.lean`). For each of them, the arrangements of the clusters around the face are
  excluded by certificate trees (`Top/R10FFinal17.lean`, `arr17ClosedR_proved`; `Top/ARRCMain2.lean`,
  `arr17_exists`; data in `Top/R10FC17c/`, `Top/R10FC17d/`), and the remaining leaves by local models
  (`Top/FinalPh17.lean`, `phObl17_proved`; `L9/LcSoundT4P.lean`, `lcSoundT4`; models in `L9/P/`). The bound:
  `Top/RP27Eng17.lean`, `boundMidLowAt17_eng`.
- Check: re-read; on 2026-12-17 the 11 programs and their constraints were compared with the PDF (pp. 34–41), and the
  counts with our result files.

**A2. Lemma 3.4(4) (chain disjointness) and its use in Corollary 4.5(1) (six-step extension).** p. 13, text line
620; proof at text line 973.
- As printed: 3.4(4) (if t(c1) ∈ {(6^3 6), (6^3 6, 5), (6^3 6)*}, then Chain(c1) and c2 are disjoint) is proved in
  one sentence ("follows from 3.13 and 3.9"). Lemmas 3.13 and 3.9 treat the starred type only as c2, and the
  remainder of 3.13(i) is omitted (C17). The six-step extension of Corollary 4.5 needs 3.4(4) at |f| = 17 and 18.
- Formal proof: *repairs.* The form of 3.4(4) that the six-step extension needs is the named statement `N2S`
  (`Top/T54M18FC.lean`: a vertex of the value-6 route of a cluster of type (6^3 6), (6^3 6, 5) or (6^3 6)* that is
  also a vertex of another cluster of Π_f with a disjoint path lies on f). It is proved at 17 and 18 by
  computer-generated case analyses of the 108 ordered pairs of types (`Top/N2S/N2S17.lean`, `n2S_17`;
  `Top/N2S/N2S18.lean`, `n2S_18`; data in `HK/S4/N2S/`) and enters through the =F M-row with the six-step term
  (`Top/T54M17FC.lean`, `mrowFAt17`; `Top/T54M18FC.lean`, `mrowFAt18`).
- Check: re-read.

**A3. Lemma 3.4(1) (P(c1) and P(c2) are disjoint) for the pairs (27,27) and (25,25).** p. 12, text line 609.
- As printed: the proof of 3.4(1) goes through Lemmas 3.8–3.13, which are incomplete as printed (C13–C17). We
  re-derived 3.4(1) by an enumeration over the ordered pairs of the 36 types: 1,295 of the 1,296 pairs close. For the
  pair (27,27), two (6^3 6, 6, 3) clusters, configurations remain that the enumeration does not exclude, at
  |f| = 17, 33–49 and 65–114; we do not know whether they occur. The pair (25,25), two (6^6 5^6 6) clusters, closes
  only by a large computation.
- Formal proof: *another route* for (27,27); *repairs* for (25,25). All pairs other than (27,27) are proved at every
  face length by computer-generated case analyses (`Top/L72Pair.lean`, `pairsB`; data in `HK/S3/`), (25,25) included
  (`HK/S3/CtcZ_25_25.lean`, `ctc_pairZ_25_25`). The pair (27,27) is proved at every face length outside its two
  survivor classes (`HK/S3/RP27Off.lean`, `p27_off_all`), and in full at the other lengths where it is used (for
  example `Top/T54M18P27R.lean`, `pair2727_18`; `Top/K21Pair27At21.lean`, `k21_pair27_21`; `Top/RP27AtTop.lean`,
  `p27_pair27_step1` for 25–31 and 50–63). At |f| = 17, 33–49, 65–71 and ≥ 72 the formal proof does not use 3.4(1)
  for this pair: it replaces two clusters of the pair by a modified family of clusters and bounds that family
  (`Top/RP27Size17.lean`, `boundMidLowAt17_R1`; `Top/BR10Repl2.lean`, `br10_face_repl2` with
  `Top/RP27BR10.lean`, `p27_repl27Fam`; `Top/RP27Repl.lean`, `p27_cnsRepl27`).
- Check: re-read.

**A4. Lemma 3.14 (the pseudoclusters (3,9) and (3,10)).** p. 20, text line 979; proof at text line 978.
- As printed: the objects (3,9) and (3,10) are "defined in a natural way" and are not among the 36 types, so the
  statement is not fully specified. With the hypothesis F(c1) ⊄ F(c2) as printed, we could prove it only with the
  extra hypothesis g ∉ F(c2) (g the 9- or 10-face of the pseudocluster), which holds in every use. The proof is one
  sentence ("can be verified using 1.3 and 2.3(0)"). The lemma is used in rows (27) and (33) of Section 5, at
  |f| = 17; that use also needs that these pseudoclusters are disjoint from the other clusters.
- Formal proof: *another route.* No Lean statement refers to Lemma 3.14; faces of length 17 are closed by the route
  of A1, which does not use the rows (27) and (33).
- Check: re-read.

**A5. Section 5, the case |f| = 18: the split into Case 2.1 / Case 2.2 (row (29)) and rows (46), (48), (51).**
p. 37, text line 2029.
- As printed: at |f| = 18 the printed integer programs rely on row (29) and on rows (46), (48), (51), which have no
  complete proof (C25). Without them three leaves exceed the bound (totals 43/3, 85/6 and 211/15 against 14). The
  case also needs 3.4(4) and 3.4(2) at k = 18 (A2, A13).
- Formal proof: *another route.* `Top/T54M18Bound.lean`, `boundMidLowAt18`: an integer program at 18 with proved
  rows (Lemma 5.4 at 18 with improved values for some types, `table18`; at most one 9-face next to f,
  `r9_holds18`; the program `ip18_bound` in `Top/T54M18IP.lean`) and the =F M-row with the six-step term
  (`mrowFAt18`), whose inputs 3.4(2) and 3.4(4) at 18 are proved (`Top/R3N1Rest18.lean`, `n1Rest_18`;
  `Top/N2S/N2S18.lean`, `n2S_18`). Assembled in `Top/N2S/N2S18Top.lean`, `boundMidLowAt18_n1rest`.
- Check: re-read.

**A6. Section 5, the case |f| = 19: row (23) and its proof.** p. 37, text line 1985 (passage 1980–1988).
- As printed: the proof of row (23) (|S(3,5)^{8/3}| ≤ 1) uses 5.8(2), which has no proof (C23), and concludes that
  f ∪ c1 ∪ c2 contains a 32-cycle. That subgraph has at most 25 vertices (19 on f and at most 3 more for each
  (3,5)-cluster), so it contains no 32-cycle; an argument needs more than f, c1 and c2 (the formal proof uses the
  9-faces next to the clusters). Without (23) the bound at 19 fails by 1/3.
- Formal proof: *repairs.* Row (23) at 19 is proved by another argument (`Top/T54M19Row.lean`, `row23_19`): two such
  clusters with disjoint paths either form, with a 9-face, a cluster of a larger type, against the maximality of
  Π_f (`Top/T54M19Ext.lean`, `k2f_x15`), or have adjacent 9-faces, which is impossible, or give a 32-cycle through
  their two 9-faces. The program at 19 is solved with proved values (`Top/T54M19IP.lean`, `ip19_bound`;
  `Top/T54M19P27R.lean`, `boundMidLowAt19_r3only`).
- Check: re-read.

**A7. Lemma 3.4(3) and 3.4(5) (vertex-disjointness of =P clusters, and of the (3,6) sub-clusters of (6,3,6)
clusters).** p. 13, text line 616; proof of 3.4(5) at text line 975.
- As printed: along the printed route, our case analysis leaves configurations with common vertices that it does
  not refute, for the type pairs ((3,5), (6,3,6)) and ((3,5), (3,5,6,3)) with their mirror images, and for two
  (6,3,6) clusters (12 capped leaves; face lengths 33–43, 47–56 and 65–120). So 3.4(3) is not established for all
  face lengths, and 3.4(5) has four unrefuted leaves on two (6,3,6) clusters. The printed proof of 3.4(5) is one
  sentence ("follows from 1.3 and 2.2(1)").
- Formal proof: *repairs* for all pairs of types but four; *another route* for those four at 33–56 and 65–71.
  3.4(3) for one pair of types (`R3PairAt`, `Top/MRowCompat.lean`) is proved by computer-generated case analyses for
  every pair except the four "survivor" pairs (2,5) = ((3,5), (6,3,6)), (2,8) = ((3,5), (3,5,6,3)),
  (5,5) = ((6,3,6), (6,3,6)) and (28,30) = ((9,3,5^3), (5,9,3,5^3)), at every face length 9 to 128
  (`Top/R3AllB.lean`, `r3_pairsNS_all`; data in `HK/S4/R3S/`), and for the survivor pairs at the lengths where they
  close (for example `r3_pairsAt_19`, `r3_pairsAt_20to24`, `r3_surv_25to31`, `r3_surv_57to63` in the same file).
  At 33–56 and 65–71 the formal proof uses a weaker M-row (`Top/BR10FormB.lean`, `mrowAtW_formB`), from class route
  tables (`Top/RP27ClsAll.lean`, `p27_clsRoutesAt_all`) and an exclusion of triples (`Top/BR10TriTop.lean`,
  `tri_all`), in place of 3.4(3) for the survivor pairs. 3.4(5) has no counterpart in the formal proof, and none is
  needed. [HK] uses 3.4(5) only in the proof of Lemma 4.3 (text line 1093, p. 22), for two (6,3,6) clusters, that is
  for the pair (5,5). Where the formal proof proves 3.4(3) for (5,5) (at 10, 11, 19–31 and 57–63, and inside `N1F`
  at 17 and 18), two (6,3,6) clusters have no common vertex off f, so no sub-cluster is needed. At 33–56 and 65–71
  the class route table of (5,5) and the exclusion of triples take its place (`ClsRouteAt`, `Top/BR10FormB.lean`;
  `p27_clsRoutesAt_all`; `tri_all`). At 12 to 15 no family of an M-row has two (6,3,6) members, and the faces of
  lengths 9 and at least 72 use no M-row.
- Check: re-read.

**A8. Lemma 5.4: items 7, 9, 17, 35, and the values of (3,5) (now class C, see below).** p. 28, text line 1437
(item 7; item 9 at 1451, item 17 at 1485, item 35 at 1562).
- As printed: the maxima of chf for items 7, 9, 17 and 35 (the types (3,6,5), (6,3,6,5), (6^3 6, 5) and (3,6,5,6,3))
  are 8/3, 4, 8/3 and 13/3, and (3,5) has 8/3 with a 9-face at the end of its path and 7/3 otherwise. With the
  discharging rules alone, our first audit found configurations with values 1/3 higher (a 5-face whose only
  neighbour of length at least 7 is f receives 2/3 by Rule 10, where Lemma 5.4 assumes 1/3 by Rule 9). These
  configurations are excluded by Lemma 3.4(1) (items 7, 9, 17, 35) and by the maximality of Π_f (the values of (3,5)),
  so the printed values hold. The printed proof of Lemma 5.4 ("merely a routine checking", C21) does not mention these
  inputs. In our first notes this item was in class A; on this evidence it is a class C item.
- Formal proof: *repairs.* The printed values of these items are proved in Lean: `Top/T54MTab.lean`, `t54m_table`,
  with the values `uW` of `Top/T54MDrive.lean`, which equal the printed values for these four types (the proof uses
  the statements on pairs at the face length); for (3,5), `Top/T54MKey2B.lean`, `k2f_chf` and `k2t_chf`, and
  `Top/T54MKey2U.lean`, `k2f_chfU` and `k2t_chfU` (with the maximality of Π_f). The printed values are in Lean as
  `t54max` (`Top/Brg15.lean`) for comparison.
- Check: located.

**A9. Lemma 5.6, the case |f| = 10, items (b) and (f).** p. 32, text line 1727.
- As printed: in (f), "|S(3)| ≤ 2 by 4.5(2)" does not follow: (5) is in neither =F nor =P, and 4.5(2) is stated for
  k ∈ {17, 18}; the cited results give only |S(3)| ≤ 3. In (b), the claim that |S_X| = 0 for every other X, which
  includes X = (5), is justified by 3.4(1), which gives only that the paths are disjoint. So these two steps do not
  follow from the results that they cite.
- Formal proof: *another route.* `Top/R10FTen.lean`, `ten_le_zero`: an integer program at the threshold 0 with
  Lemma 5.4 at 10 proved in Lean (`Top/T54M10Table.lean`, `chfTable10_proved`), the =P M-row at 10 (from the R3
  pairs), and the extra row "no (5)-cluster together with a (6,3,6)-cluster with a disjoint path"
  (`Top/R10FKill35.lean`, `noS5S636_10`). The formal proof first had an auxiliary rule for 10-faces; it then proved
  that this rule never sends (`r10_eq_zero`, `dirR_eq_dir` in `Top/R10FTen.lean`), so the rules are those of
  [HK13].
- Check: re-read.

**A10. Lemma 5.6, the case |f| = 9, item (a).** p. 33 (passage pp. 32–33), text line 1751 (passage 1745–1760).
- As printed: the claim frf(c) ≤ 5/9 for t(c) ∈ {(3), (6^3 6)} does not hold for the unstarred (6^3 6): its value is
  2/3 (Lemma 5.4 item 15; in the text rendering the superscript 9 is lost). By Rule 8 a (6,6,6)-face sends 1 to each
  9-face, so such a cluster can send 2 to a 9-face.
- Formal proof: *another route.* `Top/R10FBound9.lean`, `boundMidLowAt9`: from Lemma 5.4 at length 9 with its own
  values (`Top/R10FT9Table.lean`, `chfTable9_proved`), the T-list at 9 (`Top/R10FTList9.lean`, `keyOf_mem9`), 26
  excluded pairs, star rows (`Top/R10FTrees9b.lean`, `treeRows9`) and a count check (`Top/R10FEnum9c.lean`). No
  M-row and no 4.5(2) are used.
- Check: re-read.

**A11. Lemma 5.6, the case |f| = 11, last case.** p. 32 (passage pp. 31–32), text line 1696 (passage 1695–1702).
- As printed: "|S(3)| ≤ 1" when |S(5)| + |S(6^6 5^6 6)| ≥ 1 does not follow: Corollary 4.5 says nothing about (5) and
  (6^6 5^6 6); the cited results give |S(3)| ≤ 3.
- Formal proof: *another route.* `Top/R10FMRow1011.lean`, `boundMidLowAt11_ns` (see also `Top/R10FBound11b.lean`):
  the T-list at 11 (`Top/R10FTList11.lean`, `keyOf_mem11`), the bounds `uW`, star rows (`Top/R10FTrees11.lean`,
  `treeRows11`) and an integer program with certificates.
- Check: located.

**A12. Lemma 5.6, the case |f| = 9, item (c).** p. 33, text line 1758 (passage 1757–1762).
- As printed: "|S(3,6,5)| + |S(3,5,6,3)| = 1 by 4.5": (3,6,5) is not in =P, so 4.5(1) says nothing about it. The claim
  follows only if 4.5(2) is read with k ∈ {9, 10, 17, 18}.
- Formal proof: *another route* (face length 9 as in A10).
- Check: located.

**A13. Corollary 4.5(2): the hypothesis k ∈ {17, 18}, against Lemma 3.4(2) with k ∈ {9, 10, 17, 18}.** p. 23, text
line 1155.
- As printed: 4.5(2) is stated for k ∈ {17, 18} but is cited in Lemma 5.6 at |f| = 9, 10 and 13 (items 9(b)–(e),
  10(f), 13), where only the reading {9, 10, 17, 18} of Lemma 3.4(2) (p. 13) could support it, and at |f| = 10 (f) and
  13 neither reading does. At k = 17, 18 our case analysis of the printed proof of 3.4(2) left configurations with
  disjoint paths that the argument does not cover (a separate computation of ours refuted them).
- Formal proof: *another route.* No Lean statement corresponds to 4.5(2). Face lengths 9, 10, 11 and 13 are closed by their own programs
  (A9–A12; `Top/S1315Face13Top.lean`, `s1315_face13`). Lemma 3.4(2) is used only at 17 and 18, in the form `N1F`
  (`Top/T54M18FC.lean`), and is proved there by computer-generated case analyses (`Top/RP27N1Rest17.lean`,
  `n1Rest_17_of`, with `Top/RP27Eng17.lean`, `r3PairAtM_17_2_11`; `Top/R3N1Rest18.lean`, `n1Rest_18`).
- Check: re-read.

**A14. Lemma 3.5(1)–(2) for k ∈ {17, 18}.** p. 13, text line 627.
- As printed: the proof treats one orientation ("the latter case is resolved by the same argument"). At k = 17, 18 our
  case analysis along the printed steps left configurations with disjoint paths that these steps do not refute (a
  separate computation of ours refuted them). Our notes also record a missing orientation in Case 2 of the proof; we
  did not locate its line.
- Formal proof: *another route.* No Lean statement refers to Lemma 3.5; the statement that it serves at 17 and 18 (3.4(2)) is proved
  directly (A13).
- Check: located.

**A15. Definition of a cluster (items 1–3), and the use of "H meets f only in P(H)" in 4.1, 4.3 and 5.3.** p. 12,
text line 581 (passage 575–582).
- As printed: the definition does not say that a cluster H meets f only in P(H) (no other vertex or edge of H on f).
  Sections 4 and 5 use this property; without it the cycles of Lemma 4.1 need not be simple.
- Formal proof: *repairs.* The Lean definition has no such contact condition (`HK/S3/Cluster.lean`, `Cluster`). The
  steps that would use it are proved for clusters that may touch f elsewhere: the routes that give the cycles of 4.1
  are checked to be safe on the type data (`HK/S4/MrowRoute.lean`, `routeOK`, `exists_isCyc_route`), and pairs of
  clusters that touch f outside their paths are covered by the contact case analyses (`HK/S3/CtcContactAll.lean`,
  `ctc_contactOK27_all`).
- Check: located.

## Class B: false or wrong statement; the proof survives with a corrected version

**B1. Lemma 2.8, proof: "(S ∪ f*) \ {p12, x2} is a 16-cycle".** p. 5, text line 233.
- As printed: after the deletion the vertex y2 keeps only one neighbour (p21), so the set carries no cycle. The proof
  works with the removal sets {p12, x3} or {x2, p31}.
- Formal proof: *repairs.* `HK/S2/Item28.lean`, `item28` (witness cycles checked by `decide`).
- Check: located.

**B2. Lemma 2.11, proof: "By Case (1) and 2.2(1)" (text line 326) and "|Q1| ≥ 4 by 2.3(0)" (text line 330).** p. 7
(passage text lines 325–331).
- As printed: "By Case (1) and 2.2(1)" does not cover an f* that meets only one 6-face when |f*| is 6 or 9 (the
  cycles needed are not boundaries of trees of faces). "|Q1| ≥ 4 by 2.3(0)" omits |Q1| = 2 (the edge p12 p21). Both
  claims are true.
- Formal proof: *repairs.* `HK/S2/Item211.lean`, `item211_strong`.
- Check: located.

**B3. Definition of Π_f: "Z ⊆ Γ_G(f)".** p. 12, text line 594 (passage 592–598).
- As printed: this fails when a cluster has a face that is not adjacent to f (the 3-face of (6^3 6)); it should read
  Z ⊆ F(G). Only the properties (a) and (b) are used, so nothing changes.
- Formal proof: *no effect.* The Lean definition takes faces of the graph (`HK/S3/Cluster.lean`, `PiF`).
- Check: re-read.

**B4. Proofs of Lemmas 3.8–3.13: the order of the reductions.** p. 15, text line 748.
- As printed: 3.11 needs 3.13(ii) for the partners (6^3 6, 5) and (6^3 6, 6, 3), and 3.13(ii) for these types needs
  3.11, so the printed order is circular. An acyclic order exists, with one claim about mixed pairs that we left
  open.
- Formal proof: *another route.* No Lean statement refers to Lemmas 3.8–3.13; 3.4(1) is proved pair by pair (A3).
- Check: located.

**B5. Lemma 4.1, items 6, 7 (and 8, 13), against the Appendix: the sets Ω.** p. 20, text line 1012.
- As printed: the text and the Appendix disagree, and each needs a correction somewhere. Item 6 (text), [0,5] \ {2} for
  (3,5,6,3), omits 2 (two non-adjacent 3-faces give 1 + 1). Item 7 (text), [0,6] \ {2}, omits 7 = (6 − 2) + (5 − 2);
  the Appendix value [0,7] \ {2} is right. The Appendix gives [0,6] \ {2} for (3,6,6,3), which omits 2 = 1 + 1 (the
  text value [0,6] is right). The Appendix entry [0,9] \ {5} for (6^3 6, 6, 3) differs from our computation in two
  places; one of the two was not confirmed at the level of the figure. These findings rest on our reading of
  Figures 2 and 3.
- Formal proof: *repairs.* The arithmetic of Section 4 uses the sets of the text (`HK/S4/Arith.lean`); the extension
  values that the formal proof uses are realized by routes checked on the type data (`HK/S4/MrowRoute.lean`,
  `routeOK`, `exists_isCyc_route`). This holds wherever the formal proof uses an extension value of a cluster: in
  the M-row of the =P types by the key table (`HK/S4/MrowKeyTab.lean`, `rtabK_ok`, `rtabK_cover`;
  `Top/MRowCompat.lean`, `tabRoute_spec`), in the =F M-row at 17 and 18 by its own table and the key table
  (`Top/T54M18FCData.lean`, `rtabFC_ok`, `fcLookup_cover`), at 33–56 and 65–71 also by the class route tables of the
  four survivor pairs (`ClsRouteAt`, `Top/BR10FormB.lean`), in the T-lists by routes of the value 16 − |f| (B14), and
  in the checks of the certificates at 17 (`Top/T54M21TOb.lean`, `Top/T54M22C1.lean`). The M-rows at 12 and 13 use
  no extension values (trees of faces and 2.2(1)), and at 14 no family has two =P members.
- Check: re-read.

**B6. Lemma 4.1, item 14: the type (3,6,6,3,6,6,3) as drawn in Figure 2.** p. 21, text line 1031.
- As printed: the literal reading of the figure gives a vertex of degree 2 with internal faces on both sides, which
  is impossible in a cubic cluster. Another embedding passes all structural checks and gives Ω = [0,10]. The value of
  this type in Lemma 5.4 (item 12) depends on the reading.
- Formal proof: *repairs.* The type data use the other embedding (`HK/S3/TypeData.lean`; the literal reading is kept
  as `hk17Literal`, which fails the well-formedness check, `hk17Literal_not_wf`). The bound for this type is proved
  in Lean (`Top/T54MKeysB.lean`, `t54m_k17`).
- Check: located.

**B7. Lemma 4.2 (sumsets of the sets X_i, Y_j).** p. 21, text line 1047; proof described at text line 1044.
- As printed: false as stated. Take n = 0, m = 1, b1 = 2, y1 = 6: then Y1 = {0,1,3,4,6}, r = 12, and d = 11 is not in
  Y1 + Y1 (the sumset is [0,12] \ {11}). The proof is described as "straightforward by a simple inductive argument".
- Formal proof: *repairs.* The counterexample is checked in Lean (`HK/S4/Arith.lean`, `lemma42_counterexample`). A
  corrected Lemma 4.2′ is proved in general (`sum_eq_Icc_of_admissible`) and for the types used (`sumset_types`); a
  generalization is in `Top/BR10FormB.lean`, `exists_values_items`.
- Check: re-read.

**B8. Lemma 4.3, proof: the equality of M values.** p. 22, text line 1106.
- As printed: "M(5,9,3,5^3) = M(9,3,5^3)" does not hold: Lemma 4.1 gives 7 and 8 (items 10 and 12), and our
  computation gives 9 and 8. The proof needs only L′ ≥ L, that is M(9,3,5^3) ≥ M(5,9,3,5^3) for the values used.
  This holds for the values of Lemma 4.1 (8 ≥ 7), not for the computed maximum 9 of (5,9,3,5^3).
- Formal proof: *another route.* The M-row is proved from routes and the R3 pairs (`Top/MRowCompat.lean`,
  `mrowAt_of_routeCompat`); no Lean statement refers to Lemma 4.3. The formal proof uses no lemma that relates
  (5,9,3,5^3) to its sub-cluster (9,3,5^3), and no relation between their M values. At 17 and 18 the =F M-row gives
  key 30 the values [0,7] \ {2,5} of Lemma 4.1 (item 10), with routes that avoid the labels 6 and 7, the two vertices
  of the first 5-face of the type that are not on the path and not in its (9,3,5^3) part (`Top/T54M18FCData.lean`,
  `rtabFC_ok`; `HK/S3/TypeData.lean`, `hk30`). `N1F` and `R3PairAtM` (`Top/T54M18FC.lean`) ignore these two labels,
  but every pair with key 30 is proved at 17 and 18 for all vertices (`Top/R3AllB.lean`, `r3_pairsNS_all`;
  `Top/RP27N1Rest17.lean`, `n1Rest_17_of`; `Top/R3N1Rest18.lean`, `n1Rest_18`) and put in the masked form by
  `r3PairAtM_of`. At the other face lengths the M-row uses all vertices of a key-30 cluster (`R3PairAt`), or the
  class route table of the pair (28,30) (A7).
- Check: located.

**B9. Corollary 4.4: "if and only if".** p. 22, text line 1118.
- As printed: only one direction (L ≥ α(|f|) − |f| gives a 2^m-cycle) is proved by 4.3 and used in 4.5. The converse
  is not proved and not needed.
- Formal proof: *no effect.* Only the direction used is proved (`HK/S4/Arith.lean`, `exists_add_eq_alpha`,
  `exists_values_alpha`).
- Check: re-read.

**B10. Remark after Corollary 4.4: "maximal extension value of 6, ... does not extend f by 1, 2 or 3".** p. 22, text
line 1121.
- As printed: this does not hold for (6^3 6, 5): its 5-face alone gives 5 − 2 = 3. The maxima that we computed are 8
  for (6^3 6) and 11 for (6^3 6, 5). Only 6 ∈ Ω is used later, so this is a justification that does not hold, not a
  false lemma.
- Formal proof: *no effect.*
- Check: re-read.

**B11. Lemma 5.3(2), proof: rule citations.** p. 26, text line 1339 (passage 1336–1343).
- As printed: the proof names senders of lengths 3 and 5 for Rules 7(b), 8 and 11, which do not send from those
  faces in that way, and some types are misprinted. The statement of 5.3(2) is right.
- Formal proof: *repairs.* 5.3(2) (a vertex of f on no path of a cluster of Π_f sends at most 1/3 to f, counting the
  link it forwards) is proved by its own argument (`Top/M3bTop.lean`, `m3_cnsVsPiF`: a link sender that could reach
  such a vertex closes to a cluster of type 22, 25 or 36 whose path contains the vertex).
- Check: located.

**B12. Equation (8) and the bookkeeping of total(f): "By 3.4(1) we have total(f) = Σ chf(c) + |Vs|/3".** p. 27,
text line 1374.
- As printed: the equation counts each path vertex once. This needs distinct clusters of Π_f to have disjoint paths
  and one cluster per face set. We could not exclude that a subgraph of type (6^6 5^6 6) (key 25) carries two
  clusters with the same face set and disjoint paths (a rotation of the type); then the bound for the vertices off
  the paths changes.
- Formal proof: *repairs.* The bookkeeping takes one representative of Π_f for each face set and path
  (`HK/S3/CnsReps2.lean`, `cns_exists_reps2`), proves that two clusters with the same face set and a common path
  vertex have the same path (`Top/LgiPathSepTop.lean`, `lgi_cnsPathSep`), and bounds the charge by the clusters
  (`HK/S5/BookCluster.lean`, `chStar_le_clusters`). Whether such a double cluster exists is not settled; the formal
  proof does not need the answer.
- Check: located.

**B13. Lemma 5.4, item 1(b): a missing case.** p. 27 (passage pp. 27–28), text line 1401 (passage 1400–1412).
- As printed: the three cases (f1 adjacent to a 9-face; to exactly one 10-face; to two 10-faces) omit the case where
  both other neighbours of the 3-face have length at least 11. Its value is 4/3 (Rules 1 and 12), equal to case
  (iii). The proof of (iii) (p. 29, text lines 1578–1579) cites Rules (2,12) for the case of two 10-faces; Rule 2 is
  for a (10, ≥11, ≥11)-face, so it should cite Rules (1,12) (Rule 1 covers a (10,10,≥10)-face, text line 1179).
- Formal proof: *repairs.* The bounds per type check every combination of lengths of the end faces
  (`Top/T54MDrive.lean`: the finite check `FinW`), so the missing case is covered; for the type (3): `uW` and the
  class bounds `t54m_key1N` (`Top/T54M18K.lean`) and `t54m_key1C` (`Top/T54M17Keys.lean`).
- Check: re-read.

**B14. Lemma 5.6, |f| = 14 (and 9–13): the lists T of possible cluster types.** p. 30, text line 1607.
- As printed: the T-lists omit types that the Ω-sets of Lemma 4.1 allow. Each omitted type is excluded once its
  extension value 16 − |f| is shown to be realized.
- Formal proof: *repairs.* The T-lists are proved in Lean from routes of value 16 − |f| (`Top/R10FTList9.lean`,
  `keyOf_mem9`; `Top/R10FTList10.lean`, `keyOf_mem10`; `Top/R10FTList11.lean`, `keyOf_mem11`; `Top/Brg12.lean`,
  `keyOf_mem12`; `Top/S1315Face13.lean`, `keyOf_mem13`; `Top/S14Face14.lean`, `keyOf_mem14`; `HK/S4/MrowTList.lean`,
  `tlist_exclude12` to `tlist_exclude15`).
- Check: located.

**B15. Lemma 5.6, |f| = 11, item (c): "|S(3,5^3)| = 1".** p. 31, text line 1682 (passage 1680–1690).
- As printed: read literally, "|S(3,5^3)| = 1" does not hold (with |S(3,5,3)| = 1 the sum 3 + 4 is not less than 5).
  Read as a misprint for |S(3,5,3)| = 1 with T0 = {(3,5), (3,5^3)}, the case works. (Our two readings disagreed on
  whether this is a false claim or a misprint.)
- Formal proof: *another route* (face length 11 as in A11).
- Check: located.

**B16. Section 5, inequalities (15)–(18) and Corollary 4.5: β against 6β.** p. 34 (passage pp. 34–35), text line
1848 (passage 1846–1880).
- As printed: the bounds (15)–(18) subtract β, the number of six-step clusters. The proof of 4.5 (extend f in steps of
  6) gives 6β. The printed form is weaker than what the proof gives, and the printed integer programs built on it do
  not close at 17 and 18. With 6β and row (18), 15 of the 24 failing leaf branches close: 10 at |f| = 17 and all 5 at
  |f| = 18 (A1).
- Formal proof: *repairs.* The =F M-row with the six-step term uses 6 for each six-step cluster, up to two
  (`Top/T54M18Bound.lean`, `MRowFAt`: Σ MF + 6 min(σ, 2) ≤ α(n) − n − 1), and is proved at 17 and 18
  (`mrowFAt17`, `mrowFAt18`).
- Check: re-read.

**B17. Section 5, Case 2.2: integer programs printed with (17) where text line 1896 says (18).** p. 40, text line
2165.
- As printed: the programs of Case 2.2 (text lines 2165, 2187, 2205, 2215) use row (17) (the =P form), but text line
  1896 says (18) (the =F form) for |f| ∈ {17, 18}. The printed (17) is weaker.
- Formal proof: *repairs.* At 17 and 18 the formal proof uses the =F form (`MRowFAt`, as in B16).
- Check: located.

**B18. Appendix (Section 7), the row (6,3,6): |P(c)|.** p. 43, text line 2276 (passage 2270–2280).
- As printed: |P((6,3,6))| is printed as 5; the value 4 is needed (|P| is the number of chain faces plus one; the
  equation, Lemma 5.4 item 8 and the proof of 5.6 use 4: frf = 5/6, chf = 10/3).
- Formal proof: *no effect.* The formal proof computes |P(c)| from the type data (`HK/S3/TypeData.lean`).
- Check: re-read.

**B19. Appendix, the last row (5^3,3,9,5,9,3,5^3): |P(c)|.** p. 43, text line 2344 (passage 2340–2347).
- As printed: |P| is printed as 4; Lemma 5.4 item 36 (frf = 5/6, chf = 20/3) needs 8, and Lemma 5.7(ii) also uses 8
  (text line 1803).
- Formal proof: *no effect* (as B18).
- Check: re-read.

## Class C: proof omitted or only sketched

**C1. Lemma 2.2: "The following lemma is straightforward."** p. 3, text line 124.
- As printed: the proof of the basic lemma on unions of cycles is omitted.
- Formal proof: *follows.* `HK/S2/BaseItems.lean`, `item22_one` (2.2(1)) and `item22_two` (2.2(2));
  `HK/S2/Base.lean`, `item22_three` (2.2(3)); the gluing of cycles in `CycleList.lean`.
- Check: located.

**C2. Lemmas 2.4 and 2.7: "follows merely from 2.3(0)" and "an easy consequence of 2.3(0) and 2.6".** p. 4, text line
176.
- As printed: for 2.4 the cycles are not given (they use arcs through the 9-cycle); for 2.7 the argument for sizes 5
  to 7 and 9 is not written (text line 228).
- Formal proof: *follows.* `HK/S2/Item24.lean`, `item24`; `HK/S2/Item27.lean`, `item27`.
- Check: located.

**C3. Lemmas 2.6, 2.13 and 2.14: steps "similarly" and "easily seen".** p. 5, text line 223.
- As printed: steps in the proofs of 2.6 (text line 223), 2.13 (361) and 2.14 (372, 379) are "similar" or "easily
  seen".
- Formal proof: *follows.* `HK/S2/Item26.lean`, `item26`; `HK/S2/Item213.lean`, `item213`; `HK/S2/Geom214.lean`,
  `item214`, with the table `table214` (`HK/S2/Item214.lean`).
- Check: located.

**C4. Lemma 2.9 (1), (2): "easily", "same arguments", "similar argument".** p. 6, text line 266 (passage 258–267).
- As printed: the proof of 2.9(2) is not given; steps of (1) are "easily" seen (text lines 258, 265).
- Formal proof: *follows.* `HK/S2/Item29.lean`, `item29_1i`, `item29_1ii`, `item29_2`.
- Check: located.

**C5. Lemma 2.10: a case (|Q2| = 2) and steps "similarly", "easily verified".** p. 6 (passage pp. 6–7), text line 287
(passage 280–291).
- As printed: the case |Q2| = 2 and several steps (text lines 280, 287, 290) are "similar" or "easily verified".
- Formal proof: *another route.* The repository contains no statement of Lemma 2.10, and the main
  theorems do not need it.
- Check: located.

**C6. Lemma 2.11, Case 1 for f* ∈ {g1, g3}: "follows by similar arguments".** p. 7, text line 303.
- As printed: the second case (and a cycle at text line 330) is not written.
- Formal proof: *follows.* `HK/S2/Item211.lean`, `item211_strong`.
- Check: located.

**C7. Lemma 2.15: proof "similar to 2.14".** p. 8, text line 380.
- As printed: the proof of 2.15 (a 5-face with six 6-faces around it) is omitted.
- Formal proof: *follows.* `HK/S2/Geom215.lean`, `item215`, with the table `table215` (`HK/S2/Item215.lean`); used
  in `HK/S5/Five.lean`.
- Check: re-read.

**C8. Lemma 3.2(3)–(5), and 3.2(2) for (6,5,6): "follows by similar arguments".** p. 9, text line 430 (passage
430–436).
- As printed: parts (3), (4) and (5) are not proved; (2) is proved for (6,6,5) but not for (6,5,6). Part (4) lists four
  sequences of five face lengths.
- Formal proof: *another route.* No Lean statement refers to Lemma 3.2 or to Lemma 3.3. In [HK], 3.2 gives 3.3, and
  3.2 and 3.3 are cited only in the proof of 3.4(1) (Cases 1–3, text lines 900–915, p. 18). The formal proof proves
  3.4(1) pair of types by pair of types (A3), so it needs neither lemma. Where it builds a cluster from faces of G,
  it proves for that type that the map of the vertices is injective (for example `HK/S3/ClusterExample.lean`,
  `exists_cluster_three_five`).
- Check: re-read.

**C9. "The reader may verify by inspection of the types" (Chain(H) is a chain of f, text line 587); "Clearly, Π_f is
well-defined" (text line 599).** p. 12, text line 599 (passage 586–600).
- As printed: two claims at the start of the definition of clusters are not proved: that Chain(H) is a chain of f
  (an inspection of the 36 types), and that Π_f is well defined.
- Formal proof: *repairs.* Π_f is defined as the set of clusters whose face set is maximal under inclusion
  (`HK/S3/Cluster.lean`, `PiF`; every cluster lies under one, `exists_mem_piF`), so it is well defined. Chain(c) is
  defined from the type data (`Cluster.chainSet`), but no other Lean file refers to it: the formal proof needs no
  separate statement of the chain property. A cluster maps the vertices of its type injectively, and each face of the
  type to a face of G with the same vertices in the same order (`Cluster`, fields `inj` and `dart_vert`), so two
  faces of a cluster have a common vertex in G only where they have one in the type.
- Check: re-read.

**C10. Lemma 3.5(2): "follows similar arguments as the proof of (1)"; text lines 664–673 "easily seen".** p. 14, text
line 675 (passage 664–676).
- As printed: 3.5(2) (t(c1) = (3,6), t(c2) = (3,6,5)) is not proved; the inspection in (1) at text lines 664–673
  ("easily verified") is not written.
- Formal proof: *another route.* No Lean statement refers to Lemma 3.5 (A14).
- Check: located.

**C11. Lemma 3.6(2)–(4), and "F(c1) ∩ F(c2) = ∅" ("clearly").** p. 14, text line 687.
- As printed: 3.6(2)–(4) are "proved in a similar way" (text line 685); the claim that disjoint paths P(c1), P(c2)
  give disjoint face sets is "clear" (text line 687) and is not shown.
- Formal proof: *another route.* No Lean statement refers to Lemma 3.6; the statements on pairs of clusters are proved pair by pair
  (A3, A7).
- Check: located.

**C12. Lemma 3.7, second part: "by the definition of the types and Π_f".** p. 14 (passage pp. 14–15), text line 705
(passage 705–709).
- As printed: the proof uses that the internal faces of each type are connected through shared edges; [HK13] does not
  state this (a check of the table of types).
- Formal proof: *another route.* No Lean statement refers to Lemma 3.7. In [HK], 3.7 is cited only in the proofs of
  3.8–3.11 and 3.13 (text lines 717, 734, 740, 762, 779, 794 and 874, pp. 15–18), and the proof of 3.4(3) uses the
  same fact without the citation (text line 934, p. 19). All of these serve the proof of 3.4. The formal proof proves
  the parts of 3.4 that it needs pair of types by pair of types (A2, A3, A7, A13), so no step depends on 3.7.
- Check: located.

**C13. Lemma 3.8: the second type, and the 6-face step ("Clearly g1 ≠ f2", "straightforward to verify").** p. 15,
text line 725 (passage 713–727).
- As printed: the type (6^6 5 6^6 6), mirrored, is "resolved using similar arguments" (text line 714), and the 6-face
  step (text lines 719–727) is not written.
- Formal proof: *another route.* No Lean statement refers to Lemmas 3.8–3.13; 3.4(1) is proved pair by pair (A3).
- Check: located.

**C14. Lemmas 3.9 and 3.10: inspection steps (text lines 721–725, 740–742).** p. 15, text line 728 (passage 728–742).
- As printed: the steps "V(g) ∩ V(c1) = V(g) ∩ V(f4)" and "|g| = 9 for every g meeting c1" rest on an inspection of
  the types. The case "c1 starred, c2 of another type" is not covered.
- Formal proof: *another route* (as C13).
- Check: located.

**C15. Lemma 3.11: Case 4 ("follows by similar arguments as in Cases (1,3)"), and steps "easily verified".** p. 17,
text line 818.
- As printed: Case 4 (types (3,9,3,5), (9,3,6), (3,9,3,6)) is omitted; Cases 1–3 and 5 have "easily seen" steps
  (text lines 758, 786, 814, 824). 3.11 also omits the type (9,5^3,3).
- Formal proof: *another route* (as C13).
- Check: located.

**C16. Lemma 3.12: "The following is verified by inspection."** p. 17, text line 830.
- As printed: the statement that two =S or =6C clusters have distinct chains is left to inspection.
- Formal proof: *another route.* No Lean statement refers to Lemma 3.12. In [HK], 3.12 is cited only in the proofs
  of 3.13 (text line 845, p. 17) and 3.4(1) (text line 891, p. 18). The formal proof proves 3.4(1) pair of types by
  pair of types (A3): two clusters of Π_f with a common path vertex have the same face set (`Top/BrgBridge.lean`,
  `brg_bridge_S`), and the bookkeeping keeps one cluster for each face set and path (B12). The role of 3.13 in 3.4(4)
  is taken by `N2S` (A2). So no step needs that distinct clusters have distinct chains.
- Check: located.

**C17. Lemma 3.13: the remainder of (i) ("the same arguments as presented in 2.10 and 2.9"), and (ii) ("follows by
similar arguments").** p. 17 (passage pp. 17–18), text line 841 (passage 839–875).
- As printed: the step from "P(c1) and P(c2) disjoint" to "Chain(c1) and c2 disjoint" is delegated to 2.10 and 2.9
  (text line 841). Part (ii) for (6^3 6, 5, 3) and (6^3 6, 6, 3) (text line 873) has no argument, and the cited types
  are not written in the printed list of types (D3).
- Formal proof: *another route.* No Lean statement refers to Lemma 3.13. Its role in 3.4(1) is taken by the pair-by-pair proofs
  (A3), and its role in 3.4(4) by `N2S` at 17 and 18 (A2).
- Check: located.

**C18. Lemma 4.1: "The reader may verify by inspection using Figures 2 and 3".** p. 21, text line 1037.
- As printed: the 36 sets Ω of 4.1 are given without proof; some of them need corrections (B5).
- Formal proof: *repairs* (as B5). The formal proof does not prove the sets Ω as printed. It needs only that every
  extension value that it uses (in the M-rows, the value 6 of the types (6^3 6), (6^3 6, 5) and (6^3 6)*, and the
  values 16 − |f| of the T-lists) is the value of a route checked on the type data; this holds (B5). Some of these
  values are not in the printed sets, for example the value 2 of (3,5,6,3) at |f| = 14 (`HK/S4/MrowTList.lean`,
  `tlistRoutes14`).
- Check: re-read.

**C19. Rule 4(b): "f2 and g disjoint, or f3 and g disjoint" (well defined only if exactly one holds).** p. 23, text
line 1192 (passage 1190–1196).
- As printed: [HK13] gives no argument that exactly one of the two tests holds, so the rule is not shown to be well
  defined. (Our working notes contain a proof that exactly one holds.)
- Formal proof: *another route.* The Lean rule is total: it sends 5/6 or 1/6 when exactly one test holds, and 1/2 in
  the two other cases (`HK/S5/Tables.lean`, `amt4b`, with `dis4` and `R4bcond`). Every transfer is written on darts,
  so the total charge is the same for any amounts, and the face bounds are proved for the amounts as defined; no
  lemma that exactly one test holds is needed.
- Check: re-read.

**C20. Lemma 5.2 and the charges of the vertices: "it is easily seen that".** p. 25, text line 1262 (passage
1253–1263).
- As printed: the vertex charges (text line 1253) and the case |f| = 3 (text line 1262) are "easily seen".
- Formal proof: *follows.* The transfers are written on darts so that every vertex ends with charge 0
  (`HK/S5/Rules.lean`, `HK/S5/Charge.lean`); Lemma 5.2 for faces of lengths 3, 5, 6 and 7 is in `HK/S5/`
  (`HK/S5/Three*.lean`; `HK/S5/Five2.lean`, `chStar_five`; `HK/S5/Small.lean`, `chStar_six`; `HK/S5/Seven.lean`,
  `HK/S5/Seven2.lean`, `HK/S5/Delta0.lean`, `HK/S5/Distinct7.lean`).
- Check: located.

**C21. Lemma 5.4, items (2)–(36), and the case |f| = 10 of item (1).** p. 29, text line 1570 (passage 1570–1576).
- As printed: items (2)–(36) (35 of the 36 items, all the values of chf and frf used in 5.6–5.8) are not proved ("as
  the proof is merely a routine checking"), and "the proof when |f| = 10 follows by the same arguments". Our first
  notes flagged a case of item 2 (type (5)): with the neighbours (≥10; 6,6,6,6), Rule 10 would make chf larger than
  1. Our later audit found that this value is not attained; the printed value 1 holds (in Lean `uW 3 = 1`).
- Formal proof: *repairs.* Bounds per type are proved in Lean (`Top/T54MTab.lean`, `t54m_table`, with the values `uW`
  of `Top/T54MDrive.lean`, face lengths 11 to 128; Lemma 5.4 at 9, 10, 17, 18 and 19 in `Top/R10FT9Table.lean`,
  `Top/T54M10Table.lean`, `Top/T54M17Keys.lean`, `Top/T54M18Bound.lean` `table18`, `Top/T54M19Bound.lean`
  `table19`). For most types the formal proof proves the printed value, for several only with inputs that the
  printed proof does not mention: the statements on pairs (A8), the maximality of Π_f, or arguments with 16-cycles
  (for example `Top/T54MKey2B.lean`, `k2f_chf`; `Top/T54MKeyU.lean`, `t54m_key4U`; `Top/T54MK10F.lean`,
  `t54m_key10`; `Top/T54MK16.lean`, `t54m_key16`). For three types, (6^3 6, 5, 3), (9,5^3,3) and (3,9,5^3,3), it
  proves only larger values (9/2, 19/6 and 13/3, against the printed 4, 3 and 25/6; `Top/T54M17KeysB.lean`) and
  solves the integer programs with them. Whether the printed values of these three types hold was not settled.
- Check: re-read.

**C22. Lemma 5.6, |f| = 11, item (d): "By 2.3(0), f1 is not adjacent to a 9-face".** p. 31, text line 1689.
- As printed: 2.3(0) (no 4-, 8- or 16-cycles) does not give this at |f| = 11: f, f1 and the 9-face bound a cycle of
  length 17, not 16. The same citation does work at |f| = 10 (10 + 3 + 9 − 6 = 16).
- Formal proof: *another route* (face length 11 as in A11).
- Check: located.

**C23. Lemma 5.8(1)–(2) of the integer-program section: stated without proof.** p. 36, text line 1918.
- As printed: 5.8(1) (a (3)- or (3,5)^{8/3}-cluster has an adjacent 9-face that is in no other cluster) and 5.8(2)
  (two (3,5)^{8/3}-clusters are disjoint) are asserted with "easily follows". They carry the partitions (20)–(21),
  the rows (23) and (46), and the charges of the flanks.
- Formal proof: *another route.* No Lean statement refers to Lemma 5.8: row (23) at 19 is proved directly (A6), and the face lengths
  17 and 18 use other routes (A1, A5).
- Check: re-read.

**C24. The integer programs of Section 5: "a computer was used for solving certain IPs"; "same arguments",
"similar arguments" (text lines 2127, 2180, 2193).** p. 36, text line 1964.
- As printed: the programs were solved by a brute-force C program and checked with Maple's LPSolve; neither
  certificates nor the program text are published, and several rows are "by similar arguments". The data of the
  programs cannot be checked from the paper alone.
- Formal proof: *repairs.* Every integer program of the formal proof is a list of rows, each a Lean theorem, with a
  certificate (dual solutions of the linear relaxation, or a branch-and-bound tree with dual solutions at its
  leaves) that the kernel checks (`Top/BrgLP.lean`, `Cert.sound`; for example `Top/T54M17IP.lean`, `ip17_proved`).
- Check: located.

**C25. Section 5: the rows (27), (30), (32), (33), (34), (36), (39), (42), (44), (46), (48), (51), (52), (54), (55),
(58) of the case tree for 17 and 18.** p. 37 (passage pp. 37–41), text line 2016 (passage 2008–2215).
- As printed: sixteen rows are asserted with a short justification or none ("similar arguments" at text lines 2127,
  2180, 2193). In our re-computation, parts of rows (48) and (52) (the claims about (3)-clusters with chf = 4/3) and
  the part of row (58) about the (3)-clusters do not hold as stated. Row (48) also needs that a (5)-cluster is
  disjoint from the =F clusters, which the corrected sumset lemma (B7) does not cover. Row (46) says
  |S(3,5)^{8/3}| ≤ 2. Pages of the rows: (27) p. 37; (30), (32), (33), (34), (36) p. 38; (39), (42), (44) p. 39;
  (46), (48), (51), (52) p. 40; (54), (55), (58) p. 41 (text lines (27) 2010, (30) 2043, (32) 2055, (33) 2058,
  (34) 2066, (36) 2079, (39) 2096, (42) 2110, (44) 2129, (46) 2142, (48) 2160, (51) 2178, (52) 2182, (54) 2196,
  (55) 2199, (58) 2211).
- Formal proof: *another route.* No Lean statement corresponds to these rows: at 17 the formal proof has its own proved rows
  (`Top/T54M17RowsAtAb.lean`, `rows17At_proved`) and the certificates of A1; at 18 its own program (A5).
- Check: re-read.

## Class D: misprints and wrong citations with no effect

All items of this class have the status *no effect* for the formal proof.

**D1. Sketch of the proof (Section 1.3): "|Π_f| is maximal".** p. 3, text line 97 (passage 92–98). The sketch defines
Π_f by maximal cardinality; Section 3 defines it by face sets that are maximal under inclusion (text lines 591–599).
The definition of Section 3 is the one used (and the one in Lean, `PiF`). Check: re-read.

**D2. Section 2: misprints.** p. 4, text line 185 (and text lines 257, 265, 271, 279, 282, 376, 377, 384).
2.5(1) "i ≤ i ≤ 3"; in 2.9 "p23" for p32, "V(Q1)", "V(f'')"; in 2.14 "(if |f| = 7)" for |f1|, "Q2 in f2" for f1;
in 2.15 "other than f_{i−1} and f_{i+1}"; "2m" for 2^m. The intended meaning is clear in each case. Check: located.

**D3. Lemma 3.6, list item 3, and the proof of 3.4 (text line 945): the type (3,6,5,3).** p. 14, text line 680. The
type (3,6,5,3) is not among the 36 types (we read it as a misprint for a mirror image of an existing type); the
statements that cite it are empty or need a reading of the type. Similarly (3,6,6^3 6) and (6^3 6,5,3) at text lines
866–873 are not written in the list of types. Check: located.

**D4. Proof of Lemma 3.4, text lines 886 and 927: "(3,9,6,3)".** p. 18, text line 886. It should be (3,9,3,6), the
sixth type of =S with a 9-face (also at text line 927). Check: re-read.

**D5. Proof of Lemma 3.4, text lines 898 and 901: citations.** p. 18, text line 897. Text line 898 cites "2.3(1) and
(2)" for |g| ≠ 5, which should be 2.3(4); text line 901 cites 3.2(2) for the chain (6,3,6,6), which should be 3.2(3).
Check: located.

**D6. Lemma 5.6, |f| = 12, item (b): "5.4(4b)" for the (5)-cluster.** p. 31, text line 1657. The (5)-cluster is item
2 of Lemma 5.4, so "5.4(4b)" should be "5.4(2)". No value changes. Check: re-read.

**D7. Lemma 5.6, |f| = 11, item (a): the zero set T0 contains (6,3,6).** p. 31, text line 1671. The printed zero set
T0 contains (6,3,6), the type of the cluster in this case; we read it as a misprint (as in item (c)). Check: located.

**D8. Lemma 5.6, |f| = 11, item (a): "5.4(8a,31,33)" and the repeated S(9,5^3,3).** p. 31, text line 1674 (passage
1672–1678). The third member of the union, S(9,5^3,3), is repeated and should be S(9,3,6); "8a" should be "8b". No
value changes. Check: re-read.

**D9. Lemma 5.6, |f| = 11, item (d): "|f5| = 5".** p. 31, text line 1688. "|f5|" should be "|f2|". Check: re-read.

**D10. Lemma 5.6, |f| = 10, item (a): "5.4(7,10a, 21)".** p. 32, text line 1711. "10a" should be "10b". No value
changes. Check: re-read.

**D11. Lemma 5.7(ii): the type "(5^3,3,9,5,9,5^3,3)".** p. 33, text line 1795. The last two blocks are swapped
relative to Lemma 5.4 item 36 and the Appendix, which write (5^3,3,9,5,9,3,5^3). No value changes. Check: re-read.

**D12. Section 5, Case 2.2.1: "and G contains no 32-cycles".** p. 40, text line 2156 (passage 2152–2156). The step
uses the standing hypothesis of the proof by contradiction; it could be stated where it is used. No effect. Check:
located.

## Places that we checked and found correct

Listed so that they are not reported again.

- Lemma 5.2, |f| = 5 (p. 25, text line 1288): Rule 10 sends 2/3 (not 3/2), and "ch*(f) ≤ −1 + 5·1/3 − 2/3 = 0" holds.
  The text rendering prints stacked fractions as two digits in either order.
- Definition of consecutive faces (p. 9, text line 393): "|E(f) ∩ E(f_i)| = 1 by 1.3" is correct for 3-connected
  graphs. (The interface of the formal proof also covers graphs that are not 3-connected and handles the exceptional
  faces separately; this is a point of the formalization, not of [HK13].)
- Lemma 3.3 does not list the type (6,6,3,6,6): correct, since the union has a boundary of length 17 or 18.
- Lemma 3.1: the statement is right; its justification is hard to follow as printed.
- The definitions of Section 4, and the numerical claims of Lemma 5.7: correct and tight.

## Limits of these notes

- The descriptions of the printed argument come from our working notes and our re-computations of 2026-11-29 to
  2026-12-01. The statuses come from the Lean files of this repository (2026-12-15). Where a status says *repairs* or
  *another route*, the named Lean theorems are the evidence; we did not re-prove the printed statements.
- Where the formal proof takes another route, these notes do not say whether the printed step can be completed; they
  say only that the formal proof does not need it.
- Where our case analyses "leave configurations that they do not refute", this means that the printed steps (or our
  model of them) do not exclude these configurations, not that such configurations occur in a graph.
- The page and line references were checked against the PDF and the text rendering; 22 of them were checked a second
  time with an independent page mapping (A1–A10, A13, A14, B1, B7, B13, B16, B18, C7, C19, C23, C25, and Lemma 3.4(3)
  at text line 616).
