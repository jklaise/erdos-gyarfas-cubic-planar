/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 2 (agent R3P, 2026-12-10): the
forced arc at the end of a cluster's path (cubic completion). The face on the other side of the f-edge after the
path end runs along the cluster's outer boundary through the vertices of type degree 3, up to the first vertex of
type degree 2.
-/
module

public import Erdos64.Planar.HK.S3.ConstructCluster
public import Erdos64.Planar.L9.LmCheck

/-!
# Builder soundness, part 2: the forced arc (cubic completion)

* Type data (Boolean, computable): `tnbrs` (type neighbours), `arcR` (S17B's arc R: the outer path from the last path
  vertex through type degree 3 up to the first type degree 2), `triAt` / `findTri` (three consecutive vertices of a
  type face), `innerNbr`, `arcOKR` (every step of the arc has its two type faces).
* `rot_three`: in a cubic graph, `rot a = b` and `rot c = a` give `rot b = c`.
* `rot_fstep`: along any face, `rot` turns the reversed `k`-th dart into the `(k + 1)`-th dart.
* `tri_fvert`: three consecutive vertices of a type face are three consecutive vertices of the real face.
* `gap_arcR`: for a cluster `c` with `arcOKR c.T`, the face read from the reversed f-dart after the path end has the
  arc vertices `arcR c.T` at the positions `1, 2, …` (the darts between them are its darts `1, 2, …`).
C4.5 (tops off `f`) is not used here: the arc is read on the real face, whatever that face is.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Type data -/

/-- The neighbours of `v` in the type (over the edges of all faces). -/
def tnbrs (T : ClusterType) (v : ℕ) : List ℕ :=
  dedupN (T.faces.flatMap fun F =>
    (List.range F.length).filterMap fun k =>
      let a := ((F[k]?).map Fin.val).getD 0
      let b := ((F[(k + 1) % F.length]?).map Fin.val).getD 0
      if a == v then some b else if b == v then some a else none)

def takeArc (T : ClusterType) : List ℕ → List ℕ
  | [] => []
  | v :: vs => if (tnbrs T v).length == 3 then v :: takeArc T vs else [v]

/-- S17B's forced arc R: from the last path vertex along the outer path through the vertices of type degree 3, up to
the first vertex of type degree 2. -/
def arcR (T : ClusterType) : List ℕ :=
  match T.outer.map Fin.val with
  | [] => []
  | v :: vs => v :: takeArc T vs

/-- `x, w, u` are the vertices at the positions `k`, `k + 1`, `k + 2` (cyclically) of face `m`. -/
def triAt (T : ClusterType) (m k x w u : ℕ) : Bool :=
  match T.faces[m]? with
  | none => false
  | some F =>
    decide (k < F.length) && (F[k]?).map Fin.val == some x &&
      (F[(k + 1) % F.length]?).map Fin.val == some w && (F[(k + 2) % F.length]?).map Fin.val == some u

def findTri (T : ClusterType) (x w u : ℕ) : Option (ℕ × ℕ) :=
  ((List.range T.faces.length).flatMap fun m =>
    (List.range ((T.faces[m]?).getD []).length).map fun k => (m, k)).find? fun mk => triAt T mk.1 mk.2 x w u

/-- The third type neighbour of `w` (besides `u` and `w'`). -/
def innerNbr (T : ClusterType) (u w w' : ℕ) : Option ℕ :=
  (tnbrs T w).find? fun x => x != u && x != w'

/-- The arc data check: the arc starts at the last path vertex, the last row face carries `arc[1], arc[0], P[L-1]`,
and at every inner arc vertex the two type faces carry `x, w, u` and `w', w, x`. -/
def arcOKR (T : ClusterType) : Bool :=
  let a := arcR T
  let P := T.path.map Fin.val
  decide (2 ≤ a.length) && decide (2 ≤ P.length) && a.all (fun v => decide (v < T.n)) &&
    a.getD 0 0 == P.getD (P.length - 1) 0 && decide (P.getD (P.length - 2) 0 < T.n) &&
    (findTri T (a.getD 1 0) (a.getD 0 0) (P.getD (P.length - 2) 0)).isSome &&
    (List.range (a.length - 2)).all fun j =>
      match innerNbr T (a.getD j 0) (a.getD (j + 1) 0) (a.getD (j + 2) 0) with
      | none => false
      | some x => decide (x < T.n) && (findTri T x (a.getD (j + 1) 0) (a.getD j 0)).isSome &&
          (findTri T (a.getD (j + 2) 0) (a.getD (j + 1) 0) x).isSome

/-! ### The rotation at a cubic vertex -/

theorem dart_eq_of {d e : G.Dart} (h1 : d.fst = e.fst) (h2 : d.snd = e.snd) : d = e :=
  SimpleGraph.Dart.ext d e (Prod.ext h1 h2)

/-- In a cubic graph, `rot a = b` and `rot c = a` give `rot b = c`. -/
theorem rot_three (H : HK.HKData G) {a b c : G.Dart} (hab : H.ρ.rot a = b) (hca : H.ρ.rot c = a) :
    H.ρ.rot b = c := by
  rw [← hab, ← hca]
  exact H.ρ.rot_rot_rot H.cubic c

/-- Along a face: `rot` turns the reversed `k`-th dart into the `(k + 1)`-th dart. -/
theorem rot_fstep (H : HK.HKData G) (D0 : G.Dart) (k : ℕ) {d e : G.Dart}
    (hd1 : d.fst = H.ρ.fvert D0 (k + 1)) (hd2 : d.snd = H.ρ.fvert D0 k)
    (he1 : e.fst = H.ρ.fvert D0 (k + 1)) (he2 : e.snd = H.ρ.fvert D0 (k + 2)) : H.ρ.rot d = e := by
  have hd : d = (H.ρ.fdart D0 k).symm := by
    apply dart_eq_of
    · rw [hd1, SimpleGraph.Dart.symm_toProd]
      exact (H.ρ.snd_fdart D0 k).symm
    · rw [hd2, SimpleGraph.Dart.symm_toProd]
      rfl
  have he : e = H.ρ.fdart D0 (k + 1) := by
    apply dart_eq_of
    · rw [he1]
      rfl
    · rw [he2]
      exact (H.ρ.snd_fdart D0 (k + 1)).symm
  rw [hd, he, H.ρ.fdart_succ, H.ρ.facePerm_apply]

/-! ### Type faces on the real faces -/

/-- The image of a type vertex given by its number. -/
noncomputable def phiN {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (v : ℕ) : V :=
  if h : v < c.T.n then c.φ ⟨v, h⟩ else c.d₀.fst

theorem phiN_val {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (v : Fin c.T.n) : phiN c v.val = c.φ v := by
  simp [phiN, v.isLt]

/-- A position of a type face, read on the real face (any index, modulo the length). -/
theorem fvert_dart_mod {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : Fin c.T.faces.length) (i : ℕ)
    (hpos : 0 < (c.T.faces.get m).length) :
    H.ρ.fvert (c.dart m) i = c.φ ((c.T.faces.get m).get ⟨i % (c.T.faces.get m).length, Nat.mod_lt _ hpos⟩) := by
  have hlen := c.dart_len m
  have h1 : H.ρ.fvert (c.dart m) i = H.ρ.fvert (c.dart m) (i % (c.T.faces.get m).length) := by
    rw [HK.S3.fvert_eq_iff_mod H (c.dart m), hlen, Nat.mod_mod]
  rw [h1]
  exact c.dart_vert m ⟨i % (c.T.faces.get m).length, Nat.mod_lt _ hpos⟩

theorem tri_fvert {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m k x w u : ℕ}
    (h : triAt c.T m k x w u = true) :
    ∃ hm : m < c.T.faces.length,
      H.ρ.fvert (c.dart ⟨m, hm⟩) k = phiN c x ∧ H.ρ.fvert (c.dart ⟨m, hm⟩) (k + 1) = phiN c w ∧
        H.ρ.fvert (c.dart ⟨m, hm⟩) (k + 2) = phiN c u := by
  unfold triAt at h
  rcases hF : c.T.faces[m]? with _ | F
  · rw [hF] at h
    simp at h
  rw [hF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk, hx⟩, hw⟩, hu⟩ := h
  obtain ⟨hm, hFm⟩ := List.getElem?_eq_some_iff.1 hF
  refine ⟨hm, ?_⟩
  have hget : c.T.faces.get ⟨m, hm⟩ = F := by simpa using hFm
  subst hget
  have hpos : 0 < (c.T.faces.get ⟨m, hm⟩).length := by omega
  have key : ∀ i y, ((c.T.faces.get ⟨m, hm⟩)[i % (c.T.faces.get ⟨m, hm⟩).length]?).map Fin.val = some y →
      H.ρ.fvert (c.dart ⟨m, hm⟩) i = phiN c y := by
    intro i y hy
    rw [fvert_dart_mod c ⟨m, hm⟩ i hpos]
    obtain ⟨v, hv, hvy⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨hi, hFi⟩ := List.getElem?_eq_some_iff.1 hv
    rw [← hvy, phiN_val]
    congr 1
  refine ⟨key k x ?_, key (k + 1) w hw, key (k + 2) u hu⟩
  rw [Nat.mod_eq_of_lt hk]
  exact hx

theorem findTri_spec {T : ClusterType} {x w u m k : ℕ} (h : findTri T x w u = some (m, k)) :
    triAt T m k x w u = true := by
  unfold findTri at h
  have h2 := List.find?_some h
  exact h2

/-! ### The forced arc -/

/-- **The forced arc at the path end.** For a cluster `c` whose type passes `arcOKR`, the face on the other side of
the f-edge after the path end, read from the reversed f-dart, has the arc vertices of `arcR c.T` at its positions
`1, 2, …, |arc|` (the darts between them are its darts). -/
theorem gap_arcR {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hok : arcOKR c.T = true) :
    ∀ j, j + 1 < (arcR c.T).length →
      (H.ρ.fdart (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm (j + 1)).fst = phiN c ((arcR c.T).getD j 0) ∧
      (H.ρ.fdart (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm (j + 1)).snd =
        phiN c ((arcR c.T).getD (j + 1) 0) := by
  unfold arcOKR at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    Option.isSome_iff_exists] at hok
  obtain ⟨⟨⟨⟨⟨⟨hA2, hP2⟩, hAn⟩, hA0⟩, hPn⟩, ⟨⟨mY, kY⟩, hY⟩⟩, hsteps⟩ := hok
  have hlenP : (c.T.path.map Fin.val).length = c.T.path.length := by simp
  have hP2' : 2 ≤ c.T.path.length := by rw [← hlenP]; exact hP2
  set A := arcR c.T with hAdef
  set L := c.T.path.length - 1 with hLdef
  set d0 := (H.ρ.fdart c.d₀ L).symm with hd0
  have hpath : ∀ i, i < c.T.path.length →
      phiN c ((c.T.path.map Fin.val).getD i 0) = H.ρ.fvert c.d₀ i := by
    intro i hi
    have e1 : (c.T.path.map Fin.val).getD i 0 = (c.T.path.get ⟨i, hi⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [e1, phiN_val]
    exact c.path_eq ⟨i, hi⟩
  have hvE : phiN c (A.getD 0 0) = H.ρ.fvert c.d₀ L := by
    rw [hA0, hlenP, hpath (c.T.path.length - 1) (by omega)]
  have hvE1 : phiN c ((c.T.path.map Fin.val).getD ((c.T.path.map Fin.val).length - 2) 0) =
      H.ρ.fvert c.d₀ (L - 1) := by
    rw [hlenP, hpath (c.T.path.length - 2) (by omega)]
    congr 1
  have hL1 : L - 1 + 1 = L := by omega
  have hL2 : L - 1 + 2 = L + 1 := by omega
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hmY, hY0, hY1, hY2⟩ := tri_fvert c (findTri_spec hY)
    have hrb : H.ρ.rot (H.ρ.fdart c.d₀ (L - 1)).symm = H.ρ.fdart c.d₀ L := by
      apply rot_fstep H c.d₀ (L - 1)
      · show (H.ρ.fdart c.d₀ (L - 1)).snd = _
        exact H.ρ.snd_fdart c.d₀ (L - 1)
      · show (H.ρ.fdart c.d₀ (L - 1)).fst = _
        rfl
      · rw [hL1]
        rfl
      · rw [hL2]
        exact H.ρ.snd_fdart c.d₀ L
    have hrc : H.ρ.rot (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).symm = (H.ρ.fdart c.d₀ (L - 1)).symm := by
      apply rot_fstep H (c.dart ⟨mY, hmY⟩) kY
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).snd = _
        exact H.ρ.snd_fdart _ kY
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).fst = _
        rfl
      · show (H.ρ.fdart c.d₀ (L - 1)).snd = _
        rw [hY1, hvE, H.ρ.snd_fdart, hL1]
      · show (H.ρ.fdart c.d₀ (L - 1)).fst = _
        rw [hY2, hvE1]
        rfl
    have ha := rot_three H hrb hrc
    have h1 : H.ρ.fdart d0 (0 + 1) = H.ρ.rot (H.ρ.fdart c.d₀ L) := by
      rw [H.ρ.fdart_succ, H.ρ.fdart_zero, H.ρ.facePerm_apply, hd0, SimpleGraph.Dart.symm_symm]
    rw [h1, ha]
    refine ⟨?_, ?_⟩
    · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).snd = _
      rw [H.ρ.snd_fdart, hY1]
    · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).fst = _
      exact hY0
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hst := hsteps j (by omega)
    rcases hx : innerNbr c.T (A.getD j 0) (A.getD (j + 1) 0) (A.getD (j + 2) 0) with _ | x
    · rw [hx] at hst
      simp at hst
    rw [hx] at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hst
    obtain ⟨⟨hxn, ⟨⟨mY, kY⟩, hY⟩⟩, ⟨⟨mZ, kZ⟩, hZ⟩⟩ := hst
    obtain ⟨hmY, hY0, hY1, hY2⟩ := tri_fvert c (findTri_spec hY)
    obtain ⟨hmZ, hZ0, hZ1, hZ2⟩ := tri_fvert c (findTri_spec hZ)
    have hra' : H.ρ.rot (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).symm = (H.ρ.fdart d0 (j + 1)).symm := by
      apply rot_fstep H (c.dart ⟨mY, hmY⟩) kY
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).snd = _
        exact H.ρ.snd_fdart _ kY
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).fst = _
        rfl
      · show (H.ρ.fdart d0 (j + 1)).snd = _
        rw [ih2, hY1]
      · show (H.ρ.fdart d0 (j + 1)).fst = _
        rw [ih1, hY2]
    have hrc' : H.ρ.rot (H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) kZ).symm = (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).symm := by
      apply rot_fstep H (c.dart ⟨mZ, hmZ⟩) kZ
      · show (H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) kZ).snd = _
        exact H.ρ.snd_fdart _ kZ
      · show (H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) kZ).fst = _
        rfl
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).snd = _
        rw [H.ρ.snd_fdart, hY1, hZ1]
      · show (H.ρ.fdart (c.dart ⟨mY, hmY⟩) kY).fst = _
        rw [hZ2]
        exact hY0
    have ha := rot_three H hra' hrc'
    have h2 : H.ρ.fdart d0 (j + 1 + 1) = H.ρ.rot (H.ρ.fdart d0 (j + 1)).symm := by
      rw [H.ρ.fdart_succ, H.ρ.facePerm_apply]
    rw [h2, ha]
    refine ⟨?_, ?_⟩
    · show (H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) kZ).snd = _
      rw [H.ρ.snd_fdart, hZ1]
    · show (H.ρ.fdart (c.dart ⟨mZ, hmZ⟩) kZ).fst = _
      exact hZ0

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.rot_three
#print axioms Erdos64.Planar.L9.rot_fstep
#print axioms Erdos64.Planar.L9.tri_fvert
#print axioms Erdos64.Planar.L9.gap_arcR
