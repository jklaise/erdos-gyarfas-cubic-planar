/-
Erdős Problem 64 for cubic planar graphs: the route lemma for one cluster (the generic part of R1 of
the M-row), and the pilot instance at `|f| = 15`. Agent MROW, pilot P2 (2026-12-01).
-/
module

public import Erdos64.Planar.HK.S3.Cluster
public import Erdos64.Planar.HK.S2.BaseItems

/-!
# Routes through a cluster

Let `c` be a cluster of the face `f`, of the oriented type `X`. A *route* of `X` is a list `Q` of
vertices of `X` from the first to the last vertex of the path `P(X)`, with no repeated entry, whose
consecutive entries are consecutive on an internal face of `X`, and whose entries off `P(X)` are
*safe*. The Boolean check `ClusterType.routeOK X Q` tests this on the type data. Safety has three
sufficient tests, each sound for every cluster of the type (no contact condition is assumed):

* `safe0B` (S0): `v` is off the path and lies on an internal face that has an edge of the path. In `G`
  the common vertices of that face and `f` are the ends of the path edge (Lemma 1.3).
* `safe1B` (S1): `v` lies on three internal faces. A vertex of `G` lies on three faces only.
* `safe2B` (S2): `v` lies on an internal face `A` whose two neighbours of `v` pass S0 or S1. A common
  vertex of `A` and `f` would lie on a common edge of `A` and `f`, and its other end is such a
  neighbour.

`Cluster.exists_isCyc_route`: a route `Q` gives a cycle of `G` of length `|f| + |Q| - |P|`, namely the
images of `Q` followed by the arc of `f` from the end of `P(c)` back to its start. The value of the
route is `|Q| - |P|` (the `ω` of [HK] 4.1). `Cluster.exists_isCyc_route_of_eq` takes the type as a
parameter, so that the route of an instance is plain data checked by `decide`.

Pilot instance (`HKData.route15_hk02`): a cluster of type `(3,5)` (key 2, either orientation) on a
face of length `15` gives a cycle of length `16`, which `noU7` forbids.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset

namespace ClusterType

variable (X : ClusterType)

/-- The entries `oa`, `ob` (as options) are consecutive, in one of the two orders, on the internal
face `m`. -/
def consecOB (m : Fin X.faces.length) (oa ob : Option (Fin X.n)) : Bool :=
  (List.range (X.faces.get m).length).any fun j =>
    ((X.faces.get m)[j]? == oa && (X.faces.get m)[(j + 1) % (X.faces.get m).length]? == ob) ||
      ((X.faces.get m)[j]? == ob && (X.faces.get m)[(j + 1) % (X.faces.get m).length]? == oa)

/-- `a` and `b` are consecutive on some internal face. -/
def adjB (a b : Fin X.n) : Bool :=
  (List.finRange X.faces.length).any fun m => X.consecOB m (some a) (some b)

/-- Consecutive entries of the list are consecutive on internal faces. -/
def chainB : List (Fin X.n) → Bool
  | a :: b :: l => X.adjB a b && chainB (b :: l)
  | _ => true

/-- S0: `v` is not on the path and lies on an internal face that has an edge of the path. -/
def safe0B (v : Fin X.n) : Bool :=
  !(X.path.contains v) && (List.finRange X.faces.length).any fun m =>
    (X.faces.get m).contains v && (List.range (X.path.length - 1)).any fun k =>
      X.consecOB m X.path[k]? X.path[k + 1]?

/-- S1: `v` lies on three distinct internal faces. -/
def safe1B (v : Fin X.n) : Bool :=
  (List.finRange X.faces.length).any fun m₁ => (List.finRange X.faces.length).any fun m₂ =>
    (List.finRange X.faces.length).any fun m₃ =>
      decide (m₁ ≠ m₂) && decide (m₁ ≠ m₃) && decide (m₂ ≠ m₃) && (X.faces.get m₁).contains v &&
        (X.faces.get m₂).contains v && (X.faces.get m₃).contains v

/-- S0 or S1. -/
def baseB (v : Fin X.n) : Bool := X.safe0B v || X.safe1B v

/-- S2: `v` lies on an internal face `m`, and each neighbour of `v` on `m` passes S0 or S1. -/
def safe2B (v : Fin X.n) : Bool :=
  (List.finRange X.faces.length).any fun m =>
    (X.faces.get m).contains v && (List.range (X.faces.get m).length).all fun j =>
      ((X.faces.get m)[j]? != some v ||
          Option.all X.baseB (X.faces.get m)[(j + 1) % (X.faces.get m).length]?) &&
        ((X.faces.get m)[(j + 1) % (X.faces.get m).length]? != some v ||
          Option.all X.baseB (X.faces.get m)[j]?)

/-- The safety test of a route entry: on the path, or S0, S1 or S2. -/
def safeB (v : Fin X.n) : Bool := X.path.contains v || X.baseB v || X.safe2B v

/-- The route check: at least two entries, no repeated entry, from the first to the last vertex of
the path, consecutive entries consecutive on internal faces, every entry safe. -/
def routeOK (Q : List (Fin X.n)) : Bool :=
  decide (2 ≤ Q.length) && decide Q.Nodup && (Q.head? == X.path.head?) &&
    (Q.getLast? == X.path.getLast?) && X.chainB Q && Q.all X.safeB

end ClusterType

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Walking `L * k` more steps along a face of length `L` gives the same vertex. -/
theorem route_fvert_add_mul (H : HKData G) (E : G.Dart) (j : ℕ) : ∀ k : ℕ,
    H.ρ.fvert E (j + H.ρ.faceLen (H.ρ.face E) * k) = H.ρ.fvert E j
  | 0 => by rw [Nat.mul_zero, Nat.add_zero]
  | k + 1 => by
    rw [Nat.mul_succ, ← Nat.add_assoc,
      H.ρ.fvert_add_faceLen E (j + H.ρ.faceLen (H.ρ.face E) * k), route_fvert_add_mul H E j k]

/-- The walking coordinates of a face are periodic with the face length. -/
theorem route_fvert_mod (H : HKData G) (E : G.Dart) (n : ℕ) :
    H.ρ.fvert E n = H.ρ.fvert E (n % H.ρ.faceLen (H.ρ.face E)) := by
  conv_lhs => rw [← Nat.mod_add_div n (H.ρ.faceLen (H.ρ.face E))]
  exact route_fvert_add_mul H E _ _

namespace Cluster

variable {H : HKData G} {f : H.ρ.Face}

/-- The vertex of the internal face `m` at position `t` is the image of the type vertex there. -/
theorem route_vert (c : Cluster H f) (m : Fin c.T.faces.length) {t : ℕ} {x : Fin c.T.n}
    (h : (c.T.faces.get m)[t]? = some x) : H.ρ.fvert (c.dart m) t = c.φ x := by
  obtain ⟨ht, hx⟩ := List.getElem?_eq_some_iff.1 h
  subst hx
  exact c.dart_vert m ⟨t, ht⟩

/-- The same at the position after `j`, read modulo the face length. -/
theorem route_vert_succ (c : Cluster H f) (m : Fin c.T.faces.length) {j : ℕ} {y : Fin c.T.n}
    (h : (c.T.faces.get m)[(j + 1) % (c.T.faces.get m).length]? = some y) :
    H.ρ.fvert (c.dart m) (j + 1) = c.φ y := by
  rw [route_fvert_mod H (c.dart m) (j + 1), c.dart_len m]
  exact c.route_vert m h

/-- The meaning of `consecOB`. -/
theorem route_consec (c : Cluster H f) {m : Fin c.T.faces.length} {oa ob : Option (Fin c.T.n)}
    (h : c.T.consecOB m oa ob = true) :
    ∃ j < (c.T.faces.get m).length,
      ((c.T.faces.get m)[j]? = oa ∧ (c.T.faces.get m)[(j + 1) % (c.T.faces.get m).length]? = ob) ∨
      ((c.T.faces.get m)[j]? = ob ∧ (c.T.faces.get m)[(j + 1) % (c.T.faces.get m).length]? = oa) := by
  unfold ClusterType.consecOB at h
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  exact h

/-- Entries that are consecutive on an internal face are adjacent in `G`. -/
theorem route_adj (c : Cluster H f) {a b : Fin c.T.n} (h : c.T.adjB a b = true) :
    G.Adj (c.φ a) (c.φ b) := by
  unfold ClusterType.adjB at h
  simp only [List.any_eq_true, List.mem_finRange, true_and] at h
  obtain ⟨m, hm⟩ := h
  obtain ⟨j, -, hc⟩ := c.route_consec hm
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← c.route_vert m h1, ← c.route_vert_succ m h2]
    exact H.ρ.adj_fvert_succ (c.dart m) j
  · rw [← c.route_vert m h1, ← c.route_vert_succ m h2]
    exact (H.ρ.adj_fvert_succ (c.dart m) j).symm

/-- A list that passes `chainB` is mapped to a path of `G`. -/
theorem route_isPath (c : Cluster H f) : ∀ Q : List (Fin c.T.n), c.T.chainB Q = true →
    Erdos64.IsPath G.Adj (Q.map c.φ)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: Q, h => by
    simp only [ClusterType.chainB, Bool.and_eq_true] at h
    show Erdos64.IsPath G.Adj (c.φ a :: c.φ b :: Q.map c.φ)
    exact CycleList.isPath_cons_cons.2 ⟨c.route_adj h.1, c.route_isPath (b :: Q) h.2⟩

/-- The pair of two consecutive vertices of an internal face is an edge of that face of `G`. -/
theorem route_edge_face (c : Cluster H f) (m : Fin c.T.faces.length) (j : ℕ) :
    s(H.ρ.fvert (c.dart m) j, H.ρ.fvert (c.dart m) (j + 1)) ∈
      H.ρ.faceEdges (H.ρ.face (c.dart m)) := by
  rw [← H.ρ.edge_fdart (c.dart m) j]
  have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart (c.dart m) j)
  rwa [H.ρ.face_fdart] at h

/-- An edge of the path of `c` is an edge of `f`. -/
theorem route_pedge_f (c : Cluster H f) {k : ℕ} (hk : k + 1 < c.T.path.length) :
    s(c.φ (c.T.path[k]'(by omega)), c.φ (c.T.path[k + 1]'hk)) ∈ H.ρ.faceEdges f := by
  have h1 : c.φ (c.T.path[k]'(by omega)) = H.ρ.fvert c.d₀ k := c.path_eq ⟨k, by omega⟩
  have h2 : c.φ (c.T.path[k + 1]'hk) = H.ρ.fvert c.d₀ (k + 1) := c.path_eq ⟨k + 1, hk⟩
  rw [h1, h2, ← H.ρ.edge_fdart c.d₀ k]
  have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart c.d₀ k)
  rwa [H.ρ.face_fdart, c.face_d₀] at h

/-- Soundness of S0. -/
theorem route_safe0 (c : Cluster H f) {v : Fin c.T.n} (h : c.T.safe0B v = true) :
    c.φ v ∉ H.ρ.faceVerts f := by
  intro hvf
  unfold ClusterType.safe0B at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    List.mem_range] at h
  obtain ⟨hnp, m, hvm, k, hk, hc⟩ := h
  have hnp' : v ∉ c.T.path := by simpa using hnp
  have hk1 : k + 1 < c.T.path.length := by omega
  have hka : c.T.path[k]? = some (c.T.path[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hkb : c.T.path[k + 1]? = some (c.T.path[k + 1]'hk1) := List.getElem?_eq_getElem hk1
  obtain ⟨j, -, hj⟩ := c.route_consec hc
  rw [hka, hkb] at hj
  have he_f := c.route_pedge_f hk1
  have he_m : s(c.φ (c.T.path[k]'(by omega)), c.φ (c.T.path[k + 1]'hk1)) ∈
      H.ρ.faceEdges (H.ρ.face (c.dart m)) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← c.route_vert m h1, ← c.route_vert_succ m h2]
      exact c.route_edge_face m j
    · rw [Sym2.eq_swap, ← c.route_vert m h1, ← c.route_vert_succ m h2]
      exact c.route_edge_face m j
  have hvm' : c.φ v ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) :=
    (c.mem_face_iff m v).1 (List.contains_iff_mem.1 hvm)
  have hx := H.common_vertex_mem_edge (c.dart_face_ne m)
    (Or.inl (c.normal_of_mem_faceSet (c.face_dart_mem_faceSet m))) he_m he_f hvm' hvf
  rcases Sym2.mem_iff.1 hx with hx | hx
  · exact hnp' (by rw [c.inj hx]; exact List.getElem_mem _)
  · exact hnp' (by rw [c.inj hx]; exact List.getElem_mem _)

/-- Soundness of S1. -/
theorem route_safe1 (c : Cluster H f) {v : Fin c.T.n} (h : c.T.safe1B v = true) :
    c.φ v ∉ H.ρ.faceVerts f := by
  intro hvf
  unfold ClusterType.safe1B at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq] at h
  obtain ⟨m₁, m₂, m₃, ⟨⟨⟨⟨⟨h12, h13⟩, h23⟩, hv1⟩, hv2⟩, hv3⟩⟩ := h
  have hv : ∀ m, (c.T.faces.get m).contains v = true →
      c.φ v ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) :=
    fun m hm => (c.mem_face_iff m v).1 (List.contains_iff_mem.1 hm)
  have hne : ∀ {a b : Fin c.T.faces.length}, a ≠ b →
      H.ρ.face (c.dart a) ≠ H.ρ.face (c.dart b) :=
    fun hab h => hab (c.dart_face_injective h)
  exact c.dart_face_ne m₃ (H.eq_of_faces_at_vertex (hv m₁ hv1) (hv m₂ hv2) (hne h12) (hv m₃ hv3)
    hvf (hne h13).symm (hne h23).symm (c.dart_face_ne m₁).symm (c.dart_face_ne m₂).symm)

/-- Soundness of S0 or S1. -/
theorem route_base (c : Cluster H f) {v : Fin c.T.n} (h : c.T.baseB v = true) :
    c.φ v ∉ H.ρ.faceVerts f := by
  unfold ClusterType.baseB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact c.route_safe0 h
  · exact c.route_safe1 h

/-- Soundness of S2. -/
theorem route_safe2 (c : Cluster H f) {v : Fin c.T.n} (h : c.T.safe2B v = true) :
    c.φ v ∉ H.ρ.faceVerts f := by
  intro hvf
  unfold ClusterType.safe2B at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨m, hvm, hall⟩ := h
  have hvm' : c.φ v ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) :=
    (c.mem_face_iff m v).1 (List.contains_iff_mem.1 hvm)
  obtain ⟨e, hem, hef, hve⟩ := H.ρ.exists_common_edge H.cubic (c.dart_face_ne m) hvm' hvf
  obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists (c.dart m) e).1 hem
  rw [H.ρ.edge_fdart] at hve hef
  have hj' : j < (c.T.faces.get m).length := by rw [← c.dart_len m]; exact hj
  have hmod : (j + 1) % (c.T.faces.get m).length < (c.T.faces.get m).length :=
    Nat.mod_lt _ (by omega)
  obtain ⟨hA, hB⟩ := hall j hj'
  have ha : (c.T.faces.get m)[j]? = some ((c.T.faces.get m)[j]'hj') :=
    List.getElem?_eq_getElem hj'
  have hb : (c.T.faces.get m)[(j + 1) % (c.T.faces.get m).length]? =
      some ((c.T.faces.get m)[(j + 1) % (c.T.faces.get m).length]'hmod) :=
    List.getElem?_eq_getElem hmod
  rw [c.route_vert m ha, c.route_vert_succ m hb] at hve hef
  rcases Sym2.mem_iff.1 hve with hx | hx
  · -- `v` is the entry at `j`: its neighbour at `j + 1` passes S0 or S1
    have hv := c.inj hx
    rw [ha, hb, hv] at hA
    simp only [bne_self_eq_false, Bool.false_or, Option.all_some] at hA
    exact c.route_base hA (H.mem_faceVerts_of_mem_faceEdges hef (Sym2.mem_iff.2 (Or.inr rfl)))
  · -- `v` is the entry at `j + 1`: its neighbour at `j` passes S0 or S1
    have hv := c.inj hx
    rw [ha, hb, hv] at hB
    simp only [bne_self_eq_false, Bool.false_or, Option.all_some] at hB
    exact c.route_base hB (H.mem_faceVerts_of_mem_faceEdges hef (Sym2.mem_iff.2 (Or.inl rfl)))

/-- A safe entry off the path is mapped off `f`. -/
theorem route_not_mem_f (c : Cluster H f) {v : Fin c.T.n} (hs : c.T.safeB v = true)
    (hp : v ∉ c.T.path) : c.φ v ∉ H.ρ.faceVerts f := by
  unfold ClusterType.safeB at hs
  simp only [Bool.or_eq_true] at hs
  rcases hs with (hs | hs) | hs
  · exact absurd (List.contains_iff_mem.1 hs) hp
  · exact c.route_base hs
  · exact c.route_safe2 hs

/-- The route lemma (generic part of R1): a route `Q` of the type of `c` gives a cycle of `G` of length
`|f| + |Q| - |P(c)|`: the images of `Q`, then the arc of `f` from the end of `P(c)` back to its
start. -/
theorem exists_isCyc_route (c : Cluster H f) (Q : List (Fin c.T.n)) (hQ : c.T.routeOK Q = true)
    (hf : c.T.path.length < H.ρ.faceLen f) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + c.T.path.length = H.ρ.faceLen f + Q.length := by
  unfold ClusterType.routeOK at hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hQ
  obtain ⟨⟨⟨⟨⟨h2, hnd⟩, hhead⟩, hlast⟩, hch⟩, hsafe⟩ := hQ
  have htd := H.faceCycle (H.ρ.face c.d₀)
  have hn : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  -- the path is not empty
  have hp1 : 1 ≤ c.T.path.length := by
    by_contra hcon
    have hnil : c.T.path = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, List.head?_nil, List.head?_eq_none_iff] at hhead
    rw [hhead] at h2
    simp at h2
  have hP0 : c.T.path.head? = some (c.T.path[0]'(by omega)) := by
    rw [List.head?_eq_getElem?]
    exact List.getElem?_eq_getElem _
  have hPl : c.T.path.getLast? = some (c.T.path[c.T.path.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem _
  have hφ0 : c.φ (c.T.path[0]'(by omega)) = H.ρ.fvert c.d₀ 0 := c.path_eq ⟨0, by omega⟩
  have hφl : c.φ (c.T.path[c.T.path.length - 1]'(by omega)) =
      H.ρ.fvert c.d₀ (c.T.path.length - 1) := c.path_eq ⟨c.T.path.length - 1, by omega⟩
  -- the arc `R` of `f` off the path; with the start of the path appended it is a walk along `f`
  obtain ⟨R, hR⟩ : ∃ R : List V,
      R = (List.range' c.T.path.length (H.ρ.faceLen f - c.T.path.length)).map
        (H.ρ.fvert c.d₀) := ⟨_, rfl⟩
  have hRx : R ++ [H.ρ.fvert c.d₀ 0] =
      (List.range' c.T.path.length (H.ρ.faceLen f - c.T.path.length + 1)).map
        (H.ρ.fvert c.d₀) := by
    rw [hR, List.range'_concat, List.map_append, List.map_cons, List.map_nil,
      show c.T.path.length + 1 * (H.ρ.faceLen f - c.T.path.length) =
        H.ρ.faceLen (H.ρ.face c.d₀) by omega, H.ρ.fvert_faceLen c.d₀]
  -- no vertex of the route is on `R`
  have hdisj : ∀ x ∈ Q.map c.φ, ∀ y ∈ R, x ≠ y := by
    intro x hx y hy hxy
    obtain ⟨v, hvQ, rfl⟩ := List.mem_map.1 hx
    rw [hR, H.ρ.mem_map_fvert_range'] at hy
    obtain ⟨j, hj1, hj2, rfl⟩ := hy
    by_cases hvp : v ∈ c.T.path
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvp
      have h1 : c.φ (c.T.path[i]) = H.ρ.fvert c.d₀ i := c.path_eq ⟨i, hi⟩
      rw [h1] at hxy
      have := H.ρ.fvert_injOn c.d₀ htd (by omega) (by omega) hxy
      omega
    · have hmem := H.ρ.fvert_mem_faceVerts c.d₀ j
      rw [c.face_d₀, ← hxy] at hmem
      exact c.route_not_mem_f (hsafe v hvQ) hvp hmem
  -- the chain
  have hchQ : List.IsChain G.Adj (Q.map c.φ) :=
    (isPath_iff_isChain G.Adj _).1 (c.route_isPath Q hch)
  have hchR : List.IsChain G.Adj (R ++ [H.ρ.fvert c.d₀ 0]) := by
    rw [hRx]
    exact H.ρ.isChain_map_fvert_range' c.d₀ _ _
  have hQl : (Q.map c.φ).getLast? = some (H.ρ.fvert c.d₀ (c.T.path.length - 1)) := by
    rw [List.getLast?_map, hlast, hPl]
    simp [hφl]
  have hRh : (R ++ [H.ρ.fvert c.d₀ 0]).head? = some (H.ρ.fvert c.d₀ c.T.path.length) := by
    rw [hRx]
    exact RotationSystem.head?_map_range' (H.ρ.fvert c.d₀) (by omega)
  have hJ : ∀ x ∈ (Q.map c.φ).getLast?, ∀ y ∈ (R ++ [H.ρ.fvert c.d₀ 0]).head?, G.Adj x y := by
    intro x hx y hy
    rw [Option.mem_def, hQl] at hx
    rw [Option.mem_def, hRh] at hy
    have hx' : H.ρ.fvert c.d₀ (c.T.path.length - 1) = x := Option.some.inj hx
    have hy' : H.ρ.fvert c.d₀ c.T.path.length = y := Option.some.inj hy
    rw [← hx', ← hy']
    have := H.ρ.adj_fvert_succ c.d₀ (c.T.path.length - 1)
    rwa [Nat.sub_add_cancel hp1] at this
  have hchain : List.IsChain G.Adj ((Q.map c.φ ++ R) ++ [H.ρ.fvert c.d₀ 0]) := by
    rw [List.append_assoc]
    exact List.isChain_append.2 ⟨hchQ, hchR, hJ⟩
  have hhead' : (Q.map c.φ ++ R).head? = some (H.ρ.fvert c.d₀ 0) := by
    rw [List.head?_append, List.head?_map, hhead, hP0]
    simp [hφ0]
  have hlen : (Q.map c.φ ++ R).length = Q.length + (H.ρ.faceLen f - c.T.path.length) := by
    rw [List.length_append, List.length_map, hR, List.length_map, List.length_range']
  refine ⟨Q.map c.φ ++ R, isCyc_of_isChain (by omega) ?_ hhead' hchain, by omega⟩
  refine List.nodup_append.2 ⟨List.Nodup.map c.inj hnd, ?_, hdisj⟩
  rw [hR]
  exact H.ρ.nodup_map_fvert_range' c.d₀ htd (by omega)

/-- The route lemma for a cluster of a given oriented type `X`; the route is data of `X`, so that a
`decide` on the type data checks it. -/
theorem exists_isCyc_route_of_eq (c : Cluster H f) {X : ClusterType} (hX : c.T = X)
    (Q : List (Fin X.n)) (hQ : X.routeOK Q = true) (hf : X.path.length < H.ρ.faceLen f) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + X.path.length = H.ρ.faceLen f + Q.length := by
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  subst hX
  exact exists_isCyc_route ⟨_, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len,
    dart_vert⟩ Q hQ hf

end Cluster

/-- A list of natural numbers as vertices of `X` (entries `≥ X.n` are dropped). Route data are written
with this map, so that a table of routes for many types is one `decide +kernel`. -/
def ClusterType.toFin (X : ClusterType) (l : List ℕ) : List (Fin X.n) :=
  l.filterMap fun i => if h : i < X.n then some ⟨i, h⟩ else none

end Erdos64.Planar.HK.S3

namespace Erdos64.Planar.HK.HKData

open S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (H : HKData G)

/-- The exclusion form of R1 (the form the T-lists use). Let `rs` be a table of oriented types with
route data, each route checked by `routeOK` and of value `d`, with `|f| + d ∈ U7`. Then no cluster of `f`
has a type of the table. -/
theorem route_exclude {f : H.ρ.Face} (c : Cluster H f) (d : ℕ) (rs : List (ClusterType × List ℕ))
    (hrs : ∀ p ∈ rs, p.1.routeOK (ClusterType.toFin p.1 p.2) = true ∧
      (ClusterType.toFin p.1 p.2).length = p.1.path.length + d)
    (hU : H.ρ.faceLen f + d ∈ U7) (hP : ∀ p ∈ rs, p.1.path.length < H.ρ.faceLen f)
    (hc : ∃ p ∈ rs, c.T = p.1) : False := by
  obtain ⟨p, hp, hX⟩ := hc
  obtain ⟨hok, hl⟩ := hrs p hp
  obtain ⟨l, hcyc, hlen⟩ := c.exists_isCyc_route_of_eq hX (ClusterType.toFin p.1 p.2) hok (hP p hp)
  exact H.noU7 l hcyc (by rw [show l.length = H.ρ.faceLen f + d by omega]; exact hU)

/-- Route data of the pilot P2: the type `(3,5)` (key 2) in both orientations, value `1`. The route
`P[0], apex, P[1], P[2]` replaces the path edge of the chain `3`-face by its other two edges. -/
def route15Pilot : List (S3.ClusterType × List ℕ) := [(hk02, [0, 3, 1, 2]), (hk02.mirror, [2, 1, 3, 0])]

theorem route15Pilot_ok : ∀ p ∈ route15Pilot, p.1.routeOK (S3.ClusterType.toFin p.1 p.2) = true ∧
    (S3.ClusterType.toFin p.1 p.2).length = p.1.path.length + 1 ∧ p.1.path.length < 15 := by
  decide +kernel

/-- Pilot P2 (one route instance of R1 at `|f| = 15`, value `d = 1`). A cluster of type `(3,5)`
(key 2, in either orientation) on a face of length `15` gives a cycle of length `16`, which `noU7`
forbids. -/
theorem route15_hk02 {f : H.ρ.Face} (c : Cluster H f) (hX : c.T = hk02 ∨ c.T = hk02.mirror)
    (h15 : H.ρ.faceLen f = 15) : False :=
  H.route_exclude c 1 route15Pilot
    (fun p hp => ⟨(route15Pilot_ok p hp).1, (route15Pilot_ok p hp).2.1⟩) (by rw [h15]; decide)
    (fun p hp => by rw [h15]; exact (route15Pilot_ok p hp).2.2)
    (by
      rcases hX with hX | hX
      · exact ⟨(hk02, [0, 3, 1, 2]), by simp [route15Pilot], hX⟩
      · exact ⟨(hk02.mirror, [2, 1, 3, 0]), by simp [route15Pilot], hX⟩)

end Erdos64.Planar.HK.HKData

#print axioms Erdos64.Planar.HK.S3.Cluster.exists_isCyc_route
#print axioms Erdos64.Planar.HK.S3.Cluster.exists_isCyc_route_of_eq
#print axioms Erdos64.Planar.HK.HKData.route_exclude
#print axioms Erdos64.Planar.HK.HKData.route15_hk02
