/-
Erdős Problem 64 for cubic planar graphs: L11, chords between the faces across the edges of a face do not cross
(agent RP27).
-/
module

public import Erdos64.Planar.HK.S3.RefutePar
public import Erdos64.Planar.HK.S3.TreeSound
public import Erdos64.Planar.HK.S2.Base

/-!
# L11: no crossing chords

Let `D` be a dart and `f = face D` a normal face of length `K ≥ 4`. For a position `p < K`, `nbr D p` is the face
across the edge `p` of `f`. A chord is a pair of positions whose faces share an edge (`H.FaceAdj`).

`l11_core`: two chords `{a, b}` and `{c, e}` with four different positions do not cross. "Cross" is the test
`insideC` of `L9/LmCheck.lean`, written out: exactly one of `c`, `e` lies strictly inside the arc from `a` to `b`.

Proof (`l11_based`, after the change of the base dart to position `c`, `l11_nbr_rebase`): exactly one of `a`, `b`
(called `x`) lies strictly between `0` and `e`, and the other one (`y`) lies after `e` (`l11_cross_key`). A cycle `C`
of `G`:

* the arc of `f` from `fvert D 1` to `fvert D e`;
* the boundary of `nbr D e` from `fvert D e` to the first vertex `u` that is also on `nbr D 0`;
* the boundary of `nbr D 0` from `u` back to `fvert D 1`.

The edges of `C` are f-edges at the positions `1, …, e-1`, or edges of `nbr D e` or of `nbr D 0`. So `C` contains the
f-edge `x` (on `f` and `nbr D x`), but not the f-edge `y` (on `f` and `nbr D y`) and not the shared edge of `nbr D x`
and `nbr D y`. This contradicts PAR (`par_false_of_isCyc_exactly_one`, from the Jordan cut of a cycle).
The faces `nbr D p` (`p < K`) are different from `f` and from each other (`l11_nbr_inj`), and `nbr D p` meets `f`
only in `fvert D p` and `fvert D (p + 1)` (`l11_nbr_inter`; Lemma 1.3, `f` normal, `K ≥ 4`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.RP27

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Arithmetic -/

theorem l11_sub_mod {K x y : ℕ} (hx : x < K) (hy : y < K) :
    (x + K - y) % K = if y ≤ x then x - y else x + K - y := by
  split_ifs with h
  · rw [show x + K - y = x - y + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem l11_succ_mod {K x : ℕ} (hx : x < K) : (x + 1) % K = if x + 1 = K then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Two crossing chords seen from the position `c`: one of `a`, `b` lies strictly between `c` and `e`, the other one
strictly after `e`. -/
theorem l11_cross_key {K a b c e : ℕ} (ha : a < K) (hb : b < K) (hc : c < K) (he : e < K)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hcross : (0 < (c + K - a) % K ∧ (c + K - a) % K < (b + K - a) % K) ↔
      ¬ (0 < (e + K - a) % K ∧ (e + K - a) % K < (b + K - a) % K)) :
    (0 < (a + K - c) % K ∧ (a + K - c) % K < (e + K - c) % K ∧ (e + K - c) % K < (b + K - c) % K) ∨
      (0 < (b + K - c) % K ∧ (b + K - c) % K < (e + K - c) % K ∧ (e + K - c) % K < (a + K - c) % K) := by
  rw [l11_sub_mod hc ha, l11_sub_mod hb ha, l11_sub_mod he ha] at hcross
  rw [l11_sub_mod ha hc, l11_sub_mod he hc, l11_sub_mod hb hc]
  split_ifs at hcross ⊢ <;> omega

/-! ### The faces across the edges of a face -/

section F

variable (H : HK.HKData G) (D : G.Dart)

theorem l11_v0 (p : ℕ) : H.ρ.fvert (H.ρ.fdart D p).symm 0 = H.ρ.fvert D (p + 1) := by
  show (H.ρ.fdart D p).symm.fst = H.ρ.fvert D (p + 1)
  exact H.ρ.snd_fdart D p

theorem l11_v1 (p : ℕ) : H.ρ.fvert (H.ρ.fdart D p).symm 1 = H.ρ.fvert D p := by
  show (H.ρ.facePerm (H.ρ.fdart D p).symm).fst = (H.ρ.fdart D p).fst
  rw [H.ρ.fst_facePerm]
  rfl

/-- Two consecutive vertices of a face are an edge of the face. -/
theorem l11_edge_mem (d : G.Dart) (t : ℕ) :
    s(H.ρ.fvert d t, H.ρ.fvert d (t + 1)) ∈ H.ρ.faceEdges (H.ρ.face d) := by
  rw [← H.ρ.edge_fdart d t]
  have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart d t)
  rwa [H.ρ.face_fdart] at h

/-- The f-edge `p` is an edge of `nbr D p`. -/
theorem l11_fedge_nbr (p : ℕ) :
    s(H.ρ.fvert D p, H.ρ.fvert D (p + 1)) ∈ H.ρ.faceEdges (H.ρ.nbr D p) := by
  rw [← H.ρ.edge_fdart D p]
  exact H.ρ.edge_mem_faceEdges_symm (H.ρ.fdart D p)

theorem l11_mem0 (p : ℕ) : H.ρ.fvert D (p + 1) ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
  have h := H.ρ.fvert_mem_faceVerts_ex (H.ρ.fdart D p).symm 0
  rw [l11_v0 H D p] at h
  exact h

theorem l11_mem1 (p : ℕ) : H.ρ.fvert D p ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
  have h := H.ρ.fvert_mem_faceVerts_ex (H.ρ.fdart D p).symm 1
  rw [l11_v1 H D p] at h
  exact h

theorem l11_nbr_ne (p : ℕ) : H.ρ.nbr D p ≠ H.ρ.face D := by
  intro h
  apply H.face_ne_face_symm (H.ρ.fdart D p)
  rw [H.ρ.face_fdart]
  exact h.symm

theorem l11_inj {K : ℕ} (hKd : H.ρ.faceLen (H.ρ.face D) = K) {s t : ℕ} (hs : s < K) (ht : t < K)
    (h : H.ρ.fvert D s = H.ρ.fvert D t) : s = t :=
  H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hKd]; exact hs) (by rw [hKd]; exact ht) h

theorem l11_fvert_mod {K : ℕ} (hKd : H.ρ.faceLen (H.ρ.face D) = K) {p : ℕ} (hp : p < K) :
    H.ρ.fvert D ((p + 1) % K) = H.ρ.fvert D (p + 1) := by
  have h := fvert_succ_mod H D (p := p) (by rw [hKd]; exact hp)
  rwa [hKd] at h

/-- `nbr D p` meets `f` only in `fvert D p` and `fvert D (p + 1)`. -/
theorem l11_nbr_inter {K : ℕ} (hKd : H.ρ.faceLen (H.ρ.face D) = K) (hn : H.ρ.face D ∉ H.exc) (hK4 : 4 ≤ K)
    {p w : ℕ} (hp : p < K) (hw : w < K) (hm : H.ρ.fvert D w ∈ H.ρ.faceVerts (H.ρ.nbr D p)) :
    w = p ∨ w = (p + 1) % K := by
  have hq : (p + 1) % K < K := Nat.mod_lt _ (by omega)
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hwp, hwq⟩ := hne
  have hfn : H.ρ.face D ≠ H.ρ.nbr D p := (l11_nbr_ne H D p).symm
  have hwf := H.ρ.fvert_mem_faceVerts_ex D w
  have hpf := H.ρ.fvert_mem_faceVerts_ex D p
  have hqf := H.ρ.fvert_mem_faceVerts_ex D ((p + 1) % K)
  have hpn := l11_mem1 H D p
  have hqn : H.ρ.fvert D ((p + 1) % K) ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
    rw [l11_fvert_mod H D hKd hp]
    exact l11_mem0 H D p
  have hne1 : H.ρ.fvert D w ≠ H.ρ.fvert D p := fun h => hwp (l11_inj H D hKd hw hp h)
  have hne2 : H.ρ.fvert D w ≠ H.ρ.fvert D ((p + 1) % K) := fun h => hwq (l11_inj H D hKd hw hq h)
  obtain ⟨-, he1, -⟩ := H.lemma13 _ _ hfn (Or.inl hn) _ _ hne1 hwf hpf hm hpn
  obtain ⟨-, he2, -⟩ := H.lemma13 _ _ hfn (Or.inl hn) _ _ hne2 hwf hqf hm hqn
  have h1 := adj_pos_of_edge H D (p := w) (q := p) (by rw [hKd]; exact hw) (by rw [hKd]; exact hp) he1
  have h2 := adj_pos_of_edge H D (p := w) (q := (p + 1) % K) (by rw [hKd]; exact hw) (by rw [hKd]; exact hq) he2
  rw [hKd] at h1 h2
  have e1 := l11_succ_mod hp
  have e2 := l11_succ_mod hw
  have e3 := l11_succ_mod hq
  split_ifs at e1 e2 e3 <;> omega

/-- The faces across the edges of `f` are pairwise different. -/
theorem l11_nbr_inj {K : ℕ} (hKd : H.ρ.faceLen (H.ρ.face D) = K) (hn : H.ρ.face D ∉ H.exc) (hK4 : 4 ≤ K)
    {p q : ℕ} (hp : p < K) (hq : q < K) (hpq : p ≠ q) : H.ρ.nbr D p ≠ H.ρ.nbr D q := by
  intro h
  have hq' : (q + 1) % K < K := Nat.mod_lt _ (by omega)
  have h1 := l11_nbr_inter H D hKd hn hK4 hp hq (by rw [h]; exact l11_mem1 H D q)
  have h2 := l11_nbr_inter H D hKd hn hK4 hp hq'
    (by rw [h, l11_fvert_mod H D hKd hq]; exact l11_mem0 H D q)
  have e1 := l11_succ_mod hp
  have e2 := l11_succ_mod hq
  split_ifs at e1 e2 <;> omega

/-- The change of the base dart: `nbr (fdart D c) ((z + K - c) % K) = nbr D z`. -/
theorem l11_nbr_rebase {K : ℕ} (hKd : H.ρ.faceLen (H.ρ.face D) = K) {c z : ℕ} (hc : c < K) (hz : z < K) :
    H.ρ.nbr (H.ρ.fdart D c) ((z + K - c) % K) = H.ρ.nbr D z := by
  have hf : ∀ m n : ℕ, H.ρ.fdart (H.ρ.fdart D m) n = H.ρ.fdart D (m + n) := by
    intro m n
    unfold RotationSystem.fdart
    rw [← Function.iterate_add_apply, Nat.add_comm]
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart D c) ((z + K - c) % K)).symm = H.ρ.face (H.ρ.fdart D z).symm
  rw [hf, l11_sub_mod hz hc]
  split_ifs with h
  · rw [show c + (z - c) = z by omega]
  · rw [show c + (z + K - c) = z + K by omega, ← hKd, H.ρ.fdart_add_faceLen]

end F

/-! ### Cycle lists from a vertex function -/

theorem l11_pathEdges_range' {α : Type*} (g : ℕ → α) :
    ∀ (a n : ℕ), CycleList.pathEdges ((List.range' a (n + 1)).map g) =
      (List.range' a n).map (fun t => s(g t, g (t + 1)))
  | _, 0 => rfl
  | a, n + 1 => by
    have e1 : (List.range' a (n + 1 + 1)).map g = g a :: (List.range' (a + 1) (n + 1)).map g := rfl
    have e2 : (List.range' (a + 1) (n + 1)).map g = g (a + 1) :: (List.range' (a + 1 + 1) n).map g := rfl
    have e3 : (List.range' a (n + 1)).map (fun t => s(g t, g (t + 1))) =
        s(g a, g (a + 1)) :: (List.range' (a + 1) n).map (fun t => s(g t, g (t + 1))) := rfl
    rw [e1, e2, CycleList.pathEdges_cons_cons, ← e2, l11_pathEdges_range' g (a + 1) n, e3]

/-- The edges of the cycle list `g 0, …, g (N - 1)` when `g N = g 0`. -/
theorem l11_cycEdges {α : Type*} (g : ℕ → α) {N : ℕ} (hN : 0 < N) (hgN : g N = g 0) :
    CycleList.cycEdges ((List.range N).map g) = (List.range N).map (fun t => s(g t, g (t + 1))) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold CycleList.cycEdges
  have h1 : ((List.range (M + 1)).map g).take 1 = [g 0] := by
    rw [List.range_succ_eq_map, List.map_cons]
    rfl
  have h3 : (List.range (M + 1)).map g ++ [g (M + 1)] = (List.range (M + 1 + 1)).map g := by
    rw [List.range_succ (n := M + 1), List.map_append, List.map_cons, List.map_nil]
  rw [h1, ← hgN, h3, List.range_eq_range', List.range_eq_range', l11_pathEdges_range']

/-! ### The based form -/

/-- **L11, based form.** Positions `0 < x < e < y < K`: the chords `{0, e}` and `{x, y}` cross, which is absurd. -/
theorem l11_based (H : HK.HKData G) (D : G.Dart) {K : ℕ} (hKd : H.ρ.faceLen (H.ρ.face D) = K)
    (hn : H.ρ.face D ∉ H.exc) (hK4 : 4 ≤ K) {e x y : ℕ} (hx0 : 0 < x) (hxe : x < e) (hey : e < y)
    (hyK : y < K) (h0e : H.FaceAdj (H.ρ.nbr D 0) (H.ρ.nbr D e))
    (hxy : H.FaceAdj (H.ρ.nbr D x) (H.ρ.nbr D y)) : False := by
  classical
  -- the darts of `nbr D e` and `nbr D 0`
  obtain ⟨de, hde⟩ : ∃ d, d = (H.ρ.fdart D e).symm := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ d, d = (H.ρ.fdart D 0).symm := ⟨_, rfl⟩
  have hFe : H.ρ.face de = H.ρ.nbr D e := by rw [hde]; rfl
  have hF0 : H.ρ.face d0 = H.ρ.nbr D 0 := by rw [hd0]; rfl
  have hde0 : H.ρ.fvert de 0 = H.ρ.fvert D (e + 1) := by rw [hde]; exact l11_v0 H D e
  have hde1 : H.ρ.fvert de 1 = H.ρ.fvert D e := by rw [hde]; exact l11_v1 H D e
  have hd00 : H.ρ.fvert d0 0 = H.ρ.fvert D 1 := by rw [hd0]; exact l11_v0 H D 0
  have hd01 : H.ρ.fvert d0 1 = H.ρ.fvert D 0 := by rw [hd0]; exact l11_v1 H D 0
  obtain ⟨Le, hLe⟩ : ∃ L, H.ρ.faceLen (H.ρ.face de) = L := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L, H.ρ.faceLen (H.ρ.face d0) = L := ⟨_, rfl⟩
  have hinjE : ∀ s t, s < Le → t < Le → H.ρ.fvert de s = H.ρ.fvert de t → s = t := fun s t hs ht h =>
    H.ρ.fvert_injOn de (H.faceCycle _) (by rw [hLe]; exact hs) (by rw [hLe]; exact ht) h
  have hinj0 : ∀ s t, s < L0 → t < L0 → H.ρ.fvert d0 s = H.ρ.fvert d0 t → s = t := fun s t hs ht h =>
    H.ρ.fvert_injOn d0 (H.faceCycle _) (by rw [hL0]; exact hs) (by rw [hL0]; exact ht) h
  have hinjD : ∀ s t, s < K → t < K → H.ρ.fvert D s = H.ρ.fvert D t → s = t := fun s t hs ht h =>
    l11_inj H D hKd hs ht h
  have he1K : e + 1 < K := by omega
  have hmod1 : (0 + 1) % K = 1 := Nat.mod_eq_of_lt (by omega)
  have hmode : (e + 1) % K = e + 1 := Nat.mod_eq_of_lt he1K
  -- vertices of `nbr D e` and of `nbr D 0` off the f-edge are off `f`
  have hNE : ∀ s, 2 ≤ s → s < Le → H.ρ.fvert de s ∉ H.ρ.faceVerts (H.ρ.face D) := by
    intro s hs2 hsL hm
    obtain ⟨r, hr, hrv⟩ := (H.ρ.mem_faceVerts_iff_exists D _).1 hm
    rw [hKd] at hr
    have hmr : H.ρ.fvert D r ∈ H.ρ.faceVerts (H.ρ.nbr D e) := by
      rw [hrv, ← hFe]
      exact H.ρ.fvert_mem_faceVerts_ex de s
    rcases l11_nbr_inter H D hKd hn hK4 (by omega : e < K) hr hmr with h | h
    · have h1 : s = 1 := hinjE s 1 hsL (by omega) (by rw [← hrv, h, hde1])
      omega
    · rw [hmode] at h
      have h1 : s = 0 := hinjE s 0 hsL (by omega) (by rw [← hrv, h, hde0])
      omega
  have hN0 : ∀ s, 2 ≤ s → s < L0 → H.ρ.fvert d0 s ∉ H.ρ.faceVerts (H.ρ.face D) := by
    intro s hs2 hsL hm
    obtain ⟨r, hr, hrv⟩ := (H.ρ.mem_faceVerts_iff_exists D _).1 hm
    rw [hKd] at hr
    have hmr : H.ρ.fvert D r ∈ H.ρ.faceVerts (H.ρ.nbr D 0) := by
      rw [hrv, ← hF0]
      exact H.ρ.fvert_mem_faceVerts_ex d0 s
    rcases l11_nbr_inter H D hKd hn hK4 (by omega : 0 < K) hr hmr with h | h
    · have h1 : s = 1 := hinj0 s 1 hsL (by omega) (by rw [← hrv, h, hd01])
      omega
    · rw [hmod1] at h
      have h1 : s = 0 := hinj0 s 0 hsL (by omega) (by rw [← hrv, h, hd00])
      omega
  -- a common vertex of `nbr D 0` and `nbr D e`, at an index at least `2` of `de`
  obtain ⟨w, hw0, hwe⟩ : ∃ w, w ∈ H.ρ.faceVerts (H.ρ.nbr D 0) ∧ w ∈ H.ρ.faceVerts (H.ρ.nbr D e) := by
    obtain ⟨s, hs0, hse⟩ := h0e
    induction s using Sym2.ind with
    | h a b => exact ⟨a, (mem_faceVerts_of_mem_faceEdges H hs0).1, (mem_faceVerts_of_mem_faceEdges H hse).1⟩
  obtain ⟨t, htL, hwt⟩ := (H.ρ.mem_faceVerts_iff_exists de w).1 (by rw [hFe]; exact hwe)
  rw [hLe] at htL
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have hwf : w ∈ H.ρ.faceVerts (H.ρ.face D) := by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rw [← hwt, hde0]
        exact H.ρ.fvert_mem_faceVerts_ex D _
      · rw [← hwt, hde1]
        exact H.ρ.fvert_mem_faceVerts_ex D _
    obtain ⟨r, hr, hrv⟩ := (H.ρ.mem_faceVerts_iff_exists D w).1 hwf
    rw [hKd] at hr
    have h1 := l11_nbr_inter H D hKd hn hK4 (by omega : 0 < K) hr (by rw [hrv]; exact hw0)
    rw [hmod1] at h1
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · have h2 : r = e + 1 := hinjD r (e + 1) hr he1K (by rw [hrv, ← hwt, hde0])
      omega
    · have h2 : r = e := hinjD r e hr (by omega) (by rw [hrv, ← hwt, hde1])
      omega
  -- the first index `i ≥ 2` of `de` on `nbr D 0`
  have hex : ∃ s, 2 ≤ s ∧ s < Le ∧ H.ρ.fvert de s ∈ H.ρ.faceVerts (H.ρ.nbr D 0) :=
    ⟨t, ht2, htL, by rw [hwt]; exact hw0⟩
  obtain ⟨i, ⟨hi2, hiL, hiu⟩, hmin⟩ : ∃ i, (2 ≤ i ∧ i < Le ∧ H.ρ.fvert de i ∈ H.ρ.faceVerts (H.ρ.nbr D 0)) ∧
      ∀ s, s < i → ¬ (2 ≤ s ∧ s < Le ∧ H.ρ.fvert de s ∈ H.ρ.faceVerts (H.ρ.nbr D 0)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  obtain ⟨j, hjL, hju⟩ := (H.ρ.mem_faceVerts_iff_exists d0 (H.ρ.fvert de i)).1 (by rw [hF0]; exact hiu)
  rw [hL0] at hjL
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have huf : H.ρ.fvert de i ∈ H.ρ.faceVerts (H.ρ.face D) := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [← hju, hd00]
        exact H.ρ.fvert_mem_faceVerts_ex D _
      · rw [← hju, hd01]
        exact H.ρ.fvert_mem_faceVerts_ex D _
    exact hNE i hi2 hiL huf
  -- the vertex function of the cycle
  obtain ⟨g, g1, g2, g3⟩ : ∃ g : ℕ → V, (∀ t, t < e → g t = H.ρ.fvert D (t + 1)) ∧
      (∀ t, e ≤ t → t < e + i - 1 → g t = H.ρ.fvert de (t - e + 2)) ∧
      (∀ t, e + i - 1 ≤ t → g t = H.ρ.fvert d0 (t - (e + i - 1) + j + 1)) := by
    refine ⟨fun t => if t < e then H.ρ.fvert D (t + 1) else if t < e + i - 1 then H.ρ.fvert de (t - e + 2)
      else H.ρ.fvert d0 (t - (e + i - 1) + j + 1), fun t ht => if_pos ht, fun t h1 h2 => ?_, fun t h => ?_⟩
    · show (if t < e then _ else _) = _
      rw [if_neg (show ¬ t < e by omega), if_pos h2]
    · show (if t < e then _ else _) = _
      rw [if_neg (show ¬ t < e by omega), if_neg (show ¬ t < e + i - 1 by omega)]
  -- every edge of the cycle is an f-edge of the arc, or an edge of `nbr D e` or of `nbr D 0`
  have hstep : ∀ t, (∃ r, 1 ≤ r ∧ r < e ∧ s(g t, g (t + 1)) = s(H.ρ.fvert D r, H.ρ.fvert D (r + 1))) ∨
      s(g t, g (t + 1)) ∈ H.ρ.faceEdges (H.ρ.face de) ∨ s(g t, g (t + 1)) ∈ H.ρ.faceEdges (H.ρ.face d0) := by
    intro t
    rcases Nat.lt_or_ge (t + 1) e with h | h
    · left
      refine ⟨t + 1, by omega, h, ?_⟩
      rw [g1 t (by omega), g1 (t + 1) h]
    rcases Nat.lt_or_ge t e with h' | h'
    · right; left
      have ht : t + 1 = e := by omega
      have k1 : H.ρ.fvert D (t + 1) = H.ρ.fvert de 1 := by rw [ht, hde1]
      rw [g1 t h', g2 (t + 1) (by omega) (by omega), k1, show t + 1 - e + 2 = 1 + 1 by omega]
      exact l11_edge_mem H de 1
    rcases Nat.lt_or_ge (t + 1) (e + i - 1) with h2 | h2
    · right; left
      rw [g2 t h' (by omega), g2 (t + 1) (by omega) h2, show t + 1 - e + 2 = (t - e + 2) + 1 by omega]
      exact l11_edge_mem H de _
    rcases Nat.lt_or_ge t (e + i - 1) with h3 | h3
    · right; right
      rw [g2 t h' h3, g3 (t + 1) h2, show t - e + 2 = i by omega, ← hju,
        show t + 1 - (e + i - 1) + j + 1 = j + 1 by omega]
      exact l11_edge_mem H d0 j
    · right; right
      rw [g3 t h3, g3 (t + 1) (by omega),
        show t + 1 - (e + i - 1) + j + 1 = (t - (e + i - 1) + j + 1) + 1 by omega]
      exact l11_edge_mem H d0 _
  have hadj : ∀ t, G.Adj (g t) (g (t + 1)) := by
    intro t
    rcases hstep t with ⟨r, -, -, hr⟩ | h | h
    · apply adj_of_mem_faceEdges H (f := H.ρ.face D)
      rw [hr]
      exact l11_edge_mem H D r
    · exact adj_of_mem_faceEdges H h
    · exact adj_of_mem_faceEdges H h
  -- the length and the closing vertex
  obtain ⟨N, hN⟩ : ∃ N, N = e + (i - 1) + (L0 - 1 - j) := ⟨_, rfl⟩
  have hg0 : g 0 = H.ρ.fvert D 1 := g1 0 (by omega)
  have hgN : g N = g 0 := by
    rw [g3 N (by omega), hg0, show N - (e + i - 1) + j + 1 = L0 by omega, ← hL0, H.ρ.fvert_faceLen, hd00]
  -- injectivity on `0, …, N - 1`
  have hBC : ∀ t1 t2, e ≤ t1 → t1 < e + i - 1 → e + i - 1 ≤ t2 → t2 < N → g t1 ≠ g t2 := by
    intro t1 t2 h1 h2 h3 h4 heq
    rw [g2 t1 h1 h2, g3 t2 h3] at heq
    have hon : H.ρ.fvert de (t1 - e + 2) ∈ H.ρ.faceVerts (H.ρ.nbr D 0) := by
      rw [heq, ← hF0]
      exact H.ρ.fvert_mem_faceVerts_ex d0 _
    rcases Nat.lt_or_ge (t1 - e + 2) i with hs | hs
    · exact hmin _ hs ⟨by omega, by omega, hon⟩
    · rw [show t1 - e + 2 = i by omega, ← hju] at heq
      have := hinj0 _ _ (by omega) (by omega) heq
      omega
  have hAf : ∀ t, t < e → g t ∈ H.ρ.faceVerts (H.ρ.face D) := fun t ht => by
    rw [g1 t ht]
    exact H.ρ.fvert_mem_faceVerts_ex D _
  have hBf : ∀ t, e ≤ t → t < e + i - 1 → g t ∉ H.ρ.faceVerts (H.ρ.face D) := fun t h1 h2 => by
    rw [g2 t h1 h2]
    exact hNE _ (by omega) (by omega)
  have hCf : ∀ t, e + i - 1 ≤ t → t < N → g t ∉ H.ρ.faceVerts (H.ρ.face D) := fun t h1 h2 => by
    rw [g3 t h1]
    exact hN0 _ (by omega) (by omega)
  have hginj : ∀ t1 t2, t1 < N → t2 < N → g t1 = g t2 → t1 = t2 := by
    intro t1 t2 ht1 ht2 heq
    rcases Nat.lt_or_ge t1 e with a1 | a1 <;> rcases Nat.lt_or_ge t2 e with a2 | a2
    · rw [g1 t1 a1, g1 t2 a2] at heq
      have := hinjD _ _ (by omega) (by omega) heq
      omega
    · exfalso
      have hm : g t2 ∈ H.ρ.faceVerts (H.ρ.face D) := by rw [← heq]; exact hAf t1 a1
      rcases Nat.lt_or_ge t2 (e + i - 1) with b2 | b2
      · exact hBf t2 a2 b2 hm
      · exact hCf t2 b2 ht2 hm
    · exfalso
      have hm : g t1 ∈ H.ρ.faceVerts (H.ρ.face D) := by rw [heq]; exact hAf t2 a2
      rcases Nat.lt_or_ge t1 (e + i - 1) with b1 | b1
      · exact hBf t1 a1 b1 hm
      · exact hCf t1 b1 ht1 hm
    · rcases Nat.lt_or_ge t1 (e + i - 1) with b1 | b1 <;> rcases Nat.lt_or_ge t2 (e + i - 1) with b2 | b2
      · rw [g2 t1 a1 b1, g2 t2 a2 b2] at heq
        have := hinjE _ _ (by omega) (by omega) heq
        omega
      · exact absurd heq (hBC t1 t2 a1 b1 b2 ht2)
      · exact absurd heq.symm (hBC t2 t1 a2 b2 b1 ht1)
      · rw [g3 t1 b1, g3 t2 b2] at heq
        have := hinj0 _ _ (by omega) (by omega) heq
        omega
  -- the cycle
  have hcyc : Erdos64.IsCyc G.Adj ((List.range N).map g) := by
    refine ⟨by rw [List.length_map, List.length_range]; omega, ?_,
      RotationSystem.isPath_map_range G.Adj g hadj N, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro t1 ht1 t2 ht2 heq
      exact hginj t1 t2 (List.mem_range.1 ht1) (List.mem_range.1 ht2) heq
    · intro a b ha hb
      obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have ha' : a = g 0 := by
        rw [hM, List.range_succ_eq_map] at ha
        simpa using ha.symm
      have hb' : b = g M := by
        rw [hM, List.range_succ] at hb
        simpa using hb.symm
      subst ha' hb'
      have h := hadj M
      rw [show M + 1 = N by omega, hgN] at h
      exact h
  have hcE := l11_cycEdges g (N := N) (by omega) hgN
  -- the faces
  have hFx : H.ρ.face D ≠ H.ρ.nbr D x := (l11_nbr_ne H D x).symm
  have hFy : H.ρ.face D ≠ H.ρ.nbr D y := (l11_nbr_ne H D y).symm
  have hFe' : H.ρ.face D ≠ H.ρ.nbr D e := (l11_nbr_ne H D e).symm
  have hF0' : H.ρ.face D ≠ H.ρ.nbr D 0 := (l11_nbr_ne H D 0).symm
  have hxy' : H.ρ.nbr D x ≠ H.ρ.nbr D y := l11_nbr_inj H D hKd hn hK4 (by omega) hyK (by omega)
  have hxe' : H.ρ.nbr D x ≠ H.ρ.nbr D e := l11_nbr_inj H D hKd hn hK4 (by omega) (by omega) (by omega)
  have hx0' : H.ρ.nbr D x ≠ H.ρ.nbr D 0 := l11_nbr_inj H D hKd hn hK4 (by omega) (by omega) (by omega)
  have hye' : H.ρ.nbr D y ≠ H.ρ.nbr D e := l11_nbr_inj H D hKd hn hK4 hyK (by omega) (by omega)
  have hy0' : H.ρ.nbr D y ≠ H.ρ.nbr D 0 := l11_nbr_inj H D hKd hn hK4 hyK (by omega) (by omega)
  obtain ⟨s23, a23, b23⟩ := hxy
  refine par_false_of_isCyc_exactly_one H hFx hFy hxy' (l11_edge_mem H D x) (l11_fedge_nbr H D x)
    (l11_edge_mem H D y) (l11_fedge_nbr H D y) a23 b23 hcyc (Or.inl ⟨?_, ?_, ?_⟩)
  · -- the f-edge `x` is on the cycle
    rw [hcE]
    refine List.mem_map.2 ⟨x - 1, List.mem_range.2 (by omega), ?_⟩
    show s(g (x - 1), g (x - 1 + 1)) = s(H.ρ.fvert D x, H.ρ.fvert D (x + 1))
    rw [g1 (x - 1) (by omega), g1 (x - 1 + 1) (by omega), show x - 1 + 1 = x by omega]
  · -- the f-edge `y` is not on the cycle
    rw [hcE]
    intro hm
    obtain ⟨t, -, ht⟩ := List.mem_map.1 hm
    have ht' : s(g t, g (t + 1)) = s(H.ρ.fvert D y, H.ρ.fvert D (y + 1)) := ht
    rcases hstep t with ⟨r, hr1, hre, hr⟩ | h | h
    · rw [ht'] at hr
      rcases Sym2.eq_iff.1 hr with ⟨h1, -⟩ | ⟨h1, -⟩
      · have := hinjD _ _ hyK (by omega) h1
        omega
      · have := hinjD _ _ hyK (by omega) h1
        omega
    · rw [ht', hFe] at h
      exact edge_not_three_faces H hFy hFe' hye' (l11_edge_mem H D y) (l11_fedge_nbr H D y) h
    · rw [ht', hF0] at h
      exact edge_not_three_faces H hFy hF0' hy0' (l11_edge_mem H D y) (l11_fedge_nbr H D y) h
  · -- the shared edge of `nbr D x` and `nbr D y` is not on the cycle
    rw [hcE]
    intro hm
    obtain ⟨t, -, ht⟩ := List.mem_map.1 hm
    have ht' : s(g t, g (t + 1)) = s23 := ht
    rcases hstep t with ⟨r, -, -, hr⟩ | h | h
    · have hf : s23 ∈ H.ρ.faceEdges (H.ρ.face D) := by
        rw [← ht', hr]
        exact l11_edge_mem H D r
      exact edge_not_three_faces H hFx hFy hxy' hf a23 b23
    · rw [ht', hFe] at h
      exact edge_not_three_faces H hxy' hxe' hye' a23 b23 h
    · rw [ht', hF0] at h
      exact edge_not_three_faces H hxy' hx0' hy0' a23 b23 h

/-! ### The general form -/

/-- **L11.** Let `f = face D` be normal, of length `K ≥ 4`. Let `a, b, c, e < K` be four different positions such
that exactly one of `c`, `e` lies strictly inside the arc from `a` to `b` (the test `insideC K a b`). Then the faces
across the f-edges `a` and `b` and the faces across the f-edges `c` and `e` are not both adjacent pairs. -/
theorem l11_core (H : HK.HKData G) (D : G.Dart) {K : ℕ} (hKd : H.ρ.faceLen (H.ρ.face D) = K)
    (hn : H.ρ.face D ∉ H.exc) (hK4 : 4 ≤ K) {a b c e : ℕ} (ha : a < K) (hb : b < K) (hc : c < K) (he : e < K)
    (hnd : [a, b, c, e].Nodup)
    (hcross : (0 < (c + K - a) % K ∧ (c + K - a) % K < (b + K - a) % K) ↔
      ¬ (0 < (e + K - a) % K ∧ (e + K - a) % K < (b + K - a) % K))
    (hab : H.FaceAdj (H.ρ.nbr D a) (H.ρ.nbr D b)) (hce : H.FaceAdj (H.ρ.nbr D c) (H.ρ.nbr D e)) : False := by
  have hab' : a ≠ b := fun h => by subst h; simp at hnd
  have hac' : a ≠ c := fun h => by subst h; simp at hnd
  have hae' : a ≠ e := fun h => by subst h; simp at hnd
  have hbc' : b ≠ c := fun h => by subst h; simp at hnd
  have hbe' : b ≠ e := fun h => by subst h; simp at hnd
  have hce' : c ≠ e := fun h => by subst h; simp at hnd
  have key := l11_cross_key ha hb hc he hab' hac' hae' hbc' hbe' hce' hcross
  have hfc : H.ρ.face (H.ρ.fdart D c) = H.ρ.face D := H.ρ.face_fdart D c
  have hKd' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D c)) = K := by rw [hfc, hKd]
  have hn' : H.ρ.face (H.ρ.fdart D c) ∉ H.exc := by rw [hfc]; exact hn
  have h0 : H.ρ.nbr (H.ρ.fdart D c) 0 = H.ρ.nbr D c := rfl
  have hE := l11_nbr_rebase H D hKd hc he
  have hA := l11_nbr_rebase H D hKd hc ha
  have hB := l11_nbr_rebase H D hKd hc hb
  have hmK : ∀ z, (z + K - c) % K < K := fun z => Nat.mod_lt _ (by omega)
  rcases key with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact l11_based H (H.ρ.fdart D c) hKd' hn' hK4 h1 h2 h3 (hmK b)
      (by rw [h0, hE]; exact hce) (by rw [hA, hB]; exact hab)
  · exact l11_based H (H.ρ.fdart D c) hKd' hn' hK4 h1 h2 h3 (hmK a)
      (by rw [h0, hE]; exact hce) (by rw [hB, hA]; exact H.faceAdj_comm hab)

end Erdos64.Planar.HK.S3.Tree.RP27

end

#print axioms Erdos64.Planar.HK.S3.Tree.RP27.l11_based
#print axioms Erdos64.Planar.HK.S3.Tree.RP27.l11_core
