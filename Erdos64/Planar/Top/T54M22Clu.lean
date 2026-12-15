/-
Erdős Problem 64 for cubic planar graphs: the vertex control of cluster routes for the FAM kill (agent T54M,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M22Famb
public import Erdos64.Planar.Top.T54M22C1
public import Erdos64.Planar.Top.T54M21RunSb

/-!
# Cluster routes: vertex control

For a cluster `c` and a type label `i`:
* `lab_on_row`: if `onRowB c.T i`, then `c.φ i` lies on the f-neighbour `nbr c.d₀ k` of a path edge `k`.
* `lab_adj`: if `tAdjL c.T i y`, then `c.φ i` and `c.φ y` are adjacent in G.
* `route_ctl`: for a route whose labels satisfy `onRowB ∨ twoRowNbrs`, every vertex of the route lies on such an
  f-neighbour or has two distinct G-neighbours on such f-neighbours (the vertex control of `famBlocks_false`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem taPath_eq (T : ClusterType) (k : ℕ) (hk : k < T.path.length) : taPath T k = (T.path.get ⟨k, hk⟩).val := by
  unfold taPath
  rw [getD_map_val _ k hk]

/-- A face that holds the reversed path edge `k` is the f-neighbour `nbr c.d₀ k`. -/
theorem row_face {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (r : ℕ) (hr : r < c.T.faces.length) (k : ℕ)
    (hk : k + 1 < c.T.path.length)
    (hh : holdsD (taFace c.T r) (taPath c.T (k + 1)) (taPath c.T k) = true) :
    H.ρ.face (c.dart ⟨r, hr⟩) = H.ρ.nbr c.d₀ k := by
  unfold holdsD at hh
  rw [taFace_get c.T ⟨r, hr⟩] at hh
  simp only [List.any_eq_true, List.mem_range, List.length_map, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨idx, hidx, h1, h2⟩ := hh
  have hlen : 0 < (c.T.faces.get ⟨r, hr⟩).length := by omega
  rw [getD_map_val _ idx hidx, taPath_eq c.T (k + 1) hk] at h1
  rw [getD_map_val _ _ (Nat.mod_lt _ hlen), taPath_eq c.T k (by omega)] at h2
  exact S1315.row_face_nbr_w c ⟨r, hr⟩ ⟨idx, hidx⟩ ⟨_, Nat.mod_lt _ hlen⟩ rfl ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    (Fin.ext h1) (Fin.ext h2)

/-- **A label on a row face is a vertex of an f-neighbour of a path edge.** -/
theorem lab_on_row {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (i : ℕ) (hi : i < c.T.n)
    (h : onRowB c.T i = true) : ∃ k, k + 1 < c.T.path.length ∧ c.φ ⟨i, hi⟩ ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ k) := by
  unfold onRowB at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨r, hr, k, hk, hh, hmem⟩ := h
  refine ⟨k, by omega, ?_⟩
  rw [← row_face c r hr k (by omega) hh]
  rw [taFace_get c.T ⟨r, hr⟩, List.mem_map] at hmem
  obtain ⟨lab, hlab, hval⟩ := hmem
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hlab
  have e : c.φ ⟨i, hi⟩ = c.φ ((c.T.faces.get ⟨r, hr⟩).get ⟨idx, hidx⟩) := by
    congr 1
    exact Fin.ext hval.symm
  rw [e, ← c.dart_vert]
  exact H.ρ.fvert_mem_faceVerts_ex _ _

/-- **Type-adjacent labels are adjacent in G.** -/
theorem lab_adj {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (i y : ℕ) (hi : i < c.T.n) (hy : y < c.T.n)
    (h : tAdjL c.T i y = true) : G.Adj (c.φ ⟨i, hi⟩) (c.φ ⟨y, hy⟩) := by
  unfold tAdjL at h
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, hr, idx, hidx, h⟩ := h
  rw [taFace_get c.T ⟨r, hr⟩, List.length_map] at hidx h
  have hlen : 0 < (c.T.faces.get ⟨r, hr⟩).length := by omega
  rw [getD_map_val _ idx hidx, getD_map_val _ _ (Nat.mod_lt _ hlen)] at h
  have hadj : G.Adj (c.φ ((c.T.faces.get ⟨r, hr⟩).get ⟨idx, hidx⟩))
      (c.φ ((c.T.faces.get ⟨r, hr⟩).get ⟨_, Nat.mod_lt idx.succ hlen⟩)) := by
    have e := fdart_edge_lab c ⟨r, hr⟩ idx hidx
    have ha := (H.ρ.fdart (c.dart ⟨r, hr⟩) idx).adj
    have hm : (H.ρ.fdart (c.dart ⟨r, hr⟩) idx).edge ∈ G.edgeSet := (H.ρ.fdart (c.dart ⟨r, hr⟩) idx).edge_mem
    rw [e] at hm
    exact hm
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : (⟨i, hi⟩ : Fin c.T.n) = (c.T.faces.get ⟨r, hr⟩).get ⟨idx, hidx⟩ := Fin.ext h1.symm
    have e2 : (⟨y, hy⟩ : Fin c.T.n) = (c.T.faces.get ⟨r, hr⟩).get ⟨_, Nat.mod_lt idx.succ hlen⟩ := Fin.ext h2.symm
    rw [e1, e2]
    exact hadj
  · have e1 : (⟨y, hy⟩ : Fin c.T.n) = (c.T.faces.get ⟨r, hr⟩).get ⟨idx, hidx⟩ := Fin.ext h1.symm
    have e2 : (⟨i, hi⟩ : Fin c.T.n) = (c.T.faces.get ⟨r, hr⟩).get ⟨_, Nat.mod_lt idx.succ hlen⟩ := Fin.ext h2.symm
    rw [e1, e2]
    exact hadj.symm

theorem mem_toFin {X : ClusterType} {l : List ℕ} {x : Fin X.n} (h : x ∈ ClusterType.toFin X l) : x.val ∈ l := by
  unfold ClusterType.toFin at h
  obtain ⟨i, hi, hx⟩ := List.mem_filterMap.1 h
  split_ifs at hx with hlt
  · cases hx
    exact hi

/-- **Vertex control of a cluster route.** -/
theorem route_ctl {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (Q : List ℕ)
    (hQ : Q.all (fun x => onRowB c.T x || twoRowNbrs c.T x) = true) :
    ∀ z ∈ (ClusterType.toFin c.T Q).map c.φ, (∃ k, k + 1 < c.T.path.length ∧ z ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ k)) ∨
      ∃ y1 y2, y1 ≠ y2 ∧ G.Adj z y1 ∧ G.Adj z y2 ∧
        (∃ k, k + 1 < c.T.path.length ∧ y1 ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ k)) ∧
        (∃ k, k + 1 < c.T.path.length ∧ y2 ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ k)) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  have hxQ := mem_toFin hx
  have hc := (List.all_eq_true.1 hQ) x.val hxQ
  simp only [Bool.or_eq_true] at hc
  rcases hc with h | h
  · left
    exact lab_on_row c x.val x.isLt h
  · right
    unfold twoRowNbrs at h
    rw [decide_eq_true_eq] at h
    obtain ⟨y1, hy1, y2, hy2, hne⟩ : ∃ y1 ∈ (List.range c.T.n).filter (fun y => tAdjL c.T x.val y && onRowB c.T y),
        ∃ y2 ∈ (List.range c.T.n).filter (fun y => tAdjL c.T x.val y && onRowB c.T y), y1 ≠ y2 := by
      rcases hL : (List.range c.T.n).filter (fun y => tAdjL c.T x.val y && onRowB c.T y) with _ | ⟨a, _ | ⟨b, t⟩⟩
      · rw [hL] at h
        simp at h
      · rw [hL] at h
        simp at h
      · have hnd : (a :: b :: t).Nodup := by
          rw [← hL]
          exact (List.nodup_range).filter _
        exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self,
          fun e => (List.nodup_cons.1 hnd).1 (by rw [e]; exact List.mem_cons_self)⟩
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hy1 hy2
    obtain ⟨hy1n, ha1, hr1⟩ := hy1
    obtain ⟨hy2n, ha2, hr2⟩ := hy2
    refine ⟨c.φ ⟨y1, hy1n⟩, c.φ ⟨y2, hy2n⟩, fun e => hne (congrArg Fin.val (c.inj e)),
      lab_adj c _ _ x.isLt hy1n ha1, lab_adj c _ _ x.isLt hy2n ha2, lab_on_row c y1 hy1n hr1,
      lab_on_row c y2 hy2n hr2⟩

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.row_face
#print axioms Erdos64.Planar.Top.T54M.route_ctl
