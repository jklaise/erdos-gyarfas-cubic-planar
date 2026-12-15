/-
Erdős Problem 64 for cubic planar graphs: the face-0 edge witness of the T1 leaf under shortening
(Track TDX, second experiment).
-/
module

public import Erdos64.Planar.HK.S3.TreeShortenLeaves
public import Erdos64.Planar.HK.S3.TreeT1

/-!
# The T1 edge witness on `f` under shortening

The T1 leaf (`t1Check`, `TreeT1.lean`) is the only leaf of `XCert` besides the `Cert` leaves that reads the
face `f` (index `0`). It reads an edge of `f` only between two *anchored* labels: labels that are decided in
the state and lie below the face length. This file proves the face-0 part of its transfer from the
shortened pair to the real pair (`tdx_edgeOK_zero_transfer`):

an edge witness `(0, k)` of `edgeOK` for the shortened pair and the shortened state gives two decided real
labels `x`, `y` with the given shortened labels, and an edge witness `(0, k0)` of `edgeOK` for the real
pair and the real state.

The argument: anchored shortened labels are images of decided real f-labels (`tdx_anchoredB_short`); decided
f-labels are used positions (`hD`); and two used positions are consecutive on the shortened face exactly
when they are consecutive on the real face (`cyc_adj_iff`, `TreeShorten.lean`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open Erdos64.Planar.HK.S3.Tree

variable {used : ℕ → Bool}

/-- The labels of face `0` are its positions. -/
theorem tdx_labFace_zero (st : State) {K k : ℕ} (hk : k < K) :
    (labFace st (0, List.range K))[k]? = some (some k) := by
  simp [labFace, labOfVert, hk]

/-- A decided real label below `L` is a used position. -/
theorem tdx_used_of_mem {L : ℕ} {st : State} (hD : ∀ e ∈ st, e.2 < L → used e.2 = true)
    {x : ℕ} (hx : x ∈ st.map Prod.snd) : x < L → used x = true := by
  intro hxL
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact hD e he hxL

/-- A label that is anchored in the shortened state is the shortened label of a decided real label. -/
theorem tdx_anchoredB_short {L K : ℕ} {st : State} {x' : ℕ}
    (h : anchoredB (shortState used L st) K x' = true) :
    x' < K ∧ ∃ x ∈ st.map Prod.snd, shortLab used L x = x' := by
  unfold anchoredB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hx, e, he, hex⟩ := h
  refine ⟨hx, ?_⟩
  unfold shortState at he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  exact ⟨e0.2, List.mem_map.2 ⟨e0, he0, rfl⟩, hex⟩

/-- A decided real label below `L` is anchored. -/
theorem tdx_anchoredB_of_mem {L : ℕ} {st : State} {x : ℕ} (hxL : x < L)
    (hx : x ∈ st.map Prod.snd) : anchoredB st L x = true := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  unfold anchoredB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
  exact ⟨hxL, e, he, rfl⟩

/-- `edgeOK` on face `0`: the position is below the face length, the two labels are the position and its
successor (in some order), and both labels are anchored. -/
theorem tdx_edgeOK_zero_iff (P : Pair) (st : State) (x y k : ℕ) (hL : 0 < P.L) :
    edgeOK P st x y (0, k) = true ↔
      k < P.L ∧ ((k = x ∧ (k + 1) % P.L = y) ∨ (k = y ∧ (k + 1) % P.L = x)) ∧
        anchoredB st P.L x = true ∧ anchoredB st P.L y = true := by
  have hk1 : (k + 1) % P.L < P.L := Nat.mod_lt _ hL
  constructor
  · intro h
    simp only [edgeOK, faceList_zero, List.length_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, hor⟩, hanc⟩ := h
    rw [tdx_labFace_zero st hk, tdx_labFace_zero st hk1] at hor
    simp only [Option.some.injEq] at hor
    refine ⟨hk, hor, ?_⟩
    simpa using hanc
  · rintro ⟨hk, hor, hx, hy⟩
    simp only [edgeOK, faceList_zero, List.length_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq]
    rw [tdx_labFace_zero st hk, tdx_labFace_zero st hk1]
    simp only [Option.some.injEq]
    refine ⟨⟨hk, hor⟩, ?_⟩
    simp [hx, hy]

/-- **Face-0 edge transfer for T1.** An edge witness `(0, k)` of `edgeOK` for the shortened pair and the
shortened state comes from an edge witness on `f` for the real pair and the real state. The two real labels
are decided, and their shortened labels are the given labels. -/
theorem tdx_edgeOK_zero_transfer (P : Pair) (st : State) (h0 : used 0 = true)
    (hL : 0 < P.L) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {x' y' k : ℕ}
    (h : edgeOK (shortPair used P) (shortState used P.L st) x' y' (0, k) = true) :
    ∃ x y k0, shortLab used P.L x = x' ∧ shortLab used P.L y = y' ∧
      x ∈ st.map Prod.snd ∧ y ∈ st.map Prod.snd ∧ edgeOK P st x y (0, k0) = true := by
  have hK : 0 < (shortPair used P).L := sig_pos_of_len hL h0
  obtain ⟨hk, hor, hax, hay⟩ := (tdx_edgeOK_zero_iff _ _ _ _ _ hK).1 h
  obtain ⟨hx', x, hxm, hxs⟩ := tdx_anchoredB_short hax
  obtain ⟨hy', y, hym, hys⟩ := tdx_anchoredB_short hay
  have hux : x < P.L → used x = true := tdx_used_of_mem hD hxm
  have huy : y < P.L → used y = true := tdx_used_of_mem hD hym
  have hxL : x < P.L := (lab_lt_iff hux).1 (by rw [hxs]; exact hx')
  have hyL : y < P.L := (lab_lt_iff huy).1 (by rw [hys]; exact hy')
  have ex : shortLab used P.L x = sig used x := shortLab_of_lt hxL
  have ey : shortLab used P.L y = sig used y := shortLab_of_lt hyL
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hadj : (sig used x + 1) % sig used P.L = sig used y := by
      rw [← ex, ← ey, hxs, hys, ← h1]
      exact h2
    have hyx : y = (x + 1) % P.L :=
      mod_succ_eq hxL hyL ((cyc_adj_iff h0 (hux hxL) hxL (huy hyL) hyL).1 hadj)
    refine ⟨x, y, x, hxs, hys, hxm, hym, ?_⟩
    exact (tdx_edgeOK_zero_iff P st x y x hL).2
      ⟨hxL, Or.inl ⟨rfl, hyx.symm⟩, tdx_anchoredB_of_mem hxL hxm, tdx_anchoredB_of_mem hyL hym⟩
  · have hadj : (sig used y + 1) % sig used P.L = sig used x := by
      rw [← ex, ← ey, hxs, hys, ← h1]
      exact h2
    have hxy : x = (y + 1) % P.L :=
      mod_succ_eq hyL hxL ((cyc_adj_iff h0 (huy hyL) hyL (hux hxL) hxL).1 hadj)
    refine ⟨x, y, y, hxs, hys, hxm, hym, ?_⟩
    exact (tdx_edgeOK_zero_iff P st x y y hL).2
      ⟨hyL, Or.inr ⟨rfl, hxy.symm⟩, tdx_anchoredB_of_mem hxL hxm, tdx_anchoredB_of_mem hyL hym⟩

#print axioms tdx_edgeOK_zero_transfer

end Erdos64.Planar.HK.S3.Tree.Shorten
