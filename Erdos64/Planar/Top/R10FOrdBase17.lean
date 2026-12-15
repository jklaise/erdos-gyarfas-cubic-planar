/-
Erdős Problem 64 for cubic planar graphs: the order level and the point level of the size-17 certificates (agent R10F,
2026-12-11, item 4 steps 3-4). Generic lemmas for the generated files `R10FOrd17/O*.lean` (one theorem `ordOK_i` per
cyclic order) and `R10FPts17.lean` (one theorem `ptOK_j` per point).
-/
module

public import Erdos64.Planar.Top.R10FPh17
public import Mathlib.Data.List.Permutation

/-!
# Orders and points

* `OrdClosed H order`: no live normalised arrangement has the class list `order`.
* `RangeClosed H first perm r`: the templates `r.1 ≤ k < r.2` of the order `first :: perm` are closed.
* `chunkClosed`, `chunkClosedNil`, `pieceClosed`, `pieceClosedNil`, `splitClosed`: a chunk theorem / a prefix piece /
  a split template with its placeholder obligation (`…Nil`: the code has no `23` leaf).
* `ordClosed_of`: `order_sound` + `certOrder_sound`.
* `PtClosed H p`, `ptClosed_of`: every permutation of the tail of `p` is a closed order (`List.permutations'`).
* `cls_perm`: the class list of a valid realised arrangement is a permutation of the point, with the head of the point
  first.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.R10F.Arr17K

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Orders -/

/-- **No live normalised arrangement has the class list `order`.** -/
def OrdClosed (H : HK.HKData G) (order : List ℕ) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr), Live H D R a → Normal a → a.cls = order → False

/-- The templates `r.1 ≤ k < r.2` of the order `first :: perm` are closed. -/
def RangeClosed (H : HK.HKData G) (first : ℕ) (perm : List ℕ) (r : ℕ × ℕ) : Prop :=
  ∀ k, r.1 ≤ k → k < r.2 → ∀ t, (tplList first perm)[k]? = some t → TplClosed H (first :: perm) t.1 t.2

theorem rnil {H : HK.HKData G} {first : ℕ} {perm : List ℕ} :
    ∀ r ∈ ([] : List (ℕ × ℕ)), RangeClosed H first perm r := by
  intro r h
  cases h

theorem rcons {H : HK.HKData G} {first : ℕ} {perm : List ℕ} {r : ℕ × ℕ} {rs : List (ℕ × ℕ)}
    (h : RangeClosed H first perm r) (hs : ∀ r' ∈ rs, RangeClosed H first perm r') :
    ∀ r' ∈ r :: rs, RangeClosed H first perm r' := by
  intro r' hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact h
  · exact hs r' hr

theorem pnil {H : HK.HKData G} {first : ℕ} {perm : List ℕ} {k : ℕ} :
    ∀ vs ∈ ([] : List (List ℕ)), PrefixClosed H first perm k vs := by
  intro vs h
  cases h

theorem pcons {H : HK.HKData G} {first : ℕ} {perm : List ℕ} {k : ℕ} {vs : List ℕ} {S : List (List ℕ)}
    (h : PrefixClosed H first perm k vs) (hs : ∀ vs' ∈ S, PrefixClosed H first perm k vs') :
    ∀ vs' ∈ vs :: S, PrefixClosed H first perm k vs' := by
  intro vs' hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact h
  · exact hs vs' hv

/-- A chunk theorem `certRange first perm k0 k1 code = true` with its scan and its placeholder obligation. -/
theorem chunkClosed {H : HK.HKData G} (hW : WalkSound H) (first : ℕ) (perm : List ℕ) (k0 k1 : ℕ) (code : List ℕ)
    (h : certRange first perm k0 k1 code = true)
    (hscan : scanRecs (first :: perm) allowed15 allowedFam3 code.length code = true)
    (hph : PhList (fun o gl => Closed H (first :: perm) o gl) (first :: perm)
      (((tplList first perm).drop k0).take (k1 - k0)) code) :
    RangeClosed H first perm (k0, k1) :=
  certRange_sound hW first perm (fun o gl => Closed H (first :: perm) o gl)
    (fun o gl => closed_phOK H (first :: perm) o gl) k0 k1 code h ⟨_, hscan⟩ hph

/-- A chunk theorem whose code has no `23` leaf. -/
theorem chunkClosedNil {H : HK.HKData G} (hW : WalkSound H) (first : ℕ) (perm : List ℕ) (k0 k1 : ℕ)
    (code : List ℕ) (h : certRange first perm k0 k1 code = true)
    (hscan : scanRecs (first :: perm) allowed15 allowedFam3 code.length code = true)
    (hnil : phWordsList (first :: perm) (((tplList first perm).drop k0).take (k1 - k0)) code = []) :
    RangeClosed H first perm (k0, k1) :=
  chunkClosed hW first perm k0 k1 code h hscan
    (chunkPh_of_words first perm k0 k1 code (fun x hx => by rw [hnil] at hx; cases hx))

/-- A prefix piece `certPrefix first perm k vs code = true` with its scan and its placeholder obligation. -/
theorem pieceClosed {H : HK.HKData G} (hW : WalkSound H) (first : ℕ) (perm : List ℕ) (k : ℕ) (vs code : List ℕ)
    (h : certPrefix first perm k vs code = true)
    (hscan : scanRecs (first :: perm) allowed15 allowedFam3 code.length code = true)
    (hph : PhPrefix (fun o gl => Closed H (first :: perm) o gl) first perm k vs code) :
    PrefixClosed H first perm k vs :=
  certPrefix_sound hW first perm (fun o gl => Closed H (first :: perm) o gl)
    (fun o gl => closed_phOK H (first :: perm) o gl) k vs code h ⟨_, hscan⟩ hph

/-- A prefix piece whose code has no `23` leaf. -/
theorem pieceClosedNil {H : HK.HKData G} (hW : WalkSound H) (first : ℕ) (perm : List ℕ) (k : ℕ) (vs code : List ℕ)
    (h : certPrefix first perm k vs code = true)
    (hscan : scanRecs (first :: perm) allowed15 allowedFam3 code.length code = true)
    (hnil : prefixWords first perm k vs code = []) : PrefixClosed H first perm k vs :=
  pieceClosed hW first perm k vs code h hscan
    (piecePh_of_words first perm k vs code (fun x hx => by rw [hnil] at hx; cases hx))

/-- A split template `k` (the range `(k, k1)`, `k1 = k + 1`) with its prefix cover. -/
theorem splitClosed {H : HK.HKData G} (first : ℕ) (perm : List ℕ) (k k1 : ℕ) (hk : k + 1 = k1)
    (S : List (List ℕ)) (d : ℕ) (hcov : pcover S d [] = true) (hS : ∀ vs ∈ S, PrefixClosed H first perm k vs) :
    RangeClosed H first perm (k, k1) := by
  intro j h1 h2 t ht
  have h1' : k ≤ j := h1
  have h2' : j < k1 := h2
  obtain rfl : j = k := by omega
  exact split_sound first perm j t ht S d hcov hS

/-- **An order is closed** when its ranges cover its templates and every range is closed. -/
theorem ordClosed_of {H : HK.HKData G} (first : ℕ) (perm : List ℕ) (RS : List (ℕ × ℕ))
    (hRS : rangesOK 0 RS (tplList first perm).length = true) (hR : ∀ r ∈ RS, RangeClosed H first perm r) :
    OrdClosed H (first :: perm) :=
  fun D R a hL hN hc => certOrder_sound first perm (order_sound first perm RS hRS hR) D R a hL hN hc

/-! ### Points -/

/-- **No live normalised arrangement has a class list that is a permutation of `p` with the head of `p` first.** -/
def PtClosed (H : HK.HKData G) (p : List ℕ) : Prop :=
  ∀ (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr), Live H D R a → Normal a →
    a.cls.Perm p → a.cls.head? = p.head? → False

theorem onil {H : HK.HKData G} {x : ℕ} : ∀ q ∈ ([] : List (List ℕ)), OrdClosed H (x :: q) := by
  intro q h
  cases h

theorem ocons {H : HK.HKData G} {x : ℕ} {q : List ℕ} {L : List (List ℕ)} (h : OrdClosed H (x :: q))
    (hs : ∀ q' ∈ L, OrdClosed H (x :: q')) : ∀ q' ∈ q :: L, OrdClosed H (x :: q') := by
  intro q' hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact h
  · exact hs q' hq

theorem qnil {H : HK.HKData G} : ∀ p ∈ ([] : List (List ℕ)), PtClosed H p := by
  intro p h
  cases h

theorem qcons {H : HK.HKData G} {p : List ℕ} {L : List (List ℕ)} (h : PtClosed H p)
    (hs : ∀ q ∈ L, PtClosed H q) : ∀ q ∈ p :: L, PtClosed H q := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact h
  · exact hs q hq

/-- **A point is closed** when every permutation of its tail is in a list `L` of closed orders. -/
theorem ptClosed_of {H : HK.HKData G} (x : ℕ) (tail : List ℕ) (L : List (List ℕ))
    (hL : ∀ q ∈ tail.permutations', q ∈ L) (hO : ∀ q ∈ L, OrdClosed H (x :: q)) : PtClosed H (x :: tail) := by
  intro D R a hLv hN hperm hhead
  cases hc : a.cls with
  | nil =>
    rw [hc] at hhead
    simp at hhead
  | cons y ys =>
    rw [hc] at hhead hperm
    have hy : y = x := by simpa using hhead
    subst hy
    exact hO ys (hL ys (List.mem_permutations'.2 hperm.cons_inv)) D R a hLv hN hc

/-- **The class list of a valid realised arrangement** is a permutation of the point (classes below 23), with the head
of the point first. -/
theorem cls_perm {H : HK.HKData G} {D : G.Dart} {R : Finset (Cluster H (H.ρ.face D))} {a : Arr} {p : List ℕ}
    (hv : validArr p a = true) (hre : Realises H D R a) (hcv : ClassVec R p) (hp : ∀ k ∈ p, k < 23) :
    a.cls.Perm p ∧ a.cls.head? = p.head? := by
  simp only [validArr, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhd, hcnt⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hv
  refine ⟨List.perm_iff_count.2 (fun k => ?_), beq_iff_eq.1 hhd⟩
  by_cases hk : k < 23
  · exact beq_iff_eq.1 (List.all_eq_true.1 hcnt k (List.mem_range.2 hk))
  · have hpk : p.count k = 0 := List.count_eq_zero.2 (fun hm => hk (hp k hm))
    rw [hpk]
    apply List.count_eq_zero.2
    intro hm
    obtain ⟨s, hs, hsk⟩ := List.getElem_of_mem hm
    obtain ⟨r, c, hcR, -, -, hcls, -⟩ := hre
    have h1 := (hcls s hs).1
    have h2 : a.cls.getD s 99 = k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
      exact hsk
    have hcard := hcv k
    rw [hpk] at hcard
    exact absurd hcard
      (Nat.pos_iff_ne_zero.1 (Finset.card_pos.2 ⟨c s, Finset.mem_filter.2 ⟨hcR s hs, h1.trans h2⟩⟩))

/-- The class of a slot is in the class list. -/
theorem getD_mem_cls (l : List ℕ) (s : ℕ) (h : s < l.length) : l.getD s 99 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.chunkClosedNil
#print axioms Erdos64.Planar.Top.R10F.Arr17C.pieceClosedNil
#print axioms Erdos64.Planar.Top.R10F.Arr17C.splitClosed
#print axioms Erdos64.Planar.Top.R10F.Arr17C.ordClosed_of
#print axioms Erdos64.Planar.Top.R10F.Arr17C.ptClosed_of
#print axioms Erdos64.Planar.Top.R10F.Arr17C.cls_perm
