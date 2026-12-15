/-
Erdős Problem 64 for cubic planar graphs: leaf transfers for T3 under shortening (Track S3T).
-/
module

public import Erdos64.Planar.HK.S3.TreeShorten

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

variable {used : ℕ → Bool}

theorem sig_strict_w {p q : ℕ} (hp : wt used p = 1) (h : p < q) :
    sig used p < sig used q := by
  have h1 : sig used p + 1 ≤ sig used (p + 1) := by
    rw [sig_succ, hp]
  have h2 : sig used (p + 1) ≤ sig used q := sig_mono (Nat.succ_le_of_lt h : p + 1 ≤ q)
  omega

theorem sig_inj_w {a b : ℕ} (ha : wt used a = 1) (hb : wt used b = 1)
    (hab : sig used a = sig used b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := sig_strict_w ha h
    omega
  · exact h
  · have := sig_strict_w hb h
    omega

theorem lab_lt_iff_w {L a : ℕ} (ha : a < L → wt used a = 1) :
    shortLab used L a < sig used L ↔ a < L := by
  constructor
  · intro h
    by_contra hc
    rw [shortLab_of_ge (by omega)] at h
    omega
  · intro h
    rw [shortLab_of_lt h]
    exact sig_strict_w (ha h) h

theorem shortLab_inj_w {L a b : ℕ} (ha : a < L → wt used a = 1) (hb : b < L → wt used b = 1)
    (h : shortLab used L a = shortLab used L b) : a = b := by
  by_cases hal : a < L <;> by_cases hbl : b < L
  · rw [shortLab_of_lt hal, shortLab_of_lt hbl] at h
    exact sig_inj_w (ha hal) (hb hbl) h
  · exfalso
    have h1 : shortLab used L a < sig used L := (lab_lt_iff_w ha).mpr hal
    rw [shortLab_of_ge (by omega : L ≤ b)] at h
    omega
  · exfalso
    have h1 : shortLab used L b < sig used L := (lab_lt_iff_w hb).mpr hbl
    rw [shortLab_of_ge (by omega : L ≤ a)] at h
    omega
  · rw [shortLab_of_ge (by omega : L ≤ a), shortLab_of_ge (by omega : L ≤ b)] at h
    omega

theorem wt_pred_of_used {x : ℕ} (hx : used x = true) (hx0 : 0 < x) :
    wt used (x - 1) = 1 := by
  by_cases h1 : used (x - 1) = true
  · exact wt_of_used h1
  · have h2 : used (x - 1 + 1) = true := by
      rw [show x - 1 + 1 = x by omega]
      exact hx
    unfold wt
    simp [h1, h2]

theorem wt_last {L : ℕ} (hUL : used L = true) (hL : 0 < L) : wt used (L - 1) = 1 := by
  by_cases h1 : used (L - 1) = true
  · exact wt_of_used h1
  · have h2 : used (L - 1 + 1) = true := by
      rw [show L - 1 + 1 = L by omega]
      exact hUL
    unfold wt
    simp [h1, h2]

theorem wt_succ_mod_of_used {L x : ℕ} (h0 : used 0 = true) (hUL : used L = true) (hL : 0 < L)
    (hx : used x = true) (hxL : x < L) : wt used ((x + 1) % L) = 1 := by
  by_cases h : x + 1 < L
  · rw [Nat.mod_eq_of_lt h]
    exact wt_succ_of_used hx
  · have h1 : x + 1 = L := by omega
    rw [h1, Nat.mod_self]
    exact wt_of_used h0

theorem sig_lt_last {L y : ℕ} (hUL : used L = true) (hL : 0 < L) (hy : y < L) :
    sig used y < sig used L := by
  have h1 : sig used y ≤ sig used (L - 1) := sig_mono (by omega)
  have h2 : sig used L = sig used (L - 1) + 1 := by
    have h3 := sig_succ (used := used) (L - 1)
    rw [show L - 1 + 1 = L by omega] at h3
    rw [h3, wt_last hUL hL]
  omega

theorem sig_succ_mod_w {L u : ℕ} (hU : used L = true) (hL : 0 < L) (hu : wt used u = 1)
    (hul : u < L) : sig used ((u + 1) % L) = (sig used u + 1) % sig used L := by
  by_cases h : u + 1 < L
  · rw [Nat.mod_eq_of_lt h, sig_succ, hu]
    have h1 : sig used (u + 1) < sig used L := sig_lt_last hU hL (by omega)
    rw [sig_succ, hu] at h1
    rw [Nat.mod_eq_of_lt h1]
  · have h1 : u + 1 = L := by omega
    have h2 : sig used L = sig used u + 1 := by
      rw [← h1, sig_succ, hu]
    rw [h1, Nat.mod_self, sig_zero, h2, Nat.mod_self]

theorem pred_exists {L x0 : ℕ} (h0 : used 0 = true) (hUL : used L = true) (hL : 0 < L)
    (hx : used x0 = true) (hxL : x0 < L) :
    ∃ pr, pr < L ∧ (pr + 1) % L = x0 ∧ wt used pr = 1 := by
  by_cases hz : x0 = 0
  · refine ⟨L - 1, by omega, ?_, wt_last hUL hL⟩
    subst hz
    rw [show L - 1 + 1 = L by omega, Nat.mod_self]
  · refine ⟨x0 - 1, by omega, ?_, wt_pred_of_used hx (Nat.pos_of_ne_zero hz)⟩
    rw [show x0 - 1 + 1 = x0 by omega, Nat.mod_eq_of_lt hxL]

theorem uniq_pred {K z w : ℕ} (hz : z < K) (hw : w < K) (h : (z + 1) % K = (w + 1) % K) :
    z = w := by
  by_cases hz1 : z + 1 < K
  · by_cases hw1 : w + 1 < K
    · rw [Nat.mod_eq_of_lt hz1, Nat.mod_eq_of_lt hw1] at h
      omega
    · have hw2 : w + 1 = K := by omega
      rw [hw2, Nat.mod_self] at h
      have : (z + 1) % K = z + 1 := Nat.mod_eq_of_lt hz1
      omega
  · have hz2 : z + 1 = K := by omega
    rw [hz2, Nat.mod_self] at h
    by_cases hw1 : w + 1 < K
    · rw [Nat.mod_eq_of_lt hw1] at h
      omega
    · omega

theorem nodup4_absurd {A B a b c d : ℕ} (h : [a, b, c, d].Nodup) (ha : a = A ∨ a = B)
    (hb : b = A ∨ b = B) (hc : c = A ∨ c = B) (hd : d = A ∨ d = B) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> simp at h

theorem cls_of {A B y K x' : ℕ} (hy : y < K) (hBK : B < K) (hB : (B + 1) % K = x')
    (h : y = A ∨ (y + 1) % K = x') : y = A ∨ y = B := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (uniq_pred hy hBK (h.trans hB.symm))

theorem cls_nc {A y K x' : ℕ} (h : y = A ∨ (y + 1) % K = x') (hn : ¬ (y + 1) % K = x') :
    y = A := by
  rcases h with h | h
  · exact h
  · exact absurd h hn

/-- Four capped face-zero neighbours of one label cannot be four distinct values. -/
theorem all_face0_absurd {K x' y1 y2 y3 y4 : ℕ} (hy1 : y1 < K) (hy2 : y2 < K) (hy3 : y3 < K)
    (hy4 : y4 < K) (hnd : [y1, y2, y3, y4].Nodup)
    (h1 : y1 = (x' + 1) % K ∨ (y1 + 1) % K = x')
    (h2 : y2 = (x' + 1) % K ∨ (y2 + 1) % K = x')
    (h3 : y3 = (x' + 1) % K ∨ (y3 + 1) % K = x')
    (h4 : y4 = (x' + 1) % K ∨ (y4 + 1) % K = x') : False := by
  by_cases c1 : (y1 + 1) % K = x'
  · exact nodup4_absurd hnd (Or.inr rfl) (cls_of hy2 hy1 c1 h2) (cls_of hy3 hy1 c1 h3)
      (cls_of hy4 hy1 c1 h4)
  · by_cases c2 : (y2 + 1) % K = x'
    · exact nodup4_absurd hnd (Or.inl (cls_nc h1 c1)) (Or.inr rfl) (cls_of hy3 hy2 c2 h3)
        (cls_of hy4 hy2 c2 h4)
    · by_cases c3 : (y3 + 1) % K = x'
      · exact nodup4_absurd hnd (Or.inl (cls_nc h1 c1)) (Or.inl (cls_nc h2 c2)) (Or.inr rfl)
          (cls_of hy4 hy3 c3 h4)
      · by_cases c4 : (y4 + 1) % K = x'
        · exact nodup4_absurd hnd (Or.inl (cls_nc h1 c1)) (Or.inl (cls_nc h2 c2)) (Or.inl (cls_nc h3 c3)) (Or.inr rfl)
        · exact nodup4_absurd (B := (x' + 1) % K) hnd (Or.inl (cls_nc h1 c1))
            (Or.inl (cls_nc h2 c2)) (Or.inl (cls_nc h3 c3)) (Or.inl (cls_nc h4 c4))

theorem edgeHas_iff (P : Pair) (st : State) (x y i p : ℕ) :
    edgeHas P st x y i p = true ↔
      ∃ a b, edgeAt P st i p = some (a, b) ∧ UEq a b x y := by
  unfold edgeHas
  cases hE : edgeAt P st i p with
  | none => simp
  | some e =>
    obtain ⟨a, b⟩ := e
    constructor
    · intro h
      refine ⟨a, b, rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    · rintro ⟨a', b', h1, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact h2

theorem chkT3_elim (P : Pair) (st : State) (x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 : ℕ)
    (h : chkT3 P st x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 = true) :
    [y1, y2, y3, y4].Nodup ∧ edgeHas P st x y1 i1 p1 = true ∧
      edgeHas P st x y2 i2 p2 = true ∧ edgeHas P st x y3 i3 p3 = true ∧
      edgeHas P st x y4 i4 p4 = true := by
  unfold chkT3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := h
  exact ⟨hA, hB, hC, hD, hE⟩

theorem chkT3_of (P : Pair) (st : State) (x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 : ℕ)
    (hnd : [y1, y2, y3, y4].Nodup) (e1 : edgeHas P st x y1 i1 p1 = true)
    (e2 : edgeHas P st x y2 i2 p2 = true) (e3 : edgeHas P st x y3 i3 p3 = true)
    (e4 : edgeHas P st x y4 i4 p4 = true) :
    chkT3 P st x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4 = true := by
  unfold chkT3
  simp [hnd, e1, e2, e3, e4]

/-- A capped face-zero edge of a T3 witness: the other label is one of the two f-neighbours. -/
theorem face0_edge_form {P : Pair} {st : State} (hL : 0 < sig used P.L) {x y p : ℕ}
    (h : edgeHas (shortPair used P) st x y 0 p = true) :
    y < sig used P.L ∧ (y = (x + 1) % sig used P.L ∨ (y + 1) % sig used P.L = x) := by
  rw [edgeHas_iff] at h
  obtain ⟨a, b, he, hu⟩ := h
  rw [edgeAt_zero_eq (shortPair used P) st p hL] at he
  split_ifs at he with hp
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨hpa, hpb⟩ := he
    have hpK : p < sig used P.L := hp
    rw [← hpa, ← hpb] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : (p + 1) % sig used P.L = y := h2
      refine ⟨?_, Or.inl ?_⟩
      · rw [← h2']
        exact Nat.mod_lt _ hL
      · rw [← h2', h1]
    · have h2' : (p + 1) % sig used P.L = x := h2
      refine ⟨?_, Or.inr ?_⟩
      · rw [← h1]
        exact hpK
      · rw [← h1]
        exact h2'

theorem nodup_transfer {L : ℕ} {y1 y2 y3 y4 z1 z2 z3 z4 : ℕ} (hnd : [y1, y2, y3, y4].Nodup)
    (s1 : shortLab used L z1 = y1) (s2 : shortLab used L z2 = y2)
    (s3 : shortLab used L z3 = y3) (s4 : shortLab used L z4 = y4) :
    [z1, z2, z3, z4].Nodup := by
  have ne : ∀ za zb ya yb : ℕ, shortLab used L za = ya → shortLab used L zb = yb → ya ≠ yb →
      za ≠ zb := by
    intro za zb ya yb hza hzb hne heq
    apply hne
    rw [← hza, ← hzb, heq]
  have d12 : y1 ≠ y2 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have d13 : y1 ≠ y3 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have d14 : y1 ≠ y4 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have hnd' := (List.nodup_cons.mp hnd).2
  have d23 : y2 ≠ y3 := fun h => (List.nodup_cons.mp hnd').1 (by simp [h])
  have d24 : y2 ≠ y4 := fun h => (List.nodup_cons.mp hnd').1 (by simp [h])
  have hnd'' := (List.nodup_cons.mp hnd').2
  have d34 : y3 ≠ y4 := fun h => (List.nodup_cons.mp hnd'').1 (by simp [h])
  have n12 := ne z1 z2 y1 y2 s1 s2 d12
  have n13 := ne z1 z3 y1 y3 s1 s3 d13
  have n14 := ne z1 z4 y1 y4 s1 s4 d14
  have n23 := ne z2 z3 y2 y3 s2 s3 d23
  have n24 := ne z2 z4 y2 y4 s2 s4 d24
  have n34 := ne z3 z4 y3 y4 s3 s4 d34
  simp [List.nodup_cons, n12, n13, n14, n23, n24, n34]

/-- One capped edge of a T3 witness, read back at the real vertex `x0`. -/
theorem T3_edge_back {P : Pair} {st : State} (h0 : used 0 = true) (hUL : used P.L = true)
    (hL : 0 < P.L) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {x0 x' y' i p : ℕ} (hx0 : x0 < P.L → used x0 = true) (hsx : shortLab used P.L x0 = x')
    (E : edgeHas (shortPair used P) (shortState used P.L st) x' y' i p = true) :
    ∃ y j q, shortLab used P.L y = y' ∧ (y < P.L → wt used y = 1) ∧
      edgeHas P st x0 y j q = true := by
  have hK : 0 < sig used P.L := sig_pos_of_len hL h0
  rw [edgeHas_iff] at E
  obtain ⟨a', b', he, hu⟩ := E
  by_cases hi : i = 0
  · subst hi
    rw [edgeAt_zero_eq (shortPair used P) _ p hK] at he
    split_ifs at he with hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨hpa, hpb⟩ := he
      have hpK : p < sig used P.L := hp
      rw [← hpa, ← hpb] at hu
      rcases hu with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have hx0L : x0 < P.L := by
          by_contra hc
          have h3 : shortLab used P.L x0 = x0 - P.L + sig used P.L := shortLab_of_ge (by omega)
          omega
        have hxu : used x0 = true := hx0 hx0L
        have hwx : wt used x0 = 1 := wt_of_used hxu
        have hsig : sig used x0 = x' := by
          rw [← hsx, shortLab_of_lt hx0L]
        refine ⟨(x0 + 1) % P.L, 0, x0, ?_, fun _ => wt_succ_mod_of_used h0 hUL hL hxu hx0L, ?_⟩
        · rw [shortLab_of_lt (Nat.mod_lt _ hL), sig_succ_mod_w hUL hL hwx hx0L, hsig, ← h1]
          exact h2'
        · rw [edgeHas_iff]
          exact ⟨x0, (x0 + 1) % P.L, by rw [edgeAt_zero_eq P st x0 hL, if_pos hx0L],
            Or.inl ⟨rfl, rfl⟩⟩
      · have hx0L : x0 < P.L := by
          by_contra hc
          have h3 : shortLab used P.L x0 = x0 - P.L + sig used P.L := shortLab_of_ge (by omega)
          have hx'K : x' < sig used P.L := by
            rw [← h2']
            exact Nat.mod_lt _ hK
          omega
        have hxu : used x0 = true := hx0 hx0L
        obtain ⟨pr, hprL, hpr, hwpr⟩ := pred_exists h0 hUL hL hxu hx0L
        have hsig : sig used x0 = x' := by
          rw [← hsx, shortLab_of_lt hx0L]
        have hsp : sig used pr = p := by
          have h4 := sig_succ_mod_w hUL hL hwpr hprL
          rw [hpr] at h4
          have h2'' : (p + 1) % sig used P.L = x' := h2'
          have h5 : (sig used pr + 1) % sig used P.L = (p + 1) % sig used P.L := by
            rw [← h4, hsig, h2'']
          exact uniq_pred (sig_lt_last hUL hL hprL) hpK h5
        refine ⟨pr, 0, pr, ?_, fun _ => hwpr, ?_⟩
        · rw [shortLab_of_lt hprL, hsp]
          exact h1
        · rw [edgeHas_iff]
          exact ⟨pr, x0, by rw [edgeAt_zero_eq P st pr hL, if_pos hprL, hpr], Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨a, b, hE, ha, hb⟩ := edgeAt_cluster_some P st hi he
    obtain ⟨hAa, hBb⟩ := cluster_label_D hD hi hE
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hax : a = x0 := shortLab_inj_w (fun h => wt_of_used (hAa h))
        (fun h => wt_of_used (hx0 h)) (by rw [ha, h1, hsx])
      rw [hax] at hE
      exact ⟨b, i, p, hb.trans h2, fun h => wt_of_used (hBb h),
        (edgeHas_iff _ _ _ _ _ _).mpr ⟨x0, b, hE, Or.inl ⟨rfl, rfl⟩⟩⟩
    · have hbx : b = x0 := shortLab_inj_w (fun h => wt_of_used (hBb h))
        (fun h => wt_of_used (hx0 h)) (by rw [hb, h2, hsx])
      rw [hbx] at hE
      exact ⟨a, i, p, ha.trans h1, fun h => wt_of_used (hAa h),
        (edgeHas_iff _ _ _ _ _ _).mpr ⟨a, x0, hE, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- A cluster edge of a T3 witness gives the real vertex `x0` of the shortened label `x`. -/
theorem T3_pick {P : Pair} {st : State} (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {x y i p : ℕ}
    (hi : i ≠ 0) (E : edgeHas (shortPair used P) (shortState used P.L st) x y i p = true) :
    ∃ x0, shortLab used P.L x0 = x ∧ (x0 < P.L → used x0 = true) := by
  rw [edgeHas_iff] at E
  obtain ⟨a', b', he, hu⟩ := E
  obtain ⟨a, b, hE, ha, hb⟩ := edgeAt_cluster_some P st hi he
  obtain ⟨hAa, hBb⟩ := cluster_label_D hD hi hE
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a, ha.trans h1, hAa⟩
  · exact ⟨b, hb.trans h2, hBb⟩

theorem T3_assemble {P : Pair} {st : State} (h0 : used 0 = true) (hUL : used P.L = true)
    (hL : 0 < P.L) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {x0 x y1 y2 y3 y4 i1 p1 i2 p2 i3 p3
      i4 p4 : ℕ}
    (hx0 : x0 < P.L → used x0 = true) (hsx : shortLab used P.L x0 = x)
    (hnd : [y1, y2, y3, y4].Nodup)
    (E1 : edgeHas (shortPair used P) (shortState used P.L st) x y1 i1 p1 = true)
    (E2 : edgeHas (shortPair used P) (shortState used P.L st) x y2 i2 p2 = true)
    (E3 : edgeHas (shortPair used P) (shortState used P.L st) x y3 i3 p3 = true)
    (E4 : edgeHas (shortPair used P) (shortState used P.L st) x y4 i4 p4 = true) :
    ∃ w0 z1 j1 q1 z2 j2 q2 z3 j3 q3 z4 j4 q4,
      chkT3 P st w0 z1 j1 q1 z2 j2 q2 z3 j3 q3 z4 j4 q4 = true := by
  obtain ⟨z1, j1, q1, s1, _, e1⟩ := T3_edge_back h0 hUL hL hD hx0 hsx E1
  obtain ⟨z2, j2, q2, s2, _, e2⟩ := T3_edge_back h0 hUL hL hD hx0 hsx E2
  obtain ⟨z3, j3, q3, s3, _, e3⟩ := T3_edge_back h0 hUL hL hD hx0 hsx E3
  obtain ⟨z4, j4, q4, s4, _, e4⟩ := T3_edge_back h0 hUL hL hD hx0 hsx E4
  have hnd' := nodup_transfer (used := used) hnd s1 s2 s3 s4
  exact ⟨x0, z1, j1, q1, z2, j2, q2, z3, j3, q3, z4, j4, q4,
    chkT3_of P st x0 z1 j1 q1 z2 j2 q2 z3 j3 q3 z4 j4 q4 hnd' e1 e2 e3 e4⟩

/-- **Leaf transfer for T3.** If the T3 leaf refutes the shortened configuration, then the real
configuration carries a T3 witness. -/
theorem chkT3_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hUL : used P.L = true)
    (hL : 0 < P.L) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) (x y1 i1 p1 y2 i2 p2 y3 i3 p3
      y4 i4 p4 : ℕ)
    (h : chkT3 (shortPair used P) (shortState used P.L st) x y1 i1 p1 y2 i2 p2 y3 i3 p3 y4 i4 p4
      = true) :
    ∃ w0 z1 j1 q1 z2 j2 q2 z3 j3 q3 z4 j4 q4,
      chkT3 P st w0 z1 j1 q1 z2 j2 q2 z3 j3 q3 z4 j4 q4 = true := by
  obtain ⟨hnd, E1, E2, E3, E4⟩ := chkT3_elim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have hK : 0 < sig used P.L := sig_pos_of_len hL h0
  by_cases c1 : i1 = 0
  · by_cases c2 : i2 = 0
    · by_cases c3 : i3 = 0
      · by_cases c4 : i4 = 0
        · exfalso
          subst c1
          subst c2
          subst c3
          subst c4
          obtain ⟨hy1, f1⟩ := face0_edge_form hK E1
          obtain ⟨hy2, f2⟩ := face0_edge_form hK E2
          obtain ⟨hy3, f3⟩ := face0_edge_form hK E3
          obtain ⟨hy4, f4⟩ := face0_edge_form hK E4
          exact all_face0_absurd hy1 hy2 hy3 hy4 hnd f1 f2 f3 f4
        · obtain ⟨x0, hx0, hx0u⟩ := T3_pick hD c4 E4
          exact T3_assemble h0 hUL hL hD hx0u hx0 hnd E1 E2 E3 E4
      · obtain ⟨x0, hx0, hx0u⟩ := T3_pick hD c3 E3
        exact T3_assemble h0 hUL hL hD hx0u hx0 hnd E1 E2 E3 E4
    · obtain ⟨x0, hx0, hx0u⟩ := T3_pick hD c2 E2
      exact T3_assemble h0 hUL hL hD hx0u hx0 hnd E1 E2 E3 E4
  · obtain ⟨x0, hx0, hx0u⟩ := T3_pick hD c1 E1
    exact T3_assemble h0 hUL hL hD hx0u hx0 hnd E1 E2 E3 E4

end Erdos64.Planar.HK.S3.Tree.Shorten
