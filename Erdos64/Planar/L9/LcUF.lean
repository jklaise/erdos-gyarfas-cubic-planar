/-
Erdős Problem 64 for cubic planar graphs: soundness of the L9 certificates, part 1 (agent R3P, 2026-12-10): packed
fields and the union-find of the certificate state (`LcCert.lean`).
-/
module

public import Erdos64.Planar.L9.LmReal

/-!
# LcSound, part 1: packed fields and union-find

* Packed fields: `pg_eq`, `pg_lt`, `pg_ps_self`, `pg_ps_ne` (a field after setting a field), `pg_packL` (a field of a
  packed list).
* Union-find on the labels below `N` (`N ≤ 128`): `UFInv par N` (parents stay below `N`, every label reaches a root),
  `pfind_root` (enough fuel gives the root), `depth_lt` (a root within `N` steps: pigeonhole), `fnd_root`.
* Linking the root `rb` under the root `ra` (`umerge`): `parOf_link`, `link_inv`, `fnd_link`, and the face masks and
  f-labels of the merged state (`msk_umerge`, `fl_umerge`).
-/

@[expose] public section

namespace Erdos64.Planar.L9

/-! ### Packed fields -/

theorem pg_eq (w x i : ℕ) : pg w x i = x / 2 ^ (w * i) % 2 ^ w := by
  unfold pg
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]

theorem pg_lt (w x i : ℕ) : pg w x i < 2 ^ w := by
  rw [pg_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem ps_eq (w x i v : ℕ) : ps w x i v = x - pg w x i * 2 ^ (w * i) + v * 2 ^ (w * i) := by
  unfold ps
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]

theorem decomp (w x i : ℕ) :
    x = x % 2 ^ (w * i) + 2 ^ (w * i) * (pg w x i + 2 ^ w * (x / 2 ^ (w * i) / 2 ^ w)) := by
  conv_lhs => rw [← Nat.mod_add_div x (2 ^ (w * i))]
  rw [pg_eq, Nat.mod_add_div (x / 2 ^ (w * i)) (2 ^ w)]

theorem ps_decomp (w x i v : ℕ) :
    ps w x i v = x % 2 ^ (w * i) + 2 ^ (w * i) * (v + 2 ^ w * (x / 2 ^ (w * i) / 2 ^ w)) := by
  have hd := decomp w x i
  rw [ps_eq]
  generalize x % 2 ^ (w * i) = r at hd ⊢
  generalize pg w x i = f at hd ⊢
  generalize x / 2 ^ (w * i) / 2 ^ w = h at hd ⊢
  generalize 2 ^ (w * i) = P at hd ⊢
  generalize 2 ^ w = B at hd ⊢
  subst hd
  have e : r + P * (f + B * h) = (r + P * (B * h)) + f * P := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem div_aux {r P B c h : ℕ} (hr : r < P) (hc : c < B) :
    (r + P * (c + B * h)) / (P * B) = h := by
  have hP : 0 < P := by omega
  have hB : 0 < B := by omega
  have e : r + P * (c + B * h) = (r + P * c) + (P * B) * h := by ring
  have hlt : r + P * c < P * B := by
    calc r + P * c < P + P * c := by omega
      _ = P * (c + 1) := by ring
      _ ≤ P * B := Nat.mul_le_mul_left _ hc
  rw [e, Nat.add_mul_div_left _ _ (Nat.mul_pos hP hB), Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem pg_ps_self {w v : ℕ} (x i : ℕ) (hv : v < 2 ^ w) : pg w (ps w x i v) i = v := by
  rw [pg_eq, ps_decomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hv]

theorem ps_mod {w v : ℕ} (x i : ℕ) : ps w x i v % 2 ^ (w * i) = x % 2 ^ (w * i) := by
  rw [ps_decomp, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem ps_div {w v : ℕ} (x i : ℕ) (hv : v < 2 ^ w) :
    ps w x i v / 2 ^ (w * i + w) = x / 2 ^ (w * i + w) := by
  have hr : x % 2 ^ (w * i) < 2 ^ (w * i) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [pow_add, ps_decomp, div_aux hr hv]
  conv_rhs => rw [decomp w x i]
  rw [div_aux hr (pg_lt w x i)]

/-- A field below `i` depends only on the part below field `i`. -/
theorem pg_low (w y i j : ℕ) (hji : j < i) : pg w y j = pg w (y % 2 ^ (w * i)) j := by
  have hle : w * j + w ≤ w * i := by
    have : w * (j + 1) ≤ w * i := Nat.mul_le_mul_left _ hji
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  rw [pg_eq, pg_eq, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle)]

/-- A field above `i` depends only on the part above field `i`. -/
theorem pg_high (w y i j : ℕ) (hij : i < j) :
    pg w y j = (y / 2 ^ (w * i + w)) / 2 ^ (w * j - (w * i + w)) % 2 ^ w := by
  have hle : w * i + w ≤ w * j := by
    have : w * (i + 1) ≤ w * j := Nat.mul_le_mul_left _ hij
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  rw [pg_eq, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hle]

theorem pg_ps_ne {w v : ℕ} (x : ℕ) {i j : ℕ} (hv : v < 2 ^ w) (hij : j ≠ i) : pg w (ps w x i v) j = pg w x j := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [pg_low w _ i j h, ps_mod, ← pg_low w _ i j h]
  · rw [pg_high w _ i j h, ps_div x i hv, ← pg_high w _ i j h]

theorem pg_packL (w : ℕ) : ∀ (l : List ℕ) (i : ℕ), (∀ v ∈ l, v < 2 ^ w) → pg w (packL w l) i = l.getD i 0
  | [], i, _ => by simp [packL, pg]
  | v :: vs, 0, h => by
    have hv : v < 2 ^ w := h v List.mem_cons_self
    simp only [packL, Nat.shiftLeft_eq, List.getD_cons_zero]
    rw [pg_eq, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  | v :: vs, i + 1, h => by
    have hv : v < 2 ^ w := h v List.mem_cons_self
    have ih := pg_packL w vs i (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [packL, Nat.shiftLeft_eq, List.getD_cons_succ]
    rw [← ih, pg_eq, pg_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm (w * i) w, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm (packL w vs) (2 ^ w), Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hv,
      Nat.zero_add]

/-! ### Union-find -/

/-- The parent of `x` in a packed parent field. -/
def parOf (par x : ℕ) : ℕ := pg 7 par x

/-- **The union-find invariant** on the labels below `N`. -/
def UFInv (par N : ℕ) : Prop :=
  ∀ x < N, parOf par x < N ∧ ∃ k, parOf par ((parOf par)^[k] x) = (parOf par)^[k] x

theorem iter_lt {par N : ℕ} (h : UFInv par N) {x : ℕ} (hx : x < N) : ∀ k, (parOf par)^[k] x < N
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (h _ (iter_lt h hx k)).1

theorem iter_root {par r : ℕ} (hr : parOf par r = r) : ∀ t, (parOf par)^[t] r = r
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply, hr, iter_root hr t]

theorem iter_after_root {par x k : ℕ} (hk : parOf par ((parOf par)^[k] x) = (parOf par)^[k] x) (t : ℕ) :
    (parOf par)^[k + t] x = (parOf par)^[k] x := by
  rw [Nat.add_comm, Function.iterate_add_apply, iter_root hk]

/-- Enough fuel gives the root. -/
theorem pfind_root {par : ℕ} : ∀ (k n x : ℕ), parOf par ((parOf par)^[k] x) = (parOf par)^[k] x → k ≤ n →
    pfind par n x = (parOf par)^[k] x
  | 0, 0, x, _, _ => rfl
  | 0, n + 1, x, hk, _ => by
    simp only [Function.iterate_zero, id] at hk ⊢
    unfold pfind
    have : (pg 7 par x == x) = true := by simpa [parOf] using hk
    rw [if_pos this]
  | k + 1, 0, x, _, hkn => absurd hkn (by omega)
  | k + 1, n + 1, x, hk, hkn => by
    unfold pfind
    by_cases hx : (pg 7 par x == x) = true
    · rw [if_pos hx]
      have hx' : parOf par x = x := by simpa [parOf] using hx
      rw [iter_root hx']
    · rw [if_neg hx]
      rw [Function.iterate_succ_apply] at hk ⊢
      exact pfind_root k n (parOf par x) hk (by omega)

/-- **A root within `N` steps** (pigeonhole). -/
theorem depth_lt {par N : ℕ} (h : UFInv par N) {x : ℕ} (hx : x < N) :
    ∃ k < N, parOf par ((parOf par)^[k] x) = (parOf par)^[k] x := by
  classical
  have hex := (h x hx).2
  obtain ⟨k0, hk0, hmin⟩ : ∃ k0, parOf par ((parOf par)^[k0] x) = (parOf par)^[k0] x ∧
      ∀ k, parOf par ((parOf par)^[k] x) = (parOf par)^[k] x → k0 ≤ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩
  by_cases hlt : k0 < N
  · exact ⟨k0, hlt, hk0⟩
  exfalso
  have hmaps : ∀ t ∈ Finset.range (N + 1), (parOf par)^[t] x ∈ Finset.range N := fun t _ =>
    Finset.mem_range.2 (iter_lt h hx t)
  have hcard : (Finset.range N).card < (Finset.range (N + 1)).card := by simp
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at ha hb
  -- order the two indices
  obtain ⟨t1, t2, ht12, ht2, heq'⟩ : ∃ t1 t2, t1 < t2 ∧ t2 ≤ N ∧ (parOf par)^[t1] x = (parOf par)^[t2] x := by
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1
    · exact ⟨a, b, h1, by omega, heq⟩
    · exact ⟨b, a, h1, by omega, heq.symm⟩
  -- the root is reached at the smaller index k0 - (t2 - t1)
  have hk0N : N ≤ k0 := by omega
  have hsmall : (parOf par)^[k0 - (t2 - t1)] x = (parOf par)^[k0] x := by
    have e1 : k0 = (k0 - t2) + t2 := by omega
    have e2 : k0 - (t2 - t1) = (k0 - t2) + t1 := by omega
    rw [e2, Function.iterate_add_apply, heq', ← Function.iterate_add_apply, ← e1]
  have hroot : parOf par ((parOf par)^[k0 - (t2 - t1)] x) = (parOf par)^[k0 - (t2 - t1)] x := by
    rw [hsmall]
    exact hk0
  have := hmin _ hroot
  omega

/-- The root of a label (classical). -/
noncomputable def rootOf (par N x : ℕ) : ℕ := by
  classical
  exact if h : UFInv par N ∧ x < N then (parOf par)^[Classical.choose (depth_lt h.1 h.2)] x else x

theorem rootOf_spec {par N : ℕ} (h : UFInv par N) {x : ℕ} (hx : x < N) :
    ∃ k < N, parOf par ((parOf par)^[k] x) = (parOf par)^[k] x ∧ rootOf par N x = (parOf par)^[k] x := by
  unfold rootOf
  rw [dif_pos ⟨h, hx⟩]
  obtain ⟨hk, hr⟩ := Classical.choose_spec (depth_lt h hx)
  exact ⟨_, hk, hr, rfl⟩

theorem rootOf_lt {par N : ℕ} (h : UFInv par N) {x : ℕ} (hx : x < N) : rootOf par N x < N := by
  obtain ⟨k, -, -, hk⟩ := rootOf_spec h hx
  rw [hk]
  exact iter_lt h hx k

theorem rootOf_root {par N : ℕ} (h : UFInv par N) {x : ℕ} (hx : x < N) :
    parOf par (rootOf par N x) = rootOf par N x := by
  obtain ⟨k, -, hr, hk⟩ := rootOf_spec h hx
  rw [hk]
  exact hr

/-- Two root indices give the same root. -/
theorem iter_root_unique {par x k k' : ℕ} (hk : parOf par ((parOf par)^[k] x) = (parOf par)^[k] x)
    (hk' : parOf par ((parOf par)^[k'] x) = (parOf par)^[k'] x) : (parOf par)^[k] x = (parOf par)^[k'] x := by
  rcases Nat.le_total k k' with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (iter_after_root hk t).symm
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact iter_after_root hk' t

theorem rootOf_eq_iter {par N : ℕ} (h : UFInv par N) {x k : ℕ} (hx : x < N)
    (hk : parOf par ((parOf par)^[k] x) = (parOf par)^[k] x) : rootOf par N x = (parOf par)^[k] x := by
  obtain ⟨k', -, hr, hk'⟩ := rootOf_spec h hx
  rw [hk']
  exact iter_root_unique hr hk

theorem rootOf_of_root {par N : ℕ} (h : UFInv par N) {r : ℕ} (hr : r < N) (hroot : parOf par r = r) :
    rootOf par N r = r :=
  rootOf_eq_iter (k := 0) h hr hroot

/-- **`fnd` is the root** (labels below `N ≤ 128`). -/
theorem fnd_root {s : PS} {N : ℕ} (h : UFInv s.par N) (hN : N ≤ 128) {x : ℕ} (hx : x < N) :
    fnd s x = rootOf s.par N x := by
  obtain ⟨k, hk, hr, hkr⟩ := rootOf_spec h hx
  rw [hkr]
  exact pfind_root k 128 x hr (by omega)

/-! ### Linking two roots -/

theorem parOf_link {par ra rb : ℕ} (hra : ra < 128) (y : ℕ) :
    parOf (ps 7 par rb ra) y = if y = rb then ra else parOf par y := by
  unfold parOf
  by_cases hy : y = rb
  · rw [if_pos hy, hy]
    exact pg_ps_self _ _ (by norm_num; omega)
  · rw [if_neg hy]
    exact pg_ps_ne _ (by norm_num; omega) hy

/-- Off the root `rb`, the paths of the old and the new parent field agree up to the first root. -/
theorem iter_link_eq {par ra rb : ℕ} (hra : ra < 128) {x : ℕ} :
    ∀ k, (∀ t < k, (parOf par)^[t] x ≠ rb) → (parOf (ps 7 par rb ra))^[k] x = (parOf par)^[k] x
  | 0, _ => rfl
  | k + 1, hne => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_link_eq hra k (fun t ht => hne t (by omega)),
      parOf_link hra, if_neg (hne k (by omega))]

/-- Before the first root index the path avoids every root. -/
theorem iter_ne_root {par x k : ℕ} (hmin : ∀ t < k, parOf par ((parOf par)^[t] x) ≠ (parOf par)^[t] x)
    {r : ℕ} (hr : parOf par r = r) : ∀ t < k, (parOf par)^[t] x ≠ r := by
  intro t ht heq
  exact hmin t ht (by rw [heq]; exact hr)

/-- **Linking keeps the invariant, and the new root is `ra` for the old class of `rb`.** -/
theorem link_inv {par N ra rb : ℕ} (h : UFInv par N) (hN : N ≤ 128) (hra : ra < N) (hrb : rb < N)
    (hra' : parOf par ra = ra) (hrb' : parOf par rb = rb) (hne : ra ≠ rb) :
    UFInv (ps 7 par rb ra) N ∧ ∀ x < N,
      rootOf (ps 7 par rb ra) N x = if rootOf par N x = rb then ra else rootOf par N x := by
  have hra128 : ra < 128 := by omega
  -- for each label: the new path and its root
  have key : ∀ x < N, ∃ k', parOf (ps 7 par rb ra) ((parOf (ps 7 par rb ra))^[k'] x) =
      (parOf (ps 7 par rb ra))^[k'] x ∧
      (parOf (ps 7 par rb ra))^[k'] x = if rootOf par N x = rb then ra else rootOf par N x := by
    intro x hx
    classical
    have hex := (h x hx).2
    obtain ⟨k, hk, hmin⟩ : ∃ k, parOf par ((parOf par)^[k] x) = (parOf par)^[k] x ∧
        ∀ t < k, parOf par ((parOf par)^[t] x) ≠ (parOf par)^[t] x :=
      ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
    have hroot : rootOf par N x = (parOf par)^[k] x := rootOf_eq_iter h hx hk
    have hpath := iter_link_eq (par := par) (ra := ra) (rb := rb) (x := x) hra128 k
      (iter_ne_root hmin hrb')
    have h1 : parOf (ps 7 par rb ra) rb = ra := by rw [parOf_link hra128, if_pos rfl]
    have h2 : parOf (ps 7 par rb ra) ra = ra := by rw [parOf_link hra128, if_neg hne, hra']
    by_cases hb : (parOf par)^[k] x = rb
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hpath, hb, h1, h2]
      · rw [Function.iterate_succ_apply', hpath, hb, h1, hroot, if_pos hb]
    · refine ⟨k, ?_, ?_⟩
      · rw [hpath, parOf_link hra128, if_neg hb, hk]
      · rw [hpath, hroot, if_neg hb]
  have hinv : UFInv (ps 7 par rb ra) N := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [parOf_link hra128]
      split_ifs
      · exact hra
      · exact (h x hx).1
    · obtain ⟨k', hk', -⟩ := key x hx
      exact ⟨k', hk'⟩
  refine ⟨hinv, fun x hx => ?_⟩
  obtain ⟨k', hk', he⟩ := key x hx
  rw [rootOf_eq_iter hinv hx hk', he]

/-! ### `umerge` -/

theorem umerge_par (s : PS) (a b : ℕ) :
    (umerge s a b).par = if fnd s a = fnd s b then s.par else ps 7 s.par (fnd s b) (fnd s a) := by
  simp only [umerge, beq_iff_eq]
  split_ifs <;> rfl

theorem umerge_msk (s : PS) (a b : ℕ) :
    (umerge s a b).msk = if fnd s a = fnd s b then s.msk
      else ps 16 s.msk (fnd s a) (pg 16 s.msk (fnd s a) ||| pg 16 s.msk (fnd s b)) := by
  simp only [umerge, beq_iff_eq]
  split_ifs <;> rfl

theorem umerge_fl (s : PS) (a b : ℕ) :
    (umerge s a b).fl = if fnd s a = fnd s b then s.fl
      else ps 7 s.fl (fnd s a) (if pg 7 s.fl (fnd s a) != 0 then pg 7 s.fl (fnd s a) else pg 7 s.fl (fnd s b)) := by
  simp only [umerge, beq_iff_eq]
  split_ifs <;> rfl

/-- **`fnd` after `umerge`.** -/
theorem fnd_umerge {s : PS} {N : ℕ} (h : UFInv s.par N) (hN : N ≤ 128) {a b : ℕ} (ha : a < N) (hb : b < N) :
    UFInv (umerge s a b).par N ∧ ∀ x < N,
      fnd (umerge s a b) x = if fnd s x = fnd s b then fnd s a else fnd s x := by
  have hpar := umerge_par s a b
  rw [fnd_root h hN ha, fnd_root h hN hb] at hpar ⊢
  by_cases hab : rootOf s.par N a = rootOf s.par N b
  · rw [if_pos hab] at hpar
    have hfnd : ∀ x, fnd (umerge s a b) x = fnd s x := fun x => by
      unfold fnd
      rw [hpar]
    refine ⟨by rw [hpar]; exact h, fun x hx => ?_⟩
    rw [hfnd, fnd_root h hN hx]
    split_ifs with h1
    · rw [h1, hab]
    · rfl
  · rw [if_neg hab] at hpar
    obtain ⟨hinv, hroot⟩ := link_inv h hN (rootOf_lt h ha) (rootOf_lt h hb) (rootOf_root h ha) (rootOf_root h hb) hab
    have hinv' : UFInv (umerge s a b).par N := by
      rw [hpar]
      exact hinv
    refine ⟨hinv', fun x hx => ?_⟩
    rw [fnd_root hinv' hN hx, hpar, hroot x hx, fnd_root h hN hx]

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.pg_ps_self
#print axioms Erdos64.Planar.L9.pg_ps_ne
#print axioms Erdos64.Planar.L9.pg_packL
#print axioms Erdos64.Planar.L9.depth_lt
#print axioms Erdos64.Planar.L9.fnd_root
#print axioms Erdos64.Planar.L9.link_inv
#print axioms Erdos64.Planar.L9.fnd_umerge
