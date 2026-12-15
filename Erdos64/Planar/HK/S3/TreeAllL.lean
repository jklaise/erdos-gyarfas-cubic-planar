/-
Erdős Problem 64 for cubic planar graphs: root-level placements for every face length (Track S3T).
-/
module

public import Erdos64.Planar.HK.S3.TreeReal

/-!
# Root-level placements for every face length

For the pairs key 1 against key 2 and key 1 against key 21, the placements `a = 0` and `a = L - 1`
are refuted at the root. No decision is needed, and the witnesses use only the positions `0` and `1`
of `f`. So the Boolean checks below hold for every face length `L` with `3 ≤ L ≤ 128`, which the
kernel checks by a bounded `decide`.

* `a = 0`: the triangle of cluster 1 and the triangle of cluster 2 lie on the f-edge `f_0 f_1`. The
  pentagon of cluster 2 is extra. Maximality of `c1` is needed (`maxroot_sound`).
* `a = L - 1`: the triangle of cluster 1 and the pentagon of cluster 2 lie on the f-edge `f_0 f_1`.
  Their lengths differ, so the `m2` leaf at the root refutes it (`m2_sound`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

/-- The root maximality check of placement `0` for key 1 against key 2, for every face length. -/
theorem allL_max_12 : ∀ L < 129, 3 ≤ L →
    chkMaxRoot (pairOf hk01 hk02 L 0 []) (initState (pairOf hk01 hk02 L 0 []))
      [(1, 2, 1, 1)] 3 = true := by
  decide +kernel

/-- The root `m2` check of placement `L - 1` for key 1 against key 2, for every face length. -/
theorem allL_m2_12 : ∀ L < 129, 3 ≤ L →
    chkM2 (pairOf hk01 hk02 L (L - 1) []) (initState (pairOf hk01 hk02 L (L - 1) []))
      0 0 1 1 3 3 = true := by
  decide +kernel

/-- The root maximality check of placement `0` for key 1 against key 21, for every face length. -/
theorem allL_max_121 : ∀ L < 129, 3 ≤ L →
    chkMaxRoot (pairOf hk01 hk21 L 0 []) (initState (pairOf hk01 hk21 L 0 []))
      [(1, 2, 1, 1)] 3 = true := by
  decide +kernel

/-- The root `m2` check of placement `L - 1` for key 1 against key 21, for every face length. -/
theorem allL_m2_121 : ∀ L < 129, 3 ≤ L →
    chkM2 (pairOf hk01 hk21 L (L - 1) []) (initState (pairOf hk01 hk21 L (L - 1) []))
      0 0 1 1 3 3 = true := by
  decide +kernel

/-- Placement `0` for key 1 against key 2, for every face length `3 ≤ L ≤ 128`. The clusters
`c1` must be maximal. -/
theorem no_pair_1_2_allL_a0 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (h1 : c1.T = hk01) (h2 : c2.T = hk02) (L : ℕ) (hL : H.ρ.faceLen f = L) (hL3 : 3 ≤ L)
    (hL128 : L ≤ 128) (a : ℕ) (ha : a = 0) (hPi : c1 ∈ PiF H f)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) : False := by
  subst ha
  have hp1 : hk01.path.length = 2 := by decide
  have hp2 : hk02.path.length = 3 := by decide
  have hm1 : c1.T.path.length ≤ L := by rw [h1, hp1]; omega
  have hm2 : c2.T.path.length ≤ L := by rw [h2, hp2]; omega
  have hP := maxroot_sound (realOf H c1 c2 L 0 [] hL hd hm1 hm2 hL128)
    (good_init (realOf H c1 c2 L 0 [] hL hd hm1 hm2 hL128))
    [(1, 2, 1, 1)] 3 (by rw [h1, h2]; exact allL_max_12 L (by omega) hL3)
  exact maxPremises_false H c1 c2 L 0 [] hL hd hm1 hm2 hL128 hPi hP

/-- Placement `L - 1` for key 1 against key 2, for every face length `3 ≤ L ≤ 128`. No maximality
is needed. -/
theorem no_pair_1_2_allL_am1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (h1 : c1.T = hk01) (h2 : c2.T = hk02) (L : ℕ) (hL : H.ρ.faceLen f = L) (hL3 : 3 ≤ L)
    (hL128 : L ≤ 128) (a : ℕ) (ha : a = L - 1)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) : False := by
  subst ha
  have hp1 : hk01.path.length = 2 := by decide
  have hp2 : hk02.path.length = 3 := by decide
  have hm1 : c1.T.path.length ≤ L := by rw [h1, hp1]; omega
  have hm2 : c2.T.path.length ≤ L := by rw [h2, hp2]; omega
  exact m2_sound (realOf H c1 c2 L (L - 1) [] hL hd hm1 hm2 hL128)
    (good_init (realOf H c1 c2 L (L - 1) [] hL hd hm1 hm2 hL128))
    (by rw [h1, h2]; exact allL_m2_12 L (by omega) hL3)

/-- Placement `0` for key 1 against key 21, for every face length `3 ≤ L ≤ 128`. The clusters `c1`
must be maximal. -/
theorem no_pair_1_21_allL_a0 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (h1 : c1.T = hk01) (h2 : c2.T = hk21) (L : ℕ) (hL : H.ρ.faceLen f = L) (hL3 : 3 ≤ L)
    (hL128 : L ≤ 128) (a : ℕ) (ha : a = 0) (hPi : c1 ∈ PiF H f)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) : False := by
  subst ha
  have hp1 : hk01.path.length = 2 := by decide
  have hp2 : hk21.path.length = 3 := by decide
  have hm1 : c1.T.path.length ≤ L := by rw [h1, hp1]; omega
  have hm2 : c2.T.path.length ≤ L := by rw [h2, hp2]; omega
  have hP := maxroot_sound (realOf H c1 c2 L 0 [] hL hd hm1 hm2 hL128)
    (good_init (realOf H c1 c2 L 0 [] hL hd hm1 hm2 hL128))
    [(1, 2, 1, 1)] 3 (by rw [h1, h2]; exact allL_max_121 L (by omega) hL3)
  exact maxPremises_false H c1 c2 L 0 [] hL hd hm1 hm2 hL128 hPi hP

/-- Placement `L - 1` for key 1 against key 21, for every face length `3 ≤ L ≤ 128`. No
maximality is needed. -/
theorem no_pair_1_21_allL_am1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (h1 : c1.T = hk01) (h2 : c2.T = hk21) (L : ℕ) (hL : H.ρ.faceLen f = L) (hL3 : 3 ≤ L)
    (hL128 : L ≤ 128) (a : ℕ) (ha : a = L - 1)
    (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) : False := by
  subst ha
  have hp1 : hk01.path.length = 2 := by decide
  have hp2 : hk21.path.length = 3 := by decide
  have hm1 : c1.T.path.length ≤ L := by rw [h1, hp1]; omega
  have hm2 : c2.T.path.length ≤ L := by rw [h2, hp2]; omega
  exact m2_sound (realOf H c1 c2 L (L - 1) [] hL hd hm1 hm2 hL128)
    (good_init (realOf H c1 c2 L (L - 1) [] hL hd hm1 hm2 hL128))
    (by rw [h1, h2]; exact allL_m2_121 L (by omega) hL3)

end Erdos64.Planar.HK.S3.Tree
