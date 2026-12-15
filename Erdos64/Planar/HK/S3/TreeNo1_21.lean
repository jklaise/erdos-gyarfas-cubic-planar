/-
Erdős Problem 64 for cubic planar graphs: the certificates for keys 1 and 21 on a face of length 9
(Track S3T).
-/
module

public import Erdos64.Planar.HK.S3.TreeReal
public import Erdos64.Planar.HK.S3.Cert.Pair1_21
public import Erdos64.Planar.HK.S3.Cert.Pair1_21a0

/-!
# Key 1 against key 21 on a face of length 9

Let `c1` have type `(3)` (key 1) and let `c2` have type `(3,5^3)` (key 21) on a face `f` of length 9.
Let `c2` be placed at `f_a`, where `a` is one of the four overlapping placements `0, 1, 7, 8`.
Let `c1` be maximal, that is `c1 ∈ PiF H f`. Then `False`.

* `a = 0`: a root maximality argument (`Cert.Pair1_21a0`).
* `a = 1, 7`: trees with `t3` and `l13` leaves (`Cert.Pair1_21`), the placement `7` has depth four.
* `a = 8`: a root tree with `m2` leaves (`Cert.Pair1_21`).

The other placements `2 … 6` have no overlap of the paths on `f`, so they are not claimed.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

theorem no_pair_1_21 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) {f : H.ρ.Face} (c1 c2 : Cluster H f)
    (h1 : c1.T = hk01) (h2 : c2.T = hk21) (hL : H.ρ.faceLen f = 9) (a : ℕ) (ha : a < 9)
    (hov : a ∈ [0, 1, 7, 8]) (hPi : c1 ∈ PiF H f) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a) : False := by
  have hm1 : c1.T.path.length ≤ 9 := by rw [h1]; decide
  have hm2 : c2.T.path.length ≤ 9 := by rw [h2]; decide
  interval_cases a
  · have hP := maxroot_sound
      (realOf H c1 c2 9 0 Cert.Pair1_21a0.order hL hd hm1 hm2 (by norm_num))
      (good_init (realOf H c1 c2 9 0 Cert.Pair1_21a0.order hL hd hm1 hm2 (by norm_num)))
      Cert.Pair1_21a0.maxCert Cert.Pair1_21a0.eCert
      (by rw [h1, h2]; exact Cert.Pair1_21a0.checkMax)
    exact maxPremises_false H c1 c2 9 0 Cert.Pair1_21a0.order hL hd hm1 hm2 (by norm_num) hPi hP
  · exact chkTop_sound (realOf H c1 c2 9 1 Cert.Pair1_21.order hL hd hm1 hm2 (by norm_num))
      Cert.Pair1_21.cert1 (by rw [h1, h2]; exact Cert.Pair1_21.check1)
  · exact absurd hov (by decide)
  · exact absurd hov (by decide)
  · exact absurd hov (by decide)
  · exact absurd hov (by decide)
  · exact absurd hov (by decide)
  · exact chkTop_sound (realOf H c1 c2 9 7 Cert.Pair1_21.order hL hd hm1 hm2 (by norm_num))
      Cert.Pair1_21.cert7 (by rw [h1, h2]; exact Cert.Pair1_21.check7)
  · exact chkTop_sound (realOf H c1 c2 9 8 Cert.Pair1_21.order hL hd hm1 hm2 (by norm_num))
      Cert.Pair1_21.cert8 (by rw [h1, h2]; exact Cert.Pair1_21.check8)

end Erdos64.Planar.HK.S3.Tree
