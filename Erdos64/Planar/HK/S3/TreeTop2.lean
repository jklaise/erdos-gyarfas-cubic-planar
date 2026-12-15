module

public import Erdos64.Planar.HK.S3.TreeT4Cert
public import Erdos64.Planar.HK.S3.TreeSub

/-!
Erdos64 for cubic planar graphs: the two-maximal top forms (Track S3, round 11).

The c1-only theorem `chkTop4_sound_pi` (TreeT4Cert.lean) is kept unchanged. The forms below take both
`c1 ∈ PiF H f` and `c2 ∈ PiF H f`, as the use site supplies them (coordinator decision H1). The nested-pair
kill (SUB, TreeSub.lean) is used only through these forms.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The T4 top form with both clusters maximal. It is `chkTop4_sound_pi` with the extra hypothesis `c2 ∈ PiF`,
which is not used. -/
theorem chkTop4_sound_pi2 {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f) (L a : ℕ)
    (order : List (ℕ × ℕ)) (hL : H.ρ.faceLen f = L) (hd : c2.d₀ = H.ρ.fdart c1.d₀ a)
    (hm1 : c1.T.path.length ≤ L) (hm2 : c2.T.path.length ≤ L) (hL128 : L ≤ 128)
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) (c : TCert)
    (h : chkTop4 (pairOf c1.T c2.T L a order) c = true) : False :=
  chkTop4_sound_pi c1 c2 L a order hL hd hm1 hm2 hL128 hPi1 c h

/-- SUB top form, smaller side c2: both clusters maximal, the face set of c2 inside that of c1, and a face of c1
outside c2. -/
theorem sub_top_c2 {H : HK.HKData G} {f : H.ρ.Face} {c1 c2 : Cluster H f}
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f)
    (h2 : c2.faceSet ⊆ c1.faceSet) (h3 : ∃ x ∈ c1.faceSet, x ∉ c2.faceSet) : False :=
  sub_sound hPi2 h2 h3

/-- SUB top form, smaller side c1: both clusters maximal, the face set of c1 inside that of c2, and a face of c2
outside c1. -/
theorem sub_top_c1 {H : HK.HKData G} {f : H.ρ.Face} {c1 c2 : Cluster H f}
    (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f)
    (h2 : c1.faceSet ⊆ c2.faceSet) (h3 : ∃ x ∈ c2.faceSet, x ∉ c1.faceSet) : False :=
  sub_sound hPi1 h2 h3

#print axioms chkTop4_sound_pi2
#print axioms sub_top_c2
#print axioms sub_top_c1

end Erdos64.Planar.HK.S3.Tree
