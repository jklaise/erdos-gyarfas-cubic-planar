/-
Erdős Problem 64 for cubic planar graphs: the (6,12) runs as data (Track S3L).

A run is an orientation code `o` (0 nn, 1 nm, 2 mn, 3 mm: a mirrored first type when `o ≥ 2`, a mirrored
second type when `o` is odd), a face length `K`, an offset `a`, the decision order, and the certificate.
`chkRun612 r` is the check of the run; the batch modules `Run612Bk…` prove that every run of a batch passes.
-/
module

public import Erdos64.Planar.HK.S3.TreeX

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3

/-- One (6,12) run. -/
structure Run612 where
  o : ℕ
  K : ℕ
  a : ℕ
  order : List (ℕ × ℕ)
  tree : XCert

/-- The first cluster type of orientation `o`. -/
def T1o (o : ℕ) : ClusterType := if 2 ≤ o then (hk06).mirror else hk06

/-- The second cluster type of orientation `o`. -/
def T2o (o : ℕ) : ClusterType := if o % 2 = 1 then (hk12).mirror else hk12

/-- The check of one run: the certificate passes for the placement of the two types. -/
def chkRun612 (r : Run612) : Bool :=
  chkTopX (pairOf (T1o r.o) (T2o r.o) r.K r.a r.order) r.tree

end Erdos64.Planar.HK.S3.Tree
