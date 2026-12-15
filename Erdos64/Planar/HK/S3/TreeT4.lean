/-
Erdős Problem 64 for cubic planar graphs: the computable T4 check (Track S3T, item 2).

A T4 witness names a type `T` of `orientedTypes`, an anchor `a`, and for each internal face of `T` a face
of the configuration with a rotation. The Boolean check `t4Check` reads the labels of the complete
configuration and verifies the label-level obligations of a constructed cluster:

1. the path of `T` lies on the f-labels `(a + i) mod L`,
2. the labels of the vertices of `T` are injective,
3. every internal face of `T` is a cluster face of the same length, matched by a rotation (no reflection),
4. every cluster-1 face is matched (coverage), and
5. one cluster-2 face, whose label set differs from every cluster-1 face, is matched (extra).

The check is label-level only. Its soundness through a `Cluster` and `not_ssubset_of_mem_piF`
is built: layers 1 to 3 are in `TreeT4Sound.lean`, `TreeT4Extract.lean` and `TreeT4Phi.lean`, and
layers 4 and 5, with the main theorem `t4_sound`, are in `TreeT4Build.lean`. A T4 closure of a
complete survivor also needs a new `Cert` leaf (`Cert.t4`), which is not built. See
`TRACK_S3T_REPORT.md`, section 12.10.
-/
module

public import Erdos64.Planar.HK.S3.TreeBitsProd

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

/-- A T4 witness: a type index into `orientedTypes`, an anchor, and for each internal face of the type a
pair (index of the configuration face, rotation). Index `0` of the configuration is the first cluster-1
face. Indices `P.faces1.length` and above are the cluster-2 faces. -/
structure T4Witness where
  t : ℕ
  a : ℕ
  img : List (ℕ × ℕ)

/-- The label cycles of the cluster faces, in the order of `clusterFaces`. -/
def cfgLabels (P : Pair) (st : State) : List (List (Option ℕ)) :=
  (clusterFaces P).map (fun fc => labFace st fc)

/-- The internal faces of a type as vertex numbers. -/
def natFaces (T : ClusterType) : List (List ℕ) := T.faces.map (fun F => F.map Fin.val)

/-- The path of a type as vertex numbers. -/
def natPath (T : ClusterType) : List ℕ := T.path.map Fin.val

/-- A cycle of the configuration, when every vertex is decided. -/
def decidedCycle : List (Option ℕ) → Option (List ℕ)
  | [] => some []
  | none :: _ => none
  | some ℓ :: cs => (decidedCycle cs).map (fun r => ℓ :: r)

/-- Every cycle of the configuration is decided. -/
def decidedCycles : List (List (Option ℕ)) → Option (List (List ℕ))
  | [] => some []
  | c :: cs => (decidedCycle c).bind (fun x => (decidedCycles cs).map (fun r => x :: r))

/-- Add the labels of one internal face, read at rotation `r`. A vertex keeps its label. -/
def addFace (cyc : List ℕ) (F : List ℕ) (r : ℕ) (phi : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  let l := F.length
  (List.range l).foldlM (fun acc i =>
    let v := F.getD i 0
    let x := cyc.getD ((r + i) % l) 0
    match List.lookup v acc with
    | some y => if y = x then some acc else none
    | none => some ((v, x) :: acc)) phi

/-- Two cycles have the same set of labels. -/
def setEq (A B : List ℕ) : Bool :=
  A.all (fun x => B.contains x) && B.all (fun x => A.contains x)

/-- The label map of a witness: the internal faces are read in order, at their rotations. -/
def t4Fold (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness) :
    Option (List (ℕ × ℕ)) :=
  ((natFaces T).zip w.img).foldlM (fun (acc : List (ℕ × ℕ)) (p : List ℕ × (ℕ × ℕ)) =>
    match cfg[p.2.1]? with
    | none => none
    | some cyc => if cyc.length = p.1.length then addFace cyc p.1 p.2.2 acc else none)
    ((List.range (natPath T).length).map (fun i => ((natPath T).getD i 0, (w.a + i) % P.L)))

/-- The check on decided cycles. -/
def t4CheckCore (P : Pair) (cfg : List (List ℕ)) (T : ClusterType) (w : T4Witness) : Bool :=
  let faces := natFaces T
  let path := natPath T
  let L := P.L
  let n1 := P.faces1.length
  let phi0 : List (ℕ × ℕ) :=
    (List.range path.length).map (fun i => (path.getD i 0, (w.a + i) % L))
  let folded := t4Fold P cfg T w
  let lenOK := (faces.zip w.img).all (fun p =>
    match cfg[p.2.1]? with
    | some cyc => decide (cyc.length = p.1.length)
    | none => false)
  let cfgSet := cfg.flatten
  if decide (path.length ≤ L) && decide (w.img.length = faces.length) && lenOK &&
      decide path.Nodup &&
      (List.range path.length).all (fun i => cfgSet.contains ((w.a + i) % L)) then
    match folded with
    | none => false
    | some phi =>
      decide (phi.map Prod.fst).Nodup && decide (phi.map Prod.snd).Nodup &&
        (List.range T.n).all (fun v => (List.lookup v phi).isSome) &&
        (List.range n1).all (fun j => w.img.any (fun p => p.1 == j)) &&
        w.img.any (fun p => decide (n1 ≤ p.1) &&
          !((List.range n1).any (fun j => setEq (cfg.getD p.1 []) (cfg.getD j []))))
  else false

/-- The computable T4 check on a configuration state. -/
def t4Check (P : Pair) (st : State) (w : T4Witness) : Bool :=
  match decidedCycles (cfgLabels P st), orientedTypes[w.t]? with
  | some cfg, some T => t4CheckCore P cfg T w
  | _, _ => false

end Erdos64.Planar.HK.S3.Tree
