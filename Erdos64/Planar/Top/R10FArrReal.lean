/-
Erdős Problem 64 for cubic planar graphs: pilot (c) of the size-17 engine bridge, the arrangement model P3 (agent
R10F, 2026-12-09): the Lean meaning of "the family `R` around the 17-face realises the arrangement `a`", the validity
test of an arrangement (the rules of the kernel generator `R10FArrGen3`), the completeness statement for one point
as a named `Prop`, and the first rule lemmas (R-a at consecutive positions).
-/
module

public import Erdos64.Planar.Top.R10FArrGen3
public import Erdos64.Planar.Top.R10FStar
public import Erdos64.Planar.Top.MRowCompat
public import Erdos64.Planar.HK.S2.BaseItems

/-!
# The arrangement model at length 17 (pilot)

* `Arr`: an arrangement as data: per slot (cluster) its class code (`R10FArrGen3`), orientation (`true` = the type
  chain runs forward along `f`, that is `mirOf = false`) and the gap length after it; the size word of the 17
  positions as a `Nat` with 4 bits per position (chain sizes; gap classes 6, 7, 9, 10, and `0` = B).
* `validArr p a`: the generator's test (classes = the point `p` with its first class in slot 0, gap lengths at least
  1 filling 17 positions, word = template at chain positions and a gap class at gap positions, every constraint).
* `classOf c`: the class code of a cluster (keys 1 and 2 split by the flank lengths, as S17B's flank classes).
* `Realises H D R a`: from position `r` of the dart `D`, slot `s` is a member `c s` of `R` with the class, the
  orientation and the path start of the slot; the slots are all of `R`, each once; every gap position has the gap
  class of the word.
* `FamOK`, `ClassVec`, `GapCover` (L5 as a named input: it needs C4.5, which is not in Lean, and REPS).
* `Arr17Complete H p`: the completeness statement of P3 at the point `p` (pilot: a named `Prop`, not proved).
* `nbr_adj_succ`, `pair_rule_succ`, `inU7_false`, `pair_ok_succ`: R-a at consecutive positions.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17K

open SimpleGraph Finset Erdos64.Planar.Top.Brg HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Arrangements as data -/

/-- An arrangement (pilot form). -/
structure Arr where
  cls : List ℕ
  ori : List Bool
  gl : List ℕ
  word : ℕ

/-- The start position of slot `s` (slot 0 at position 0). -/
def startOf (a : Arr) (s : ℕ) : ℕ :=
  ((a.cls.zip a.gl).take s).foldl (fun acc cg => acc + (chainOf cg.1).length + cg.2) 0

/-- A gap class: 6, 7, 9, 10, or `0` (B). -/
def isGapVal (v : ℕ) : Bool := v == 6 || v == 7 || v == 9 || v == 10 || v == 0

/-- **Validity of an arrangement for the point `p`** (class codes sorted as in S17B; `p.head?` is the class of
slot 0): the generator's rules R-a .. R-f and the gap domain L5. -/
def validArr (p : List ℕ) (a : Arr) : Bool :=
  let t := build a.cls a.ori a.gl
  a.cls.head? == p.head? &&
  (List.range 23).all (fun k => a.cls.count k == p.count k) &&
  a.cls.length == a.ori.length && a.cls.length == a.gl.length &&
  a.gl.all (fun g => 1 ≤ g) &&
  a.cls.foldl (fun s c => s + (chainOf c).length) 0 + a.gl.foldl (· + ·) 0 == 17 &&
  a.word < 2 ^ 68 &&
  (List.range 17).all (fun j => if getW t.w j == 1 then isGapVal (getW a.word j)
    else getW a.word j == getW t.w j) &&
  t.cons.all (fun c => c.ok a.word)

/-- The gap class of a face length: 6, 7, 9, 10 exact, `0` (B) from 11 on, `1` otherwise. -/
def gapClass (n : ℕ) : ℕ := if n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 then n else if 11 ≤ n then 0 else 1

/-- The class code of a key other than 1 and 2 (`99`: not in the pilot table). -/
def codeOfKey : ℕ → ℕ
  | 3 => 5
  | 21 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | 8 => 10
  | 10 => 11
  | 11 => 12
  | 16 => 13
  | 26 => 14
  | 12 => 15
  | 7 => 16
  | 15 => 17
  | 31 => 18
  | 32 => 19
  | 9 => 20
  | 24 => 21
  | 25 => 22
  | _ => 99

/-- **The class code of a cluster** (pilot). Key 1: S3a if a flank has length 9, S3c if both flanks have length
10, S3b if one flank has length 10, else S3c. Key 2: S35a if the far flank of the 3-face (at the end `P[0]` of the
type chain; ASSUMED: `mirOf c = false` means the type chain runs forward) has length 9, else S35b. -/
noncomputable def classOf {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) : ℕ :=
  let fl := fun j => H.ρ.faceLen (H.ρ.nbr c.d₀ j)
  if keyOf c = 1 then
    (if fl (H.ρ.faceLen f - 1) = 9 ∨ fl 1 = 9 then 0
     else if fl (H.ρ.faceLen f - 1) = 10 ∧ fl 1 = 10 then 2
     else if fl (H.ρ.faceLen f - 1) = 10 ∨ fl 1 = 10 then 1 else 2)
  else if keyOf c = 2 then (if fl (if mirOf c then 2 else H.ρ.faceLen f - 1) = 9 then 3 else 4)
  else codeOfKey (keyOf c)

/-! ### Realisation and the completeness statement -/

/-- **Realisation (pilot form).** From position `r` of the dart `D` of `f`: slot `s` is a member `c s` of `R` with
the class `a.cls[s]`, the orientation `a.ori[s]` (`mirOf = !ori`) and the path start `r + startOf a s`; the slots are
all of `R`, each once; at every gap position `j` the face across the edge `r + j` has the gap class of the word. -/
def Realises (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) (a : Arr) : Prop :=
  ∃ r : ℕ, ∃ c : ℕ → Cluster H (H.ρ.face D),
    (∀ s < a.cls.length, c s ∈ R) ∧
    (∀ s < a.cls.length, ∀ s' < a.cls.length, c s = c s' → s = s') ∧
    (∀ x ∈ R, ∃ s < a.cls.length, c s = x) ∧
    (∀ s < a.cls.length, classOf (c s) = a.cls.getD s 99 ∧ mirOf (c s) = !(a.ori.getD s true) ∧
      (c s).d₀ = H.ρ.fdart D (r + startOf a s)) ∧
    (∀ j < 17, getW (build a.cls a.ori a.gl).w j = 1 →
      gapClass (H.ρ.faceLen (H.ρ.nbr D (r + j))) = getW a.word j)

/-- The family of `brg_family` (the parts the arrangement uses): members of `Π_f`, pairwise path-disjoint. -/
def FamOK (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) : Prop :=
  (∀ c ∈ R, c ∈ PiF H (H.ρ.face D)) ∧
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts

/-- The class vector of `R` is the point `p` (as a multiset of class codes). -/
def ClassVec {H : HK.HKData G} {D : G.Dart} (R : Finset (Cluster H (H.ρ.face D))) (p : List ℕ) : Prop :=
  ∀ k, (R.filter fun c => classOf c = k).card = p.count k

/-- **L5 (coverage) as a named input**: every `f`-neighbour of length 3 or 5 is a chain face of a member of `R`.
It needs C4.5 (tops of contact-free types lie off `f`; not in Lean) and REPS (`cns_exists_reps2`). -/
def GapCover (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) : Prop :=
  ∀ j, (H.ρ.faceLen (H.ρ.nbr D j) = 3 ∨ H.ρ.faceLen (H.ρ.nbr D j) = 5) →
    ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ H.ρ.fdart D j = H.ρ.fdart c.d₀ i

/-- **The completeness statement of P3 at the point `p`** (pilot: a named `Prop`; the plan of its proof is in the
R10F memo, section 21). -/
def Arr17Complete (H : HK.HKData G) (p : List ℕ) : Prop :=
  ∀ D : G.Dart, H.ρ.faceLen (H.ρ.face D) = 17 → ∀ R : Finset (Cluster H (H.ρ.face D)),
    FamOK H D R → ClassVec R p → GapCover H D R → ∃ a : Arr, validArr p a = true ∧ Realises H D R a

/-! ### R-a at consecutive positions -/

/-- Two consecutive `f`-neighbours share the spoke edge between them. -/
theorem nbr_adj_succ (H : HK.HKData G) (D : G.Dart) (j : ℕ) :
    H.FaceAdj (H.ρ.nbr D j) (H.ρ.nbr D (j + 1)) := by
  refine ⟨(H.ρ.spoke D (j + 1)).edge, ?_, ?_⟩
  · have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.spoke D (j + 1))
    rwa [H.ρ.face_spoke_succ_symm D H.cubic j] at h
  · have h := H.ρ.edge_mem_faceEdges (H.ρ.spoke D (j + 1))
    rwa [H.ρ.face_spoke D (j + 1)] at h

/-- **R-a at consecutive positions**: two consecutive `f`-neighbours of a face that is not exceptional never have
`|A| + |B| = 2 + 2 ^ m` (`2 ≤ m ≤ 7`). -/
theorem pair_rule_succ (H : HK.HKData G) (D : G.Dart) (hne : H.ρ.face D ∉ H.exc)
    (h3 : 3 ≤ H.ρ.faceLen (H.ρ.face D)) {j : ℕ} (hj : j + 1 < H.ρ.faceLen (H.ρ.face D))
    (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr D j) + H.ρ.faceLen (H.ρ.nbr D (j + 1)) ≠ 2 + 2 ^ m := fun hsum =>
  H.not_faceAdj_of_sum m hm2 hm7 _ _ (R10F.nbr_ne_of_lt H D h3 hne (Nat.lt_succ_self j) hj) hsum
    (nbr_adj_succ H D j)

/-- `inU7 n = false` when `n` is not a power `2 ^ m` with `2 ≤ m ≤ 7`. -/
theorem inU7_false {n : ℕ} (h : ∀ m, 2 ≤ m → m ≤ 7 → n ≠ 2 ^ m) : inU7 n = false := by
  have h4 : n ≠ 4 := by simpa using h 2 (by norm_num) (by norm_num)
  have h8 : n ≠ 8 := by simpa using h 3 (by norm_num) (by norm_num)
  have h16 : n ≠ 16 := by simpa using h 4 (by norm_num) (by norm_num)
  have h32 : n ≠ 32 := by simpa using h 5 (by norm_num) (by norm_num)
  have h64 : n ≠ 64 := by simpa using h 6 (by norm_num) (by norm_num)
  have h128 : n ≠ 128 := by simpa using h 7 (by norm_num) (by norm_num)
  simp [inU7, h4, h8, h16, h32, h64, h128]

/-- **The `pair` constraint holds for the sizes of two consecutive `f`-neighbours** (R-a in the generator's form). -/
theorem pair_ok_succ (H : HK.HKData G) (D : G.Dart) (hne : H.ρ.face D ∉ H.exc)
    (h3 : 3 ≤ H.ρ.faceLen (H.ρ.face D)) {j : ℕ} (hj : j + 1 < H.ρ.faceLen (H.ρ.face D)) :
    inU7 (H.ρ.faceLen (H.ρ.nbr D j) + H.ρ.faceLen (H.ρ.nbr D (j + 1)) - 2) = false := by
  apply inU7_false
  intro m hm2 hm7 heq
  have hx : 0 < H.ρ.faceLen (H.ρ.nbr D j) := H.ρ.faceLen_pos (H.ρ.fdart D j).symm
  have hy : 0 < H.ρ.faceLen (H.ρ.nbr D (j + 1)) := H.ρ.faceLen_pos (H.ρ.fdart D (j + 1)).symm
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ m := ⟨_, rfl⟩
  rw [← ht] at heq
  exact pair_rule_succ H D hne h3 hj m hm2 hm7 (by rw [← ht]; omega)

end Erdos64.Planar.Top.R10F.Arr17K

end

#print axioms Erdos64.Planar.Top.R10F.Arr17K.nbr_adj_succ
#print axioms Erdos64.Planar.Top.R10F.Arr17K.pair_rule_succ
#print axioms Erdos64.Planar.Top.R10F.Arr17K.inU7_false
#print axioms Erdos64.Planar.Top.R10F.Arr17K.pair_ok_succ
