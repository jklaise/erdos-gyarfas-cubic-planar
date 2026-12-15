/-
Erdős Problem 64 for cubic planar graphs: builder soundness of the local models, part 4 (agent R3P, 2026-12-10):
generic face geometry for the model builder.
-/
module

public import Erdos64.Planar.L9.LmArcL
public import Erdos64.Planar.L9.LmBuild1

/-!
# Builder soundness, part 4: face geometry

* Periodicity of the darts of a face (`fdart_add_mul`, `fdart_mod`, `fdart_eq_of_mod`).
* The face across the f-edge `p`, read from the reversed f-dart: position 0 is `v (p + 1)`, position 1 is `v p`,
  position 2 is the spoke end at `p`, the last position is the spoke end at `p + 1` (`gap_fvert0`, `gap_fvert1`,
  `gap_fvert2`, `gap_fvert_last`).
* `fdart_sub_of`: a dart `k` steps before `e` is the dart `|e| - k` of the face of `e`.
* `face_of_edge`: a face with the edge of `d` is the face of `d` or of `d.symm`.
* `faces_at_fvert`: a face through `v p` is `f`, `nbr p` or `nbr (p - 1)`.
* `tri_nbr`: a 3-face across the f-edge `q` is adjacent only to `f`, itself, `nbr (q + 1)` and `nbr (q - 1)`.
* Cluster faces with vertex numbers (`cdart`, `facesN`, `cdart_fvert`, `cdart_len`) and the row face of a path edge
  (`rowOK`, `row_face`).
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Periodicity -/

theorem fdart_add_mul (H : HK.HKData G) (D : G.Dart) (i t : ℕ) :
    H.ρ.fdart D (i + H.ρ.faceLen (H.ρ.face D) * t) = H.ρ.fdart D i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show i + H.ρ.faceLen (H.ρ.face D) * (t + 1) = (i + H.ρ.faceLen (H.ρ.face D) * t) +
      H.ρ.faceLen (H.ρ.face D) by ring, H.ρ.fdart_add_faceLen, ih]

theorem fdart_mod (H : HK.HKData G) (D : G.Dart) (j : ℕ) :
    H.ρ.fdart D j = H.ρ.fdart D (j % H.ρ.faceLen (H.ρ.face D)) := by
  conv_lhs => rw [← Nat.mod_add_div j (H.ρ.faceLen (H.ρ.face D))]
  exact fdart_add_mul H D _ _

theorem fdart_eq_of_mod (H : HK.HKData G) (D : G.Dart) {i j : ℕ}
    (h : i % H.ρ.faceLen (H.ρ.face D) = j % H.ρ.faceLen (H.ρ.face D)) : H.ρ.fdart D i = H.ρ.fdart D j := by
  rw [fdart_mod H D i, fdart_mod H D j, h]

/-! ### The face across an f-edge, read from the reversed f-dart -/

theorem gap_fvert0 (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fvert (H.ρ.fdart D p).symm 0 = H.ρ.fvert D (p + 1) :=
  H.ρ.snd_fdart D p

theorem gap_fdart1 (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fdart (H.ρ.fdart D p).symm 1 = H.ρ.spoke D p := by
  show H.ρ.facePerm (H.ρ.fdart D p).symm = H.ρ.rot (H.ρ.fdart D p)
  rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]

theorem gap_fvert1 (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fvert (H.ρ.fdart D p).symm 1 = H.ρ.fvert D p := by
  show (H.ρ.fdart (H.ρ.fdart D p).symm 1).fst = _
  rw [gap_fdart1]
  exact H.ρ.fst_spoke D p

theorem gap_fvert2 (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fvert (H.ρ.fdart D p).symm 2 = (H.ρ.spoke D p).snd := by
  show H.ρ.fvert (H.ρ.fdart D p).symm (1 + 1) = _
  rw [← H.ρ.snd_fdart, gap_fdart1]

/-- Two turns at the vertex `p + 1` take the spoke there to the reversed f-dart `p` (cubic). -/
theorem rot_spoke_succ (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.rot (H.ρ.spoke D (p + 1)) = (H.ρ.fdart D p).symm := by
  rw [RotationSystem.spoke, H.ρ.fdart_succ, H.ρ.facePerm_apply, H.ρ.rot_rot_rot H.cubic]

theorem facePerm_spoke_symm (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.facePerm (H.ρ.spoke D (p + 1)).symm = (H.ρ.fdart D p).symm := by
  rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, rot_spoke_succ]

/-- A dart `k` steps before `e` (`k` at most the length) is the dart `|e| - k` of the face of `e`. -/
theorem fdart_sub_of (H : HK.HKData G) {d e : G.Dart} {k : ℕ} (h : H.ρ.fdart d k = e)
    (hk : k ≤ H.ρ.faceLen (H.ρ.face e)) : H.ρ.fdart e (H.ρ.faceLen (H.ρ.face e) - k) = d := by
  have hf : H.ρ.face e = H.ρ.face d := by rw [← h, H.ρ.face_fdart]
  rw [hf] at hk ⊢
  rw [← h, HK.S3.fdart_fdart H d k, Nat.sub_add_cancel hk, H.ρ.fdart_faceLen]

theorem gap_fdart_last (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fdart (H.ρ.fdart D p).symm (H.ρ.faceLen (H.ρ.nbr D p) - 1) = (H.ρ.spoke D (p + 1)).symm := by
  have h1 : H.ρ.fdart (H.ρ.spoke D (p + 1)).symm 1 = (H.ρ.fdart D p).symm := facePerm_spoke_symm H D p
  have hk : 1 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.fdart D p).symm) := H.ρ.faceLen_pos _
  exact fdart_sub_of H h1 hk

theorem gap_fvert_last (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fvert (H.ρ.fdart D p).symm (H.ρ.faceLen (H.ρ.nbr D p) - 1) = (H.ρ.spoke D (p + 1)).snd := by
  show (H.ρ.fdart (H.ρ.fdart D p).symm (H.ρ.faceLen (H.ρ.nbr D p) - 1)).fst = _
  exact congrArg (fun d : G.Dart => d.fst) (gap_fdart_last H D p)

/-- The f-edge `p` lies on the face across it. -/
theorem fedge_mem_nbr (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    s(H.ρ.fvert D p, H.ρ.fvert D (p + 1)) ∈ H.ρ.faceEdges (H.ρ.nbr D p) := by
  have h := (H.ρ.mem_faceEdges_iff_exists (H.ρ.fdart D p).symm _).2
    ⟨0, H.ρ.faceLen_pos _, rfl⟩
  have he : (H.ρ.fdart (H.ρ.fdart D p).symm 0).edge = s(H.ρ.fvert D p, H.ρ.fvert D (p + 1)) := by
    rw [H.ρ.fdart_zero, SimpleGraph.Dart.edge_symm, H.ρ.edge_fdart]
  rw [he] at h
  exact h

theorem fvert_mem_nbr (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fvert D p ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
  have h := H.ρ.fvert_mem_faceVerts_ex (H.ρ.fdart D p).symm 1
  rw [gap_fvert1] at h
  exact h

theorem fvert_succ_mem_nbr (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.fvert D (p + 1) ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
  have h := H.ρ.fvert_mem_faceVerts_ex (H.ρ.fdart D p).symm 0
  rw [gap_fvert0] at h
  exact h

/-! ### Faces of an edge, faces at an f-vertex, neighbours of a 3-face on f -/

/-- A face that carries the edge of `d` is the face of `d` or of `d.symm`. -/
theorem face_of_edge (H : HK.HKData G) (d : G.Dart) {Y : H.ρ.Face} (h : d.edge ∈ H.ρ.faceEdges Y) :
    Y = H.ρ.face d ∨ Y = H.ρ.face d.symm := by
  obtain ⟨d', hd', he⟩ := Finset.mem_image.1 h
  have hY : H.ρ.face d' = Y := H.ρ.mem_darts.1 hd'
  rcases (SimpleGraph.dart_edge_eq_iff d' d).1 he with h1 | h1
  · left
    rw [← hY, h1]
  · right
    rw [← hY, h1]

/-- A face through the f-vertex `p` is `f`, the face across the edge `p`, or the face across the edge `p - 1`. -/
theorem faces_at_fvert (H : HK.HKData G) (D : G.Dart) (p : ℕ) {X : H.ρ.Face}
    (h : H.ρ.fvert D p ∈ H.ρ.faceVerts X) :
    X = H.ρ.face D ∨ X = H.ρ.nbr D p ∨ X = H.ρ.nbr D (p + H.ρ.faceLen (H.ρ.face D) - 1) := by
  obtain ⟨d', hd', he⟩ := Finset.mem_image.1 h
  have hX : H.ρ.face d' = X := H.ρ.mem_darts.1 hd'
  rcases H.ρ.eq_or_eq_rot_or_eq_rot_rot H.cubic (H.ρ.fdart D p) d' he with h1 | h1 | h1
  · left
    rw [← hX, h1, H.ρ.face_fdart]
  · right; left
    rw [← hX, h1]
    exact H.ρ.face_spoke D p
  · right; right
    have hK := H.ρ.faceLen_pos D
    have hp : H.ρ.fdart D p = H.ρ.fdart D (p + H.ρ.faceLen (H.ρ.face D) - 1 + 1) := by
      rw [show p + H.ρ.faceLen (H.ρ.face D) - 1 + 1 = p + H.ρ.faceLen (H.ρ.face D) by omega,
        H.ρ.fdart_add_faceLen]
    rw [← hX, h1, hp, H.ρ.fdart_succ, H.ρ.facePerm_apply, H.ρ.rot_rot_rot H.cubic]
    rfl

/-- The spoke at `p` reversed lies on the face across the edge `p - 1`. -/
theorem face_spoke_symm_pred (H : HK.HKData G) (D : G.Dart) (p : ℕ) :
    H.ρ.face (H.ρ.spoke D p).symm = H.ρ.nbr D (p + H.ρ.faceLen (H.ρ.face D) - 1) := by
  have hK := H.ρ.faceLen_pos D
  have hp : H.ρ.spoke D p = H.ρ.spoke D (p + H.ρ.faceLen (H.ρ.face D) - 1 + 1) := by
    unfold RotationSystem.spoke
    rw [show p + H.ρ.faceLen (H.ρ.face D) - 1 + 1 = p + H.ρ.faceLen (H.ρ.face D) by omega,
      H.ρ.fdart_add_faceLen]
  rw [hp]
  exact H.ρ.face_spoke_succ_symm D H.cubic _

/-- **The neighbours of a 3-face on f.** -/
theorem tri_nbr (H : HK.HKData G) (D : G.Dart) (q : ℕ) (h3 : H.ρ.faceLen (H.ρ.nbr D q) = 3)
    {Y : H.ρ.Face} (hY : H.FaceAdj (H.ρ.nbr D q) Y) :
    Y = H.ρ.face D ∨ Y = H.ρ.nbr D q ∨ Y = H.ρ.nbr D (q + 1) ∨
      Y = H.ρ.nbr D (q + H.ρ.faceLen (H.ρ.face D) - 1) := by
  obtain ⟨e, heX, heY⟩ := hY
  obtain ⟨j, hj, hje⟩ := (H.ρ.mem_faceEdges_iff_exists (H.ρ.fdart D q).symm e).1 heX
  have hj3 : j < 3 := by
    have : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D q).symm) = 3 := h3
    omega
  rw [← hje] at heY
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rcases face_of_edge H _ heY with h | h
    · right; left
      rw [h, H.ρ.face_fdart]
      rfl
    · left
      rw [h, H.ρ.fdart_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]
  · rw [gap_fdart1] at heY
    rcases face_of_edge H _ heY with h | h
    · right; left
      rw [h, H.ρ.face_spoke]
    · right; right; right
      rw [h, face_spoke_symm_pred]
  · have hl : H.ρ.faceLen (H.ρ.nbr D q) - 1 = 2 := by omega
    have h2 := gap_fdart_last H D q
    rw [hl] at h2
    rw [h2] at heY
    rcases face_of_edge H _ heY with h | h
    · right; left
      rw [h, H.ρ.face_spoke_succ_symm D H.cubic q]
    · right; right; left
      rw [h, SimpleGraph.Dart.symm_symm, H.ρ.face_spoke]

/-! ### Cluster faces with vertex numbers -/

/-- The faces of a type with vertex numbers. -/
def facesN (T : ClusterType) : List (List ℕ) := T.faces.map (·.map Fin.val)

/-- The dart of the internal face `m` (`c.d₀` out of range). -/
noncomputable def cdart {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : ℕ) : G.Dart :=
  if h : m < c.T.faces.length then c.dart ⟨m, h⟩ else c.d₀

theorem facesN_length (T : ClusterType) : (facesN T).length = T.faces.length := by
  simp [facesN]

theorem facesN_getD {T : ClusterType} {m : ℕ} (hm : m < T.faces.length) :
    (facesN T).getD m [] = (T.faces.get ⟨m, hm⟩).map Fin.val := by
  simp [facesN, List.getD_eq_getElem?_getD, hm]

theorem cdart_len {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m : ℕ} (hm : m < c.T.faces.length) :
    H.ρ.faceLen (H.ρ.face (cdart c m)) = ((facesN c.T).getD m []).length := by
  rw [facesN_getD hm, List.length_map]
  unfold cdart
  rw [dif_pos hm]
  exact c.dart_len ⟨m, hm⟩

theorem cdart_fvert {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m k : ℕ} (hm : m < c.T.faces.length)
    (hk : k < ((facesN c.T).getD m []).length) :
    H.ρ.fvert (cdart c m) k = phiN c (((facesN c.T).getD m []).getD k 0) := by
  rw [facesN_getD hm] at hk ⊢
  have hk' : k < (c.T.faces.get ⟨m, hm⟩).length := by simpa using hk
  unfold cdart
  rw [dif_pos hm]
  have hv : H.ρ.fvert (c.dart ⟨m, hm⟩) k = c.φ ((c.T.faces.get ⟨m, hm⟩).get ⟨k, hk'⟩) :=
    c.dart_vert ⟨m, hm⟩ ⟨k, hk'⟩
  rw [hv, ← phiN_val]
  congr 1
  have hk'' : k < c.T.faces[m].length := by simpa using hk'
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'']

theorem cdart_face_ne {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m : ℕ} (hm : m < c.T.faces.length) :
    H.ρ.face (cdart c m) ≠ f := by
  unfold cdart
  rw [dif_pos hm]
  exact c.dart_face_ne ⟨m, hm⟩

theorem getD_mem_of_lt {l : List ℕ} {k : ℕ} (hk : k < l.length) : l.getD k 0 ∈ l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

/-- A vertex of the face `m` of the cluster is the image of a vertex of the type face. -/
theorem cdart_mem_verts {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m : ℕ} (hm : m < c.T.faces.length)
    {x : V} (hx : x ∈ H.ρ.faceVerts (H.ρ.face (cdart c m))) :
    ∃ v ∈ (facesN c.T).getD m [], x = phiN c v := by
  obtain ⟨k, hk, hkx⟩ := (H.ρ.mem_faceVerts_iff_exists (cdart c m) x).1 hx
  rw [cdart_len c hm] at hk
  refine ⟨((facesN c.T).getD m []).getD k 0, ?_, ?_⟩
  · exact getD_mem_of_lt hk
  · rw [← hkx, cdart_fvert c hm hk]

/-! ### Consecutive pairs in a type face; the row face -/

/-- Face `m` of `T` has `x` at position `i` and `y` at position `i + 1` (cyclically). -/
def pairAt (T : ClusterType) (m i x y : ℕ) : Bool :=
  match T.faces[m]? with
  | none => false
  | some F =>
    decide (i < F.length) && (F[i]?).map Fin.val == some x && (F[(i + 1) % F.length]?).map Fin.val == some y

def findPair (T : ClusterType) (m x y : ℕ) : Option ℕ :=
  (List.range ((T.faces[m]?).getD []).length).find? fun i => pairAt T m i x y

theorem findPair_spec {T : ClusterType} {m x y i : ℕ} (h : findPair T m x y = some i) :
    pairAt T m i x y = true := by
  unfold findPair at h
  have h2 := List.find?_some h
  exact h2

theorem pair_fvert {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {m i x y : ℕ}
    (h : pairAt c.T m i x y = true) :
    ∃ hm : m < c.T.faces.length,
      H.ρ.fvert (c.dart ⟨m, hm⟩) i = phiN c x ∧ H.ρ.fvert (c.dart ⟨m, hm⟩) (i + 1) = phiN c y := by
  unfold pairAt at h
  rcases hF : c.T.faces[m]? with _ | F
  · rw [hF] at h
    simp at h
  rw [hF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hi, hx⟩, hy⟩ := h
  obtain ⟨hm, hFm⟩ := List.getElem?_eq_some_iff.1 hF
  refine ⟨hm, ?_⟩
  have hget : c.T.faces.get ⟨m, hm⟩ = F := by simpa using hFm
  subst hget
  have hpos : 0 < (c.T.faces.get ⟨m, hm⟩).length := by omega
  have key : ∀ j z, ((c.T.faces.get ⟨m, hm⟩)[j % (c.T.faces.get ⟨m, hm⟩).length]?).map Fin.val = some z →
      H.ρ.fvert (c.dart ⟨m, hm⟩) j = phiN c z := by
    intro j z hz
    rw [fvert_dart_mod c ⟨m, hm⟩ j hpos]
    obtain ⟨v, hv, hvz⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨hj, hFj⟩ := List.getElem?_eq_some_iff.1 hv
    rw [← hvz, phiN_val]
    congr 1
  refine ⟨key i x ?_, key (i + 1) y hy⟩
  rw [Nat.mod_eq_of_lt hi]
  exact hx

/-- The row check: `|rows| + 1 = |P|`, and the row face of the path edge `k` has `P[k+1]` then `P[k]`. -/
def rowOK (T : ClusterType) : Bool :=
  decide (T.rows.length + 1 = T.path.length) && (List.range T.rows.length).all fun k =>
    decide (T.rows.getD k 0 < T.faces.length) &&
      (findPair T (T.rows.getD k 0) ((T.path.map Fin.val).getD (k + 1) 0) ((T.path.map Fin.val).getD k 0)).isSome

theorem phiN_path {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) {i : ℕ} (hi : i < c.T.path.length) :
    phiN c ((c.T.path.map Fin.val).getD i 0) = H.ρ.fvert c.d₀ i := by
  have e1 : (c.T.path.map Fin.val).getD i 0 = (c.T.path.get ⟨i, hi⟩).val := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [e1, phiN_val]
  exact c.path_eq ⟨i, hi⟩

/-- **The row face** of the path edge `k` is the face across the f-edge `k` of the cluster. -/
theorem row_face {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hok : rowOK c.T = true) {k : ℕ}
    (hk : k < c.T.rows.length) :
    c.T.rows.getD k 0 < c.T.faces.length ∧ H.ρ.face (cdart c (c.T.rows.getD k 0)) = H.ρ.nbr c.d₀ k := by
  unfold rowOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Option.isSome_iff_exists] at hok
  obtain ⟨hlen, hall⟩ := hok
  obtain ⟨hm, ⟨i, hi⟩⟩ := hall k hk
  refine ⟨hm, ?_⟩
  obtain ⟨hm', h1, h2⟩ := pair_fvert c (findPair_spec hi)
  rw [phiN_path c (i := k + 1) (by omega)] at h1
  rw [phiN_path c (i := k) (by omega)] at h2
  have hd : H.ρ.fdart (c.dart ⟨c.T.rows.getD k 0, hm'⟩) i = (H.ρ.fdart c.d₀ k).symm := by
    apply dart_eq_of
    · show H.ρ.fvert (c.dart ⟨c.T.rows.getD k 0, hm'⟩) i = (H.ρ.fdart c.d₀ k).snd
      rw [h1, H.ρ.snd_fdart]
    · show (H.ρ.fdart (c.dart ⟨c.T.rows.getD k 0, hm'⟩) i).snd = (H.ρ.fdart c.d₀ k).fst
      exact (H.ρ.snd_fdart _ i).trans h2
  unfold cdart
  rw [dif_pos hm', ← H.ρ.face_fdart (c.dart ⟨c.T.rows.getD k 0, hm'⟩) i, hd]
  rfl

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.fdart_mod
#print axioms Erdos64.Planar.L9.gap_fvert2
#print axioms Erdos64.Planar.L9.gap_fvert_last
#print axioms Erdos64.Planar.L9.fdart_sub_of
#print axioms Erdos64.Planar.L9.fedge_mem_nbr
#print axioms Erdos64.Planar.L9.faces_at_fvert
#print axioms Erdos64.Planar.L9.tri_nbr
#print axioms Erdos64.Planar.L9.cdart_fvert
#print axioms Erdos64.Planar.L9.cdart_mem_verts
#print axioms Erdos64.Planar.L9.row_face
