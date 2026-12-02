import PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete
import PCP.DFKRS.SubspaceVsPoint.Sampler

/-!
# Local readers for the DFKRS subspace-versus-point test

Defines the sampled and fixed-tuple readers and proves their local probability identities, including the transport from raw plane-point samples and the Err₂ bound. The cubic error assembly here uses the dimension-three reconstruction bounds.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Variables of the SP local reader `concreteSPTargetReader`: an ambient point of `F^d`
(base variable), or a sampled subspace together with a point of its chart `F^(m+3)` (active
variable). -/
abbrev SPConcreteVar (F : Type*) (d m : ℕ) :=
  (Fin d → F) ⊕ (SubSpRand F d × (Fin (m + 3) → F))

/-- Variables of the SP local reader over the `SPRand` sampler: an ambient point of `F^d`, or
a sampler string together with a point of its chart `F^(k+2)`. -/
abbrev SPRandConcreteVar (F : Type*) (d k : ℕ) :=
  (Fin d → F) ⊕ (SPRand F d k × (Fin (k + 2) → F))

noncomputable section

local instance spConcreteVarDecidableEq {d m : ℕ} :
    DecidableEq (SPConcreteVar F d m) :=
  Classical.decEq _

local instance spRandConcreteVarDecidableEq {d k : ℕ} :
    DecidableEq (SPRandConcreteVar F d k) :=
  Classical.decEq _

local instance planeDecidableEq {d : ℕ} : DecidableEq (Plane F d) :=
  Classical.decEq _

/-- The chart point `Fin.append s t ∈ F^(m+3)` of a parameter pair `(s, t)`. -/
def spActiveParam {m : ℕ} (p : SubSpParam F m) : Fin (m + 3) → F :=
  Fin.append p.1 p.2

/-- The three active chart points of a `SubSpThree` sample. -/
def subSpThreeParam {d m : ℕ} (ω : SubSpThree F d m) :
    Fin 3 → Fin (m + 3) → F
  | 0 => spActiveParam ω.2.1
  | 1 => spActiveParam ω.2.2.1
  | 2 => spActiveParam ω.2.2.2

/-- The affine substitution from raw coordinates on the sampled plane `spPlane C ω` to
the active coordinates of the sampled subspace `ω.1`. It sends `(0,0)` to the first
sampled point's active parameter and the two raw coordinate axes to the differences from
the first sampled parameter to the second and third sampled parameters. -/
def spPlaneSampleParamPolyMap {d m : ℕ} (ω : SubSpThree F d m) :
    Fin (m + 3) → MvPolynomial (Fin 2) F :=
  fun i => MvPolynomial.C (subSpThreeParam ω 0 i) +
    MvPolynomial.linearComb
      (fun
        | 0 => subSpThreeParam ω 1 i - subSpThreeParam ω 0 i
        | 1 => subSpThreeParam ω 2 i - subSpThreeParam ω 0 i)

omit [Fintype F] [DecidableEq F] in
/-- Each coordinate of the sampled-plane substitution is affine-linear. -/
theorem spPlaneSampleParamPolyMap_totalDegree_le {d m : ℕ} (ω : SubSpThree F d m)
    (i : Fin (m + 3)) :
    (spPlaneSampleParamPolyMap (F := F) ω i).totalDegree ≤ 1 := by
  unfold spPlaneSampleParamPolyMap
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  apply max_le
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · exact MvPolynomial.linearComb_totalDegree_le _

omit [Fintype F] [DecidableEq F] in
/-- Evaluating the sampled-plane substitution gives the affine combination of the three
sampled active parameters. -/
theorem spPlaneSampleParamPolyMap_eval {d m : ℕ} (ω : SubSpThree F d m)
    (u : Fin 2 → F) :
    (fun i : Fin (m + 3) =>
      MvPolynomial.eval u (spPlaneSampleParamPolyMap (F := F) ω i)) =
        fun i : Fin (m + 3) =>
          subSpThreeParam ω 0 i +
            u 0 * (subSpThreeParam ω 1 i - subSpThreeParam ω 0 i) +
              u 1 * (subSpThreeParam ω 2 i - subSpThreeParam ω 0 i) := by
  funext i
  unfold spPlaneSampleParamPolyMap
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.linearComb_eval]
  rw [Fin.sum_univ_two]
  simp
  ring

/-- The active parameter obtained from the sampled-plane chart at raw coordinate `u`. -/
def spPlaneSampleParamAt {d m : ℕ} (ω : SubSpThree F d m) (u : Fin 2 → F) :
    Fin (m + 3) → F :=
  fun i => MvPolynomial.eval u (spPlaneSampleParamPolyMap (F := F) ω i)

omit [Fintype F] [DecidableEq F] in
/-- The first coordinate unit vector in raw plane coordinates. -/
def planeCoordUnit0 : Fin 2 → F :=
  fun i => if i = 0 then 1 else 0

omit [Fintype F] [DecidableEq F] in
/-- The second coordinate unit vector in raw plane coordinates. -/
def planeCoordUnit1 : Fin 2 → F :=
  fun i => if i = 1 then 1 else 0

omit [Fintype F] [DecidableEq F] in
/-- The sampled-plane chart sends the raw origin to the active parameter of the SP test
point. -/
theorem spPlaneSampleParamAt_zero {d m : ℕ} (ω : SubSpThree F d m) :
    spPlaneSampleParamAt (F := F) ω (fun _ : Fin 2 => 0) = subSpThreeParam ω 0 := by
  unfold spPlaneSampleParamAt
  rw [spPlaneSampleParamPolyMap_eval]
  funext i
  simp

omit [Fintype F] [DecidableEq F] in
/-- The sampled-plane chart sends the first raw coordinate unit vector to the second sampled
active parameter. -/
theorem spPlaneSampleParamAt_unit0 {d m : ℕ} (ω : SubSpThree F d m) :
    spPlaneSampleParamAt (F := F) ω (planeCoordUnit0 (F := F)) =
      subSpThreeParam ω 1 := by
  unfold spPlaneSampleParamAt
  rw [spPlaneSampleParamPolyMap_eval]
  funext i
  simp [planeCoordUnit0]

omit [Fintype F] [DecidableEq F] in
/-- The sampled-plane chart sends the second raw coordinate unit vector to the third sampled
active parameter. -/
theorem spPlaneSampleParamAt_unit1 {d m : ℕ} (ω : SubSpThree F d m) :
    spPlaneSampleParamAt (F := F) ω (planeCoordUnit1 (F := F)) =
      subSpThreeParam ω 2 := by
  unfold spPlaneSampleParamAt
  rw [spPlaneSampleParamPolyMap_eval]
  funext i
  simp [planeCoordUnit1]

omit [Fintype F] [DecidableEq F] in
/-- Finite sums commute with the two-parameter affine combination used to restrict a
sampled subspace chart to a sampled plane. -/
theorem affineWeightedSum_three {ι : Type*} [Fintype ι]
    (p0 p1 p2 w : ι → F) (u0 u1 : F) :
    (∑ i : ι,
        (p0 i + u0 * (p1 i - p0 i) + u1 * (p2 i - p0 i)) * w i) =
      (∑ i : ι, p0 i * w i) +
        u0 * ((∑ i : ι, p1 i * w i) - (∑ i : ι, p0 i * w i)) +
          u1 * ((∑ i : ι, p2 i * w i) - (∑ i : ι, p0 i * w i)) := by
  calc
    (∑ i : ι,
        (p0 i + u0 * (p1 i - p0 i) + u1 * (p2 i - p0 i)) * w i)
        = ∑ i : ι,
            (p0 i * w i + u0 * (p1 i * w i - p0 i * w i) +
              u1 * (p2 i * w i - p0 i * w i)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (∑ i : ι, p0 i * w i) +
          u0 * ((∑ i : ι, p1 i * w i) - (∑ i : ι, p0 i * w i)) +
            u1 * ((∑ i : ι, p2 i * w i) - (∑ i : ι, p0 i * w i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

omit [Fintype F] [DecidableEq F] in
/-- The SP chart map `subSpPoint C R` is affine in the combined `(s, t)` parameter. -/
theorem subSpPoint_affine_comb_params {d m : ℕ}
    (C : CommonFlat F d m) (R : SubSpRand F d)
    (p0 p1 p2 : SubSpParam F m) (u : Fin 2 → F) :
    subSpPoint C R
        (fun i : Fin m => p0.1 i + u 0 * (p1.1 i - p0.1 i) +
          u 1 * (p2.1 i - p0.1 i))
        (fun j : Fin 3 => p0.2 j + u 0 * (p1.2 j - p0.2 j) +
          u 1 * (p2.2 j - p0.2 j)) =
      fun a : Fin d =>
        subSpPoint C R p0.1 p0.2 a +
          u 0 * (subSpPoint C R p1.1 p1.2 a - subSpPoint C R p0.1 p0.2 a) +
            u 1 * (subSpPoint C R p2.1 p2.2 a - subSpPoint C R p0.1 p0.2 a) := by
  funext a
  unfold subSpPoint
  rw [affineWeightedSum_three, affineWeightedSum_three]
  ring

omit [Fintype F] [DecidableEq F] in
/-- The sampled-plane chart represents the raw plane selected by the same `SubSpThree`
sample. This coordinate identity underlies the random plane assignment `g^P := g^U|_P` in the
proof of Claim 4.16. -/
theorem subSpPointAtParam_spPlaneSampleParamAt {d m : ℕ}
    (C : CommonFlat F d m) (ω : SubSpThree F d m) (u : Fin 2 → F) :
    subSpPointAtParam C ω.1 (spPlaneSampleParamAt (F := F) ω u) =
      (spPlane C ω).embed (u 0) (u 1) := by
  funext a
  unfold subSpPointAtParam
  let q : Fin (m + 3) → F := spPlaneSampleParamAt (F := F) ω u
  let p : SubSpParam F m := (Fin.appendEquiv m 3).symm q
  have hp : Fin.append p.1 p.2 = q := by
    change (Fin.appendEquiv m 3) p = q
    exact (Fin.appendEquiv m 3).apply_symm_apply q
  have hp_left : ∀ i : Fin m, p.1 i = q (Fin.castAdd 3 i) := by
    intro i
    have h := congrFun hp (Fin.castAdd 3 i)
    simpa [Fin.append_left] using h
  have hp_right : ∀ j : Fin 3, p.2 j = q (Fin.natAdd m j) := by
    intro j
    have h := congrFun hp (Fin.natAdd m j)
    simpa [Fin.append_right] using h
  have hp_left_fun : p.1 = fun i : Fin m => q (Fin.castAdd 3 i) := funext hp_left
  have hp_right_fun : p.2 = fun j : Fin 3 => q (Fin.natAdd m j) := funext hp_right
  change subSpPoint C ω.1 p.1 p.2 a = (spPlane C ω).embed (u 0) (u 1) a
  rw [hp_left_fun, hp_right_fun]
  unfold q spPlaneSampleParamAt
  let p0 : SubSpParam F m := ω.2.1
  let p1 : SubSpParam F m := ω.2.2.1
  let p2 : SubSpParam F m := ω.2.2.2
  have htail :
      (fun i : Fin m =>
          MvPolynomial.eval u (spPlaneSampleParamPolyMap (F := F) ω (Fin.castAdd 3 i))) =
        fun i : Fin m => p0.1 i + u 0 * (p1.1 i - p0.1 i) +
          u 1 * (p2.1 i - p0.1 i) := by
    funext i
    simp [spPlaneSampleParamPolyMap, MvPolynomial.linearComb_eval, Fin.sum_univ_two,
      subSpThreeParam, spActiveParam, p0, p1, p2]
    ring
  have hextra :
      (fun j : Fin 3 =>
          MvPolynomial.eval u (spPlaneSampleParamPolyMap (F := F) ω (Fin.natAdd m j))) =
        fun j : Fin 3 => p0.2 j + u 0 * (p1.2 j - p0.2 j) +
          u 1 * (p2.2 j - p0.2 j) := by
    funext j
    simp [spPlaneSampleParamPolyMap, MvPolynomial.linearComb_eval, Fin.sum_univ_two,
      subSpThreeParam, spActiveParam, p0, p1, p2]
    ring
  rw [htail, hextra]
  rw [congrFun (subSpPoint_affine_comb_params C ω.1 p0 p1 p2 u) a]
  simp [spPlane, planeOfThree, Plane.embed, subSpThreePt, p0, p1, p2]

omit [Fintype F] [DecidableEq F] in
/-- The containing-subspace chart selected by a `SubSpThree` sample. For the sampled plane
`P = spPlane C ω` the containing subspace is the sampled `ω.1`, and raw plane coordinates are
mapped to active coordinates through the affine span of the three sampled active parameters.
This is the chart through which `g^P := g^U|_P` is computed in the proof of Claim 4.16, before
the distribution of `(U, P)` is changed. -/
def spPlaneSampleSubspaceChart {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) : PlaneSubspaceChart C (spPlane C ω) where
  V := ω.1
  paramPolyMap := spPlaneSampleParamPolyMap (F := F) ω
  param_totalDegree_le := spPlaneSampleParamPolyMap_totalDegree_le (F := F) ω
  point_eval := by
    intro u
    exact subSpPointAtParam_spPlaneSampleParamAt C ω u

omit [Fintype F] [DecidableEq F] in
/-- The sampled-plane chart uses the sampled containing subspace. -/
@[simp]
theorem spPlaneSampleSubspaceChart_V {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) :
    (spPlaneSampleSubspaceChart (F := F) C ω).V = ω.1 := rfl

omit [Fintype F] [DecidableEq F] in
/-- The sampled-plane chart sends the raw origin to the sampled SP test parameter. -/
theorem spPlaneSampleSubspaceChart_baseParam {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) :
    (spPlaneSampleSubspaceChart (F := F) C ω).baseParam = subSpThreeParam ω 0 := by
  change spPlaneSampleParamAt (F := F) ω (fun _ : Fin 2 => 0) = subSpThreeParam ω 0
  exact spPlaneSampleParamAt_zero (F := F) ω

omit [Fintype F] [DecidableEq F] in
/-- The plane LDF obtained by restricting the sampled subspace chart LDF `G ω.1` to the
sampled raw plane: the per-sample restriction `g^U|_P` in the proof of Claim 4.16 of
[DFKRS]. -/
def spPlaneSamplePlaneLDF {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) (ω : SubSpThree F d m) : LDF F 2 r :=
  planeSubspaceChartRestrictLDF (spPlaneSampleSubspaceChart (F := F) C ω) (G ω.1)

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of the per-sample raw-plane restriction. -/
theorem spPlaneSamplePlaneLDF_eval {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) (ω : SubSpThree F d m)
    (u : Fin 2 → F) :
    (spPlaneSamplePlaneLDF (F := F) C G ω).eval u =
      (G ω.1).eval ((spPlaneSampleSubspaceChart (F := F) C ω).paramAt u) := by
  exact planeSubspaceChartRestrictLDF_eval
    (spPlaneSampleSubspaceChart (F := F) C ω) (G ω.1) u

omit [Fintype F] [DecidableEq F] in
/-- The per-sample raw-plane restriction reads the sampled SP test value at the raw
origin. -/
theorem spPlaneSamplePlaneLDF_eval_zero {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) (ω : SubSpThree F d m) :
    (spPlaneSamplePlaneLDF (F := F) C G ω).eval (fun _ : Fin 2 => 0) =
      (G ω.1).eval (subSpThreeParam ω 0) := by
  rw [spPlaneSamplePlaneLDF_eval]
  change (G ω.1).eval ((spPlaneSampleSubspaceChart (F := F) C ω).baseParam) =
    (G ω.1).eval (subSpThreeParam ω 0)
  rw [spPlaneSampleSubspaceChart_baseParam]

omit [Fintype F] [DecidableEq F] in
/-- Canonical `SubSpThree` representative of a raw plane: choose the canonical
containing subspace and the raw parameters `(0,0)`, `(1,0)`, `(0,1)`. -/
def spPlaneCanonicalSample {d m : ℕ} (C : CommonFlat F d m) (P : Plane F d) :
    SubSpThree F d m :=
  (subSpRandOfPlane C P,
    planeSubSpParam (m := m) 0 0,
    planeSubSpParam (m := m) 1 0,
    planeSubSpParam (m := m) 0 1)

omit [Fintype F] [DecidableEq F] in
/-- The canonical representative of `P` samples exactly `P`. -/
theorem spPlane_spPlaneCanonicalSample {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) :
    spPlane C (spPlaneCanonicalSample (F := F) C P) = P := by
  unfold spPlaneCanonicalSample spPlane
  change planeOfThree
      (subSpPoint C (subSpRandOfPlane C P) (planeSubSpParam (m := m) 0 0).1
        (planeSubSpParam (m := m) 0 0).2)
      (subSpPoint C (subSpRandOfPlane C P) (planeSubSpParam (m := m) 1 0).1
        (planeSubSpParam (m := m) 1 0).2)
      (subSpPoint C (subSpRandOfPlane C P) (planeSubSpParam (m := m) 0 1).1
        (planeSubSpParam (m := m) 0 1).2) = P
  rw [subSpPoint_subSpRandOfPlane_planeSubSpParam C P 0 0]
  rw [subSpPoint_subSpRandOfPlane_planeSubSpParam C P 1 0]
  rw [subSpPoint_subSpRandOfPlane_planeSubSpParam C P 0 1]
  ext x <;> simp [planeOfThree, Plane.embed]

omit [Fintype F] [DecidableEq F] in
/-- Split a combined active parameter vector back into the `(tail, extra)` SP
parameter pair. -/
def subSpParamOfActiveParam {m : ℕ} (u : Fin (m + 3) → F) : SubSpParam F m :=
  (Fin.appendEquiv m 3).symm u

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp]
theorem spActiveParam_subSpParamOfActiveParam {m : ℕ} (u : Fin (m + 3) → F) :
    spActiveParam (F := F) (subSpParamOfActiveParam (F := F) (m := m) u) = u := by
  change (Fin.appendEquiv m 3)
      ((Fin.appendEquiv m 3).symm u) = u
  exact (Fin.appendEquiv m 3).apply_symm_apply u

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpParamOfActiveParam_spActiveParam {m : ℕ} (p : SubSpParam F m) :
    subSpParamOfActiveParam (F := F) (spActiveParam (F := F) p) = p := by
  change (Fin.appendEquiv m 3).symm ((Fin.appendEquiv m 3) p) = p
  exact (Fin.appendEquiv m 3).symm_apply_apply p

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpPoint_subSpParamOfActiveParam {d m : ℕ}
    (C : CommonFlat F d m) (V : SubSpRand F d) (u : Fin (m + 3) → F) :
    subSpPoint C V
        (subSpParamOfActiveParam (F := F) (m := m) u).1
        (subSpParamOfActiveParam (F := F) (m := m) u).2 =
      subSpPointAtParam C V u := by
  rfl

omit [Fintype F] [DecidableEq F] in
/-- A linear map on two raw plane coordinates is determined by its values on
the two coordinate unit vectors. -/
theorem fin2_linearEquiv_apply_eq
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (u : Fin 2 → F) :
    φ u = fun i =>
      u 0 * (φ (planeCoordUnit0 (F := F))) i +
        u 1 * (φ (planeCoordUnit1 (F := F))) i := by
  let e0 : Fin 2 → F := planeCoordUnit0 (F := F)
  let e1 : Fin 2 → F := planeCoordUnit1 (F := F)
  have hu : u = u 0 • e0 + u 1 • e1 := by
    funext i
    fin_cases i <;> simp [e0, e1, planeCoordUnit0, planeCoordUnit1]
  calc
    φ u = φ (u 0 • e0 + u 1 • e1) := congrArg φ hu
    _ = u 0 • φ e0 + u 1 • φ e1 := by simp
    _ = (fun i =>
          u 0 * (φ (planeCoordUnit0 (F := F))) i +
            u 1 * (φ (planeCoordUnit1 (F := F))) i) := by
        funext i
        simp [e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

omit [Fintype F] [DecidableEq F] in
/-- The linear map on raw two-coordinates with prescribed images of the two
coordinate unit vectors. -/
def rawCoordLinearMapOfColumns (c0 c1 : Fin 2 → F) :
    (Fin 2 → F) →ₗ[F] (Fin 2 → F) where
  toFun u := fun i => u 0 * c0 i + u 1 * c1 i
  map_add' := by
    intro u v
    funext i
    simp
    ring
  map_smul' := by
    intro a u
    funext i
    simp
    ring

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem rawCoordLinearMapOfColumns_apply (c0 c1 u : Fin 2 → F) :
    rawCoordLinearMapOfColumns (F := F) c0 c1 u =
      fun i => u 0 * c0 i + u 1 * c1 i :=
  rfl

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem rawCoordLinearMapOfColumns_apply_unit0 (c0 c1 : Fin 2 → F) :
    rawCoordLinearMapOfColumns (F := F) c0 c1 (planeCoordUnit0 (F := F)) = c0 := by
  funext i
  simp [rawCoordLinearMapOfColumns, planeCoordUnit0]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem rawCoordLinearMapOfColumns_apply_unit1 (c0 c1 : Fin 2 → F) :
    rawCoordLinearMapOfColumns (F := F) c0 c1 (planeCoordUnit1 (F := F)) = c1 := by
  funext i
  simp [rawCoordLinearMapOfColumns, planeCoordUnit1]

omit [Fintype F] [DecidableEq F] in
/-- The linear equivalence given by `rawCoordLinearMapOfColumns c0 c1`, when that map is
injective. -/
noncomputable def rawCoordLinearEquivOfColumns (c0 c1 : Fin 2 → F)
    (hinj : Function.Injective (rawCoordLinearMapOfColumns (F := F) c0 c1)) :
    (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) :=
  LinearEquiv.ofBijective (rawCoordLinearMapOfColumns (F := F) c0 c1)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem rawCoordLinearEquivOfColumns_apply_unit0 (c0 c1 : Fin 2 → F)
    (hinj : Function.Injective (rawCoordLinearMapOfColumns (F := F) c0 c1)) :
    rawCoordLinearEquivOfColumns (F := F) c0 c1 hinj
        (planeCoordUnit0 (F := F)) = c0 := by
  funext i
  simp [rawCoordLinearEquivOfColumns, rawCoordLinearMapOfColumns, planeCoordUnit0]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem rawCoordLinearEquivOfColumns_apply_unit1 (c0 c1 : Fin 2 → F)
    (hinj : Function.Injective (rawCoordLinearMapOfColumns (F := F) c0 c1)) :
    rawCoordLinearEquivOfColumns (F := F) c0 c1 hinj
        (planeCoordUnit1 (F := F)) = c1 := by
  funext i
  simp [rawCoordLinearEquivOfColumns, rawCoordLinearMapOfColumns, planeCoordUnit1]

omit [Fintype F] [DecidableEq F] in
/-- Translation part of the inverse of the raw affine chart map
`u ↦ st + φ u`. -/
def rawCoordAffineInvShift
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) : Fin 2 → F :=
  fun i => -(φ.symm st) i

omit [Fintype F] [DecidableEq F] in
/-- Applying `u ↦ st + φ u` after its inverse raw-coordinate map gives `u`. -/
theorem rawCoordAffine_invLeft_coord
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    (fun i => st i +
      (φ (fun j => rawCoordAffineInvShift (F := F) φ st j + (φ.symm u) j)) i) = u := by
  have harg :
      (fun j => rawCoordAffineInvShift (F := F) φ st j + (φ.symm u) j) =
        -φ.symm st + φ.symm u := by
    funext j
    simp [rawCoordAffineInvShift]
  have hmap : φ (-φ.symm st + φ.symm u) = -st + u := by
    rw [map_add, map_neg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  funext i
  rw [harg, hmap]
  simp

omit [Fintype F] [DecidableEq F] in
/-- Applying the inverse raw-coordinate map after `u ↦ st + φ u` gives `u`. -/
theorem rawCoordAffine_invRight_coord
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    (fun i => rawCoordAffineInvShift (F := F) φ st i +
      (φ.symm (fun j => st j + (φ u) j)) i) = u := by
  have harg : (fun j => st j + (φ u) j) = st + φ u := by
    funext j
    rfl
  have hmap : φ.symm (st + φ u) = φ.symm st + u := by
    rw [map_add, LinearEquiv.symm_apply_apply]
  funext i
  rw [harg, hmap]
  simp [rawCoordAffineInvShift]

omit [Fintype F] [DecidableEq F] in
/-- Change the raw chart on a parameterized plane by an invertible affine map
`u ↦ st + φ u` on the two raw coordinates, keeping the same geometric plane. -/
def Plane.rawCoordAffineImage {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) : Plane F d :=
  { base := P.embed (st 0) (st 1)
    dir1 :=
      ((φ (planeCoordUnit0 (F := F))) 0) • P.dir1 +
        ((φ (planeCoordUnit0 (F := F))) 1) • P.dir2
    dir2 :=
      ((φ (planeCoordUnit1 (F := F))) 0) • P.dir1 +
        ((φ (planeCoordUnit1 (F := F))) 1) • P.dir2 }

omit [Fintype F] [DecidableEq F] in
/-- The raw chart `Plane.rawCoordAffineImage P φ st` evaluates at new
coordinate `u` as the old chart of `P` at `st + φ u`. -/
theorem Plane.rawCoordAffineImage_embed {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    (P.rawCoordAffineImage φ st).embed (u 0) (u 1) =
      P.embed (st 0 + (φ u) 0) (st 1 + (φ u) 1) := by
  have hφ := congrFun (fin2_linearEquiv_apply_eq (F := F) φ u)
  funext x
  simp [Plane.rawCoordAffineImage, Plane.embed, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hφ 0, hφ 1]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Re-centering an affine raw-coordinate image shifts its affine offset by the
image of the new raw base point. -/
theorem Plane.rawCoordAffineImage_recenter {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    (P.rawCoordAffineImage φ st).recenter u =
      P.rawCoordAffineImage φ (fun i => st i + (φ u) i) := by
  ext j
  · rw [Plane.recenter_base, Plane.rawCoordAffineImage_embed]
    rfl
  · simp [Plane.rawCoordAffineImage]
  · simp [Plane.rawCoordAffineImage]

omit [Fintype F] [DecidableEq F] in
/-- Re-centering is the identity-linear special case of an invertible affine
raw-coordinate chart change. -/
theorem Plane.rawCoordAffineImage_refl {d : ℕ} (P : Plane F d)
    (st : Fin 2 → F) :
    P.rawCoordAffineImage (LinearEquiv.refl F (Fin 2 → F)) st =
      P.recenter st := by
  ext j
  · rfl
  · simp [Plane.rawCoordAffineImage, planeCoordUnit0]
  · simp [Plane.rawCoordAffineImage, planeCoordUnit1]

omit [DecidableEq F] in
/-- Re-centering at a uniformly sampled raw coordinate preserves uniform
real-valued averages over raw plane presentations. -/
theorem planeRecenter_avg_eq {d : ℕ} (f : Plane F d → ℝ) :
    Probability.avg (fun sample : Plane F d × (Fin 2 → F) =>
      f (sample.1.recenter sample.2)) =
        Probability.avg f := by
  classical
  calc
    Probability.avg (fun sample : Plane F d × (Fin 2 → F) =>
        f (sample.1.recenter sample.2))
        = Probability.avg (fun sample : Plane F d × (Fin 2 → F) => f sample.1) := by
            unfold Probability.avg
            congr 1
            exact Fintype.sum_equiv
              (planeRecenterSampleEquiv (F := F) d)
              (fun sample : Plane F d × (Fin 2 → F) =>
                f (sample.1.recenter sample.2))
              (fun sample : Plane F d × (Fin 2 → F) => f sample.1)
              (fun _ => rfl)
    _ = Probability.avg f := by
            have : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
            unfold Probability.avg
            rw [Fintype.card_prod]
            rw [Fintype.sum_prod_type]
            simp [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := by
              exact_mod_cast (Fintype.card_ne_zero :
                Fintype.card (Fin 2 → F) ≠ 0)
            field_simp [hcard]
            rw [Finset.mul_sum]

omit [Fintype F] [DecidableEq F] in
/-- Two raw parameterized planes are equal if their raw chart maps agree at
every raw coordinate. -/
theorem Plane.ext_of_embed_eq {d : ℕ} {P Q : Plane F d}
    (h : ∀ u : Fin 2 → F, Q.embed (u 0) (u 1) = P.embed (u 0) (u 1)) :
    Q = P := by
  ext x
  · have h0 := congrFun (h (fun _ : Fin 2 => 0)) x
    simpa [Plane.embed] using h0
  · have h0 := congrFun (h (fun _ : Fin 2 => 0)) x
    have h1 := congrFun (h (planeCoordUnit0 (F := F))) x
    simp [Plane.embed, planeCoordUnit0] at h0 h1
    rw [h0] at h1
    simpa using h1
  · have h0 := congrFun (h (fun _ : Fin 2 => 0)) x
    have h2 := congrFun (h (planeCoordUnit1 (F := F))) x
    simp [Plane.embed, planeCoordUnit1] at h0 h2
    rw [h0] at h2
    simpa using h2

omit [Fintype F] [DecidableEq F] in
/-- A raw affine rechart is determined by its base point and the two coordinate unit
points: if `P.rawCoordAffineImage φ st` and `Q` agree at `(0,0)`, `(1,0)` and `(0,1)`, they are
equal. It is used to show that every independent raw chart is an affine reparametrization of
the canonical chart of its `RS97PlaneSet`
(`Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_eq`). -/
theorem Plane.rawCoordAffineImage_eq_of_embed_units {d : ℕ} (P Q : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F)
    (hbase : P.embed (st 0) (st 1) = Q.embed 0 0)
    (hunit0 :
      P.embed (st 0 + (φ (planeCoordUnit0 (F := F))) 0)
          (st 1 + (φ (planeCoordUnit0 (F := F))) 1) =
        Q.embed 1 0)
    (hunit1 :
      P.embed (st 0 + (φ (planeCoordUnit1 (F := F))) 0)
          (st 1 + (φ (planeCoordUnit1 (F := F))) 1) =
        Q.embed 0 1) :
    P.rawCoordAffineImage φ st = Q := by
  apply Plane.ext_of_embed_eq
  intro u
  rw [Plane.rawCoordAffineImage_embed]
  funext x
  have hbase_x := congrFun hbase x
  have hunit0_x := congrFun hunit0 x
  have hunit1_x := congrFun hunit1 x
  have hφ := congrFun (fin2_linearEquiv_apply_eq (F := F) φ u)
  have hφ0 := hφ 0
  have hφ1 := hφ 1
  simp [Plane.embed] at hbase_x hunit0_x hunit1_x hφ0 hφ1 ⊢
  have hdir0 :
      (φ (planeCoordUnit0 (F := F)) 0) * P.dir1 x +
          (φ (planeCoordUnit0 (F := F)) 1) * P.dir2 x =
        Q.dir1 x := by
    linear_combination hunit0_x - hbase_x
  have hdir1 :
      (φ (planeCoordUnit1 (F := F)) 0) * P.dir1 x +
          (φ (planeCoordUnit1 (F := F)) 1) * P.dir2 x =
        Q.dir2 x := by
    linear_combination hunit1_x - hbase_x
  linear_combination hbase_x + u 0 * hdir0 + u 1 * hdir1 +
    P.dir1 x * hφ0 + P.dir2 x * hφ1

omit [Fintype F] [DecidableEq F] in
/-- If the affine chart of `P` sends a base point and two coordinate-column
offsets to the base and coordinate unit points of `Q`, then it sends every
linear combination of those columns to the matching raw coordinate of `Q`. -/
theorem Plane.embed_eq_of_rawCoordLinearMap_columns {d : ℕ} (P Q : Plane F d)
    (st c0 c1 u : Fin 2 → F)
    (hbase : P.embed (st 0) (st 1) = Q.embed 0 0)
    (hunit0 : P.embed (st 0 + c0 0) (st 1 + c0 1) = Q.embed 1 0)
    (hunit1 : P.embed (st 0 + c1 0) (st 1 + c1 1) = Q.embed 0 1) :
    P.embed (st 0 + (rawCoordLinearMapOfColumns (F := F) c0 c1 u) 0)
        (st 1 + (rawCoordLinearMapOfColumns (F := F) c0 c1 u) 1) =
      Q.embed (u 0) (u 1) := by
  funext x
  have hbase_x := congrFun hbase x
  have hunit0_x := congrFun hunit0 x
  have hunit1_x := congrFun hunit1 x
  simp [Plane.embed, rawCoordLinearMapOfColumns] at hbase_x hunit0_x hunit1_x ⊢
  have hdir0 : c0 0 * P.dir1 x + c0 1 * P.dir2 x = Q.dir1 x := by
    linear_combination hunit0_x - hbase_x
  have hdir1 : c1 0 * P.dir1 x + c1 1 * P.dir2 x = Q.dir2 x := by
    linear_combination hunit1_x - hbase_x
  linear_combination hbase_x + u 0 * hdir0 + u 1 * hdir1

omit [Fintype F] [DecidableEq F] in
/-- Applying the inverse raw affine chart change to `P.rawCoordAffineImage φ st`
recovers `P`. -/
theorem Plane.rawCoordAffineImage_symm_apply {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    (P.rawCoordAffineImage φ st).rawCoordAffineImage φ.symm
        (rawCoordAffineInvShift (F := F) φ st) = P := by
  apply Plane.ext_of_embed_eq
  intro u
  rw [Plane.rawCoordAffineImage_embed]
  change (P.rawCoordAffineImage φ st).embed
      ((fun i => rawCoordAffineInvShift (F := F) φ st i + (φ.symm u) i) 0)
      ((fun i => rawCoordAffineInvShift (F := F) φ st i + (φ.symm u) i) 1) =
    P.embed (u 0) (u 1)
  rw [Plane.rawCoordAffineImage_embed P φ st
    (fun i => rawCoordAffineInvShift (F := F) φ st i + (φ.symm u) i)]
  have hcoord := rawCoordAffine_invLeft_coord (F := F) φ st u
  change P.embed
      ((fun i => st i +
        (φ (fun j => rawCoordAffineInvShift (F := F) φ st j + (φ.symm u) j)) i) 0)
      ((fun i => st i +
        (φ (fun j => rawCoordAffineInvShift (F := F) φ st j + (φ.symm u) j)) i) 1) =
    P.embed (u 0) (u 1)
  rw [hcoord]

omit [Fintype F] [DecidableEq F] in
/-- Applying `P.rawCoordAffineImage φ st` after the inverse raw affine chart
change recovers `P`. -/
theorem Plane.rawCoordAffineImage_apply_symm {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    Plane.rawCoordAffineImage
        (P.rawCoordAffineImage φ.symm (rawCoordAffineInvShift (F := F) φ st))
        φ st = P := by
  apply Plane.ext_of_embed_eq
  intro u
  rw [Plane.rawCoordAffineImage_embed]
  change (P.rawCoordAffineImage φ.symm (rawCoordAffineInvShift (F := F) φ st)).embed
      ((fun i => st i + (φ u) i) 0)
      ((fun i => st i + (φ u) i) 1) =
    P.embed (u 0) (u 1)
  rw [Plane.rawCoordAffineImage_embed P φ.symm
    (rawCoordAffineInvShift (F := F) φ st) (fun i => st i + (φ u) i)]
  have hcoord := rawCoordAffine_invRight_coord (F := F) φ st u
  change P.embed
      ((fun i => rawCoordAffineInvShift (F := F) φ st i +
        (φ.symm (fun j => st j + (φ u) j)) i) 0)
      ((fun i => rawCoordAffineInvShift (F := F) φ st i +
        (φ.symm (fun j => st j + (φ u) j)) i) 1) =
    P.embed (u 0) (u 1)
  rw [hcoord]

omit [Fintype F] [DecidableEq F] in
/-- Invertible affine changes of the raw two-coordinate chart preserve
nondegeneracy of the represented affine plane. -/
theorem Plane.rawCoordAffineImage_indep {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F)
    (hP : P.indep) :
    (P.rawCoordAffineImage φ st).indep := by
  rw [Plane.indep] at hP ⊢
  intro a b hcomb
  let e0 : Fin 2 → F := planeCoordUnit0 (F := F)
  let e1 : Fin 2 → F := planeCoordUnit1 (F := F)
  let c0 : F := a * (φ e0) 0 + b * (φ e1) 0
  let c1 : F := a * (φ e0) 1 + b * (φ e1) 1
  have hzero : ∀ i, c0 * P.dir1 i + c1 * P.dir2 i = 0 := by
    intro i
    have hi := hcomb i
    simp [Plane.rawCoordAffineImage, planeEquivAffPlane, e0, e1, c0, c1,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  obtain ⟨hc0, hc1⟩ := hP c0 c1 hzero
  let v : Fin 2 → F := fun i => if i = 0 then a else b
  have hv_basis : v = a • e0 + b • e1 := by
    funext i
    fin_cases i <;> simp [v, e0, e1, planeCoordUnit0, planeCoordUnit1]
  have hφv : φ v = 0 := by
    rw [hv_basis, map_add, map_smul, map_smul]
    funext i
    fin_cases i <;> simp [e0, e1, hc0, hc1, c0, c1]
  have hv_zero : v = 0 := φ.injective (by simpa using hφv)
  constructor
  · have h := congrFun hv_zero 0
    simpa [v] using h
  · have h := congrFun hv_zero 1
    simpa [v] using h

omit [Fintype F] [DecidableEq F] in
/-- Raw affine chart changes preserve nondegeneracy in both directions. -/
theorem Plane.rawCoordAffineImage_indep_iff {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    (P.rawCoordAffineImage φ st).indep ↔ P.indep := by
  constructor
  · intro h
    have h' :
        ((P.rawCoordAffineImage φ st).rawCoordAffineImage φ.symm
          (rawCoordAffineInvShift (F := F) φ st)).indep :=
      Plane.rawCoordAffineImage_indep (P.rawCoordAffineImage φ st) φ.symm
        (rawCoordAffineInvShift (F := F) φ st) h
    simpa [Plane.rawCoordAffineImage_symm_apply] using h'
  · exact Plane.rawCoordAffineImage_indep P φ st

/-- Invertible affine changes of the raw two-coordinate chart preserve the
underlying affine point set. -/
theorem Plane.rawCoordAffineImage_affPlane_points_eq {d : ℕ} (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    (planeEquivAffPlane F d (P.rawCoordAffineImage φ st)).points =
      (planeEquivAffPlane F d P).points := by
  classical
  ext x
  rw [RazSafra.AffPlane.mem_points, RazSafra.AffPlane.mem_points]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun i => st i + (φ u) i, ?_⟩
    calc
      (planeEquivAffPlane F d P).pointAt (fun i => st i + (φ u) i)
          = (planeEquivAffPlane F d P).pointAt
              ![st 0 + (φ u) 0, st 1 + (φ u) 1] := by
            rw [← ite_eq_cons, fin2_eta (fun i => st i + (φ u) i)]
      _ = P.embed (st 0 + (φ u) 0) (st 1 + (φ u) 1) := by
            rw [← embed_eq_pointAt P (st 0 + (φ u) 0) (st 1 + (φ u) 1)]
      _ = (P.rawCoordAffineImage φ st).embed (u 0) (u 1) := by
            rw [Plane.rawCoordAffineImage_embed]
      _ = (planeEquivAffPlane F d (P.rawCoordAffineImage φ st)).pointAt
              ![u 0, u 1] := by
            rw [embed_eq_pointAt]
      _ = (planeEquivAffPlane F d (P.rawCoordAffineImage φ st)).pointAt u := by
            rw [← ite_eq_cons, fin2_eta u]
      _ = x := hu
  · rintro ⟨u, hu⟩
    let v : Fin 2 → F := fun i =>
      rawCoordAffineInvShift (F := F) φ st i + (φ.symm u) i
    refine ⟨v, ?_⟩
    calc
      (planeEquivAffPlane F d (P.rawCoordAffineImage φ st)).pointAt v
          = (planeEquivAffPlane F d (P.rawCoordAffineImage φ st)).pointAt
              ![v 0, v 1] := by
            rw [← ite_eq_cons, fin2_eta v]
      _ = (P.rawCoordAffineImage φ st).embed (v 0) (v 1) := by
            rw [← embed_eq_pointAt (P.rawCoordAffineImage φ st) (v 0) (v 1)]
      _ = P.embed (u 0) (u 1) := by
            rw [Plane.rawCoordAffineImage_embed P φ st v]
            have hcoord := rawCoordAffine_invLeft_coord (F := F) φ st u
            change P.embed
                ((fun i => st i + (φ v) i) 0)
                ((fun i => st i + (φ v) i) 1) =
              P.embed (u 0) (u 1)
            rw [hcoord]
      _ = (planeEquivAffPlane F d P).pointAt ![u 0, u 1] := by
            rw [embed_eq_pointAt]
      _ = (planeEquivAffPlane F d P).pointAt u := by
            rw [← ite_eq_cons, fin2_eta u]
      _ = x := hu

/-- The `RS97PlaneSet` of an independent raw chart is unchanged by invertible affine changes
of the raw two-coordinate chart. -/
theorem Plane.toRS97PlaneSetOfIndep_rawCoordAffineImage_eq {d : ℕ}
    (P : Plane F d) (hP : P.indep)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    (P.rawCoordAffineImage φ st).toRS97PlaneSetOfIndep
        (Plane.rawCoordAffineImage_indep P φ st hP) =
      P.toRS97PlaneSetOfIndep hP := by
  apply Subtype.ext
  exact Plane.rawCoordAffineImage_affPlane_points_eq P φ st

/-- The quotient map `rawIndepPlanePointToRS97AllDim` is invariant under invertible affine
changes of the raw two-coordinate chart, provided the point coordinate is transformed by the
same affine map. -/
theorem rawIndepPlanePointToRS97AllDim_rawCoordAffineImage {d : ℕ}
    (P : Plane F d) (hP : P.indep)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    rawIndepPlanePointToRS97AllDim
        (F := F)
        ⟨(P.rawCoordAffineImage φ st, u),
          Plane.rawCoordAffineImage_indep P φ st hP⟩ =
      rawIndepPlanePointToRS97AllDim
        (F := F) ⟨(P, fun i => st i + (φ u) i), hP⟩ := by
  classical
  apply Prod.ext
  · change
      (P.rawCoordAffineImage φ st).toRS97PlaneSetOfIndep
          (Plane.rawCoordAffineImage_indep P φ st hP) =
        P.toRS97PlaneSetOfIndep hP
    exact Plane.toRS97PlaneSetOfIndep_rawCoordAffineImage_eq P hP φ st
  · change
      RazSafra.RS97PlaneSet.coordOfPoint
          ((P.rawCoordAffineImage φ st).toRS97PlaneSetOfIndep
            (Plane.rawCoordAffineImage_indep P φ st hP))
          ((P.rawCoordAffineImage φ st).embed (u 0) (u 1))
          (Plane.embed_mem_toRS97PlaneSetOfIndep (P.rawCoordAffineImage φ st)
            (Plane.rawCoordAffineImage_indep P φ st hP) u) =
        RazSafra.RS97PlaneSet.coordOfPoint
          (P.toRS97PlaneSetOfIndep hP)
          (P.embed ((fun i => st i + (φ u) i) 0)
            ((fun i => st i + (φ u) i) 1))
          (Plane.embed_mem_toRS97PlaneSetOfIndep P hP
            (fun i => st i + (φ u) i))
    exact RazSafra.RS97PlaneSet.coordOfPoint_congr_point
      (Plane.toRS97PlaneSetOfIndep_rawCoordAffineImage_eq P hP φ st)
      (Plane.rawCoordAffineImage_embed P φ st u)
      (Plane.embed_mem_toRS97PlaneSetOfIndep (P.rawCoordAffineImage φ st)
        (Plane.rawCoordAffineImage_indep P φ st hP) u)
      (Plane.embed_mem_toRS97PlaneSetOfIndep P hP
        (fun i => st i + (φ u) i))

omit [Fintype F] [DecidableEq F] in
/-- Re-center a `SubSpThree` sample: keep the sampled subspace and take as the three active
parameters those corresponding to `st`, `st + e₁` and `st + e₂` in its raw plane chart. -/
def spPlaneRecenterSample {d m : ℕ} (ω : SubSpThree F d m) (st : Fin 2 → F) :
    SubSpThree F d m :=
  (ω.1,
    subSpParamOfActiveParam (F := F) (spPlaneSampleParamAt (F := F) ω st),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω (fun i => st i + planeCoordUnit0 (F := F) i)),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω (fun i => st i + planeCoordUnit1 (F := F) i)))

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeParam_spPlaneRecenterSample_zero {d m : ℕ}
    (ω : SubSpThree F d m) (st : Fin 2 → F) :
    subSpThreeParam (F := F) (spPlaneRecenterSample (F := F) ω st) 0 =
      spPlaneSampleParamAt (F := F) ω st := by
  simp [spPlaneRecenterSample, subSpThreeParam]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeParam_spPlaneRecenterSample_one {d m : ℕ}
    (ω : SubSpThree F d m) (st : Fin 2 → F) :
    subSpThreeParam (F := F) (spPlaneRecenterSample (F := F) ω st) 1 =
      spPlaneSampleParamAt (F := F) ω (fun i => st i + planeCoordUnit0 (F := F) i) := by
  simp [spPlaneRecenterSample, subSpThreeParam]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeParam_spPlaneRecenterSample_two {d m : ℕ}
    (ω : SubSpThree F d m) (st : Fin 2 → F) :
    subSpThreeParam (F := F) (spPlaneRecenterSample (F := F) ω st) 2 =
      spPlaneSampleParamAt (F := F) ω (fun i => st i + planeCoordUnit1 (F := F) i) := by
  simp [spPlaneRecenterSample, subSpThreeParam]

omit [Fintype F] [DecidableEq F] in
/-- Re-centering the three active parameters re-centers the raw sampled plane. -/
theorem spPlane_spPlaneRecenterSample {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) (st : Fin 2 → F) :
    spPlane C (spPlaneRecenterSample (F := F) ω st) =
      (spPlane C ω).recenter st := by
  let ω' : SubSpThree F d m := spPlaneRecenterSample (F := F) ω st
  have h0 : subSpThreePt C ω' 0 = (spPlane C ω).embed (st 0) (st 1) := by
    change subSpPoint C ω.1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω st)).1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω st)).2 =
      (spPlane C ω).embed (st 0) (st 1)
    rw [subSpPoint_subSpParamOfActiveParam,
      subSpPointAtParam_spPlaneSampleParamAt]
  have h1 : subSpThreePt C ω' 1 =
      (spPlane C ω).embed (st 0 + 1) (st 1) := by
    change subSpPoint C ω.1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + planeCoordUnit0 (F := F) i))).1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + planeCoordUnit0 (F := F) i))).2 =
      (spPlane C ω).embed (st 0 + 1) (st 1)
    rw [subSpPoint_subSpParamOfActiveParam,
      subSpPointAtParam_spPlaneSampleParamAt]
    congr
    simp [planeCoordUnit0]
  have h2 : subSpThreePt C ω' 2 =
      (spPlane C ω).embed (st 0) (st 1 + 1) := by
    change subSpPoint C ω.1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + planeCoordUnit1 (F := F) i))).1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + planeCoordUnit1 (F := F) i))).2 =
      (spPlane C ω).embed (st 0) (st 1 + 1)
    rw [subSpPoint_subSpParamOfActiveParam,
      subSpPointAtParam_spPlaneSampleParamAt]
    congr
    simp [planeCoordUnit1]
  ext x
  · exact congrFun h0 x
  · rw [show (spPlane C ω').dir1 x =
        subSpThreePt C ω' 1 x - subSpThreePt C ω' 0 x by rfl]
    rw [congrFun h1 x, congrFun h0 x]
    simp [Plane.recenter, Plane.embed]
    ring
  · rw [show (spPlane C ω').dir2 x =
        subSpThreePt C ω' 2 x - subSpThreePt C ω' 0 x by rfl]
    rw [congrFun h2 x, congrFun h0 x]
    simp [Plane.recenter, Plane.embed]
    ring

omit [Fintype F] [DecidableEq F] in
/-- For a re-centered sample, the raw chart parameter `u` corresponds to the raw chart
parameter `st + u` of the original sample. -/
theorem spPlaneSampleParamAt_spPlaneRecenterSample {d m : ℕ}
    (ω : SubSpThree F d m) (st u : Fin 2 → F) :
    spPlaneSampleParamAt (F := F) (spPlaneRecenterSample (F := F) ω st) u =
      spPlaneSampleParamAt (F := F) ω (fun i => st i + u i) := by
  funext i
  unfold spPlaneSampleParamAt
  have hleft :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F)
        (spPlaneRecenterSample (F := F) ω st) u) i
  have hright :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F) ω (fun i => st i + u i)) i
  rw [hleft, hright]
  have hst := congrFun (spPlaneSampleParamPolyMap_eval (F := F) ω st) i
  have hunit0 :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F) ω
        (fun i => st i + planeCoordUnit0 (F := F) i)) i
  have hunit1 :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F) ω
        (fun i => st i + planeCoordUnit1 (F := F) i)) i
  rw [subSpThreeParam_spPlaneRecenterSample_zero,
    subSpThreeParam_spPlaneRecenterSample_one,
    subSpThreeParam_spPlaneRecenterSample_two]
  unfold spPlaneSampleParamAt
  rw [hst, hunit0, hunit1]
  simp [subSpThreeParam, planeCoordUnit0, planeCoordUnit1]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Re-centering a sample translates the plane restriction `g^U|_P` by the recentering
parameter: the new restriction at `u` equals the old one at `st + u`. -/
theorem spPlaneSamplePlaneLDF_spPlaneRecenterSample_eval {d m r : ℕ}
    (C : CommonFlat F d m) (G : SubSpRand F d → LDF F (m + 3) r)
    (ω : SubSpThree F d m) (st u : Fin 2 → F) :
    (spPlaneSamplePlaneLDF (F := F) C G
        (spPlaneRecenterSample (F := F) ω st)).eval u =
      (spPlaneSamplePlaneLDF (F := F) C G ω).eval (fun i => st i + u i) := by
  rw [spPlaneSamplePlaneLDF_eval, spPlaneSamplePlaneLDF_eval]
  change (G ω.1).eval
      (spPlaneSampleParamAt (F := F) (spPlaneRecenterSample (F := F) ω st) u) =
    (G ω.1).eval (spPlaneSampleParamAt (F := F) ω (fun i => st i + u i))
  rw [spPlaneSampleParamAt_spPlaneRecenterSample]

omit [Fintype F] [DecidableEq F] in
/-- Reparametrize a `SubSpThree` sample by the raw affine chart map `u ↦ st + φ u`, keeping
the same sampled containing subspace. -/
def spPlaneRawCoordAffineSample {d m : ℕ} (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    SubSpThree F d m :=
  (ω.1,
    subSpParamOfActiveParam (F := F) (spPlaneSampleParamAt (F := F) ω st),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω
        (fun i => st i + (φ (planeCoordUnit0 (F := F))) i)),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω
        (fun i => st i + (φ (planeCoordUnit1 (F := F))) i)))

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeParam_spPlaneRawCoordAffineSample_zero {d m : ℕ}
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    subSpThreeParam (F := F) (spPlaneRawCoordAffineSample (F := F) ω φ st) 0 =
      spPlaneSampleParamAt (F := F) ω st := by
  simp [spPlaneRawCoordAffineSample, subSpThreeParam]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeParam_spPlaneRawCoordAffineSample_one {d m : ℕ}
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    subSpThreeParam (F := F) (spPlaneRawCoordAffineSample (F := F) ω φ st) 1 =
      spPlaneSampleParamAt (F := F) ω
        (fun i => st i + (φ (planeCoordUnit0 (F := F))) i) := by
  simp [spPlaneRawCoordAffineSample, subSpThreeParam]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeParam_spPlaneRawCoordAffineSample_two {d m : ℕ}
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    subSpThreeParam (F := F) (spPlaneRawCoordAffineSample (F := F) ω φ st) 2 =
      spPlaneSampleParamAt (F := F) ω
        (fun i => st i + (φ (planeCoordUnit1 (F := F))) i) := by
  simp [spPlaneRawCoordAffineSample, subSpThreeParam]

omit [Fintype F] [DecidableEq F] in
/-- Reparameterizing the three active parameters changes the sampled raw chart by
the corresponding invertible affine map on raw plane coordinates. -/
theorem spPlane_spPlaneRawCoordAffineSample {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    spPlane C (spPlaneRawCoordAffineSample (F := F) ω φ st) =
      (spPlane C ω).rawCoordAffineImage φ st := by
  let ω' : SubSpThree F d m := spPlaneRawCoordAffineSample (F := F) ω φ st
  have h0 : subSpThreePt C ω' 0 = (spPlane C ω).embed (st 0) (st 1) := by
    change subSpPoint C ω.1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω st)).1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω st)).2 =
      (spPlane C ω).embed (st 0) (st 1)
    rw [subSpPoint_subSpParamOfActiveParam,
      subSpPointAtParam_spPlaneSampleParamAt]
  have h1 : subSpThreePt C ω' 1 =
      (spPlane C ω).embed
        (st 0 + (φ (planeCoordUnit0 (F := F))) 0)
        (st 1 + (φ (planeCoordUnit0 (F := F))) 1) := by
    change subSpPoint C ω.1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + (φ (planeCoordUnit0 (F := F))) i))).1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + (φ (planeCoordUnit0 (F := F))) i))).2 =
      (spPlane C ω).embed
        (st 0 + (φ (planeCoordUnit0 (F := F))) 0)
        (st 1 + (φ (planeCoordUnit0 (F := F))) 1)
    rw [subSpPoint_subSpParamOfActiveParam,
      subSpPointAtParam_spPlaneSampleParamAt]
  have h2 : subSpThreePt C ω' 2 =
      (spPlane C ω).embed
        (st 0 + (φ (planeCoordUnit1 (F := F))) 0)
        (st 1 + (φ (planeCoordUnit1 (F := F))) 1) := by
    change subSpPoint C ω.1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + (φ (planeCoordUnit1 (F := F))) i))).1
        (subSpParamOfActiveParam (F := F)
          (spPlaneSampleParamAt (F := F) ω
            (fun i => st i + (φ (planeCoordUnit1 (F := F))) i))).2 =
      (spPlane C ω).embed
        (st 0 + (φ (planeCoordUnit1 (F := F))) 0)
        (st 1 + (φ (planeCoordUnit1 (F := F))) 1)
    rw [subSpPoint_subSpParamOfActiveParam,
      subSpPointAtParam_spPlaneSampleParamAt]
  ext x
  · exact congrFun h0 x
  · rw [show (spPlane C ω').dir1 x =
        subSpThreePt C ω' 1 x - subSpThreePt C ω' 0 x by rfl]
    rw [congrFun h1 x, congrFun h0 x]
    simp [Plane.rawCoordAffineImage, Plane.embed, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · rw [show (spPlane C ω').dir2 x =
        subSpThreePt C ω' 2 x - subSpThreePt C ω' 0 x by rfl]
    rw [congrFun h2 x, congrFun h0 x]
    simp [Plane.rawCoordAffineImage, Plane.embed, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

omit [Fintype F] [DecidableEq F] in
/-- For an affine-reparametrized sample, the raw chart parameter `u` corresponds to the raw
chart parameter `st + φ u` of the original sample. -/
theorem spPlaneSampleParamAt_spPlaneRawCoordAffineSample {d m : ℕ}
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    spPlaneSampleParamAt (F := F) (spPlaneRawCoordAffineSample (F := F) ω φ st) u =
      spPlaneSampleParamAt (F := F) ω (fun i => st i + (φ u) i) := by
  funext i
  unfold spPlaneSampleParamAt
  have hleft :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F)
        (spPlaneRawCoordAffineSample (F := F) ω φ st) u) i
  have hright :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F) ω (fun i => st i + (φ u) i)) i
  rw [hleft, hright]
  have hst := congrFun (spPlaneSampleParamPolyMap_eval (F := F) ω st) i
  have hunit0 :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F) ω
        (fun i => st i + (φ (planeCoordUnit0 (F := F))) i)) i
  have hunit1 :=
    congrFun
      (spPlaneSampleParamPolyMap_eval (F := F) ω
        (fun i => st i + (φ (planeCoordUnit1 (F := F))) i)) i
  have hφ := congrFun (fin2_linearEquiv_apply_eq (F := F) φ u)
  rw [subSpThreeParam_spPlaneRawCoordAffineSample_zero,
    subSpThreeParam_spPlaneRawCoordAffineSample_one,
    subSpThreeParam_spPlaneRawCoordAffineSample_two]
  unfold spPlaneSampleParamAt
  rw [hst, hunit0, hunit1]
  simp [subSpThreeParam, hφ 0, hφ 1]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Affine reparametrization of a sample precomposes the plane restriction `g^U|_P` with the
raw affine coordinate map `u ↦ st + φ u`. -/
theorem spPlaneSamplePlaneLDF_spPlaneRawCoordAffineSample_eval {d m r : ℕ}
    (C : CommonFlat F d m) (G : SubSpRand F d → LDF F (m + 3) r)
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    (spPlaneSamplePlaneLDF (F := F) C G
        (spPlaneRawCoordAffineSample (F := F) ω φ st)).eval u =
      (spPlaneSamplePlaneLDF (F := F) C G ω).eval
        (fun i => st i + (φ u) i) := by
  rw [spPlaneSamplePlaneLDF_eval, spPlaneSamplePlaneLDF_eval]
  change (G ω.1).eval
      (spPlaneSampleParamAt (F := F)
        (spPlaneRawCoordAffineSample (F := F) ω φ st) u) =
    (G ω.1).eval (spPlaneSampleParamAt (F := F) ω
      (fun i => st i + (φ u) i))
  rw [spPlaneSampleParamAt_spPlaneRawCoordAffineSample]

omit [Fintype F] [DecidableEq F] in
/-- Applying the inverse affine reparametrization to a reparametrized sample recovers the
original sample. -/
theorem spPlaneRawCoordAffineSample_symm_apply {d m : ℕ}
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    spPlaneRawCoordAffineSample (F := F)
        (spPlaneRawCoordAffineSample (F := F) ω φ st) φ.symm
        (rawCoordAffineInvShift (F := F) φ st) = ω := by
  let invSt : Fin 2 → F := rawCoordAffineInvShift (F := F) φ st
  let ω' : SubSpThree F d m := spPlaneRawCoordAffineSample (F := F) ω φ st
  have h0 :
      spPlaneSampleParamAt (F := F) ω' invSt = subSpThreeParam ω 0 := by
    rw [show ω' = spPlaneRawCoordAffineSample (F := F) ω φ st by rfl]
    rw [spPlaneSampleParamAt_spPlaneRawCoordAffineSample]
    have hcoord0 : (fun i => st i + (φ invSt) i) = fun _ : Fin 2 => 0 := by
      have hcoord :=
        rawCoordAffine_invLeft_coord (F := F) φ st (fun _ : Fin 2 => 0)
      have hinv0 :
          (fun j => invSt j + (φ.symm (fun _ : Fin 2 => 0)) j) = invSt := by
        have hzero : φ.symm (fun _ : Fin 2 => 0) = 0 := map_zero φ.symm
        funext j
        simp [hzero]
      rw [← hinv0]
      simpa [invSt] using hcoord
    rw [hcoord0]
    exact spPlaneSampleParamAt_zero (F := F) ω
  have h1 :
      spPlaneSampleParamAt (F := F) ω'
          (fun i => invSt i + (φ.symm (planeCoordUnit0 (F := F))) i) =
        subSpThreeParam ω 1 := by
    rw [show ω' = spPlaneRawCoordAffineSample (F := F) ω φ st by rfl]
    rw [spPlaneSampleParamAt_spPlaneRawCoordAffineSample]
    change spPlaneSampleParamAt (F := F) ω
        (fun i => st i + (φ
          (fun j => invSt j + (φ.symm (planeCoordUnit0 (F := F))) j)) i) =
      subSpThreeParam ω 1
    rw [rawCoordAffine_invLeft_coord (F := F) φ st (planeCoordUnit0 (F := F))]
    exact spPlaneSampleParamAt_unit0 (F := F) ω
  have h2 :
      spPlaneSampleParamAt (F := F) ω'
          (fun i => invSt i + (φ.symm (planeCoordUnit1 (F := F))) i) =
        subSpThreeParam ω 2 := by
    rw [show ω' = spPlaneRawCoordAffineSample (F := F) ω φ st by rfl]
    rw [spPlaneSampleParamAt_spPlaneRawCoordAffineSample]
    change spPlaneSampleParamAt (F := F) ω
        (fun i => st i + (φ
          (fun j => invSt j + (φ.symm (planeCoordUnit1 (F := F))) j)) i) =
      subSpThreeParam ω 2
    rw [rawCoordAffine_invLeft_coord (F := F) φ st (planeCoordUnit1 (F := F))]
    exact spPlaneSampleParamAt_unit1 (F := F) ω
  rcases ω with ⟨R, p0, p1, p2⟩
  change (R, subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω' invSt),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω'
        (fun i => invSt i + (φ.symm (planeCoordUnit0 (F := F))) i)),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω'
        (fun i => invSt i + (φ.symm (planeCoordUnit1 (F := F))) i))) =
      (R, p0, p1, p2)
  rw [h0, h1, h2]
  simp [subSpThreeParam]

omit [Fintype F] [DecidableEq F] in
/-- Applying an affine reparametrization after its inverse recovers the original
sample. -/
theorem spPlaneRawCoordAffineSample_apply_symm {d m : ℕ}
    (ω : SubSpThree F d m)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F) :
    spPlaneRawCoordAffineSample (F := F)
        (spPlaneRawCoordAffineSample (F := F) ω φ.symm
          (rawCoordAffineInvShift (F := F) φ st)) φ st = ω := by
  let invSt : Fin 2 → F := rawCoordAffineInvShift (F := F) φ st
  let ω' : SubSpThree F d m := spPlaneRawCoordAffineSample (F := F) ω φ.symm invSt
  have h0 :
      spPlaneSampleParamAt (F := F) ω' st = subSpThreeParam ω 0 := by
    rw [show ω' = spPlaneRawCoordAffineSample (F := F) ω φ.symm invSt by rfl]
    rw [spPlaneSampleParamAt_spPlaneRawCoordAffineSample]
    have hcoord0 :
        (fun i => invSt i + (φ.symm st) i) = fun _ : Fin 2 => 0 := by
      have hcoord :=
        rawCoordAffine_invRight_coord (F := F) φ st (fun _ : Fin 2 => 0)
      have hst0 : (fun j : Fin 2 => st j + (φ (fun _ : Fin 2 => 0)) j) = st := by
        have hzero : φ (fun _ : Fin 2 => 0) = 0 := map_zero φ
        funext j
        simp [hzero]
      simpa [hst0] using hcoord
    rw [hcoord0]
    exact spPlaneSampleParamAt_zero (F := F) ω
  have h1 :
      spPlaneSampleParamAt (F := F) ω'
          (fun i => st i + (φ (planeCoordUnit0 (F := F))) i) =
        subSpThreeParam ω 1 := by
    rw [show ω' = spPlaneRawCoordAffineSample (F := F) ω φ.symm invSt by rfl]
    rw [spPlaneSampleParamAt_spPlaneRawCoordAffineSample]
    change spPlaneSampleParamAt (F := F) ω
        (fun i => invSt i + (φ.symm
          (fun j => st j + (φ (planeCoordUnit0 (F := F))) j)) i) =
      subSpThreeParam ω 1
    rw [rawCoordAffine_invRight_coord (F := F) φ st (planeCoordUnit0 (F := F))]
    exact spPlaneSampleParamAt_unit0 (F := F) ω
  have h2 :
      spPlaneSampleParamAt (F := F) ω'
          (fun i => st i + (φ (planeCoordUnit1 (F := F))) i) =
        subSpThreeParam ω 2 := by
    rw [show ω' = spPlaneRawCoordAffineSample (F := F) ω φ.symm invSt by rfl]
    rw [spPlaneSampleParamAt_spPlaneRawCoordAffineSample]
    change spPlaneSampleParamAt (F := F) ω
        (fun i => invSt i + (φ.symm
          (fun j => st j + (φ (planeCoordUnit1 (F := F))) j)) i) =
      subSpThreeParam ω 2
    rw [rawCoordAffine_invRight_coord (F := F) φ st (planeCoordUnit1 (F := F))]
    exact spPlaneSampleParamAt_unit1 (F := F) ω
  rcases ω with ⟨R, p0, p1, p2⟩
  change (R, subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω' st),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω'
        (fun i => st i + (φ (planeCoordUnit0 (F := F))) i)),
    subSpParamOfActiveParam (F := F)
      (spPlaneSampleParamAt (F := F) ω'
        (fun i => st i + (φ (planeCoordUnit1 (F := F))) i))) =
      (R, p0, p1, p2)
  rw [h0, h1, h2]
  simp [subSpThreeParam]

/-- The finite fiber of `SubSpThree` samples whose sampled raw plane is `P`. -/
abbrev spPlaneFiberSample {d m : ℕ} (C : CommonFlat F d m) (P : Plane F d) :=
  {ω : SubSpThree F d m // spPlane C ω = P}

omit [Fintype F] [DecidableEq F] in
/-- Every raw plane has a sample in its SP fiber, namely `spPlaneCanonicalSample`. -/
instance spPlaneFiberSample_nonempty {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) : Nonempty (spPlaneFiberSample C P) :=
  ⟨⟨spPlaneCanonicalSample (F := F) C P, spPlane_spPlaneCanonicalSample C P⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- `spPlaneRecenterSample` as a map from the SP fiber over `P` to the SP fiber over
`P.recenter st`. -/
def spPlaneFiberRecenterSample {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) (st : Fin 2 → F) (fiber : spPlaneFiberSample (F := F) C P) :
    spPlaneFiberSample (F := F) C (P.recenter st) :=
  ⟨spPlaneRecenterSample (F := F) fiber.1 st, by
    rw [spPlane_spPlaneRecenterSample C fiber.1 st, fiber.2]⟩

omit [Fintype F] [DecidableEq F] in
/-- `spPlaneRawCoordAffineSample` as a map from the SP fiber over `P` to the SP fiber over
`P.rawCoordAffineImage φ st`. -/
def spPlaneFiberRawCoordAffineSample {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F))
    (st : Fin 2 → F) (fiber : spPlaneFiberSample (F := F) C P) :
    spPlaneFiberSample (F := F) C (P.rawCoordAffineImage φ st) :=
  ⟨spPlaneRawCoordAffineSample (F := F) fiber.1 φ st, by
    rw [spPlane_spPlaneRawCoordAffineSample C fiber.1 φ st, fiber.2]⟩

omit [Fintype F] [DecidableEq F] in
/-- Affine raw-coordinate reparametrization is a bijection from the SP fiber over `P` to the
SP fiber over `P.rawCoordAffineImage φ st`. -/
def spPlaneFiberRawCoordAffineEquiv {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F))
    (st : Fin 2 → F) :
    spPlaneFiberSample (F := F) C P ≃
      spPlaneFiberSample (F := F) C (P.rawCoordAffineImage φ st) where
  toFun := spPlaneFiberRawCoordAffineSample (F := F) C P φ st
  invFun fiber :=
    ⟨spPlaneRawCoordAffineSample (F := F) fiber.1 φ.symm
        (rawCoordAffineInvShift (F := F) φ st), by
      rw [spPlane_spPlaneRawCoordAffineSample C fiber.1 φ.symm
        (rawCoordAffineInvShift (F := F) φ st), fiber.2]
      exact Plane.rawCoordAffineImage_symm_apply P φ st⟩
  left_inv fiber := by
    apply Subtype.ext
    exact spPlaneRawCoordAffineSample_symm_apply (F := F) fiber.1 φ st
  right_inv fiber := by
    apply Subtype.ext
    exact spPlaneRawCoordAffineSample_apply_symm (F := F) fiber.1 φ st

omit [Fintype F] [DecidableEq F] in
/-- The containing-subspace chart of `P` given by one sample in the SP fiber over `P`. -/
def spPlaneFiberSubspaceChart {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) (fiber : spPlaneFiberSample (F := F) C P) :
    PlaneSubspaceChart C P := by
  rcases fiber with ⟨ω, hω⟩
  cases hω
  exact spPlaneSampleSubspaceChart (F := F) C ω

omit [Fintype F] [DecidableEq F] in
/-- A fiber chart uses the containing subspace of its representative sample. -/
@[simp]
theorem spPlaneFiberSubspaceChart_V {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) (fiber : spPlaneFiberSample (F := F) C P) :
    (spPlaneFiberSubspaceChart (F := F) C P fiber).V = fiber.1.1 := by
  rcases fiber with ⟨ω, hω⟩
  cases hω
  rfl

omit [Fintype F] [DecidableEq F] in
/-- A fiber chart sends the raw origin to the active test point of its sample. -/
theorem spPlaneFiberSubspaceChart_baseParam {d m : ℕ} (C : CommonFlat F d m)
    (P : Plane F d) (fiber : spPlaneFiberSample (F := F) C P) :
    (spPlaneFiberSubspaceChart (F := F) C P fiber).baseParam =
      subSpThreeParam fiber.1 0 := by
  rcases fiber with ⟨ω, hω⟩
  cases hω
  exact spPlaneSampleSubspaceChart_baseParam C ω

/-- A choice of one sample in the SP fiber over every raw plane. -/
abbrev spPlaneFiberChoice {d m : ℕ} (C : CommonFlat F d m) :=
  (P : Plane F d) → spPlaneFiberSample (F := F) C P

/-- The raw chart of the canonical chart of a Raz–Safra plane `S : RS97PlaneSet F d`. -/
def rs97PlaneSetRawChart {d : ℕ} (S : RazSafra.RS97PlaneSet F d) : Plane F d :=
  (planeEquivAffPlane F d).symm (S.chart : RazSafra.AffPlane F d)

/-- The raw chart of a Raz–Safra plane is independent. -/
theorem rs97PlaneSetRawChart_indep {d : ℕ} (S : RazSafra.RS97PlaneSet F d) :
    (rs97PlaneSetRawChart (F := F) S).indep :=
  Plane.indep_of_rs97PlaneSet_chart S

/-- The raw chart of a Raz–Safra plane has the same point map as the plane's chosen
chart. -/
theorem rs97PlaneSetRawChart_embed {d : ℕ} (S : RazSafra.RS97PlaneSet F d)
    (u : Fin 2 → F) :
    (rs97PlaneSetRawChart (F := F) S).embed (u 0) (u 1) =
      (S.chart : RazSafra.AffPlane F d).pointAt u := by
  rw [embed_eq_pointAt (rs97PlaneSetRawChart (F := F) S) (u 0) (u 1)]
  have hchart :
      planeEquivAffPlane F d (rs97PlaneSetRawChart (F := F) S) =
        (S.chart : RazSafra.AffPlane F d) := by
    simp [rs97PlaneSetRawChart]
  have heta : ![u 0, u 1] = u := by
    rw [← ite_eq_cons, fin2_eta u]
  rw [hchart, heta]

/-- Every independent raw plane chart is an invertible affine reparametrization of the
raw chart of its `RS97PlaneSet`: there are `φ` and `st` with
`(rs97PlaneSetRawChart (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage φ st = P`. This lets
statements about arbitrary independent raw planes be transferred to the Raz–Safra plane sampler
of §4.2. -/
theorem Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_eq {d : ℕ}
    (P : Plane F d) (hP : P.indep) :
    ∃ (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F),
      (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
          φ st = P := by
  classical
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  let Pc : Plane F d := rs97PlaneSetRawChart (F := F) S
  have hxBase : P.embed 0 0 ∈ S.1 := by
    simpa [S] using
      (Plane.embed_mem_toRS97PlaneSetOfIndep P hP (fun _ : Fin 2 => 0))
  have hxUnit0 : P.embed 1 0 ∈ S.1 := by
    simpa [S, planeCoordUnit0] using
      (Plane.embed_mem_toRS97PlaneSetOfIndep P hP (planeCoordUnit0 (F := F)))
  have hxUnit1 : P.embed 0 1 ∈ S.1 := by
    simpa [S, planeCoordUnit1] using
      (Plane.embed_mem_toRS97PlaneSetOfIndep P hP (planeCoordUnit1 (F := F)))
  let st : Fin 2 → F := RazSafra.RS97PlaneSet.coordOfPoint S (P.embed 0 0) hxBase
  let pt0 : Fin 2 → F := RazSafra.RS97PlaneSet.coordOfPoint S (P.embed 1 0) hxUnit0
  let pt1 : Fin 2 → F := RazSafra.RS97PlaneSet.coordOfPoint S (P.embed 0 1) hxUnit1
  let c0 : Fin 2 → F := pt0 - st
  let c1 : Fin 2 → F := pt1 - st
  have hbase : Pc.embed (st 0) (st 1) = P.embed 0 0 := by
    calc
      Pc.embed (st 0) (st 1)
          = (S.chart : RazSafra.AffPlane F d).pointAt st := by
            exact rs97PlaneSetRawChart_embed S st
      _ = P.embed 0 0 := by
            exact RazSafra.RS97PlaneSet.coordOfPoint_spec S (P.embed 0 0) hxBase
  have hunit0 : Pc.embed (st 0 + c0 0) (st 1 + c0 1) = P.embed 1 0 := by
    have hcoord : (fun i => st i + c0 i) = pt0 := by
      funext i
      simp [c0]
    calc
      Pc.embed (st 0 + c0 0) (st 1 + c0 1)
          = Pc.embed ((fun i => st i + c0 i) 0) ((fun i => st i + c0 i) 1) := rfl
      _ = Pc.embed (pt0 0) (pt0 1) := by
            rw [hcoord]
      _ = (S.chart : RazSafra.AffPlane F d).pointAt pt0 := by
            exact rs97PlaneSetRawChart_embed S pt0
      _ = P.embed 1 0 := by
            exact RazSafra.RS97PlaneSet.coordOfPoint_spec S (P.embed 1 0) hxUnit0
  have hunit1 : Pc.embed (st 0 + c1 0) (st 1 + c1 1) = P.embed 0 1 := by
    have hcoord : (fun i => st i + c1 i) = pt1 := by
      funext i
      simp [c1]
    calc
      Pc.embed (st 0 + c1 0) (st 1 + c1 1)
          = Pc.embed ((fun i => st i + c1 i) 0) ((fun i => st i + c1 i) 1) := rfl
      _ = Pc.embed (pt1 0) (pt1 1) := by
            rw [hcoord]
      _ = (S.chart : RazSafra.AffPlane F d).pointAt pt1 := by
            exact rs97PlaneSetRawChart_embed S pt1
      _ = P.embed 0 1 := by
            exact RazSafra.RS97PlaneSet.coordOfPoint_spec S (P.embed 0 1) hxUnit1
  have hker :
      ∀ u : Fin 2 → F,
        rawCoordLinearMapOfColumns (F := F) c0 c1 u = 0 → u = 0 := by
    intro u hu
    have hpoint : P.embed (u 0) (u 1) = P.embed 0 0 := by
      calc
        P.embed (u 0) (u 1)
            = Pc.embed
                (st 0 + (rawCoordLinearMapOfColumns (F := F) c0 c1 u) 0)
                (st 1 + (rawCoordLinearMapOfColumns (F := F) c0 c1 u) 1) := by
              exact (Plane.embed_eq_of_rawCoordLinearMap_columns Pc P st c0 c1 u
                hbase hunit0 hunit1).symm
        _ = Pc.embed (st 0) (st 1) := by
              rw [hu]
              simp
        _ = P.embed 0 0 := hbase
    have hPind := hP
    rw [Plane.indep] at hPind
    have hzero : ∀ i, u 0 * P.dir1 i + u 1 * P.dir2 i = 0 := by
      intro i
      have hi := congrFun hpoint i
      simp [Plane.embed] at hi
      linear_combination hi
    obtain ⟨hu0, hu1⟩ := hPind (u 0) (u 1) hzero
    funext i
    fin_cases i <;> simp [hu0, hu1]
  have hinj : Function.Injective (rawCoordLinearMapOfColumns (F := F) c0 c1) := by
    intro u v huv
    have hsub :
        rawCoordLinearMapOfColumns (F := F) c0 c1 (u - v) = 0 := by
      rw [map_sub, huv]
      simp
    exact sub_eq_zero.mp (hker (u - v) hsub)
  refine ⟨rawCoordLinearEquivOfColumns (F := F) c0 c1 hinj, st, ?_⟩
  exact Plane.rawCoordAffineImage_eq_of_embed_units Pc P
    (rawCoordLinearEquivOfColumns (F := F) c0 c1 hinj) st hbase
    (by
      simpa using hunit0)
    (by
      simpa using hunit1)

/-- The quotient map on an affine reparametrization of the raw chart of `S`: the raw plane
`S.chart ∘ (u ↦ st + φ u)` maps to `S`, and the raw coordinate `u` maps to the coordinate
`st + φ u` of the canonical chart. -/
theorem rawIndepPlanePointToRS97AllDim_rawCoordAffineImage_rs97PlaneSetRawChart
    {d : ℕ} (S : RazSafra.RS97PlaneSet F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    rawIndepPlanePointToRS97AllDim
        (F := F)
        ⟨((rs97PlaneSetRawChart (F := F) S).rawCoordAffineImage φ st, u),
          Plane.rawCoordAffineImage_indep (rs97PlaneSetRawChart (F := F) S)
            φ st (rs97PlaneSetRawChart_indep (F := F) S)⟩ =
      (S, fun i => st i + (φ u) i) := by
  classical
  let Pc : Plane F d := rs97PlaneSetRawChart (F := F) S
  let hPc : Pc.indep := rs97PlaneSetRawChart_indep (F := F) S
  have hraw :=
    rawIndepPlanePointToRS97AllDim_rawCoordAffineImage
      (F := F) Pc hPc φ st u
  calc
    rawIndepPlanePointToRS97AllDim
        (F := F)
        ⟨((rs97PlaneSetRawChart (F := F) S).rawCoordAffineImage φ st, u),
          Plane.rawCoordAffineImage_indep (rs97PlaneSetRawChart (F := F) S)
            φ st (rs97PlaneSetRawChart_indep (F := F) S)⟩
        = rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(Pc, fun i => st i + (φ u) i), hPc⟩ := by
          exact hraw
    _ = (S, fun i => st i + (φ u) i) := by
          exact rawIndepPlanePointToRS97AllDim_canonicalRawIndep
            (F := F) (S, fun i => st i + (φ u) i)

/-- For every independent raw plane `P` there are `φ`, `st` with
`P = (rs97PlaneSetRawChart S).rawCoordAffineImage φ st`, where `S` is the `RS97PlaneSet` of
`P`, such that the quotient map sends `(P, u)` to `(S, st + φ u)` for every `u`. It combines
`Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_eq` with the preceding identity. -/
theorem Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_readout {d : ℕ}
    (P : Plane F d) (hP : P.indep) :
    ∃ (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F),
      (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
          φ st = P ∧
        ∀ u : Fin 2 → F,
          rawIndepPlanePointToRS97AllDim (F := F) ⟨(P, u), hP⟩ =
            (P.toRS97PlaneSetOfIndep hP, fun i => st i + (φ u) i) := by
  classical
  rcases Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_eq P hP with
    ⟨φ, st, hchart⟩
  refine ⟨φ, st, hchart, ?_⟩
  intro u
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  let Pc : Plane F d := rs97PlaneSetRawChart (F := F) S
  let hPc : Pc.indep := rs97PlaneSetRawChart_indep (F := F) S
  let hP' : (Pc.rawCoordAffineImage φ st).indep :=
    Plane.rawCoordAffineImage_indep Pc φ st hPc
  have hsample :
      (⟨(P, u), hP⟩ : RawIndepPlanePointSampleAllDim (F := F) d) =
        ⟨(Pc.rawCoordAffineImage φ st, u), hP'⟩ := by
    apply Subtype.ext
    simp [S, Pc, hchart]
  rw [hsample]
  exact rawIndepPlanePointToRS97AllDim_rawCoordAffineImage_rs97PlaneSetRawChart
    (F := F) S φ st u

/-- The SP fiber over the raw chart of a Raz–Safra plane `S`: the samples whose plane is that
chart. -/
def rs97PlaneSetFiberSample {d m : ℕ} (C : CommonFlat F d m)
    (S : RazSafra.RS97PlaneSet F d) :=
  spPlaneFiberSample (F := F) C (rs97PlaneSetRawChart (F := F) S)

/-- The SP fiber over a Raz–Safra plane is finite. -/
instance rs97PlaneSetFiberSample_fintype {d m : ℕ} (C : CommonFlat F d m)
    (S : RazSafra.RS97PlaneSet F d) :
    Fintype (rs97PlaneSetFiberSample (F := F) C S) := by
  unfold rs97PlaneSetFiberSample
  infer_instance

/-- The SP fiber over a Raz–Safra plane is nonempty. -/
instance rs97PlaneSetFiberSample_nonempty {d m : ℕ} (C : CommonFlat F d m)
    (S : RazSafra.RS97PlaneSet F d) : Nonempty (rs97PlaneSetFiberSample (F := F) C S) :=
  ⟨⟨spPlaneCanonicalSample (F := F) C (rs97PlaneSetRawChart (F := F) S),
    spPlane_spPlaneCanonicalSample C (rs97PlaneSetRawChart (F := F) S)⟩⟩

/-- A choice of one sample in the SP fiber over every Raz–Safra plane. A uniformly random
choice is the random plane assignment `g^P := g^U|_P` of the proof of Claim 4.16, indexed by
geometric planes. -/
def rs97PlaneSetFiberChoice {d m : ℕ} (C : CommonFlat F d m) :=
  (S : RazSafra.RS97PlaneSet F d) → rs97PlaneSetFiberSample (F := F) C S

instance rs97PlaneSetFiberChoice_fintype {d m : ℕ} (C : CommonFlat F d m) :
    Fintype (rs97PlaneSetFiberChoice (F := F) C) := by
  unfold rs97PlaneSetFiberChoice
  infer_instance

instance rs97PlaneSetFiberChoice_nonempty {d m : ℕ} (C : CommonFlat F d m) :
    Nonempty (rs97PlaneSetFiberChoice (F := F) C) := by
  unfold rs97PlaneSetFiberChoice
  infer_instance

/-- Evaluation of a fiber choice `rs97PlaneSetFiberChoice C` at one Raz–Safra plane. -/
def rs97PlaneSetFiberChoiceEval {d m : ℕ} (C : CommonFlat F d m)
    (S : RazSafra.RS97PlaneSet F d)
    (choice : rs97PlaneSetFiberChoice (F := F) C) :
    rs97PlaneSetFiberSample (F := F) C S :=
  choice S

/-- The plane table induced by a fiber choice and an active chart family.

For a Raz–Safra plane `S`, the choice selects a sample whose subspace `U(S)` contains the raw
chart of `S`, and the table entry is the restriction `g^{U(S)}|_S` in that chart. This is the
paper's random plane assignment `g^P := g^U|_P`, indexed by geometric planes rather than raw
plane presentations. -/
def rs97PlaneSetLine420Table {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r) :
    RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F :=
  fun S => (spPlaneSamplePlaneLDF (F := F) C G (choice S).1).poly

/-- The table `rs97PlaneSetLine420Table` has degree at most `r` on every plane. -/
theorem rs97PlaneSetLine420Table_degreeLE {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r) :
    RazSafra.RS97PlaneSetTableDegreeLE (rs97PlaneSetLine420Table C choice G) r := by
  intro S
  exact (spPlaneSamplePlaneLDF (F := F) C G (choice S).1).total_degree_le

/-- Evaluating `rs97PlaneSetLine420Table` at `S` is evaluating the selected sample's plane
restriction. -/
theorem rs97PlaneSetLine420Table_eval {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (S : RazSafra.RS97PlaneSet F d) (u : Fin 2 → F) :
    MvPolynomial.eval u (rs97PlaneSetLine420Table C choice G S) =
      (spPlaneSamplePlaneLDF (F := F) C G (choice S).1).eval u := by
  rfl

omit [Fintype F] [DecidableEq F] in
/-- The containing-chart choice function `∀ P, PlaneSubspaceChart C P` given by a fiber
choice. -/
def planeSubspaceChartChoiceOfFiberChoice {d m : ℕ} (C : CommonFlat F d m)
    (choice : spPlaneFiberChoice (F := F) C) :
    ∀ P : Plane F d, PlaneSubspaceChart C P :=
  fun P => spPlaneFiberSubspaceChart (F := F) C P (choice P)

omit [Fintype F] [DecidableEq F] in
/-- The plane prover induced by a fiber choice assigns to `P` the plane restriction
`g^U|_P` of the selected sample. -/
theorem planeProverOfFiberChoice_apply {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (choice : spPlaneFiberChoice (F := F) C) (P : Plane F d) :
    planeProverOfSubspaceChartChoice C
        (planeSubspaceChartChoiceOfFiberChoice (F := F) C choice) G P =
      spPlaneSamplePlaneLDF (F := F) C G (choice P).1 := by
  unfold planeProverOfSubspaceChartChoice planeSubspaceChartChoiceOfFiberChoice
  generalize hfiber : choice P = fiber
  rcases fiber with ⟨ω, hω⟩
  cases hω
  rfl

/-- `SubSpThree` samples are in bijection with pairs of a raw plane and a sample in the SP
fiber over it. -/
def spPlaneFiberSigmaEquiv {d m : ℕ} (C : CommonFlat F d m) :
    SubSpThree F d m ≃ Sigma (spPlaneFiberSample (F := F) C) where
  toFun ω := ⟨spPlane C ω, ⟨ω, rfl⟩⟩
  invFun sample := sample.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨P, fiber⟩
    rcases fiber with ⟨ω, hω⟩
    cases hω
    rfl

/-- Decomposition of a uniform finite sample by a key `key : Ω → Γ` all of whose fibers are
nonempty: the event probability is the sum over `γ` of `Pr[key = γ]` times the conditional
probability on the fiber over `γ`. -/
theorem eventProb_eq_sum_indexLaw_mul_fiberEventProb
    {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
    (key : Ω → Γ) [∀ γ : Γ, Nonempty {ω : Ω // key ω = γ}]
    (E : ∀ γ : Γ, {ω : Ω // key ω = γ} → Prop) :
    Probability.eventProb (fun ω : Ω => E (key ω) ⟨ω, rfl⟩) =
      ∑ γ : Γ,
        Probability.eventProb (fun ω : Ω => key ω = γ) *
          Probability.eventProb (fun fiber : {ω : Ω // key ω = γ} => E γ fiber) := by
  classical
  have hterm : ∀ γ : Γ,
      Probability.eventProb (fun ω : Ω => key ω = γ) *
          Probability.eventProb (fun fiber : {ω : Ω // key ω = γ} => E γ fiber) =
        (∑ fiber : {ω : Ω // key ω = γ}, if E γ fiber then (1 : ℝ) else 0) /
          (Fintype.card Ω : ℝ) := by
    intro γ
    have hfiber_ne : (Fintype.card {ω : Ω // key ω = γ} : ℝ) ≠ 0 := by
      have hpos : 0 < Fintype.card {ω : Ω // key ω = γ} :=
        Fintype.card_pos_iff.mpr inferInstance
      exact_mod_cast hpos.ne'
    have hkey_prob :
        Probability.eventProb (fun ω : Ω => key ω = γ) =
          (Fintype.card {ω : Ω // key ω = γ} : ℝ) /
            (Fintype.card Ω : ℝ) := by
      rw [DHK.eventProb_eq_card_filter_div]
      rw [show ((Finset.univ : Finset Ω).filter
          (fun ω : Ω => key ω = γ)).card =
          Fintype.card {ω : Ω // key ω = γ} by
        exact (Fintype.card_subtype (fun ω : Ω => key ω = γ)).symm]
    rw [hkey_prob]
    unfold Probability.eventProb Probability.avg
    field_simp [hfiber_ne]
  have hsig :
      (∑ ω : Ω, if E (key ω) ⟨ω, rfl⟩ then (1 : ℝ) else 0) =
        ∑ sample : Sigma (fun γ : Γ => {ω : Ω // key ω = γ}),
          if E sample.1 sample.2 then (1 : ℝ) else 0 := by
    exact Fintype.sum_equiv (finiteFiberSigmaEquiv key)
      (fun ω : Ω => if E (key ω) ⟨ω, rfl⟩ then (1 : ℝ) else 0)
      (fun sample : Sigma (fun γ : Γ => {ω : Ω // key ω = γ}) =>
        if E sample.1 sample.2 then (1 : ℝ) else 0)
      (fun _ω => rfl)
  calc
    Probability.eventProb (fun ω : Ω => E (key ω) ⟨ω, rfl⟩)
        = (∑ ω : Ω, if E (key ω) ⟨ω, rfl⟩ then (1 : ℝ) else 0) /
            (Fintype.card Ω : ℝ) := rfl
    _ = (∑ sample : Sigma (fun γ : Γ => {ω : Ω // key ω = γ}),
            if E sample.1 sample.2 then (1 : ℝ) else 0) /
            (Fintype.card Ω : ℝ) := by
          rw [hsig]
    _ = (∑ γ : Γ,
            ∑ fiber : {ω : Ω // key ω = γ},
              if E γ fiber then (1 : ℝ) else 0) /
            (Fintype.card Ω : ℝ) := by
          rw [Fintype.sum_sigma]
    _ = ∑ γ : Γ,
          (∑ fiber : {ω : Ω // key ω = γ}, if E γ fiber then (1 : ℝ) else 0) /
            (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_div]
    _ = ∑ γ : Γ,
          Probability.eventProb (fun ω : Ω => key ω = γ) *
            Probability.eventProb (fun fiber : {ω : Ω // key ω = γ} => E γ fiber) := by
          apply Finset.sum_congr rfl
          intro γ _hγ
          rw [hterm γ]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem spRestrictLDF_eval_spActiveParam {d m r : ℕ} (C : CommonFlat F d m)
    (V : SubSpRand F d) (f : LDF F d r) (p : SubSpParam F m) :
    (spRestrictLDF C V f).eval (spActiveParam p) =
      f.eval (subSpPoint C V p.1 p.2) := by
  simp [spActiveParam, spRestrictLDF_eval]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem spRestrictLDF_eval_subSpThreeParam {d m r : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) (f : LDF F d r) (i : Fin 3) :
    (spRestrictLDF C ω.1 f).eval (subSpThreeParam ω i) =
      f.eval (subSpThreePt C ω i) := by
  fin_cases i <;> simp [subSpThreeParam, subSpThreePt]

/-- The local consistency equation of a sampled SP test: the active variable at the test
point minus the base variable at the test point. -/
def spConsistencyForm {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) : LinearForm F (SPConcreteVar F d m) :=
  let active : SPConcreteVar F d m := Sum.inr (ω.1, subSpThreeParam ω 0)
  let base : SPConcreteVar F d m := Sum.inl (subSpThreePt C ω 0)
  { coeff := fun v => if v = active then 1 else if v = base then -1 else 0
    const := 0
    support := {active, base} }

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem spConsistencyForm_eval {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) (A : SPConcreteVar F d m → F) :
    (spConsistencyForm C ω).eval A =
      A (Sum.inr (ω.1, subSpThreeParam ω 0)) -
        A (Sum.inl (subSpThreePt C ω 0)) := by
  simp [spConsistencyForm, LinearForm.eval, sub_eq_add_neg]

omit [Fintype F] [DecidableEq F] in
theorem spConsistencyForm_support_card_le {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) :
    (spConsistencyForm C ω).support.card ≤ 2 := by
  simp [spConsistencyForm]

/-- The completeness assignment of `concreteSPTargetReader` for an LDF `f` of degree at
most `s`: base variables hold the values of `f`, and active variables hold the restriction of
`f` to each sampled subspace chart. -/
def concreteSPEncoding {d m s r : ℕ} (C : CommonFlat F d m)
    (hsr : s ≤ r) (f : LDF F d s) : SPConcreteVar F d m → F
  | Sum.inl x => f.eval x
  | Sum.inr (V, u) => (spRestrictLDF C V (f.ofLE hsr)).eval u

/--
The target reader for the SP local test. The target tuple is the three ambient points sampled
inside the chosen subspace, and the local queries are linear forms over the base and active
variables.
-/
def concreteSPTargetReader {d m s r : ℕ} (C : CommonFlat F d m)
    (hsr : s ≤ r) :
    ConcreteTargetReader (spDomain F d s r hsr) (SubSpThree F d m) 3 where
  Var := SPConcreteVar F d m
  varDecidableEq := Classical.decEq _
  xs := fun ω i => subSpThreePt C ω i
  domainVar := Sum.inl
  localTests := fun ω => [spConsistencyForm C ω]
  evaluators := fun ω i => LinearForm.varForm (Sum.inr (ω.1, subSpThreeParam ω i))
  encoding := fun f => concreteSPEncoding C hsr f
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f ω L hL
    simp only [List.mem_singleton] at hL
    subst L
    simp [concreteSPEncoding]
    exact sub_eq_zero.mpr (LDF.ofLE_eval hsr f _)
  encoding_evaluator := by
    intro f ω i
    simp [concreteSPEncoding]
    exact LDF.ofLE_eval hsr f _

theorem concreteSPTargetReader_localTests {d m s r : ℕ} (C : CommonFlat F d m)
    (hsr : s ≤ r) (ω : SubSpThree F d m) :
    (concreteSPTargetReader C hsr).localTests ω = [spConsistencyForm C ω] := by
  rfl

theorem concreteSPTargetReader_evaluator {d m s r : ℕ} (C : CommonFlat F d m)
    (hsr : s ≤ r) (ω : SubSpThree F d m) (i : Fin 3) :
    (concreteSPTargetReader C hsr).evaluators ω i =
      LinearForm.varForm (Sum.inr (ω.1, subSpThreeParam ω i)) := by
  rfl

theorem concreteSPTargetReader_localTest_support_card {d m s r : ℕ}
    (C : CommonFlat F d m) (hsr : s ≤ r) (ω : SubSpThree F d m)
    (L : LinearForm F (SPConcreteVar F d m))
    (hL : L ∈ (concreteSPTargetReader C hsr).localTests ω) :
    L.support.card ≤ 2 := by
  change L ∈ [spConsistencyForm C ω] at hL
  have hL' : L = spConsistencyForm C ω := List.mem_singleton.mp hL
  rw [hL']
  exact spConsistencyForm_support_card_le C ω

theorem concreteSPTargetReader_evaluator_support_card {d m s r : ℕ}
    (C : CommonFlat F d m) (hsr : s ≤ r) (ω : SubSpThree F d m) (i : Fin 3) :
    ((concreteSPTargetReader C hsr).evaluators ω i).support.card = 1 := by
  rw [concreteSPTargetReader_evaluator]
  change ({Sum.inr (ω.1, subSpThreeParam ω i)} :
    Finset (SPConcreteVar F d m)).card = 1
  exact Finset.card_singleton _

/-- One `SubSpThree` local reader touches at most `(1 + 3) * 2` variables. -/
theorem concreteSPTargetReader_localReaderSupport_card_le {d m s r : ℕ}
    (C : CommonFlat F d m) (hsr : s ≤ r) (ω : SubSpThree F d m) :
    ((concreteSPTargetReader C hsr).localReaderSupport ω).card ≤ (1 + 3) * 2 := by
  exact ConcreteTargetReader.localReaderSupport_card_le
    (concreteSPTargetReader C hsr) ω
    (by
      change ([spConsistencyForm C ω]).length ≤ 1
      simp)
    (fun L hL => concreteSPTargetReader_localTest_support_card C hsr ω L hL)
    (fun i => by
      rw [concreteSPTargetReader_evaluator_support_card C hsr ω i]
      simp)

/-! ### The SP error event under active-feasible assignments -/

/-- `f` restricts on the whole sampled subspace to the active chart LDF assigned to it: the
chart version of the paper's condition `f|_U = g^U`. -/
def restrictsToSubspaceChartLDF {d m r : ℕ} (C : CommonFlat F d m)
    (f : LDF F d r) (G : SubSpRand F d → LDF F (m + 3) r)
    (ω : SubSpThree F d m) : Prop :=
  ∀ p : SubSpParam F m,
    f.eval (subSpPoint C ω.1 p.1 p.2) = (G ω.1).eval (spActiveParam p)

omit [Fintype F] [DecidableEq F] in
/-- If `f` restricts to the active chart LDF on the whole sampled subspace, it restricts on
the sampled raw plane to the per-sample restriction `g^U|_P`. This is the inclusion used in the
`Err₁`/`Err₂` split of Claim 4.16. -/
theorem restrictsToPlaneLDF_spPlaneSamplePlaneLDF_of_restrictsToSubspaceChartLDF
    {d m r : ℕ} (C : CommonFlat F d m) (f : LDF F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (ω : SubSpThree F d m)
    (hrestrict : restrictsToSubspaceChartLDF C f G ω) :
    restrictsToPlaneLDF f (fun _ => spPlaneSamplePlaneLDF (F := F) C G ω) (spPlane C ω) := by
  intro s t
  let chart := spPlaneSampleSubspaceChart (F := F) C ω
  let raw : Fin 2 → F := planeCoordParam s t
  let u : Fin (m + 3) → F := fun i => MvPolynomial.eval raw (chart.paramPolyMap i)
  let p : SubSpParam F m := (Fin.appendEquiv m 3).symm u
  have hrestrict_p := hrestrict p
  have hpoint : subSpPoint C chart.V p.1 p.2 = (spPlane C ω).embed s t := by
    have hchart := chart.point_eval raw
    unfold subSpPointAtParam at hchart
    simpa [chart, raw, u, p, planeCoordParam] using hchart
  have hactive : spActiveParam p = u := by
    unfold spActiveParam p u
    exact (Fin.appendEquiv m 3).apply_symm_apply
      (fun i => MvPolynomial.eval raw (chart.paramPolyMap i))
  change f.eval ((spPlane C ω).embed s t) =
    (spPlaneSamplePlaneLDF (F := F) C G ω).eval (planeCoordParam s t)
  calc
    f.eval ((spPlane C ω).embed s t)
        = f.eval (subSpPoint C chart.V p.1 p.2) := by rw [hpoint]
    _ = (G chart.V).eval (spActiveParam p) := hrestrict_p
    _ = (spPlaneSamplePlaneLDF (F := F) C G ω).eval (planeCoordParam s t) := by
      rw [spPlaneSamplePlaneLDF_eval]
      rw [hactive]
      congr 1

omit [Fintype F] [DecidableEq F] in
/-- A chart restriction on the canonical containing subspace of a raw plane gives a raw-plane
restriction for the induced plane prover `planeProverOfSubspaceCharts`. -/
theorem restrictsToPlaneLDF_planeProverOfSubspaceCharts_of_restrictsToSubspaceChartLDF
    {d m r : ℕ} (C : CommonFlat F d m) (f : LDF F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (P : Plane F d) (ω : SubSpThree F d m)
    (hω : ω.1 = subSpRandOfPlane C P)
    (hrestrict : restrictsToSubspaceChartLDF C f G ω) :
    restrictsToPlaneLDF f (planeProverOfSubspaceCharts C G) P := by
  intro s t
  change f.eval (P.embed s t) =
    (planeProverOfSubspaceCharts C G P).eval (planeCoordParam s t)
  have h := hrestrict (planeSubSpParam (m := m) s t)
  rw [hω, subSpPoint_subSpRandOfPlane_planeSubSpParam] at h
  calc
    f.eval (P.embed s t)
        = (G (subSpRandOfPlane C P)).eval
            (spActiveParam (planeSubSpParam (m := m) s t)) := h
    _ = (planeProverOfSubspaceCharts C G P).eval (planeCoordParam s t) := by
      rw [planeProverOfSubspaceCharts_eval]
      simp [spActiveParam]

omit [Fintype F] [DecidableEq F] in
/-- Choice-function form of the preceding statement: if the sampled subspace is the one
chosen for `P`, agreement with the active chart LDF on that subspace gives raw-plane agreement
for the plane prover `planeProverOfSubspaceChartChoice`. -/
theorem restrictsToPlaneLDF_planeProverOfSubspaceChartChoice_of_restrictsToSubspaceChartLDF
    {d m r : ℕ} (C : CommonFlat F d m) (f : LDF F d r)
    (choice : ∀ P : Plane F d, PlaneSubspaceChart C P)
    (G : SubSpRand F d → LDF F (m + 3) r) (P : Plane F d) (ω : SubSpThree F d m)
    (hω : ω.1 = (choice P).V)
    (hrestrict : restrictsToSubspaceChartLDF C f G ω) :
    restrictsToPlaneLDF f (planeProverOfSubspaceChartChoice C choice G) P := by
  intro s t
  let chart := choice P
  let raw : Fin 2 → F := planeCoordParam s t
  let u : Fin (m + 3) → F := fun i => MvPolynomial.eval raw (chart.paramPolyMap i)
  let p : SubSpParam F m := (Fin.appendEquiv m 3).symm u
  have hrestrict_p := hrestrict p
  rw [hω] at hrestrict_p
  have hpoint : subSpPoint C chart.V p.1 p.2 = P.embed s t := by
    have hchart := chart.point_eval raw
    unfold subSpPointAtParam at hchart
    simpa [chart, raw, u, p, planeCoordParam] using hchart
  have hactive : spActiveParam p = u := by
    unfold spActiveParam p u
    exact (Fin.appendEquiv m 3).apply_symm_apply
      (fun i => MvPolynomial.eval raw (chart.paramPolyMap i))
  change f.eval (P.embed s t) =
    (planeProverOfSubspaceChartChoice C choice G P).eval (planeCoordParam s t)
  calc
    f.eval (P.embed s t)
        = f.eval (subSpPoint C chart.V p.1 p.2) := by rw [hpoint]
    _ = (G chart.V).eval (spActiveParam p) := hrestrict_p
    _ = (planeProverOfSubspaceChartChoice C choice G P).eval (planeCoordParam s t) := by
      rw [planeProverOfSubspaceChartChoice_eval]
      rw [hactive]
      congr 1

omit [Fintype F] [DecidableEq F] in
/-- If the choice for `spPlane C ω` selects the sampled subspace and its base active
parameter, the induced plane prover agrees with the sampled chart LDF at the SP test point. -/
theorem planeProverOfSubspaceChartChoice_spBase_of_choice_match
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : ∀ P : Plane F d, PlaneSubspaceChart C P)
    (G : SubSpRand F d → LDF F (m + 3) r) (ω : SubSpThree F d m)
    (hV : (choice (spPlane C ω)).V = ω.1)
    (hbaseParam : (choice (spPlane C ω)).baseParam = subSpThreeParam ω 0) :
    (planeProverOfSubspaceChartChoice C choice G (spPlane C ω)).eval
        (fun _ : Fin 2 => 0) =
      (G ω.1).eval (subSpThreeParam ω 0) := by
  rw [planeProverOfSubspaceChartChoice_eval_zero]
  rw [hV, hbaseParam]

/-- The SP error event for active chart LDFs: the active LDF `G ω.1` agrees with the point
table `a` at the test point, but no `ρ`-permissible ambient LDF restricts to `G ω.1` on the whole
sampled subspace. -/
def spChartErr {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) (ω : SubSpThree F d m) : Prop :=
  (G ω.1).eval (subSpThreeParam ω 0) = a (subSpThreePt C ω 0) ∧
    ¬ ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToSubspaceChartLDF C f G ω

omit [Fintype F] [DecidableEq F] in
/-- If the active chart LDFs are restrictions of ambient LDFs, the chart-restriction
predicate is the ambient subspace-restriction predicate of
`PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete`. -/
theorem restrictsToSubspaceChartLDF_spRestrictLDF_iff {d m r : ℕ}
    (C : CommonFlat F d m) (G : SubSpRand F d → LDF F d r)
    (f : LDF F d r) (ω : SubSpThree F d m) :
    restrictsToSubspaceChartLDF C f (fun V => spRestrictLDF C V (G V)) ω ↔
      restrictsToSubspaceLDF C f (fun ω : SubSpThree F d m => G ω.1) ω := by
  constructor
  · intro h p
    exact (h p).trans (spRestrictLDF_eval_spActiveParam C ω.1 (G ω.1) p)
  · intro h p
    exact (h p).trans (spRestrictLDF_eval_spActiveParam C ω.1 (G ω.1) p).symm

omit [Fintype F] [DecidableEq F] in
/-- A full chart restriction gives agreement at each of the three query parameters of a
`SubSpThree` local reader. -/
theorem restrictsToSubspaceChartLDF_subSpThreeParam {d m r : ℕ}
    (C : CommonFlat F d m) (f : LDF F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (ω : SubSpThree F d m)
    (h : restrictsToSubspaceChartLDF C f G ω) :
    ∀ i : Fin 3, f.eval (subSpThreePt C ω i) = (G ω.1).eval (subSpThreeParam ω i) := by
  intro i
  fin_cases i
  · exact h ω.2.1
  · exact h ω.2.2.1
  · exact h ω.2.2.2

omit [DecidableEq F] in
/-- For active chart LDFs induced by ambient subspace-indexed LDFs, `spChartErr` is the event
`spErr`. -/
theorem spChartErr_spRestrictLDF_iff_spErr {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F d r) (ρ : ℝ) (ω : SubSpThree F d m) :
    spChartErr C a (fun V => spRestrictLDF C V (G V)) ρ ω ↔
      spErr C a (fun ω : SubSpThree F d m => G ω.1) ρ ω := by
  constructor
  · rintro ⟨hbase, hno⟩
    refine ⟨?_, ?_⟩
    · exact (spRestrictLDF_eval_subSpThreeParam C ω (G ω.1) 0).symm.trans hbase
    · rintro ⟨f, hperm, hrestrict⟩
      apply hno
      exact ⟨f, hperm,
        (restrictsToSubspaceChartLDF_spRestrictLDF_iff C G f ω).mpr hrestrict⟩
  · rintro ⟨hbase, hno⟩
    refine ⟨?_, ?_⟩
    · exact (spRestrictLDF_eval_subSpThreeParam C ω (G ω.1) 0).trans hbase
    · rintro ⟨f, hperm, hrestrict⟩
      apply hno
      exact ⟨f, hperm,
        (restrictsToSubspaceChartLDF_spRestrictLDF_iff C G f ω).mp hrestrict⟩

/-! ### The `Err₁`/`Err₂` split of Claim 4.16 for active chart LDFs -/

/-- Chart `Err₂` relative to a plane prover `prv`: the chart error `spChartErr` holds but the
plane event `spErr1plane` at the sampled plane does not. The active-chart version of
`spErr2`. -/
def spChartErr2 {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (ω : SubSpThree F d m) : Prop :=
  spChartErr C a G ρ ω ∧ ¬ spErr1plane d r a prv ρ (spPlane C ω)

instance {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    DecidablePred (spChartErr2 C a prv G ρ) := fun _ => Classical.dec _

omit [DecidableEq F] in
/-- The chart error is contained in `Err₁ ∪ Err₂`, as in the proof of Claim 4.16. -/
theorem spChartErr_sub {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (ω : SubSpThree F d m) :
    spChartErr C a G ρ ω →
      spErr1plane d r a prv ρ (spPlane C ω) ∨ spChartErr2 C a prv G ρ ω := by
  intro hErr
  by_cases h1 : spErr1plane d r a prv ρ (spPlane C ω)
  · exact Or.inl h1
  · exact Or.inr ⟨hErr, h1⟩

/-- Per-sample chart `Err₁`: the active chart LDF agrees with the point table at the test
point, but no permissible ambient LDF restricts to the per-sample plane restriction `g^U|_P` on
the sampled plane. This is the paper's `Err₁` with `P` the plane sampled inside `U`, before the
distribution is changed to a random plane assignment. -/
def spChartErr1Sample {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) (ω : SubSpThree F d m) : Prop :=
  (G ω.1).eval (subSpThreeParam ω 0) = a (subSpThreePt C ω 0) ∧
    ¬ ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧
        restrictsToPlaneLDF f
          (fun _ => spPlaneSamplePlaneLDF (F := F) C G ω) (spPlane C ω)

/-- The global LDF `f` restricts to the plane LDF `g` on the raw plane `P`. -/
def restrictsToPlaneLocalLDF {d r : ℕ} (f : LDF F d r) (g : LDF F 2 r)
    (P : Plane F d) : Prop :=
  ∀ s t : F, f.eval (P.embed s t) = g.eval (planeCoordParam s t)

/-- `Err₁` for one plane LDF `g` on one raw plane `P`: `g` agrees with the point table at
the base of `P`, but no `ρ`-permissible LDF restricts to `g` on `P`. It is `spErr1plane` with
the plane prover evaluated at `P`. -/
def spErr1planeLocal (d r : ℕ) (a : (Fin d → F) → F) (ρ : ℝ)
    (P : Plane F d) (g : LDF F 2 r) : Prop :=
  g.eval (fun _ : Fin 2 => 0) = a P.base ∧
    ¬ ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToPlaneLocalLDF f g P

/-- `Err₁` at the raw coordinate `u` for one plane LDF `g` on one raw plane `P`: `g` agrees
with the point table at the point of `P` with coordinate `u`, but no `ρ`-permissible LDF restricts
to `g` on `P`. This is the event of Claim 4.12 for the random plane assignment
`g^P := g^U|_P`, at a fixed plane and point. -/
def spErr1planeAtLocal (d r : ℕ) (a : (Fin d → F) → F) (ρ : ℝ)
    (P : Plane F d) (g : LDF F 2 r) (u : Fin 2 → F) : Prop :=
  g.eval u = a (P.embed (u 0) (u 1)) ∧
    ¬ ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToPlaneLocalLDF f g P

omit [Fintype F] [DecidableEq F] in
/-- Re-centering the raw chart of `P` preserves local restriction, provided the plane LDF is
translated accordingly. -/
theorem restrictsToPlaneLocalLDF_recenter_iff_of_eval_translate {d r : ℕ}
    (f : LDF F d r) (g g' : LDF F 2 r) (P : Plane F d) (st : Fin 2 → F)
    (htranslate : ∀ u : Fin 2 → F,
      g'.eval u = g.eval (fun i => st i + u i)) :
    restrictsToPlaneLocalLDF f g' (P.recenter st) ↔
      restrictsToPlaneLocalLDF f g P := by
  constructor
  · intro h s t
    let uv : Fin 2 → F := fun i => if i = 0 then s - st 0 else t - st 1
    have huv_eta : planeCoordParam (uv 0) (uv 1) = uv :=
      planeCoordParam_eta uv
    have hembed :
        (P.recenter st).embed (uv 0) (uv 1) = P.embed s t := by
      rw [Plane.recenter_embed]
      congr 1
      · simp [uv]
      · simp [uv]
    have hcoord :
        (fun i : Fin 2 => st i + uv i) = planeCoordParam s t := by
      funext i
      fin_cases i <;> simp [uv, planeCoordParam]
    calc
      f.eval (P.embed s t)
          = f.eval ((P.recenter st).embed (uv 0) (uv 1)) := by rw [hembed]
      _ = g'.eval (planeCoordParam (uv 0) (uv 1)) := h (uv 0) (uv 1)
      _ = g'.eval uv := by rw [huv_eta]
      _ = g.eval (fun i => st i + uv i) := htranslate uv
      _ = g.eval (planeCoordParam s t) := by rw [hcoord]
  · intro h s t
    let uv : Fin 2 → F := planeCoordParam s t
    have hembed :
        (P.recenter st).embed s t = P.embed (st 0 + s) (st 1 + t) := by
      have hrec := Plane.recenter_embed P st uv
      simpa [uv, planeCoordParam] using hrec
    have hcoord :
        (fun i : Fin 2 => st i + uv i) = planeCoordParam (st 0 + s) (st 1 + t) := by
      funext i
      fin_cases i <;> simp [uv, planeCoordParam]
    calc
      f.eval ((P.recenter st).embed s t)
          = f.eval (P.embed (st 0 + s) (st 1 + t)) := by rw [hembed]
      _ = g.eval (planeCoordParam (st 0 + s) (st 1 + t)) :=
          h (st 0 + s) (st 1 + t)
      _ = g.eval (fun i => st i + uv i) := by rw [hcoord]
      _ = g'.eval uv := (htranslate uv).symm
      _ = g'.eval (planeCoordParam s t) := rfl

omit [Fintype F] [DecidableEq F] in
/-- Invertible affine raw-coordinate changes preserve the local restriction predicate when the
plane LDF is precomposed with the same affine map. -/
theorem restrictsToPlaneLocalLDF_rawCoordAffineImage_iff_of_eval_comp {d r : ℕ}
    (f : LDF F d r) (g g' : LDF F 2 r) (P : Plane F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F)
    (hcomp : ∀ u : Fin 2 → F,
      g'.eval u = g.eval (fun i => st i + (φ u) i)) :
    restrictsToPlaneLocalLDF f g' (P.rawCoordAffineImage φ st) ↔
      restrictsToPlaneLocalLDF f g P := by
  constructor
  · intro h s t
    let old : Fin 2 → F := planeCoordParam s t
    let uv : Fin 2 → F := φ.symm (fun i => old i - st i)
    have huv_eta : planeCoordParam (uv 0) (uv 1) = uv :=
      planeCoordParam_eta uv
    have hcoord :
        (fun i : Fin 2 => st i + (φ uv) i) = old := by
      funext i
      simp [uv, old]
    have hcoord0 : st 0 + (φ uv) 0 = s := by
      simpa [old, planeCoordParam] using congrFun hcoord 0
    have hcoord1 : st 1 + (φ uv) 1 = t := by
      simpa [old, planeCoordParam] using congrFun hcoord 1
    have hembed :
        (P.rawCoordAffineImage φ st).embed (uv 0) (uv 1) = P.embed s t := by
      rw [Plane.rawCoordAffineImage_embed, hcoord0, hcoord1]
    calc
      f.eval (P.embed s t)
          = f.eval ((P.rawCoordAffineImage φ st).embed (uv 0) (uv 1)) := by
              rw [hembed]
      _ = g'.eval (planeCoordParam (uv 0) (uv 1)) := h (uv 0) (uv 1)
      _ = g'.eval uv := by rw [huv_eta]
      _ = g.eval (fun i => st i + (φ uv) i) := hcomp uv
      _ = g.eval old := by rw [hcoord]
      _ = g.eval (planeCoordParam s t) := rfl
  · intro h s t
    let uv : Fin 2 → F := planeCoordParam s t
    have hembed :
        (P.rawCoordAffineImage φ st).embed s t =
          P.embed (st 0 + (φ uv) 0) (st 1 + (φ uv) 1) := by
      have hraw := Plane.rawCoordAffineImage_embed P φ st uv
      simpa [uv, planeCoordParam] using hraw
    have hcoord :
        (fun i : Fin 2 => st i + (φ uv) i) =
          planeCoordParam (st 0 + (φ uv) 0) (st 1 + (φ uv) 1) := by
      funext i
      fin_cases i <;> simp [planeCoordParam]
    calc
      f.eval ((P.rawCoordAffineImage φ st).embed s t)
          = f.eval (P.embed (st 0 + (φ uv) 0) (st 1 + (φ uv) 1)) := by
              rw [hembed]
      _ = g.eval (planeCoordParam (st 0 + (φ uv) 0) (st 1 + (φ uv) 1)) :=
          h (st 0 + (φ uv) 0) (st 1 + (φ uv) 1)
      _ = g.eval (fun i => st i + (φ uv) i) := by rw [hcoord]
      _ = g'.eval uv := (hcomp uv).symm
      _ = g'.eval (planeCoordParam s t) := rfl

omit [DecidableEq F] in
/-- Base-point `Err₁` for an affine-reparametrized raw chart is random-point `Err₁` for the
original chart at the corresponding coordinate. -/
theorem spErr1planeLocal_rawCoordAffineImage_iff_spErr1planeAtLocal {d r : ℕ}
    (a : (Fin d → F) → F) (ρ : ℝ) (P : Plane F d) (g g' : LDF F 2 r)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F)
    (hcomp : ∀ u : Fin 2 → F,
      g'.eval u = g.eval (fun i => st i + (φ u) i)) :
    spErr1planeLocal d r a ρ (P.rawCoordAffineImage φ st) g' ↔
      spErr1planeAtLocal d r a ρ P g st := by
  constructor
  · rintro ⟨haccept, hno⟩
    refine ⟨?_, ?_⟩
    · have hzero : (fun i : Fin 2 => st i + (φ (0 : Fin 2 → F)) i) = st := by
        funext i
        simp
      calc
        g.eval st = g'.eval (0 : Fin 2 → F) := by rw [hcomp (0 : Fin 2 → F), hzero]
        _ = a (P.rawCoordAffineImage φ st).base := haccept
        _ = a (P.embed (st 0) (st 1)) := rfl
    · rintro ⟨f, hfρ, hrestrict⟩
      exact hno ⟨f, hfρ,
        (restrictsToPlaneLocalLDF_rawCoordAffineImage_iff_of_eval_comp
          f g g' P φ st hcomp).2 hrestrict⟩
  · rintro ⟨haccept, hno⟩
    refine ⟨?_, ?_⟩
    · have hzero : (fun i : Fin 2 => st i + (φ (0 : Fin 2 → F)) i) = st := by
        funext i
        simp
      calc
        g'.eval (0 : Fin 2 → F)
            = g.eval (fun i => st i + (φ (0 : Fin 2 → F)) i) := hcomp (0 : Fin 2 → F)
        _ = g.eval st := by rw [hzero]
        _ = a (P.embed (st 0) (st 1)) := haccept
        _ = a (P.rawCoordAffineImage φ st).base := rfl
    · rintro ⟨f, hfρ, hrestrict⟩
      exact hno ⟨f, hfρ,
        (restrictsToPlaneLocalLDF_rawCoordAffineImage_iff_of_eval_comp
          f g g' P φ st hcomp).1 hrestrict⟩

omit [DecidableEq F] in
/-- `spErr1plane` at `P` is `spErr1planeLocal` for the plane LDF `prv P`. -/
theorem spErr1plane_iff_spErr1planeLocal {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ) (P : Plane F d) :
    spErr1plane d r a prv ρ P ↔ spErr1planeLocal d r a ρ P (prv P) := by
  unfold spErr1plane spErr1planeLocal restrictsToPlaneLDF restrictsToPlaneLocalLDF
    planeCoordParam
  rfl

omit [DecidableEq F] in
/-- The random-point event `spErr1planeAt` at `P` is `spErr1planeAtLocal` for the plane LDF
`prv P`. -/
theorem spErr1planeAt_iff_spErr1planeAtLocal {d r : ℕ}
    (a : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ)
    (P : Plane F d) (u : Fin 2 → F) :
    spErr1planeAt d r a prv ρ P u ↔
      spErr1planeAtLocal d r a ρ P (prv P) u := by
  unfold spErr1planeAt spErr1planeAtLocal restrictsToPlaneLDF restrictsToPlaneLocalLDF
    planeCoordParam
  rfl

/-- On the raw chart of a Raz–Safra plane `S`, restricting a global LDF to the plane LDF
selected by a fiber choice is Raz–Safra restriction to the entry of `rs97PlaneSetLine420Table`
at `S`. -/
theorem restrictsToPlaneLocalLDF_rs97PlaneSetRawChart_iff_restrictsTo_line420
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (f : LDF F d r) (S : RazSafra.RS97PlaneSet F d) :
    restrictsToPlaneLocalLDF f
        (spPlaneSamplePlaneLDF (F := F) C G (choice S).1)
        (rs97PlaneSetRawChart (F := F) S) ↔
      S.restrictsTo (rs97PlaneSetLine420Table C choice G)
        (ldfEquivEncoding F d r f) := by
  constructor
  · intro h u
    calc
      MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt u) f.poly
          = f.eval ((rs97PlaneSetRawChart (F := F) S).embed (u 0) (u 1)) := by
            rw [rs97PlaneSetRawChart_embed S u]
            rfl
      _ = (spPlaneSamplePlaneLDF (F := F) C G (choice S).1).eval
            (planeCoordParam (u 0) (u 1)) := h (u 0) (u 1)
      _ = MvPolynomial.eval u (rs97PlaneSetLine420Table C choice G S) := by
            rw [planeCoordParam_eta u]
            exact (rs97PlaneSetLine420Table_eval C choice G S u).symm
  · intro h s t
    have hu := h (planeCoordParam s t)
    calc
      f.eval ((rs97PlaneSetRawChart (F := F) S).embed s t)
          = MvPolynomial.eval ((S.chart : RazSafra.AffPlane F d).pointAt
              (planeCoordParam s t)) f.poly := by
            rw [← rs97PlaneSetRawChart_embed S (planeCoordParam s t)]
            rfl
      _ = MvPolynomial.eval (planeCoordParam s t)
            (rs97PlaneSetLine420Table C choice G S) := hu
      _ = (spPlaneSamplePlaneLDF (F := F) C G (choice S).1).eval
            (planeCoordParam s t) := rs97PlaneSetLine420Table_eval C choice G S
            (planeCoordParam s t)

/-- The event `rs97SpErr1PlanePointTable` for `rs97PlaneSetLine420Table` over
`RS97PlaneSet × F²` is the random-point local `Err₁` event for the raw chart of the plane and the
selected sample's plane restriction. -/
theorem rs97SpErr1PlanePointTable_line420_iff_spErr1planeAtLocal
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F)) :
    rs97SpErr1PlanePointTable d r a (rs97PlaneSetLine420Table C choice G) ρ sample ↔
      spErr1planeAtLocal d r a ρ
        (rs97PlaneSetRawChart (F := F) sample.1)
        (spPlaneSamplePlaneLDF (F := F) C G (choice sample.1).1)
        sample.2 := by
  rcases sample with ⟨S, u⟩
  have haccept :
      RazSafra.rs97PlaneSetPlanePointAccepts a (rs97PlaneSetLine420Table C choice G)
          (S, u) ↔
        (spPlaneSamplePlaneLDF (F := F) C G (choice S).1).eval u =
          a ((rs97PlaneSetRawChart (F := F) S).embed (u 0) (u 1)) := by
    unfold RazSafra.rs97PlaneSetPlanePointAccepts
    rw [rs97PlaneSetLine420Table_eval C choice G S u,
      rs97PlaneSetRawChart_embed S u]
  have hrestrict :
      (∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
          S.restrictsTo (rs97PlaneSetLine420Table C choice G)
            (ldfEquivEncoding F d r f)) ↔
        ∃ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f ∧
          restrictsToPlaneLocalLDF f
            (spPlaneSamplePlaneLDF (F := F) C G (choice S).1)
            (rs97PlaneSetRawChart (F := F) S) := by
    constructor
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (restrictsToPlaneLocalLDF_rs97PlaneSetRawChart_iff_restrictsTo_line420
          C choice G f S).2 hfrest⟩
    · rintro ⟨f, hfρ, hfrest⟩
      exact ⟨f, hfρ,
        (restrictsToPlaneLocalLDF_rs97PlaneSetRawChart_iff_restrictsTo_line420
          C choice G f S).1 hfrest⟩
  simp [rs97SpErr1PlanePointTable, spErr1planeAtLocal, haccept, hrestrict]

/-- Probability-level form of
`rs97SpErr1PlanePointTable_line420_iff_spErr1planeAtLocal`. -/
theorem rs97SpErr1PlanePointTable_line420_eventProb_eq_spErr1planeAtLocal
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          rs97SpErr1PlanePointTable d r a (rs97PlaneSetLine420Table C choice G) ρ
            sample) =
      Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) sample.1)
            (spPlaneSamplePlaneLDF (F := F) C G (choice sample.1).1)
            sample.2) := by
  refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
  intro sample
  exact rs97SpErr1PlanePointTable_line420_iff_spErr1planeAtLocal C choice G a ρ sample

/-- Pulling the local event over `RS97PlaneSet × F²` back along the quotient map from
independent raw plane-points preserves its probability. -/
theorem rs97Line420_spErr1planeAtLocal_rawIndepPullback_eventProb_eq
    {d m r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          let sample := rawIndepPlanePointToRS97AllDim raw
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) sample.1)
            (spPlaneSamplePlaneLDF (F := F) C G (choice sample.1).1)
            sample.2) =
      Probability.eventProb
        (fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) sample.1)
            (spPlaneSamplePlaneLDF (F := F) C G (choice sample.1).1)
            sample.2) := by
  exact rawIndepPlanePointToRS97AllDim_eventProb_eq
    (F := F)
    (E := fun sample : RazSafra.RS97PlaneSet F d × (Fin 2 → F) =>
      spErr1planeAtLocal d r a ρ
        (rs97PlaneSetRawChart (F := F) sample.1)
        (spPlaneSamplePlaneLDF (F := F) C G (choice sample.1).1)
        sample.2)

/-- Seeded, random-fiber-choice version of
`rs97Line420_spErr1planeAtLocal_rawIndepPullback_eventProb_eq`. -/
theorem rs97Line420_spErr1planeAtLocal_seeded_rawIndepPullback_eventProb_eq
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (C : CommonFlat F d m)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (fun sample :
          (Ξ × rs97PlaneSetFiberChoice (F := F) C) ×
            RawIndepPlanePointSampleAllDim (F := F) d =>
          let planePoint := rawIndepPlanePointToRS97AllDim sample.2
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) planePoint.1)
            (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1)
              (sample.1.2 planePoint.1).1)
            planePoint.2) =
      Probability.eventProb
        (fun sample :
          (Ξ × rs97PlaneSetFiberChoice (F := F) C) ×
            (RazSafra.RS97PlaneSet F d × (Fin 2 → F)) =>
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) sample.2.1)
            (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1)
              (sample.1.2 sample.2.1).1)
            sample.2.2) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro seed
  exact rs97Line420_spErr1planeAtLocal_rawIndepPullback_eventProb_eq
    C (seed.2) (G seed.1) a ρ

/--
The local `Err₁` event of a fiber choice over Raz–Safra planes, pulled back to raw plane-points
`Plane × F²`. A degenerate raw plane never satisfies it; on an independent raw plane it is
evaluated through the quotient map `rawIndepPlanePointToRS97AllDim`.
-/
def rs97Line420RawPlanePointPullbackErr1Local {d m r : ℕ}
    (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (sample : Plane F d × (Fin 2 → F)) : Prop :=
  ∃ hP : sample.1.indep,
    let planePoint := rawIndepPlanePointToRS97AllDim (F := F) ⟨sample, hP⟩
    spErr1planeAtLocal d r a ρ
      (rs97PlaneSetRawChart (F := F) planePoint.1)
      (spPlaneSamplePlaneLDF (F := F) C G (choice planePoint.1).1)
      planePoint.2

/-- On an independent raw plane-point, `rs97Line420RawPlanePointPullbackErr1Local` is the
local event evaluated at the image of the quotient map. -/
theorem rs97Line420RawPlanePointPullbackErr1Local_coe_iff {d m r : ℕ}
    (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (raw : RawIndepPlanePointSampleAllDim (F := F) d) :
    rs97Line420RawPlanePointPullbackErr1Local C choice G a ρ raw.1 ↔
      (let planePoint := rawIndepPlanePointToRS97AllDim raw
       spErr1planeAtLocal d r a ρ
        (rs97PlaneSetRawChart (F := F) planePoint.1)
        (spPlaneSamplePlaneLDF (F := F) C G (choice planePoint.1).1)
        planePoint.2) := by
  unfold rs97Line420RawPlanePointPullbackErr1Local
  constructor
  · rintro ⟨hP, hlocal⟩
    have hraw :
        (⟨raw.1, hP⟩ : RawIndepPlanePointSampleAllDim (F := F) d) = raw :=
      Subtype.ext rfl
    simpa [hraw] using hlocal
  · intro hlocal
    exact ⟨raw.2, by
      simpa using hlocal⟩

/-- `rs97Line420RawPlanePointPullbackErr1Local` on an affine reparametrization of the raw
chart of `S` is the local event for the raw chart of `S` at the coordinate `st + φ u`. -/
theorem rs97Line420RawPlanePointPullbackErr1Local_rawCoordAffineImage_rs97PlaneSetRawChart_iff
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (S : RazSafra.RS97PlaneSet F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    rs97Line420RawPlanePointPullbackErr1Local C choice G a ρ
        ((rs97PlaneSetRawChart (F := F) S).rawCoordAffineImage φ st, u) ↔
      spErr1planeAtLocal d r a ρ
        (rs97PlaneSetRawChart (F := F) S)
        (spPlaneSamplePlaneLDF (F := F) C G (choice S).1)
        (fun i => st i + (φ u) i) := by
  classical
  let P : Plane F d := rs97PlaneSetRawChart (F := F) S
  let hP : P.indep := rs97PlaneSetRawChart_indep (F := F) S
  let hP' : (P.rawCoordAffineImage φ st).indep :=
    Plane.rawCoordAffineImage_indep P φ st hP
  have hread :
      rawIndepPlanePointToRS97AllDim
          (F := F) ⟨(P.rawCoordAffineImage φ st, u), hP'⟩ =
        (S, fun i => st i + (φ u) i) :=
    rawIndepPlanePointToRS97AllDim_rawCoordAffineImage_rs97PlaneSetRawChart
      (F := F) S φ st u
  constructor
  · rintro ⟨hQ, hlocal⟩
    have hsample :
        (⟨(P.rawCoordAffineImage φ st, u), hQ⟩ :
          RawIndepPlanePointSampleAllDim (F := F) d) =
          ⟨(P.rawCoordAffineImage φ st, u), hP'⟩ :=
      Subtype.ext rfl
    have hreadQ :
        rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(P.rawCoordAffineImage φ st, u), hQ⟩ =
          (S, fun i => st i + (φ u) i) := by
      rw [hsample]
      exact hread
    have hreadQ_fst :
        (rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(P.rawCoordAffineImage φ st, u), hQ⟩).1 = S :=
      congrArg Prod.fst hreadQ
    have hreadQ_snd :
        (rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(P.rawCoordAffineImage φ st, u), hQ⟩).2 =
          (fun i => st i + (φ u) i) :=
      congrArg Prod.snd hreadQ
    change
      spErr1planeAtLocal d r a ρ
        (rs97PlaneSetRawChart (F := F)
          (rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(P.rawCoordAffineImage φ st, u), hQ⟩).1)
        (spPlaneSamplePlaneLDF (F := F) C G
          (choice
            (rawIndepPlanePointToRS97AllDim
              (F := F) ⟨(P.rawCoordAffineImage φ st, u), hQ⟩).1).1)
        (rawIndepPlanePointToRS97AllDim
          (F := F) ⟨(P.rawCoordAffineImage φ st, u), hQ⟩).2 at hlocal
    rw [hreadQ_fst] at hlocal
    rw [hreadQ_snd] at hlocal
    simpa [P] using hlocal
  · intro hlocal
    refine ⟨hP', ?_⟩
    have hread_fst :
        (rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(P.rawCoordAffineImage φ st, u), hP'⟩).1 = S :=
      congrArg Prod.fst hread
    have hread_snd :
        (rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(P.rawCoordAffineImage φ st, u), hP'⟩).2 =
          (fun i => st i + (φ u) i) :=
      congrArg Prod.snd hread
    change
      spErr1planeAtLocal d r a ρ
        (rs97PlaneSetRawChart (F := F)
          (rawIndepPlanePointToRS97AllDim
            (F := F) ⟨(P.rawCoordAffineImage φ st, u), hP'⟩).1)
        (spPlaneSamplePlaneLDF (F := F) C G
          (choice
            (rawIndepPlanePointToRS97AllDim
              (F := F) ⟨(P.rawCoordAffineImage φ st, u), hP'⟩).1).1)
        (rawIndepPlanePointToRS97AllDim
          (F := F) ⟨(P.rawCoordAffineImage φ st, u), hP'⟩).2
    rw [hread_fst]
    rw [hread_snd]
    simpa [P] using hlocal

/-- The probability of `rs97Line420RawPlanePointPullbackErr1Local` over `Plane × F²` is at most
the probability of the pulled-back event over independent raw plane-points: degenerate raw
planes, discarded in the Claim 4.16 change of distribution, contribute nothing. -/
theorem rs97Line420RawPlanePointPullbackErr1Local_eventProb_le_rawIndepPullback
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb
        (fun sample : Plane F d × (Fin 2 → F) =>
          rs97Line420RawPlanePointPullbackErr1Local C choice G a ρ sample) ≤
      Probability.eventProb
        (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          let planePoint := rawIndepPlanePointToRS97AllDim raw
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) planePoint.1)
            (spPlaneSamplePlaneLDF (F := F) C G (choice planePoint.1).1)
            planePoint.2) := by
  classical
  let E : Plane F d × (Fin 2 → F) → Prop :=
    rs97Line420RawPlanePointPullbackErr1Local C choice G a ρ
  have hsubset :
      ∀ sample : Plane F d × (Fin 2 → F), E sample → sample.1.indep ∧ E sample := by
    intro sample hsample
    rcases hsample with ⟨hP, hlocal⟩
    exact ⟨hP, ⟨hP, hlocal⟩⟩
  have hbranch :
      Probability.eventProb E ≤
        Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) :=
    Probability.eventProb_mono hsubset
  have hraw :
      Probability.eventProb (fun sample : Plane F d × (Fin 2 → F) =>
          sample.1.indep ∧ E sample) ≤
        Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          E raw.1) :=
    planePoint_indep_eventProb_le_rawIndep_eventProb_allDim (F := F) E
  have heq :
      Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          E raw.1) =
        Probability.eventProb
          (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
            let planePoint := rawIndepPlanePointToRS97AllDim raw
            spErr1planeAtLocal d r a ρ
              (rs97PlaneSetRawChart (F := F) planePoint.1)
              (spPlaneSamplePlaneLDF (F := F) C G (choice planePoint.1).1)
              planePoint.2) := by
    refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
    intro raw
    exact rs97Line420RawPlanePointPullbackErr1Local_coe_iff C choice G a ρ raw
  exact hbranch.trans (hraw.trans_eq heq)

omit [DecidableEq F] in
/-- Per-sample chart `Err₁` is the local one-plane `Err₁` event for the per-sample
restriction `g^U|_P`. -/
theorem spChartErr1Sample_iff_spErr1planeLocal_sample {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) (ω : SubSpThree F d m) :
    spChartErr1Sample C a G ρ ω ↔
      spErr1planeLocal d r a ρ (spPlane C ω)
        (spPlaneSamplePlaneLDF (F := F) C G ω) := by
  constructor
  · rintro ⟨hbase, hno⟩
    refine ⟨?_, ?_⟩
    · rw [spPlaneSamplePlaneLDF_eval_zero C G ω]
      change (G ω.1).eval (subSpThreeParam ω 0) = a (subSpThreePt C ω 0)
      exact hbase
    · rintro ⟨f, hf, hlocal⟩
      exact hno ⟨f, hf, by
        intro s t
        change
          f.eval ((spPlane C ω).embed s t) =
            (spPlaneSamplePlaneLDF (F := F) C G ω).eval (planeCoordParam s t)
        exact hlocal s t⟩
  · rintro ⟨hbase, hno⟩
    refine ⟨?_, ?_⟩
    · rw [spPlaneSamplePlaneLDF_eval_zero C G ω] at hbase
      change (G ω.1).eval (subSpThreeParam ω 0) = a (subSpThreePt C ω 0) at hbase
      exact hbase
    · rintro ⟨f, hf, hplane⟩
      exact hno ⟨f, hf, by
        intro s t
        change
          f.eval ((spPlane C ω).embed s t) =
            (spPlaneSamplePlaneLDF (F := F) C G ω).eval
              (fun i : Fin 2 => if i = 0 then s else t)
        exact hplane s t⟩

omit [DecidableEq F] in
/-- Event-probability form of
`spChartErr1Sample_iff_spErr1planeLocal_sample`. -/
theorem spChartErr1Sample_eventProb_eq_spErr1planeLocal_sample {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr1Sample C a G ρ ω) =
      Probability.eventProb (fun ω : SubSpThree F d m =>
        spErr1planeLocal d r a ρ (spPlane C ω)
          (spPlaneSamplePlaneLDF (F := F) C G ω)) := by
  rw [show (fun ω : SubSpThree F d m => spChartErr1Sample C a G ρ ω) =
      (fun ω : SubSpThree F d m =>
        spErr1planeLocal d r a ρ (spPlane C ω)
          (spPlaneSamplePlaneLDF (F := F) C G ω)) from
        funext (fun ω =>
          propext (spChartErr1Sample_iff_spErr1planeLocal_sample C a G ρ ω))]

/-- The local `Err₁` event for the plane restriction `g^U|_P` of one sample in the SP fiber
over `P`. -/
def spPlaneFiberErr1Local {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) (P : Plane F d) (fiber : spPlaneFiberSample (F := F) C P) : Prop :=
  spErr1planeLocal d r a ρ P (spPlaneSamplePlaneLDF (F := F) C G fiber.1)

omit [Fintype F] [DecidableEq F] in
/-- Re-centering a fiber sample transports local plane restriction by translating the raw
plane coordinates. -/
theorem restrictsToPlaneLocalLDF_spPlaneFiberRecenterSample_iff {d m r : ℕ}
    (C : CommonFlat F d m) (f : LDF F d r)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (P : Plane F d) (st : Fin 2 → F)
    (fiber : spPlaneFiberSample (F := F) C P) :
    restrictsToPlaneLocalLDF f
        (spPlaneSamplePlaneLDF (F := F) C G
          (spPlaneFiberRecenterSample (F := F) C P st fiber).1)
        (P.recenter st) ↔
      restrictsToPlaneLocalLDF f
        (spPlaneSamplePlaneLDF (F := F) C G fiber.1) P :=
  restrictsToPlaneLocalLDF_recenter_iff_of_eval_translate f
    (spPlaneSamplePlaneLDF (F := F) C G fiber.1)
    (spPlaneSamplePlaneLDF (F := F) C G
      (spPlaneFiberRecenterSample (F := F) C P st fiber).1)
    P st
    (by
      intro u
      exact spPlaneSamplePlaneLDF_spPlaneRecenterSample_eval C G fiber.1 st u)

omit [DecidableEq F] in
/-- Base-point `Err₁` for a re-centered fiber sample is random-point `Err₁` for the original
fiber sample. -/
theorem spPlaneFiberErr1Local_recenterSample_iff_spErr1planeAtLocal {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (P : Plane F d) (st : Fin 2 → F)
    (fiber : spPlaneFiberSample (F := F) C P) :
    spPlaneFiberErr1Local C a G ρ (P.recenter st)
        (spPlaneFiberRecenterSample (F := F) C P st fiber) ↔
      spErr1planeAtLocal d r a ρ P
        (spPlaneSamplePlaneLDF (F := F) C G fiber.1) st := by
  constructor
  · rintro ⟨haccept, hno⟩
    refine ⟨?_, ?_⟩
    · have haccept' := haccept
      change (spPlaneSamplePlaneLDF (F := F) C G
          (spPlaneRecenterSample (F := F) fiber.1 st)).eval (fun _ : Fin 2 => 0) =
        a (P.recenter st).base at haccept'
      rw [spPlaneSamplePlaneLDF_spPlaneRecenterSample_eval] at haccept'
      simpa using haccept'
    · rintro ⟨f, hfρ, hrestrict⟩
      exact hno ⟨f, hfρ,
        (restrictsToPlaneLocalLDF_spPlaneFiberRecenterSample_iff
          C f G P st fiber).2 hrestrict⟩
  · rintro ⟨haccept, hno⟩
    refine ⟨?_, ?_⟩
    · change (spPlaneSamplePlaneLDF (F := F) C G
          (spPlaneRecenterSample (F := F) fiber.1 st)).eval (fun _ : Fin 2 => 0) =
        a (P.recenter st).base
      rw [spPlaneSamplePlaneLDF_spPlaneRecenterSample_eval]
      simpa using haccept
    · rintro ⟨f, hfρ, hrestrict⟩
      exact hno ⟨f, hfρ,
        (restrictsToPlaneLocalLDF_spPlaneFiberRecenterSample_iff
          C f G P st fiber).1 hrestrict⟩

omit [Fintype F] [DecidableEq F] in
/-- An affine raw-chart change of a fiber sample transports local plane restriction by
precomposing with the raw affine coordinate map. -/
theorem restrictsToPlaneLocalLDF_spPlaneFiberRawCoordAffineSample_iff {d m r : ℕ}
    (C : CommonFlat F d m) (f : LDF F d r)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (P : Plane F d) (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F))
    (st : Fin 2 → F) (fiber : spPlaneFiberSample (F := F) C P) :
    restrictsToPlaneLocalLDF f
        (spPlaneSamplePlaneLDF (F := F) C G
          (spPlaneFiberRawCoordAffineSample (F := F) C P φ st fiber).1)
        (P.rawCoordAffineImage φ st) ↔
      restrictsToPlaneLocalLDF f
        (spPlaneSamplePlaneLDF (F := F) C G fiber.1) P :=
  restrictsToPlaneLocalLDF_rawCoordAffineImage_iff_of_eval_comp f
    (spPlaneSamplePlaneLDF (F := F) C G fiber.1)
    (spPlaneSamplePlaneLDF (F := F) C G
      (spPlaneFiberRawCoordAffineSample (F := F) C P φ st fiber).1)
    P φ st
    (by
      intro u
      exact spPlaneSamplePlaneLDF_spPlaneRawCoordAffineSample_eval C G fiber.1 φ st u)

omit [DecidableEq F] in
/-- Base-point `Err₁` for an affine-reparametrized fiber sample is random-point `Err₁` for
the original fiber sample. -/
theorem spPlaneFiberErr1Local_rawCoordAffineSample_iff_spErr1planeAtLocal {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (P : Plane F d) (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F))
    (st : Fin 2 → F) (fiber : spPlaneFiberSample (F := F) C P) :
    spPlaneFiberErr1Local C a G ρ (P.rawCoordAffineImage φ st)
        (spPlaneFiberRawCoordAffineSample (F := F) C P φ st fiber) ↔
      spErr1planeAtLocal d r a ρ P
        (spPlaneSamplePlaneLDF (F := F) C G fiber.1) st := by
  exact spErr1planeLocal_rawCoordAffineImage_iff_spErr1planeAtLocal a ρ P
    (spPlaneSamplePlaneLDF (F := F) C G fiber.1)
    (spPlaneSamplePlaneLDF (F := F) C G
      (spPlaneFiberRawCoordAffineSample (F := F) C P φ st fiber).1)
    φ st
    (by
      intro u
      exact spPlaneSamplePlaneLDF_spPlaneRawCoordAffineSample_eval C G fiber.1 φ st u)

/-- On an affine reparametrization of the raw chart of `S`, the event
`rs97Line420RawPlanePointPullbackErr1Local` is the fiber-local base-point `Err₁` event, after
transporting the selected sample over `S` by the same affine raw-coordinate change.

The random point `st + φ u` of the canonical chart becomes the base point of the shifted raw
chart, and the selected containing subspace is transported with the chart. -/
theorem rs97Line420RawPlanePointPullbackErr1Local_rawCoordAffineImage_rs97PlaneSetRawChart_iff_spPlaneFiberErr1Local
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (S : RazSafra.RS97PlaneSet F d)
    (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st u : Fin 2 → F) :
    rs97Line420RawPlanePointPullbackErr1Local C choice G a ρ
        ((rs97PlaneSetRawChart (F := F) S).rawCoordAffineImage φ st, u) ↔
      spPlaneFiberErr1Local C a G ρ
        ((rs97PlaneSetRawChart (F := F) S).rawCoordAffineImage φ
          (fun i => st i + (φ u) i))
        (spPlaneFiberRawCoordAffineSample (F := F) C
          (rs97PlaneSetRawChart (F := F) S) φ
          (fun i => st i + (φ u) i) (choice S)) := by
  classical
  rw [rs97Line420RawPlanePointPullbackErr1Local_rawCoordAffineImage_rs97PlaneSetRawChart_iff]
  exact
    (spPlaneFiberErr1Local_rawCoordAffineSample_iff_spErr1planeAtLocal
      (F := F) C a G ρ (rs97PlaneSetRawChart (F := F) S) φ
      (fun i => st i + (φ u) i) (choice S)).symm

/-- Form of the preceding statement for an arbitrary independent raw plane `P`. There exist
`φ`, `st` aligning the raw chart of `P.toRS97PlaneSetOfIndep hP` with `P`; for them, the raw
point `u` becomes the base point of the re-centered aligned chart, and the pulled-back event at
`(P, u)` is the fiber-local `Err₁` event of the transported sample. -/
theorem exists_rs97Line420RawPlanePointPullbackErr1Local_iff_spPlaneFiberErr1Local_recenter
    {d m r : ℕ} (C : CommonFlat F d m)
    (choice : rs97PlaneSetFiberChoice (F := F) C)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (P : Plane F d) (hP : P.indep) (u : Fin 2 → F) :
    ∃ (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (st : Fin 2 → F),
      (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
          φ st = P ∧
        P.recenter u =
          (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
            φ (fun i => st i + (φ u) i) ∧
        (rs97Line420RawPlanePointPullbackErr1Local C choice G a ρ (P, u) ↔
          spPlaneFiberErr1Local C a G ρ
            ((rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
              φ (fun i => st i + (φ u) i))
            (spPlaneFiberRawCoordAffineSample (F := F) C
              (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)) φ
              (fun i => st i + (φ u) i)
              (choice (P.toRS97PlaneSetOfIndep hP)))) := by
  classical
  rcases Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_eq
    (F := F) P hP with ⟨φ, st, hchart⟩
  refine ⟨φ, st, hchart, ?_, ?_⟩
  · calc
      P.recenter u =
          ((rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
              φ st).recenter u :=
            (congrArg (fun Q : Plane F d => Q.recenter u) hchart).symm
      _ =
          (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
            φ (fun i => st i + (φ u) i) :=
            Plane.rawCoordAffineImage_recenter
              (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)) φ st u
  · have hsample :
        (P, u) =
          ((rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)).rawCoordAffineImage
            φ st, u) :=
      Prod.ext hchart.symm rfl
    rw [hsample]
    exact
      rs97Line420RawPlanePointPullbackErr1Local_rawCoordAffineImage_rs97PlaneSetRawChart_iff_spPlaneFiberErr1Local
        C choice G a ρ (P.toRS97PlaneSetOfIndep hP) φ st u

/-- Splitting off degenerate raw planes: for any event `E` over `A × Plane F d` with `d ≥ 3`,
`Pr[E] ≤ Pr[P independent ∧ E] + 1 / |F|`. -/
theorem eventProb_prod_plane_event_le_indep_add_inv_card_allDim
    {A : Type*} [Fintype A] [Nonempty A] {d : ℕ} (hd : 3 ≤ d)
    (E : A × Plane F d → Prop) :
    Probability.eventProb E ≤
      Probability.eventProb (fun sample : A × Plane F d => sample.2.indep ∧ E sample) +
        1 / (Fintype.card F : ℝ) := by
  classical
  have hsplit :
      Probability.eventProb E ≤
        Probability.eventProb (fun sample : A × Plane F d =>
          (sample.2.indep ∧ E sample) ∨ ¬ sample.2.indep) := by
    refine Probability.eventProb_mono ?_
    intro sample hsample
    by_cases hindep : sample.2.indep
    · exact Or.inl ⟨hindep, hsample⟩
    · exact Or.inr hindep
  have hbad_eq :
      Probability.eventProb (fun sample : A × Plane F d => ¬ sample.2.indep) =
        Probability.eventProb (fun P : Plane F d => ¬ P.indep) := by
    rw [show (fun sample : A × Plane F d => ¬ sample.2.indep) =
          (fun sample =>
            (fun p : Plane F d × A => ¬ p.1.indep)
              (Equiv.prodComm A (Plane F d) sample)) from rfl,
        DHK.eventProb_comp_equiv (Equiv.prodComm A (Plane F d))
          (fun p : Plane F d × A => ¬ p.1.indep)]
    exact DHK.eventProb_fst (β := A) (fun P : Plane F d => ¬ P.indep)
  calc
    Probability.eventProb E
        ≤ Probability.eventProb (fun sample : A × Plane F d =>
            (sample.2.indep ∧ E sample) ∨ ¬ sample.2.indep) := hsplit
    _ ≤ Probability.eventProb (fun sample : A × Plane F d => sample.2.indep ∧ E sample) +
          Probability.eventProb (fun sample : A × Plane F d => ¬ sample.2.indep) :=
        DHK.eventProb_or_le
          (fun sample : A × Plane F d => sample.2.indep ∧ E sample)
          (fun sample : A × Plane F d => ¬ sample.2.indep)
    _ ≤ Probability.eventProb (fun sample : A × Plane F d => sample.2.indep ∧ E sample) +
          1 / (Fintype.card F : ℝ) := by
        rw [hbad_eq]
        have hbad := plane_not_indep_eventProb_le_inv_card_allDim (F := F) hd
        linarith

/-- The degenerate-plane split for the joint sampler (seed, fiber choice, raw plane) of the
plane event `spErr1plane`. -/
theorem jointRandomFiberChoice_spErr1plane_eventProb_le_indep_add_inv_card_allDim
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (hd : 3 ≤ d) (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : Ξ → SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) :
    Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
            ρ sample.2.2) ≤
      Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          sample.2.2.indep ∧
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
              ρ sample.2.2) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let Choice := spPlaneFiberChoice (F := F) C
  let e : Ξ × (Choice × Plane F d) ≃ (Ξ × Choice) × Plane F d :=
    { toFun := fun sample => ((sample.1, sample.2.1), sample.2.2)
      invFun := fun sample => (sample.1.1, (sample.1.2, sample.2))
      left_inv := by
        intro sample
        rfl
      right_inv := by
        intro sample
        rfl }
  let Eassoc : (Ξ × Choice) × Plane F d → Prop := fun sample =>
    spErr1plane d r a
      (planeProverOfSubspaceChartChoice C
        (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.1.2) (G sample.1.1))
      ρ sample.2
  have hleft :
      Probability.eventProb
          (fun sample : Ξ × (Choice × Plane F d) =>
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
              ρ sample.2.2) =
        Probability.eventProb Eassoc := by
    refine Probability.eventProb_equiv e _ _ ?_
    intro sample
    rfl
  have hright :
      Probability.eventProb
          (fun sample : Ξ × (Choice × Plane F d) =>
            sample.2.2.indep ∧
              spErr1plane d r a
                (planeProverOfSubspaceChartChoice C
                  (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
                ρ sample.2.2) =
        Probability.eventProb (fun sample : (Ξ × Choice) × Plane F d =>
          sample.2.indep ∧ Eassoc sample) := by
    refine Probability.eventProb_equiv e _ _ ?_
    intro sample
    rfl
  have hsplit :=
    eventProb_prod_plane_event_le_indep_add_inv_card_allDim
      (F := F) (A := Ξ × Choice) hd Eassoc
  calc
    Probability.eventProb
        (fun sample : Ξ × (Choice × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
            ρ sample.2.2)
        = Probability.eventProb Eassoc := hleft
    _ ≤ Probability.eventProb (fun sample : (Ξ × Choice) × Plane F d =>
          sample.2.indep ∧ Eassoc sample) + 1 / (Fintype.card F : ℝ) := hsplit
    _ =
        Probability.eventProb
          (fun sample : Ξ × (Choice × Plane F d) =>
            sample.2.2.indep ∧
              spErr1plane d r a
                (planeProverOfSubspaceChartChoice C
                  (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
                ρ sample.2.2) +
          1 / (Fintype.card F : ℝ) := by
        rw [hright]

omit [DecidableEq F] in
/-- Affine raw-chart change of variables on a fixed fiber. Sampling uniformly from the fiber
over `P.rawCoordAffineImage φ st` and testing base-point `Err₁` has the same probability as
sampling uniformly from the fiber over `P` and testing random-point `Err₁` at the transported
raw coordinate. This is the change of variables used to pass from independent raw plane-points to
Raz–Safra plane-points. -/
theorem spPlaneFiberErr1Local_rawCoordAffineImage_eventProb_eq_spErr1planeAtLocal
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (P : Plane F d) (φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F))
    (st : Fin 2 → F) :
    Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C (P.rawCoordAffineImage φ st) =>
          spPlaneFiberErr1Local C a G ρ (P.rawCoordAffineImage φ st) fiber) =
      Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C P =>
          spErr1planeAtLocal d r a ρ P
            (spPlaneSamplePlaneLDF (F := F) C G fiber.1) st) := by
  symm
  refine Probability.eventProb_equiv
    (spPlaneFiberRawCoordAffineEquiv (F := F) C P φ st)
    (fun fiber : spPlaneFiberSample (F := F) C P =>
      spErr1planeAtLocal d r a ρ P
        (spPlaneSamplePlaneLDF (F := F) C G fiber.1) st)
    (fun fiber : spPlaneFiberSample (F := F) C (P.rawCoordAffineImage φ st) =>
      spPlaneFiberErr1Local C a G ρ (P.rawCoordAffineImage φ st) fiber) ?_
  intro fiber
  exact (spPlaneFiberErr1Local_rawCoordAffineSample_iff_spErr1planeAtLocal
    C a G ρ P φ st fiber).symm

omit [DecidableEq F] in
/-- Re-centered fixed-plane form: sampling uniformly from the fiber over `P.recenter st` and
testing base-point `Err₁` has the same probability as sampling uniformly from the fiber over `P`
and testing random-point `Err₁` at `st`. -/
theorem spPlaneFiberErr1Local_recenter_eventProb_eq_spErr1planeAtLocal
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (P : Plane F d) (st : Fin 2 → F) :
    Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C (P.recenter st) =>
          spPlaneFiberErr1Local C a G ρ (P.recenter st) fiber) =
      Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C P =>
          spErr1planeAtLocal d r a ρ P
            (spPlaneSamplePlaneLDF (F := F) C G fiber.1) st) := by
  have h :=
    spPlaneFiberErr1Local_rawCoordAffineImage_eventProb_eq_spErr1planeAtLocal
      (F := F) C a G ρ P (LinearEquiv.refl F (Fin 2 → F)) st
  rw [Plane.rawCoordAffineImage_refl] at h
  exact h

/-- For an independent raw plane `P`, the probability over a uniform fiber sample of
random-point `Err₁` at `u` equals the corresponding probability over the fiber of the Raz–Safra
plane of `P`, at the coordinate given by the quotient map applied to `(P, u)`. It combines the
re-centering identity with the chart alignment, so that averages over arbitrary raw
presentations become averages over Raz–Safra plane-points. -/
theorem spPlaneFiberAtLocal_eventProb_eq_rs97PlaneSetRawChart_readout_of_indep
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (P : Plane F d) (hP : P.indep) (u : Fin 2 → F) :
    Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C P =>
          spErr1planeAtLocal d r a ρ P
            (spPlaneSamplePlaneLDF (F := F) C G fiber.1) u) =
      Probability.eventProb
        (fun fiber :
            spPlaneFiberSample (F := F) C
              (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)) =>
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP))
            (spPlaneSamplePlaneLDF (F := F) C G fiber.1)
            (rawIndepPlanePointToRS97AllDim
              (F := F)
              (⟨(P, u), hP⟩ :
                RawIndepPlanePointSampleAllDim (F := F) d)).2) := by
  classical
  rcases Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_readout
    (F := F) P hP with ⟨φ, st, hchart, hreadout⟩
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  let Pc : Plane F d := rs97PlaneSetRawChart (F := F) S
  let shifted : Fin 2 → F := fun i => st i + (φ u) i
  have hcoord :
      (rawIndepPlanePointToRS97AllDim
          (F := F)
          (⟨(P, u), hP⟩ :
            RawIndepPlanePointSampleAllDim (F := F) d)).2 = shifted := by
    exact congrArg Prod.snd (hreadout u)
  have hrec : P.recenter u = Pc.rawCoordAffineImage φ shifted := by
    calc
      P.recenter u = (Pc.rawCoordAffineImage φ st).recenter u := by
        exact (congrArg (fun Q : Plane F d => Q.recenter u) hchart).symm
      _ = Pc.rawCoordAffineImage φ shifted := by
        exact Plane.rawCoordAffineImage_recenter Pc φ st u
  calc
    Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C P =>
          spErr1planeAtLocal d r a ρ P
            (spPlaneSamplePlaneLDF (F := F) C G fiber.1) u)
        =
      Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C (P.recenter u) =>
          spPlaneFiberErr1Local C a G ρ (P.recenter u) fiber) := by
        exact (spPlaneFiberErr1Local_recenter_eventProb_eq_spErr1planeAtLocal
          (F := F) C a G ρ P u).symm
    _ =
      Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C (Pc.rawCoordAffineImage φ shifted) =>
          spPlaneFiberErr1Local C a G ρ (Pc.rawCoordAffineImage φ shifted) fiber) := by
        rw [hrec]
    _ =
      Probability.eventProb
        (fun fiber : spPlaneFiberSample (F := F) C Pc =>
          spErr1planeAtLocal d r a ρ Pc
            (spPlaneSamplePlaneLDF (F := F) C G fiber.1) shifted) := by
        exact spPlaneFiberErr1Local_rawCoordAffineImage_eventProb_eq_spErr1planeAtLocal
          (F := F) C a G ρ Pc φ shifted
    _ =
      Probability.eventProb
        (fun fiber :
            spPlaneFiberSample (F := F) C
              (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)) =>
          spErr1planeAtLocal d r a ρ
            (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP))
            (spPlaneSamplePlaneLDF (F := F) C G fiber.1)
            (rawIndepPlanePointToRS97AllDim
              (F := F)
              (⟨(P, u), hP⟩ :
                RawIndepPlanePointSampleAllDim (F := F) d)).2) := by
        simp [S, Pc, hcoord]

/-- For an independent raw plane `P`, the probability over a uniform fiber sample of
base-point `Err₁` equals the corresponding probability over the fiber of the Raz–Safra plane of
`P`, at the raw coordinate given by the chart alignment. -/
theorem spPlaneFiberErr1Local_eventProb_eq_rs97PlaneSetRawChart_of_indep
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (P : Plane F d) (hP : P.indep) :
    ∃ st : Fin 2 → F,
      Probability.eventProb
          (fun fiber : spPlaneFiberSample (F := F) C P =>
            spPlaneFiberErr1Local C a G ρ P fiber) =
        Probability.eventProb
          (fun fiber :
              spPlaneFiberSample (F := F) C
                (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP)) =>
            spErr1planeAtLocal d r a ρ
              (rs97PlaneSetRawChart (F := F) (P.toRS97PlaneSetOfIndep hP))
              (spPlaneSamplePlaneLDF (F := F) C G fiber.1) st) := by
  classical
  rcases Plane.exists_rawCoordAffineImage_rs97PlaneSetRawChart_eq
    (F := F) P hP with ⟨φ, st, hchart⟩
  refine ⟨st, ?_⟩
  let S : RazSafra.RS97PlaneSet F d := P.toRS97PlaneSetOfIndep hP
  let Pc : Plane F d := rs97PlaneSetRawChart (F := F) S
  have hprob :=
    spPlaneFiberErr1Local_rawCoordAffineImage_eventProb_eq_spErr1planeAtLocal
      (F := F) C a G ρ Pc φ st
  rw [hchart] at hprob
  simpa [S, Pc] using hprob

/-- Random-point `Err₁` at the coordinate `u` of the raw chart of a Raz–Safra plane `S`, for
the plane restriction of one sample in the fiber over `S`. It is a named definition so that
probability statements over `rs97PlaneSetFiberChoice` do not repeat the full local `Err₁`
expression. -/
def rs97PlaneSetFiberAtLocalErr1 {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (S : RazSafra.RS97PlaneSet F d) (u : Fin 2 → F)
    (fiber : rs97PlaneSetFiberSample (F := F) C S) : Prop :=
  spErr1planeAtLocal d r a ρ
    (rs97PlaneSetRawChart (F := F) S)
    (spPlaneSamplePlaneLDF (F := F) C G fiber.1) u

/-- `rs97PlaneSetFiberAtLocalErr1` evaluated at the sample that a fiber choice selects over
`S`. -/
def rs97PlaneSetFiberChoiceAtLocalErr1 {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (S : RazSafra.RS97PlaneSet F d) (u : Fin 2 → F)
    (choice : rs97PlaneSetFiberChoice (F := F) C) : Prop :=
  rs97PlaneSetFiberAtLocalErr1 C G a ρ S u
    (rs97PlaneSetFiberChoiceEval C S choice)

/-- The probability, over a uniformly random fiber choice, of
`rs97PlaneSetFiberChoiceAtLocalErr1` at `(S, u)`. -/
@[irreducible]
def rs97PlaneSetFiberChoiceAtLocalErr1Prob {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (S : RazSafra.RS97PlaneSet F d) (u : Fin 2 → F) : ℝ :=
  @Probability.eventProb
    (rs97PlaneSetFiberChoice (F := F) C)
    (rs97PlaneSetFiberChoice_fintype (F := F) C)
    (fun choice : rs97PlaneSetFiberChoice (F := F) C =>
      rs97PlaneSetFiberAtLocalErr1 C G a ρ S u
        (rs97PlaneSetFiberChoiceEval C S choice))

/-- The probability, over a uniform sample in the fiber over `S`, of
`rs97PlaneSetFiberAtLocalErr1` at `(S, u)`. -/
@[irreducible]
def rs97PlaneSetFiberAtLocalErr1Prob {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (a : (Fin d → F) → F) (ρ : ℝ)
    (S : RazSafra.RS97PlaneSet F d) (u : Fin 2 → F) : ℝ :=
  Probability.eventProb (rs97PlaneSetFiberAtLocalErr1 C G a ρ S u)

/-- The fiber-local `Err₁` event at the sampled plane of an SP sample, for the fiber sample
that a fiber choice selects over that plane. -/
def spPlaneFiberChoiceErr1Local {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) (sample : spPlaneFiberChoice (F := F) C × SubSpThree F d m) : Prop :=
  spPlaneFiberErr1Local C a G ρ (spPlane C sample.2)
    (sample.1 (spPlane C sample.2))

/-- The average over a uniform raw plane `P` of the probability, over a uniform sample in the
fiber over `P`, of the fiber-local `Err₁` event. -/
def spPlaneFiberErr1LocalAvg {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) : ℝ :=
  Probability.avg (fun P : Plane F d =>
    Probability.eventProb (fun fiber : spPlaneFiberSample (F := F) C P =>
      spPlaneFiberErr1Local C a G ρ P fiber))

omit [DecidableEq F] in
/-- For a uniformly random fiber choice, a uniform raw plane `P` and a uniform raw coordinate,
the probability of random-point `Err₁` for the selected sample over `P` equals
`spPlaneFiberErr1LocalAvg`. The proof re-centers the raw chart at the sampled coordinate. -/
theorem spPlaneFiberAtLocal_randomChoice_planePoint_eventProb_eq_fiberErr1LocalAvg
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb
        (fun sample : spPlaneFiberChoice (F := F) C ×
            (Plane F d × (Fin 2 → F)) =>
          spErr1planeAtLocal d r a ρ sample.2.1
            (spPlaneSamplePlaneLDF (F := F) C G (sample.1 sample.2.1).1)
            sample.2.2) =
      spPlaneFiberErr1LocalAvg C a G ρ := by
  classical
  have : Nonempty (Plane F d) :=
    ⟨{ base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }⟩
  have : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
  have : Nonempty (Plane F d × (Fin 2 → F)) := inferInstance
  have htable :=
    Probability.eventProb_dependentRandomFunction_evalAt_event_eq_avg
      (X := Plane F d) (Y := spPlaneFiberSample (F := F) C)
      (Z := Plane F d × (Fin 2 → F))
      (index := fun sample : Plane F d × (Fin 2 → F) => sample.1)
      (E := fun sample fiber =>
        spErr1planeAtLocal d r a ρ sample.1
          (spPlaneSamplePlaneLDF (F := F) C G fiber.1) sample.2)
  rw [htable]
  let q : Plane F d → ℝ := fun P =>
    Probability.eventProb (fun fiber : spPlaneFiberSample (F := F) C P =>
      spPlaneFiberErr1Local C a G ρ P fiber)
  have hpoint : ∀ sample : Plane F d × (Fin 2 → F),
      Probability.eventProb
          (fun fiber : spPlaneFiberSample (F := F) C sample.1 =>
            spErr1planeAtLocal d r a ρ sample.1
              (spPlaneSamplePlaneLDF (F := F) C G fiber.1) sample.2) =
        q (sample.1.recenter sample.2) := by
    intro sample
    exact (spPlaneFiberErr1Local_recenter_eventProb_eq_spErr1planeAtLocal
      (F := F) C a G ρ sample.1 sample.2).symm
  calc
    Probability.avg
        (fun sample : Plane F d × (Fin 2 → F) =>
          Probability.eventProb
            (fun fiber : spPlaneFiberSample (F := F) C sample.1 =>
              spErr1planeAtLocal d r a ρ sample.1
                (spPlaneSamplePlaneLDF (F := F) C G fiber.1) sample.2))
        = Probability.avg (fun sample : Plane F d × (Fin 2 → F) =>
            q (sample.1.recenter sample.2)) := by
            apply congrArg Probability.avg
            funext sample
            exact hpoint sample
    _ = Probability.avg q := planeRecenter_avg_eq (F := F) q
    _ = spPlaneFiberErr1LocalAvg C a G ρ := rfl

omit [DecidableEq F] in
/-- Seeded form of
`spPlaneFiberAtLocal_randomChoice_planePoint_eventProb_eq_fiberErr1LocalAvg`: the probability
with an outer seed equals the seed average of `spPlaneFiberErr1LocalAvg`. -/
theorem seeded_spPlaneFiberAtLocal_randomChoice_planePoint_eventProb_eq_avg_fiberErr1LocalAvg
    {Ξ : Type*} [Fintype Ξ] {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb
        (fun sample : (Ξ × spPlaneFiberChoice (F := F) C) ×
            (Plane F d × (Fin 2 → F)) =>
          spErr1planeAtLocal d r a ρ sample.2.1
            (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1)
              (sample.1.2 sample.2.1).1)
            sample.2.2) =
      Probability.avg (fun ξ : Ξ => spPlaneFiberErr1LocalAvg C a (G ξ) ρ) := by
  classical
  let e :
      (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F)) ≃
        Ξ × (spPlaneFiberChoice (F := F) C × (Plane F d × (Fin 2 → F))) :=
    { toFun := fun sample => (sample.1.1, (sample.1.2, sample.2))
      invFun := fun sample => ((sample.1, sample.2.1), sample.2.2)
      left_inv := by
        intro sample
        rfl
      right_inv := by
        intro sample
        rfl }
  have hassoc :
      Probability.eventProb
          (fun sample : (Ξ × spPlaneFiberChoice (F := F) C) ×
              (Plane F d × (Fin 2 → F)) =>
            spErr1planeAtLocal d r a ρ sample.2.1
              (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1)
                (sample.1.2 sample.2.1).1)
              sample.2.2) =
        Probability.eventProb
          (fun sample :
              Ξ × (spPlaneFiberChoice (F := F) C × (Plane F d × (Fin 2 → F))) =>
            spErr1planeAtLocal d r a ρ sample.2.2.1
              (spPlaneSamplePlaneLDF (F := F) C (G sample.1)
                (sample.2.1 sample.2.2.1).1)
              sample.2.2.2) := by
    refine Probability.eventProb_equiv e _ _ ?_
    intro sample
    rfl
  rw [hassoc]
  rw [Probability.eventProb_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext ξ
  exact spPlaneFiberAtLocal_randomChoice_planePoint_eventProb_eq_fiberErr1LocalAvg
    C a (G ξ) ρ

/-- Random-point `Err₁` at an independent raw plane-point, for one sample in the SP fiber over
its raw plane. -/
def rawIndepPlanePointSPFiberErr1At {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) (raw : RawIndepPlanePointSampleAllDim (F := F) d)
    (fiber : spPlaneFiberSample (F := F) C raw.1.1) : Prop :=
  spErr1planeAtLocal d r a ρ raw.1.1
    (spPlaneSamplePlaneLDF (F := F) C G fiber.1) raw.1.2

/-- Random-point `Err₁` at the image of an independent raw plane-point under the quotient map,
for one sample in the SP fiber over the resulting Raz–Safra plane. -/
def rawIndepPlanePointRS97FiberErr1At {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) (raw : RawIndepPlanePointSampleAllDim (F := F) d)
    (fiber : rs97PlaneSetFiberSample (F := F) C
      (rawIndepPlanePointToRS97AllDim raw).1) : Prop :=
  spErr1planeAtLocal d r a ρ
    (rs97PlaneSetRawChart (F := F) (rawIndepPlanePointToRS97AllDim raw).1)
    (spPlaneSamplePlaneLDF (F := F) C G fiber.1)
    (rawIndepPlanePointToRS97AllDim raw).2

/-- `rawIndepPlanePointSPFiberErr1At` for the sample that a raw-plane fiber choice selects over
the sampled raw plane. -/
def rawIndepPlanePointSPFiberChoiceErr1At {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      spPlaneFiberChoice (F := F) C ×
        RawIndepPlanePointSampleAllDim (F := F) d) : Prop :=
  rawIndepPlanePointSPFiberErr1At C a G ρ sample.2 (sample.1 sample.2.1.1)

/-- `rawIndepPlanePointRS97FiberErr1At` for the sample that a Raz–Safra fiber choice selects
over the image plane. -/
def rawIndepPlanePointRS97FiberChoiceErr1At {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      rs97PlaneSetFiberChoice (F := F) C ×
        RawIndepPlanePointSampleAllDim (F := F) d) : Prop :=
  rawIndepPlanePointRS97FiberErr1At C a G ρ sample.2
    (sample.1 (rawIndepPlanePointToRS97AllDim sample.2).1)

/-- Seeded version of `rawIndepPlanePointSPFiberChoiceErr1At`: the active family is `G ξ`
for the sampled seed `ξ`. -/
def seededRawIndepPlanePointSPFiberChoiceErr1At {Ξ : Type*} {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      (Ξ × spPlaneFiberChoice (F := F) C) ×
        RawIndepPlanePointSampleAllDim (F := F) d) : Prop :=
  rawIndepPlanePointSPFiberChoiceErr1At C a (G sample.1.1) ρ
    (sample.1.2, sample.2)

/-- Seeded version of `rawIndepPlanePointRS97FiberChoiceErr1At`: the active family is `G ξ`
for the sampled seed `ξ`. -/
def seededRawIndepPlanePointRS97FiberChoiceErr1At {Ξ : Type*} {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      (Ξ × rs97PlaneSetFiberChoice (F := F) C) ×
        RawIndepPlanePointSampleAllDim (F := F) d) : Prop :=
  rawIndepPlanePointRS97FiberChoiceErr1At C a (G sample.1.1) ρ
    (sample.1.2, sample.2)

/-- `seededRawIndepPlanePointSPFiberChoiceErr1At` on the reassociated sample space
`Ξ × (choice × raw plane-point)`. -/
def seededAssocRawIndepPlanePointSPFiberChoiceErr1At {Ξ : Type*} {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      Ξ × (spPlaneFiberChoice (F := F) C ×
        RawIndepPlanePointSampleAllDim (F := F) d)) : Prop :=
  rawIndepPlanePointSPFiberChoiceErr1At C a (G sample.1) ρ sample.2

/-- `seededRawIndepPlanePointRS97FiberChoiceErr1At` on the reassociated sample space
`Ξ × (choice × raw plane-point)`. -/
def seededAssocRawIndepPlanePointRS97FiberChoiceErr1At {Ξ : Type*} {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      Ξ × (rs97PlaneSetFiberChoice (F := F) C ×
        RawIndepPlanePointSampleAllDim (F := F) d)) : Prop :=
  rawIndepPlanePointRS97FiberChoiceErr1At C a (G sample.1) ρ sample.2

/-- Seeded random-point local `Err₁` over raw plane-points `Plane × F²` and raw-plane fiber
choices. -/
def seededSPFiberChoiceAtLocalErr1 {Ξ : Type*} {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F))) :
    Prop :=
  spErr1planeAtLocal d r a ρ sample.2.1
    (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1)
      (sample.1.2 sample.2.1).1)
    sample.2.2

/-- `seededSPFiberChoiceAtLocalErr1` on the reassociated sample space with the raw plane as the
last factor, the shape required by `eventProb_prod_plane_event_le_indep_add_inv_card_allDim`. -/
def seededAssocSPFiberChoiceAtLocalErr1 {Ξ : Type*} {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (sample :
      ((Ξ × spPlaneFiberChoice (F := F) C) × (Fin 2 → F)) × Plane F d) :
    Prop :=
  spErr1planeAtLocal d r a ρ sample.2
    (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1.1)
      (sample.1.1.2 sample.2).1)
    sample.1.2

/-- For a fixed active family, the probability of random-point `Err₁` over a raw-plane fiber
choice and an independent raw plane-point equals the corresponding probability over a Raz–Safra
fiber choice, evaluated through the quotient map. -/
theorem rawIndepPlanePoint_spPlaneFiberChoice_eventProb_eq_rs97PlaneSetFiberChoice
    {d m r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (rawIndepPlanePointSPFiberChoiceErr1At C a G ρ) =
      Probability.eventProb (rawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) := by
  classical
  have : Nonempty (RawIndepPlanePointSampleAllDim (F := F) d) := by
    let target : RazSafra.RS97PlaneSet F d × (Fin 2 → F) :=
      (Classical.choice inferInstance, fun _ => 0)
    exact ⟨(Classical.choice
      (rawIndepPlanePointFiberAllDim_nonempty (F := F) target)).1⟩
  have hleft :
      Probability.eventProb (rawIndepPlanePointSPFiberChoiceErr1At C a G ρ) =
        Probability.avg
          (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
            Probability.eventProb
              (fun fiber : spPlaneFiberSample (F := F) C raw.1.1 =>
                rawIndepPlanePointSPFiberErr1At C a G ρ raw fiber)) := by
    change
      Probability.eventProb
          (fun sample : spPlaneFiberChoice (F := F) C ×
              RawIndepPlanePointSampleAllDim (F := F) d =>
            rawIndepPlanePointSPFiberErr1At C a G ρ sample.2
              (sample.1 sample.2.1.1))
        =
      Probability.avg
        (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          Probability.eventProb
            (fun fiber : spPlaneFiberSample (F := F) C raw.1.1 =>
              rawIndepPlanePointSPFiberErr1At C a G ρ raw fiber))
    exact Probability.eventProb_dependentRandomFunction_evalAt_event_eq_avg
      (X := Plane F d) (Y := spPlaneFiberSample (F := F) C)
      (Z := RawIndepPlanePointSampleAllDim (F := F) d)
      (index := fun raw => raw.1.1)
      (E := fun raw fiber =>
        rawIndepPlanePointSPFiberErr1At C a G ρ raw fiber)
  have hright :
      Probability.eventProb (rawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) =
        Probability.avg
          (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
            Probability.eventProb
              (fun fiber :
                rs97PlaneSetFiberSample (F := F) C
                  (rawIndepPlanePointToRS97AllDim raw).1 =>
                rawIndepPlanePointRS97FiberErr1At C a G ρ raw fiber)) := by
    change
      Probability.eventProb
          (fun sample : rs97PlaneSetFiberChoice (F := F) C ×
              RawIndepPlanePointSampleAllDim (F := F) d =>
            rawIndepPlanePointRS97FiberErr1At C a G ρ sample.2
              (sample.1 (rawIndepPlanePointToRS97AllDim sample.2).1))
        =
      Probability.avg
        (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
          Probability.eventProb
            (fun fiber :
              rs97PlaneSetFiberSample (F := F) C
                (rawIndepPlanePointToRS97AllDim raw).1 =>
              rawIndepPlanePointRS97FiberErr1At C a G ρ raw fiber))
    exact Probability.eventProb_dependentRandomFunction_evalAt_event_eq_avg
      (X := RazSafra.RS97PlaneSet F d)
      (Y := rs97PlaneSetFiberSample (F := F) C)
      (Z := RawIndepPlanePointSampleAllDim (F := F) d)
      (index := fun raw => (rawIndepPlanePointToRS97AllDim raw).1)
      (E := fun raw fiber =>
        rawIndepPlanePointRS97FiberErr1At C a G ρ raw fiber)
  rw [hleft, hright]
  apply congrArg Probability.avg
  funext raw
  exact spPlaneFiberAtLocal_eventProb_eq_rs97PlaneSetRawChart_readout_of_indep
    (F := F) C a G ρ raw.1.1 raw.2 raw.1.2

/-- Seeded form of
`rawIndepPlanePoint_spPlaneFiberChoice_eventProb_eq_rs97PlaneSetFiberChoice`; both sides sample
the same seed and the same independent raw plane-point. -/
theorem seeded_rawIndepPlanePoint_spPlaneFiberChoice_eventProb_eq_rs97PlaneSetFiberChoice
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) =
      Probability.eventProb (seededRawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) := by
  classical
  have : Nonempty (RawIndepPlanePointSampleAllDim (F := F) d) := by
    let target : RazSafra.RS97PlaneSet F d × (Fin 2 → F) :=
      (Classical.choice inferInstance, fun _ => 0)
    exact ⟨(Classical.choice
      (rawIndepPlanePointFiberAllDim_nonempty (F := F) target)).1⟩
  let esp :
      (Ξ × spPlaneFiberChoice (F := F) C) ×
          RawIndepPlanePointSampleAllDim (F := F) d ≃
        Ξ × (spPlaneFiberChoice (F := F) C ×
          RawIndepPlanePointSampleAllDim (F := F) d) :=
    { toFun := fun sample => (sample.1.1, (sample.1.2, sample.2))
      invFun := fun sample => ((sample.1, sample.2.1), sample.2.2)
      left_inv := by
        intro sample
        rfl
      right_inv := by
        intro sample
        rfl }
  let ers :
      (Ξ × rs97PlaneSetFiberChoice (F := F) C) ×
          RawIndepPlanePointSampleAllDim (F := F) d ≃
        Ξ × (rs97PlaneSetFiberChoice (F := F) C ×
          RawIndepPlanePointSampleAllDim (F := F) d) :=
    { toFun := fun sample => (sample.1.1, (sample.1.2, sample.2))
      invFun := fun sample => ((sample.1, sample.2.1), sample.2.2)
      left_inv := by
        intro sample
        rfl
      right_inv := by
        intro sample
        rfl }
  have hsp :
      Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) =
        Probability.eventProb (seededAssocRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) := by
    refine Probability.eventProb_equiv esp _ _ ?_
    intro sample
    rfl
  have hrs :
      Probability.eventProb (seededRawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) =
        Probability.eventProb (seededAssocRawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) := by
    refine Probability.eventProb_equiv ers _ _ ?_
    intro sample
    rfl
  rw [hsp, hrs]
  rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext ξ
  exact rawIndepPlanePoint_spPlaneFiberChoice_eventProb_eq_rs97PlaneSetFiberChoice
    (F := F) C a (G ξ) ρ

omit [DecidableEq F] in
/-- `spPlaneFiberErr1LocalAvg` is the probability of the fiber-local `Err₁` event when a
uniformly random fiber choice and an independent uniform raw plane are sampled. -/
theorem spPlaneFiberErr1LocalAvg_eq_randomPlaneFiberChoice_uniformPlane_eventProb
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    spPlaneFiberErr1LocalAvg C a G ρ =
      Probability.eventProb (fun sample : spPlaneFiberChoice (F := F) C × Plane F d =>
        spPlaneFiberErr1Local C a G ρ sample.2 (sample.1 sample.2)) := by
  classical
  have : Nonempty (Plane F d) :=
    ⟨{ base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }⟩
  have h :=
    Probability.eventProb_dependentRandomFunction_evalAt_event_eq_avg
      (X := Plane F d) (Y := spPlaneFiberSample (F := F) C) (Z := Plane F d)
      (index := fun P : Plane F d => P)
      (E := fun P fiber => spPlaneFiberErr1Local C a G ρ P fiber)
  symm
  simpa [spPlaneFiberErr1LocalAvg, spPlaneFiberChoice] using h

omit [DecidableEq F] in
/-- `spPlaneFiberErr1LocalAvg` is the probability of `spErr1plane` for the random plane prover
induced by a uniformly random fiber choice, at an independent uniform raw plane. -/
theorem spPlaneFiberErr1LocalAvg_eq_randomFiberChoice_spErr1plane
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    spPlaneFiberErr1LocalAvg C a G ρ =
      Probability.eventProb (fun sample : spPlaneFiberChoice (F := F) C × Plane F d =>
        spErr1plane d r a
          (planeProverOfSubspaceChartChoice C
            (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.1) G)
          ρ sample.2) := by
  rw [spPlaneFiberErr1LocalAvg_eq_randomPlaneFiberChoice_uniformPlane_eventProb]
  rw [show
      (fun sample : spPlaneFiberChoice (F := F) C × Plane F d =>
        spPlaneFiberErr1Local C a G ρ sample.2 (sample.1 sample.2)) =
      (fun sample : spPlaneFiberChoice (F := F) C × Plane F d =>
        spErr1plane d r a
          (planeProverOfSubspaceChartChoice C
            (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.1) G)
          ρ sample.2) from
        funext (fun sample =>
          propext (by
            rw [spErr1plane_iff_spErr1planeLocal]
            rw [planeProverOfFiberChoice_apply C G sample.1 sample.2]
            rfl))]

omit [DecidableEq F] in
/-- With an outer seed, the base-point event `spErr1plane` for the plane prover of a random
fiber choice at a uniform raw plane has the same probability as the random-point event
`spErr1planeAtLocal` at a uniform raw plane-point. -/
theorem seeded_jointRandomFiberChoice_spErr1plane_eventProb_eq_spPlaneFiberAtLocal
    {Ξ : Type*} [Fintype Ξ] {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1)
              (G sample.1))
            ρ sample.2.2) =
      Probability.eventProb
        (fun sample : (Ξ × spPlaneFiberChoice (F := F) C) ×
            (Plane F d × (Fin 2 → F)) =>
          spErr1planeAtLocal d r a ρ sample.2.1
            (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1)
              (sample.1.2 sample.2.1).1)
            sample.2.2) := by
  classical
  calc
    Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1)
              (G sample.1))
            ρ sample.2.2)
        =
      Probability.avg (fun ξ : Ξ => spPlaneFiberErr1LocalAvg C a (G ξ) ρ) := by
        rw [Probability.eventProb_prod_eq_avg_right]
        apply congrArg Probability.avg
        funext ξ
        exact (spPlaneFiberErr1LocalAvg_eq_randomFiberChoice_spErr1plane
          C a (G ξ) ρ).symm
    _ =
      Probability.eventProb
        (fun sample : (Ξ × spPlaneFiberChoice (F := F) C) ×
            (Plane F d × (Fin 2 → F)) =>
          spErr1planeAtLocal d r a ρ sample.2.1
            (spPlaneSamplePlaneLDF (F := F) C (G sample.1.1)
              (sample.1.2 sample.2.1).1)
            sample.2.2) := by
        exact (seeded_spPlaneFiberAtLocal_randomChoice_planePoint_eventProb_eq_avg_fiberErr1LocalAvg
          C a G ρ).symm

omit [DecidableEq F] in
/-- The seeded random-point event over raw plane-points has probability at most that of the
corresponding event over independent raw plane-points plus `1 / |F|`, for `d ≥ 3`. -/
theorem seeded_spPlaneFiberAtLocal_eventProb_le_rawIndepSP_add_inv_card_allDim
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] {d m r : ℕ} (hd : 3 ≤ d)
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (seededSPFiberChoiceAtLocalErr1 C a G ρ) ≤
      Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let e :
      (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F)) ≃
        ((Ξ × spPlaneFiberChoice (F := F) C) × (Fin 2 → F)) × Plane F d :=
    { toFun := fun sample => ((sample.1, sample.2.2), sample.2.1)
      invFun := fun sample => (sample.1.1, (sample.2, sample.1.2))
      left_inv := by
        intro sample
        rfl
      right_inv := by
        intro sample
        rfl }
  have hassoc :
      Probability.eventProb (seededSPFiberChoiceAtLocalErr1 C a G ρ) =
        Probability.eventProb (seededAssocSPFiberChoiceAtLocalErr1 C a G ρ) := by
    refine Probability.eventProb_equiv e _ _ ?_
    intro sample
    rfl
  have hsplit :=
    eventProb_prod_plane_event_le_indep_add_inv_card_allDim
      (F := F)
      (A := (Ξ × spPlaneFiberChoice (F := F) C) × (Fin 2 → F))
      hd (seededAssocSPFiberChoiceAtLocalErr1 C a G ρ)
  have hindep_assoc :
      Probability.eventProb
          (fun sample :
            ((Ξ × spPlaneFiberChoice (F := F) C) × (Fin 2 → F)) × Plane F d =>
            sample.2.indep ∧ seededAssocSPFiberChoiceAtLocalErr1 C a G ρ sample) =
        Probability.eventProb
          (fun sample :
            (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F)) =>
            sample.2.1.indep ∧ seededSPFiberChoiceAtLocalErr1 C a G ρ sample) := by
    refine (Probability.eventProb_equiv e _ _ ?_).symm
    intro sample
    rfl
  have hindep_le :
      Probability.eventProb
          (fun sample :
            (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F)) =>
            sample.2.1.indep ∧ seededSPFiberChoiceAtLocalErr1 C a G ρ sample) ≤
        Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) := by
    have hleft :
        Probability.eventProb
            (fun sample :
              (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F)) =>
              sample.2.1.indep ∧ seededSPFiberChoiceAtLocalErr1 C a G ρ sample) =
          Probability.avg (fun seed : Ξ × spPlaneFiberChoice (F := F) C =>
            Probability.eventProb (fun planePoint : Plane F d × (Fin 2 → F) =>
              planePoint.1.indep ∧
                spErr1planeAtLocal d r a ρ planePoint.1
                  (spPlaneSamplePlaneLDF (F := F) C (G seed.1)
                    (seed.2 planePoint.1).1)
                  planePoint.2)) := by
      rw [Probability.eventProb_prod_eq_avg_right]
      apply congrArg Probability.avg
      funext seed
      rfl
    have hright :
        Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) =
          Probability.avg (fun seed : Ξ × spPlaneFiberChoice (F := F) C =>
            Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
              rawIndepPlanePointSPFiberChoiceErr1At C a (G seed.1) ρ
                (seed.2, raw))) := by
      rw [Probability.eventProb_prod_eq_avg_right]
      apply congrArg Probability.avg
      funext seed
      rfl
    calc
      Probability.eventProb
          (fun sample :
            (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F)) =>
            sample.2.1.indep ∧ seededSPFiberChoiceAtLocalErr1 C a G ρ sample)
          = Probability.avg (fun seed : Ξ × spPlaneFiberChoice (F := F) C =>
              Probability.eventProb (fun planePoint : Plane F d × (Fin 2 → F) =>
                planePoint.1.indep ∧
                  spErr1planeAtLocal d r a ρ planePoint.1
                    (spPlaneSamplePlaneLDF (F := F) C (G seed.1)
                      (seed.2 planePoint.1).1)
                    planePoint.2)) := hleft
      _ ≤ Probability.avg (fun seed : Ξ × spPlaneFiberChoice (F := F) C =>
              Probability.eventProb (fun raw : RawIndepPlanePointSampleAllDim (F := F) d =>
                rawIndepPlanePointSPFiberChoiceErr1At C a (G seed.1) ρ
                  (seed.2, raw))) := by
          apply Probability.avg_le_avg'
          intro seed
          have hraw :=
            planePoint_indep_eventProb_le_rawIndep_eventProb_allDim
              (F := F)
              (E := fun planePoint : Plane F d × (Fin 2 → F) =>
                spErr1planeAtLocal d r a ρ planePoint.1
                  (spPlaneSamplePlaneLDF (F := F) C (G seed.1)
                    (seed.2 planePoint.1).1)
                  planePoint.2)
          simpa [rawIndepPlanePointSPFiberChoiceErr1At,
            rawIndepPlanePointSPFiberErr1At] using hraw
      _ = Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) :=
          hright.symm
  calc
    Probability.eventProb (seededSPFiberChoiceAtLocalErr1 C a G ρ)
        = Probability.eventProb (seededAssocSPFiberChoiceAtLocalErr1 C a G ρ) := hassoc
    _ ≤
        Probability.eventProb
          (fun sample :
            ((Ξ × spPlaneFiberChoice (F := F) C) × (Fin 2 → F)) × Plane F d =>
            sample.2.indep ∧ seededAssocSPFiberChoiceAtLocalErr1 C a G ρ sample) +
          1 / (Fintype.card F : ℝ) := hsplit
    _ =
        Probability.eventProb
          (fun sample :
            (Ξ × spPlaneFiberChoice (F := F) C) × (Plane F d × (Fin 2 → F)) =>
            sample.2.1.indep ∧ seededSPFiberChoiceAtLocalErr1 C a G ρ sample) +
          1 / (Fintype.card F : ℝ) := by
        rw [hindep_assoc]
    _ ≤ Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) +
          1 / (Fintype.card F : ℝ) := by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_right hindep_le (1 / (Fintype.card F : ℝ))

/-- The seeded random-point event over raw plane-points has probability at most that of the
pulled-back Raz–Safra event over independent raw plane-points plus `1 / |F|`, for `d ≥ 3`. -/
theorem seeded_spPlaneFiberAtLocal_eventProb_le_rawIndepRS97_add_inv_card_allDim
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)] (hd : 3 ≤ d)
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (seededSPFiberChoiceAtLocalErr1 C a G ρ) ≤
      Probability.eventProb (seededRawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) +
        1 / (Fintype.card F : ℝ) := by
  calc
    Probability.eventProb (seededSPFiberChoiceAtLocalErr1 C a G ρ)
        ≤ Probability.eventProb (seededRawIndepPlanePointSPFiberChoiceErr1At C a G ρ) +
            1 / (Fintype.card F : ℝ) :=
          seeded_spPlaneFiberAtLocal_eventProb_le_rawIndepSP_add_inv_card_allDim
            (F := F) hd C a G ρ
    _ =
        Probability.eventProb (seededRawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) +
          1 / (Fintype.card F : ℝ) := by
        rw [seeded_rawIndepPlanePoint_spPlaneFiberChoice_eventProb_eq_rs97PlaneSetFiberChoice
          (F := F) C a G ρ]

/-- The seeded base-point event `spErr1plane` for the plane prover of a random fiber choice
has probability at most that of the pulled-back Raz–Safra event over independent raw
plane-points plus `1 / |F|`, for `d ≥ 3`. -/
theorem seeded_jointRandomFiberChoice_spErr1plane_eventProb_le_rawIndepRS97_add_inv_card_allDim
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)] (hd : 3 ≤ d)
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1)
              (G sample.1))
            ρ sample.2.2) ≤
      Probability.eventProb (seededRawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) +
        1 / (Fintype.card F : ℝ) := by
  calc
    Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1)
              (G sample.1))
            ρ sample.2.2)
        = Probability.eventProb (seededSPFiberChoiceAtLocalErr1 C a G ρ) := by
          exact seeded_jointRandomFiberChoice_spErr1plane_eventProb_eq_spPlaneFiberAtLocal
            C a G ρ
    _ ≤ Probability.eventProb (seededRawIndepPlanePointRS97FiberChoiceErr1At C a G ρ) +
        1 / (Fintype.card F : ℝ) :=
          seeded_spPlaneFiberAtLocal_eventProb_le_rawIndepRS97_add_inv_card_allDim
            (F := F) hd C a G ρ

omit [DecidableEq F] in
/-- The probability of the per-sample chart `Err₁` event, written over the sigma type of
raw planes and fiber samples. -/
theorem spPlaneFiberErr1Local_sigma_eventProb_eq_sample {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb
        (fun sample : Sigma (spPlaneFiberSample (F := F) C) =>
          spPlaneFiberErr1Local C a G ρ sample.1 sample.2) =
      Probability.eventProb
        (fun ω : SubSpThree F d m =>
          spPlaneFiberErr1Local C a G ρ (spPlane C ω) ⟨ω, rfl⟩) := by
  symm
  refine Probability.eventProb_equiv (spPlaneFiberSigmaEquiv C)
    (fun ω : SubSpThree F d m =>
      spPlaneFiberErr1Local C a G ρ (spPlane C ω) ⟨ω, rfl⟩)
    (fun sample : Sigma (spPlaneFiberSample (F := F) C) =>
      spPlaneFiberErr1Local C a G ρ sample.1 sample.2) ?_
  intro ω
  rfl

omit [DecidableEq F] in
/-- The probability of the per-sample chart `Err₁` event equals its probability over the sigma
type of raw planes and fiber samples. -/
theorem spChartErr1Sample_eventProb_eq_spPlaneFiberErr1Local_sigma {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr1Sample C a G ρ ω) =
      Probability.eventProb
        (fun sample : Sigma (spPlaneFiberSample (F := F) C) =>
          spPlaneFiberErr1Local C a G ρ sample.1 sample.2) := by
  rw [spChartErr1Sample_eventProb_eq_spErr1planeLocal_sample C a G ρ]
  change
    Probability.eventProb
        (fun ω : SubSpThree F d m =>
          spPlaneFiberErr1Local C a G ρ (spPlane C ω) ⟨ω, rfl⟩) =
      Probability.eventProb
        (fun sample : Sigma (spPlaneFiberSample (F := F) C) =>
          spPlaneFiberErr1Local C a G ρ sample.1 sample.2)
  rw [← spPlaneFiberErr1Local_sigma_eventProb_eq_sample C a G ρ]

omit [DecidableEq F] in
/-- Claim 4.13 applied to the per-sample chart `Err₁`: its probability is at most
`spPlaneFiberErr1LocalAvg + claim413PlaneSlack`. The SP sample is decomposed by its sampled raw
plane, and the plane-marginal statistical-distance bound of Claim 4.13 replaces the law of the
sampled plane by the uniform law. -/
theorem spChartErr1Sample_eventProb_le_fiberAvg_add_slack {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr1Sample C a G ρ ω) ≤
      spPlaneFiberErr1LocalAvg C a G ρ + Claims.claim413PlaneSlack F := by
  classical
  have : Nonempty (Plane F d) :=
    ⟨{ base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }⟩
  let w : Plane F d → ℝ := fun P =>
    Probability.eventProb (fun fiber : spPlaneFiberSample (F := F) C P =>
      spPlaneFiberErr1Local C a G ρ P fiber)
  let p : Plane F d → ℝ := SubspaceVsPoint.subSpPlaneLaw C
  let q : Plane F d → ℝ := fun _P => (Fintype.card (Plane F d) : ℝ)⁻¹
  have hdecomp :
      Probability.eventProb (fun ω : SubSpThree F d m => spChartErr1Sample C a G ρ ω) =
        ∑ P : Plane F d, p P * w P := by
    rw [spChartErr1Sample_eventProb_eq_spErr1planeLocal_sample C a G ρ]
    change
      Probability.eventProb
          (fun ω : SubSpThree F d m =>
            spPlaneFiberErr1Local C a G ρ (spPlane C ω) ⟨ω, rfl⟩) =
        ∑ P : Plane F d, p P * w P
    rw [eventProb_eq_sum_indexLaw_mul_fiberEventProb (key := spPlane C)
      (E := fun P fiber => spPlaneFiberErr1Local C a G ρ P fiber)]
    apply Finset.sum_congr rfl
    intro P _hP
    have hp :
        Probability.eventProb (fun ω : SubSpThree F d m => spPlane C ω = P) = p P := by
      simp [p, SubspaceVsPoint.subSpPlaneLaw, spPlane]
    rw [hp]
  have hsd : SubspaceVsPoint.statDist p q ≤ Claims.claim413PlaneSlack F := by
    simpa [p, q, Claims.claim413PlaneSlack] using
      SubspaceVsPoint.statDistPlane_le C
  have hw_nonneg : ∀ P : Plane F d, 0 ≤ w P := by
    intro P
    exact Probability.eventProb_nonneg _
  have hw_le_one : ∀ P : Plane F d, w P ≤ 1 := by
    intro P
    exact Probability.eventProb_le_one _
  have htransfer :=
    Claims.weightedMass_le_of_statDist_le p q w hw_nonneg hw_le_one hsd
  have huniform :
      ∑ P : Plane F d, q P * w P = spPlaneFiberErr1LocalAvg C a G ρ := by
    calc
      ∑ P : Plane F d, q P * w P =
          (Fintype.card (Plane F d) : ℝ)⁻¹ * ∑ P : Plane F d, w P := by
            simp [q, ← Finset.mul_sum]
      _ = spPlaneFiberErr1LocalAvg C a G ρ := by
            unfold spPlaneFiberErr1LocalAvg Probability.avg
            simp [w, div_eq_mul_inv, mul_comm]
  calc
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr1Sample C a G ρ ω)
        = ∑ P : Plane F d, p P * w P := hdecomp
    _ ≤ (∑ P : Plane F d, q P * w P) + Claims.claim413PlaneSlack F := htransfer
    _ = spPlaneFiberErr1LocalAvg C a G ρ + Claims.claim413PlaneSlack F := by
      rw [huniform]

omit [DecidableEq F] in
/-- Seeded form of `spChartErr1Sample_eventProb_le_fiberAvg_add_slack`: averaging over the
seed keeps the same slack `claim413PlaneSlack`. -/
theorem spChartErr1Sample_seeded_eventProb_le_fiberAvg_add_slack
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr1Sample C a (G sample.1) ρ sample.2) ≤
        Probability.avg (fun ξ : Ξ => spPlaneFiberErr1LocalAvg C a (G ξ) ρ) +
          Claims.claim413PlaneSlack F := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right
    (fun sample : Ξ × SubSpThree F d m =>
      spChartErr1Sample C a (G sample.1) ρ sample.2)]
  have hfiber :
      ∀ ξ : Ξ,
        Probability.eventProb (fun ω : SubSpThree F d m =>
          spChartErr1Sample C a (G ξ) ρ ω) ≤
            spPlaneFiberErr1LocalAvg C a (G ξ) ρ + Claims.claim413PlaneSlack F := by
    intro ξ
    exact spChartErr1Sample_eventProb_le_fiberAvg_add_slack C a (G ξ) ρ
  calc
    Probability.avg (fun ξ : Ξ =>
        Probability.eventProb (fun ω : SubSpThree F d m =>
          spChartErr1Sample C a (G ξ) ρ ω))
        ≤ Probability.avg (fun ξ : Ξ =>
            spPlaneFiberErr1LocalAvg C a (G ξ) ρ + Claims.claim413PlaneSlack F) :=
          Probability.avg_le_avg' hfiber
    _ = Probability.avg (fun ξ : Ξ => spPlaneFiberErr1LocalAvg C a (G ξ) ρ) +
          Claims.claim413PlaneSlack F := by
        rw [Probability.avg_add_const]

omit [DecidableEq F] in
/-- Seeded per-sample `Err₁` has probability at most the seed average of the probability of
`spErr1plane` for the random plane prover of a random fiber choice, plus `claim413PlaneSlack`. -/
theorem spChartErr1Sample_seeded_eventProb_le_randomFiberChoice_spErr1plane_add_slack
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr1Sample C a (G sample.1) ρ sample.2) ≤
        Probability.avg (fun ξ : Ξ =>
          Probability.eventProb (fun sample : spPlaneFiberChoice (F := F) C × Plane F d =>
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.1) (G ξ))
              ρ sample.2)) + Claims.claim413PlaneSlack F := by
  have h :=
    spChartErr1Sample_seeded_eventProb_le_fiberAvg_add_slack C a G ρ
  refine h.trans_eq ?_
  apply congrArg (fun e : ℝ => e + Claims.claim413PlaneSlack F)
  apply Probability.avg_eq_of_const
  intro ξ
  exact spPlaneFiberErr1LocalAvg_eq_randomFiberChoice_spErr1plane C a (G ξ) ρ

omit [DecidableEq F] in
/-- Seeded per-sample `Err₁` has probability at most that of `spErr1plane` under the joint
sampler (seed, independent random fiber choice, uniform raw plane), plus
`claim413PlaneSlack`. -/
theorem spChartErr1Sample_seeded_eventProb_le_jointRandomFiberChoice_spErr1plane_add_slack
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr1Sample C a (G sample.1) ρ sample.2) ≤
        Probability.eventProb
          (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
              ρ sample.2.2) + Claims.claim413PlaneSlack F := by
  have h :=
    spChartErr1Sample_seeded_eventProb_le_randomFiberChoice_spErr1plane_add_slack C a G ρ
  have hprod :
      Probability.eventProb
          (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
              ρ sample.2.2) =
        Probability.avg (fun ξ : Ξ =>
          Probability.eventProb (fun sample : spPlaneFiberChoice (F := F) C × Plane F d =>
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.1) (G ξ))
              ρ sample.2)) := by
    rw [Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
        spChartErr1Sample C a (G sample.1) ρ sample.2)
        ≤ Probability.avg (fun ξ : Ξ =>
            Probability.eventProb (fun sample : spPlaneFiberChoice (F := F) C × Plane F d =>
              spErr1plane d r a
                (planeProverOfSubspaceChartChoice C
                  (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.1) (G ξ))
                ρ sample.2)) + Claims.claim413PlaneSlack F := h
    _ =
        Probability.eventProb
          (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
              ρ sample.2.2) + Claims.claim413PlaneSlack F := by
        rw [← hprod]

/-- Per-sample chart `Err₂`: the chart error `spChartErr` holds, but per-sample `Err₁` does
not, so some permissible ambient LDF restricts to `g^U|_P` on the sampled plane while none
restricts to `g^U` on the whole subspace. -/
def spChartErr2Sample {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    (ρ : ℝ) (ω : SubSpThree F d m) : Prop :=
  spChartErr C a G ρ ω ∧ ¬ spChartErr1Sample C a G ρ ω

instance {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    DecidablePred (spChartErr1Sample C a G ρ) := fun _ => Classical.dec _

instance {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    DecidablePred (spChartErr2Sample C a G ρ) := fun _ => Classical.dec _

omit [DecidableEq F] in
/-- The chart error is contained in the union of per-sample `Err₁` and per-sample `Err₂`. -/
theorem spChartErr_sub_sample {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ)
    (ω : SubSpThree F d m) :
    spChartErr C a G ρ ω →
      spChartErr1Sample C a G ρ ω ∨ spChartErr2Sample C a G ρ ω := by
  intro hErr
  by_cases h1 : spChartErr1Sample C a G ρ ω
  · exact Or.inl h1
  · exact Or.inr ⟨hErr, h1⟩

/-- **Chart `Err₃(f)`**: the global LDF `f` restricts to the prover's plane-LDF on
the sampled plane, but does not restrict to the active chart LDF on the whole sampled
subspace chart. -/
def Err3SPChart {d m r : ℕ} (C : CommonFlat F d m) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (f : LDF F d r)
    (ω : SubSpThree F d m) : Prop :=
  ¬ restrictsToSubspaceChartLDF C f G ω ∧ restrictsToPlaneLDF f prv (spPlane C ω)

/-- Per-sample chart `Err₃(f)`: `f` restricts to the per-sample plane restriction `g^U|_P` on
the sampled plane, but not to `g^U` on the whole sampled subspace. Unlike `Err3SPChart`, it
involves no global plane prover. -/
def Err3SPChartSample {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) (f : LDF F d r)
    (ω : SubSpThree F d m) : Prop :=
  ¬ restrictsToSubspaceChartLDF C f G ω ∧
    restrictsToPlaneLDF f (fun _ => spPlaneSamplePlaneLDF (F := F) C G ω) (spPlane C ω)

instance {d m r : ℕ} (C : CommonFlat F d m) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (f : LDF F d r) :
    DecidablePred (Err3SPChart C prv G f) := fun _ => Classical.dec _

instance {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) (f : LDF F d r) :
    DecidablePred (Err3SPChartSample C G f) := fun _ => Classical.dec _

omit [Fintype F] [DecidableEq F] in
/-- If `f` does not restrict to the chart LDF assigned to `V`, then the parameter-space
restriction polynomial `f|_V` is distinct from that chart polynomial. -/
theorem spRestrictLDF_poly_ne_of_chartProver {d m r : ℕ}
    (C : CommonFlat F d m) (G : SubSpRand F d → LDF F (m + 3) r)
    (f : LDF F d r) (ω : SubSpThree F d m)
    (hne : ¬ restrictsToSubspaceChartLDF C f G ω) :
    (spRestrictLDF C ω.1 f).poly ≠ (G ω.1).poly := by
  intro hpoly
  apply hne
  intro p
  calc
    f.eval (subSpPoint C ω.1 p.1 p.2)
        = (spRestrictLDF C ω.1 f).eval (spActiveParam p) :=
          (spRestrictLDF_eval_spActiveParam C ω.1 f p).symm
    _ = (G ω.1).eval (spActiveParam p) := by
          unfold LDF.eval
          rw [hpoly]

/-- Schwartz–Zippel for a fixed subspace `V`: if the restriction `f|_V` and the chart LDF `g`
have distinct polynomials, the probability over a uniform chart parameter that they agree is at
most `r / |F|`. -/
theorem testPoint_agree_chart_eventProb_le {d m r : ℕ} (C : CommonFlat F d m)
    (V : SubSpRand F d) (f : LDF F d r) (g : LDF F (m + 3) r)
    (hpoly : (spRestrictLDF C V f).poly ≠ g.poly) :
    Probability.eventProb (fun p : SubSpParam F m =>
        f.eval (subSpPoint C V p.1 p.2) = g.eval (spActiveParam p)) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hreindex :
      Probability.eventProb (fun p : SubSpParam F m =>
          f.eval (subSpPoint C V p.1 p.2) = g.eval (spActiveParam p)) =
        Probability.eventProb (fun x : Fin (m + 3) → F =>
          (spRestrictLDF C V f).eval x = g.eval x) := by
    rw [← DHK.eventProb_comp_equiv (Fin.appendEquiv m 3)
        (fun x : Fin (m + 3) → F =>
          (spRestrictLDF C V f).eval x = g.eval x)]
    congr 1
    funext p
    have he : (Fin.appendEquiv m 3) p = spActiveParam p := by
      funext a
      rw [Fin.appendEquiv_apply]
      rfl
    rw [he, spRestrictLDF_eval_spActiveParam C V f p]
  rw [hreindex]
  exact LDF.disagree_fraction hpoly

/-- The bound `Pr[Err₃(f)] ≤ r / |F|` for chart `Err₃`, under the hypothesis `hbase` that the
plane prover agrees with the active chart LDF at the test point of every sample. The proof is
the paper's conditional bound `Pr[Err₃(f) | U = V] ≤ r / |F|`: condition on the sampled subspace
`V`, compare `f|_V` with the chart polynomial `G V`, and use `hbase` to turn plane restriction
into agreement at the test point. -/
theorem Err3SPChart_eventProb_le {d m r : ℕ} (C : CommonFlat F d m)
    (prv : PlaneProver F d r) (G : SubSpRand F d → LDF F (m + 3) r)
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
        (G ω.1).eval (subSpThreeParam ω 0))
    (f : LDF F d r) :
    Probability.eventProb (fun ω : SubSpThree F d m => Err3SPChart C prv G f ω) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := SubSpRand F d)
    (B := SubSpParam F m × SubSpParam F m × SubSpParam F m)
    (fun ω : SubSpThree F d m => Err3SPChart C prv G f ω) ?_
  intro V
  by_cases hpoly : (spRestrictLDF C V f).poly = (G V).poly
  · have hempty : ∀ rest : SubSpParam F m × SubSpParam F m × SubSpParam F m,
        ¬ Err3SPChart C prv G f (V, rest) := by
      intro rest hErr
      exact spRestrictLDF_poly_ne_of_chartProver C G f (V, rest) hErr.1 hpoly
    rw [show (fun b : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
          (fun ω : SubSpThree F d m => Err3SPChart C prv G f ω) (V, b)) =
          (fun _ => False) from
        funext (fun rest => eq_false (hempty rest))]
    rw [Probability.eventProb_false]
    positivity
  · refine Probability.eventProb_prod_rightAssoc_le_of_first_fiber_bound
      (A := SubSpParam F m) (B := SubSpParam F m) (C := SubSpParam F m)
      (fun rest : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
        Err3SPChart C prv G f (V, rest)) ?_
    intro p1 p2
    refine le_trans (Probability.eventProb_mono ?_)
      (testPoint_agree_chart_eventProb_le C V f (G V) hpoly)
    intro p0 hErr
    have hplane := hErr.2 0 0
    have hbasePoint :
        (spPlane C (V, p0, p1, p2)).embed 0 0 = subSpPoint C V p0.1 p0.2 := by
      rw [Plane.embed_zero]
      rfl
    have hzero : (fun _ : Fin 2 => (0 : F)) =
        (fun i : Fin 2 => if i = 0 then (0 : F) else 0) := by
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    have hbaseEval :
        (prv (spPlane C (V, p0, p1, p2))).eval
            (fun i : Fin 2 => if i = 0 then (0 : F) else 0) =
          (G V).eval (spActiveParam p0) := by
      rw [← hzero, hbase (V, p0, p1, p2)]
      rfl
    rw [hbasePoint] at hplane
    rw [hplane, hbaseEval]

/-- The bound `Pr[Err₃(f)] ≤ r / |F|` for per-sample chart `Err₃`. The proof is that of
`Err3SPChart_eventProb_le`, with the base-point identity supplied by
`spPlaneSamplePlaneLDF_eval_zero` instead of a hypothesis on a global plane prover. -/
theorem Err3SPChartSample_eventProb_le {d m r : ℕ} (C : CommonFlat F d m)
    (G : SubSpRand F d → LDF F (m + 3) r) (f : LDF F d r) :
    Probability.eventProb (fun ω : SubSpThree F d m => Err3SPChartSample C G f ω) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := SubSpRand F d)
    (B := SubSpParam F m × SubSpParam F m × SubSpParam F m)
    (fun ω : SubSpThree F d m => Err3SPChartSample C G f ω) ?_
  intro V
  by_cases hpoly : (spRestrictLDF C V f).poly = (G V).poly
  · have hempty : ∀ rest : SubSpParam F m × SubSpParam F m × SubSpParam F m,
        ¬ Err3SPChartSample C G f (V, rest) := by
      intro rest hErr
      exact spRestrictLDF_poly_ne_of_chartProver C G f (V, rest) hErr.1 hpoly
    rw [show (fun b : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
          (fun ω : SubSpThree F d m => Err3SPChartSample C G f ω) (V, b)) =
          (fun _ => False) from
        funext (fun rest => eq_false (hempty rest))]
    rw [Probability.eventProb_false]
    positivity
  · refine Probability.eventProb_prod_rightAssoc_le_of_first_fiber_bound
      (A := SubSpParam F m) (B := SubSpParam F m) (C := SubSpParam F m)
      (fun rest : SubSpParam F m × SubSpParam F m × SubSpParam F m =>
        Err3SPChartSample C G f (V, rest)) ?_
    intro p1 p2
    refine le_trans (Probability.eventProb_mono ?_)
      (testPoint_agree_chart_eventProb_le C V f (G V) hpoly)
    intro p0 hErr
    have hplane := hErr.2 0 0
    have hbasePoint :
        (spPlane C (V, p0, p1, p2)).embed 0 0 = subSpPoint C V p0.1 p0.2 := by
      rw [Plane.embed_zero]
      rfl
    have hzero : (fun i : Fin 2 => if i = 0 then (0 : F) else 0) =
        (fun _ : Fin 2 => 0) := by
      funext i
      fin_cases i <;> simp
    rw [hbasePoint] at hplane
    rw [hzero, spPlaneSamplePlaneLDF_eval_zero C G (V, p0, p1, p2)] at hplane
    simpa [subSpThreeParam] using hplane

omit [DecidableEq F] in
/-- Per-sample `Err₂` is contained in the union of the events `Err3SPChartSample f` over the
permissible ambient LDFs `f`. -/
theorem spChartErr2Sample_subset_iUnion_Err3Sample {d m r : ℕ}
    (C : CommonFlat F d m) (a : (Fin d → F) → F)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) (Per : Finset (LDF F d r))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (ω : SubSpThree F d m) :
    spChartErr2Sample C a G ρ ω →
      ∃ f : ↥Per, Err3SPChartSample C G (f : LDF F d r) ω := by
  rintro ⟨hErr, hnot1⟩
  have hex : ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧
        restrictsToPlaneLDF f
          (fun _ => spPlaneSamplePlaneLDF (F := F) C G ω) (spPlane C ω) := by
    by_contra hno
    exact hnot1 ⟨hErr.1, hno⟩
  obtain ⟨f, hf_perm, hf_plane⟩ := hex
  have hf_notU : ¬ restrictsToSubspaceChartLDF C f G ω := by
    intro hsub
    exact hErr.2 ⟨f, hf_perm, hsub⟩
  exact ⟨⟨f, hPer_mem f hf_perm⟩, hf_notU, hf_plane⟩

/-- The bound `Pr[Err₂] ≤ ρ` of the proof of Claim 4.16, for per-sample `Err₂`: a union bound
over the finite set `Per` of permissible LDFs, using `Err3SPChartSample_eventProb_le`, the count
`|Per| · ρ ≤ 2`, and the hypothesis `2r / |F| ≤ ρ²`. -/
theorem spChartErr2Sample_eventProb_le {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r)
    {ρ : ℝ} (hρ : 0 < ρ) (hF : 0 < (Fintype.card F : ℝ))
    (Per : Finset (LDF F d r))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2Sample C a G ρ ω) ≤ ρ := by
  classical
  have hcount_raw : (Per.card : ℝ) * ρ ≤ 2 :=
    PCP.DFKRS.ldf_permissible_count_le a ρ Per h_distinct
      (fun p hp => by
        rw [← Claims.ldfPointAgreementFraction_eq_eventProb_symm]
        exact h_perm p hp)
      h_gap_count
  have hcard : (Fintype.card ↥Per : ℝ) = (Per.card : ℝ) := by
    rw [Fintype.card_coe]
  have hcount : (Fintype.card ↥Per : ℝ) ≤ 2 / ρ := by
    rw [hcard, le_div_iff₀ hρ]
    exact hcount_raw
  have hunion :
      Probability.eventProb (fun ω : SubSpThree F d m =>
          ∃ f : ↥Per, Err3SPChartSample C G (f : LDF F d r) ω) ≤
        2 * r / (ρ * Fintype.card F) :=
    Claims.claim_4_16_err2_bound (F := F)
      (Err3 := fun (f : ↥Per) ω => Err3SPChartSample C G (f : LDF F d r) ω)
      hcount (fun f => Err3SPChartSample_eventProb_le C G (f : LDF F d r))
  have hmono :
      Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2Sample C a G ρ ω) ≤
        Probability.eventProb (fun ω : SubSpThree F d m =>
          ∃ f : ↥Per, Err3SPChartSample C G (f : LDF F d r) ω) := by
    refine Probability.eventProb_mono ?_
    intro ω hω
    exact spChartErr2Sample_subset_iUnion_Err3Sample C a G ρ Per hPer_mem ω hω
  have harith : 2 * (r : ℝ) / (ρ * Fintype.card F) ≤ ρ :=
    Claims.err2_le_rho hρ hF h_gap
  calc
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2Sample C a G ρ ω)
        ≤ Probability.eventProb (fun ω : SubSpThree F d m =>
            ∃ f : ↥Per, Err3SPChartSample C G (f : LDF F d r) ω) := hmono
    _ ≤ 2 * r / (ρ * Fintype.card F) := hunion
    _ ≤ ρ := harith

/-- Seeded form of `spChartErr2Sample_eventProb_le`: the seed may choose the active chart
family, while the point table stays fixed. -/
theorem spChartErr2Sample_seeded_eventProb_le
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : Ξ → SubSpRand F d → LDF F (m + 3) r)
    {ρ : ℝ} (hρ : 0 < ρ) (hF : 0 < (Fintype.card F : ℝ))
    (Per : Ξ → Finset (LDF F d r))
    (hPer_mem : ∀ (ξ : Ξ) (f : LDF F d r),
      ρ ≤ ldfPointAgreementFraction a f → f ∈ Per ξ)
    (h_distinct : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ∀ q ∈ Per ξ, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ∀ ξ : Ξ,
      (((Per ξ).card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr2Sample C a (G sample.1) ρ sample.2) ≤ ρ := by
  classical
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := SubSpThree F d m)
    (E := fun sample : Ξ × SubSpThree F d m =>
      spChartErr2Sample C a (G sample.1) ρ sample.2) ?_
  intro ξ
  exact spChartErr2Sample_eventProb_le C a (G ξ) hρ hF (Per ξ)
    (hPer_mem ξ) (h_distinct ξ) (h_perm ξ) (h_gap_count ξ) h_gap

omit [DecidableEq F] in
/-- The Claim 4.16 bound from its two halves: if per-sample `Err₁` has probability at most
`A · ρ^(1/3)` and per-sample `Err₂` at most `ρ`, with `0 < ρ ≤ 1`, then the chart error has
probability at most `(A + 1) · ρ^(1/3)`. -/
theorem spChartErr_bound_from_sampleErr1_bound {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r) {ρ A : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (h1 : Probability.eventProb (fun ω : SubSpThree F d m =>
      spChartErr1Sample C a G ρ ω) ≤ A * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb (fun ω : SubSpThree F d m =>
      spChartErr2Sample C a G ρ ω) ≤ ρ) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr C a G ρ ω) ≤
      (A + 1) * ρ ^ ((1 : ℝ) / 3) := by
  let Err1 : SubSpThree F d m → Prop := fun ω => spChartErr1Sample C a G ρ ω
  let Err2 : SubSpThree F d m → Prop := fun ω => spChartErr2Sample C a G ρ ω
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  have hsub : ∀ ω : SubSpThree F d m,
      spChartErr C a G ρ ω → Err1 ω ∨ Err2 ω := by
    intro ω hErr
    exact spChartErr_sub_sample C a G ρ ω hErr
  calc
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr C a G ρ ω)
        ≤ Probability.eventProb (fun ω : SubSpThree F d m => Err1 ω ∨ Err2 ω) :=
          Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 :=
          DHK.eventProb_or_le Err1 Err2
    _ ≤ A * ρ ^ ((1 : ℝ) / 3) + ρ :=
          add_le_add h1 h2
    _ ≤ A * ρ ^ ((1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) := by
          linarith
    _ = (A + 1) * ρ ^ ((1 : ℝ) / 3) := by
          ring

omit [DecidableEq F] in
/-- Seeded form of `spChartErr_bound_from_sampleErr1_bound`. -/
theorem spChartErr_seeded_bound_from_sampleErr1_bound
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : Ξ → SubSpRand F d → LDF F (m + 3) r)
    {ρ A : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (h1 : Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr1Sample C a (G sample.1) ρ sample.2) ≤ A * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr2Sample C a (G sample.1) ρ sample.2) ≤ ρ) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr C a (G sample.1) ρ sample.2) ≤
        (A + 1) * ρ ^ ((1 : ℝ) / 3) := by
  let Err1 : Ξ × SubSpThree F d m → Prop := fun sample =>
    spChartErr1Sample C a (G sample.1) ρ sample.2
  let Err2 : Ξ × SubSpThree F d m → Prop := fun sample =>
    spChartErr2Sample C a (G sample.1) ρ sample.2
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  have hsub : ∀ sample : Ξ × SubSpThree F d m,
      spChartErr C a (G sample.1) ρ sample.2 → Err1 sample ∨ Err2 sample := by
    intro sample hErr
    exact spChartErr_sub_sample C a (G sample.1) ρ sample.2 hErr
  calc
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
        spChartErr C a (G sample.1) ρ sample.2)
        ≤ Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
            Err1 sample ∨ Err2 sample) :=
          Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 :=
          DHK.eventProb_or_le Err1 Err2
    _ ≤ A * ρ ^ ((1 : ℝ) / 3) + ρ :=
          add_le_add h1 h2
    _ ≤ A * ρ ^ ((1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) := by
          linarith
    _ = (A + 1) * ρ ^ ((1 : ℝ) / 3) := by
          ring

omit [DecidableEq F] in
/-- Seeded Claim 4.16 bound from the joint fiber sampler: if `spErr1plane` for the plane
prover of a random fiber choice has probability at most `A · ρ^(1/3)` under (seed, fiber choice,
uniform raw plane), and seeded per-sample `Err₂` at most `ρ`, then the seeded chart error has
probability at most `(A + 1) · ρ^(1/3) + claim413PlaneSlack`. -/
theorem spChartErr_seeded_bound_from_jointFiberErr1_bound
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : Ξ → SubSpRand F d → LDF F (m + 3) r)
    {ρ A : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hjoint :
      Probability.eventProb
        (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
          spErr1plane d r a
            (planeProverOfSubspaceChartChoice C
              (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
            ρ sample.2.2) ≤
          A * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr2Sample C a (G sample.1) ρ sample.2) ≤ ρ) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr C a (G sample.1) ρ sample.2) ≤
        (A + 1) * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  let Err1 : Ξ × SubSpThree F d m → Prop := fun sample =>
    spChartErr1Sample C a (G sample.1) ρ sample.2
  let Err2 : Ξ × SubSpThree F d m → Prop := fun sample =>
    spChartErr2Sample C a (G sample.1) ρ sample.2
  have hErr1_transport :
      Probability.eventProb Err1 ≤
        Probability.eventProb
          (fun sample : Ξ × (spPlaneFiberChoice (F := F) C × Plane F d) =>
            spErr1plane d r a
              (planeProverOfSubspaceChartChoice C
                (planeSubspaceChartChoiceOfFiberChoice (F := F) C sample.2.1) (G sample.1))
              ρ sample.2.2) + Claims.claim413PlaneSlack F := by
    exact spChartErr1Sample_seeded_eventProb_le_jointRandomFiberChoice_spErr1plane_add_slack
      C a G ρ
  have hErr1 :
      Probability.eventProb Err1 ≤
        A * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
    hErr1_transport.trans (add_le_add hjoint le_rfl)
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  have hsub : ∀ sample : Ξ × SubSpThree F d m,
      spChartErr C a (G sample.1) ρ sample.2 → Err1 sample ∨ Err2 sample := by
    intro sample hErr
    exact spChartErr_sub_sample C a (G sample.1) ρ sample.2 hErr
  calc
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
        spChartErr C a (G sample.1) ρ sample.2)
        ≤ Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
            Err1 sample ∨ Err2 sample) :=
          Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 :=
          DHK.eventProb_or_le Err1 Err2
    _ ≤ (A * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) + ρ :=
          add_le_add hErr1 h2
    _ ≤ (A * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) +
          ρ ^ ((1 : ℝ) / 3) := by
          linarith
    _ = (A + 1) * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
          ring

/--
Change to a random plane assignment, as in the bound on `Pr[Err₁]` in the proof of Claim 4.16.

Choose a finite plane assignment `choice : Plane F d → Y` independently of the SP sample and
evaluate it at the sampled plane. Claim 4.13 replaces the sampled plane by a uniform raw plane,
up to `claim413PlaneSlack`, and `Probability.eventProb_randomFunction_evalAt_event_eq_product`
replaces the random table evaluated at that plane by an independent uniform value in `Y`. This
is the probabilistic content of the paper's remark that Claim 4.12 extends to random plane
assignments.
-/
theorem randomPlaneAssignment_spPlane_eventProb_le_product
    {d m : ℕ} (C : CommonFlat F d m) {Y : Type*} [Fintype Y] [Nonempty Y]
    (E : Plane F d → Y → Prop) :
    Probability.eventProb (fun sample : (Plane F d → Y) × SubSpThree F d m =>
      E (spPlane C sample.2) (sample.1 (spPlane C sample.2))) ≤
          Probability.eventProb (fun sample : Plane F d × Y => E sample.1 sample.2) +
          Claims.claim413PlaneSlack F := by
  classical
  have : Nonempty (Plane F d) :=
    ⟨{ base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }⟩
  have hcouple :
      Probability.eventProb (fun sample : (Plane F d → Y) × SubSpThree F d m =>
        E (spPlane C sample.2) (sample.1 (spPlane C sample.2))) ≤
          Probability.eventProb (fun sample : (Plane F d → Y) × Plane F d =>
            E sample.2 (sample.1 sample.2)) +
            Claims.claim413PlaneSlack F := by
    simpa [spPlane] using
      Claims.claim_4_13_seeded_plane_event_coupling
        (F := F) (Ξ := Plane F d → Y) C (fun choice P => E P (choice P))
  have htable :
      Probability.eventProb (fun sample : (Plane F d → Y) × Plane F d =>
        E sample.2 (sample.1 sample.2)) =
          Probability.eventProb (fun sample : Plane F d × Y => E sample.1 sample.2) := by
    simpa using
      Probability.eventProb_randomFunction_evalAt_event_eq_product
        (X := Plane F d) (Y := Y) (Z := Plane F d)
        (index := fun P : Plane F d => P) (E := fun P y => E P y)
  rw [htable] at hcouple
  exact hcouple

/--
Dependent form of `randomPlaneAssignment_spPlane_eventProb_le_product`: the value assigned to a
raw plane `P` lies in a finite type `Y P` depending on `P`, such as the SP fiber over `P`.
-/
theorem randomDependentPlaneAssignment_spPlane_eventProb_le_avg
    {d m : ℕ} (C : CommonFlat F d m)
    {Y : Plane F d → Type*} [∀ P : Plane F d, Fintype (Y P)]
    [∀ P : Plane F d, Nonempty (Y P)]
    (E : ∀ P : Plane F d, Y P → Prop) :
    Probability.eventProb (fun sample : ((P : Plane F d) → Y P) × SubSpThree F d m =>
      E (spPlane C sample.2) (sample.1 (spPlane C sample.2))) ≤
        Probability.avg (fun P : Plane F d => Probability.eventProb (fun y : Y P => E P y)) +
          Claims.claim413PlaneSlack F := by
  classical
  have : Nonempty (Plane F d) :=
    ⟨{ base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }⟩
  have hcouple :
      Probability.eventProb (fun sample : ((P : Plane F d) → Y P) × SubSpThree F d m =>
        E (spPlane C sample.2) (sample.1 (spPlane C sample.2))) ≤
          Probability.eventProb (fun sample : ((P : Plane F d) → Y P) × Plane F d =>
            E sample.2 (sample.1 sample.2)) +
            Claims.claim413PlaneSlack F := by
    simpa [spPlane] using
      Claims.claim_4_13_seeded_plane_event_coupling
        (F := F) (Ξ := (P : Plane F d) → Y P) C
        (fun choice P => E P (choice P))
  have htable :
      Probability.eventProb (fun sample : ((P : Plane F d) → Y P) × Plane F d =>
        E sample.2 (sample.1 sample.2)) =
          Probability.avg (fun P : Plane F d => Probability.eventProb (fun y : Y P => E P y)) := by
    simpa using
      Probability.eventProb_dependentRandomFunction_evalAt_event_eq_avg
        (X := Plane F d) (Y := Y) (Z := Plane F d)
        (index := fun P : Plane F d => P) (E := fun P y => E P y)
  rw [htable] at hcouple
  exact hcouple

/--
`randomPlaneAssignment_spPlane_eventProb_le_product` for a random assignment of plane LDFs and
the local one-plane `Err₁` event `spErr1planeLocal`.
-/
theorem randomPlaneLDFAssignment_spErr1plane_eventProb_le_product
    {d m r : ℕ} (C : CommonFlat F d m) (a : (Fin d → F) → F) (ρ : ℝ) :
    Probability.eventProb (fun sample : (Plane F d → LDF F 2 r) × SubSpThree F d m =>
      spErr1plane d r a sample.1 ρ (spPlane C sample.2)) ≤
        Probability.eventProb (fun sample : Plane F d × LDF F 2 r =>
          spErr1planeLocal d r a ρ sample.1 sample.2) +
          Claims.claim413PlaneSlack F := by
  classical
  have : Nonempty (LDF F 2 r) := ⟨LDF.zero 2 r⟩
  have h :=
    randomPlaneAssignment_spPlane_eventProb_le_product
      (F := F) C (Y := LDF F 2 r)
      (fun P g => spErr1planeLocal d r a ρ P g)
  simpa [spErr1plane_iff_spErr1planeLocal] using h

/--
`randomDependentPlaneAssignment_spPlane_eventProb_le_avg` for the SP fibers: the value over a
raw plane is a sample in its fiber, which selects the containing subspace, and the event reads
the induced plane LDF `g^P = g^U|_P`.
-/
theorem randomPlaneFiberAssignment_spErr1planeLocal_eventProb_le_avg
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) :
    Probability.eventProb (spPlaneFiberChoiceErr1Local C a G ρ) ≤
      spPlaneFiberErr1LocalAvg C a G ρ + Claims.claim413PlaneSlack F := by
  change
    Probability.eventProb (fun sample : spPlaneFiberChoice (F := F) C × SubSpThree F d m =>
      spPlaneFiberErr1Local C a G ρ (spPlane C sample.2)
        (sample.1 (spPlane C sample.2))) ≤
      Probability.avg (fun P : Plane F d =>
        Probability.eventProb (fun fiber : spPlaneFiberSample (F := F) C P =>
          spPlaneFiberErr1Local C a G ρ P fiber)) + Claims.claim413PlaneSlack F
  exact randomDependentPlaneAssignment_spPlane_eventProb_le_avg C
    (spPlaneFiberErr1Local C a G ρ)

omit [DecidableEq F] in
/-- Chart `Err₂` is contained in the union of chart `Err₃(f)` over the permissible LDFs. -/
theorem spChartErr2_subset_iUnion_Err3 {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) (ρ : ℝ) (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
        (G ω.1).eval (subSpThreeParam ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (ω : SubSpThree F d m) :
    spChartErr2 C a prv G ρ ω → ∃ f : ↥Per, Err3SPChart C prv G (f : LDF F d r) ω := by
  rintro ⟨hErr, hnot1⟩
  have hbaseAgree :
      (prv (spPlane C ω)).eval (fun _ : Fin 2 => 0) = a (spPlane C ω).base := by
    rw [hbase ω]
    change (G ω.1).eval (subSpThreeParam ω 0) = a (subSpThreePt C ω 0)
    exact hErr.1
  have hex : ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToPlaneLDF f prv (spPlane C ω) := by
    unfold spErr1plane at hnot1
    push Not at hnot1
    exact hnot1 hbaseAgree
  obtain ⟨f, hf_perm, hf_plane⟩ := hex
  have hf_notU : ¬ restrictsToSubspaceChartLDF C f G ω := by
    intro hsub
    exact hErr.2 ⟨f, hf_perm, hsub⟩
  exact ⟨⟨f, hPer_mem f hf_perm⟩, hf_notU, hf_plane⟩

/-- The union bound for chart `Err₂` from a supplied bound `Pr[Err₃(f)] ≤ r / |F|` for each
permissible `f`. -/
theorem spChartErr2_eventProb_le {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
        (G ω.1).eval (subSpThreeParam ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (hErr3 : ∀ f : ↥Per,
      Probability.eventProb (fun ω : SubSpThree F d m => Err3SPChart C prv G (f : LDF F d r) ω) ≤
        (r : ℝ) / (Fintype.card F : ℝ))
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2 C a prv G ρ ω) ≤ ρ := by
  classical
  have hcount_raw : (Per.card : ℝ) * ρ ≤ 2 :=
    PCP.DFKRS.ldf_permissible_count_le a ρ Per h_distinct
      (fun p hp => by
        rw [← Claims.ldfPointAgreementFraction_eq_eventProb_symm]
        exact h_perm p hp)
      h_gap_count
  have hcard : (Fintype.card ↥Per : ℝ) = (Per.card : ℝ) := by
    rw [Fintype.card_coe]
  have hcount : (Fintype.card ↥Per : ℝ) ≤ 2 / ρ := by
    rw [hcard, le_div_iff₀ hρ]
    exact hcount_raw
  have hunion :
      Probability.eventProb (fun ω : SubSpThree F d m =>
          ∃ f : ↥Per, Err3SPChart C prv G (f : LDF F d r) ω) ≤
        2 * r / (ρ * Fintype.card F) :=
    Claims.claim_4_16_err2_bound (F := F)
      (Err3 := fun (f : ↥Per) ω => Err3SPChart C prv G (f : LDF F d r) ω)
      hcount hErr3
  have hmono :
      Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2 C a prv G ρ ω) ≤
        Probability.eventProb (fun ω : SubSpThree F d m =>
          ∃ f : ↥Per, Err3SPChart C prv G (f : LDF F d r) ω) := by
    refine Probability.eventProb_mono ?_
    intro ω hω
    exact spChartErr2_subset_iUnion_Err3 C a prv G ρ Per hbase hPer_mem ω hω
  have harith : 2 * (r : ℝ) / (ρ * Fintype.card F) ≤ ρ :=
    Claims.err2_le_rho hρ hF h_gap
  calc
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2 C a prv G ρ ω)
        ≤ Probability.eventProb (fun ω : SubSpThree F d m =>
            ∃ f : ↥Per, Err3SPChart C prv G (f : LDF F d r) ω) := hmono
    _ ≤ 2 * r / (ρ * Fintype.card F) := hunion
    _ ≤ ρ := harith

/-- The union bound for chart `Err₂`, with the bound on each `Err₃(f)` supplied by
`Err3SPChart_eventProb_le`. -/
theorem spChartErr2_eventProb_le_chartProver {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Finset (LDF F d r))
    (hbase : ∀ ω : SubSpThree F d m,
      (prv (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
        (G ω.1).eval (subSpThreeParam ω 0))
    (hPer_mem : ∀ f : LDF F d r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2 C a prv G ρ ω) ≤ ρ :=
  spChartErr2_eventProb_le C a prv G hρ hF Per hbase hPer_mem h_distinct h_perm
    h_gap_count (fun f => Err3SPChart_eventProb_le C prv G hbase (f : LDF F d r)) h_gap

/--
Seeded union bound for chart `Err₂`: the bound on `Pr[Err₂]` in the proof of Claim 4.16, with
an outer seed that may choose the plane prover and the active chart family. The point table `a`
is fixed.
-/
theorem spChartErr2_seeded_eventProb_le
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : Ξ → PlaneProver F d r)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Ξ → Finset (LDF F d r))
    (hbase : ∀ (ξ : Ξ) (ω : SubSpThree F d m),
      (prv ξ (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
        (G ξ ω.1).eval (subSpThreeParam ω 0))
    (hPer_mem : ∀ (ξ : Ξ) (f : LDF F d r),
      ρ ≤ ldfPointAgreementFraction a f → f ∈ Per ξ)
    (h_distinct : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ∀ q ∈ Per ξ, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ∀ ξ : Ξ,
      (((Per ξ).card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (hErr3 : ∀ ξ : Ξ, ∀ f : ↥(Per ξ),
      Probability.eventProb (fun ω : SubSpThree F d m =>
        Err3SPChart C (prv ξ) (G ξ) (f : LDF F d r) ω) ≤
          (r : ℝ) / (Fintype.card F : ℝ))
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr2 C a (prv sample.1) (G sample.1) ρ sample.2) ≤ ρ := by
  classical
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := SubSpThree F d m)
    (E := fun sample : Ξ × SubSpThree F d m =>
      spChartErr2 C a (prv sample.1) (G sample.1) ρ sample.2) ?_
  intro ξ
  exact spChartErr2_eventProb_le C a (prv ξ) (G ξ) hρ hF (Per ξ)
    (hbase ξ) (hPer_mem ξ) (h_distinct ξ) (h_perm ξ)
    (h_gap_count ξ) (hErr3 ξ) h_gap

/--
Seeded union bound for chart `Err₂`, with the bound on each `Err₃(f)` supplied by
`Err3SPChart_eventProb_le`.
-/
theorem spChartErr2_seeded_eventProb_le_chartProver
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : Ξ → PlaneProver F d r)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : 0 < (Fintype.card F : ℝ))
    (Per : Ξ → Finset (LDF F d r))
    (hbase : ∀ (ξ : Ξ) (ω : SubSpThree F d m),
      (prv ξ (spPlane C ω)).eval (fun _ : Fin 2 => 0) =
        (G ξ ω.1).eval (subSpThreeParam ω 0))
    (hPer_mem : ∀ (ξ : Ξ) (f : LDF F d r),
      ρ ≤ ldfPointAgreementFraction a f → f ∈ Per ξ)
    (h_distinct : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ∀ q ∈ Per ξ, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ (ξ : Ξ) (p : LDF F d r), p ∈ Per ξ →
      ρ ≤ ldfPointAgreementFraction a p)
    (h_gap_count : ∀ ξ : Ξ,
      (((Per ξ).card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr2 C a (prv sample.1) (G sample.1) ρ sample.2) ≤ ρ :=
  spChartErr2_seeded_eventProb_le C a prv G hρ hF Per hbase hPer_mem
    h_distinct h_perm h_gap_count
    (fun ξ f => Err3SPChart_eventProb_le C (prv ξ) (G ξ) (hbase ξ)
      (f : LDF F d r))
    h_gap

/-- Claim 4.16 for arbitrary active chart LDFs: if the plane event `spErr1plane` for `prv` has
probability at most `A · ρ^(1/3)` over a uniform raw plane, and chart `Err₂` at most `ρ`, then
the chart error has probability at most `(A + 1) · ρ^(1/3) + claim413PlaneSlack`. -/
theorem spChartErr_bound_from_planeErr1_bound {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : PlaneProver F d r)
    (G : SubSpRand F d → LDF F (m + 3) r) {ρ A : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hplane : Probability.eventProb (fun P₀ : Plane F d => spErr1plane d r a prv ρ P₀) ≤
      A * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb (fun ω : SubSpThree F d m => spChartErr2 C a prv G ρ ω) ≤ ρ) :
    Probability.eventProb (fun ω : SubSpThree F d m => spChartErr C a G ρ ω) ≤
      (A + 1) * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
  Claims.claim_4_16_sampler_const C
    (fun P₀ : Plane F d => spErr1plane d r a prv ρ P₀)
    hρ_pos hρ_le
    (fun ω hErr => spChartErr_sub C a prv G ρ ω hErr)
    hplane h2

/--
Seeded form of `spChartErr_bound_from_planeErr1_bound`.

The seed chooses the plane prover and the active chart family, while the point table `a` stays
fixed; this is the sense in which the paper's Claim 4.12 extends to random plane assignments.
The seeded plane coupling of Claim 4.13 moves the plane bound to the SP sampler, and the seeded
`Err₂` bound controls the rest.
-/
theorem spChartErr_seeded_bound_from_planeErr1_bound
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m r : ℕ} (C : CommonFlat F d m)
    (a : (Fin d → F) → F) (prv : Ξ → PlaneProver F d r)
    (G : Ξ → SubSpRand F d → LDF F (m + 3) r) {ρ A : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hplane : Probability.eventProb (fun sample : Ξ × Plane F d =>
      spErr1plane d r a (prv sample.1) ρ sample.2) ≤ A * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr2 C a (prv sample.1) (G sample.1) ρ sample.2) ≤ ρ) :
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
      spChartErr C a (G sample.1) ρ sample.2) ≤
      (A + 1) * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  let Err1 : Ξ × SubSpThree F d m → Prop := fun sample =>
    spErr1plane d r a (prv sample.1) ρ (spPlane C sample.2)
  let Err2 : Ξ × SubSpThree F d m → Prop := fun sample =>
    spChartErr2 C a (prv sample.1) (G sample.1) ρ sample.2
  have hcouple :
      Probability.eventProb Err1 ≤
        Probability.eventProb (fun sample : Ξ × Plane F d =>
          spErr1plane d r a (prv sample.1) ρ sample.2) +
            Claims.claim413PlaneSlack F :=
    Claims.claim_4_13_seeded_plane_event_coupling C
      (fun ξ P₀ => spErr1plane d r a (prv ξ) ρ P₀)
  have hErr1 :
      Probability.eventProb Err1 ≤
        A * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
    exact hcouple.trans (add_le_add hplane le_rfl)
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  have hsub : ∀ sample : Ξ × SubSpThree F d m,
      spChartErr C a (G sample.1) ρ sample.2 → Err1 sample ∨ Err2 sample := by
    intro sample hErr
    exact spChartErr_sub C a (prv sample.1) (G sample.1) ρ sample.2 hErr
  calc
    Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
        spChartErr C a (G sample.1) ρ sample.2)
        ≤ Probability.eventProb (fun sample : Ξ × SubSpThree F d m =>
            Err1 sample ∨ Err2 sample) :=
          Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 :=
          DHK.eventProb_or_le Err1 Err2
    _ ≤ (A * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) + ρ :=
          add_le_add hErr1 h2
    _ ≤ (A * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) +
          ρ ^ ((1 : ℝ) / 3) := by
          linarith
    _ = (A + 1) * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
          ring

/-- Under an active-feasible assignment (active variables hold `G`), the SP local test accepts
exactly when the active chart LDF agrees with the base assignment at the test point. -/
theorem concreteSPTargetReader_accepts_iff_spChartBase {d m s r : ℕ}
    (C : CommonFlat F d m) (hsr : s ≤ r) (G : SubSpRand F d → LDF F (m + 3) r)
    (ω : SubSpThree F d m) (A : SPConcreteVar F d m → F)
    (hactive :
      ∀ (V : SubSpRand F d) (u : Fin (m + 3) → F),
        A (Sum.inr (V, u)) = (G V).eval u) :
    (concreteSPTargetReader C hsr).accepts ω A ↔
      (G ω.1).eval (subSpThreeParam ω 0) = A (Sum.inl (subSpThreePt C ω 0)) := by
  constructor
  · intro hacc
    have hzero := hacc (spConsistencyForm C ω) (by
      change spConsistencyForm C ω ∈ [spConsistencyForm C ω]
      simp)
    have hsub :
        (G ω.1).eval (subSpThreeParam ω 0) -
            A (Sum.inl (subSpThreePt C ω 0)) = 0 := by
      have hraw :
          A (Sum.inr (ω.1, subSpThreeParam ω 0)) -
              A (Sum.inl (subSpThreePt C ω 0)) = 0 :=
        (spConsistencyForm_eval C ω A).symm.trans hzero
      simpa [hactive] using hraw
    exact sub_eq_zero.mp hsub
  · intro hbase L hL
    change L ∈ [spConsistencyForm C ω] at hL
    have hL' : L = spConsistencyForm C ω := List.mem_singleton.mp hL
    subst L
    have hraw :
        A (Sum.inr (ω.1, subSpThreeParam ω 0)) -
            A (Sum.inl (subSpThreePt C ω 0)) = 0 := by
      simpa [hactive] using sub_eq_zero.mpr hbase
    exact (spConsistencyForm_eval C ω A).trans hraw

/-- Under an active-feasible assignment, a local error of `concreteSPTargetReader` implies the
chart error `spChartErr`, the stronger event of the paper. The converse fails: a permissible
ambient LDF can match the queried tuple without agreeing with the active chart LDF on the whole
subspace. -/
theorem concreteSPTargetReader_isErroneous_to_spChartErr_of_activeAssignment
    {d m s r : ℕ} (C : CommonFlat F d m) (hsr : s ≤ r)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (ω : SubSpThree F d m) (ρ : ℝ) (A : SPConcreteVar F d m → F)
    (hactive :
      ∀ (V : SubSpRand F d) (u : Fin (m + 3) → F),
        A (Sum.inr (V, u)) = (G V).eval u) :
    (concreteSPTargetReader C hsr).isErroneous ω ρ A →
      spChartErr C ((concreteSPTargetReader C hsr).domainAssignment A) G ρ ω := by
  rintro ⟨hacc, hbad⟩
  refine ⟨?_, ?_⟩
  · have hbase :=
      (concreteSPTargetReader_accepts_iff_spChartBase C hsr G ω A hactive).mp hacc
    simpa [ConcreteTargetReader.domainAssignment, concreteSPTargetReader] using hbase
  · rintro ⟨f, hpermPoint, hrestrict⟩
    have hfperm :
        (spDomain F d s r hsr).IsPermissible ρ
          ((concreteSPTargetReader C hsr).domainAssignment A) f := by
      exact (spDomain_isPermissible_iff d s r hsr ρ
        ((concreteSPTargetReader C hsr).domainAssignment A) f).mpr hpermPoint
    rcases hbad f hfperm with ⟨i, hi⟩
    have hrestrict_i := restrictsToSubspaceChartLDF_subSpThreeParam C f G ω hrestrict i
    apply hi
    calc
      (concreteSPTargetReader C hsr).evaluator ω A i
          = A (Sum.inr (ω.1, subSpThreeParam ω i)) := by
            simp [ConcreteTargetReader.evaluator, concreteSPTargetReader]
      _ = (G ω.1).eval (subSpThreeParam ω i) := hactive ω.1 (subSpThreeParam ω i)
      _ = f.eval (subSpThreePt C ω i) := hrestrict_i.symm

/-- Soundness of `concreteSPTargetReader` for active-feasible assignments, from a bound on the
chart error. If `Pr[spChartErr C a G ρ] ≤ ε` for every point table `a`, then every assignment
whose active part is the chart family `G` has local error probability at most `ε`: such local
errors imply `spChartErr`, so the §4.2 chart bound applies. -/
theorem concreteSPTargetReader_activeSound_of_spChartErr_bound
    {d m s r : ℕ} (C : CommonFlat F d m) (hsr : s ≤ r)
    (G : SubSpRand F d → LDF F (m + 3) r) {ρ ε : ℝ}
    (hchart : ∀ a : (Fin d → F) → F,
      Probability.eventProb (fun ω : SubSpThree F d m => spChartErr C a G ρ ω) ≤ ε) :
    ∀ A : SPConcreteVar F d m → F,
      (∀ (V : SubSpRand F d) (u : Fin (m + 3) → F),
        A (Sum.inr (V, u)) = (G V).eval u) →
      Probability.eventProb (fun ω : SubSpThree F d m =>
        (concreteSPTargetReader C hsr).isErroneous ω ρ A) ≤ ε := by
  intro A hactive
  exact (Probability.eventProb_mono (fun ω hω =>
    concreteSPTargetReader_isErroneous_to_spChartErr_of_activeAssignment
      C hsr G ω ρ A hactive hω)).trans
    (hchart ((concreteSPTargetReader C hsr).domainAssignment A))

/-! ### The SP reader over the `SPRand` sampler -/

/-- The local SP consistency equation at the sampler base point. -/
def spRandConsistencyForm {d k : ℕ} (R : SPRand F d k) :
    LinearForm F (SPRandConcreteVar F d k) :=
  let active : SPRandConcreteVar F d k := Sum.inr (R, 0)
  let base : SPRandConcreteVar F d k := Sum.inl R.basePoint
  { coeff := fun v => if v = active then 1 else if v = base then -1 else 0
    const := 0
    support := {active, base} }

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem spRandConsistencyForm_eval {d k : ℕ} (R : SPRand F d k)
    (A : SPRandConcreteVar F d k → F) :
    (spRandConsistencyForm R).eval A =
      A (Sum.inr (R, 0)) - A (Sum.inl R.basePoint) := by
  simp [spRandConsistencyForm, LinearForm.eval, sub_eq_add_neg]

omit [Fintype F] [DecidableEq F] in
theorem spRandConsistencyForm_support_card_le {d k : ℕ} (R : SPRand F d k) :
    (spRandConsistencyForm R).support.card ≤ 2 := by
  simp [spRandConsistencyForm]

/-- The completeness assignment of `concreteSPRandTargetReader` for an LDF `f` of degree at
most `s`. -/
def concreteSPRandEncoding {d k s r : ℕ} (hsr : s ≤ r) (f : LDF F d s) :
    SPRandConcreteVar F d k → F
  | Sum.inl x => f.eval x
  | Sum.inr (R, u) => restrictLDF R (f.ofLE hsr) u

/--
The SP local reader over `SPRand`. It checks the sampled restriction at the base point of the
subspace and evaluates the restriction at the sampler's active query parameters.
-/
def concreteSPRandTargetReader {d k s r : ℕ} (hsr : s ≤ r) :
    ConcreteTargetReader (spDomain F d s r hsr) (SPRand F d k) k where
  Var := SPRandConcreteVar F d k
  varDecidableEq := Classical.decEq _
  xs := fun R i => R.activePoint i
  domainVar := Sum.inl
  localTests := fun R => [spRandConsistencyForm R]
  evaluators := fun R i => LinearForm.varForm (Sum.inr (R, R.activeQueries i))
  encoding := fun f => concreteSPRandEncoding hsr f
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f R L hL
    simp only [List.mem_singleton] at hL
    subst L
    simp [concreteSPRandEncoding, restrictLDF_zero]
    exact sub_eq_zero.mpr (LDF.ofLE_eval hsr f _)
  encoding_evaluator := by
    intro f R i
    simp [concreteSPRandEncoding, restrictLDF, SPRand.activePoint]
    exact LDF.ofLE_eval hsr f _

theorem concreteSPRandTargetReader_localTests {d k s r : ℕ} (hsr : s ≤ r)
    (R : SPRand F d k) :
    (concreteSPRandTargetReader hsr).localTests R = [spRandConsistencyForm R] := by
  rfl

theorem concreteSPRandTargetReader_evaluator {d k s r : ℕ} (hsr : s ≤ r)
    (R : SPRand F d k) (i : Fin k) :
    (concreteSPRandTargetReader hsr).evaluators R i =
      LinearForm.varForm (Sum.inr (R, R.activeQueries i)) := by
  rfl

theorem concreteSPRandTargetReader_localTest_support_card {d k s r : ℕ}
    (hsr : s ≤ r) (R : SPRand F d k)
    (L : LinearForm F (SPRandConcreteVar F d k))
    (hL : L ∈ (concreteSPRandTargetReader hsr).localTests R) :
    L.support.card ≤ 2 := by
  change L ∈ [spRandConsistencyForm R] at hL
  have hL' : L = spRandConsistencyForm R := List.mem_singleton.mp hL
  rw [hL']
  exact spRandConsistencyForm_support_card_le R

theorem concreteSPRandTargetReader_evaluator_support_card {d k s r : ℕ}
    (hsr : s ≤ r) (R : SPRand F d k) (i : Fin k) :
    ((concreteSPRandTargetReader hsr).evaluators R i).support.card = 1 := by
  rw [concreteSPRandTargetReader_evaluator]
  change ({Sum.inr (R, R.activeQueries i)} :
    Finset (SPRandConcreteVar F d k)).card = 1
  exact Finset.card_singleton _

/-- One `SPRand` local reader touches at most `2 * (k + 1)` representation variables. -/
theorem concreteSPRandTargetReader_localReaderSupport_card_le {d k s r : ℕ}
    (hsr : s ≤ r) (R : SPRand F d k) :
    ((concreteSPRandTargetReader hsr).localReaderSupport R).card ≤ (1 + k) * 2 := by
  exact ConcreteTargetReader.localReaderSupport_card_le
    (concreteSPRandTargetReader hsr) R
    (by
      change ([spRandConsistencyForm R]).length ≤ 1
      simp)
    (fun L hL => concreteSPRandTargetReader_localTest_support_card hsr R L hL)
    (fun i => by
      rw [concreteSPRandTargetReader_evaluator_support_card hsr R i]
      simp)

/-! ### SP error events for the arbitrary-arity `SPRand` sampler -/

/-- An ambient LDF `f` restricts to the active chart LDF assigned to the sampled
SP subspace `R`.  This is the arbitrary-arity `SPRand` analogue of
`restrictsToSubspaceChartLDF`. -/
def restrictsToSPRandChartLDF {d k r : ℕ}
    (f : LDF F d r) (G : SPRand F d k → LDF F (k + 2) r)
    (R : SPRand F d k) : Prop :=
  ∀ t : Fin (k + 2) → F, f.eval (R.affineMap t) = (G R).eval t

/-- The SP error event for the arbitrary-arity `SPRand` sampler: the active chart agrees with
the point table at the base point of the local test, but no `ρ`-permissible ambient LDF
restricts to that chart on the sampled subspace. -/
def spRandChartErr {d k r : ℕ}
    (a : (Fin d → F) → F) (G : SPRand F d k → LDF F (k + 2) r)
    (ρ : ℝ) (R : SPRand F d k) : Prop :=
  (G R).eval 0 = a R.basePoint ∧
    ¬ ∃ f : LDF F d r,
      ρ ≤ ldfPointAgreementFraction a f ∧ restrictsToSPRandChartLDF f G R

omit [Fintype F] [DecidableEq F] in
theorem restrictsToSPRandChartLDF_activeQuery {d k r : ℕ}
    (f : LDF F d r) (G : SPRand F d k → LDF F (k + 2) r)
    (R : SPRand F d k) (hrestrict : restrictsToSPRandChartLDF f G R)
    (i : Fin k) :
    f.eval (R.activePoint i) = (G R).eval (R.activeQueries i) := by
  simpa [SPRand.activePoint] using hrestrict (R.activeQueries i)

/-- Under an active-feasible assignment, the `SPRand` local test accepts exactly when the active
chart agrees with the point table at the base point. -/
theorem concreteSPRandTargetReader_accepts_iff_spRandChartBase {d k s r : ℕ}
    (hsr : s ≤ r) (G : SPRand F d k → LDF F (k + 2) r)
    (R : SPRand F d k) (A : SPRandConcreteVar F d k → F)
    (hactive :
      ∀ (R' : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R', u)) = (G R').eval u) :
    (concreteSPRandTargetReader hsr).accepts R A ↔
      (G R).eval 0 = A (Sum.inl R.basePoint) := by
  constructor
  · intro hacc
    have hzero := hacc (spRandConsistencyForm R) (by
      change spRandConsistencyForm R ∈ [spRandConsistencyForm R]
      simp)
    have hsub :
        (G R).eval 0 - A (Sum.inl R.basePoint) = 0 := by
      have hraw :
          A (Sum.inr (R, 0)) - A (Sum.inl R.basePoint) = 0 :=
        (spRandConsistencyForm_eval R A).symm.trans hzero
      simpa [hactive] using hraw
    exact sub_eq_zero.mp hsub
  · intro hbase L hL
    change L ∈ [spRandConsistencyForm R] at hL
    have hL' : L = spRandConsistencyForm R := List.mem_singleton.mp hL
    subst L
    have hraw :
        A (Sum.inr (R, 0)) - A (Sum.inl R.basePoint) = 0 := by
      simpa [hactive] using sub_eq_zero.mpr hbase
    exact (spRandConsistencyForm_eval R A).trans hraw

/-- Under an active-feasible assignment, a local error of `concreteSPRandTargetReader` implies
`spRandChartErr`. -/
theorem concreteSPRandTargetReader_isErroneous_to_spRandChartErr_of_activeAssignment
    {d k s r : ℕ} (hsr : s ≤ r)
    (G : SPRand F d k → LDF F (k + 2) r)
    (R : SPRand F d k) (ρ : ℝ) (A : SPRandConcreteVar F d k → F)
    (hactive :
      ∀ (R' : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R', u)) = (G R').eval u) :
    (concreteSPRandTargetReader hsr).isErroneous R ρ A →
      spRandChartErr ((concreteSPRandTargetReader hsr).domainAssignment A) G ρ R := by
  rintro ⟨hacc, hbad⟩
  refine ⟨?_, ?_⟩
  · have hbase :=
      (concreteSPRandTargetReader_accepts_iff_spRandChartBase hsr G R A hactive).mp hacc
    simpa [ConcreteTargetReader.domainAssignment, concreteSPRandTargetReader] using hbase
  · rintro ⟨f, hpermPoint, hrestrict⟩
    have hfperm :
        (spDomain F d s r hsr).IsPermissible ρ
          ((concreteSPRandTargetReader hsr).domainAssignment A) f := by
      exact (spDomain_isPermissible_iff d s r hsr ρ
        ((concreteSPRandTargetReader hsr).domainAssignment A) f).mpr hpermPoint
    rcases hbad f hfperm with ⟨i, hi⟩
    have hrestrict_i := restrictsToSPRandChartLDF_activeQuery f G R hrestrict i
    apply hi
    calc
      (concreteSPRandTargetReader hsr).evaluator R A i
          = A (Sum.inr (R, R.activeQueries i)) := by
            simp [ConcreteTargetReader.evaluator, concreteSPRandTargetReader]
      _ = (G R).eval (R.activeQueries i) := hactive R (R.activeQueries i)
      _ = f.eval ((concreteSPRandTargetReader hsr).xs R i) := by
            simpa [concreteSPRandTargetReader] using hrestrict_i.symm

/-- Soundness of `concreteSPRandTargetReader` for active-feasible assignments, from a bound on
`spRandChartErr` for every point table. -/
theorem concreteSPRandTargetReader_activeSound_of_spRandChartErr_bound
    {d k s r : ℕ} (hsr : s ≤ r)
    (G : SPRand F d k → LDF F (k + 2) r) {ρ ε : ℝ}
    (hchart : ∀ a : (Fin d → F) → F,
      Probability.eventProb (fun R : SPRand F d k => spRandChartErr a G ρ R) ≤ ε) :
    ∀ A : SPRandConcreteVar F d k → F,
      (∀ (R : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R, u)) = (G R).eval u) →
      Probability.eventProb (fun R : SPRand F d k =>
        (concreteSPRandTargetReader hsr).isErroneous R ρ A) ≤ ε := by
  intro A hactive
  exact (Probability.eventProb_mono (fun R hR =>
    concreteSPRandTargetReader_isErroneous_to_spRandChartErr_of_activeAssignment
      hsr G R ρ A hactive hR)).trans
    (hchart ((concreteSPRandTargetReader hsr).domainAssignment A))

/-! ### Fixed-tuple SP readers -/

/--
Sampler strings that read a fixed tuple `xs`: those whose `i`-th active query point is `xs i`.
This is the paper's condition `xᵢ ∈ U`.
-/
abbrev FixedTupleSPRand {d k : ℕ} (xs : Fin k → Fin d → F) :=
  { R : SPRand F d k // ∀ i : Fin k, R.activePoint i = xs i }

/-- The underlying sampler string of a fixed-tuple sampler string. -/
def FixedTupleSPRand.toSPRand {d k : ℕ} {xs : Fin k → Fin d → F}
    (R : FixedTupleSPRand xs) : SPRand F d k :=
  R.1

/-- Variables of the fixed-tuple SP reader are the same variables as for the
underlying sampler string. -/
abbrev FixedTupleSPConcreteVar (F : Type*) (d k : ℕ) :=
  SPRandConcreteVar F d k

/-- The completeness assignment of the fixed-tuple SP reader: that of
`concreteSPRandTargetReader`. -/
def fixedTupleSPEncoding {d k s r : ℕ} (hsr : s ≤ r) (f : LDF F d s) :
    FixedTupleSPConcreteVar F d k → F :=
  concreteSPRandEncoding hsr f

/--
The fixed-tuple SP reader. Its local randomness ranges over the sampler strings whose active
query points are the requested tuple `xs`, so it is a `ConcreteTupleReader` rather than a
variable-target reader.
-/
def concreteFixedTupleSPReader {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) :
    ConcreteTupleReader (spDomain F d s r hsr) (FixedTupleSPRand xs) k where
  Var := FixedTupleSPConcreteVar F d k
  varDecidableEq := Classical.decEq _
  xs := xs
  domainVar := Sum.inl
  localTests := fun R => [spRandConsistencyForm R.toSPRand]
  evaluators := fun R i => LinearForm.varForm (Sum.inr (R.toSPRand, R.toSPRand.activeQueries i))
  encoding := fun f => fixedTupleSPEncoding hsr f
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f R L hL
    simp only [List.mem_singleton] at hL
    subst L
    simp [fixedTupleSPEncoding, concreteSPRandEncoding, FixedTupleSPRand.toSPRand,
      restrictLDF_zero]
    exact sub_eq_zero.mpr (LDF.ofLE_eval hsr f _)
  encoding_evaluator := by
    intro f R i
    have htarget := R.2 i
    rw [← htarget]
    simp [fixedTupleSPEncoding, concreteSPRandEncoding, FixedTupleSPRand.toSPRand,
      restrictLDF, SPRand.activePoint]
    exact LDF.ofLE_eval hsr f _

theorem concreteFixedTupleSPReader_localTests {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs) :
    (concreteFixedTupleSPReader hsr xs).localTests R =
      [spRandConsistencyForm R.toSPRand] := by
  rfl

theorem concreteFixedTupleSPReader_evaluator {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs) (i : Fin k) :
    (concreteFixedTupleSPReader hsr xs).evaluators R i =
      LinearForm.varForm (Sum.inr (R.toSPRand, R.toSPRand.activeQueries i)) := by
  rfl

theorem concreteFixedTupleSPReader_accepts_iff_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteFixedTupleSPReader hsr xs).accepts R A ↔
      (concreteSPRandTargetReader hsr).accepts R.toSPRand A := by
  rfl

theorem concreteFixedTupleSPReader_evaluator_eq_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs)
    (A : FixedTupleSPConcreteVar F d k → F) (i : Fin k) :
    (concreteFixedTupleSPReader hsr xs).evaluator R A i =
      (concreteSPRandTargetReader hsr).evaluator R.toSPRand A i := by
  rfl

theorem concreteFixedTupleSPReader_domainAssignment_eq_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteFixedTupleSPReader hsr xs).domainAssignment A =
      (concreteSPRandTargetReader hsr).domainAssignment A := by
  rfl

theorem concreteFixedTupleSPReader_isErroneous_iff_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs)
    (ρ : ℝ) (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteFixedTupleSPReader hsr xs).isErroneous R ρ A ↔
      (concreteSPRandTargetReader hsr).isErroneous R.toSPRand ρ A := by
  constructor
  · rintro ⟨hacc, hbad⟩
    refine ⟨?_, ?_⟩
    · exact (concreteFixedTupleSPReader_accepts_iff_spRandTarget hsr xs R A).mp hacc
    · intro f hf
      have hf' :
          (spDomain F d s r hsr).IsPermissible ρ
            ((concreteFixedTupleSPReader hsr xs).domainAssignment A) f := by
        rwa [concreteFixedTupleSPReader_domainAssignment_eq_spRandTarget hsr xs A]
      rcases hbad f hf' with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hxi :
          (concreteSPRandTargetReader hsr).xs R.toSPRand i =
            (concreteFixedTupleSPReader hsr xs).xs i := R.2 i
      rw [← concreteFixedTupleSPReader_evaluator_eq_spRandTarget hsr xs R A i, hxi]
      exact hi
  · rintro ⟨hacc, hbad⟩
    refine ⟨?_, ?_⟩
    · exact (concreteFixedTupleSPReader_accepts_iff_spRandTarget hsr xs R A).mpr hacc
    · intro f hf
      have hf' :
          (spDomain F d s r hsr).IsPermissible ρ
            ((concreteSPRandTargetReader hsr).domainAssignment A) f := by
        rwa [← concreteFixedTupleSPReader_domainAssignment_eq_spRandTarget hsr xs A]
      rcases hbad f hf' with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hxi :
          (concreteSPRandTargetReader hsr).xs R.toSPRand i =
            (concreteFixedTupleSPReader hsr xs).xs i := R.2 i
      rw [concreteFixedTupleSPReader_evaluator_eq_spRandTarget hsr xs R A i, ← hxi]
      exact hi

theorem concreteFixedTupleSPReader_isErroneous_to_spRandChartErr_of_activeAssignment
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (G : SPRand F d k → LDF F (k + 2) r)
    (R : FixedTupleSPRand xs) (ρ : ℝ) (A : FixedTupleSPConcreteVar F d k → F)
    (hactive :
      ∀ (R' : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R', u)) = (G R').eval u) :
    (concreteFixedTupleSPReader hsr xs).isErroneous R ρ A →
      spRandChartErr ((concreteFixedTupleSPReader hsr xs).domainAssignment A)
        G ρ R.toSPRand := by
  intro hR
  have htarget :
      (concreteSPRandTargetReader hsr).isErroneous R.toSPRand ρ A :=
    (concreteFixedTupleSPReader_isErroneous_iff_spRandTarget hsr xs R ρ A).mp hR
  have hchart :=
    concreteSPRandTargetReader_isErroneous_to_spRandChartErr_of_activeAssignment
      hsr G R.toSPRand ρ A hactive htarget
  simpa [concreteFixedTupleSPReader_domainAssignment_eq_spRandTarget hsr xs A] using hchart

theorem concreteFixedTupleSPReader_activeSound_of_spRandChartErr_bound
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (G : SPRand F d k → LDF F (k + 2) r) {ρ ε : ℝ}
    (hchart : ∀ a : (Fin d → F) → F,
      Probability.eventProb (fun R : FixedTupleSPRand xs =>
        spRandChartErr a G ρ R.toSPRand) ≤ ε) :
    ∀ A : FixedTupleSPConcreteVar F d k → F,
      (∀ (R : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R, u)) = (G R).eval u) →
      Probability.eventProb (fun R : FixedTupleSPRand xs =>
        (concreteFixedTupleSPReader hsr xs).isErroneous R ρ A) ≤ ε := by
  intro A hactive
  exact (Probability.eventProb_mono (fun R hR =>
    concreteFixedTupleSPReader_isErroneous_to_spRandChartErr_of_activeAssignment
      hsr xs G R ρ A hactive hR)).trans
    (hchart ((concreteFixedTupleSPReader hsr xs).domainAssignment A))

theorem concreteFixedTupleSPReader_localTest_support_card {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs)
    (L : LinearForm F (FixedTupleSPConcreteVar F d k))
    (hL : L ∈ (concreteFixedTupleSPReader hsr xs).localTests R) :
    L.support.card ≤ 2 := by
  change L ∈ [spRandConsistencyForm R.toSPRand] at hL
  have hL' : L = spRandConsistencyForm R.toSPRand := List.mem_singleton.mp hL
  rw [hL']
  exact spRandConsistencyForm_support_card_le R.toSPRand

theorem concreteFixedTupleSPReader_evaluator_support_card {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs) (i : Fin k) :
    ((concreteFixedTupleSPReader hsr xs).evaluators R i).support.card = 1 := by
  rw [concreteFixedTupleSPReader_evaluator]
  change ({Sum.inr (R.toSPRand, R.toSPRand.activeQueries i)} :
    Finset (FixedTupleSPConcreteVar F d k)).card = 1
  exact Finset.card_singleton _

/-- One fixed-tuple SP local reader touches at most `2 * (k + 1)` variables. -/
theorem concreteFixedTupleSPReader_localReaderSupport_card_le {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F) (R : FixedTupleSPRand xs) :
    ((concreteFixedTupleSPReader hsr xs).localReaderSupport R).card ≤ (1 + k) * 2 := by
  exact ConcreteTupleReader.localReaderSupport_card_le
    (concreteFixedTupleSPReader hsr xs) R
    (by
      change ([spRandConsistencyForm R.toSPRand]).length ≤ 1
      simp)
    (fun L hL => concreteFixedTupleSPReader_localTest_support_card hsr xs R L hL)
    (fun i => by
      rw [concreteFixedTupleSPReader_evaluator_support_card hsr xs R i]
      simp)

/-! ### Canonical fixed-tuple SP readers

The constructor of Lemma 3.3 must generate the same number of local readers for every queried
tuple. The canonical presentation below uses a common local randomness space: a base point and
two free tail directions. The first `k` chart axes point from the base point to the requested
tuple. -/

/-- Common local randomness for the canonical fixed-tuple SP reader. -/
abbrev CanonicalFixedTupleSPRand (F : Type*) (d : ℕ) :=
  (Fin d → F) × (Fin 2 → Fin d → F)

/-- The one-hot active chart parameter for the `i`-th target point. -/
def canonicalSPActiveQuery {k : ℕ} (i : Fin k) :
    Fin (k + 2) → F :=
  Fin.addCases (fun j : Fin k => if j = i then 1 else 0) (fun _ : Fin 2 => 0)

/-- Directions for the canonical presentation: first the target offsets, then
the two free tail directions. -/
def canonicalSPDirections {d k : ℕ} (xs : Fin k → Fin d → F)
    (base : Fin d → F) (tail : Fin 2 → Fin d → F) :
    Fin (k + 2) → Fin d → F :=
  Fin.addCases (fun i : Fin k => xs i - base) tail

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalSPActiveQuery_castAdd {k : ℕ} (i j : Fin k) :
    canonicalSPActiveQuery (F := F) i (Fin.castAdd 2 j) =
      if j = i then 1 else 0 := by
  simp [canonicalSPActiveQuery]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalSPActiveQuery_natAdd {k : ℕ} (i : Fin k) (j : Fin 2) :
    canonicalSPActiveQuery (F := F) i (Fin.natAdd k j) = 0 := by
  simp [canonicalSPActiveQuery]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalSPDirections_castAdd {d k : ℕ}
    (xs : Fin k → Fin d → F) (base : Fin d → F)
    (tail : Fin 2 → Fin d → F) (i : Fin k) :
    canonicalSPDirections xs base tail (Fin.castAdd 2 i) = xs i - base := by
  simp [canonicalSPDirections]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalSPDirections_natAdd {d k : ℕ}
    (xs : Fin k → Fin d → F) (base : Fin d → F)
    (tail : Fin 2 → Fin d → F) (i : Fin 2) :
    canonicalSPDirections xs base tail (Fin.natAdd k i) = tail i := by
  simp [canonicalSPDirections]

/-- The `SPRand` sampler string of the canonical local randomness for a target tuple. -/
def CanonicalFixedTupleSPRand.toSPRand {d k : ℕ}
    (xs : Fin k → Fin d → F) (ω : CanonicalFixedTupleSPRand F d) :
    SPRand F d k where
  basePoint := ω.1
  directions := canonicalSPDirections xs ω.1 ω.2
  activeQueries := canonicalSPActiveQuery

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalSPActive_sum {d k : ℕ} (xs : Fin k → Fin d → F)
    (base : Fin d → F) (tail : Fin 2 → Fin d → F) (i : Fin k) (x : Fin d) :
    (∑ j : Fin (k + 2),
      canonicalSPActiveQuery (F := F) i j *
      canonicalSPDirections xs base tail j x) =
      xs i x - base x := by
  rw [Fin.sum_univ_add]
  simp

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem CanonicalFixedTupleSPRand.activePoint {d k : ℕ}
    (xs : Fin k → Fin d → F) (ω : CanonicalFixedTupleSPRand F d)
    (i : Fin k) :
    (ω.toSPRand xs).activePoint i = xs i := by
  funext x
  simp [CanonicalFixedTupleSPRand.toSPRand, SPRand.activePoint, SPRand.affineMap]

/-! ### The canonical fixed-tuple chart as a `SubSpThree` chart

For Lemma 4.2, the paper views a fixed tuple through the affine flat `U₀` generated by the
tuple, and then samples three extra directions. The canonical fixed-tuple reader instead uses
the sampled point as chart origin, the tuple offsets as the first axes, and two of the extra
directions as the last axes. The definitions below convert coordinates between the two
presentations. -/

/-- The common flat `U₀` generated by a canonical tuple, based at `xs 0` with
tail directions `xs (i+1) - xs 0`. -/
def canonicalTupleCommonFlat {d m : ℕ} (xs : Fin (m + 1) → Fin d → F) :
    CommonFlat F d m where
  base := xs 0
  tailDirs := fun i x => xs (Fin.succ i) x - xs 0 x

/-- The sum of the tuple-offset coordinates in the canonical fixed-tuple chart. -/
def canonicalTupleActiveCoordSum {m : ℕ} (u : Fin (m + 3) → F) : F :=
  ∑ i : Fin (m + 1), u (Fin.castAdd 2 i)

/-- Convert a canonical fixed-tuple chart parameter back to the `SubSpThree`
chart parameters for the same sampled subspace.  If `p` is the parameter of the
sampled point `y`, the canonical chart
`y + Σ_i u_i (x_i-y) + u_{m+1} e_1 + u_{m+2} e_2`
has the returned coordinates in the chart based at `U₀` and extra directions
`e_0,e_1,e_2`. -/
def canonicalTupleToSubSpParam {m : ℕ} (p : SubSpParam F m)
    (u : Fin (m + 3) → F) : SubSpParam F m :=
  let S := canonicalTupleActiveCoordSum (F := F) u
  (fun i => p.1 i * (1 - S) + u (Fin.castAdd 2 (Fin.succ i)),
    fun
      | 0 => p.2 0 * (1 - S)
      | 1 => p.2 1 * (1 - S) + u (Fin.natAdd (m + 1) (0 : Fin 2))
      | 2 => p.2 2 * (1 - S) + u (Fin.natAdd (m + 1) (1 : Fin 2)))

/-- Convert a `SubSpThree` sample to the canonical fixed-tuple sampler by using
the first sampled point as the canonical base point and the last two extra
directions as the free tail axes. -/
def subSpThreeCanonicalFixedTupleRand {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m) :
    CanonicalFixedTupleSPRand F d :=
  (subSpThreePt (canonicalTupleCommonFlat xs) ω 0,
    fun j => ω.1.extraDirs (Fin.succ j))

/-- The point of the paper's `U₀ + three directions` chart corresponding to a
canonical fixed-tuple chart parameter. -/
def canonicalTupleSubSpChartPoint {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (R : SubSpRand F d)
    (p : SubSpParam F m) (u : Fin (m + 3) → F) : Fin d → F :=
  subSpPoint (canonicalTupleCommonFlat xs) R
    (canonicalTupleToSubSpParam p u).1
    (canonicalTupleToSubSpParam p u).2

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeCanonicalFixedTupleRand_base {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m) :
    (subSpThreeCanonicalFixedTupleRand xs ω).1 =
      subSpThreePt (canonicalTupleCommonFlat xs) ω 0 := by
  rfl

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeCanonicalFixedTupleRand_tail {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m) (j : Fin 2) :
    (subSpThreeCanonicalFixedTupleRand xs ω).2 j = ω.1.extraDirs (Fin.succ j) := by
  rfl

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalTupleActiveCoordSum_zero {m : ℕ} :
    canonicalTupleActiveCoordSum (F := F) (0 : Fin (m + 3) → F) = 0 := by
  simp [canonicalTupleActiveCoordSum]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalTupleActiveCoordSum_activeQuery {m : ℕ} (i : Fin (m + 1)) :
    canonicalTupleActiveCoordSum (F := F) (canonicalSPActiveQuery i) = 1 := by
  simp [canonicalTupleActiveCoordSum, canonicalSPActiveQuery]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalTupleToSubSpParam_zero {m : ℕ} (p : SubSpParam F m) :
    canonicalTupleToSubSpParam p (0 : Fin (m + 3) → F) = p := by
  apply Prod.ext
  · funext i
    simp [canonicalTupleToSubSpParam]
  · funext j
    fin_cases j <;> simp [canonicalTupleToSubSpParam]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalTupleToSubSpParam_activeQuery_zero {m : ℕ} (p : SubSpParam F m) :
    canonicalTupleToSubSpParam p (canonicalSPActiveQuery (F := F) (0 : Fin (m + 1))) =
      ((0 : Fin m → F), (0 : Fin 3 → F)) := by
  apply Prod.ext
  · funext i
    simp [canonicalTupleToSubSpParam]
  · funext j
    fin_cases j <;> simp [canonicalTupleToSubSpParam]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalTupleToSubSpParam_activeQuery_succ {m : ℕ}
    (p : SubSpParam F m) (i : Fin m) :
    canonicalTupleToSubSpParam p (canonicalSPActiveQuery (F := F) (Fin.succ i)) =
      ((fun j : Fin m => if j = i then 1 else 0), (0 : Fin 3 → F)) := by
  apply Prod.ext
  · funext j
    by_cases hji : j = i
    · subst j
      simp [canonicalTupleToSubSpParam]
    · simp [canonicalTupleToSubSpParam, hji]
  · funext j
    fin_cases j <;> simp [canonicalTupleToSubSpParam]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpPoint_canonicalTupleCommonFlat_zero {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (R : SubSpRand F d) :
    subSpPoint (canonicalTupleCommonFlat xs) R (0 : Fin m → F) (0 : Fin 3 → F) =
      xs 0 := by
  funext x
  simp [subSpPoint, canonicalTupleCommonFlat]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpPoint_canonicalTupleCommonFlat_succ {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (R : SubSpRand F d) (i : Fin m) :
    subSpPoint (canonicalTupleCommonFlat xs) R
        (fun j : Fin m => if j = i then 1 else 0) (0 : Fin 3 → F) =
      xs (Fin.succ i) := by
  funext x
  simp [subSpPoint, canonicalTupleCommonFlat, sub_eq_add_neg]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpPoint_canonicalTupleToSubSpParam_activeQuery {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (R : SubSpRand F d)
    (p : SubSpParam F m) (i : Fin (m + 1)) :
    subSpPoint (canonicalTupleCommonFlat xs) R
        (canonicalTupleToSubSpParam p (canonicalSPActiveQuery (F := F) i)).1
        (canonicalTupleToSubSpParam p (canonicalSPActiveQuery (F := F) i)).2 =
      xs i := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalTupleSubSpChartPoint_zero {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (R : SubSpRand F d)
    (p : SubSpParam F m) :
    canonicalTupleSubSpChartPoint xs R p (0 : Fin (m + 3) → F) =
      subSpPoint (canonicalTupleCommonFlat xs) R p.1 p.2 := by
  simp [canonicalTupleSubSpChartPoint]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem canonicalTupleSubSpChartPoint_activeQuery {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (R : SubSpRand F d)
    (p : SubSpParam F m) (i : Fin (m + 1)) :
    canonicalTupleSubSpChartPoint xs R p (canonicalSPActiveQuery (F := F) i) =
      xs i := by
  simp [canonicalTupleSubSpChartPoint]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeCanonicalFixedTupleRand_affineMap_zero {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m) :
    ((subSpThreeCanonicalFixedTupleRand xs ω).toSPRand xs).affineMap
        (0 : Fin (m + 3) → F) =
      canonicalTupleSubSpChartPoint xs ω.1 ω.2.1 (0 : Fin (m + 3) → F) := by
  simp [subSpThreeCanonicalFixedTupleRand, CanonicalFixedTupleSPRand.toSPRand,
    SPRand.affineMap_zero, subSpThreePt, canonicalTupleSubSpChartPoint]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpThreeCanonicalFixedTupleRand_activePoint {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m)
    (i : Fin (m + 1)) :
    ((subSpThreeCanonicalFixedTupleRand xs ω).toSPRand xs).activePoint i = xs i :=
  CanonicalFixedTupleSPRand.activePoint xs (subSpThreeCanonicalFixedTupleRand xs ω) i

omit [Fintype F] [DecidableEq F] in
theorem subSpThreeCanonicalFixedTupleRand_affineMap_apply {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m)
    (u : Fin (m + 3) → F) (x : Fin d) :
    ((subSpThreeCanonicalFixedTupleRand xs ω).toSPRand xs).affineMap u x =
      subSpThreePt (canonicalTupleCommonFlat xs) ω 0 x +
        (∑ i : Fin (m + 1),
          u (Fin.castAdd 2 i) *
            (xs i x - subSpThreePt (canonicalTupleCommonFlat xs) ω 0 x)) +
        ∑ j : Fin 2,
          u (Fin.natAdd (m + 1) j) * ω.1.extraDirs (Fin.succ j) x := by
  simp [subSpThreeCanonicalFixedTupleRand, CanonicalFixedTupleSPRand.toSPRand,
    SPRand.affineMap, canonicalSPDirections, Fin.sum_univ_add]
  ring

omit [Fintype F] [DecidableEq F] in
theorem canonicalTupleChartPoint_sum_mul_swap {m : ℕ}
    (s v b : Fin m → F) :
    (∑ i : Fin m, (∑ j : Fin m, s i * v j) * b i) =
      ∑ j : Fin m, ∑ i : Fin m, s i * b i * v j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

omit [Fintype F] [DecidableEq F] in
theorem canonicalTupleChartPoint_double_sum_mul_comm {m : ℕ}
    (s v b : Fin m → F) :
    (∑ j : Fin m, ∑ i : Fin m, s i * b i * v j) =
      ∑ j : Fin m, ∑ i : Fin m, v j * s i * b i := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

omit [Fintype F] [DecidableEq F] in
theorem canonicalTupleChartPoint_apply_algebra {m : ℕ}
    (x0 u0 tail0 tail1 t0 t1 t2 e0 e1 e2 : F)
    (s v b : Fin m → F) :
    x0 +
          (∑ i : Fin m,
            (s i * (1 - (u0 + ∑ j : Fin m, v j)) + v i) * b i) +
        ((t0 * (1 - (u0 + ∑ j : Fin m, v j))) * e0 +
          ((t1 * (1 - (u0 + ∑ j : Fin m, v j)) + tail0) * e1 +
            (t2 * (1 - (u0 + ∑ j : Fin m, v j)) + tail1) * e2)) =
      (x0 + (∑ i : Fin m, s i * b i) + (t0 * e0 + (t1 * e1 + t2 * e2))) +
        (u0 *
            (x0 -
              (x0 + (∑ i : Fin m, s i * b i) + (t0 * e0 + (t1 * e1 + t2 * e2)))) +
          (∑ i : Fin m,
            v i *
              ((x0 + b i) -
                (x0 + (∑ j : Fin m, s j * b j) + (t0 * e0 + (t1 * e1 + t2 * e2))))) +
          (tail0 * e1 + tail1 * e2)) := by
  ring_nf
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum]
  ring_nf
  rw [canonicalTupleChartPoint_sum_mul_swap]
  rw [canonicalTupleChartPoint_double_sum_mul_comm]
  ring_nf

omit [Fintype F] [DecidableEq F] in
theorem canonicalTupleChartPoint_apply_algebra_points {m : ℕ}
    (x0 u0 tail0 tail1 t0 t1 t2 e0 e1 e2 : F)
    (s v w : Fin m → F) :
    x0 +
          (∑ i : Fin m,
            (s i * (1 - (u0 + ∑ j : Fin m, v j)) + v i) * (w i - x0)) +
        ((t0 * (1 - (u0 + ∑ j : Fin m, v j))) * e0 +
          ((t1 * (1 - (u0 + ∑ j : Fin m, v j)) + tail0) * e1 +
            (t2 * (1 - (u0 + ∑ j : Fin m, v j)) + tail1) * e2)) =
      (x0 + (∑ i : Fin m, s i * (w i - x0)) +
          (t0 * e0 + (t1 * e1 + t2 * e2))) +
        (u0 *
            (x0 -
              (x0 + (∑ i : Fin m, s i * (w i - x0)) +
                (t0 * e0 + (t1 * e1 + t2 * e2)))) +
          (∑ i : Fin m,
            v i *
              (w i -
                (x0 + (∑ j : Fin m, s j * (w j - x0)) +
                  (t0 * e0 + (t1 * e1 + t2 * e2))))) +
          (tail0 * e1 + tail1 * e2)) := by
  convert canonicalTupleChartPoint_apply_algebra (F := F)
    (x0 := x0) (u0 := u0) (tail0 := tail0) (tail1 := tail1)
    (t0 := t0) (t1 := t1) (t2 := t2) (e0 := e0) (e1 := e1) (e2 := e2)
    (s := s) (v := v) (b := fun i : Fin m => w i - x0) using 1
  · ring_nf

omit [Fintype F] [DecidableEq F] in
theorem canonicalTupleSubSpChartPoint_apply {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (R : SubSpRand F d)
    (p : SubSpParam F m) (u : Fin (m + 3) → F) (x : Fin d) :
    canonicalTupleSubSpChartPoint xs R p u x =
      subSpPoint (canonicalTupleCommonFlat xs) R p.1 p.2 x +
        (∑ i : Fin (m + 1),
          u (Fin.castAdd 2 i) *
            (xs i x - subSpPoint (canonicalTupleCommonFlat xs) R p.1 p.2 x)) +
        ∑ j : Fin 2,
          u (Fin.natAdd (m + 1) j) * R.extraDirs (Fin.succ j) x := by
  unfold canonicalTupleSubSpChartPoint canonicalTupleToSubSpParam
    canonicalTupleActiveCoordSum subSpPoint canonicalTupleCommonFlat
  dsimp
  simp_rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_succ]
  simpa [add_assoc] using canonicalTupleChartPoint_apply_algebra_points (F := F)
    (x0 := xs 0 x)
    (u0 := u (Fin.castAdd 2 0))
    (tail0 := u (Fin.natAdd (m + 1) (0 : Fin 2)))
    (tail1 := u (Fin.natAdd (m + 1) (1 : Fin 2)))
    (t0 := p.2 0)
    (t1 := p.2 1)
    (t2 := p.2 2)
    (e0 := R.extraDirs 0 x)
    (e1 := R.extraDirs 1 x)
    (e2 := R.extraDirs 2 x)
    (s := p.1)
    (v := fun i : Fin m => u (Fin.castAdd 2 (Fin.succ i)))
    (w := fun i : Fin m => xs (Fin.succ i) x)

omit [Fintype F] [DecidableEq F] in
theorem subSpThreeCanonicalFixedTupleRand_affineMap_eq_subSpChartPoint {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m)
    (u : Fin (m + 3) → F) :
    ((subSpThreeCanonicalFixedTupleRand xs ω).toSPRand xs).affineMap u =
      canonicalTupleSubSpChartPoint xs ω.1 ω.2.1 u := by
  funext x
  rw [subSpThreeCanonicalFixedTupleRand_affineMap_apply,
    canonicalTupleSubSpChartPoint_apply]
  simp [subSpThreePt]

/-- The canonical fixed-tuple SP reader, whose local randomness space
`CanonicalFixedTupleSPRand F d` does not depend on the tuple. -/
def concreteCanonicalFixedTupleSPReader {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) :
    ConcreteTupleReader (spDomain F d s r hsr)
      (CanonicalFixedTupleSPRand F d) k where
  Var := FixedTupleSPConcreteVar F d k
  varDecidableEq := Classical.decEq _
  xs := xs
  domainVar := Sum.inl
  localTests := fun ω => [spRandConsistencyForm (ω.toSPRand xs)]
  evaluators := fun ω i =>
    LinearForm.varForm (Sum.inr (ω.toSPRand xs, (ω.toSPRand xs).activeQueries i))
  encoding := fun f => fixedTupleSPEncoding hsr f
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f ω L hL
    simp only [List.mem_singleton] at hL
    subst L
    simp [fixedTupleSPEncoding, concreteSPRandEncoding, restrictLDF_zero]
    exact sub_eq_zero.mpr (LDF.ofLE_eval hsr f _)
  encoding_evaluator := by
    intro f ω i
    have htarget := CanonicalFixedTupleSPRand.activePoint (F := F) xs ω i
    rw [← htarget]
    simp [fixedTupleSPEncoding, concreteSPRandEncoding, restrictLDF, SPRand.activePoint]
    exact LDF.ofLE_eval hsr f _

theorem concreteCanonicalFixedTupleSPReader_localTests {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) :
    (concreteCanonicalFixedTupleSPReader hsr xs).localTests ω =
      [spRandConsistencyForm (ω.toSPRand xs)] := by
  rfl

theorem concreteCanonicalFixedTupleSPReader_evaluator {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    (concreteCanonicalFixedTupleSPReader hsr xs).evaluators ω i =
      LinearForm.varForm (Sum.inr (ω.toSPRand xs, (ω.toSPRand xs).activeQueries i)) := by
  rfl

theorem concreteCanonicalFixedTupleSPReader_accepts_iff_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteCanonicalFixedTupleSPReader hsr xs).accepts ω A ↔
      (concreteSPRandTargetReader hsr).accepts (ω.toSPRand xs) A := by
  rfl

theorem concreteCanonicalFixedTupleSPReader_evaluator_eq_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d)
    (A : FixedTupleSPConcreteVar F d k → F) (i : Fin k) :
    (concreteCanonicalFixedTupleSPReader hsr xs).evaluator ω A i =
      (concreteSPRandTargetReader hsr).evaluator (ω.toSPRand xs) A i := by
  rfl

theorem concreteCanonicalFixedTupleSPReader_domainAssignment_eq_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteCanonicalFixedTupleSPReader hsr xs).domainAssignment A =
      (concreteSPRandTargetReader hsr).domainAssignment A := by
  rfl

theorem concreteCanonicalFixedTupleSPReader_isErroneous_iff_spRandTarget {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) (ρ : ℝ)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteCanonicalFixedTupleSPReader hsr xs).isErroneous ω ρ A ↔
      (concreteSPRandTargetReader hsr).isErroneous (ω.toSPRand xs) ρ A := by
  constructor
  · rintro ⟨hacc, hbad⟩
    refine ⟨?_, ?_⟩
    · exact (concreteCanonicalFixedTupleSPReader_accepts_iff_spRandTarget
        hsr xs ω A).mp hacc
    · intro f hf
      have hf' :
          (spDomain F d s r hsr).IsPermissible ρ
            ((concreteCanonicalFixedTupleSPReader hsr xs).domainAssignment A) f := by
        rwa [concreteCanonicalFixedTupleSPReader_domainAssignment_eq_spRandTarget hsr xs A]
      rcases hbad f hf' with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hxi :
          (concreteSPRandTargetReader hsr).xs (ω.toSPRand xs) i =
            (concreteCanonicalFixedTupleSPReader hsr xs).xs i :=
        CanonicalFixedTupleSPRand.activePoint (F := F) xs ω i
      rw [← concreteCanonicalFixedTupleSPReader_evaluator_eq_spRandTarget hsr xs ω A i,
        hxi]
      exact hi
  · rintro ⟨hacc, hbad⟩
    refine ⟨?_, ?_⟩
    · exact (concreteCanonicalFixedTupleSPReader_accepts_iff_spRandTarget
        hsr xs ω A).mpr hacc
    · intro f hf
      have hf' :
          (spDomain F d s r hsr).IsPermissible ρ
            ((concreteSPRandTargetReader hsr).domainAssignment A) f := by
        rwa [← concreteCanonicalFixedTupleSPReader_domainAssignment_eq_spRandTarget hsr xs A]
      rcases hbad f hf' with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hxi :
          (concreteSPRandTargetReader hsr).xs (ω.toSPRand xs) i =
            (concreteCanonicalFixedTupleSPReader hsr xs).xs i :=
        CanonicalFixedTupleSPRand.activePoint (F := F) xs ω i
      rw [concreteCanonicalFixedTupleSPReader_evaluator_eq_spRandTarget hsr xs ω A i,
        ← hxi]
      exact hi

theorem concreteCanonicalFixedTupleSPReader_isErroneous_to_spRandChartErr_of_activeAssignment
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (G : SPRand F d k → LDF F (k + 2) r)
    (ω : CanonicalFixedTupleSPRand F d) (ρ : ℝ)
    (A : FixedTupleSPConcreteVar F d k → F)
    (hactive :
      ∀ (R : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R, u)) = (G R).eval u) :
    (concreteCanonicalFixedTupleSPReader hsr xs).isErroneous ω ρ A →
      spRandChartErr ((concreteCanonicalFixedTupleSPReader hsr xs).domainAssignment A)
        G ρ (ω.toSPRand xs) := by
  intro hω
  have htarget :
      (concreteSPRandTargetReader hsr).isErroneous (ω.toSPRand xs) ρ A :=
    (concreteCanonicalFixedTupleSPReader_isErroneous_iff_spRandTarget
      hsr xs ω ρ A).mp hω
  have hchart :=
    concreteSPRandTargetReader_isErroneous_to_spRandChartErr_of_activeAssignment
      hsr G (ω.toSPRand xs) ρ A hactive htarget
  simpa [concreteCanonicalFixedTupleSPReader_domainAssignment_eq_spRandTarget hsr xs A]
    using hchart

theorem concreteCanonicalFixedTupleSPReader_activeSound_of_spRandChartErr_bound
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (G : SPRand F d k → LDF F (k + 2) r) {ρ ε : ℝ}
    (hchart : ∀ a : (Fin d → F) → F,
      Probability.eventProb (fun ω : CanonicalFixedTupleSPRand F d =>
        spRandChartErr a G ρ (ω.toSPRand xs)) ≤ ε) :
    ∀ A : FixedTupleSPConcreteVar F d k → F,
      (∀ (R : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R, u)) = (G R).eval u) →
      Probability.eventProb (fun ω : CanonicalFixedTupleSPRand F d =>
        (concreteCanonicalFixedTupleSPReader hsr xs).isErroneous ω ρ A) ≤ ε := by
  intro A hactive
  exact (Probability.eventProb_mono (fun ω hω =>
    concreteCanonicalFixedTupleSPReader_isErroneous_to_spRandChartErr_of_activeAssignment
      hsr xs G ω ρ A hactive hω)).trans
    (hchart ((concreteCanonicalFixedTupleSPReader hsr xs).domainAssignment A))

theorem concreteCanonicalFixedTupleSPReader_localTest_support_card {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d)
    (L : LinearForm F (FixedTupleSPConcreteVar F d k))
    (hL : L ∈ (concreteCanonicalFixedTupleSPReader hsr xs).localTests ω) :
    L.support.card ≤ 2 := by
  change L ∈ [spRandConsistencyForm (ω.toSPRand xs)] at hL
  have hL' : L = spRandConsistencyForm (ω.toSPRand xs) := List.mem_singleton.mp hL
  rw [hL']
  exact spRandConsistencyForm_support_card_le (ω.toSPRand xs)

theorem concreteCanonicalFixedTupleSPReader_evaluator_support_card {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    ((concreteCanonicalFixedTupleSPReader hsr xs).evaluators ω i).support.card = 1 := by
  rw [concreteCanonicalFixedTupleSPReader_evaluator]
  change ({Sum.inr (ω.toSPRand xs, (ω.toSPRand xs).activeQueries i)} :
    Finset (FixedTupleSPConcreteVar F d k)).card = 1
  exact Finset.card_singleton _

/-- One canonical fixed-tuple SP local reader touches at most `2 * (k + 1)` variables. -/
theorem concreteCanonicalFixedTupleSPReader_localReaderSupport_card_le {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) :
    ((concreteCanonicalFixedTupleSPReader hsr xs).localReaderSupport ω).card ≤
      (1 + k) * 2 := by
  exact ConcreteTupleReader.localReaderSupport_card_le
    (concreteCanonicalFixedTupleSPReader hsr xs) ω
    (by
      change ([spRandConsistencyForm (ω.toSPRand xs)]).length ≤ 1
      simp)
    (fun L hL => concreteCanonicalFixedTupleSPReader_localTest_support_card hsr xs ω L hL)
    (fun i => by
      rw [concreteCanonicalFixedTupleSPReader_evaluator_support_card hsr xs ω i]
      simp)

/-- Product-shaped randomness for a family of canonical fixed-tuple SP readers. -/
abbrev CanonicalFixedTupleSPFamilyRand (Idx : Type*) (F : Type*) (d : ℕ) :=
  Idx × CanonicalFixedTupleSPRand F d

/-- The variable-target reader that runs the canonical fixed-tuple SP reader for the tuple
`xs e`, with `e` drawn from the index type. -/
def concreteCanonicalFixedTupleSPFamilyTargetReader {Idx : Type} {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F) :
    ConcreteTargetReader (spDomain F d s r hsr)
      (CanonicalFixedTupleSPFamilyRand Idx F d) k where
  Var := FixedTupleSPConcreteVar F d k
  varDecidableEq := Classical.decEq _
  xs := fun sample => xs sample.1
  domainVar := Sum.inl
  localTests := fun sample => [spRandConsistencyForm (sample.2.toSPRand (xs sample.1))]
  evaluators := fun sample i =>
    LinearForm.varForm
      (Sum.inr (sample.2.toSPRand (xs sample.1),
        (sample.2.toSPRand (xs sample.1)).activeQueries i))
  encoding := fun f => fixedTupleSPEncoding hsr f
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f sample L hL
    exact
      (concreteCanonicalFixedTupleSPReader hsr (xs sample.1)).encoding_accepts
        f sample.2 L hL
  encoding_evaluator := by
    intro f sample i
    exact
      (concreteCanonicalFixedTupleSPReader hsr (xs sample.1)).encoding_evaluator
        f sample.2 i

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_xs {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).xs sample =
      xs sample.1 := by
  rfl

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_localTests {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).localTests sample =
      [spRandConsistencyForm (sample.2.toSPRand (xs sample.1))] := by
  rfl

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_evaluator {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d) (i : Fin k) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).evaluators sample i =
      LinearForm.varForm
        (Sum.inr (sample.2.toSPRand (xs sample.1),
          (sample.2.toSPRand (xs sample.1)).activeQueries i)) := by
  rfl

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_accepts_iff_canonicalFixedTuple
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).accepts sample A ↔
      (concreteCanonicalFixedTupleSPReader hsr (xs sample.1)).accepts sample.2 A := by
  rfl

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_evaluator_eq_canonicalFixedTuple
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d)
    (A : FixedTupleSPConcreteVar F d k → F) (i : Fin k) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).evaluator sample A i =
      (concreteCanonicalFixedTupleSPReader hsr (xs sample.1)).evaluator sample.2 A i := by
  rfl

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_domainAssignment_eq_canonicalFixedTuple
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).domainAssignment A =
      (concreteCanonicalFixedTupleSPReader hsr (xs sample.1)).domainAssignment A := by
  rfl

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_isErroneous_iff_canonicalFixedTuple
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d) (ρ : ℝ)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).isErroneous sample ρ A ↔
      (concreteCanonicalFixedTupleSPReader hsr (xs sample.1)).isErroneous
        sample.2 ρ A := by
  rfl

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_localTest_support_card
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d)
    (L : LinearForm F (FixedTupleSPConcreteVar F d k))
    (hL : L ∈ (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).localTests sample) :
    L.support.card ≤ 2 := by
  change L ∈ [spRandConsistencyForm (sample.2.toSPRand (xs sample.1))] at hL
  have hL' : L = spRandConsistencyForm (sample.2.toSPRand (xs sample.1)) :=
    List.mem_singleton.mp hL
  rw [hL']
  exact spRandConsistencyForm_support_card_le (sample.2.toSPRand (xs sample.1))

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_evaluator_support_card
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d) (i : Fin k) :
    ((concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).evaluators sample i).support.card =
      1 := by
  rw [concreteCanonicalFixedTupleSPFamilyTargetReader_evaluator]
  change ({Sum.inr (sample.2.toSPRand (xs sample.1),
      (sample.2.toSPRand (xs sample.1)).activeQueries i)} :
    Finset (FixedTupleSPConcreteVar F d k)).card = 1
  exact Finset.card_singleton _

/-- One product-shaped canonical fixed-tuple SP local reader touches at most
`2 * (k + 1)` variables. -/
theorem concreteCanonicalFixedTupleSPFamilyTargetReader_localReaderSupport_card_le
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F)
    (sample : CanonicalFixedTupleSPFamilyRand Idx F d) :
    ((concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).localReaderSupport sample).card ≤
      (1 + k) * 2 := by
  exact ConcreteTargetReader.localReaderSupport_card_le
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs) sample
    (by
      change ([spRandConsistencyForm (sample.2.toSPRand (xs sample.1))]).length ≤ 1
      simp)
    (fun L hL =>
      concreteCanonicalFixedTupleSPFamilyTargetReader_localTest_support_card
        hsr xs sample L hL)
    (fun i => by
      rw [concreteCanonicalFixedTupleSPFamilyTargetReader_evaluator_support_card
        hsr xs sample i]
      simp)

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_activeSound_of_fiber_spRandChartErr_bound
    {Idx : Type} [Fintype Idx] [Nonempty Idx] {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (G : SPRand F d k → LDF F (k + 2) r) {ρ ε : ℝ}
    (hchart : ∀ (e : Idx) (a : (Fin d → F) → F),
      Probability.eventProb (fun ω : CanonicalFixedTupleSPRand F d =>
        spRandChartErr a G ρ (ω.toSPRand (xs e))) ≤ ε) :
    ∀ A : FixedTupleSPConcreteVar F d k → F,
      (∀ (R : SPRand F d k) (u : Fin (k + 2) → F),
        A (Sum.inr (R, u)) = (G R).eval u) →
      Probability.eventProb (fun sample : CanonicalFixedTupleSPFamilyRand Idx F d =>
        (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).isErroneous
          sample ρ A) ≤ ε := by
  intro A hactive
  exact Probability.eventProb_prod_le_of_right_fiber_bound
    (fun sample : CanonicalFixedTupleSPFamilyRand Idx F d =>
      (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).isErroneous sample ρ A)
    (fun e => by
      have h :=
        concreteCanonicalFixedTupleSPReader_activeSound_of_spRandChartErr_bound
          hsr (xs e) G (hchart e) A hactive
      change Probability.eventProb (fun b =>
        (concreteCanonicalFixedTupleSPReader hsr (xs e)).isErroneous b ρ A) ≤ ε
      exact h)

theorem concreteCanonicalFixedTupleSPFamilyTargetReader_isSound_of_fiberSound
    {Idx : Type} [Fintype Idx] [Nonempty Idx] {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F) {ρ ε : ℝ}
    (hsound : ∀ e : Idx,
      (concreteCanonicalFixedTupleSPReader hsr (xs e)).isSound ρ ε) :
    (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).isSound ρ ε := by
  intro A
  exact Probability.eventProb_prod_le_of_right_fiber_bound
    (fun sample : CanonicalFixedTupleSPFamilyRand Idx F d =>
      (concreteCanonicalFixedTupleSPFamilyTargetReader hsr xs).isErroneous sample ρ A)
    (fun e => by
      have h := hsound e A
      change Probability.eventProb (fun b =>
        (concreteCanonicalFixedTupleSPReader hsr (xs e)).isErroneous b ρ A) ≤ ε
      exact h)

/-! ### Families of fixed-tuple SP readers -/

/--
Randomness for a family of fixed-tuple SP readers.  The outer index selects the
tuple being read; the inner sampler is restricted to presentations that contain
that tuple.
-/
abbrev FixedTupleSPFamilyRand {Idx : Type} {d k : ℕ}
    (xs : Idx → Fin k → Fin d → F) :=
  Σ e : Idx, FixedTupleSPRand (xs e)

/-- The variable-target reader that runs the fixed-tuple SP reader for the tuple `xs e`, with
`e` drawn from the index type. -/
def concreteFixedTupleSPFamilyTargetReader {Idx : Type} {d k s r : ℕ}
    (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F) :
    ConcreteTargetReader (spDomain F d s r hsr) (FixedTupleSPFamilyRand xs) k where
  Var := FixedTupleSPConcreteVar F d k
  varDecidableEq := Classical.decEq _
  xs := fun sample => xs sample.1
  domainVar := Sum.inl
  localTests := fun sample => [spRandConsistencyForm sample.2.toSPRand]
  evaluators := fun sample i =>
    LinearForm.varForm (Sum.inr (sample.2.toSPRand, sample.2.toSPRand.activeQueries i))
  encoding := fun f => fixedTupleSPEncoding hsr f
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f sample L hL
    exact (concreteFixedTupleSPReader hsr (xs sample.1)).encoding_accepts f sample.2 L hL
  encoding_evaluator := by
    intro f sample i
    exact (concreteFixedTupleSPReader hsr (xs sample.1)).encoding_evaluator f sample.2 i

theorem concreteFixedTupleSPFamilyTargetReader_localTests {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs) :
    (concreteFixedTupleSPFamilyTargetReader hsr xs).localTests sample =
      [spRandConsistencyForm sample.2.toSPRand] := by
  rfl

theorem concreteFixedTupleSPFamilyTargetReader_evaluator {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs) (i : Fin k) :
    (concreteFixedTupleSPFamilyTargetReader hsr xs).evaluators sample i =
      LinearForm.varForm
        (Sum.inr (sample.2.toSPRand, sample.2.toSPRand.activeQueries i)) := by
  rfl

theorem concreteFixedTupleSPFamilyTargetReader_accepts_iff_fixedTuple {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs) (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteFixedTupleSPFamilyTargetReader hsr xs).accepts sample A ↔
      (concreteFixedTupleSPReader hsr (xs sample.1)).accepts sample.2 A := by
  rfl

theorem concreteFixedTupleSPFamilyTargetReader_evaluator_eq_fixedTuple {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs) (A : FixedTupleSPConcreteVar F d k → F)
    (i : Fin k) :
    (concreteFixedTupleSPFamilyTargetReader hsr xs).evaluator sample A i =
      (concreteFixedTupleSPReader hsr (xs sample.1)).evaluator sample.2 A i := by
  rfl

theorem concreteFixedTupleSPFamilyTargetReader_domainAssignment_eq_fixedTuple
    {Idx : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F) (sample : FixedTupleSPFamilyRand xs)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteFixedTupleSPFamilyTargetReader hsr xs).domainAssignment A =
      (concreteFixedTupleSPReader hsr (xs sample.1)).domainAssignment A := by
  rfl

theorem concreteFixedTupleSPFamilyTargetReader_isErroneous_iff_fixedTuple {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs) (ρ : ℝ)
    (A : FixedTupleSPConcreteVar F d k → F) :
    (concreteFixedTupleSPFamilyTargetReader hsr xs).isErroneous sample ρ A ↔
      (concreteFixedTupleSPReader hsr (xs sample.1)).isErroneous sample.2 ρ A := by
  rfl

theorem concreteFixedTupleSPFamilyTargetReader_localTest_support_card {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs)
    (L : LinearForm F (FixedTupleSPConcreteVar F d k))
    (hL : L ∈ (concreteFixedTupleSPFamilyTargetReader hsr xs).localTests sample) :
    L.support.card ≤ 2 := by
  change L ∈ [spRandConsistencyForm sample.2.toSPRand] at hL
  have hL' : L = spRandConsistencyForm sample.2.toSPRand := List.mem_singleton.mp hL
  rw [hL']
  exact spRandConsistencyForm_support_card_le sample.2.toSPRand

theorem concreteFixedTupleSPFamilyTargetReader_evaluator_support_card {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs) (i : Fin k) :
    ((concreteFixedTupleSPFamilyTargetReader hsr xs).evaluators sample i).support.card = 1 := by
  rw [concreteFixedTupleSPFamilyTargetReader_evaluator]
  change ({Sum.inr (sample.2.toSPRand, sample.2.toSPRand.activeQueries i)} :
    Finset (FixedTupleSPConcreteVar F d k)).card = 1
  exact Finset.card_singleton _

/-- One aggregated fixed-tuple SP local reader touches at most
`2 * (k + 1)` variables. -/
theorem concreteFixedTupleSPFamilyTargetReader_localReaderSupport_card_le {Idx : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Idx → Fin k → Fin d → F)
    (sample : FixedTupleSPFamilyRand xs) :
    ((concreteFixedTupleSPFamilyTargetReader hsr xs).localReaderSupport sample).card ≤
      (1 + k) * 2 := by
  exact ConcreteTargetReader.localReaderSupport_card_le
    (concreteFixedTupleSPFamilyTargetReader hsr xs) sample
    (by
      change ([spRandConsistencyForm sample.2.toSPRand]).length ≤ 1
      simp)
    (fun L hL =>
      concreteFixedTupleSPFamilyTargetReader_localTest_support_card hsr xs sample L hL)
    (fun i => by
      rw [concreteFixedTupleSPFamilyTargetReader_evaluator_support_card hsr xs sample i]
      simp)

theorem eventProb_sigma_le_of_fiber_eventProb_le {Idx : Type} [Fintype Idx] [Nonempty Idx]
    {M : Idx → Type} [∀ e, Fintype (M e)]
    (E : (Σ e : Idx, M e) → Prop) {ε : ℝ}
    (h : ∀ e : Idx, Probability.eventProb (fun m : M e => E ⟨e, m⟩) ≤ ε) :
    Probability.eventProb E ≤ ε := by
  classical
  have hε_nonneg : 0 ≤ ε := by
    rcases (inferInstance : Nonempty Idx) with ⟨e₀⟩
    exact (Probability.eventProb_nonneg (fun m : M e₀ => E ⟨e₀, m⟩)).trans (h e₀)
  unfold Probability.eventProb Probability.avg
  by_cases hcard_total : Fintype.card (Σ e : Idx, M e) = 0
  · have _ : IsEmpty (Σ e : Idx, M e) := Fintype.card_eq_zero_iff.mp hcard_total
    simp [hε_nonneg]
  · have htotal_pos : (0 : ℝ) < (Fintype.card (Σ e : Idx, M e) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard_total
    rw [div_le_iff₀ htotal_pos]
    have hfiber :
        ∀ e : Idx,
          (∑ m : M e, if E ⟨e, m⟩ then (1 : ℝ) else 0) ≤
            ε * (Fintype.card (M e) : ℝ) := by
      intro e
      by_cases hcard_fiber : Fintype.card (M e) = 0
      · have _ : IsEmpty (M e) := Fintype.card_eq_zero_iff.mp hcard_fiber
        simp
      · have hfiber_pos : (0 : ℝ) < (Fintype.card (M e) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hcard_fiber
        have he := h e
        unfold Probability.eventProb Probability.avg at he
        rw [div_le_iff₀ hfiber_pos] at he
        exact he
    rw [Fintype.sum_sigma, Fintype.card_sigma]
    push_cast
    calc
      (∑ e : Idx, ∑ m : M e, if E ⟨e, m⟩ then (1 : ℝ) else 0)
          ≤ ∑ e : Idx, ε * (Fintype.card (M e) : ℝ) := by
            exact Finset.sum_le_sum fun e _he => hfiber e
      _ = ε * ∑ e : Idx, (Fintype.card (M e) : ℝ) := by
            rw [Finset.mul_sum]

theorem concreteFixedTupleSPFamilyTargetReader_isSound_of_fiberSound {Idx : Type}
    [Fintype Idx] [Nonempty Idx] {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Idx → Fin k → Fin d → F) {ρ ε : ℝ}
    (hsound : ∀ e : Idx, (concreteFixedTupleSPReader hsr (xs e)).isSound ρ ε) :
    (concreteFixedTupleSPFamilyTargetReader hsr xs).isSound ρ ε := by
  intro A
  exact eventProb_sigma_le_of_fiber_eventProb_le
    (E := fun sample : FixedTupleSPFamilyRand xs =>
      (concreteFixedTupleSPFamilyTargetReader hsr xs).isErroneous sample ρ A)
    (fun e => by
      have h := hsound e A
      change Probability.eventProb (fun m =>
        (concreteFixedTupleSPReader hsr (xs e)).isErroneous m ρ A) ≤ ε
      exact h)

end

end SubspaceVsPoint
end
end PCP.DFKRS
