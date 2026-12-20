import PCP.MRLowDegree.Section6.FlatListProduction
import PCP.MRLowDegree.Section6.FlatPointwise
import PCP.MRLowDegree.SpacePoint.FlatIndexed.Stability
import PCP.MRLowDegree.SpacePoint.FlatIndexed.BaseConcrete
import PCP.MRLowDegree.DimensionInduction.BaseClaimFlatIndexed
import PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCore

/-!
# Flat plane oracle shift-equivariance and the Lemma 6.1 candidate fiber data

This module gives the flat analogue of the fixed-core nondegenerate
fiber quotient of `PCP.MRLowDegree.Section6.NondegenerateQuotient`:
the `Fiber × (Fin 2 → F)` re-parametrisation of the nondependent flat plane-point
sample space, together with the per-candidate Schwartz–Zippel data
(`PlowDimPlaneFlatNondegenerateCandidateLeakFiberSzipData`).

The main input is the *discrepancy translation law*: for a plane-table
consistent oracle `A` (`PlowDimPlaneOracleStableOnTwoFlatRestrictions`), the local
oracle answer is shift-equivariant. This is proved here
(`Section9.planeOracleFlatOracle_eval_shift_eq_of_stable_of_not_bad`); it is the same
shift-equivariance fact used in the Lemma 6.3 selection, and it makes
the per-fiber discrepancy vanish at the leak's bivariate coordinate. The fact is used both by
the Section 6 candidate-discrepancy estimates and by the Lemma 9.1 assembly.

The relevant parts of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear
size*, are the Schwartz–Zippel set-up of Lemma 6.1 and the
standing assumption that the plane table is consistent.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace Section9

/-! ### Per-sample two-flat correspondence

For a *nonbad* represented plane sample `(x, y₁, y₂)` the two subfield directions
`y₁, y₂` are `K`-linearly independent (`¬ manifoldDirectionPairBad`), so they cut
out a dimension-two represented flat `flatOfSample` with base `x`.  The
canonical bivariate identity sample `id2Sample` lifts through this flat back to
the original sample (`flatOfSample_lift_id2`), and the *base-shifted*
identity sample lifts to the *base-shifted* original sample
(`flatOfSample_lift_shift_id2`), through the **same** flat.  Applying the
plane-table stability hypothesis to this single flat therefore recovers one
bivariate witness `W` that simultaneously expresses both the sample's and its
shift's local oracle answer as a global restriction, which is the source of
shift-equivariance. -/

/-- The dimension-two represented flat spanned by a nonbad plane sample: base
`sample.1`, directions `(sample.2.1, sample.2.2)`, independent by
`linearIndependent_pair_of_not_manifoldDirectionPairBad`. -/
def flatOfSample {q : ℕ}
    (sample : PlowDimPlanePointSample K F q)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :
    SubfieldAffineFlat K F 2 q :=
  SubfieldAffineFlat.ofKIndependent (K := K) (F := F) sample.1
    (fun i : Fin 2 => if i = 0 then sample.2.1 else sample.2.2)
    (linearIndependent_pair_of_not_manifoldDirectionPairBad
      (K := K) (F := F) (m := q) sample hgood)

/-- The canonical bivariate identity plane sample: base `0`, directions the two
standard `K`-basis vectors. -/
def id2Sample : PlowDimPlanePointSample K F 2 :=
  (0, Pi.single 0 (1 : K), Pi.single 1 (1 : K))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The identity sample lifts through `flatOfSample` back to the original sample. -/
theorem flatOfSample_lift_id2 {q : ℕ}
    (sample : PlowDimPlanePointSample K F q)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :
    (flatOfSample (K := K) (F := F) sample hgood).liftPlanePointSample
        (id2Sample (K := K) (F := F)) = sample := by
  apply Prod.ext
  · show (flatOfSample (K := K) (F := F) sample hgood).point 0 = sample.1
    simp [flatOfSample, SubfieldAffineFlat.ofKIndependent]
  · apply Prod.ext
    · show (flatOfSample (K := K) (F := F) sample hgood).liftDirection
          (Pi.single 0 (1 : K)) = sample.2.1
      funext j
      simp [flatOfSample, SubfieldAffineFlat.liftDirection,
        SubfieldAffineFlat.ofKIndependent, Fin.sum_univ_two]
    · show (flatOfSample (K := K) (F := F) sample hgood).liftDirection
          (Pi.single 1 (1 : K)) = sample.2.2
      funext j
      simp [flatOfSample, SubfieldAffineFlat.liftDirection,
        SubfieldAffineFlat.ofKIndependent, Fin.sum_univ_two]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Algebra K F] in
/-- The identity sample is nondegenerate. -/
theorem id2Sample_not_bad :
    ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2)
      (id2Sample (K := K) (F := F)) := by
  rw [manifoldDirectionPairBad, id2Sample]
  rintro (h | hmem)
  · have := congrFun h 0; simp at this
  · rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp [Pi.smul_apply] at h0 h1

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The base-shifted identity sample lifts through `flatOfSample` to the
base-shifted original sample (same flat, shifted base point). -/
theorem flatOfSample_lift_shift_id2 {q : ℕ}
    (sample : PlowDimPlanePointSample K F q)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)
    (u : Fin 2 → F) :
    (flatOfSample (K := K) (F := F) sample hgood).liftPlanePointSample
        (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
          (id2Sample (K := K) (F := F)) u) =
      Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u := by
  set t := flatOfSample (K := K) (F := F) sample hgood
  apply Prod.ext
  · show t.point (plowDimPlanePointQuery (K := K) (F := F) (m := 2)
        (id2Sample (K := K) (F := F)) u) = _
    rw [SubfieldAffineFlat.point_plowDimPlanePointQuery_liftPlanePointSample,
      flatOfSample_lift_id2 (K := K) (F := F) sample hgood]
    rfl
  · apply Prod.ext
    · exact congrArg (fun p => p.2.1)
        (flatOfSample_lift_id2 (K := K) (F := F) sample hgood)
    · exact congrArg (fun p => p.2.2)
        (flatOfSample_lift_id2 (K := K) (F := F) sample hgood)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The base-shifted identity sample is nondegenerate (shift keeps the
directions, only the base point moves). -/
theorem shift_id2Sample_not_bad (u : Fin 2 → F) :
    ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2)
      (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
        (id2Sample (K := K) (F := F)) u) := by
  have h := id2Sample_not_bad (K := K) (F := F)
  rw [manifoldDirectionPairBad] at h ⊢
  exact h

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Under the two-flat base witness `W`, the local oracle answer for a lifted
nondegenerate sample is the global restriction of `W.witness`. -/
theorem planeOracleFlatOracle_eq_globalRestriction_witness {q d0 m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (t : SubfieldAffineFlat K F 2 q)
    (W : PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F)
      (s.relative t) B A)
    (sample2 : PlowDimPlanePointSample K F 2)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample2) :
    Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
        (t.liftPlanePointSample sample2) =
      plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := 2)
        W.witness sample2 := by
  have hloc := W.local_eq sample2 hgood
  rwa [PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative] at hloc

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- For a nondegenerate sample, the local oracle answer
is shift-equivariant.  Both sides reduce to `eval (query sample u) W.witness`
where `W` is the single bivariate two-flat witness supplied by `hstable` on
`flatOfSample sample`. -/
theorem planeOracleFlatOracle_eval_shift_eq_of_stable_of_not_bad {q d0 m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :
    MvPolynomial.eval u
        (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample) =
      MvPolynomial.eval (plowDimPlanePointParam F)
        (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
          (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u)) := by
  classical
  set t := flatOfSample (K := K) (F := F) sample hgood with ht
  obtain ⟨W⟩ := hstable t
  have hpull_sample :
      Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := 2)
          W.witness (id2Sample (K := K) (F := F)) := by
    rw [← flatOfSample_lift_id2 (K := K) (F := F) sample hgood]
    exact planeOracleFlatOracle_eq_globalRestriction_witness
      (K := K) (F := F) (d0 := d0) s B A t W (id2Sample (K := K) (F := F))
      (id2Sample_not_bad (K := K) (F := F))
  have hpull_shift :
      Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
          (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u) =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := 2)
          W.witness (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
            (id2Sample (K := K) (F := F)) u) := by
    rw [← flatOfSample_lift_shift_id2 (K := K) (F := F) sample hgood u]
    exact planeOracleFlatOracle_eq_globalRestriction_witness
      (K := K) (F := F) (d0 := d0) s B A t W
      (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
        (id2Sample (K := K) (F := F)) u)
      (shift_id2Sample_not_bad (K := K) (F := F) u)
  rw [hpull_sample, hpull_shift,
    eval_plowDimPlanePointGlobalRestriction_at,
    eval_plowDimPlanePointGlobalRestriction_base]
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The base shift acts on the represented-plane restriction by the affine
translation substitution `Xᵢ ↦ Xᵢ + C uᵢ` (an algebra automorphism of
`MvPolynomial (Fin 2) F`).  This is `aeval`-composition algebra: the shifted base
point `query sample u` reparametrizes the trivariate restriction by exactly this
translation. -/
theorem globalRestriction_shift_eq_aeval {q : ℕ} (X : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F) :
    plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) X
        (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u) =
      MvPolynomial.aeval
        (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (u i))
        (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) X sample) := by
  unfold plowDimPlanePointGlobalRestriction spacePointCoordinatePlanePullback
    manifoldRestrictionPolynomial
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply,
    MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : Fin q → MvPolynomial (Fin 2) F => MvPolynomial.aeval f X)
  funext i
  simp only [manifoldCoordinatePolynomial, spacePointCoordinatePlaneSubstitution,
    map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Section6.planePointSampleShift, plowDimPlanePointQuery,
    spacePointLinearCombination, spacePointCoordinatePlaneParam, spacePointBaseCoord,
    spacePointPlaneDirOne, spacePointPlaneDirTwo, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, MvPolynomial.algebraMap_eq]
  simp only [Fin.isValue, show ((0 : Fin 3) = 1) = False by decide,
    show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 0) = False by decide,
    show ((1 : Fin 3) = 2) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
    show ((2 : Fin 3) = 1) = False by decide, ite_true, ite_false,
    MvPolynomial.C_0, MvPolynomial.C_1]
  ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Algebra K F] in
/-- The affine translation substitution is injective on `MvPolynomial (Fin 2) F`
(its inverse is the translation by `-u`). -/
theorem aeval_translation_injective (u : Fin 2 → F) :
    Function.Injective
      (fun p : MvPolynomial (Fin 2) F =>
        MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) p) := by
  have hcomp : ∀ p : MvPolynomial (Fin 2) F,
      MvPolynomial.aeval (fun i => (MvPolynomial.X i : MvPolynomial (Fin 2) F) +
          MvPolynomial.C (- u i))
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) p) = p := by
    intro p
    rw [MvPolynomial.comp_aeval_apply]
    have hsub :
        (fun i : Fin 2 => (MvPolynomial.aeval
            (fun i => (MvPolynomial.X i : MvPolynomial (Fin 2) F) + MvPolynomial.C (- u i)))
          (MvPolynomial.X i + MvPolynomial.C (u i))) = (fun i => MvPolynomial.X i) := by
      funext i; simp [map_add]
    rw [hsub]; exact MvPolynomial.aeval_X_left_apply p
  intro a b hab
  have h := congrArg (fun p => MvPolynomial.aeval
    (fun i => (MvPolynomial.X i : MvPolynomial (Fin 2) F) + MvPolynomial.C (- u i)) p) hab
  simp only at h
  rw [hcomp, hcomp] at h
  exact h

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Polynomial-level shift law for the flat oracle answer: the local answer at the
base-shifted nondegenerate sample is the affine-translation substitution of the
local answer at the original sample (the same `aeval` automorphism). -/
theorem planeOracleFlatOracle_shift_eq_aeval_of_stable_of_not_bad {q d0 m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :
    Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
        (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u) =
      MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (u i))
        (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample) := by
  classical
  set t := flatOfSample (K := K) (F := F) sample hgood with ht
  obtain ⟨W⟩ := hstable t
  have hpull_sample :
      Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := 2)
          W.witness (id2Sample (K := K) (F := F)) := by
    rw [← flatOfSample_lift_id2 (K := K) (F := F) sample hgood]
    exact planeOracleFlatOracle_eq_globalRestriction_witness
      (K := K) (F := F) (d0 := d0) s B A t W (id2Sample (K := K) (F := F))
      (id2Sample_not_bad (K := K) (F := F))
  have hpull_shift :
      Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
          (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u) =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := 2)
          W.witness (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
            (id2Sample (K := K) (F := F)) u) := by
    rw [← flatOfSample_lift_shift_id2 (K := K) (F := F) sample hgood u]
    exact planeOracleFlatOracle_eq_globalRestriction_witness
      (K := K) (F := F) (d0 := d0) s B A t W
      (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
        (id2Sample (K := K) (F := F)) u)
      (shift_id2Sample_not_bad (K := K) (F := F) u)
  rw [hpull_sample, hpull_shift, globalRestriction_shift_eq_aeval]

end Section9

namespace Section6

variable {q m d0 : ℕ}

/-! ### Flat-indexed nondegenerate fiber quotient

Geometric pieces independent of the oracle `A`: the same-fiber setoid (identical sampled
directions; basepoints differing by an in-plane shift), the resulting `Fiber`
quotient with its `Fintype`, and the in-plane basepoint shift exposing the free
`Fin 2 → F` coordinate. -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Same-fiber relation: identical sampled directions; basepoints differ by an
in-plane shift. -/
def plowDimPlaneFlatNondegenerateSameFiber
    (sample target : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) : Prop :=
  sample.1.2.1 = target.1.2.1 ∧ sample.1.2.2 = target.1.2.2 ∧
    ∃ a b : F, target.1.1 = sample.1.1
      + a • embeddedDirection (F := F) sample.1.2.1
      + b • embeddedDirection (F := F) sample.1.2.2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem plowDimPlaneFlatNondegenerateSameFiber_equiv :
    Equivalence (plowDimPlaneFlatNondegenerateSameFiber (K := K) (F := F) (q := q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; exact ⟨rfl, rfl, 0, 0, by simp⟩
  · rintro x y ⟨hd1, hd2, a, b, hbase⟩
    exact ⟨hd1.symm, hd2.symm, -a, -b, by rw [← hd1, ← hd2, hbase]; simp [neg_smul]; abel⟩
  · rintro x y z ⟨hd1, hd2, a, b, hbase⟩ ⟨hd1', hd2', a', b', hbase'⟩
    exact ⟨hd1.trans hd1', hd2.trans hd2', a + a', b + b',
      by rw [hbase', hbase, ← hd1, ← hd2]; simp [add_smul]; abel⟩

/-- The same-fiber relation on nondegenerate flat plane-point samples, as a setoid. -/
def plowDimPlaneFlatNondegenerateSetoid :
    Setoid (PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) :=
  ⟨_, plowDimPlaneFlatNondegenerateSameFiber_equiv (K := K) (F := F) (q := q)⟩

/-- The fibers of nondegenerate flat plane-point samples: samples with the same directions
modulo in-plane shifts of the basepoint. -/
abbrev plowDimPlaneFlatNondegenerateFiber (K F : Type*) [Field K] [Field F] [Algebra K F]
    (q : ℕ) [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] :=
  Quotient (plowDimPlaneFlatNondegenerateSetoid (K := K) (F := F) (q := q))

/-- The fiber quotient is finite. -/
noncomputable instance plowDimPlaneFlatNondegenerateFiberFintype :
    Fintype (plowDimPlaneFlatNondegenerateFiber K F q) := by
  classical
  exact Quotient.fintype (plowDimPlaneFlatNondegenerateSetoid (K := K) (F := F) (q := q))

/-- The fiber of a nondegenerate flat plane-point sample. -/
def plowDimPlaneFlatNondegenerateFiberMk
    (sample : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) :
    plowDimPlaneFlatNondegenerateFiber K F q := Quotient.mk _ sample

/-- A chosen representative sample of a fiber (via `Quotient.out`). -/
def plowDimPlaneFlatNondegenerateFiberRep
    (fiber : plowDimPlaneFlatNondegenerateFiber K F q) :
    PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q) := Quotient.out fiber

theorem plowDimPlaneFlatNondegenerateFiberRep_spec
    (fiber : plowDimPlaneFlatNondegenerateFiber K F q) :
    plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q)
      (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) fiber) = fiber :=
  Quotient.out_eq fiber

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Shift the basepoint by an in-plane coordinate `u` (directions unchanged ⇒
stays nonbad). -/
def plowDimPlaneFlatNondegenerateShift
    (base : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) (u : Fin 2 → F) :
    PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q) :=
  ⟨(base.1.1 + u 0 • embeddedDirection (F := F) base.1.2.1
      + u 1 • embeddedDirection (F := F) base.1.2.2, base.1.2.1, base.1.2.2), base.2⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The basepoint of the in-plane shift is exactly the `flatOfSample` point at the
coordinate `u`. -/
theorem plowDimPlaneFlatNondegenerateShift_fst_eq_point
    (r : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) (u : Fin 2 → F) :
    (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u).1.1
      = (Section9.flatOfSample (K := K) (F := F) r.1 r.2).point u := by
  show r.1.1 + u 0 • embeddedDirection (F := F) r.1.2.1
      + u 1 • embeddedDirection (F := F) r.1.2.2 = _
  unfold SubfieldAffineFlat.point SubfieldAffineFlat.directionVector Section9.flatOfSample
  simp only [SubfieldAffineFlat.ofKIndependent]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, subfieldCoordinateCombination, embeddedDirection,
    Fin.sum_univ_two]
  simp [smul_eq_mul]; ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The in-plane shift is injective in the bivariate coordinate (the two sampled
directions are `F`-independent). -/
theorem plowDimPlaneFlatNondegenerateShift_inj_coord
    (r : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) (u u' : Fin 2 → F)
    (h : plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u
        = plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u') :
    u = u' := by
  have h1 : (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u).1.1
      = (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u').1.1 :=
    congrArg (fun t => t.1.1) h
  rw [plowDimPlaneFlatNondegenerateShift_fst_eq_point,
    plowDimPlaneFlatNondegenerateShift_fst_eq_point] at h1
  exact (Section9.flatOfSample (K := K) (F := F) r.1 r.2).point_injective h1

/-- The in-plane shift stays in the same fiber. -/
theorem plowDimPlaneFlatNondegenerateShift_sameFiber
    (r : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) (u : Fin 2 → F) :
    plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q)
        (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u)
      = plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) r := by
  apply Quotient.sound
  refine ⟨rfl, rfl, -u 0, -u 1, ?_⟩
  show r.1.1 = (r.1.1 + u 0 • embeddedDirection (F := F) r.1.2.1
      + u 1 • embeddedDirection (F := F) r.1.2.2)
    + (-u 0) • embeddedDirection (F := F) r.1.2.1 + (-u 1) • embeddedDirection (F := F) r.1.2.2
  simp [neg_smul]; abel

/-- The in-plane coordinate of a sample relative to the representative of its
fiber, extracted from the same-fiber witness. -/
noncomputable def plowDimPlaneFlatNondegenerateSampleCoord
    (sample : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) : Fin 2 → F :=
  let rep := plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q)
    (plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) sample)
  let h : plowDimPlaneFlatNondegenerateSameFiber (K := K) (F := F) (q := q) rep sample :=
    Quotient.mk_out (s := plowDimPlaneFlatNondegenerateSetoid (K := K) (F := F) (q := q)) sample
  ![Classical.choose h.2.2, Classical.choose (Classical.choose_spec h.2.2)]

/-- Shifting the fiber representative by the sample's in-plane coordinate
reconstructs the sample. -/
theorem plowDimPlaneFlatNondegenerateShift_rep_sampleCoord
    (sample : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) :
    plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q)
        (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q)
          (plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) sample))
        (plowDimPlaneFlatNondegenerateSampleCoord (K := K) (F := F) (q := q) sample)
      = sample := by
  classical
  set rep := plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q)
    (plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) sample) with hrep
  have h : plowDimPlaneFlatNondegenerateSameFiber (K := K) (F := F) (q := q) rep sample :=
    Quotient.mk_out (s := plowDimPlaneFlatNondegenerateSetoid (K := K) (F := F) (q := q)) sample
  apply Subtype.ext; apply Prod.ext
  · show rep.1.1
        + (plowDimPlaneFlatNondegenerateSampleCoord (K := K) (F := F) (q := q) sample) 0
          • embeddedDirection (F := F) rep.1.2.1
        + (plowDimPlaneFlatNondegenerateSampleCoord (K := K) (F := F) (q := q) sample) 1
          • embeddedDirection (F := F) rep.1.2.2 = sample.1.1
    have hspec := Classical.choose_spec (Classical.choose_spec h.2.2)
    simp only [plowDimPlaneFlatNondegenerateSampleCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hspec.symm
  · apply Prod.ext
    · exact h.1
    · exact h.2.1

/-- The flat analogue of the fixed-core nondegenerate section/coordinate
equivalence `plowDimSection6FixedCoreNondegenerateSectionEquivFiberCoord`: the
`Fiber × (Fin 2 → F)` re-parametrisation of the nondependent flat plane-point
sample space, with the free coordinate the in-plane basepoint offset. -/
noncomputable def plowDimPlaneFlatNondegenerateSampleEquiv :
    PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q) ≃
      plowDimPlaneFlatNondegenerateFiber K F q × (Fin 2 → F) where
  toFun sample :=
    (plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) sample,
      plowDimPlaneFlatNondegenerateSampleCoord (K := K) (F := F) (q := q) sample)
  invFun p :=
    plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q)
      (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) p.1) p.2
  left_inv sample :=
    plowDimPlaneFlatNondegenerateShift_rep_sampleCoord (K := K) (F := F) (q := q) sample
  right_inv := by
    rintro ⟨fiber, u⟩
    set r := plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) fiber with hr
    have hmkr : plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) r = fiber :=
      plowDimPlaneFlatNondegenerateFiberRep_spec (K := K) (F := F) (q := q) fiber
    have hmk : plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q)
        (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u) = fiber := by
      rw [plowDimPlaneFlatNondegenerateShift_sameFiber]; exact hmkr
    apply Prod.ext
    · exact hmk
    · set s' := plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u with hs'
      have hrec := plowDimPlaneFlatNondegenerateShift_rep_sampleCoord (K := K) (F := F) (q := q) s'
      rw [show plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) s' = fiber from hmk]
        at hrec
      have hcoord : plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r
          (plowDimPlaneFlatNondegenerateSampleCoord (K := K) (F := F) (q := q) s')
          = plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) r u := by rw [hrec]
      exact plowDimPlaneFlatNondegenerateShift_inj_coord (K := K) (F := F) (q := q) r _ _ hcoord

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The base shift of a sample on the plane-point sample side agrees with the
in-plane fiber shift on basepoints. -/
theorem planePointSampleShift_fst_eq_shift
    (rep : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) (u : Fin 2 → F) :
    (Section6.planePointSampleShift (K := K) (F := F) (q := q) rep.1 u).1
      = (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) rep u).1.1 := by
  show plowDimPlanePointQuery (K := K) (F := F) (m := q) rep.1 u
    = rep.1.1 + u 0 • embeddedDirection (F := F) rep.1.2.1
      + u 1 • embeddedDirection (F := F) rep.1.2.2
  unfold plowDimPlanePointQuery spacePointLinearCombination spacePointCoordinatePlaneParam
    spacePointBaseCoord spacePointPlaneDirOne spacePointPlaneDirTwo embeddedDirection
  funext j
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The discrepancy translation law: for a plane-table consistent oracle, the
candidate discrepancy of the fiber representative vanishes at the in-plane
coordinate of any nonbad leaking sample of the same fiber. -/
theorem planeOracleFlatCandidateDiscrepancy_rep_eval_coord_eq_zero
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (P : MvPolynomial (Fin q) F)
    (rep sample : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q))
    (u : Fin 2 → F)
    (hshift : plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) rep u = sample)
    (hleak :
      planeOracleFlatCandidatePointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A P sample.1) :
    MvPolynomial.eval u
        (planeOracleFlatCandidateDiscrepancy (K := K) (F := F) (d0 := d0) s A P rep.1) = 0 := by
  classical
  have hshift_eq :
      Section6.planePointSampleShift (K := K) (F := F) (q := q) rep.1 u = sample.1 := by
    have h2 := congrArg (fun t => t.1.2.1) hshift
    have h3 := congrArg (fun t => t.1.2.2) hshift
    apply Prod.ext
    · rw [planePointSampleShift_fst_eq_shift]
      exact congrArg (fun t => t.1.1) hshift
    · exact Prod.ext h2 h3
  unfold planeOracleFlatCandidateDiscrepancy
  rw [map_sub]
  have horacle :
      MvPolynomial.eval u
          (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A rep.1) =
        MvPolynomial.eval (plowDimPlanePointParam F)
          (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample.1) := by
    rw [Section9.planeOracleFlatOracle_eval_shift_eq_of_stable_of_not_bad
      (K := K) (F := F) (d0 := d0) s B A hstable rep.1 u rep.2, hshift_eq]
  have hglobal :
      MvPolynomial.eval u
          (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) P rep.1) =
        MvPolynomial.eval (plowDimPlanePointParam F)
          (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) P sample.1) := by
    rw [eval_plowDimPlanePointGlobalRestriction_at,
      eval_plowDimPlanePointGlobalRestriction_base]
    congr 1
    have hq : plowDimPlanePointQuery (K := K) (F := F) (m := q) rep.1 u
        = (Section6.planePointSampleShift (K := K) (F := F) (q := q) rep.1 u).1 := rfl
    rw [hq, hshift_eq]
  rw [horacle, hglobal, ← map_sub]
  exact planeOracleFlatCandidateDiscrepancy_eval_base_eq_zero_of_leak_of_not_bad
    (K := K) (F := F) (d0 := d0) s B A P sample.1 sample.2 hleak

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Polynomial-level discrepancy shift law: the candidate discrepancy at the
base-shifted sample is the affine-translation substitution of the discrepancy at
the original sample. -/
theorem planeOracleFlatCandidateDiscrepancy_shift_eq_aeval
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (P : MvPolynomial (Fin q) F)
    (rep : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) (u : Fin 2 → F) :
    planeOracleFlatCandidateDiscrepancy (K := K) (F := F) (d0 := d0) s A P
        (Section6.planePointSampleShift (K := K) (F := F) (q := q) rep.1 u) =
      MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (u i))
        (planeOracleFlatCandidateDiscrepancy (K := K) (F := F) (d0 := d0) s A P rep.1) := by
  unfold planeOracleFlatCandidateDiscrepancy
  rw [map_sub,
    Section9.planeOracleFlatOracle_shift_eq_aeval_of_stable_of_not_bad
      (K := K) (F := F) (d0 := d0) s B A hstable rep.1 u rep.2,
    Section9.globalRestriction_shift_eq_aeval (K := K) (F := F) P rep.1 u]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- If some in-plane shift of the fiber representative is a candidate leak, then
the representative's discrepancy is nonzero (the shift law makes the discrepancy
an `aeval`-image of a nonzero polynomial). -/
theorem planeOracleFlatCandidateDiscrepancy_rep_ne_of_shift_leak
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (P : MvPolynomial (Fin q) F)
    (rep : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) (u : Fin 2 → F)
    (hleak :
      planeOracleFlatCandidatePointPlaneLeak (K := K) (F := F) (d0 := d0) s B A P
        (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) rep u).1) :
    planeOracleFlatCandidateDiscrepancy (K := K) (F := F) (d0 := d0) s A P rep.1 ≠ 0 := by
  intro hzero
  set s' := plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q) rep u with hs'
  have hne :
      planeOracleFlatCandidateDiscrepancy (K := K) (F := F) (d0 := d0) s A P s'.1 ≠ 0 :=
    planeOracleFlatCandidateDiscrepancy_ne_zero_of_leak
      (K := K) (F := F) (d0 := d0) s B A P s'.1 hleak
  apply hne
  have heq : s'.1 = Section6.planePointSampleShift (K := K) (F := F) (q := q) rep.1 u := by
    apply Prod.ext
    · exact (planePointSampleShift_fst_eq_shift (K := K) (F := F) (q := q) rep u).symm
    · rfl
  rw [heq, planeOracleFlatCandidateDiscrepancy_shift_eq_aeval
    (K := K) (F := F) (d0 := d0) s B A hstable P rep u, hzero, map_zero]

/-!
### The flat fiber quotient and its Schwartz–Zippel data

The candidate fiber data for a plane-table-consistent oracle `A`. The
per-fiber discrepancy is the candidate discrepancy of the fiber representative
(replaced by `1` off the leak set so it is never `0`), and its root at the free
coordinate `u` is the *shift-equivariance translation law*: `eval u (disc rep) =
eval (0,0) (disc (rep shifted by u)) = 0`.
-/

omit [Fintype Fˣ] in
/--
Section 6 geometry: the flat-indexed nondegenerate fiber quotient with its Schwartz–Zippel data,
for a candidate `P` of degree `≤ 2(q-1)d0` and a **plane-table consistent** oracle
`A` (the paper's standing assumption in the Schwartz–Zippel set-up of Lemma 6.1).

Flat analogue of the fixed-core quotient
`plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_mem_canonicalRawList`.
-/
def planeOracleFlatNondegenerateCandidateLeakFiberSzipData_of_degree
    (_hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (P : MvPolynomial (Fin q) F)
    (_hPdeg : P.totalDegree ≤ 2 * (q - 1) * d0) :
    PlowDimPlaneFlatNondegenerateCandidateLeakFiberSzipData
      (K := K) (F := F) (d0 := d0) s B A P := by
  classical
  -- Fiber-leak guard: some in-plane shift of the representative is a candidate
  -- leak.  The per-fiber discrepancy is the representative's discrepancy when the
  -- fiber leaks, else `1` (so it is never `0`).
  set fiberLeak :
      plowDimPlaneFlatNondegenerateFiber K F q → Prop :=
    fun fiber => ∃ u : Fin 2 → F,
      planeOracleFlatCandidatePointPlaneLeak (K := K) (F := F) (d0 := d0) s B A P
        (plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q)
          (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) fiber) u).1
    with hfiberLeak
  refine
    { Fiber := plowDimPlaneFlatNondegenerateFiber K F q
      fiberFintype := plowDimPlaneFlatNondegenerateFiberFintype
      fiberNonempty := ?_
      sampleEquiv := plowDimPlaneFlatNondegenerateSampleEquiv (K := K) (F := F) (q := q)
      discrepancy := fun fiber =>
        if fiberLeak fiber then
          planeOracleFlatCandidateDiscrepancy (K := K) (F := F) (d0 := d0) s A P
            (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) fiber).1
        else 1
      discrepancy_ne := ?_
      discrepancy_totalDegree_le := ?_
      leak_imp_root := ?_ }
  · -- fiberNonempty: the standard-basis sample is nonbad for `2 ≤ q`.
    refine ⟨plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q)
      ⟨(0, Pi.single ⟨0, by omega⟩ (1 : K), Pi.single ⟨1, by omega⟩ (1 : K)), ?_⟩⟩
    rw [manifoldDirectionPairBad]
    rintro (h | hmem)
    · have := congrFun h ⟨0, by omega⟩; simp at this
    · rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨a, ha⟩ := hmem
      have h0 := congrFun ha ⟨0, by omega⟩
      have h1 := congrFun ha ⟨1, by omega⟩
      simp [Pi.smul_apply] at h0 h1
  · -- discrepancy_ne: the per-fiber discrepancy is nonzero
    intro fiber
    by_cases hleak : fiberLeak fiber
    · simp only [hleak, ite_true]
      obtain ⟨u, hu⟩ := hleak
      exact planeOracleFlatCandidateDiscrepancy_rep_ne_of_shift_leak
        (K := K) (F := F) (d0 := d0) s B A hstable P
        (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) fiber) u hu
    · simp only [hleak, ite_false]; exact one_ne_zero
  · -- discrepancy_totalDegree_le: the per-fiber discrepancy has the degree bound
    intro fiber
    by_cases hleak : fiberLeak fiber
    · simp only [hleak, ite_true]
      exact planeOracleFlatCandidateDiscrepancy_totalDegree_le
        (K := K) (F := F) (d0 := d0) _hq s A P _hPdeg _
    · simp only [hleak, ite_false]; simp
  · -- leak_imp_root: via the translation law (uses `hstable`) and the chart spec.
    intro sample hleak
    show MvPolynomial.eval
        (plowDimPlaneFlatNondegenerateSampleEquiv (K := K) (F := F) (q := q) sample).2
        (if fiberLeak (plowDimPlaneFlatNondegenerateSampleEquiv
              (K := K) (F := F) (q := q) sample).1 then
          planeOracleFlatCandidateDiscrepancy (K := K) (F := F) (d0 := d0) s A P
            (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q)
              (plowDimPlaneFlatNondegenerateSampleEquiv
                (K := K) (F := F) (q := q) sample).1).1
        else 1) = 0
    set u := plowDimPlaneFlatNondegenerateSampleCoord (K := K) (F := F) (q := q) sample with hu
    set fiber := plowDimPlaneFlatNondegenerateFiberMk (K := K) (F := F) (q := q) sample with hfib
    have hcoord :
        (plowDimPlaneFlatNondegenerateSampleEquiv (K := K) (F := F) (q := q) sample).2 = u := rfl
    have hfiberval :
        (plowDimPlaneFlatNondegenerateSampleEquiv (K := K) (F := F) (q := q) sample).1
          = fiber := rfl
    rw [hcoord, hfiberval]
    have hshift :
        plowDimPlaneFlatNondegenerateShift (K := K) (F := F) (q := q)
            (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) fiber) u
          = sample :=
      plowDimPlaneFlatNondegenerateShift_rep_sampleCoord (K := K) (F := F) (q := q) sample
    have hfl : fiberLeak fiber := by
      refine ⟨u, ?_⟩
      rw [hshift]; exact hleak
    rw [ite_eq_left hfl]
    exact planeOracleFlatCandidateDiscrepancy_rep_eval_coord_eq_zero
      (K := K) (F := F) (d0 := d0) s B A hstable P
      (plowDimPlaneFlatNondegenerateFiberRep (K := K) (F := F) (q := q) fiber) sample u hshift hleak

omit [Fintype Fˣ] in
/--
The per-candidate leak bound used in the union bound of the Lemma 6.1 raw estimate: for every
canonical raw-list candidate, the probability of a point/plane leak on a nondegenerate sample is
at most the per-candidate Schwartz–Zippel collision `2(q-1)d0/|F|`, with **no**
degenerate-direction term.

It is assembled from the flat fiber quotient
(`planeOracleFlatNondegenerateCandidateLeakFiberSzipData_of_degree`) and the
abstract bivariate root bound.
-/
theorem planeOracleFlatCanonicalCandidateNonbadLeak_le_candidateSzipCollision
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (P : MvPolynomial (Fin q) F)
    (hPmem :
      P ∈ (planeOracleFlatCanonicalRawList
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatCandidatePointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A P sample ∧
        ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) ≤
      plowDimSection6CandidateSzipCollision F q d0 := by
  classical
  have hPdeg : P.totalDegree ≤ 2 * (q - 1) * d0 :=
    (planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).degree_mem P hPmem
  exact
    planeOracleFlatCandidateNonbadLeak_le_candidateSzipCollision_of_fiberSzipData
      (K := K) (F := F) (d0 := d0) s B A P
      (planeOracleFlatNondegenerateCandidateLeakFiberSzipData_of_degree
        (K := K) (F := F) (d0 := d0) hq s B A hstable P hPdeg)

end Section6

end

end
end PCP.MRLowDegree
