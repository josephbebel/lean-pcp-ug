import PCP.MRLowDegree.Section8.Lemma82.NeighbourExistence
import PCP.MRLowDegree.DimensionInduction.GoingUp.Conversion
import Probability.Events.Basic
import PCP.Polynomial.SchwartzZippel

/-!
# The §8.2 going-up step in probabilistic form

This file states the §8.2 going-up step of Moshkovitz–Raz, *Sub-constant error low degree test
of almost-linear size*, as a structure phrased only in terms of the probabilities of a plane-point
`Surface`, and converts it to the `GoingUp` data used by the dimension induction of §9.

The paper's §8 consists of:

* **Lemma 8.1** (counting): a hyperplane-point consistency `γ` yields, after the convexity
  bound `E[I]² ≤ E[I²]` and the `−1/|H|` diagonal correction, a pairwise off-diagonal
  consistency `≥ γ² − 1/|Ω|`.
* **Lemma 8.2** (hyperplane vs. point): with `δ` the list-decoding error, equation (5)
  `Pr[X∧E] ≥ γ² − 2δ` and the Markov step for the distributional oracle give a single
  `Q : F^k → F` of degree `≤ 2d` agreeing with the point oracle on `≥ γ² − 3δ` mass.
* **Lemma 8.3** (consolidation): the step `d → 2d`, the only §8 lemma used outside §8; it is
  used in the Lemma 9.1 dimension induction through `MRLemma9Section8ConsolidationData`.

## Main definitions and results

* `PlowDimFixedCoreSection8ProbabilisticGoingUpData`: a structure whose `goingUp` field is the
  conclusion of Lemma 8.2 for a given surface, stated with the surface's `consistency` and
  `pointAgreement`.
* `plowDimFixedCoreSection8_decodedPolynomial_exists`: the Lemma 8.2 conclusion, read off from
  the `goingUp` field.
* `GoingUp.ofProbabilisticGoingUp`: conversion to the `GoingUp` data of the dimension induction.
* `probabilisticGoingUpData_nonvacuous_witness`,
  `probabilisticGoingUpData_coexists_with_nonedge`: the structure is inhabited over the surface
  `trivialPlanePointSurface` of consistency `0`.

The structure mentions no oracle `B` and no consistency relation
(`plowDimFixedCoreSection8OffDiagonalRelation`); it consists of real bounds on
`Surface.consistency` and `Surface.pointAgreement`.

## Implementation notes

The `goingUp` field is the full statement of Lemma 8.2 (§8.1 pairwise consistency, §7.4 list
decoding, and the §6.3 Markov step for the distributional oracle), and this file does not prove
it: it is a hypothesis for any user of the structure.  For an abstract surface
(`pointAgreement` an arbitrary functional, `consistency` a real number) it cannot be proved; it
becomes a statement about polynomials at a concrete surface such as
`plowDimLemma9FixedCorePatchedSurface`, where `pointAgreement Q` is the agreement probability
`lowDegreeAgreementProb B Q`.
-/

namespace PCP.MRLowDegree
section

open DHK PCP.MRLowDegree.Section9

open scoped BigOperators
open Probability

noncomputable section

variable {K F : Type*} [Fintype K] [Field F] [Fintype F] [DecidableEq F]
variable {k d : ℕ}

/-! ## The probabilistic going-up structure -/

/--
**Probabilistic §8.2 going-up data** for a surface `surfaceNext` in dimension `k + 1`.

* `consistencyLeOne`: the surface consistency is at most `1`.
* `goingUp`: the conclusion of **Lemma 8.2**: for `0 < γ ≤ surfaceNext.consistency`, some
  polynomial of degree `≤ 2kd` has point agreement `≥ γ − (loss + 2θ_{k+1})`.

The field `goingUp` is stated with the surface's own `consistency` and `pointAgreement`, as in
the paper.  The analogous statement over an arbitrary external sample space with a cover event is
false, since such a cover is not tied to the oracle and can have large mass while no polynomial
is close to the oracle.
-/
structure PlowDimFixedCoreSection8ProbabilisticGoingUpData
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (surfaceNext : Surface F (k + 1)) (d : ℕ) where
  /-- The surface consistency is at most `1`. -/
  consistencyLeOne : surfaceNext.consistency ≤ 1
  /-- **Lemma 8.2 going-up.**  For `0 < γ ≤ surfaceNext.consistency`, some ambient polynomial
  of degree `≤ 2kd` has point agreement with the surface oracle at least
  `γ − (loss + 2θ_{k+1})`, the going-up bound of Claim 2.

  In the paper this combines §8.1 pairwise consistency, §7.4 list decoding and the §6.3 Markov
  step for the distributional oracle through equation (5).  At the surface
  `plowDimLemma9FixedCorePatchedSurface`, where `pointAgreement` is `lowDegreeAgreementProb B`,
  it is Lemma 8.2.  Pigeonhole extraction (`qExtraction_discharger`) loses a factor `1/|ι|`; the
  bound for a single `Q` needs the distributional oracle of Lemma 6.3. -/
  goingUp :
    ∀ {γ : ℝ}, 0 < γ → γ ≤ surfaceNext.consistency →
      ∃ P : MvPolynomial (Fin (k + 1)) F,
        P.totalDegree ≤ 2 * k * d ∧
          γ -
              (mrLemma9GoingUpPreviousLoss K F k d +
                2 * mrLemma9DimensionTheta K F (k + 1) d) ≤
            surfaceNext.pointAgreement P

/-! ## The §8.2 conclusion -/

/--
**Lemma 8.2 conclusion.**  From probabilistic going-up data and `0 < γ ≤
surfaceNext.consistency`, there is an ambient polynomial of degree `≤ 2kd` whose point agreement
with the surface oracle is at least `γ − (loss + 2θ_{k+1})`.  This is the `goingUp` field.
-/
theorem plowDimFixedCoreSection8_decodedPolynomial_exists
    {surfaceNext : Surface F (k + 1)}
    (D : PlowDimFixedCoreSection8ProbabilisticGoingUpData K F surfaceNext d)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ surfaceNext.consistency) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ 2 * k * d ∧
        γ -
            (mrLemma9GoingUpPreviousLoss K F k d +
              2 * mrLemma9DimensionTheta K F (k + 1) d) ≤
          surfaceNext.pointAgreement P :=
  D.goingUp hγ_pos hγ_le

/-! ## §8.3 consolidation into the §9 going-up step -/

/--
**§8.3 consolidation.**  Probabilistic going-up data gives the `GoingUp` data used by the going-up
step of the dimension induction.

`GoingUp` is also the type of `MRLemma9Section8ConsolidationData.toGoingUpData`, so
`ofProbabilisticGoingUp D` can be used wherever a `GoingUp` is expected (for instance
`toRestriction` and `stepFlatGeometryOfRestrictionGoingUp`).
-/
theorem GoingUp.ofProbabilisticGoingUp
    {surfaceNext : Surface F (k + 1)}
    (D : PlowDimFixedCoreSection8ProbabilisticGoingUpData K F surfaceNext d) :
    GoingUp K F surfaceNext d where
  going_up := by
    classical
    intro _hRestrict _hClaim2 γ hγ_pos hγ_le
    exact plowDimFixedCoreSection8_decodedPolynomial_exists D hγ_pos hγ_le

/-! ## An inhabitant at consistency zero -/

/--
The trivial plane-point surface: consistency `0`, and point agreement `1` for every polynomial.
-/
def trivialPlanePointSurface (F : Type*) [Field F] (m : ℕ) :
    Surface F m where
  consistency := 0
  pointAgreement := fun _ => 1
  pointAgreement_nonneg := fun _ => by norm_num
  planeExplainedMass := fun _ => 0
  acceptExplainedMass := fun _ => 0

/--
The single-point sample space `Unit` has `eventProb (fun _ => True) = 1`.
-/
theorem eventProb_unit_true : eventProb (fun _ : Unit => True) = 1 := by
  classical
  unfold eventProb Probability.avg
  simp

/-- Event probabilities are at most one. -/
theorem eventProb_le_one' {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    eventProb E ≤ 1 := by
  classical
  unfold eventProb Probability.avg
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hc | hc
  · simp [hc]
  · have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast hc
    rw [div_le_one hcard_pos]
    calc
      (∑ ω : Ω, if E ω then (1 : ℝ) else 0)
          ≤ ∑ _ω : Ω, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro ω _hω
            by_cases hE : E ω <;> simp [hE]
      _ = (Fintype.card Ω : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/--
The structure `PlowDimFixedCoreSection8ProbabilisticGoingUpData` is inhabited over
`trivialPlanePointSurface`: its consistency `0` is at most `1`, and the `goingUp` field holds
because its premise `0 < γ ≤ 0` is unsatisfiable.  This does not inhabit the structure at a
surface of positive consistency, which requires Lemma 8.2. -/
theorem probabilisticGoingUpData_nonvacuous_witness
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (d : ℕ) :
    PlowDimFixedCoreSection8ProbabilisticGoingUpData K F
      (trivialPlanePointSurface F (k + 1)) d where
  consistencyLeOne := by
    show (0 : ℝ) ≤ 1
    norm_num
  goingUp := by
    intro γ hγ_pos hγ_le
    exact absurd (lt_of_lt_of_le hγ_pos hγ_le) (lt_irrefl 0)

/--
For any relation `R` and any pair `(i, j)` with `¬ R i j`, the structure is inhabited (over
`trivialPlanePointSurface`) while `¬ R i j` holds.  The structure does not mention `R`, `i` or
`j`, so it imposes no consistency between them.
-/
theorem probabilisticGoingUpData_coexists_with_nonedge
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (d : ℕ)
    {V : Type*} (R : V → V → Prop) (i j : V) (hnonedge : ¬ R i j) :
    (∃ _D : PlowDimFixedCoreSection8ProbabilisticGoingUpData K F
        (trivialPlanePointSurface F (k + 1)) d, True) ∧ ¬ R i j :=
  ⟨⟨probabilisticGoingUpData_nonvacuous_witness K F d, trivial⟩, hnonedge⟩

end

end
end PCP.MRLowDegree
