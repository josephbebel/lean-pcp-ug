import Invariance.Mossel.CJ.TensorPrefix.ZetaTaylor
import Invariance.Mossel.MIST.Zeta.Variance
import Gaussian.Linear.Moment

/-!
# Gaussian coordinate replacement identities for MIST

This file supplies the Gaussian-target analogue of the finite tensor-prefix
coordinate split used in the Lindeberg replacement proof of the invariance principle
(Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions*). The active part in
one replacement coordinate is centered, and its Gaussian second moment is exactly the
corresponding coefficient influence.

These are the target-side facts needed to pass from the finite-source form of Theorem 4.1 to the
Gaussian coefficient target used in the proof of Theorem 6.3 (Majority is Stablest, MIST).
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace GaussianCoordinateReplacement

variable {n m : ℕ}

/-- Multi-index supported at one product coordinate. -/
def singleCoordMultiIndex (i : Fin n) (a : Fin (m + 1)) : MultiIndex n m :=
  Function.update (zeroMultiIndex n m) i a

@[simp] theorem singleCoordMultiIndex_self (i : Fin n) (a : Fin (m + 1)) :
    singleCoordMultiIndex i a i = a := by
  simp [singleCoordMultiIndex]

@[simp] theorem singleCoordMultiIndex_of_ne
    {i j : Fin n} (hji : j ≠ i) (a : Fin (m + 1)) :
    singleCoordMultiIndex i a j = 0 := by
  simp [singleCoordMultiIndex, zeroMultiIndex, Function.update_of_ne hji]

theorem singleCoordMultiIndex_eq_zero_iff (i : Fin n) (a : Fin (m + 1)) :
    singleCoordMultiIndex i a = zeroMultiIndex n m ↔ a = 0 := by
  constructor
  · intro h
    have hi := congrFun h i
    simpa [singleCoordMultiIndex, zeroMultiIndex] using hi
  · intro ha
    ext j
    by_cases hji : j = i
    · subst j
      simp [singleCoordMultiIndex, zeroMultiIndex, ha]
    · simp [singleCoordMultiIndex, zeroMultiIndex, Function.update_of_ne hji]

theorem singleCoordMultiIndex_inj_iff (i : Fin n) (a b : Fin (m + 1)) :
    singleCoordMultiIndex i a = singleCoordMultiIndex i b ↔ a = b := by
  constructor
  · intro h
    have hi := congrFun h i
    simpa [singleCoordMultiIndex] using hi
  · intro h
    simp [h]

/-- A single-coordinate Gaussian monomial is exactly the corresponding Gaussian basis value. -/
theorem gaussianMonomialEval_singleCoordMultiIndex
    (i : Fin n) (a : Fin (m + 1))
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianMonomialEval (singleCoordMultiIndex i a) x =
      gaussianCoordBasisValue x i a := by
  classical
  unfold gaussianMonomialEval
  rw [Finset.prod_eq_single i]
  · simp [singleCoordMultiIndex]
  · intro j _hj hji
    simp [singleCoordMultiIndex, zeroMultiIndex, Function.update_of_ne hji]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- The Gaussian one-coordinate basis has the same means as an orthonormal finite basis. -/
theorem gaussianMean_gaussianCoordBasisValue (i : Fin n) (a : Fin (m + 1)) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianCoordBasisValue x i a)
      =
    if a = 0 then 1 else 0 := by
  let σ := singleCoordMultiIndex i a
  have hmono :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianCoordBasisValue x i a)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        gaussianMonomialEval σ x := by
    funext x
    exact (gaussianMonomialEval_singleCoordMultiIndex i a x).symm
  rw [hmono]
  have hmean := gaussianMean_gaussianMonomialEval σ
  have hzero : σ = zeroMultiIndex n m ↔ a = 0 :=
    singleCoordMultiIndex_eq_zero_iff i a
  simpa [σ, hzero] using hmean

/--
The Gaussian one-coordinate basis has orthonormal second moments:
`E G_a G_b = 1_{a=b}`.
-/
theorem gaussianMean_gaussianCoordBasisValue_mul_gaussianCoordBasisValue
    (i : Fin n) (a b : Fin (m + 1)) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b)
      =
    if a = b then 1 else 0 := by
  let σ := singleCoordMultiIndex i a
  let τ := singleCoordMultiIndex i b
  have hmono :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        gaussianMonomialEval σ x * gaussianMonomialEval τ x := by
    funext x
    rw [gaussianMonomialEval_singleCoordMultiIndex i a x,
      gaussianMonomialEval_singleCoordMultiIndex i b x]
  rw [hmono]
  have hmean :=
    MultilinearCoefficientModel.gaussianMean_gaussianMonomialEval_mul_gaussianMonomialEval
      (n := n) (m := m) σ τ
  have hinj : σ = τ ↔ a = b := by
    simpa [σ, τ] using singleCoordMultiIndex_inj_iff i a b
  simpa [hinj] using hmean

theorem integrable_gaussianCoordBasisValue (i : Fin n) (a : Fin (m + 1)) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        gaussianCoordBasisValue x i a)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let σ := singleCoordMultiIndex i a
  exact (integrable_gaussianMonomialEval σ).congr
    (ae_of_all _ fun x => gaussianMonomialEval_singleCoordMultiIndex i a x)

theorem integrable_gaussianCoordBasisValue_mul_gaussianCoordBasisValue
    (i : Fin n) (a b : Fin (m + 1)) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let σ := singleCoordMultiIndex i a
  let τ := singleCoordMultiIndex i b
  exact (integrable_gaussianMonomialEval_mul_gaussianMonomialEval σ τ).congr
    (ae_of_all _ fun x => by
      change gaussianMonomialEval (singleCoordMultiIndex i a) x *
          gaussianMonomialEval (singleCoordMultiIndex i b) x =
        gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b
      rw [gaussianMonomialEval_singleCoordMultiIndex i a x,
        gaussianMonomialEval_singleCoordMultiIndex i b x])

theorem integrable_basisLinearEval_gaussianCoordBasis
    (i : Fin n) (c : Fin (m + 1) → ℝ) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold basisLinearEval
  exact integrable_finsetSum
    (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun a x => c a * gaussianCoordBasisValue x i a)
    (by
      intro a _ha
      exact (integrable_gaussianCoordBasisValue i a).const_mul (c a))

theorem integrable_basisQuadraticEval_gaussianCoordBasis
    (i : Fin n) (c : Fin (m + 1) → Fin (m + 1) → ℝ) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        basisQuadraticEval (fun a x => gaussianCoordBasisValue x i a) c x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold basisQuadraticEval
  refine integrable_finsetSum
    (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun a x =>
      ∑ b : Fin (m + 1),
        c a b * (gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b)) ?_
  intro a _ha
  refine integrable_finsetSum
    (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun b x =>
      c a b * (gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b)) ?_
  intro b _hb
  exact
    (integrable_gaussianCoordBasisValue_mul_gaussianCoordBasisValue i a b).const_mul
      (c a b)

/-- Gaussian expectation of a linear expression in one replacement block. -/
theorem gaussianMean_basisLinearEval_gaussianCoordBasis
    (i : Fin n) (c : Fin (m + 1) → ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x)
      =
    c 0 := by
  classical
  unfold gaussianMean basisLinearEval
  rw [integral_finsetSum]
  · calc
      (∑ a : Fin (m + 1),
          ∫ x : Fin (gaussianCoeffTargetDim n m) → ℝ,
            c a * gaussianCoordBasisValue x i a ∂
              Measure.pi fun _x => ProbabilityTheory.gaussianReal 0 1)
          =
        ∑ a : Fin (m + 1),
          c a *
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                gaussianCoordBasisValue x i a) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [integral_const_mul]
      _ =
        ∑ a : Fin (m + 1), c a * if a = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [gaussianMean_gaussianCoordBasisValue]
      _ = c 0 := by
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp
          · intro a _ha ha
            simp [ha]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ 0))
  · intro a _ha
    exact (integrable_gaussianCoordBasisValue i a).const_mul (c a)

/-- Gaussian expectation of a quadratic expression in one replacement block. -/
theorem gaussianMean_basisQuadraticEval_gaussianCoordBasis
    (i : Fin n) (c : Fin (m + 1) → Fin (m + 1) → ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          basisQuadraticEval (fun a x => gaussianCoordBasisValue x i a) c x)
      =
    ∑ a : Fin (m + 1), c a a := by
  classical
  unfold gaussianMean basisQuadraticEval
  rw [integral_finsetSum]
  · calc
      (∑ a : Fin (m + 1),
          ∫ x : Fin (gaussianCoeffTargetDim n m) → ℝ,
            (∑ b : Fin (m + 1),
              c a b *
                (gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b)) ∂
              Measure.pi fun _x => ProbabilityTheory.gaussianReal 0 1)
          =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          ∫ x : Fin (gaussianCoeffTargetDim n m) → ℝ,
            c a b *
              (gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b) ∂
              Measure.pi fun _x => ProbabilityTheory.gaussianReal 0 1 := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [integral_finsetSum]
          intro b _hb
          exact
            (integrable_gaussianCoordBasisValue_mul_gaussianCoordBasisValue i a b).const_mul
              (c a b)
      _ =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          c a b *
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [integral_const_mul]
      _ =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          c a b * if a = b then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [gaussianMean_gaussianCoordBasisValue_mul_gaussianCoordBasisValue]
      _ = ∑ a : Fin (m + 1), c a a := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _hb hba
            simp [Ne.symm hba]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ a))
  · intro a _ha
    refine integrable_finsetSum
      (s := (Finset.univ : Finset (Fin (m + 1))))
      (f := fun b x =>
        c a b * (gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b)) ?_
    intro b _hb
    exact
      (integrable_gaussianCoordBasisValue_mul_gaussianCoordBasisValue i a b).const_mul
        (c a b)

/-- The square of a one-coordinate linear expression is its diagonal quadratic expression. -/
theorem basisLinearEval_sq_eq_basisQuadraticEval
    {Ω : Type*} {m : ℕ} (basis : Fin (m + 1) → Ω → ℝ)
    (c : Fin (m + 1) → ℝ) (ω : Ω) :
    (basisLinearEval basis c ω) ^ (2 : ℕ) =
      basisQuadraticEval basis (fun a b => c a * c b) ω := by
  unfold basisLinearEval basisQuadraticEval
  calc
    (∑ a : Fin (m + 1), c a * basis a ω) ^ (2 : ℕ)
        =
      (∑ a : Fin (m + 1), c a * basis a ω) *
        (∑ b : Fin (m + 1), c b * basis b ω) := by
          ring
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (c a * c b) * (basis a ω * basis b ω) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro b _hb
          ring

/-- Gaussian L2 norm of a one-coordinate Gaussian-basis linear form. -/
theorem gaussianMean_basisLinearEval_sq_gaussianCoordBasis_eq_sum_sq
    (i : Fin n) (c : Fin (m + 1) → ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x) ^ (2 : ℕ))
      =
    ∑ a : Fin (m + 1), (c a) ^ (2 : ℕ) := by
  classical
  have hpoint :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x) ^ (2 : ℕ))
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        basisQuadraticEval
          (fun a x => gaussianCoordBasisValue x i a) (fun a b => c a * c b) x := by
    funext x
    exact basisLinearEval_sq_eq_basisQuadraticEval
      (fun a x => gaussianCoordBasisValue x i a) c x
  rw [hpoint, gaussianMean_basisQuadraticEval_gaussianCoordBasis]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  ring

/--
The coefficient vector, on the flattened Gaussian coefficient space, of the linear form
`∑_{a ≠ 0} c a · G_{i,a}` in replacement block `i`.
-/
def gaussianCoordBasisLinearCoeff
    (i : Fin n) (c : Fin (m + 1) → ℝ) :
    Fin (gaussianCoeffTargetDim n m) → ℝ :=
  fun r =>
    let p := (finProdFinEquiv (m := n) (n := m + 1)).symm r
    if p.1 = i ∧ p.2 ≠ 0 then c p.2 else 0

@[simp] theorem gaussianCoordBasisLinearCoeff_flatIndex
    (i : Fin n) (c : Fin (m + 1) → ℝ) (j : Fin n) (a : Fin (m + 1)) :
    gaussianCoordBasisLinearCoeff i c (gaussianCoeffFlatIndex j a) =
      if j = i ∧ a ≠ 0 then c a else 0 := by
  simp [gaussianCoordBasisLinearCoeff, gaussianCoeffFlatIndex]

/--
The Gaussian one-coordinate basis linear form is an ordinary linear functional
on the flattened Gaussian coefficient space, provided the constant-basis
coefficient vanishes.
-/
theorem linearFunctional_gaussianCoordBasisLinearCoeff_eq_basisLinearEval
    (i : Fin n) (c : Fin (m + 1) → ℝ) (hc0 : c 0 = 0)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Gaussian.linearFunctional (gaussianCoordBasisLinearCoeff i c) x =
      basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x := by
  classical
  unfold Gaussian.linearFunctional
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let e := finProdFinEquiv (m := n) (n := m + 1)
  have hflat :
      (∑ r : Fin (gaussianCoeffTargetDim n m),
          gaussianCoordBasisLinearCoeff i c r * x r) =
        ∑ p : Fin n × Fin (m + 1),
          gaussianCoordBasisLinearCoeff i c (e p) * x (e p) := by
    exact (Fintype.sum_equiv e
      (fun p : Fin n × Fin (m + 1) => gaussianCoordBasisLinearCoeff i c (e p) * x (e p))
      (fun r : Fin (gaussianCoeffTargetDim n m) => gaussianCoordBasisLinearCoeff i c r * x r)
      (fun p => rfl)).symm
  rw [hflat]
  rw [Fintype.sum_prod_type]
  simp only [e, gaussianCoordBasisLinearCoeff, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  have hcollapse : ∀ a : Fin (m + 1),
      (∑ j : Fin n,
        (if j = i ∧ a ≠ 0 then c a else 0) * x (finProdFinEquiv (j, a))) =
      if a = 0 then 0 else c a * x (finProdFinEquiv (i, a)) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · rw [Finset.sum_eq_single i]
      · simp [ha]
      · intro j _hj hji
        simp [hji, ha]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
  calc
    (∑ a : Fin (m + 1),
        ∑ j : Fin n,
          (if j = i ∧ a ≠ 0 then c a else 0) *
            x (finProdFinEquiv (j, a)))
        = ∑ a : Fin (m + 1),
            if a = 0 then 0 else c a * x (finProdFinEquiv (i, a)) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          exact hcollapse a
    _ = basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x := by
          unfold basisLinearEval gaussianCoordBasisValue gaussianCoeffFlatIndex
          refine Finset.sum_congr rfl ?_
          intro a _ha
          by_cases ha : a = 0
          · simp [ha, hc0]
          · simp [ha]

/-- Squared coefficient mass of the flattened linear-functional representation. -/
theorem sum_sq_gaussianCoordBasisLinearCoeff
    (i : Fin n) (c : Fin (m + 1) → ℝ) (hc0 : c 0 = 0) :
    (∑ r : Fin (gaussianCoeffTargetDim n m),
        (gaussianCoordBasisLinearCoeff i c r) ^ (2 : ℕ)) =
      ∑ a : Fin (m + 1), (c a) ^ (2 : ℕ) := by
  classical
  let e := finProdFinEquiv (m := n) (n := m + 1)
  have hflat :
      (∑ r : Fin (gaussianCoeffTargetDim n m),
          (gaussianCoordBasisLinearCoeff i c r) ^ (2 : ℕ)) =
        ∑ p : Fin n × Fin (m + 1),
          (gaussianCoordBasisLinearCoeff i c (e p)) ^ (2 : ℕ) := by
    exact (Fintype.sum_equiv e
      (fun p : Fin n × Fin (m + 1) => (gaussianCoordBasisLinearCoeff i c (e p)) ^ (2 : ℕ))
      (fun r : Fin (gaussianCoeffTargetDim n m) => (gaussianCoordBasisLinearCoeff i c r) ^ (2 : ℕ))
      (fun p => rfl)).symm
  rw [hflat]
  rw [Fintype.sum_prod_type]
  simp only [e, gaussianCoordBasisLinearCoeff, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  have hcollapse : ∀ a : Fin (m + 1),
      (∑ j : Fin n, (if j = i ∧ a ≠ 0 then c a else 0) ^ (2 : ℕ)) =
      (c a) ^ (2 : ℕ) := by
    intro a
    by_cases ha : a = 0
    · simp [ha, hc0]
    · rw [Finset.sum_eq_single i]
      · simp [ha]
      · intro j _hj hji
        simp [hji, ha]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
  refine Finset.sum_congr rfl ?_
  intro a _ha
  exact hcollapse a

/--
Gaussian cubic moment bound for a centered one-coordinate basis linear form.
This is the target-side hypercontractive input of the Lindeberg replacement
step in the proof of Theorem 4.1 of Mossel's paper.
-/
theorem gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul
    (i : Fin n) (c : Fin (m + 1) → ℝ) (hc0 : c 0 = 0) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x| ^ (3 : ℕ))
      ≤
    2 * (∑ a : Fin (m + 1), (c a) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
  let v := gaussianCoordBasisLinearCoeff i c
  have hpoint :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x| ^ (3 : ℕ))
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        |Gaussian.linearFunctional v x| ^ (3 : ℕ) := by
    funext x
    rw [linearFunctional_gaussianCoordBasisLinearCoeff_eq_basisLinearEval i c hc0 x]
  rw [hpoint]
  calc
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |Gaussian.linearFunctional v x| ^ (3 : ℕ))
        ≤
      2 * (∑ r : Fin (gaussianCoeffTargetDim n m), (v r) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
        exact Gaussian.gaussianMean_abs_linearFunctional_pow_three_le_two_mul v
    _ =
      2 * (∑ a : Fin (m + 1), (c a) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
        rw [sum_sq_gaussianCoordBasisLinearCoeff i c hc0]

/--
Gaussian cubic moment bound for a centered one-coordinate basis linear form,
stated directly in terms of its Gaussian second moment.
-/
theorem gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul_secondMoment_rpow
    (i : Fin n) (c : Fin (m + 1) → ℝ) (hc0 : c 0 = 0) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x| ^ (3 : ℕ))
      ≤
    2 *
      (gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x) ^ (2 : ℕ))) ^
        (3 / 2 : ℝ) := by
  have h :=
    gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul
      i c hc0
  simpa [gaussianMean_basisLinearEval_sq_gaussianCoordBasis_eq_sum_sq i c] using h

/--
Budgeted Gaussian cubic moment bound for a centered one-coordinate basis
linear form.  This is the Gaussian target analogue of the finite
`lowInfluence * sqrt lowInfluence` active-increment estimate.
-/
theorem gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul_budget
    (i : Fin n) (c : Fin (m + 1) → ℝ) (hc0 : c 0 = 0)
    {I : ℝ} (hI0 : 0 ≤ I)
    (hsecond :
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x) ^ (2 : ℕ))
        ≤ I) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x| ^ (3 : ℕ))
      ≤
    2 * (I * Real.sqrt I) := by
  let S : ℝ :=
    gaussianMean (gaussianCoeffTargetDim n m)
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x) ^ (2 : ℕ))
  have hS_eq :
      S = ∑ a : Fin (m + 1), (c a) ^ (2 : ℕ) := by
    dsimp [S]
    exact gaussianMean_basisLinearEval_sq_gaussianCoordBasis_eq_sum_sq i c
  have hS0 : 0 ≤ S := by
    rw [hS_eq]
    exact Finset.sum_nonneg fun a _ha => sq_nonneg (c a)
  have hthird :=
    gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul_secondMoment_rpow
      i c hc0
  have hpow : S ^ (3 / 2 : ℝ) ≤ I ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hS0 hsecond (by positivity)
  have hI_rpow : I ^ (3 / 2 : ℝ) = I * Real.sqrt I := by
    by_cases hIz : I = 0
    · simp [hIz]
    · have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hIz)
      calc
        I ^ (3 / 2 : ℝ) = I ^ (1 + 1 / 2 : ℝ) := by norm_num
        _ = I ^ (1 : ℝ) * I ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_add hIpos]
        _ = I * Real.sqrt I := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
  calc
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x| ^ (3 : ℕ))
        ≤ 2 * S ^ (3 / 2 : ℝ) := hthird
    _ ≤ 2 * I ^ (3 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 2 * (I * Real.sqrt I) := by
        rw [hI_rpow]

theorem integrable_basisDegreeTwoEval_gaussianCoordBasis
    (i : Fin n) (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        basisDegreeTwoEval (fun a x => gaussianCoordBasisValue x i a) c0 c1 c2 x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  change Integrable
      (((fun _ : Fin (gaussianCoeffTargetDim n m) → ℝ => c0) +
          fun x => basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c1 x) +
        fun x => basisQuadraticEval (fun a x => gaussianCoordBasisValue x i a) c2 x)
      (gaussianPi (gaussianCoeffTargetDim n m))
  exact
    ((integrable_const c0).add
      (integrable_basisLinearEval_gaussianCoordBasis i c1)).add
        (integrable_basisQuadraticEval_gaussianCoordBasis i c2)

/-- Gaussian expectation of a degree-at-most-two expression in one replacement block. -/
theorem gaussianMean_basisDegreeTwoEval_gaussianCoordBasis
    (i : Fin n) (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          basisDegreeTwoEval (fun a x => gaussianCoordBasisValue x i a) c0 c1 c2 x)
      =
    c0 + c1 0 + ∑ a : Fin (m + 1), c2 a a := by
  let μ : Measure (Fin (gaussianCoeffTargetDim n m) → ℝ) :=
    gaussianPi (gaussianCoeffTargetDim n m)
  let lin : (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ :=
    fun x => basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c1 x
  let quad : (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ :=
    fun x => basisQuadraticEval (fun a x => gaussianCoordBasisValue x i a) c2 x
  have hlin := gaussianMean_basisLinearEval_gaussianCoordBasis i c1
  have hquad := gaussianMean_basisQuadraticEval_gaussianCoordBasis i c2
  unfold gaussianMean at hlin hquad
  unfold gaussianMean
  change (∫ x, c0 + lin x + quad x ∂μ) =
    c0 + c1 0 + ∑ a : Fin (m + 1), c2 a a
  rw [integral_add]
  · rw [integral_add]
    · rw [integral_const]
      simp [μ, lin, quad, gaussianPi] at hlin hquad ⊢
      rw [hlin, hquad]
    · exact integrable_const c0
    · exact integrable_basisLinearEval_gaussianCoordBasis i c1
  · exact (integrable_const c0).add (integrable_basisLinearEval_gaussianCoordBasis i c1)
  · exact integrable_basisQuadraticEval_gaussianCoordBasis i c2

variable {Ω : Type*} [Fintype Ω] {prob : FiniteProbabilityMass Ω}

/--
A finite orthonormal one-coordinate basis and the Gaussian coefficient basis
have matching first moments.
-/
theorem finiteOrthonormal_avg_basis_eq_gaussianMean_coordBasis
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n) (a : Fin (m + 1)) :
    prob.avg (E.basis a) =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianCoordBasisValue x i a) := by
  rw [E.avg_basis, gaussianMean_gaussianCoordBasisValue i a]

/--
A finite orthonormal one-coordinate basis and the Gaussian coefficient basis
have matching second moments.
-/
theorem finiteOrthonormal_avg_basis_mul_basis_eq_gaussianMean_coordBasis_mul_coordBasis
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n) (a b : Fin (m + 1)) :
    prob.avg (fun ω : Ω => E.basis a ω * E.basis b ω) =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianCoordBasisValue x i a * gaussianCoordBasisValue x i b) := by
  rw [E.orthonormal, gaussianMean_gaussianCoordBasisValue_mul_gaussianCoordBasisValue i a b]

/--
Finite orthonormal bases and the Gaussian coefficient basis give the same
expectation to every degree-at-most-two one-coordinate expression.
-/
theorem finiteOrthonormal_avg_basisDegreeTwoEval_eq_gaussianMean_coordBasis
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    (c0 : ℝ) (c1 : Fin (m + 1) → ℝ)
    (c2 : Fin (m + 1) → Fin (m + 1) → ℝ) :
    prob.avg (basisDegreeTwoEval E.basis c0 c1 c2) =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          basisDegreeTwoEval (fun a x => gaussianCoordBasisValue x i a) c0 c1 c2 x) := by
  have hfinite :
      prob.avg (basisDegreeTwoEval E.basis c0 c1 c2) =
        c0 + c1 0 + ∑ a : Fin (m + 1), c2 a a := by
    rw [show basisDegreeTwoEval E.basis c0 c1 c2 = E.degreeTwoEval c0 c1 c2 by
      funext ω
      rfl]
    exact E.avg_degreeTwoEval c0 c1 c2
  rw [hfinite, gaussianMean_basisDegreeTwoEval_gaussianCoordBasis i c0 c1 c2]

/--
Finite/Gaussian cancellation for one scalar Taylor term whose active increment
is linear in the replacement basis.
-/
theorem finiteOrthonormal_avg_scalarTaylor2Term_linearBasis_eq_gaussianMean
    {Β : Type*} {k : ℕ}
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    (ψ : ℝ → ℝ) (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (β : Β) (j : Fin k) :
    prob.avg
        (fun ω : Ω =>
          scalarTaylor2Term ψ (base β)
            (fun r : Fin k => basisLinearEval E.basis (coeff r β) ω) j)
      =
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Term ψ (base β)
            (fun r : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff r β) x) j) := by
  let c0 := scalarTaylorLinearFiberC0 ψ base j β
  let c1 := scalarTaylorLinearFiberC1 ψ base coeff j β
  let c2 := scalarTaylorLinearFiberC2 ψ base coeff j β
  have hsource :
      (fun ω : Ω =>
          scalarTaylor2Term ψ (base β)
            (fun r : Fin k => basisLinearEval E.basis (coeff r β) ω) j)
        =
      basisDegreeTwoEval E.basis c0 c1 c2 := by
    funext ω
    simpa [c0, c1, c2] using
      scalarTaylor2Term_linearBasis_eq_basisDegreeTwoEval
        ψ E.basis base coeff β ω j
  have htarget :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Term ψ (base β)
            (fun r : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff r β) x) j)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        basisDegreeTwoEval
          (fun a x => gaussianCoordBasisValue x i a) c0 c1 c2 x := by
    funext x
    simpa [c0, c1, c2] using
      scalarTaylor2Term_linearBasis_eq_basisDegreeTwoEval
        ψ (fun a x => gaussianCoordBasisValue x i a) base coeff β x j
  rw [hsource, htarget]
  exact finiteOrthonormal_avg_basisDegreeTwoEval_eq_gaussianMean_coordBasis
    E i c0 c1 c2

theorem integrable_scalarTaylor2Term_linearBasis_gaussianCoordBasis
    {Β : Type*} {k : ℕ}
    (i : Fin n) (ψ : ℝ → ℝ) (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (β : Β) (j : Fin k) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        scalarTaylor2Term ψ (base β)
          (fun r : Fin k =>
            basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a) (coeff r β) x) j)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let c0 := scalarTaylorLinearFiberC0 ψ base j β
  let c1 := scalarTaylorLinearFiberC1 ψ base coeff j β
  let c2 := scalarTaylorLinearFiberC2 ψ base coeff j β
  have htarget :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          basisDegreeTwoEval
            (fun a x => gaussianCoordBasisValue x i a) c0 c1 c2 x)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        scalarTaylor2Term ψ (base β)
          (fun r : Fin k =>
            basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a) (coeff r β) x) j := by
    funext x
    exact (scalarTaylor2Term_linearBasis_eq_basisDegreeTwoEval
      ψ (fun a x => gaussianCoordBasisValue x i a) base coeff β x j).symm
  exact (integrable_basisDegreeTwoEval_gaussianCoordBasis i c0 c1 c2).congr
    (ae_of_all _ fun x => congrFun htarget x)

/--
Finite/Gaussian cancellation for the complete scalar Taylor low sum over all
output coordinates.
-/
theorem finiteOrthonormal_avg_scalarTaylor2Sum_linearBasis_eq_gaussianMean
    {Β : Type*} {k : ℕ}
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    (ψ : ℝ → ℝ) (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (β : Β) :
    prob.avg
        (fun ω : Ω =>
          scalarTaylor2Sum ψ (base β)
            (fun j : Fin k => basisLinearEval E.basis (coeff j β) ω))
      =
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum ψ (base β)
            (fun j : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)) := by
  classical
  calc
    prob.avg
        (fun ω : Ω =>
          scalarTaylor2Sum ψ (base β)
            (fun j : Fin k => basisLinearEval E.basis (coeff j β) ω))
        =
      ∑ j : Fin k,
        prob.avg
          (fun ω : Ω =>
            scalarTaylor2Term ψ (base β)
              (fun r : Fin k => basisLinearEval E.basis (coeff r β) ω) j) := by
        unfold scalarTaylor2Sum
        rw [FiniteProbabilityMass.avg_sum]
    _ =
      ∑ j : Fin k,
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            scalarTaylor2Term ψ (base β)
              (fun r : Fin k =>
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff r β) x) j) := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact finiteOrthonormal_avg_scalarTaylor2Term_linearBasis_eq_gaussianMean
          E i ψ base coeff β j
    _ =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum ψ (base β)
            (fun j : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)) := by
        unfold gaussianMean scalarTaylor2Sum
        rw [integral_finsetSum]
        · intro j _hj
          exact integrable_scalarTaylor2Term_linearBasis_gaussianCoordBasis
            i ψ base coeff β j

/--
Fiberwise version of the finite/Gaussian scalar Taylor low-term cancellation:
the outside coordinate is finite and common, while the active coordinate is
replaced by the Gaussian coefficient block.
-/
theorem avg_prod_scalarTaylor2Sum_linearBasis_eq_avg_gaussianMean
    {Β : Type*} [Fintype Β] {k : ℕ}
    (PB : FiniteProbabilityMass Β)
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    (ψ : ℝ → ℝ) (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ) :
    (PB.prod prob).avg
        (fun z : Β × Ω =>
          scalarTaylor2Sum ψ (base z.1)
            (fun j : Fin k => basisLinearEval E.basis (coeff j z.1) z.2))
      =
    PB.avg
        (fun β : Β =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              scalarTaylor2Sum ψ (base β)
                (fun j : Fin k =>
                  basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x))) := by
  calc
    (PB.prod prob).avg
        (fun z : Β × Ω =>
          scalarTaylor2Sum ψ (base z.1)
            (fun j : Fin k => basisLinearEval E.basis (coeff j z.1) z.2))
        =
      PB.avg
        (fun β : Β =>
          prob.avg
            (fun ω : Ω =>
              scalarTaylor2Sum ψ (base β)
                (fun j : Fin k => basisLinearEval E.basis (coeff j β) ω))) := by
        exact FiniteProbabilityMass.prod_avg PB prob
          (fun β : Β => fun ω : Ω =>
            scalarTaylor2Sum ψ (base β)
              (fun j : Fin k => basisLinearEval E.basis (coeff j β) ω))
    _ =
      PB.avg
        (fun β : Β =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              scalarTaylor2Sum ψ (base β)
                (fun j : Fin k =>
                  basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x))) := by
        refine congrArg (FiniteProbabilityMass.avg PB) ?_
        funext β
        exact finiteOrthonormal_avg_scalarTaylor2Sum_linearBasis_eq_gaussianMean
          E i ψ base coeff β

end GaussianCoordinateReplacement

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- Product of all Gaussian coefficient-basis factors except coordinate `i`. -/
def gaussianCoordinateTailMonomial
    (i : Fin n) (σ : MultiIndex n m)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)) \ {i}, gaussianCoordBasisValue x j (σ j)

/-- Multi-index obtained by erasing the basis label in coordinate `i`. -/
def eraseCoordMultiIndex (i : Fin n) (σ : MultiIndex n m) : MultiIndex n m :=
  Function.update σ i 0

@[simp] theorem eraseCoordMultiIndex_self (i : Fin n) (σ : MultiIndex n m) :
    eraseCoordMultiIndex i σ i = 0 := by
  simp [eraseCoordMultiIndex]

@[simp] theorem eraseCoordMultiIndex_of_ne
    {i j : Fin n} (hji : j ≠ i) (σ : MultiIndex n m) :
    eraseCoordMultiIndex i σ j = σ j := by
  simp [eraseCoordMultiIndex, Function.update_of_ne hji]

theorem eraseCoordMultiIndex_eq_iff_of_coord_eq
    (i : Fin n) {σ τ : MultiIndex n m} (hcoord : σ i = τ i) :
    eraseCoordMultiIndex i σ = eraseCoordMultiIndex i τ ↔ σ = τ := by
  constructor
  · intro h
    ext j
    by_cases hji : j = i
    · subst j
      exact congrArg Fin.val hcoord
    · have hj := congrFun h j
      exact congrArg Fin.val (by
        simpa [eraseCoordMultiIndex, Function.update_of_ne hji] using hj)
  · intro h
    rw [h]

theorem gaussianMonomialEval_eq_coord_mul_tail
    (i : Fin n) (σ : MultiIndex n m)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianMonomialEval σ x =
      gaussianCoordBasisValue x i (σ i) *
        gaussianCoordinateTailMonomial i σ x := by
  unfold gaussianMonomialEval gaussianCoordinateTailMonomial
  exact Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
    (fun j : Fin n => gaussianCoordBasisValue x j (σ j))

/-- Tail monomials are ordinary Gaussian monomials after erasing the active coordinate. -/
theorem gaussianCoordinateTailMonomial_eq_gaussianMonomialEval_erase
    (i : Fin n) (σ : MultiIndex n m)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianCoordinateTailMonomial i σ x =
      gaussianMonomialEval (eraseCoordMultiIndex i σ) x := by
  rw [gaussianMonomialEval_eq_coord_mul_tail i (eraseCoordMultiIndex i σ) x]
  simp [gaussianCoordinateTailMonomial, eraseCoordMultiIndex]
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    simp at hj
  simp [Function.update_of_ne hji]

/-- Gaussian orthogonality for tail monomials after erasing the active coordinate. -/
theorem gaussianMean_gaussianCoordinateTailMonomial_mul_tail
    (i : Fin n) (σ τ : MultiIndex n m) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianCoordinateTailMonomial i σ x *
            gaussianCoordinateTailMonomial i τ x)
      =
    if eraseCoordMultiIndex i σ = eraseCoordMultiIndex i τ then 1 else 0 := by
  have h :=
    gaussianMean_gaussianMonomialEval_mul_gaussianMonomialEval
      (eraseCoordMultiIndex i σ) (eraseCoordMultiIndex i τ)
  simpa [gaussianCoordinateTailMonomial_eq_gaussianMonomialEval_erase] using h

/-- Products of two tail monomials are Gaussian-integrable. -/
theorem integrable_gaussianCoordinateTailMonomial_mul_tail
    (i : Fin n) (σ τ : MultiIndex n m) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        gaussianCoordinateTailMonomial i σ x *
          gaussianCoordinateTailMonomial i τ x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  have h :=
    integrable_gaussianMonomialEval_mul_gaussianMonomialEval
      (n := n) (m := m)
      (eraseCoordMultiIndex i σ) (eraseCoordMultiIndex i τ)
  simpa [gaussianCoordinateTailMonomial_eq_gaussianMonomialEval_erase] using h

/--
The term of multi-index `σ` in the tail-dependent coefficient of the active Gaussian fiber in
coordinate `i` at basis label `a`: `Q.coeff σ` times the tail monomial of `σ` when `σ i = a ≠ 0`,
and `0` otherwise. The coefficient at the constant basis vector is zero, so the active fiber is
centered in the replacement block.
-/
def gaussianCoordinateActiveFiberCoeffTerm
    (i : Fin n) (a : Fin (m + 1)) (σ : MultiIndex n m)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  if σ i = a ∧ a ≠ 0 then
    Q.coeff σ * gaussianCoordinateTailMonomial i σ x
  else
    0

/--
Tail-dependent coefficient of the active Gaussian fiber in coordinate `i` at basis label `a`: the
sum over `σ` of `gaussianCoordinateActiveFiberCoeffTerm`.
-/
def gaussianCoordinateActiveFiberCoeff
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ)
    (a : Fin (m + 1)) : ℝ :=
  ∑ σ : MultiIndex n m,
    Q.gaussianCoordinateActiveFiberCoeffTerm i a σ x

@[simp] theorem gaussianCoordinateActiveFiberCoeff_zero
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianCoordinateActiveFiberCoeff i x 0 = 0 := by
  simp [gaussianCoordinateActiveFiberCoeff, gaussianCoordinateActiveFiberCoeffTerm]

theorem integrable_gaussianCoordinateActiveFiberCoeffTerm_mul_term
    (i : Fin n) (a : Fin (m + 1)) (σ τ : MultiIndex n m) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        Q.gaussianCoordinateActiveFiberCoeffTerm i a σ x *
          Q.gaussianCoordinateActiveFiberCoeffTerm i a τ x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold gaussianCoordinateActiveFiberCoeffTerm
  by_cases hσ : σ i = a ∧ a ≠ 0
  · by_cases hτ : τ i = a ∧ a ≠ 0
    · simp [hσ, hτ]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (integrable_gaussianCoordinateTailMonomial_mul_tail i σ τ).const_mul
          (Q.coeff σ * Q.coeff τ)
    · have hτ_ne : τ i ≠ a := by
        intro hτa
        exact hτ ⟨hτa, hσ.2⟩
      simp [hσ, hτ_ne]
  · simp [hσ]

/--
Gaussian mean of one pair of active-fiber coefficient terms.  Orthogonality of
the tail monomials collapses the term unless the two full multi-indices agree.
-/
theorem gaussianMean_gaussianCoordinateActiveFiberCoeffTerm_mul_term
    (i : Fin n) (a : Fin (m + 1)) (σ τ : MultiIndex n m) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianCoordinateActiveFiberCoeffTerm i a σ x *
            Q.gaussianCoordinateActiveFiberCoeffTerm i a τ x)
      =
    if σ = τ ∧ σ i = a ∧ a ≠ 0 then (Q.coeff σ) ^ (2 : ℕ) else 0 := by
  unfold gaussianCoordinateActiveFiberCoeffTerm
  by_cases hσ : σ i = a ∧ a ≠ 0
  · by_cases hτ : τ i = a ∧ a ≠ 0
    · simp [hσ, hτ]
      have hcoord : σ i = τ i := by
        rw [hσ.1, hτ.1]
      have herase :
          eraseCoordMultiIndex i σ = eraseCoordMultiIndex i τ ↔ σ = τ :=
        eraseCoordMultiIndex_eq_iff_of_coord_eq i hcoord
      calc
        gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              (Q.coeff σ * gaussianCoordinateTailMonomial i σ x) *
                (Q.coeff τ * gaussianCoordinateTailMonomial i τ x))
            =
          Q.coeff σ * Q.coeff τ *
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                gaussianCoordinateTailMonomial i σ x *
                  gaussianCoordinateTailMonomial i τ x) := by
            rw [show
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                (Q.coeff σ * gaussianCoordinateTailMonomial i σ x) *
                  (Q.coeff τ * gaussianCoordinateTailMonomial i τ x))
                =
              fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                (Q.coeff σ * Q.coeff τ) *
                  (gaussianCoordinateTailMonomial i σ x *
                    gaussianCoordinateTailMonomial i τ x) by
                funext x
                ring]
            unfold gaussianMean
            rw [integral_const_mul]
        _ =
          Q.coeff σ * Q.coeff τ *
            (if eraseCoordMultiIndex i σ = eraseCoordMultiIndex i τ then 1 else 0) := by
            rw [gaussianMean_gaussianCoordinateTailMonomial_mul_tail]
        _ =
          if σ = τ then (Q.coeff σ) ^ (2 : ℕ) else 0 := by
            by_cases hστ : σ = τ
            · subst τ
              simp [pow_two]
            · have herase_ne : eraseCoordMultiIndex i σ ≠ eraseCoordMultiIndex i τ := by
                intro h
                exact hστ (herase.mp h)
              simp [hστ, herase_ne]
    · have hτ_ne : τ i ≠ a := by
        intro hτa
        exact hτ ⟨hτa, hσ.2⟩
      have hστ_ne : σ ≠ τ := by
        intro hστ
        exact hτ (by
          rw [← hστ]
          exact hσ)
      simp [hσ, hτ_ne, hστ_ne, gaussianMean]
  · simp [hσ, gaussianMean]

/-- Conditional active-fiber second moment in the Gaussian replacement block. -/
def gaussianCoordinateActiveFiberSecondMoment
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  ∑ a : Fin (m + 1),
    (Q.gaussianCoordinateActiveFiberCoeff i x a) ^ (2 : ℕ)

/--
The conditional square mass of the active Gaussian fiber averages to the
coordinate influence.  This is the target-side tensorization identity behind
the Gaussian one-coordinate Lindeberg replacement step.
-/
theorem gaussianMean_gaussianCoordinateActiveFiberSecondMoment_eq_influence
    (i : Fin n) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianCoordinateActiveFiberSecondMoment i x)
      =
    Q.influence i := by
  classical
  let μ := gaussianPi (gaussianCoeffTargetDim n m)
  have hpoint :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianCoordinateActiveFiberSecondMoment i x)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        ∑ a : Fin (m + 1), ∑ σ : MultiIndex n m, ∑ τ : MultiIndex n m,
          Q.gaussianCoordinateActiveFiberCoeffTerm i a σ x *
            Q.gaussianCoordinateActiveFiberCoeffTerm i a τ x := by
    funext x
    unfold gaussianCoordinateActiveFiberSecondMoment gaussianCoordinateActiveFiberCoeff
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [pow_two, Finset.sum_mul_sum]
  have hmean_expand :
      gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            Q.gaussianCoordinateActiveFiberSecondMoment i x)
        =
      ∑ a : Fin (m + 1), ∑ σ : MultiIndex n m, ∑ τ : MultiIndex n m,
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            Q.gaussianCoordinateActiveFiberCoeffTerm i a σ x *
              Q.gaussianCoordinateActiveFiberCoeffTerm i a τ x) := by
    unfold gaussianMean
    rw [hpoint]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro a _ha
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl ?_
        intro σ _hσ
        rw [integral_finsetSum]
        intro τ _hτ
        exact Q.integrable_gaussianCoordinateActiveFiberCoeffTerm_mul_term i a σ τ
      · intro σ _hσ
        refine integrable_finsetSum
          (s := (Finset.univ : Finset (MultiIndex n m))) ?_
        intro τ _hτ
        exact Q.integrable_gaussianCoordinateActiveFiberCoeffTerm_mul_term i a σ τ
    · intro a _ha
      refine integrable_finsetSum
        (s := (Finset.univ : Finset (MultiIndex n m))) ?_
      intro σ _hσ
      refine integrable_finsetSum
        (s := (Finset.univ : Finset (MultiIndex n m))) ?_
      intro τ _hτ
      exact Q.integrable_gaussianCoordinateActiveFiberCoeffTerm_mul_term i a σ τ
  calc
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianCoordinateActiveFiberSecondMoment i x)
        =
      ∑ a : Fin (m + 1), ∑ σ : MultiIndex n m, ∑ τ : MultiIndex n m,
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            Q.gaussianCoordinateActiveFiberCoeffTerm i a σ x *
              Q.gaussianCoordinateActiveFiberCoeffTerm i a τ x) :=
        hmean_expand
    _ =
      ∑ a : Fin (m + 1), ∑ σ : MultiIndex n m, ∑ τ : MultiIndex n m,
        if σ = τ ∧ σ i = a ∧ a ≠ 0 then (Q.coeff σ) ^ (2 : ℕ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        exact Q.gaussianMean_gaussianCoordinateActiveFiberCoeffTerm_mul_term i a σ τ
    _ =
      ∑ σ : MultiIndex n m, if σ i = 0 then 0 else (Q.coeff σ) ^ (2 : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        calc
          (∑ a : Fin (m + 1), ∑ τ : MultiIndex n m,
              if σ = τ ∧ σ i = a ∧ a ≠ 0 then (Q.coeff σ) ^ (2 : ℕ) else 0)
              =
            ∑ a : Fin (m + 1),
              if σ i = a ∧ a ≠ 0 then (Q.coeff σ) ^ (2 : ℕ) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              rw [Finset.sum_eq_single σ]
              · simp
              · intro τ _hτ hτσ
                have hne : σ ≠ τ := fun h => hτσ h.symm
                simp [hne]
              · intro hnot
                exact False.elim (hnot (Finset.mem_univ σ))
          _ = if σ i = 0 then 0 else (Q.coeff σ) ^ (2 : ℕ) := by
              by_cases hσ0 : σ i = 0
              · rw [hσ0]
                apply Finset.sum_eq_zero
                intro a _ha
                by_cases ha0 : a = 0
                · simp [ha0]
                · have h0ne : (0 : Fin (m + 1)) ≠ a := fun h => ha0 h.symm
                  simp [h0ne]
              · rw [Finset.sum_eq_single (σ i)]
                · simp [hσ0]
                · intro a _ha hai
                  have hne : σ i ≠ a := fun h => hai h.symm
                  simp [hne]
                · intro hnot
                  exact False.elim (hnot (Finset.mem_univ (σ i)))
    _ = Q.influence i := by
        unfold influence coeffSq
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        by_cases hσ0 : σ i = 0
        · simp [hσ0]
        · simp [hσ0]

/--
The coordinate-active part of a Gaussian coefficient target is a linear form
in the active Gaussian replacement block, with the other coordinates absorbed
into tail-dependent coefficients.
-/
theorem gaussianTargetEval_coordinateActivePart_eq_basisLinearEval_fiberCoeff
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    (Q.coordinateActivePart i).gaussianTargetEval x =
      basisLinearEval (fun a x => gaussianCoordBasisValue x i a)
        (Q.gaussianCoordinateActiveFiberCoeff i x) x := by
  classical
  unfold gaussianTargetEval basisLinearEval gaussianCoordinateActiveFiberCoeff
    gaussianCoordinateActiveFiberCoeffTerm
  calc
    (∑ σ : MultiIndex n m,
        (if σ i = 0 then 0 else Q.coeff σ) * gaussianMonomialEval σ x)
        =
      ∑ σ : MultiIndex n m, ∑ a : Fin (m + 1),
        (if σ i = a ∧ a ≠ 0 then
            Q.coeff σ * gaussianCoordinateTailMonomial i σ x
          else
            0) *
          gaussianCoordBasisValue x i a := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        by_cases hσ0 : σ i = 0
        · simp [hσ0]
          symm
          apply Finset.sum_eq_zero
          intro a _ha
          by_cases ha0 : a = 0
          · simp [ha0]
          · have h0ne : (0 : Fin (m + 1)) ≠ a := fun h => ha0 h.symm
            simp [h0ne]
        · rw [Finset.sum_eq_single (σ i)]
          · rw [gaussianMonomialEval_eq_coord_mul_tail i σ x]
            simp [hσ0]
            ring
          · intro a _ha ha
            have hne : σ i ≠ a := fun h => ha h.symm
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ (σ i)))
    _ =
      ∑ a : Fin (m + 1), ∑ σ : MultiIndex n m,
        (if σ i = a ∧ a ≠ 0 then
            Q.coeff σ * gaussianCoordinateTailMonomial i σ x
          else
            0) *
          gaussianCoordBasisValue x i a := by
        rw [Finset.sum_comm]
    _ =
      ∑ a : Fin (m + 1),
        (∑ σ : MultiIndex n m,
          if σ i = a ∧ a ≠ 0 then
            Q.coeff σ * gaussianCoordinateTailMonomial i σ x
          else
            0) *
          gaussianCoordBasisValue x i a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul]

/--
For fixed outside coordinates, the Gaussian second moment of the active fiber
is exactly the square mass of its tail-dependent coefficients.
-/
theorem gaussianMean_basisLinearEval_activeFiberCoeff_sq_eq
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun y : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (basisLinearEval
            (fun a y => gaussianCoordBasisValue y i a)
            (Q.gaussianCoordinateActiveFiberCoeff i x) y) ^ (2 : ℕ))
      =
    Q.gaussianCoordinateActiveFiberSecondMoment i x := by
  simpa [gaussianCoordinateActiveFiberSecondMoment] using
    GaussianCoordinateReplacement.gaussianMean_basisLinearEval_sq_gaussianCoordBasis_eq_sum_sq
      i (Q.gaussianCoordinateActiveFiberCoeff i x)

/--
For fixed outside coordinates, the cubic Gaussian moment of the active fiber is
controlled by its conditional second moment.  This is the target-side
hypercontractive input for one Gaussian replacement block.
-/
theorem gaussianMean_abs_basisLinearEval_activeFiberCoeff_pow_three_le
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun y : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a y => gaussianCoordBasisValue y i a)
            (Q.gaussianCoordinateActiveFiberCoeff i x) y| ^ (3 : ℕ))
      ≤
    2 * (Q.gaussianCoordinateActiveFiberSecondMoment i x) ^ (3 / 2 : ℝ) := by
  have h :=
    GaussianCoordinateReplacement.gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul
      i (Q.gaussianCoordinateActiveFiberCoeff i x)
      (Q.gaussianCoordinateActiveFiberCoeff_zero i x)
  simpa [gaussianCoordinateActiveFiberSecondMoment] using h

/--
Budgeted conditional cubic Gaussian moment bound for an active fiber.  The
budget `I` is the form used when the conditional square mass is later averaged
and compared to a low-degree influence profile.
-/
theorem gaussianMean_abs_basisLinearEval_activeFiberCoeff_pow_three_le_budget
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ)
    {I : ℝ} (hI0 : 0 ≤ I)
    (hI : Q.gaussianCoordinateActiveFiberSecondMoment i x ≤ I) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun y : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a y => gaussianCoordBasisValue y i a)
            (Q.gaussianCoordinateActiveFiberCoeff i x) y| ^ (3 : ℕ))
      ≤
    2 * (I * Real.sqrt I) := by
  exact
    GaussianCoordinateReplacement.gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul_budget
      i (Q.gaussianCoordinateActiveFiberCoeff i x)
      (Q.gaussianCoordinateActiveFiberCoeff_zero i x) hI0
      (by
        rw [Q.gaussianMean_basisLinearEval_activeFiberCoeff_sq_eq i x]
        exact hI)

/-- Gaussian coefficient evaluation splits into coordinate-inactive plus active parts. -/
theorem gaussianTargetEval_eq_coordinateInactive_add_active
    (i : Fin n) :
    Q.gaussianTargetEval =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (Q.coordinateInactivePart i).gaussianTargetEval x +
          (Q.coordinateActivePart i).gaussianTargetEval x := by
  funext x
  unfold gaussianTargetEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hσi : σ i = 0
  · simp [coordinateInactivePart, coordinateActivePart, hσi]
  · simp [coordinateInactivePart, coordinateActivePart, hσi]

/-- The one-coordinate Gaussian active increment is centered. -/
theorem gaussianMean_gaussianTargetEval_coordinateActivePart_eq_zero
    (i : Fin n) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.coordinateActivePart i).gaussianTargetEval x)
      =
    0 := by
  rw [(Q.coordinateActivePart i).gaussianMean_gaussianTargetEval_eq_meanCoeff]
  exact meanCoeff_coordinateActivePart Q i

/--
Gaussian target version of the active-coordinate identity of the Lindeberg replacement: the
active increment has second moment equal to coordinate influence.
-/
theorem gaussianMean_gaussianTargetEval_coordinateActivePart_sq_eq_influence
    (i : Fin n) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ((Q.coordinateActivePart i).gaussianTargetEval x) ^ (2 : ℕ))
      =
    Q.influence i := by
  rw [(Q.coordinateActivePart i).gaussianMean_gaussianTargetEval_sq_eq_secondMomentCoeff]
  exact secondMomentCoeff_coordinateActivePart_eq_influence Q i

/-- Low-degree Gaussian active increments have second moment equal to low-degree influence. -/
theorem gaussianMean_gaussianTargetEval_lowDegreePart_coordinateActivePart_sq_eq_lowDegreeInfluence
    (d : ℕ) (i : Fin n) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (((Q.lowDegreePart d).coordinateActivePart i).gaussianTargetEval x) ^ (2 : ℕ))
      =
    Q.lowDegreeInfluence d i := by
  rw [((Q.lowDegreePart d).coordinateActivePart i).gaussianMean_gaussianTargetEval_sq_eq_secondMomentCoeff]
  rw [secondMomentCoeff_coordinateActivePart_eq_influence]
  exact Q.influence_lowDegreePart_eq d i

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- Coordinate-inactive Gaussian value of component `j` at replacement coordinate `i`. -/
def gaussianCoordinateInactiveValue
    (i : Fin n) (j : Fin k) :
    (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ :=
  ((Q.coord j).coordinateInactivePart i).gaussianTargetEval

/-- Coordinate-active Gaussian increment of component `j` at replacement coordinate `i`. -/
def gaussianCoordinateActiveIncrement
    (i : Fin n) (j : Fin k) :
    (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ :=
  ((Q.coord j).coordinateActivePart i).gaussianTargetEval

/--
Componentwise active Gaussian increments are one-block linear forms with
tail-dependent coefficients.  This is the vector form needed by the MIST
coordinate replacement step.
-/
theorem gaussianCoordinateActiveIncrement_eq_basisLinearEval_fiberCoeff
    (i : Fin n) (j : Fin k)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianCoordinateActiveIncrement i j x =
      basisLinearEval (fun a x => gaussianCoordBasisValue x i a)
        ((Q.coord j).gaussianCoordinateActiveFiberCoeff i x) x := by
  simpa [gaussianCoordinateActiveIncrement] using
    (Q.coord j).gaussianTargetEval_coordinateActivePart_eq_basisLinearEval_fiberCoeff i x

/-- Vector Gaussian evaluation splits componentwise into inactive plus active parts. -/
theorem gaussianTargetEval_coord_eq_inactive_add_active
    (i : Fin n) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) (j : Fin k) :
    Q.gaussianTargetEval x j =
      Q.gaussianCoordinateInactiveValue i j x +
        Q.gaussianCoordinateActiveIncrement i j x := by
  have h := (Q.coord j).gaussianTargetEval_eq_coordinateInactive_add_active i
  simpa [gaussianTargetEval, gaussianCoordinateInactiveValue,
    gaussianCoordinateActiveIncrement] using congrFun h x

/-- Componentwise Gaussian active increments are centered. -/
theorem gaussianMean_gaussianCoordinateActiveIncrement_eq_zero
    (i : Fin n) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianCoordinateActiveIncrement i j x)
      =
    0 := by
  exact (Q.coord j).gaussianMean_gaussianTargetEval_coordinateActivePart_eq_zero i

/-- Componentwise Gaussian active increment second moment equals component influence. -/
theorem gaussianMean_gaussianCoordinateActiveIncrement_sq_eq_coord_influence
    (i : Fin n) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianCoordinateActiveIncrement i j x) ^ (2 : ℕ))
      =
    (Q.coord j).influence i := by
  exact (Q.coord j).gaussianMean_gaussianTargetEval_coordinateActivePart_sq_eq_influence i

/-- Componentwise Gaussian active second moment is bounded by vector influence. -/
theorem gaussianMean_gaussianCoordinateActiveIncrement_sq_le_influence
    (i : Fin n) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianCoordinateActiveIncrement i j x) ^ (2 : ℕ))
      ≤
    Q.influence i := by
  rw [Q.gaussianMean_gaussianCoordinateActiveIncrement_sq_eq_coord_influence i j]
  exact Q.coord_influence_le_influence j i

/--
Low-degree componentwise Gaussian active increment second moment equals the
component low-degree influence.
-/
theorem gaussianMean_gaussianCoordinateActiveIncrement_lowDegreePart_sq_eq_coord_lowDegreeInfluence
    (d : ℕ) (i : Fin n) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ((Q.lowDegreePart d).gaussianCoordinateActiveIncrement i j x) ^ (2 : ℕ))
      =
    (Q.coord j).lowDegreeInfluence d i := by
  simpa [gaussianCoordinateActiveIncrement] using
    (Q.coord j).gaussianMean_gaussianTargetEval_lowDegreePart_coordinateActivePart_sq_eq_lowDegreeInfluence
      d i

/--
Low-degree componentwise Gaussian active second moment is bounded by vector low-degree
influence.
-/
theorem gaussianMean_gaussianCoordinateActiveIncrement_lowDegreePart_sq_le_lowDegreeInfluence
    (d : ℕ) (i : Fin n) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ((Q.lowDegreePart d).gaussianCoordinateActiveIncrement i j x) ^ (2 : ℕ))
      ≤
    Q.lowDegreeInfluence d i := by
  rw [Q.gaussianMean_gaussianCoordinateActiveIncrement_lowDegreePart_sq_eq_coord_lowDegreeInfluence d i j]
  exact Q.coord_lowDegreeInfluence_le_lowDegreeInfluence j d i

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
