import Invariance.Mossel.MIST.Pair.BonamiMean
import Invariance.Mossel.Tensorization.ProductAlgebra
import Invariance.Mossel.TensorPrefix.Diagonal

/-!
# Tensorizing pair diagonal basis correlations

This file proves the tensor-product algebra behind the SVD/diagonal step in the proof of
Theorem 6.3 (Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of
functions*. The pair MIST transfer takes a weighted diagonal product law
(`PairBonamiWeightedDiagonalProductLaw`) for the full prefix as a hypothesis. Here that law is
constructed from one-coordinate data: if each coordinate has diagonal left/right basis
correlations, then the tensor-prefix basis correlations are diagonal with the product weight.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m : ℕ}

/-- Product of one-coordinate diagonal weights over a right-associated prefix. -/
def pairTensorPrefixDiagonalWeight
    (w : ℕ → Fin (m + 1) → ℝ) :
    (N : ℕ) → NonemptyTensorPowerType (Fin (m + 1)) N → ℝ
  | 0, a => w 0 a
  | N + 1, a =>
      w 0 a.1 * pairTensorPrefixDiagonalWeight (fun i : ℕ => w (i + 1)) N a.2

/--
The product weight `pairTensorPrefixDiagonalWeight`, reindexed by `MultiIndex (N + 1) m`.
-/
def pairTensorPrefixMultiIndexWeight
    (w : ℕ → Fin (m + 1) → ℝ) (N : ℕ) :
    MultiIndex (N + 1) m → ℝ :=
  fun σ =>
    pairTensorPrefixDiagonalWeight w N
      ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N).symm σ)

/--
One-coordinate diagonal basis-correlation data for a finite correlated source.

For each coordinate `i`, the left basis `EX i` and right basis `EY i` diagonalize
the cross-correlation form of the pair law `PXY i`, with diagonal weight
`w i a`.
-/
def PairCoordinateDiagonalBasis
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ) : Prop :=
  ∀ (i : ℕ) (a b : Fin (m + 1)),
    (PXY i).avg
        (fun xy : X × Y =>
          (EX i).ensemble.basis a xy.1 * (EY i).ensemble.basis b xy.2)
      =
    if a = b then w i a else 0

/-- The all-constant diagonal weight in a coordinate diagonal basis is `1`. -/
theorem PairCoordinateDiagonalBasis.weight_zero
    {PXY : ℕ → FiniteProbabilityMass (X × Y)}
    {EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m}
    {EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m}
    {w : ℕ → Fin (m + 1) → ℝ}
    (H : PairCoordinateDiagonalBasis PXY EX EY w) :
    ∀ i : ℕ, w i 0 = 1 := by
  intro i
  have hdiag := H i 0 0
  have hconst :
      (PXY i).avg
          (fun xy : X × Y =>
            (EX i).ensemble.basis 0 xy.1 * (EY i).ensemble.basis 0 xy.2)
        =
      (PXY i).avg (fun _ : X × Y => (1 : ℝ)) := by
    refine congrArg (FiniteProbabilityMass.avg (PXY i)) ?_
    funext xy
    rw [congrFun (EX i).ensemble.basis_zero xy.1,
      congrFun (EY i).ensemble.basis_zero xy.2]
    ring
  calc
    w i 0
        =
      (PXY i).avg
          (fun xy : X × Y =>
            (EX i).ensemble.basis 0 xy.1 * (EY i).ensemble.basis 0 xy.2) := by
        simpa using hdiag.symm
    _ = (PXY i).avg (fun _ : X × Y => (1 : ℝ)) := hconst
    _ = 1 := FiniteProbabilityMass.avg_const (PXY i) 1

/--
The nonconstant diagonal weights in a coordinate diagonal basis are bounded by
the one-coordinate maximal correlation.
-/
theorem PairCoordinateDiagonalBasis.abs_weight_nonzero_le_of_maxCorrelationAtMost
    {PXY : ℕ → FiniteProbabilityMass (X × Y)}
    {EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m}
    {EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m}
    {w : ℕ → Fin (m + 1) → ℝ} {ρ : ℝ}
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (hρ : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) :
    ∀ (i : ℕ) (a : Fin (m + 1)), a ≠ 0 → |w i a| ≤ ρ := by
  intro i a ha
  let leftBasis : X → ℝ := fun x : X => (EX i).ensemble.basis a x
  let rightBasis : Y → ℝ := fun y : Y => (EY i).ensemble.basis a y
  have hleft_mean : (marginalLeft (PXY i)).avg leftBasis = 0 := by
    simpa [leftBasis, ha] using (EX i).ensemble.avg_basis a
  have hright_mean : (marginalRight (PXY i)).avg rightBasis = 0 := by
    simpa [rightBasis, ha] using (EY i).ensemble.avg_basis a
  have hleft_second : (marginalLeft (PXY i)).secondMoment leftBasis ≤ 1 := by
    have horth := (EX i).ensemble.orthonormal a a
    have heq :
        (marginalLeft (PXY i)).secondMoment leftBasis = 1 := by
      simpa [FiniteProbabilityMass.secondMoment, leftBasis, pow_two] using horth
    rw [heq]
  have hright_second : (marginalRight (PXY i)).secondMoment rightBasis ≤ 1 := by
    have horth := (EY i).ensemble.orthonormal a a
    have heq :
        (marginalRight (PXY i)).secondMoment rightBasis = 1 := by
      simpa [FiniteProbabilityMass.secondMoment, rightBasis, pow_two] using horth
    rw [heq]
  have hcorr :=
    hρ i leftBasis rightBasis hleft_mean hright_mean hleft_second hright_second
  have hweight :
      FiniteProbabilityMass.pairAvg (PXY i) leftBasis rightBasis = w i a := by
    simpa [FiniteProbabilityMass.pairAvg, leftBasis, rightBasis] using H i a a
  rwa [hweight] at hcorr

/--
The tensor-prefix form of the diagonal basis-correlation identity.

This is the product-basis algebra of the SVD step in Mossel's Theorem 6.3: coordinatewise diagonal
cross moments tensorize to a diagonal cross moment on the full finite prefix, with diagonal weight
equal to the product of the coordinate weights.
-/
theorem pairTensorPrefixDiagonalBasisExpectation
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (H : PairCoordinateDiagonalBasis PXY EX EY w) :
    ∀ (N : ℕ)
      (a b : NonemptyTensorPowerType (Fin (m + 1)) N),
      (pairTensorPrefixMass PXY N).avg
          (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
            FiniteOrthonormalEnsemble.tensorPrefixBasis
                (fun i : ℕ => marginalLeft (PXY i))
                (fun i : ℕ => (EX i).ensemble) N a z.1 *
              FiniteOrthonormalEnsemble.tensorPrefixBasis
                (fun i : ℕ => marginalRight (PXY i))
                (fun i : ℕ => (EY i).ensemble) N b z.2)
        =
      if a = b then pairTensorPrefixDiagonalWeight w N a else 0
  | 0, a, b => by
      change (PXY 0).avg
          (fun xy : X × Y =>
            (EX 0).ensemble.basis a xy.1 * (EY 0).ensemble.basis b xy.2)
        = if a = b then w 0 a else 0
      exact H 0 a b
  | N + 1, a, b => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) :=
        fun i : ℕ => PXY (i + 1)
      let EXtail :
          ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (Ptail i)) m :=
        fun i : ℕ => EX (i + 1)
      let EYtail :
          ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (Ptail i)) m :=
        fun i : ℕ => EY (i + 1)
      let wtail : ℕ → Fin (m + 1) → ℝ :=
        fun i : ℕ => w (i + 1)
      let tailLaw := pairTensorPrefixMass Ptail N
      let leftTailBasis :=
        FiniteOrthonormalEnsemble.tensorPrefixBasis
          (fun i : ℕ => marginalLeft (Ptail i))
          (fun i : ℕ => (EXtail i).ensemble) N a.2
      let rightTailBasis :=
        FiniteOrthonormalEnsemble.tensorPrefixBasis
          (fun i : ℕ => marginalRight (Ptail i))
          (fun i : ℕ => (EYtail i).ensemble) N b.2
      have Htail : PairCoordinateDiagonalBasis Ptail EXtail EYtail wtail := by
        intro i c d
        exact H (i + 1) c d
      have htail :=
        pairTensorPrefixDiagonalBasisExpectation Ptail EXtail EYtail wtail Htail
          N a.2 b.2
      have hhead := H 0 a.1 b.1
      calc
        (pairTensorPrefixMass PXY (N + 1)).avg
            (fun z : NonemptyTensorPowerType X (N + 1) ×
                NonemptyTensorPowerType Y (N + 1) =>
              FiniteOrthonormalEnsemble.tensorPrefixBasis
                  (fun i : ℕ => marginalLeft (PXY i))
                  (fun i : ℕ => (EX i).ensemble) (N + 1) a z.1 *
                FiniteOrthonormalEnsemble.tensorPrefixBasis
                  (fun i : ℕ => marginalRight (PXY i))
                  (fun i : ℕ => (EY i).ensemble) (N + 1) b z.2)
            =
          ((PXY 0).prod tailLaw).avg
            (fun z : (X × Y) ×
                (NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N) =>
              ((EX 0).ensemble.basis a.1 z.1.1 *
                  (EY 0).ensemble.basis b.1 z.1.2) *
                (leftTailBasis z.2.1 * rightTailBasis z.2.2)) := by
            change
              (pairTensorMass (PXY 0) tailLaw).avg
                  (fun z : (X × NonemptyTensorPowerType X N) ×
                      (Y × NonemptyTensorPowerType Y N) =>
                    ((EX 0).ensemble.basis a.1 z.1.1 * leftTailBasis z.1.2) *
                      ((EY 0).ensemble.basis b.1 z.2.1 *
                        rightTailBasis z.2.2))
                =
              ((PXY 0).prod tailLaw).avg
                (fun z : (X × Y) ×
                    (NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N) =>
                  ((EX 0).ensemble.basis a.1 z.1.1 *
                      (EY 0).ensemble.basis b.1 z.1.2) *
                    (leftTailBasis z.2.1 * rightTailBasis z.2.2))
            rw [pairTensorMass_avg]
            refine congrArg (FiniteProbabilityMass.avg ((PXY 0).prod tailLaw)) ?_
            funext z
            ring
        _ =
          (PXY 0).avg
              (fun xy : X × Y =>
                (EX 0).ensemble.basis a.1 xy.1 *
                  (EY 0).ensemble.basis b.1 xy.2) *
            tailLaw.avg
              (fun z : NonemptyTensorPowerType X N ×
                  NonemptyTensorPowerType Y N =>
                leftTailBasis z.1 * rightTailBasis z.2) := by
            exact prod_avg_mul (PXY 0) tailLaw
              (fun xy : X × Y =>
                (EX 0).ensemble.basis a.1 xy.1 *
                  (EY 0).ensemble.basis b.1 xy.2)
              (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
                leftTailBasis z.1 * rightTailBasis z.2)
        _ =
          (if a.1 = b.1 then w 0 a.1 else 0) *
            (if a.2 = b.2 then pairTensorPrefixDiagonalWeight wtail N a.2 else 0) := by
            rw [hhead]
            rw [htail]
        _ =
          if a = b then pairTensorPrefixDiagonalWeight w (N + 1) a else 0 := by
            by_cases hhead_eq : a.1 = b.1
            · by_cases htail_eq : a.2 = b.2
              · have hab : a = b := Prod.ext hhead_eq htail_eq
                simp [hab, pairTensorPrefixDiagonalWeight, wtail]
              · have hab : a ≠ b := by
                  intro h
                  exact htail_eq (congrArg Prod.snd h)
                simp [hhead_eq, htail_eq, hab]
            · have hab : a ≠ b := by
                intro h
                exact hhead_eq (congrArg Prod.fst h)
              simp [hhead_eq, hab]

/--
Coordinatewise diagonal weights bounded by `ρ` on nonconstant basis vectors
tensorize to a `ρ^degree` bound on tensor-prefix basis weights.
-/
theorem abs_pairTensorPrefixDiagonalWeight_le_rho_pow_tensorIndexDegree
    (w : ℕ → Fin (m + 1) → ℝ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hw_zero : ∀ i : ℕ, |w i 0| ≤ 1)
    (hw_nonzero : ∀ (i : ℕ) (a : Fin (m + 1)), a ≠ 0 → |w i a| ≤ ρ) :
    ∀ (N : ℕ) (a : NonemptyTensorPowerType (Fin (m + 1)) N),
      |pairTensorPrefixDiagonalWeight w N a|
        ≤ ρ ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) N a
  | 0, a => by
      by_cases ha : a = (0 : Fin (m + 1))
      · have hdeg :
            FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) 0 a = 0 := by
          unfold FiniteOrthonormalEnsemble.tensorIndexDegree
          split
          · rfl
          · contradiction
        rw [hdeg, pow_zero]
        rw [ha]
        exact hw_zero 0
      · have hdeg :
            FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) 0 a = 1 := by
          unfold FiniteOrthonormalEnsemble.tensorIndexDegree
          split
          · contradiction
          · rfl
        rw [hdeg, pow_one]
        exact hw_nonzero 0 a ha
  | N + 1, a => by
      let wtail : ℕ → Fin (m + 1) → ℝ :=
        fun i : ℕ => w (i + 1)
      have htail_zero : ∀ i : ℕ, |wtail i 0| ≤ 1 := by
        intro i
        exact hw_zero (i + 1)
      have htail_nonzero :
          ∀ (i : ℕ) (c : Fin (m + 1)), c ≠ 0 → |wtail i c| ≤ ρ := by
        intro i c hc
        exact hw_nonzero (i + 1) c hc
      have htail :=
        abs_pairTensorPrefixDiagonalWeight_le_rho_pow_tensorIndexDegree
          wtail hρ0 htail_zero htail_nonzero N a.2
      by_cases hhead : a.1 = 0
      · have hhead_bound : |w 0 a.1| ≤ 1 := by
          simpa [hhead] using hw_zero 0
        have htail_nonneg :
            0 ≤ ρ ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) N a.2 :=
          pow_nonneg hρ0 _
        calc
          |pairTensorPrefixDiagonalWeight w (N + 1) a|
              =
            |w 0 a.1| * |pairTensorPrefixDiagonalWeight wtail N a.2| := by
              simp [pairTensorPrefixDiagonalWeight, wtail, abs_mul]
          _ ≤
            1 * ρ ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) N a.2 :=
              mul_le_mul hhead_bound htail
                (abs_nonneg _) zero_le_one
          _ =
            ρ ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) (N + 1) a := by
              simp [FiniteOrthonormalEnsemble.tensorIndexDegree, hhead]
      · have hhead_bound : |w 0 a.1| ≤ ρ :=
          hw_nonzero 0 a.1 hhead
        have htail_nonneg :
            0 ≤ ρ ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) N a.2 :=
          pow_nonneg hρ0 _
        calc
          |pairTensorPrefixDiagonalWeight w (N + 1) a|
              =
            |w 0 a.1| * |pairTensorPrefixDiagonalWeight wtail N a.2| := by
              simp [pairTensorPrefixDiagonalWeight, wtail, abs_mul]
          _ ≤
            ρ * ρ ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) N a.2 :=
              mul_le_mul hhead_bound htail
                (abs_nonneg _) hρ0
          _ =
            ρ ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) (N + 1) a := by
              simp [FiniteOrthonormalEnsemble.tensorIndexDegree, hhead, pow_add]

/--
`MultiIndex` form of the tensorized diagonal weight bound.  This is the
coefficient-level bound required by
`PairBonamiWeightedDiagonalProductLaw.weightBound`.
-/
theorem abs_pairTensorPrefixMultiIndexWeight_le_rho_pow_degree
    (w : ℕ → Fin (m + 1) → ℝ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hw_zero : ∀ i : ℕ, |w i 0| ≤ 1)
    (hw_nonzero : ∀ (i : ℕ) (a : Fin (m + 1)), a ≠ 0 → |w i a| ≤ ρ)
    (N : ℕ) (Q : MultilinearCoefficientModel (N + 1) m)
    (σ : MultiIndex (N + 1) m) :
    |pairTensorPrefixMultiIndexWeight w N σ| ≤ ρ ^ Q.degree σ := by
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N
  let a : NonemptyTensorPowerType (Fin (m + 1)) N := e.symm σ
  have hbase :=
    abs_pairTensorPrefixDiagonalWeight_le_rho_pow_tensorIndexDegree
      w hρ0 hw_zero hw_nonzero N a
  have he : e a = σ := by
    dsimp [a, e]
    exact (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
      (Fin (m + 1)) N).apply_symm_apply σ
  have hdeg :
      Q.degree σ =
        FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) N a := by
    rw [← he]
    exact Q.degree_nonemptyTensorPowerFinEquiv a
  simpa [pairTensorPrefixMultiIndexWeight, a, hdeg] using hbase

/--
The `MultiIndex` version of the tensorized diagonal weight agrees with the
right-associated tensor-index version after reindexing.
-/
theorem pairTensorPrefixMultiIndexWeight_nonemptyTensorPowerFinEquiv
    (w : ℕ → Fin (m + 1) → ℝ) (N : ℕ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) N) :
    pairTensorPrefixMultiIndexWeight w N
        (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
          (Fin (m + 1)) N a)
      =
    pairTensorPrefixDiagonalWeight w N a := by
  simp [pairTensorPrefixMultiIndexWeight]

/--
If every one-coordinate all-constant diagonal weight is `1`, then the
tensor-prefix all-constant diagonal weight is `1`.
-/
theorem pairTensorPrefixDiagonalWeight_zeroIndex
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1) :
    ∀ N : ℕ,
      pairTensorPrefixDiagonalWeight w N
          (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N)
        =
      1
  | 0 => by
      simpa [pairTensorPrefixDiagonalWeight] using hw_zero 0
  | N + 1 => by
      let wtail : ℕ → Fin (m + 1) → ℝ := fun i : ℕ => w (i + 1)
      have htail :
          pairTensorPrefixDiagonalWeight wtail N
              (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N)
            =
          1 :=
        pairTensorPrefixDiagonalWeight_zeroIndex wtail
          (fun i : ℕ => hw_zero (i + 1)) N
      simp [pairTensorPrefixDiagonalWeight, FiniteOrthonormalEnsemble.tensorPrefixZeroIndex,
        wtail, hw_zero 0, htail]

/--
The tensorized `MultiIndex` weight is normalized at the all-constant
multi-index.
-/
theorem pairTensorPrefixMultiIndexWeight_zeroMultiIndex
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1) (N : ℕ) :
    pairTensorPrefixMultiIndexWeight w N (zeroMultiIndex (N + 1) m) = 1 := by
  have hz := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_zeroIndex m N
  rw [← hz]
  exact pairTensorPrefixMultiIndexWeight_nonemptyTensorPowerFinEquiv w N
    (FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N) |>.trans
      (pairTensorPrefixDiagonalWeight_zeroIndex w hw_zero N)

/--
Expectation of two tensor-prefix linear expansions under a diagonal correlated
prefix law.

This is the coefficient-sum form of the SVD tensorization step: after expanding
the left and right functions in their tensor-product bases, all off-diagonal
terms vanish and the diagonal terms are multiplied by the tensorized weights.
-/
theorem pairTensorPrefix_avg_tensorPrefixLinearEval_mul
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ)
    (c d : NonemptyTensorPowerType (Fin (m + 1)) N → ℝ) :
    (pairTensorPrefixMass PXY N).avg
        (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
          FiniteOrthonormalEnsemble.tensorPrefixLinearEval
              (fun i : ℕ => marginalLeft (PXY i))
              (fun i : ℕ => (EX i).ensemble) N c z.1 *
            FiniteOrthonormalEnsemble.tensorPrefixLinearEval
              (fun i : ℕ => marginalRight (PXY i))
              (fun i : ℕ => (EY i).ensemble) N d z.2)
      =
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
      c a * d a * pairTensorPrefixDiagonalWeight w N a := by
  let leftBasis :=
    FiniteOrthonormalEnsemble.tensorPrefixBasis
      (fun i : ℕ => marginalLeft (PXY i))
      (fun i : ℕ => (EX i).ensemble) N
  let rightBasis :=
    FiniteOrthonormalEnsemble.tensorPrefixBasis
      (fun i : ℕ => marginalRight (PXY i))
      (fun i : ℕ => (EY i).ensemble) N
  let mass := pairTensorPrefixMass PXY N
  have hdiag :=
    pairTensorPrefixDiagonalBasisExpectation PXY EX EY w H N
  calc
    mass.avg
        (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
          FiniteOrthonormalEnsemble.tensorPrefixLinearEval
              (fun i : ℕ => marginalLeft (PXY i))
              (fun i : ℕ => (EX i).ensemble) N c z.1 *
            FiniteOrthonormalEnsemble.tensorPrefixLinearEval
              (fun i : ℕ => marginalRight (PXY i))
              (fun i : ℕ => (EY i).ensemble) N d z.2)
        =
      mass.avg
        (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
          ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
            ∑ b : NonemptyTensorPowerType (Fin (m + 1)) N,
              (c a * d b) * (leftBasis a z.1 * rightBasis b z.2)) := by
        refine congrArg (FiniteProbabilityMass.avg mass) ?_
        funext z
        unfold FiniteOrthonormalEnsemble.tensorPrefixLinearEval leftBasis rightBasis
        calc
          (∑ a : NonemptyTensorPowerType (Fin (m + 1)) N, c a *
              FiniteOrthonormalEnsemble.tensorPrefixBasis
                (fun i => marginalLeft (PXY i)) (fun i => (EX i).ensemble) N a z.1) *
              (∑ b : NonemptyTensorPowerType (Fin (m + 1)) N, d b *
                FiniteOrthonormalEnsemble.tensorPrefixBasis
                  (fun i => marginalRight (PXY i)) (fun i => (EY i).ensemble) N b z.2)
              =
            ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
              (c a *
                FiniteOrthonormalEnsemble.tensorPrefixBasis
                  (fun i => marginalLeft (PXY i)) (fun i => (EX i).ensemble) N a z.1) *
                (∑ b : NonemptyTensorPowerType (Fin (m + 1)) N, d b *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis
                    (fun i => marginalRight (PXY i)) (fun i => (EY i).ensemble) N b z.2) := by
              rw [Finset.sum_mul]
          _ =
            ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
              ∑ b : NonemptyTensorPowerType (Fin (m + 1)) N,
                (c a *
                  FiniteOrthonormalEnsemble.tensorPrefixBasis
                    (fun i => marginalLeft (PXY i)) (fun i => (EX i).ensemble) N a z.1) *
                  (d b *
                    FiniteOrthonormalEnsemble.tensorPrefixBasis
                      (fun i => marginalRight (PXY i)) (fun i => (EY i).ensemble) N b z.2) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              rw [Finset.mul_sum]
          _ =
            ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
              ∑ b : NonemptyTensorPowerType (Fin (m + 1)) N,
                (c a * d b) *
                  (FiniteOrthonormalEnsemble.tensorPrefixBasis
                      (fun i => marginalLeft (PXY i)) (fun i => (EX i).ensemble) N a z.1 *
                    FiniteOrthonormalEnsemble.tensorPrefixBasis
                      (fun i => marginalRight (PXY i)) (fun i => (EY i).ensemble) N b z.2) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              refine Finset.sum_congr rfl ?_
              intro b _hb
              ring
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) N,
          mass.avg
            (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
              (c a * d b) * (leftBasis a z.1 * rightBasis b z.2)) := by
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) N,
          (c a * d b) *
            (if a = b then pairTensorPrefixDiagonalWeight w N a else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left]
        rw [hdiag a b]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        c a * d a * pairTensorPrefixDiagonalWeight w N a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _hb hba
          simp [Ne.symm hba]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))

/--
Separate the all-constant tensor coefficient from the nonconstant diagonal
bilinear form.
-/
theorem sum_tensorCoeff_mul_weight_eq_meanCoeff_mul_add_diagonalCenteredBilinear
    (N : ℕ) (Q R : MultilinearCoefficientModel (N + 1) m)
    (W : MultiIndex (N + 1) m → ℝ)
    (hWzero : W (zeroMultiIndex (N + 1) m) = 1) :
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
      Q.tensorCoeff a * R.tensorCoeff a *
        W (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N a))
      =
    Q.meanCoeff * R.meanCoeff +
      MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
  classical
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N
  let z : MultiIndex (N + 1) m := zeroMultiIndex (N + 1) m
  have hsum_reindex :
      (∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        Q.tensorCoeff a * R.tensorCoeff a * W (e a))
        =
      ∑ σ : MultiIndex (N + 1) m, Q.coeff σ * R.coeff σ * W σ := by
    unfold MultilinearCoefficientModel.tensorCoeff
    change
      (∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        Q.coeff (e a) * R.coeff (e a) * W (e a))
        =
      ∑ σ : MultiIndex (N + 1) m, Q.coeff σ * R.coeff σ * W σ
    exact e.sum_comp
      (fun σ : MultiIndex (N + 1) m => Q.coeff σ * R.coeff σ * W σ)
  have hsplit :
      (∑ σ : MultiIndex (N + 1) m, Q.coeff σ * R.coeff σ * W σ)
        =
      (∑ σ : MultiIndex (N + 1) m,
        ((if σ = z then Q.coeff z * R.coeff z else 0) +
          (if σ = z then 0 else W σ * Q.coeff σ * R.coeff σ))) := by
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    by_cases hσ : σ = z
    · simp [hσ, z, hWzero]
    · simp [hσ]
      ring
  have hconst :
      (∑ σ : MultiIndex (N + 1) m,
        if σ = z then Q.coeff z * R.coeff z else 0)
        =
      Q.coeff z * R.coeff z := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro σ _hσ hσz
      simp [hσz]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ z))
  calc
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
      Q.tensorCoeff a * R.tensorCoeff a * W (e a))
        =
      ∑ σ : MultiIndex (N + 1) m, Q.coeff σ * R.coeff σ * W σ :=
        hsum_reindex
    _ =
      (∑ σ : MultiIndex (N + 1) m,
        ((if σ = z then Q.coeff z * R.coeff z else 0) +
          (if σ = z then 0 else W σ * Q.coeff σ * R.coeff σ))) :=
        hsplit
    _ =
      (∑ σ : MultiIndex (N + 1) m,
        if σ = z then Q.coeff z * R.coeff z else 0) +
        (∑ σ : MultiIndex (N + 1) m,
          if σ = z then 0 else W σ * Q.coeff σ * R.coeff σ) := by
        rw [Finset.sum_add_distrib]
    _ =
      Q.meanCoeff * R.meanCoeff +
        MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
        rw [hconst]
        rfl

/--
For a complete coordinate-varying source basis, finite-prefix Bonami smoothing
is exactly coefficient noise on the source coefficient model.
-/
theorem tensorPrefixOp_bonamiNoiseOperator_prefixCoefficientModel
    {Ω : Type*} [Fintype Ω]
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (prob i) m)
    (N : ℕ) (η : ℝ)
    (f : NonemptyTensorPowerType Ω N → ℝ) :
    FiniteProbabilityMass.tensorPrefixOp
        (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (prob i) η) N f
      =
    ((prefixCoefficientModel E N f).noise η).tensorPrefixEval
      prob (sequenceEnsemble E) := by
  let Q := prefixCoefficientModel E N f
  have heval : Q.tensorPrefixEval prob (sequenceEnsemble E) = f := by
    simpa [Q] using tensorPrefixEval_prefixCoefficientModel E N f
  have hdiag :
      FiniteOrthonormalEnsemble.OneCoordDiagonalAction
        prob (sequenceEnsemble E)
        (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (prob i) η) η :=
    FiniteOrthonormalEnsemble.oneCoordDiagonalAction_bonamiNoiseOperator
      prob (sequenceEnsemble E) η
  have hnoise :=
    Q.tensorPrefixOp_tensorPrefixEval_eq_noise prob (sequenceEnsemble E)
      (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (prob i) η)
      hdiag
  rw [heval] at hnoise
  simpa [Q] using hnoise

/--
Raw correlated product expectation in a coordinatewise diagonal basis equals
the weighted diagonal coefficient form.
-/
theorem pairBonamiRawProductAvg_eq_weightedDiagonalRawProductForm_of_coordinateDiagonalBasis
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    pairBonamiRawProductAvg PXY N f g =
      pairBonamiWeightedDiagonalRawProductForm EX EY N
        (pairTensorPrefixMultiIndexWeight w N) f g := by
  let px : ℕ → FiniteProbabilityMass X := fun i : ℕ => marginalLeft (PXY i)
  let py : ℕ → FiniteProbabilityMass Y := fun i : ℕ => marginalRight (PXY i)
  let Q := pairLeftSourceModel EX N f
  let R := pairRightSourceModel EY N g
  let W : MultiIndex (N + 1) m → ℝ := pairTensorPrefixMultiIndexWeight w N
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N
  have hf_eval : Q.tensorPrefixEval px (sequenceEnsemble EX) = f := by
    simpa [Q, px, pairLeftSourceModel] using
      tensorPrefixEval_prefixCoefficientModel EX N f
  have hg_eval : R.tensorPrefixEval py (sequenceEnsemble EY) = g := by
    simpa [R, py, pairRightSourceModel] using
      tensorPrefixEval_prefixCoefficientModel EY N g
  have hQmean :
      (FiniteProbabilityMass.tensorPrefixMass px N).avg f = Q.meanCoeff := by
    rw [← hf_eval]
    simpa [Q, px] using
      Q.avg_tensorPrefixEval_eq_meanCoeff px (sequenceEnsemble EX)
  have hRmean :
      (FiniteProbabilityMass.tensorPrefixMass py N).avg g = R.meanCoeff := by
    rw [← hg_eval]
    simpa [R, py] using
      R.avg_tensorPrefixEval_eq_meanCoeff py (sequenceEnsemble EY)
  have hdiag_sum :=
    pairTensorPrefix_avg_tensorPrefixLinearEval_mul PXY EX EY w H
      N Q.tensorCoeff R.tensorCoeff
  have hsum_weight :
      (∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        Q.tensorCoeff a * R.tensorCoeff a * pairTensorPrefixDiagonalWeight w N a)
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        Q.tensorCoeff a * R.tensorCoeff a * W (e a) := by
    refine Finset.sum_congr rfl ?_
    intro a _ha
    have hwapp :
        W (e a) = pairTensorPrefixDiagonalWeight w N a := by
      simpa [W, e] using
        pairTensorPrefixMultiIndexWeight_nonemptyTensorPowerFinEquiv w N a
    rw [hwapp]
  have hWzero : W (zeroMultiIndex (N + 1) m) = 1 := by
    exact pairTensorPrefixMultiIndexWeight_zeroMultiIndex w hw_zero N
  have hsplit :
      (∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        Q.tensorCoeff a * R.tensorCoeff a * W (e a))
        =
      Q.meanCoeff * R.meanCoeff +
        MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
    simpa [e] using
      sum_tensorCoeff_mul_weight_eq_meanCoeff_mul_add_diagonalCenteredBilinear
        N Q R W hWzero
  have hform :
      pairBonamiWeightedDiagonalRawProductForm EX EY N W f g =
        Q.meanCoeff * R.meanCoeff +
          MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
    simp [pairBonamiWeightedDiagonalRawProductForm, pairBonamiMeanProduct,
      Q, R, W, px, py, pairLeftSourceModel, pairRightSourceModel,
      hQmean, hRmean]
  calc
    pairBonamiRawProductAvg PXY N f g
        =
      (pairTensorPrefixMass PXY N).avg
        (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
          Q.tensorPrefixEval px (fun i : ℕ => (EX i).ensemble) z.1 *
            R.tensorPrefixEval py (fun i : ℕ => (EY i).ensemble) z.2) := by
        unfold pairBonamiRawProductAvg FiniteProbabilityMass.pairAvg
        rw [← hf_eval, ← hg_eval]
        rfl
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        Q.tensorCoeff a * R.tensorCoeff a * pairTensorPrefixDiagonalWeight w N a := by
        simpa [Q, R, px, py, MultilinearCoefficientModel.tensorPrefixEval,
          sequenceEnsemble] using hdiag_sum
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) N,
        Q.tensorCoeff a * R.tensorCoeff a * W (e a) :=
        hsum_weight
    _ =
      Q.meanCoeff * R.meanCoeff +
        MultilinearCoefficientModel.diagonalCenteredBilinear Q R W :=
        hsplit
    _ =
      pairBonamiWeightedDiagonalRawProductForm EX EY N W f g :=
        hform.symm

/--
After Bonami smoothing both endpoints, the same coordinatewise diagonal basis
data gives the weighted diagonal coefficient form with noisy coefficient
models.
-/
theorem pairBonamiSmoothedProductAvg_eq_weightedDiagonalSmoothedProductForm_of_coordinateDiagonalBasis
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    pairBonamiSmoothedProductAvg PXY
        (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i)) N γ f g
      =
    pairBonamiWeightedDiagonalSmoothedProductForm EX EY N
      (pairTensorPrefixMultiIndexWeight w N) γ f g := by
  let px : ℕ → FiniteProbabilityMass X := fun i : ℕ => marginalLeft (PXY i)
  let py : ℕ → FiniteProbabilityMass Y := fun i : ℕ => marginalRight (PXY i)
  let Q := pairLeftSourceModel EX N f
  let R := pairRightSourceModel EY N g
  let W : MultiIndex (N + 1) m → ℝ := pairTensorPrefixMultiIndexWeight w N
  let smF := pairBonamiSmoothedLeft px N γ f
  let smG := pairBonamiSmoothedRight py N γ g
  have hsmF_eval :
      smF = ((Q.noise (1 - γ)).tensorPrefixEval px (sequenceEnsemble EX)) := by
    simpa [smF, Q, px, pairBonamiSmoothedLeft, pairLeftSourceModel] using
      tensorPrefixOp_bonamiNoiseOperator_prefixCoefficientModel
        px EX N (1 - γ) f
  have hsmG_eval :
      smG = ((R.noise (1 - γ)).tensorPrefixEval py (sequenceEnsemble EY)) := by
    simpa [smG, R, py, pairBonamiSmoothedRight, pairRightSourceModel] using
      tensorPrefixOp_bonamiNoiseOperator_prefixCoefficientModel
        py EY N (1 - γ) g
  have hmodelF :
      pairLeftSourceModel EX N smF = Q.noise (1 - γ) := by
    rw [hsmF_eval]
    simpa [Q, px, pairLeftSourceModel] using
      prefixCoefficientModel_tensorPrefixEval_eq px EX N (Q.noise (1 - γ))
  have hmodelG :
      pairRightSourceModel EY N smG = R.noise (1 - γ) := by
    rw [hsmG_eval]
    simpa [R, py, pairRightSourceModel] using
      prefixCoefficientModel_tensorPrefixEval_eq py EY N (R.noise (1 - γ))
  have hmeanF :
      (FiniteProbabilityMass.tensorPrefixMass px N).avg smF =
        (FiniteProbabilityMass.tensorPrefixMass px N).avg f := by
    simpa [smF, px, pairBonamiSmoothedLeft] using
      FiniteProbabilityMass.avg_tensorPrefixOp_bonamiNoiseOperator
        px (1 - γ) N f
  have hmeanG :
      (FiniteProbabilityMass.tensorPrefixMass py N).avg smG =
        (FiniteProbabilityMass.tensorPrefixMass py N).avg g := by
    simpa [smG, py, pairBonamiSmoothedRight] using
      FiniteProbabilityMass.avg_tensorPrefixOp_bonamiNoiseOperator
        py (1 - γ) N g
  have hraw :=
    pairBonamiRawProductAvg_eq_weightedDiagonalRawProductForm_of_coordinateDiagonalBasis
      PXY EX EY w hw_zero H N smF smG
  have hform :
      pairBonamiWeightedDiagonalRawProductForm EX EY N W smF smG =
        pairBonamiWeightedDiagonalSmoothedProductForm EX EY N W γ f g := by
    unfold pairBonamiWeightedDiagonalRawProductForm
      pairBonamiWeightedDiagonalSmoothedProductForm pairBonamiMeanProduct
    change
      (FiniteProbabilityMass.tensorPrefixMass px N).avg smF *
          (FiniteProbabilityMass.tensorPrefixMass py N).avg smG +
            MultilinearCoefficientModel.diagonalCenteredBilinear
              (pairLeftSourceModel EX N smF) (pairRightSourceModel EY N smG) W
        =
      (FiniteProbabilityMass.tensorPrefixMass px N).avg f *
          (FiniteProbabilityMass.tensorPrefixMass py N).avg g +
            MultilinearCoefficientModel.diagonalCenteredBilinear
              (Q.noise (1 - γ)) (R.noise (1 - γ)) W
    rw [hmeanF, hmeanG, hmodelF, hmodelG]
  calc
    pairBonamiSmoothedProductAvg PXY
        (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i)) N γ f g
        =
      pairBonamiRawProductAvg PXY N smF smG := by
        simp [pairBonamiSmoothedProductAvg, pairBonamiRawProductAvg,
          FiniteProbabilityMass.pairAvg, smF, smG, px, py]
    _ =
      pairBonamiWeightedDiagonalRawProductForm EX EY N W smF smG := by
        simpa [W] using hraw
    _ =
      pairBonamiWeightedDiagonalSmoothedProductForm EX EY N W γ f g :=
        hform

/--
Coordinatewise diagonal basis correlations give the weighted diagonal product law
`PairBonamiWeightedDiagonalProductLaw` used in the pair MIST smoothing step.

Once each coordinate has diagonal cross moments with nonconstant weights bounded by `ρ`, the whole
prefix has a weighted diagonal raw and Bonami-smoothed product representation with weights bounded
by `ρ^degree`.
-/
theorem pairBonamiWeightedDiagonalProductLaw_of_coordinateDiagonalBasis
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1)
    (hw_nonzero :
      ∀ (i : ℕ) (a : Fin (m + 1)), a ≠ 0 → |w i a| ≤ ρ)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    PairBonamiWeightedDiagonalProductLaw PXY
      (fun i : ℕ => marginalLeft (PXY i))
      (fun i : ℕ => marginalRight (PXY i))
      EX EY N ρ (pairTensorPrefixMultiIndexWeight w N) f g := by
  constructor
  · intro σ _hσ
    have hw_zero_abs : ∀ i : ℕ, |w i 0| ≤ 1 := by
      intro i
      rw [hw_zero i]
      simp
    exact
      abs_pairTensorPrefixMultiIndexWeight_le_rho_pow_degree
        w hρ0 hw_zero_abs hw_nonzero N (pairLeftSourceModel EX N f) σ
  · exact
      pairBonamiRawProductAvg_eq_weightedDiagonalRawProductForm_of_coordinateDiagonalBasis
        PXY EX EY w hw_zero H N f g
  · intro γ
    exact
      pairBonamiSmoothedProductAvg_eq_weightedDiagonalSmoothedProductForm_of_coordinateDiagonalBasis
        PXY EX EY w hw_zero H N γ f g

/--
The maximal-correlation form of `pairBonamiWeightedDiagonalProductLaw_of_coordinateDiagonalBasis`.

The hypotheses are the coordinate diagonal basis identity and the one-coordinate
maximal-correlation bound; the normalization of the constant weight and the bound `ρ` on the
nonconstant weights are derived from orthonormality and maximal correlation.
-/
theorem pairBonamiWeightedDiagonalProductLaw_of_coordinateDiagonalBasis_maxCorrelationAtMost
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    PairBonamiWeightedDiagonalProductLaw PXY
      (fun i : ℕ => marginalLeft (PXY i))
      (fun i : ℕ => marginalRight (PXY i))
      EX EY N ρ (pairTensorPrefixMultiIndexWeight w N) f g :=
  pairBonamiWeightedDiagonalProductLaw_of_coordinateDiagonalBasis
    PXY EX EY w hρ0 H.weight_zero
    (H.abs_weight_nonzero_le_of_maxCorrelationAtMost hρ) H N f g

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
