import Invariance.Mossel.MIST.Hybrid.MixedScalarStep
import Invariance.Mossel.MIST.SmoothZeta.ScalarHybrid

/-!
# Ordered mixed finite/Gaussian scalar hybrids for MIST

This file defines the scalar hybrid state of the finite-to-Gaussian argument in the proof of
Mossel's Theorem 6.3 (Majority Is Stablest, MIST). At hybrid time `t`, coordinates with index
`< t` are read from the Gaussian coefficient target, while coordinates with index `≥ t` are read
from the finite orthonormal tensor-prefix source. It proves the pointwise decomposition of one
step into an inactive part and an active linear form, and identifies the two endpoints of the
chain.

The definitions are named so that the one-coordinate step theorem in
`Invariance.Mossel.MIST.Hybrid.MixedScalarStep` can be applied to them without large inline
products in theorem statements.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The basis value used by the ordered mixed scalar hybrid.

For coordinates before time `t`, this is the Gaussian replacement basis.  For
the remaining coordinates, it is the finite orthonormal source basis evaluated
on the tensor-prefix point.
-/
def orderedMixedScalarBasisValue
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (a : Fin (m + 1)) : ℝ :=
  if (i : ℕ) < t then
    gaussianCoordBasisValue z i a
  else
    (E i).basis a
      ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i)

@[simp] theorem orderedMixedScalarBasisValue_zero_time
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (a : Fin (m + 1)) :
    orderedMixedScalarBasisValue probSeq E 0 z x i a =
      (E i).basis a
        ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
  simp [orderedMixedScalarBasisValue]

theorem orderedMixedScalarBasisValue_all_gaussian
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (a : Fin (m + 1)) :
    orderedMixedScalarBasisValue probSeq E (n + 1) z x i a =
      gaussianCoordBasisValue z i a := by
  simp [orderedMixedScalarBasisValue, i.isLt]

/--
Pointwise scalar evaluation of a coefficient model in the ordered mixed
finite/Gaussian hybrid state.
-/
def orderedMixedScalarEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) : ℝ :=
  ∑ σ : MultiIndex (n + 1) m,
    Q.coeff σ *
      ∏ i : Fin (n + 1),
        orderedMixedScalarBasisValue probSeq E t z x i (σ i)

/--
The ordered mixed smooth-`ζ_λ` mean at hybrid time `t`: the Gaussian mean over the full
coefficient target of the tensor-prefix average of `ζ_λ` applied to `orderedMixedScalarEval`.
Coordinates not active at time `t` are ignored by `orderedMixedScalarEval`.
-/
def orderedMixedScalarSmoothZetaMean
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ) (lam : ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim (n + 1) m)
    (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          UniqueGames.mooExplicitZeta lam
            (Q.orderedMixedScalarEval probSeq E t z x)))

/-- Replace one finite tensor-prefix coordinate by a fresh value. -/
def orderedMixedScalarUpdateTensor
    (x : NonemptyTensorPowerType Ω n) (i : Fin (n + 1)) (ω : Ω) :
    NonemptyTensorPowerType Ω n :=
  (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n).symm
    (Function.update
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i ω)

omit [Fintype Ω] in
@[simp] theorem nonemptyTensorPowerFinEquiv_orderedMixedScalarUpdateTensor
    (x : NonemptyTensorPowerType Ω n) (i : Fin (n + 1)) (ω : Ω) :
    FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
        (orderedMixedScalarUpdateTensor x i ω)
      =
    Function.update
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i ω := by
  simp [orderedMixedScalarUpdateTensor]

omit [Fintype Ω] in
@[simp] theorem orderedMixedScalarUpdateTensor_self
    (x : NonemptyTensorPowerType Ω n) (i : Fin (n + 1)) (ω : Ω) :
    FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
        (orderedMixedScalarUpdateTensor x i ω) i = ω := by
  simp

omit [Fintype Ω] in
theorem orderedMixedScalarUpdateTensor_of_ne
    (x : NonemptyTensorPowerType Ω n) {i j : Fin (n + 1)} (hji : j ≠ i)
    (ω : Ω) :
    FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
        (orderedMixedScalarUpdateTensor x i ω) j =
      FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x j := by
  simp [Function.update_of_ne hji]

/--
Swap the active tensor-prefix coordinate with an external fresh sample.  The
map is its own inverse; under the product law
`tensorPrefixMass probSeq n × probSeq i`, this is the finite resampling
change of variables.
-/
def orderedMixedScalarUpdateSwapEquiv
    (i : Fin (n + 1)) :
    NonemptyTensorPowerType Ω n × Ω ≃ NonemptyTensorPowerType Ω n × Ω where
  toFun p :=
    (orderedMixedScalarUpdateTensor p.1 i p.2,
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n p.1) i)
  invFun p :=
    (orderedMixedScalarUpdateTensor p.1 i p.2,
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n p.1) i)
  left_inv p := by
    rcases p with ⟨x, ω⟩
    refine Prod.ext ?_ ?_
    · apply (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n).injective
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [orderedMixedScalarUpdateTensor_of_ne, hji]
    · simp
  right_inv p := by
    rcases p with ⟨x, ω⟩
    refine Prod.ext ?_ ?_
    · apply (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n).injective
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [orderedMixedScalarUpdateTensor_of_ne, hji]
    · simp

theorem tensorPrefixMass_weight_mul_active_weight_update_swap
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (x : NonemptyTensorPowerType Ω n) (i : Fin (n + 1)) (ω : Ω) :
    (FiniteProbabilityMass.tensorPrefixMass probSeq n).weight x *
        (probSeq i).weight ω =
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).weight
          (orderedMixedScalarUpdateTensor x i ω) *
        (probSeq i).weight
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
  classical
  rw [FiniteProbabilityMass.tensorPrefixMass_weight_eq_finprod probSeq x]
  rw [FiniteProbabilityMass.tensorPrefixMass_weight_eq_finprod probSeq
    (orderedMixedScalarUpdateTensor x i ω)]
  let W : Fin (n + 1) → Ω → ℝ := fun j η => (probSeq j).weight η
  have hi : i ∈ (Finset.univ : Finset (Fin (n + 1))) := by simp
  have hleft :
      (∏ j : Fin (n + 1),
          (probSeq j).weight
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j))
        =
      (∏ j ∈ (Finset.univ.erase i),
          W j ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)) *
        W i ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
    unfold W
    rw [Finset.prod_eq_prod_sdiff_singleton_mul hi]
    simp [Finset.sdiff_singleton_eq_erase]
  have hright :
      (∏ j : Fin (n + 1),
          (probSeq j).weight
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
              (orderedMixedScalarUpdateTensor x i ω)) j))
        =
      (∏ j ∈ (Finset.univ.erase i),
          W j ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)) *
        W i ω := by
    unfold W
    rw [Finset.prod_eq_prod_sdiff_singleton_mul hi]
    have hinactive :
        (∏ j ∈ (Finset.univ \ {i}),
            (probSeq j).weight
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
                (orderedMixedScalarUpdateTensor x i ω)) j))
          =
        ∏ j ∈ (Finset.univ \ {i}),
            (probSeq j).weight
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j ≠ i := by
        intro h
        subst j
        simp at hj
      simp [orderedMixedScalarUpdateTensor_of_ne x hji ω]
    calc
      (∏ j ∈ Finset.univ \ {i},
          (probSeq j).weight
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
              (orderedMixedScalarUpdateTensor x i ω)) j)) *
          (probSeq i).weight
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
              (orderedMixedScalarUpdateTensor x i ω)) i)
          =
        (∏ j ∈ Finset.univ \ {i},
            (probSeq j).weight
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)) *
          (probSeq i).weight ω := by
        rw [hinactive]
        simp
      _ =
        (∏ j ∈ Finset.univ.erase i,
            (probSeq j).weight
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)) *
          (probSeq i).weight ω := by
        simp [Finset.sdiff_singleton_eq_erase]
  rw [hleft, hright]
  ring

/--
Finite tensor-prefix resampling identity for the ordered scalar hybrid update.
Sampling an outside tensor prefix and then resampling coordinate `i` has the
same law as the original tensor prefix.
-/
theorem tensorPrefixMass_avg_orderedMixedScalarUpdateTensor
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (i : Fin (n + 1))
    (f : NonemptyTensorPowerType Ω n → ℝ) :
    ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
        (fun p : NonemptyTensorPowerType Ω n × Ω =>
          f (orderedMixedScalarUpdateTensor p.1 i p.2))
      =
    (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg f := by
  classical
  let mass : FiniteProbabilityMass (NonemptyTensorPowerType Ω n) :=
    FiniteProbabilityMass.tensorPrefixMass probSeq n
  let coord : FiniteProbabilityMass Ω := probSeq i
  let swap := orderedMixedScalarUpdateSwapEquiv (Ω := Ω) (n := n) i
  calc
    ((FiniteProbabilityMass.tensorPrefixMass probSeq n).prod (probSeq i)).avg
        (fun p : NonemptyTensorPowerType Ω n × Ω =>
          f (orderedMixedScalarUpdateTensor p.1 i p.2))
        =
      ∑ p : NonemptyTensorPowerType Ω n × Ω,
        mass.weight p.1 * coord.weight p.2 *
          f (orderedMixedScalarUpdateTensor p.1 i p.2) := by
        rfl
    _ =
      ∑ p : NonemptyTensorPowerType Ω n × Ω,
        mass.weight (orderedMixedScalarUpdateTensor p.1 i p.2) *
          coord.weight ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n p.1) i) *
          f (orderedMixedScalarUpdateTensor p.1 i p.2) := by
        refine Finset.sum_congr rfl ?_
        intro p _hp
        rw [show
            mass.weight p.1 * coord.weight p.2 =
              mass.weight (orderedMixedScalarUpdateTensor p.1 i p.2) *
                coord.weight
                  ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n p.1) i) by
          simpa [mass, coord] using
            tensorPrefixMass_weight_mul_active_weight_update_swap probSeq p.1 i p.2]
    _ =
      ∑ p : NonemptyTensorPowerType Ω n × Ω,
        mass.weight p.1 * coord.weight p.2 * f p.1 := by
        exact Fintype.sum_equiv swap
          (fun p : NonemptyTensorPowerType Ω n × Ω =>
            mass.weight (orderedMixedScalarUpdateTensor p.1 i p.2) *
              coord.weight
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n p.1) i) *
              f (orderedMixedScalarUpdateTensor p.1 i p.2))
          (fun p : NonemptyTensorPowerType Ω n × Ω =>
            mass.weight p.1 * coord.weight p.2 * f p.1)
          (fun p => rfl)
    _ =
      mass.avg f := by
        unfold FiniteProbabilityMass.avg
        calc
          ∑ p : NonemptyTensorPowerType Ω n × Ω,
            mass.weight p.1 * coord.weight p.2 * f p.1
            =
          ∑ x : NonemptyTensorPowerType Ω n, ∑ ω : Ω,
            mass.weight x * coord.weight ω * f x := by
            rw [Fintype.sum_prod_type]
          _ =
          ∑ x : NonemptyTensorPowerType Ω n,
            mass.weight x * f x *
              (∑ ω : Ω, coord.weight ω) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            ring
          _ =
          ∑ x : NonemptyTensorPowerType Ω n, mass.weight x * f x := by
            rw [coord.total]
            simp

/-- Product of all ordered mixed basis factors except the active coordinate. -/
def orderedMixedScalarTailMonomial
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (σ : MultiIndex (n + 1) m) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))) \ {i},
    orderedMixedScalarBasisValue probSeq E t z x j (σ j)

/--
Tail-dependent active-coordinate coefficient of the ordered mixed scalar
hybrid.  The coefficient at basis index `0` is zero by construction.
-/
def orderedMixedScalarActiveCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (a : Fin (m + 1)) : ℝ :=
  ∑ σ : MultiIndex (n + 1) m,
    if σ i = a ∧ a ≠ 0 then
      Q.coeff σ * orderedMixedScalarTailMonomial probSeq E t z x i σ
    else
      0

@[simp] theorem orderedMixedScalarActiveCoeff_zero
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) :
    Q.orderedMixedScalarActiveCoeff probSeq E t z x i 0 = 0 := by
  unfold orderedMixedScalarActiveCoeff
  apply Finset.sum_eq_zero
  intro σ _hσ
  simp

/-- Ordered mixed evaluation decomposes into inactive plus active parts. -/
theorem orderedMixedScalarEval_eq_inactive_add_active
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) :
    Q.orderedMixedScalarEval probSeq E t z x =
      (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E t z x +
        (Q.coordinateActivePart i).orderedMixedScalarEval probSeq E t z x := by
  unfold orderedMixedScalarEval coordinateInactivePart coordinateActivePart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hσi : σ i = 0
  · simp [hσi]
  · simp [hσi]

/--
If coordinate `i` is still finite at time `t`, the active part is a finite
linear form in that coordinate with the named active coefficients above.
-/
theorem orderedMixedScalarActiveEval_eq_basisLinearEval_activeCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (hfinite : ¬ (i : ℕ) < t) :
    (Q.coordinateActivePart i).orderedMixedScalarEval probSeq E t z x =
      basisLinearEval (E i).basis
        (Q.orderedMixedScalarActiveCoeff probSeq E t z x i)
        ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
  classical
  unfold orderedMixedScalarEval basisLinearEval orderedMixedScalarActiveCoeff
    orderedMixedScalarTailMonomial coordinateActivePart
  calc
    (∑ σ : MultiIndex (n + 1) m,
        (if σ i = 0 then 0 else Q.coeff σ) *
          ∏ j : Fin (n + 1),
            orderedMixedScalarBasisValue probSeq E t z x j (σ j))
        =
      ∑ σ : MultiIndex (n + 1) m, ∑ a : Fin (m + 1),
        (if σ i = a ∧ a ≠ 0 then
            Q.coeff σ *
              ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))) \ {i},
                orderedMixedScalarBasisValue probSeq E t z x j (σ j)
          else
            0) *
          (E i).basis a
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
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
          · have hbasis :
                orderedMixedScalarBasisValue probSeq E t z x i (σ i) =
                  (E i).basis (σ i)
                    ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
              simp [orderedMixedScalarBasisValue, hfinite]
            rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
              (Finset.mem_univ i)
              (fun j : Fin (n + 1) =>
                orderedMixedScalarBasisValue probSeq E t z x j (σ j))]
            rw [hbasis]
            simp [hσ0]
            ring
          · intro a _ha ha
            have hne : σ i ≠ a := fun h => ha h.symm
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ (σ i)))
    _ =
      ∑ a : Fin (m + 1), ∑ σ : MultiIndex (n + 1) m,
        (if σ i = a ∧ a ≠ 0 then
            Q.coeff σ *
              ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))) \ {i},
                orderedMixedScalarBasisValue probSeq E t z x j (σ j)
          else
            0) *
          (E i).basis a
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
        rw [Finset.sum_comm]
    _ =
      ∑ a : Fin (m + 1),
        (∑ σ : MultiIndex (n + 1) m,
          if σ i = a ∧ a ≠ 0 then
            Q.coeff σ *
              ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))) \ {i},
                orderedMixedScalarBasisValue probSeq E t z x j (σ j)
          else
            0) *
          (E i).basis a
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul]

/--
If coordinate `i` has already been replaced by the Gaussian block at time `t`,
the active part is a Gaussian linear form with the same named active
coefficients.
-/
theorem orderedMixedScalarActiveEval_eq_gaussianBasisLinearEval_activeCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (hgauss : (i : ℕ) < t) :
    (Q.coordinateActivePart i).orderedMixedScalarEval probSeq E t z x =
      basisLinearEval
        (fun a y => gaussianCoordBasisValue y i a)
        (Q.orderedMixedScalarActiveCoeff probSeq E t z x i)
        z := by
  classical
  unfold orderedMixedScalarEval basisLinearEval orderedMixedScalarActiveCoeff
    orderedMixedScalarTailMonomial coordinateActivePart
  calc
    (∑ σ : MultiIndex (n + 1) m,
        (if σ i = 0 then 0 else Q.coeff σ) *
          ∏ j : Fin (n + 1),
            orderedMixedScalarBasisValue probSeq E t z x j (σ j))
        =
      ∑ σ : MultiIndex (n + 1) m, ∑ a : Fin (m + 1),
        (if σ i = a ∧ a ≠ 0 then
            Q.coeff σ *
              ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))) \ {i},
                orderedMixedScalarBasisValue probSeq E t z x j (σ j)
          else
            0) *
          gaussianCoordBasisValue z i a := by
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
          · have hbasis :
                orderedMixedScalarBasisValue probSeq E t z x i (σ i) =
                  gaussianCoordBasisValue z i (σ i) := by
              simp [orderedMixedScalarBasisValue, hgauss]
            rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
              (Finset.mem_univ i)
              (fun j : Fin (n + 1) =>
                orderedMixedScalarBasisValue probSeq E t z x j (σ j))]
            rw [hbasis]
            simp [hσ0]
            ring
          · intro a _ha ha
            have hne : σ i ≠ a := fun h => ha h.symm
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ (σ i)))
    _ =
      ∑ a : Fin (m + 1), ∑ σ : MultiIndex (n + 1) m,
        (if σ i = a ∧ a ≠ 0 then
            Q.coeff σ *
              ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))) \ {i},
                orderedMixedScalarBasisValue probSeq E t z x j (σ j)
          else
            0) *
          gaussianCoordBasisValue z i a := by
        rw [Finset.sum_comm]
    _ =
      ∑ a : Fin (m + 1),
        (∑ σ : MultiIndex (n + 1) m,
          if σ i = a ∧ a ≠ 0 then
            Q.coeff σ *
              ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))) \ {i},
                orderedMixedScalarBasisValue probSeq E t z x j (σ j)
          else
            0) *
          gaussianCoordBasisValue z i a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul]

theorem orderedMixedScalarBasisValue_time_succ_active_ne
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    {i j : Fin (n + 1)} (hji : j ≠ i) (a : Fin (m + 1)) :
    orderedMixedScalarBasisValue probSeq E (i : ℕ) z x j a =
      orderedMixedScalarBasisValue probSeq E ((i : ℕ) + 1) z x j a := by
  by_cases hlt : (j : ℕ) < (i : ℕ)
  · have hlt_succ : (j : ℕ) < (i : ℕ) + 1 := by omega
    simp [orderedMixedScalarBasisValue, hlt, hlt_succ]
  · have hle : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_not_lt hlt
    have hlt_succ : ¬ (j : ℕ) < (i : ℕ) + 1 := by
      intro h
      have hji_val : (j : ℕ) = (i : ℕ) := by omega
      exact hji (Fin.ext hji_val)
    simp [orderedMixedScalarBasisValue, hlt, hlt_succ]

theorem orderedMixedScalarTailMonomial_time_succ_active
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (σ : MultiIndex (n + 1) m) :
    orderedMixedScalarTailMonomial probSeq E (i : ℕ) z x i σ =
      orderedMixedScalarTailMonomial probSeq E ((i : ℕ) + 1) z x i σ := by
  unfold orderedMixedScalarTailMonomial
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    simp at hj
  exact orderedMixedScalarBasisValue_time_succ_active_ne
    probSeq E z x hji (σ j)

theorem orderedMixedScalarActiveCoeff_time_succ_active
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (a : Fin (m + 1)) :
    Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ) z x i a =
      Q.orderedMixedScalarActiveCoeff probSeq E ((i : ℕ) + 1) z x i a := by
  unfold orderedMixedScalarActiveCoeff
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hterm : σ i = a ∧ a ≠ 0
  · simp [hterm, orderedMixedScalarTailMonomial_time_succ_active]
  · simp [hterm]

theorem orderedMixedScalarBasisValue_update_active_ne
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    {i j : Fin (n + 1)} (hji : j ≠ i) (ω : Ω)
    (a : Fin (m + 1)) :
    orderedMixedScalarBasisValue probSeq E t z
        (orderedMixedScalarUpdateTensor x i ω) j a =
      orderedMixedScalarBasisValue probSeq E t z x j a := by
  by_cases hjt : (j : ℕ) < t
  · simp [orderedMixedScalarBasisValue, hjt]
  · simp [orderedMixedScalarBasisValue, hjt,
      orderedMixedScalarUpdateTensor_of_ne x hji ω]

theorem orderedMixedScalarTailMonomial_update_active
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (ω : Ω) (σ : MultiIndex (n + 1) m) :
    orderedMixedScalarTailMonomial probSeq E t z
        (orderedMixedScalarUpdateTensor x i ω) i σ =
      orderedMixedScalarTailMonomial probSeq E t z x i σ := by
  unfold orderedMixedScalarTailMonomial
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    simp at hj
  exact orderedMixedScalarBasisValue_update_active_ne
    probSeq E t z x hji ω (σ j)

theorem orderedMixedScalarActiveCoeff_update_active
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (ω : Ω) (a : Fin (m + 1)) :
    Q.orderedMixedScalarActiveCoeff probSeq E t z
        (orderedMixedScalarUpdateTensor x i ω) i a =
      Q.orderedMixedScalarActiveCoeff probSeq E t z x i a := by
  unfold orderedMixedScalarActiveCoeff
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hterm : σ i = a ∧ a ≠ 0
  · simp [hterm, orderedMixedScalarTailMonomial_update_active]
  · simp [hterm]

theorem orderedMixedScalarInactiveEval_update_active
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (ω : Ω) :
    (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E t z
        (orderedMixedScalarUpdateTensor x i ω) =
      (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E t z x := by
  unfold orderedMixedScalarEval
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hσi : σ i = 0
  · have hcoeff : (Q.coordinateInactivePart i).coeff σ = Q.coeff σ := by
      simp [coordinateInactivePart, hσi]
    rw [hcoeff]
    change
      Q.coeff σ *
          (∏ j : Fin (n + 1),
            orderedMixedScalarBasisValue probSeq E t z
              (orderedMixedScalarUpdateTensor x i ω) j (σ j))
        =
      Q.coeff σ *
          (∏ j : Fin (n + 1),
            orderedMixedScalarBasisValue probSeq E t z x j (σ j))
    refine congrArg (fun r => Q.coeff σ * r) ?_
    refine Finset.prod_congr rfl ?_
    intro j _hj
    by_cases hji : j = i
    · subst j
      by_cases hit : (i : ℕ) < t
      · simp [orderedMixedScalarBasisValue, hit, hσi]
      · rw [show
            orderedMixedScalarBasisValue probSeq E t z
                (orderedMixedScalarUpdateTensor x i ω) i (σ i) = 1 by
              rw [hσi]
              simp [orderedMixedScalarBasisValue, hit,
                congrFun (E i).basis_zero ω]]
        rw [show
            orderedMixedScalarBasisValue probSeq E t z x i (σ i) = 1 by
              rw [hσi]
              simp [orderedMixedScalarBasisValue, hit,
                congrFun (E i).basis_zero
                  ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i)]]
    · exact orderedMixedScalarBasisValue_update_active_ne
        probSeq E t z x hji ω (σ j)
  · have hcoeff : (Q.coordinateInactivePart i).coeff σ = 0 := by
      simp [coordinateInactivePart, hσi]
    rw [hcoeff]
    ring

/--
Source-side pointwise form of the ordered step at coordinate `i`: replacing
the finite value in coordinate `i` gives inactive tail plus the active finite
linear increment.
-/
theorem orderedMixedScalarEval_update_active_eq_inactive_add_finiteLinear
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) (ω : Ω) :
    Q.orderedMixedScalarEval probSeq E (i : ℕ) z
        (orderedMixedScalarUpdateTensor x i ω) =
      (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z x +
        basisLinearEval (E i).basis
          (Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ) z x i)
          ω := by
  rw [Q.orderedMixedScalarEval_eq_inactive_add_active]
  rw [Q.orderedMixedScalarInactiveEval_update_active]
  have hfinite : ¬ (i : ℕ) < (i : ℕ) := by omega
  rw [Q.orderedMixedScalarActiveEval_eq_basisLinearEval_activeCoeff
    probSeq E (i : ℕ) z (orderedMixedScalarUpdateTensor x i ω) i hfinite]
  rw [show
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
          (orderedMixedScalarUpdateTensor x i ω)) i = ω by
        simp]
  congr 1
  unfold basisLinearEval
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [Q.orderedMixedScalarActiveCoeff_update_active
    probSeq E (i : ℕ) z x i ω a]

/--
Target-side pointwise form of the ordered step at coordinate `i`: after time
`i+1`, the active coordinate is a Gaussian linear form with the same tail
coefficients as at time `i`.
-/
theorem orderedMixedScalarEval_time_succ_eq_inactive_add_gaussianLinear
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (i : Fin (n + 1)) :
    Q.orderedMixedScalarEval probSeq E ((i : ℕ) + 1) z x =
      (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z x +
        basisLinearEval
          (fun a y => gaussianCoordBasisValue y i a)
          (Q.orderedMixedScalarActiveCoeff probSeq E (i : ℕ) z x i)
          z := by
  rw [Q.orderedMixedScalarEval_eq_inactive_add_active]
  have hinactive :
      (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E ((i : ℕ) + 1) z x =
        (Q.coordinateInactivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z x := by
    unfold orderedMixedScalarEval
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    by_cases hσi : σ i = 0
    · have hcoeff : (Q.coordinateInactivePart i).coeff σ = Q.coeff σ := by
        simp [coordinateInactivePart, hσi]
      rw [hcoeff]
      change
        Q.coeff σ *
            (∏ j : Fin (n + 1),
              orderedMixedScalarBasisValue probSeq E ((i : ℕ) + 1) z x j (σ j))
          =
        Q.coeff σ *
            (∏ j : Fin (n + 1),
              orderedMixedScalarBasisValue probSeq E (i : ℕ) z x j (σ j))
      refine congrArg (fun r => Q.coeff σ * r) ?_
      refine Finset.prod_congr rfl ?_
      intro j _hj
      by_cases hji : j = i
      · subst j
        rw [show
            orderedMixedScalarBasisValue probSeq E ((i : ℕ) + 1) z x i (σ i) = 1 by
              rw [hσi]
              simp [orderedMixedScalarBasisValue, Nat.lt_succ_self (i : ℕ)]]
        rw [show
            orderedMixedScalarBasisValue probSeq E (i : ℕ) z x i (σ i) = 1 by
              rw [hσi]
              simp [orderedMixedScalarBasisValue,
                congrFun (E i).basis_zero
                  ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i)]]
      · exact orderedMixedScalarBasisValue_time_succ_active_ne
          probSeq E z x hji (σ j) |>.symm
    · have hcoeff : (Q.coordinateInactivePart i).coeff σ = 0 := by
        simp [coordinateInactivePart, hσi]
      rw [hcoeff]
      ring
  rw [hinactive]
  have hgauss : (i : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_self _
  rw [Q.orderedMixedScalarActiveEval_eq_gaussianBasisLinearEval_activeCoeff
    probSeq E ((i : ℕ) + 1) z x i hgauss]
  congr 1
  unfold basisLinearEval
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [(Q.orderedMixedScalarActiveCoeff_time_succ_active
    probSeq E z x i a).symm]

/--
At time `0`, the ordered mixed evaluation is the ordinary finite tensor-prefix
evaluation.
-/
theorem orderedMixedScalarEval_zero_time
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    Q.orderedMixedScalarEval probSeq E 0 z x =
      Q.tensorPrefixEval probSeq E x := by
  unfold orderedMixedScalarEval tensorPrefixEval
    FiniteOrthonormalEnsemble.tensorPrefixLinearEval tensorCoeff
  let e :=
    FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  have hrhs :
      (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          Q.coeff (e a) *
            FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n a x)
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          Q.coeff (e a) *
            ∏ i : Fin (n + 1),
              (E i).basis (e a i)
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [FiniteOrthonormalEnsemble.tensorPrefixBasis_eq_finprod probSeq E a x]
  rw [hrhs]
  change
    (∑ σ : MultiIndex (n + 1) m,
        Q.coeff σ *
          ∏ i : Fin (n + 1),
            (E i).basis (σ i)
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i))
      =
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.coeff (e a) *
          ∏ i : Fin (n + 1),
            (E i).basis (e a i)
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i)
  rw [show
      (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          Q.coeff (e a) *
            ∏ i : Fin (n + 1),
              (E i).basis (e a i)
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i))
        =
      ∑ σ : MultiIndex (n + 1) m,
          Q.coeff σ *
            ∏ i : Fin (n + 1),
              (E i).basis (σ i)
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) by
        exact e.sum_comp
          (fun σ : MultiIndex (n + 1) m =>
            Q.coeff σ *
              ∏ i : Fin (n + 1),
                (E i).basis (σ i)
                  ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i))]

/--
At time `n+1`, the ordered mixed evaluation is the scalar Gaussian coefficient
target evaluation.
-/
theorem orderedMixedScalarEval_all_gaussian
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    Q.orderedMixedScalarEval probSeq E (n + 1) z x =
      Q.gaussianTargetEval z := by
  unfold orderedMixedScalarEval gaussianTargetEval gaussianMonomialEval
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  simp [orderedMixedScalarBasisValue_all_gaussian]

/--
At time `0` the ordered mixed chain is the finite source: its smooth-`ζ_λ` mean is the
tensor-prefix average of `ζ_λ` applied to the finite evaluation of `Q`.
-/
theorem orderedMixedScalarSmoothZetaMean_zero_time
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (lam : ℝ) :
    Q.orderedMixedScalarSmoothZetaMean probSeq E 0 lam =
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          UniqueGames.mooExplicitZeta lam (Q.tensorPrefixEval probSeq E x)) := by
  unfold orderedMixedScalarSmoothZetaMean
  rw [show
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            UniqueGames.mooExplicitZeta lam
              (Q.orderedMixedScalarEval probSeq E 0 z x)))
        =
      fun _z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            UniqueGames.mooExplicitZeta lam (Q.tensorPrefixEval probSeq E x)) by
        funext z
        refine congrArg (FiniteProbabilityMass.avg _) ?_
        funext x
        rw [Q.orderedMixedScalarEval_zero_time probSeq E z x]]
  simp [_root_.gaussianMean, gaussianMean]

/--
The target endpoint of the ordered mixed chain is the scalar Gaussian
smooth-`ζ_λ` target.
-/
theorem orderedMixedScalarSmoothZetaMean_all_gaussian
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (lam : ℝ) :
    Q.orderedMixedScalarSmoothZetaMean probSeq E (n + 1) lam =
      Q.gaussianSmoothZetaMean lam := by
  unfold orderedMixedScalarSmoothZetaMean gaussianSmoothZetaMean
  refine Gaussian.gaussianMean_eq_of_pointwise ?_
  intro z
  rw [show
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            UniqueGames.mooExplicitZeta lam
              (Q.orderedMixedScalarEval probSeq E (n + 1) z x))
        =
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
          (fun _x : NonemptyTensorPowerType Ω n =>
            UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval z)) by
        refine congrArg (FiniteProbabilityMass.avg _) ?_
        funext x
        rw [Q.orderedMixedScalarEval_all_gaussian probSeq E z x]]
  rw [FiniteProbabilityMass.avg_const]

end MultilinearCoefficientModel

end

end Invariance.Mossel
