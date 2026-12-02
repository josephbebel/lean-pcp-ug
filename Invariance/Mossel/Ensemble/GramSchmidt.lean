import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Invariance.Mossel.Ensemble.Complete

/-!
# Finite complete orthonormal bases by Gram-Schmidt

This file constructs the complete one-coordinate orthonormal ensembles used by
the Mossel finite-product formalization from a full-support finite probability
mass.

The construction is the usual finite Gram-Schmidt argument.  Embed functions on
`Ω` into ordinary Euclidean space by multiplying by `sqrt (P.weight ω)`.  The
constant function corresponds to the square-root density vector, which has
Euclidean norm one.  Running Gram-Schmidt from that vector and then dividing
coordinates by `sqrt (P.weight ω)` produces a complete weighted `L²(P)` basis
whose zero coordinate is the constant function.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteBasis

variable {Ω : Type*} [Fintype Ω]

/-- Ordinary Euclidean space indexed by the finite atom set. -/
abbrev EuclideanFunctions (Ω : Type*) [Fintype Ω] := EuclideanSpace ℝ Ω

/-- The square-root density vector associated to a finite probability mass. -/
def sqrtWeight (P : FiniteProbabilityMass Ω) : EuclideanFunctions Ω :=
  WithLp.toLp 2 fun ω : Ω => Real.sqrt (P.weight ω)

/-- Multiplication by `sqrtWeight` embeds weighted functions into ordinary Euclidean space. -/
def weightedVector (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) : EuclideanFunctions Ω :=
  WithLp.toLp 2 fun ω : Ω => Real.sqrt (P.weight ω) * f ω

/-- A finite probability mass cannot live on the empty type. -/
theorem finiteProbabilityMass_nonempty (P : FiniteProbabilityMass Ω) : Nonempty Ω := by
  by_contra hne
  have : IsEmpty Ω := not_nonempty_iff.mp hne
  have hsum : (∑ ω : Ω, P.weight ω) = 0 := by
    simp
  have hzero : (0 : ℝ) = 1 := by
    simpa [hsum] using P.total
  exact zero_ne_one hzero

/-- The square-root density vector has Euclidean norm one. -/
theorem sqrtWeight_norm_sq (P : FiniteProbabilityMass Ω) :
    ‖sqrtWeight P‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (∑ i, (sqrtWeight P).ofLp i ^ 2) = ∑ i, P.weight i := by
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      simp [sqrtWeight, Real.sq_sqrt (P.nonneg ω)]
    _ = 1 := P.total

/-- The square-root density vector is normalized. -/
theorem sqrtWeight_norm (P : FiniteProbabilityMass Ω) :
    ‖sqrtWeight P‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  simpa using sqrtWeight_norm_sq P

/-- The square-root density vector is nonzero. -/
theorem sqrtWeight_ne_zero (P : FiniteProbabilityMass Ω) :
    sqrtWeight P ≠ 0 := by
  intro h
  have hnorm := sqrtWeight_norm P
  simp [h] at hnorm

/--
The seed family for Gram-Schmidt.  Only the first vector matters: it is the
normalized square-root density vector.  The Gram-Schmidt extension theorem then
chooses arbitrary remaining orthonormal directions.
-/
def seedFamily (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    Fin (Fintype.card Ω) → EuclideanFunctions Ω :=
  fun i => if i = 0 then sqrtWeight P else 0

/-- Gram-Schmidt leaves the first seed vector equal to the square-root density vector. -/
theorem gramSchmidt_seed_zero (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    InnerProductSpace.gramSchmidt ℝ (seedFamily P) (0 : Fin (Fintype.card Ω)) =
      sqrtWeight P := by
  rw [InnerProductSpace.gramSchmidt_def]
  simp only [seedFamily, ↓reduceIte, sub_eq_self]
  apply Finset.sum_eq_zero
  intro i hi
  exact False.elim ((not_lt_of_ge (Fin.zero_le i)) (Finset.mem_Iio.mp hi))

/-- The normalized Gram-Schmidt first seed is still the square-root density vector. -/
theorem gramSchmidtNormed_seed_zero (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    InnerProductSpace.gramSchmidtNormed ℝ (seedFamily P) (0 : Fin (Fintype.card Ω)) =
      sqrtWeight P := by
  rw [InnerProductSpace.gramSchmidtNormed, gramSchmidt_seed_zero]
  rw [sqrtWeight_norm]
  simp

/-- The first normalized Gram-Schmidt seed is nonzero. -/
theorem seedFamily_gramSchmidtNormed_zero_ne (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    InnerProductSpace.gramSchmidtNormed ℝ (seedFamily P) (0 : Fin (Fintype.card Ω)) ≠ 0 := by
  rw [gramSchmidtNormed_seed_zero]
  exact sqrtWeight_ne_zero P

/--
An ordinary Euclidean orthonormal basis whose first vector is the square-root
density vector.  It is obtained by the finite-dimensional Gram-Schmidt extension
theorem.
-/
def euclideanBasis (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    OrthonormalBasis (Fin (Fintype.card Ω)) ℝ (EuclideanFunctions Ω) :=
  InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ)
    (E := EuclideanFunctions Ω)
    (ι := Fin (Fintype.card Ω))
    (by simp [EuclideanFunctions, finrank_euclideanSpace])
    (seedFamily P)

/-- The first vector of `euclideanBasis` is the square-root density vector. -/
theorem euclideanBasis_zero (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    euclideanBasis P (0 : Fin (Fintype.card Ω)) = sqrtWeight P := by
  rw [euclideanBasis]
  rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply
    (hi := seedFamily_gramSchmidtNormed_zero_ne P)]
  exact gramSchmidtNormed_seed_zero P

/-- Nonempty finite types have `card - 1 + 1 = card`. -/
theorem card_sub_one_add_one [Nonempty Ω] :
    (Fintype.card Ω - 1) + 1 = Fintype.card Ω :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)

/-- Reindex a `Fin (card Ω)` basis as `Fin ((card Ω - 1) + 1)`. -/
def ensembleIndexEquiv [Nonempty Ω] :
    Fin (Fintype.card Ω) ≃ Fin ((Fintype.card Ω - 1) + 1) :=
  finCongr (card_sub_one_add_one (Ω := Ω)).symm

/-- The Euclidean Gram-Schmidt basis with the index shape expected by Mossel ensembles. -/
def euclideanEnsembleBasis (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω) :=
  (euclideanBasis P).reindex (ensembleIndexEquiv (Ω := Ω))

/-- The reindexed Euclidean ensemble still has square-root density as its first vector. -/
theorem euclideanEnsembleBasis_zero (P : FiniteProbabilityMass Ω) [Nonempty Ω] :
    euclideanEnsembleBasis P 0 = sqrtWeight P := by
  rw [euclideanEnsembleBasis, OrthonormalBasis.reindex_apply]
  simp [ensembleIndexEquiv, euclideanBasis_zero]

/--
Transform an ordinary Euclidean basis into a weighted `L²(P)` basis by dividing
each coordinate by the square-root density.
-/
def basisFunction (P : FiniteProbabilityMass Ω) [Nonempty Ω]
    (B : OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω))
    (a : Fin ((Fintype.card Ω - 1) + 1)) (ω : Ω) : ℝ :=
  B a ω / Real.sqrt (P.weight ω)

/-- Under full support, the square root of each atom weight is nonzero. -/
theorem sqrtWeight_pos_ne_zero (P : FiniteProbabilityMass Ω)
    (hpos : ∀ ω : Ω, 0 < P.weight ω) (ω : Ω) :
    Real.sqrt (P.weight ω) ≠ 0 := by
  intro h
  have hw0 := (Real.sqrt_eq_zero (hpos ω).le).1 h
  exact (ne_of_gt (hpos ω)) hw0

/-- The first weighted basis function is the constant function. -/
theorem basisFunction_zero (P : FiniteProbabilityMass Ω) [Nonempty Ω]
    (hpos : ∀ ω : Ω, 0 < P.weight ω)
    (B : OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω))
    (hB0 : B 0 = sqrtWeight P) :
    basisFunction P B 0 = fun _ : Ω => 1 := by
  funext ω
  simp [basisFunction, hB0, sqrtWeight, sqrtWeight_pos_ne_zero P hpos ω]

/-- Pointwise cancellation behind weighted orthonormality. -/
theorem weight_mul_basisFunction_mul_eq (P : FiniteProbabilityMass Ω) [Nonempty Ω]
    (hpos : ∀ ω : Ω, 0 < P.weight ω)
    (B : OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω))
    (a b : Fin ((Fintype.card Ω - 1) + 1)) (ω : Ω) :
    P.weight ω * (basisFunction P B a ω * basisFunction P B b ω) =
      B a ω * B b ω := by
  simp only [basisFunction]
  have hs : Real.sqrt (P.weight ω) ≠ 0 := sqrtWeight_pos_ne_zero P hpos ω
  field_simp [hs]
  rw [Real.sq_sqrt (hpos ω).le]
  ring

/-- The weighted coordinate functions obtained from a Euclidean orthonormal basis are
orthonormal. -/
theorem basisFunction_orthonormal (P : FiniteProbabilityMass Ω) [Nonempty Ω]
    (hpos : ∀ ω : Ω, 0 < P.weight ω)
    (B : OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω))
    (a b : Fin ((Fintype.card Ω - 1) + 1)) :
    P.avg (fun ω : Ω => basisFunction P B a ω * basisFunction P B b ω) =
      if a = b then 1 else 0 := by
  unfold FiniteProbabilityMass.avg
  calc
    (∑ ω, P.weight ω * (basisFunction P B a ω * basisFunction P B b ω))
        = ∑ ω, B a ω * B b ω := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          exact weight_mul_basisFunction_mul_eq P hpos B a b ω
    _ = ∑ ω, B b ω * B a ω := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          ring
    _ = if a = b then 1 else 0 := by
          have h := (orthonormal_iff_ite.mp B.orthonormal a b)
          rw [PiLp.inner_apply] at h
          simp [inner] at h
          exact h

/-- Pointwise cancellation identifying weighted coefficients with Euclidean coordinates. -/
theorem weight_mul_f_mul_basisFunction_eq_weightedVector_mul
    (P : FiniteProbabilityMass Ω) [Nonempty Ω]
    (hpos : ∀ ω : Ω, 0 < P.weight ω)
    (B : OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω))
    (f : Ω → ℝ) (a : Fin ((Fintype.card Ω - 1) + 1)) (ω : Ω) :
    P.weight ω * (f ω * basisFunction P B a ω) =
      weightedVector P f ω * B a ω := by
  simp only [basisFunction, weightedVector]
  have hs : Real.sqrt (P.weight ω) ≠ 0 := sqrtWeight_pos_ne_zero P hpos ω
  field_simp [hs]
  rw [Real.sq_sqrt (hpos ω).le]
  ring

/-- Weighted Fourier coefficients are ordinary Euclidean coordinates after the square-root map. -/
theorem coeff_eq_repr (P : FiniteProbabilityMass Ω) [Nonempty Ω]
    (hpos : ∀ ω : Ω, 0 < P.weight ω)
    (B : OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω))
    (f : Ω → ℝ) (a : Fin ((Fintype.card Ω - 1) + 1)) :
    P.avg (fun ω : Ω => f ω * basisFunction P B a ω) =
      B.repr (weightedVector P f) a := by
  rw [OrthonormalBasis.repr_apply_apply]
  unfold FiniteProbabilityMass.avg
  rw [PiLp.inner_apply]
  simp [inner]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  exact weight_mul_f_mul_basisFunction_eq_weightedVector_mul P hpos B f a ω

/-- A weighted basis obtained from a Euclidean orthonormal basis reconstructs every function. -/
theorem basisFunction_complete (P : FiniteProbabilityMass Ω) [Nonempty Ω]
    (hpos : ∀ ω : Ω, 0 < P.weight ω)
    (B : OrthonormalBasis (Fin ((Fintype.card Ω - 1) + 1)) ℝ (EuclideanFunctions Ω))
    (f : Ω → ℝ) :
    (fun x : Ω =>
      ∑ a : Fin ((Fintype.card Ω - 1) + 1),
        P.avg (fun ω : Ω => f ω * basisFunction P B a ω) * basisFunction P B a x) = f := by
  funext x
  have hsumVec := congrArg (fun v : EuclideanFunctions Ω => v x)
    (B.sum_repr (weightedVector P f))
  have hsum :
      (∑ a : Fin ((Fintype.card Ω - 1) + 1), B.repr (weightedVector P f) a * B a x) =
        weightedVector P f x := by
    simpa using hsumVec
  calc
    (∑ a : Fin ((Fintype.card Ω - 1) + 1),
        P.avg (fun ω : Ω => f ω * basisFunction P B a ω) * basisFunction P B a x)
        = ∑ a : Fin ((Fintype.card Ω - 1) + 1),
            B.repr (weightedVector P f) a * (B a x / Real.sqrt (P.weight x)) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [coeff_eq_repr P hpos B f a, basisFunction]
    _ = (∑ a : Fin ((Fintype.card Ω - 1) + 1),
            B.repr (weightedVector P f) a * B a x) / Real.sqrt (P.weight x) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro a _ha
          ring
    _ = weightedVector P f x / Real.sqrt (P.weight x) := by
          rw [hsum]
    _ = f x := by
          simp [weightedVector, sqrtWeight_pos_ne_zero P hpos x]

/-- The full-support Gram-Schmidt construction as a finite orthonormal ensemble. -/
def finiteOrthonormalEnsemble (P : FiniteProbabilityMass Ω)
    (hpos : ∀ ω : Ω, 0 < P.weight ω) :
    FiniteOrthonormalEnsemble P (Fintype.card Ω - 1) := by
  classical
  haveI : Nonempty Ω := finiteProbabilityMass_nonempty P
  exact
    { basis := basisFunction P (euclideanEnsembleBasis P)
      basis_zero := basisFunction_zero P hpos (euclideanEnsembleBasis P)
        (euclideanEnsembleBasis_zero P)
      orthonormal := basisFunction_orthonormal P hpos (euclideanEnsembleBasis P) }

/--
The complete orthonormal ensemble of a full-support finite probability mass `P` on `Ω`
produced by Gram–Schmidt: `Fintype.card Ω` basis functions, the zeroth being the constant
function `1`.
-/
def completeFiniteOrthonormalEnsemble (P : FiniteProbabilityMass Ω)
    (hpos : ∀ ω : Ω, 0 < P.weight ω) :
    CompleteFiniteOrthonormalEnsemble P (Fintype.card Ω - 1) := by
  classical
  haveI : Nonempty Ω := finiteProbabilityMass_nonempty P
  exact
    { ensemble := finiteOrthonormalEnsemble P hpos
      complete := by
        intro f
        change
          (fun x : Ω =>
            ∑ a : Fin (Fintype.card Ω - 1 + 1),
              (P.avg fun ω : Ω =>
                f ω * basisFunction P (euclideanEnsembleBasis P) a ω) *
                basisFunction P (euclideanEnsembleBasis P) a x)
            =
          f
        exact basisFunction_complete P hpos (euclideanEnsembleBasis P) f }

/-- The Gram–Schmidt complete orthonormal ensemble of a full-support mass, paired with its index
bound `m = Fintype.card Ω - 1`. -/
def exists_completeFiniteOrthonormalEnsemble (P : FiniteProbabilityMass Ω)
    (hpos : ∀ ω : Ω, 0 < P.weight ω) :
    Σ m : ℕ, CompleteFiniteOrthonormalEnsemble P m :=
  ⟨Fintype.card Ω - 1, completeFiniteOrthonormalEnsemble P hpos⟩

end FiniteBasis

end

end Invariance.Mossel
