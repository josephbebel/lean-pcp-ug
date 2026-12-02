import Invariance.FKMW.Cutoff.Mass.LowerBound
import Invariance.FKMW.CubeGaussian.Main
open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

section

noncomputable section

/-!
# The linear sum as a multilinear polynomial

The linear functional `x ↦ (∑ i, x i) / √n` as a multilinear polynomial, and its `polySplitB`.

This is a separate file so that the two-variable invariance step can use it without importing the
cutoff-mass development (`Invariance.FKMW.Cutoff.Mass.CubeLowerBound`).
-/

namespace CutoffMassCube
open Boolean

/-! ### The linear functional as a multilinear polynomial -/

/-- The standardized linear sum `x ↦ (∑ i, x i) / √n` as a multilinear polynomial. -/
noncomputable def linearSumPoly (n : ℕ) : MultilinearPoly n :=
  (Finset.univ.sum fun i : Fin n => (1 / Real.sqrt (n : ℝ)) • MultilinearPoly.coord n i)

lemma eval_zero (n : ℕ) (x : Fin n → ℝ) : (0 : MultilinearPoly n).eval x = 0 := by
  classical
  unfold MultilinearPoly.eval
  simp

lemma eval_sum_finset {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MultilinearPoly n) (x : Fin n → ℝ) :
    (s.sum f).eval x = s.sum fun i => (f i).eval x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [eval_zero]
  · intro a s ha hs
    simp [ha, hs, eval_add]

lemma coord_eval (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    (MultilinearPoly.coord n i).eval x = x i := by
  classical
  -- Only the monomial `{i}` contributes.
  unfold MultilinearPoly.eval MultilinearPoly.coord
  -- `∑ S, ...` is a `Fintype` sum over all finsets.
  have hsum :
      (∑ S : Finset (Fin n), (if S = {i} then (1 : ℝ) else 0) * ∏ j ∈ S, x j) =
        (if ({i} : Finset (Fin n)) = {i} then (1 : ℝ) else 0) * ∏ j ∈ ({i} : Finset (Fin n)), x j := by
    classical
    refine (Fintype.sum_eq_single ({i} : Finset (Fin n)) ?_).trans ?_
    · intro S hS
      simp [hS]
    · simp
  -- Evaluate the surviving term.
  simp

@[simp] lemma linearSumPoly_coeff_singleton (n : ℕ) (i : Fin n) :
    (linearSumPoly n).coeff ({i} : Finset (Fin n)) = 1 / Real.sqrt (n : ℝ) := by
  classical
  simp [linearSumPoly, MultilinearPoly.coord, Finset.mem_univ]

lemma linearSumPoly_coeff_eq_zero_of_ne_singleton (n : ℕ) (S : Finset (Fin n))
    (hS : ¬ ∃ i : Fin n, S = {i}) :
    (linearSumPoly n).coeff S = 0 := by
  classical
  -- Every term `coord n i` contributes only to `S = {i}`.
  have hSi : ∀ i : Fin n, S ≠ ({i} : Finset (Fin n)) := by
    intro i hEq
    exact hS ⟨i, hEq⟩
  simp [linearSumPoly, MultilinearPoly.coord, hSi]

lemma linearSumPoly_eval (n : ℕ) (x : Fin n → ℝ) :
    (linearSumPoly n).eval x =
      (1 / Real.sqrt (n : ℝ)) * (Finset.univ.sum fun i : Fin n => x i) := by
  classical
  -- Push evaluation through the `Finset.univ` sum defining `linearSumPoly`.
  have heval_sum :
      (linearSumPoly n).eval x =
        (Finset.univ.sum fun i : Fin n => ((1 / Real.sqrt (n : ℝ)) • MultilinearPoly.coord n i).eval x) := by
    -- Unfold the `Finset.univ.sum` defining `linearSumPoly` and apply `eval_sum_finset`.
    simpa [linearSumPoly] using
      (eval_sum_finset (n := n) (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => (1 / Real.sqrt (n : ℝ)) • MultilinearPoly.coord n i) (x := x))
  -- Now simplify each term and factor out the scalar.
  rw [heval_sum]
  have :
      (Finset.univ.sum fun i : Fin n => (1 / Real.sqrt (n : ℝ)) * x i) =
        (1 / Real.sqrt (n : ℝ)) * (Finset.univ.sum fun i : Fin n => x i) := by
    -- `Finset.mul_sum` is the factoring lemma in the direction we need.
    simp [Finset.mul_sum]
  simpa [eval_smul, coord_eval, mul_assoc, mul_left_comm, mul_comm, this]

/-! ### `polySplitB` for the linear functional is constant -/

lemma polySplitB_linearSumPoly (n : ℕ) (k : Fin n) (x : Fin n → ℝ) :
    Lindeberg.polySplitB (linearSumPoly n) k x = 1 / Real.sqrt (n : ℝ) := by
  classical
  -- Only the monomial `{k}` contributes.
  unfold Lindeberg.polySplitB
  -- The summand vanishes for all `S ≠ {k}`.
  have hzero :
      ∀ S : Finset (Fin n), S ≠ ({k} : Finset (Fin n)) →
        (if k ∈ S then (linearSumPoly n).coeff S else 0) * ∏ i ∈ S.erase k, x i = 0 := by
    intro S hSk
    by_cases hkS : k ∈ S
    · have hnsing : ¬ ∃ i : Fin n, S = {i} := by
        intro h
        rcases h with ⟨i, rfl⟩
        have : i = k := (by simpa [Finset.mem_singleton] using hkS : k = i).symm
        subst this
        exact hSk rfl
      have hcoeff0 : (linearSumPoly n).coeff S = 0 :=
        linearSumPoly_coeff_eq_zero_of_ne_singleton (n := n) (S := S) hnsing
      simp [hkS, hcoeff0]
    · simp [hkS]
  -- Reduce the `Fintype` sum to the single surviving term `S = {k}`.
  have hsum :
      (∑ S : Finset (Fin n),
          (if k ∈ S then (linearSumPoly n).coeff S else 0) * ∏ i ∈ S.erase k, x i) =
        (if k ∈ ({k} : Finset (Fin n)) then (linearSumPoly n).coeff ({k} : Finset (Fin n)) else 0) *
          ∏ i ∈ ({k} : Finset (Fin n)).erase k, x i := by
    classical
    refine (Fintype.sum_eq_single ({k} : Finset (Fin n)) ?_).trans ?_
    · intro S hS
      exact hzero S hS
    · simp
  -- Evaluate the surviving term.
  rw [hsum]
  simp [linearSumPoly_coeff_singleton]

end CutoffMassCube

end

end

end Invariance.FKMW
