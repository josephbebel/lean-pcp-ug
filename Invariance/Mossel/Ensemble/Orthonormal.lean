import Probability.FiniteMass.Basic

/-!
# Finite one-coordinate orthonormal ensembles

This file defines the one-coordinate orthonormal ensembles of Mossel, "Gaussian bounds for noise
correlation of functions" (section 3.2), on finite probability spaces: a finite family
`basis a` with `basis 0 = 1` and `E[basis a basis b] = 1_{a=b}`. It relates coefficient models
to norms on the probability space; the main result is the finite Parseval identity
`secondMoment_linearEval` for linear coefficient expansions.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω ι : Type*} [Fintype Ω]

/-- Weighted expectation commutes with a finite sum. -/
theorem avg_finset_sum_indexed
    (P : FiniteProbabilityMass Ω) [Fintype ι] (s : Finset ι)
    (F : ι → Ω → ℝ) :
    P.avg (fun ω : Ω => s.sum (fun i => F i ω))
      = s.sum (fun i => P.avg (F i)) := by
  classical
  unfold FiniteProbabilityMass.avg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  rw [Finset.mul_sum]

/-- Weighted expectation is homogeneous. -/
theorem avg_const_mul_left
    (P : FiniteProbabilityMass Ω) (c : ℝ) (F : Ω → ℝ) :
    P.avg (fun ω : Ω => c * F ω) = c * P.avg F := by
  unfold FiniteProbabilityMass.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  ring

end FiniteProbabilityMass

/--
A finite one-coordinate orthonormal ensemble: functions `basis 0, ..., basis m` on `Ω` with
`basis 0 = 1` that are orthonormal in `L^2(P)`. This is the orthonormal-basis assumption of
Mossel's paper for one coordinate.
-/
structure FiniteOrthonormalEnsemble
    {Ω : Type*} [Fintype Ω] (P : FiniteProbabilityMass Ω) (m : ℕ) where
  basis : Fin (m + 1) → Ω → ℝ
  basis_zero : basis 0 = fun _ : Ω => 1
  orthonormal :
    ∀ a b : Fin (m + 1),
      P.avg (fun ω : Ω => basis a ω * basis b ω)
        = if a = b then 1 else 0

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω} (E : FiniteOrthonormalEnsemble P m)

/-- Linear coefficient expansion in a one-coordinate finite orthonormal ensemble. -/
def linearEval (c : Fin (m + 1) → ℝ) (ω : Ω) : ℝ :=
  ∑ a : Fin (m + 1), c a * E.basis a ω

theorem avg_basis (a : Fin (m + 1)) :
    P.avg (E.basis a) = if a = 0 then 1 else 0 := by
  have h := E.orthonormal a 0
  have hbasis0 := congrFun E.basis_zero
  calc
    P.avg (E.basis a)
        = P.avg (fun ω : Ω => E.basis a ω * E.basis 0 ω) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext ω
          rw [hbasis0 ω]
          ring
    _ = if a = 0 then 1 else 0 := h

/-- Mean of a linear expansion is its constant coefficient. -/
theorem avg_linearEval (c : Fin (m + 1) → ℝ) :
    P.avg (E.linearEval c) = c 0 := by
  classical
  calc
    P.avg (E.linearEval c)
        = ∑ a : Fin (m + 1), P.avg (fun ω : Ω => c a * E.basis a ω) := by
          unfold linearEval
          exact FiniteProbabilityMass.avg_finset_sum_indexed P Finset.univ
            (fun a : Fin (m + 1) => fun ω : Ω => c a * E.basis a ω)
    _ = ∑ a : Fin (m + 1), c a * (if a = 0 then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [FiniteProbabilityMass.avg_const_mul_left, E.avg_basis a]
    _ = c 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro a _ha hane
            simp [hane]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ 0))

theorem linearEval_mul_linearEval
    (c d : Fin (m + 1) → ℝ) (ω : Ω) :
    E.linearEval c ω * E.linearEval d ω =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (c a * d b) * (E.basis a ω * E.basis b ω) := by
  unfold linearEval
  calc
    (∑ a : Fin (m + 1), c a * E.basis a ω) *
        (∑ b : Fin (m + 1), d b * E.basis b ω)
        =
      ∑ a : Fin (m + 1),
        (c a * E.basis a ω) *
          (∑ b : Fin (m + 1), d b * E.basis b ω) := by
        rw [Finset.sum_mul]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (c a * E.basis a ω) * (d b * E.basis b ω) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.mul_sum]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (c a * d b) * (E.basis a ω * E.basis b ω) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring

/-- Inner product of two linear expansions is the dot product of coefficients. -/
theorem avg_linearEval_mul_linearEval (c d : Fin (m + 1) → ℝ) :
    P.avg (fun ω : Ω => E.linearEval c ω * E.linearEval d ω)
      = ∑ a : Fin (m + 1), c a * d a := by
  classical
  calc
    P.avg (fun ω : Ω => E.linearEval c ω * E.linearEval d ω)
        =
      P.avg
        (fun ω : Ω =>
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            (c a * d b) * (E.basis a ω * E.basis b ω)) := by
        refine congrArg (FiniteProbabilityMass.avg P) ?_
        funext ω
        exact E.linearEval_mul_linearEval c d ω
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        P.avg (fun ω : Ω =>
          (c a * d b) * (E.basis a ω * E.basis b ω)) := by
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (c a * d b) * (if a = b then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left, E.orthonormal a b]
    _ = ∑ a : Fin (m + 1), c a * d a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _hb hba
          simp [Ne.symm hba]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))

/-- Parseval identity for one-coordinate linear expansions. -/
theorem secondMoment_linearEval (c : Fin (m + 1) → ℝ) :
    P.secondMoment (E.linearEval c)
      = ∑ a : Fin (m + 1), c a ^ (2 : ℕ) := by
  calc
    P.secondMoment (E.linearEval c)
        =
      P.avg (fun ω : Ω => E.linearEval c ω * E.linearEval c ω) := by
        unfold FiniteProbabilityMass.secondMoment
        refine congrArg (FiniteProbabilityMass.avg P) ?_
        funext ω
        ring
    _ = ∑ a : Fin (m + 1), c a * c a :=
        E.avg_linearEval_mul_linearEval c c
    _ = ∑ a : Fin (m + 1), c a ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring

end FiniteOrthonormalEnsemble

end

end Invariance.Mossel
