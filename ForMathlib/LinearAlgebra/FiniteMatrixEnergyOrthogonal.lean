import ForMathlib.LinearAlgebra.FiniteMatrixEnergy

/-!
# Energy preservation for matrices with orthonormal columns

Parseval for a finite real matrix `M` with orthonormal columns: `‖M v‖² = ‖v‖²`
(`finiteMatrixApply_energy_eq_of_column_orthonormal`). Consequently, if `v` vanishes outside `s`,
the energy of `M v` on any output set `t` is at most the energy of `v` on `s`. Unlike the
Frobenius bound of `finiteMatrixApply_energy_le_matrixEnergy_mul`, this bound does not grow with
the number of rows of `M`.
-/

namespace ForMathlib

open scoped BigOperators

noncomputable section

/--
A finite matrix with orthonormal columns preserves squared vector energy.
-/
theorem finiteMatrixApply_energy_eq_of_column_orthonormal
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : A → B → ℝ)
    (hcol :
      ∀ b c : B,
        (∑ a : A, M a b * M a c) = if b = c then 1 else 0)
    (v : B → ℝ) :
    finiteVectorEnergy (finiteMatrixApply M v) = finiteVectorEnergy v := by
  classical
  unfold finiteVectorEnergy finiteMatrixApply
  calc
    (∑ a : A, (∑ b : B, M a b * v b) ^ (2 : ℕ))
        =
      ∑ a : A,
        (∑ b : B, M a b * v b) *
          (∑ c : B, M a c * v c) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring
    _ =
      ∑ a : A, ∑ b : B, ∑ c : B,
        (M a b * v b) * (M a c * v c) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul_sum]
    _ =
      ∑ b : B, ∑ c : B,
        v b * v c * (∑ a : A, M a b * M a c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro c _hc
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring
    _ =
      ∑ b : B, ∑ c : B,
        v b * v c * (if b = c then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        refine Finset.sum_congr rfl ?_
        intro c _hc
        rw [hcol b c]
    _ =
      ∑ b : B, v b ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Finset.sum_eq_single b]
        · simp [pow_two]
        · intro c _hc hcb
          have hbc : b ≠ c := fun h => hcb h.symm
          simp [hbc]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ b))

/--
For a finite matrix `M` with orthonormal columns and `v` vanishing outside `s`, the energy of
`M v` on the output set `t` is at most the energy of `v` on `s`.
-/
theorem finiteMatrixApply_energyOn_le_energyOn_of_column_orthonormal
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : A → B → ℝ)
    (hcol :
      ∀ b c : B,
        (∑ a : A, M a b * M a c) = if b = c then 1 else 0)
    (v : B → ℝ) (t : Finset A) (s : Finset B)
    (hzero : ∀ b : B, b ∉ s → v b = 0) :
    finiteVectorEnergyOn t (finiteMatrixApply M v)
      ≤ finiteVectorEnergyOn s v := by
  calc
    finiteVectorEnergyOn t (finiteMatrixApply M v)
        ≤ finiteVectorEnergy (finiteMatrixApply M v) :=
        finiteVectorEnergyOn_le_finiteVectorEnergy t (finiteMatrixApply M v)
    _ = finiteVectorEnergy v :=
        finiteMatrixApply_energy_eq_of_column_orthonormal M hcol v
    _ = finiteVectorEnergyOn s v :=
        finiteVectorEnergy_eq_energyOn_of_eq_zero_off s v hzero

end

end ForMathlib
