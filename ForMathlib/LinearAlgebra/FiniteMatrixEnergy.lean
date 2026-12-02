import Mathlib.Tactic

/-!
# Energy bounds for finite matrices

For a real matrix `M : A → B → ℝ` on finite index types and `w = M v`, Cauchy–Schwarz gives
`∑_a w_a² ≤ (∑_{a,b} M a b²) · ∑_b v_b²`: the squared `ℓ²` energy of `w` is at most the squared
Frobenius energy of `M` times that of `v`. The restricted-support forms apply when `v` vanishes
outside a finite set `s` (for example, when only certain low-degree coefficients can be nonzero),
and when only the output coordinates in a finite set `t` are counted.
-/

namespace ForMathlib

open scoped BigOperators

noncomputable section

/-- Squared `ℓ²` energy of a vector on a finite type. -/
def finiteVectorEnergy {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, v i ^ (2 : ℕ)

/-- Squared Frobenius energy of a finite matrix. -/
def finiteMatrixEnergy {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) : ℝ :=
  ∑ a : A, finiteVectorEnergy (M a)

/-- The matrix–vector product `(M v)_a = ∑_b M a b * v b`. -/
def finiteMatrixApply {A B : Type*} [Fintype B]
    (M : A → B → ℝ) (v : B → ℝ) (a : A) : ℝ :=
  ∑ b : B, M a b * v b

theorem finiteVectorEnergy_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ finiteVectorEnergy v := by
  classical
  unfold finiteVectorEnergy
  exact Finset.sum_nonneg fun i _hi => sq_nonneg (v i)

theorem finiteMatrixEnergy_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) :
    0 ≤ finiteMatrixEnergy M := by
  classical
  unfold finiteMatrixEnergy
  exact Finset.sum_nonneg fun a _ha => finiteVectorEnergy_nonneg (M a)

/--
Cauchy–Schwarz for a finite matrix: if `w_a = ∑_b M a b * v b`, then
`∑_a w_a^2 ≤ (∑_{a,b} M a b^2) * ∑_b v b^2`.
-/
theorem finiteMatrixApply_energy_le_matrixEnergy_mul
    {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (v : B → ℝ) :
    finiteVectorEnergy (finiteMatrixApply M v)
      ≤ finiteMatrixEnergy M * finiteVectorEnergy v := by
  classical
  have hrow :
      ∀ a : A,
        (finiteMatrixApply M v a) ^ (2 : ℕ)
          ≤ finiteVectorEnergy (M a) * finiteVectorEnergy v := by
    intro a
    unfold finiteMatrixApply finiteVectorEnergy
    simpa [pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq
        (s := (Finset.univ : Finset B))
        (f := fun b : B => M a b)
        (g := v))
  calc
    finiteVectorEnergy (finiteMatrixApply M v)
        ≤ ∑ a : A, finiteVectorEnergy (M a) * finiteVectorEnergy v := by
          unfold finiteVectorEnergy
          exact Finset.sum_le_sum fun a _ha => hrow a
    _ = finiteMatrixEnergy M * finiteVectorEnergy v := by
          unfold finiteMatrixEnergy
          rw [Finset.sum_mul]

/-- The squared `ℓ²` energy `∑_{i ∈ s} v i ^ 2` of `v` restricted to the finite set `s`. -/
def finiteVectorEnergyOn {ι : Type*} [Fintype ι]
    (s : Finset ι) (v : ι → ℝ) : ℝ :=
  ∑ i ∈ s, v i ^ (2 : ℕ)

theorem finiteVectorEnergyOn_nonneg {ι : Type*} [Fintype ι]
    (s : Finset ι) (v : ι → ℝ) :
    0 ≤ finiteVectorEnergyOn s v := by
  classical
  unfold finiteVectorEnergyOn
  exact Finset.sum_nonneg fun i _hi => sq_nonneg (v i)

theorem finiteVectorEnergyOn_le_finiteVectorEnergy
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    finiteVectorEnergyOn s v ≤ finiteVectorEnergy v := by
  classical
  unfold finiteVectorEnergyOn finiteVectorEnergy
  calc
    (∑ i ∈ s, v i ^ (2 : ℕ))
        =
      ∑ i : ι, if i ∈ s then v i ^ (2 : ℕ) else 0 := by
        simp
    _ ≤ ∑ i : ι, v i ^ (2 : ℕ) := by
        exact Finset.sum_le_sum fun i _hi => by
          by_cases his : i ∈ s
          · simp [his]
          · simp [his, sq_nonneg (v i)]

theorem finiteVectorEnergy_eq_energyOn_of_eq_zero_off
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ)
    (hzero : ∀ i : ι, i ∉ s → v i = 0) :
    finiteVectorEnergy v = finiteVectorEnergyOn s v := by
  classical
  unfold finiteVectorEnergy finiteVectorEnergyOn
  calc
    (∑ i : ι, v i ^ (2 : ℕ))
        =
      ∑ i : ι, if i ∈ s then v i ^ (2 : ℕ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        by_cases hi : i ∈ s
        · simp [hi]
        · simp [hi, hzero i hi]
    _ = ∑ i ∈ s, v i ^ (2 : ℕ) := by
        simp

/--
Cauchy–Schwarz for a finite matrix, restricted input: when `v` is zero outside `s`, the energy of
`M v` is at most the Frobenius energy of `M` times the energy of `v` on `s`.
-/
theorem finiteMatrixApply_energy_le_matrixEnergy_mul_energyOn
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : A → B → ℝ) (v : B → ℝ) (s : Finset B)
    (hzero : ∀ b : B, b ∉ s → v b = 0) :
    finiteVectorEnergy (finiteMatrixApply M v)
      ≤ finiteMatrixEnergy M * finiteVectorEnergyOn s v := by
  rw [← finiteVectorEnergy_eq_energyOn_of_eq_zero_off s v hzero]
  exact finiteMatrixApply_energy_le_matrixEnergy_mul M v

/--
Cauchy–Schwarz for a finite matrix, restricted input and output: when `v` is zero outside `s`,
the energy of `M v` on the output set `t` is at most the Frobenius energy of `M` times the energy
of `v` on `s`.
-/
theorem finiteMatrixApply_energyOn_le_matrixEnergy_mul_energyOn
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : A → B → ℝ) (v : B → ℝ) (t : Finset A) (s : Finset B)
    (hzero : ∀ b : B, b ∉ s → v b = 0) :
    finiteVectorEnergyOn t (finiteMatrixApply M v)
      ≤ finiteMatrixEnergy M * finiteVectorEnergyOn s v :=
  (finiteVectorEnergyOn_le_finiteVectorEnergy t
    (finiteMatrixApply M v)).trans
    (finiteMatrixApply_energy_le_matrixEnergy_mul_energyOn M v s hzero)

/--
If the Frobenius energy of `M` is at most `C`, then the energy of `M v` is at most `C` times the
energy of `v`.
-/
theorem finiteMatrixApply_energy_le_constant_mul
    {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (v : B → ℝ) {C : ℝ}
    (hC : finiteMatrixEnergy M ≤ C) :
    finiteVectorEnergy (finiteMatrixApply M v)
      ≤ C * finiteVectorEnergy v := by
  have hv : 0 ≤ finiteVectorEnergy v := finiteVectorEnergy_nonneg v
  exact (finiteMatrixApply_energy_le_matrixEnergy_mul M v).trans
    (mul_le_mul_of_nonneg_right hC hv)

end

end ForMathlib
