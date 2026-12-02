import Mathlib.Tactic

/-!
# Finite covariance tensorization

This file proves the Cauchy–Schwarz step of Proposition 5.3 of Mossel, *Gaussian bounds for
noise correlation of functions*: if each independent coordinate block has cross-covariance
operator norm at most `ρ`, then the direct sum of the blocks has the same operator-norm bound.
The covariances are represented by finite bilinear forms.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

/-- Finite squared Euclidean norm. -/
def l2Sq {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  ∑ i : ι, u i ^ (2 : ℕ)

theorem l2Sq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    0 ≤ l2Sq u := by
  unfold l2Sq
  exact Finset.sum_nonneg fun i _hi => sq_nonneg (u i)

/-- Bilinear covariance form for one finite block. -/
def blockBilinear {A B : Type*} [Fintype A] [Fintype B]
    (C : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) : ℝ :=
  ∑ a : A, ∑ b : B, u a * v b * C a b

/-- Direct-sum bilinear covariance form over independent blocks. -/
def tensorBlockBilinear {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (C : I → A → B → ℝ) (u : I → A → ℝ) (v : I → B → ℝ) : ℝ :=
  ∑ i : I, blockBilinear (C i) (u i) (v i)

theorem sum_sqrt_l2Sq_mul_sqrt_l2Sq_le
    {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (u : I → A → ℝ) (v : I → B → ℝ) :
    (∑ i : I, Real.sqrt (l2Sq (u i)) * Real.sqrt (l2Sq (v i)))
      ≤
    Real.sqrt (∑ i : I, l2Sq (u i)) *
      Real.sqrt (∑ i : I, l2Sq (v i)) := by
  have hcs :=
    Real.sum_mul_le_sqrt_mul_sqrt
      (s := (Finset.univ : Finset I))
      (fun i : I => Real.sqrt (l2Sq (u i)))
      (fun i : I => Real.sqrt (l2Sq (v i)))
  have hu :
      (∑ i : I, Real.sqrt (l2Sq (u i)) ^ (2 : ℕ))
        = ∑ i : I, l2Sq (u i) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    exact Real.sq_sqrt (l2Sq_nonneg (u i))
  have hv :
      (∑ i : I, Real.sqrt (l2Sq (v i)) ^ (2 : ℕ))
        = ∑ i : I, l2Sq (v i) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    exact Real.sq_sqrt (l2Sq_nonneg (v i))
  simpa [hu, hv] using hcs

/--
Tensorization of blockwise covariance/operator bounds.

The hypothesis is the block-level estimate in homogeneous form.  Summing the
blocks preserves the same constant by Cauchy-Schwarz.
-/
theorem abs_tensorBlockBilinear_le_of_block_bounds
    {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (C : I → A → B → ℝ) (u : I → A → ℝ) (v : I → B → ℝ)
    (hblock :
      ∀ i : I, ∀ uᵢ : A → ℝ, ∀ vᵢ : B → ℝ,
        |blockBilinear (C i) uᵢ vᵢ|
          ≤ ρ * (Real.sqrt (l2Sq uᵢ) * Real.sqrt (l2Sq vᵢ))) :
    |tensorBlockBilinear C u v|
      ≤ ρ *
        (Real.sqrt (∑ i : I, l2Sq (u i)) *
          Real.sqrt (∑ i : I, l2Sq (v i))) := by
  unfold tensorBlockBilinear
  calc
    |∑ i : I, blockBilinear (C i) (u i) (v i)|
        ≤ ∑ i : I, |blockBilinear (C i) (u i) (v i)| := by
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : I,
        ρ * (Real.sqrt (l2Sq (u i)) * Real.sqrt (l2Sq (v i))) := by
        exact Finset.sum_le_sum fun i _hi => hblock i (u i) (v i)
    _ =
      ρ * ∑ i : I, Real.sqrt (l2Sq (u i)) * Real.sqrt (l2Sq (v i)) := by
        rw [Finset.mul_sum]
    _ ≤
      ρ *
        (Real.sqrt (∑ i : I, l2Sq (u i)) *
          Real.sqrt (∑ i : I, l2Sq (v i))) := by
        exact mul_le_mul_of_nonneg_left
          (sum_sqrt_l2Sq_mul_sqrt_l2Sq_le u v) hρ

/--
The unit-vector form of the tensorization, as in Mossel's Proposition 5.3: if every block
bilinear form is bounded by `ρ ‖uᵢ‖ ‖vᵢ‖`, then the direct-sum form is at most `ρ` in absolute
value on vectors of norm at most `1`.
-/
theorem abs_tensorBlockBilinear_le_of_block_bounds_unit
    {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (C : I → A → B → ℝ) (u : I → A → ℝ) (v : I → B → ℝ)
    (hu : (∑ i : I, l2Sq (u i)) ≤ 1)
    (hv : (∑ i : I, l2Sq (v i)) ≤ 1)
    (hblock :
      ∀ i : I, ∀ uᵢ : A → ℝ, ∀ vᵢ : B → ℝ,
        |blockBilinear (C i) uᵢ vᵢ|
          ≤ ρ * (Real.sqrt (l2Sq uᵢ) * Real.sqrt (l2Sq vᵢ))) :
    |tensorBlockBilinear C u v| ≤ ρ := by
  have hbase :=
    abs_tensorBlockBilinear_le_of_block_bounds hρ C u v hblock
  have hsqrt_u :
      Real.sqrt (∑ i : I, l2Sq (u i)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hu
  have hsqrt_v :
      Real.sqrt (∑ i : I, l2Sq (v i)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hv
  have hprod :
      Real.sqrt (∑ i : I, l2Sq (u i)) *
          Real.sqrt (∑ i : I, l2Sq (v i))
        ≤ 1 := by
    have hu_nonneg :
        0 ≤ Real.sqrt (∑ i : I, l2Sq (u i)) := Real.sqrt_nonneg _
    have hv_nonneg :
        0 ≤ Real.sqrt (∑ i : I, l2Sq (v i)) := Real.sqrt_nonneg _
    nlinarith
  calc
    |tensorBlockBilinear C u v|
        ≤ ρ *
          (Real.sqrt (∑ i : I, l2Sq (u i)) *
            Real.sqrt (∑ i : I, l2Sq (v i))) := hbase
    _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hprod hρ
    _ = ρ := by ring

end

end Invariance.Mossel
