import Grassmann.BilinearForms.Cross.Distance
import Grassmann.BilinearForms.Phase.Derivatives
import Grassmann.BilinearForms.Phase.Polynomial
import Grassmann.BilinearForms.ProjectionFromTail
import Probability.Average.Fubini

/-!
# Affine restrictions of matrix functions

Restriction of a function on `M_{p,q}` to an affine family `T₀ + X Vᵀ`, `X ∈ M_{p,d}`, as in
Section 4 of "Dimension-Free Stability of Boolean Degree One on Binary Bilinear Forms Graphs".
The restriction of a function with zero high-rank Fourier tail again has zero tail, its row
ruling marginals are, up to a constant, the pullbacks `z ↦ a_u(uᵀT₀ + zVᵀ)` of the global
marginals (Lemma 4.1), and the top derivative phases of the restriction are pullbacks of the
global ones, independent of `T₀`. Averaging over the basepoint `T₀` recovers global averages
exactly, so a small global squared error or high-rank tail gives a basepoint whose restriction
is equally good (the averaging step of Lemma 4.2).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- A function of one row readout has no Fourier coefficient of matrix rank at least two. -/
theorem matrixFourierCoeff_rowReadout_eq_zero_of_two_le_rank {p q : ℕ}
    (u : Fin p → F2) (f : (Fin q → F2) → ℝ) (A : MatrixSpace p q)
    (hA : 2 ≤ A.rank) :
    matrixFourierCoeff (fun T => f (rowReadout u T)) A = 0 := by
  rw [show (fun T => f (rowReadout u T)) = fun T =>
      ∑ w : Fin q → F2,
        vectorFourierCoeff f w * matrixCharacter (outerProduct u w) T by
    funext T
    exact rowReadout_fourierExpansion u f T]
  rw [matrixFourierCoeff_sum]
  apply Finset.sum_eq_zero
  intro w hw
  rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  have hne : outerProduct u w ≠ A := by
    intro heq
    have hrank := rank_outerProduct_le_one u w
    rw [heq] at hrank
    omega
  rw [ite_eq_right hne]
  ring

/-- A constant plus finitely many row-readout functions has zero high-rank tail. -/
theorem highRankTail_eq_zero_of_avg_add_sum_rowReadout {p q : ℕ} (c : ℝ)
    (a : NonzeroVector p → (Fin q → F2) → ℝ) :
    highRankTail (fun T => c + ∑ u : NonzeroVector p, a u (rowReadout u.1 T)) = 0 := by
  unfold highRankTail
  apply Finset.sum_eq_zero
  intro A hA
  have hhigh : 2 ≤ A.rank := (Finset.mem_filter.mp hA).2
  rw [matrixFourierCoeff_add, matrixFourierCoeff_sum]
  have hconstant : matrixFourierCoeff (fun _ : MatrixSpace p q => c) A = 0 := by
    rw [show (fun _ : MatrixSpace p q => c) =
        fun T => c * matrixCharacter 0 T by
      funext T
      simp]
    rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
    have hne : (0 : MatrixSpace p q) ≠ A := by
      intro hzero
      rw [← hzero] at hhigh
      simp at hhigh
    rw [ite_eq_right hne]
    ring
  rw [hconstant]
  have hsum : (∑ u : NonzeroVector p,
      matrixFourierCoeff (fun T => a u (rowReadout u.1 T)) A) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact matrixFourierCoeff_rowReadout_eq_zero_of_two_le_rank u.1 (a u) A hhigh
  rw [hsum]
  norm_num

/-- The ruling marginal of a row-readout decomposition is its centered ruling function. -/
theorem rowRulingMarginal_avg_add_sum_rowReadout {p q : ℕ} (c : ℝ)
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (u : NonzeroVector p) (z : Fin q → F2) :
    rowRulingMarginal
      (fun T => c + ∑ u' : NonzeroVector p, a u' (rowReadout u'.1 T)) u z =
      a u z - Probability.avg (a u) := by
  let h : MatrixSpace p q → ℝ := fun T =>
    c + ∑ u' : NonzeroVector p, a u' (rowReadout u'.1 T)
  have htail : highRankTail h = 0 :=
    highRankTail_eq_zero_of_avg_add_sum_rowReadout c a
  have hrepr := rowRulingMarginal_eq_conditionalRowAverage_sub_avg_of_eq_projection h
    (fun T => eq_rankAtMostOneProjection_of_highRankTail_eq_zero h htail T) u z
  have hconditional : conditionalRowAverage u.1 h z =
      c + ∑ u' : NonzeroVector p,
        conditionalRowAverage u.1 (fun T => a u' (rowReadout u'.1 T)) z := by
    let T₀ : MatrixSpace p q := Classical.choose
      (rowReadoutLinear_surjective (q := q) u.2 z)
    have hT₀ : rowReadout u.1 T₀ = z :=
      Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
    let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
    have : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
    unfold conditionalRowAverage h
    rw [Probability.avg_add, Probability.avg_const, Probability.avg_sum_comm]
  have havg : Probability.avg h = c + ∑ u' : NonzeroVector p, Probability.avg (a u') := by
    unfold h
    rw [Probability.avg_add, Probability.avg_const, Probability.avg_sum_comm]
    apply congrArg (fun x : ℝ => c + x)
    apply Finset.sum_congr rfl
    intro u' hu'
    exact avg_comp_nonzeroRowReadout u' (a u')
  have hsum : (∑ u' : NonzeroVector p,
      (conditionalRowAverage u.1 (fun T => a u' (rowReadout u'.1 T)) z -
        Probability.avg (a u'))) = a u z - Probability.avg (a u) := by
    rw [Finset.sum_eq_single u]
    · rw [conditionalRowAverage_comp_rowReadout_same]
    · intro u' hu' hne
      have hval : u.1 ≠ u'.1 := by
        intro heq
        apply hne
        exact Subtype.ext heq.symm
      rw [conditionalRowAverage_comp_rowReadout_eq_avg_of_ne u u' hval]
      ring
    · intro huMissing
      exact False.elim (huMissing (Finset.mem_univ u))
  change rowRulingMarginal h u z = _
  rw [hrepr, hconditional, havg]
  rw [show (c + ∑ u' : NonzeroVector p,
      conditionalRowAverage u.1 (fun T => a u' (rowReadout u'.1 T)) z) -
      (c + ∑ u' : NonzeroVector p, Probability.avg (a u')) =
      ∑ u' : NonzeroVector p,
        (conditionalRowAverage u.1 (fun T => a u' (rowReadout u'.1 T)) z -
          Probability.avg (a u')) by
    rw [Finset.sum_sub_distrib]
    ring]
  exact hsum

/-- The product `z Vᵀ ∈ F₂^q` of a row vector `z ∈ F₂^d` with the transpose of
`V ∈ M_{q,d}`. -/
def rowMulTranspose {q d : ℕ} (V : MatrixSpace q d)
    (z : Fin d → F2) : Fin q → F2 :=
  fun j => ∑ k, z k * V j k

theorem rowMulTranspose_add {q d : ℕ} (V : MatrixSpace q d)
    (z t : Fin d → F2) :
    rowMulTranspose V (z + t) = rowMulTranspose V z + rowMulTranspose V t := by
  ext j
  simp [rowMulTranspose, add_mul, Finset.sum_add_distrib]

/-- `z ↦ z Vᵀ` (`rowMulTranspose V`) as an additive homomorphism. -/
def rowMulTransposeHom {q d : ℕ} (V : MatrixSpace q d) :
    (Fin d → F2) →+ (Fin q → F2) where
  toFun := rowMulTranspose V
  map_zero' := by
    ext j
    simp [rowMulTranspose]
  map_add' := rowMulTranspose_add V

/-- Row readout commutes with right multiplication by `Vᵀ`. -/
theorem rowReadout_mul_transpose {p q d : ℕ} (u : Fin p → F2)
    (X : MatrixSpace p d) (V : MatrixSpace q d) :
    rowReadout u (X * V.transpose) = rowMulTranspose V (rowReadout u X) := by
  ext j
  simp only [rowReadout_apply, Matrix.mul_apply, Matrix.transpose_apply, rowMulTranspose,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Row readout of an affine restriction is the translated restricted row readout. -/
theorem rowReadout_affineRestrictionPoint {p q d : ℕ} (u : Fin p → F2)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) (X : MatrixSpace p d) :
    rowReadout u (T₀ + X * V.transpose) =
      rowReadout u T₀ + rowMulTranspose V (rowReadout u X) := by
  rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
  rw [rowReadout_mul_transpose]

/-- Translation by a fixed matrix, as an equivalence of matrix spaces. -/
def matrixAddEquiv {p q : ℕ} (A : MatrixSpace p q) :
    MatrixSpace p q ≃ MatrixSpace p q where
  toFun T := T + A
  invFun T := T - A
  left_inv T := by simp
  right_inv T := by simp

/-- Uniform matrix averages are invariant under translation. -/
theorem avg_matrix_add {p q : ℕ} (A : MatrixSpace p q) (F : MatrixSpace p q → ℝ) :
    Probability.avg (fun T => F (T + A)) = Probability.avg F := by
  exact Probability.avg_equiv (matrixAddEquiv A) F

/-- Restrict a matrix function to the affine family `T₀ + X Vᵀ`. -/
def affineRestriction {p q d : ℕ} {α : Type*} (g : MatrixSpace p q → α)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) : MatrixSpace p d → α :=
  fun X => g (T₀ + X * V.transpose)

/-- The row-ruling marginal of `f` pulled back to an affine restriction: `z ↦ a_u(uᵀT₀ + zVᵀ)`,
where `a_u` is the global row ruling marginal. It differs by a constant from the ruling
marginal of the restricted projection
(`rowRulingMarginal_affineRestriction_rankAtMostOneProjection`). -/
def affineRestrictedRulingMarginal {p q d : ℕ} (f : MatrixSpace p q → ℝ)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) (u : NonzeroVector p)
    (z : Fin d → F2) : ℝ :=
  rowRulingMarginal f u (rowReadout u.1 T₀ + rowMulTranspose V z)

/-- The affine restriction of a low-rank projection is a sum of restricted row rulings. -/
theorem affineRestriction_rankAtMostOneProjection_eq_avg_add_sum {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (X : MatrixSpace p d) :
    affineRestriction (rankAtMostOneProjection f) T₀ V X =
      Probability.avg f + ∑ u : NonzeroVector p,
        affineRestrictedRulingMarginal f T₀ V u (rowReadout u.1 X) := by
  unfold affineRestriction
  rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  unfold affineRestrictedRulingMarginal
  rw [rowReadout_affineRestrictionPoint]

/-- Restricted ruling marginals are the centered affine pullbacks of the original marginals. -/
theorem rowRulingMarginal_affineRestriction_rankAtMostOneProjection {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (z : Fin d → F2) :
    rowRulingMarginal (affineRestriction (rankAtMostOneProjection f) T₀ V) u z =
      affineRestrictedRulingMarginal f T₀ V u z -
        Probability.avg (affineRestrictedRulingMarginal f T₀ V u) := by
  rw [show affineRestriction (rankAtMostOneProjection f) T₀ V = fun X =>
      Probability.avg f + ∑ u' : NonzeroVector p,
        affineRestrictedRulingMarginal f T₀ V u' (rowReadout u'.1 X) by
    funext X
    exact affineRestriction_rankAtMostOneProjection_eq_avg_add_sum f T₀ V X]
  exact rowRulingMarginal_avg_add_sum_rowReadout (Probability.avg f)
    (affineRestrictedRulingMarginal f T₀ V) u z

/-- Differentiation removes the centering constant from a restricted ruling marginal. -/
theorem additiveDerivative_rowRulingMarginal_affineRestriction {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (t z : Fin d → F2) :
    additiveDerivative t
        (rowRulingMarginal (affineRestriction (rankAtMostOneProjection f) T₀ V) u) z =
      additiveDerivative (rowMulTranspose V t) (rowRulingMarginal f u)
        (rowReadout u.1 T₀ + rowMulTranspose V z) := by
  unfold additiveDerivative
  rw [rowRulingMarginal_affineRestriction_rankAtMostOneProjection,
    rowRulingMarginal_affineRestriction_rankAtMostOneProjection]
  unfold affineRestrictedRulingMarginal
  rw [rowMulTranspose_add]
  rw [show rowReadout u.1 T₀ + (rowMulTranspose V z + rowMulTranspose V t) =
      rowReadout u.1 T₀ + rowMulTranspose V z + rowMulTranspose V t by abel]
  ring

/-- Derivative phases of restricted rulings are affine pullbacks of the global phases. -/
theorem derivativePhase_rowRulingMarginal_affineRestriction {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (t z : Fin d → F2) :
    derivativePhase
        (rowRulingMarginal (affineRestriction (rankAtMostOneProjection f) T₀ V) u) t z =
      derivativePhase (rowRulingMarginal f u) (rowMulTranspose V t)
        (rowReadout u.1 T₀ + rowMulTranspose V z) := by
  unfold derivativePhase
  rw [additiveDerivative_rowRulingMarginal_affineRestriction]

/-- The restricted derivative unit phase is a translated pullback of the global phase. -/
theorem derivativeUnitPhase_rowRulingMarginal_affineRestriction {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (t : Fin d → F2) :
    derivativeUnitPhase
        (rowRulingMarginal (affineRestriction (rankAtMostOneProjection f) T₀ V) u) t =
      pullbackPhase (rowMulTransposeHom V)
        (translatePhase (rowReadout u.1 T₀)
          (derivativeUnitPhase (rowRulingMarginal f u) (rowMulTranspose V t))) := by
  funext z
  apply Subtype.ext
  change derivativePhase
      (rowRulingMarginal (affineRestriction (rankAtMostOneProjection f) T₀ V) u) t z =
    derivativePhase (rowRulingMarginal f u) (rowMulTranspose V t)
      (rowMulTranspose V z + rowReadout u.1 T₀)
  rw [derivativePhase_rowRulingMarginal_affineRestriction]
  rw [add_comm]

/-- Highest restricted phase derivatives are pullbacks independent of the affine basepoint. -/
theorem iteratedDerivativeUnitPhase_affineRestriction_top {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (t : Fin d → F2) (hs : List (Fin d → F2))
    (hdegree : PhaseDegreeAtMost hs.length
      (derivativeUnitPhase (rowRulingMarginal f u) (rowMulTranspose V t))) :
    iteratedMultiplicativeDerivative hs
        (derivativeUnitPhase
          (rowRulingMarginal (affineRestriction (rankAtMostOneProjection f) T₀ V) u) t) =
      pullbackPhase (rowMulTransposeHom V)
        (iteratedMultiplicativeDerivative (hs.map (rowMulTransposeHom V))
          (derivativeUnitPhase (rowRulingMarginal f u) (rowMulTranspose V t))) := by
  rw [derivativeUnitPhase_rowRulingMarginal_affineRestriction]
  rw [iteratedMultiplicativeDerivative_pullback]
  have hdegreeMap : PhaseDegreeAtMost (hs.map (rowMulTransposeHom V)).length
      (derivativeUnitPhase (rowRulingMarginal f u) (rowMulTranspose V t)) := by
    simp only [List.length_map]
    exact hdegree
  rw [iteratedMultiplicativeDerivative_translate_eq_self_of_degree_length
    (hs.map (rowMulTransposeHom V)) (rowReadout u.1 T₀)
    (derivativeUnitPhase (rowRulingMarginal f u) (rowMulTranspose V t)) hdegreeMap]

/-- If `f` has zero high-rank Fourier tail, so does each of its affine restrictions. -/
theorem highRankTail_affineRestriction_eq_zero_of_highRankTail_eq_zero {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (hf : highRankTail f = 0)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) :
    highRankTail (affineRestriction f T₀ V) = 0 := by
  have hrestriction : affineRestriction f T₀ V = fun X =>
      Probability.avg f + ∑ u : NonzeroVector p,
        affineRestrictedRulingMarginal f T₀ V u (rowReadout u.1 X) := by
    funext X
    calc
      affineRestriction f T₀ V X =
          affineRestriction (rankAtMostOneProjection f) T₀ V X := by
        unfold affineRestriction
        rw [eq_rankAtMostOneProjection_of_highRankTail_eq_zero f hf]
      _ = Probability.avg f + ∑ u : NonzeroVector p,
          affineRestrictedRulingMarginal f T₀ V u (rowReadout u.1 X) :=
        affineRestriction_rankAtMostOneProjection_eq_avg_add_sum f T₀ V X
  rw [hrestriction]
  exact highRankTail_eq_zero_of_avg_add_sum_rowReadout (Probability.avg f)
    (affineRestrictedRulingMarginal f T₀ V)

/-- Averaging a restriction statistic over all basepoints recovers its global average. -/
theorem avg_avg_affineRestriction {p q d : ℕ} (V : MatrixSpace q d)
    (F : MatrixSpace p q → ℝ) :
    Probability.avg (fun T₀ : MatrixSpace p q =>
      Probability.avg (fun X : MatrixSpace p d => F (T₀ + X * V.transpose))) = Probability.avg F := by
  calc
    Probability.avg (fun T₀ : MatrixSpace p q =>
        Probability.avg (fun X : MatrixSpace p d => F (T₀ + X * V.transpose))) =
      Probability.avg (fun X : MatrixSpace p d =>
        Probability.avg (fun T₀ : MatrixSpace p q => F (T₀ + X * V.transpose))) :=
      Probability.avg_avg_comm _
    _ = Probability.avg (fun _X : MatrixSpace p d => Probability.avg F) := by
      apply Probability.avg_eq_of_const
      intro X
      exact avg_matrix_add (X * V.transpose) F
    _ = Probability.avg F := Probability.avg_const _

/-- Mean squared restriction error averages exactly to the global mean squared error. -/
theorem avg_affineRestriction_sq_error {p q d : ℕ} (V : MatrixSpace q d)
    (f h : MatrixSpace p q → ℝ) :
    Probability.avg (fun T₀ : MatrixSpace p q =>
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X - affineRestriction h T₀ V X) ^ 2)) =
      Probability.avg (fun T => (f T - h T) ^ 2) := by
  exact avg_avg_affineRestriction V (fun T => (f T - h T) ^ 2)

/-- A small global squared error has a basepoint with equally small restriction error. -/
theorem exists_basepoint_affineRestriction_sq_error_lt {p q d : ℕ}
    (V : MatrixSpace q d) (f h : MatrixSpace p q → ℝ) (ε : ℝ)
    (hglobal : Probability.avg (fun T => (f T - h T) ^ 2) < ε) :
    ∃ T₀ : MatrixSpace p q,
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X - affineRestriction h T₀ V X) ^ 2) < ε := by
  by_contra hnone
  push Not at hnone
  have havgLower : ε ≤ Probability.avg (fun T₀ : MatrixSpace p q =>
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X - affineRestriction h T₀ V X) ^ 2)) := by
    rw [← Probability.avg_const (α := MatrixSpace p q) ε]
    apply Probability.avg_le_avg
    exact hnone
  rw [avg_affineRestriction_sq_error] at havgLower
  exact (not_lt_of_ge havgLower) hglobal

/-- If `f` is within mean squared error `ε` of its rank-at-most-one projection `Pf`, some
basepoint `T₀` makes the restriction of `f` within `ε` of the restriction of `Pf`, and the
restriction of `Pf` has zero high-rank tail. -/
theorem exists_basepoint_close_to_rankAtMostOneProjection {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (V : MatrixSpace q d) (ε : ℝ)
    (hglobal : Probability.avg (fun T => (f T - rankAtMostOneProjection f T) ^ 2) < ε) :
    ∃ T₀ : MatrixSpace p q,
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X -
          affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) < ε ∧
      highRankTail (affineRestriction (rankAtMostOneProjection f) T₀ V) = 0 := by
  obtain ⟨T₀, hT₀⟩ := exists_basepoint_affineRestriction_sq_error_lt V f
    (rankAtMostOneProjection f) ε hglobal
  refine ⟨T₀, hT₀, ?_⟩
  apply highRankTail_affineRestriction_eq_zero_of_highRankTail_eq_zero
  exact highRankTail_rankAtMostOneProjection_eq_zero f

/-- `exists_basepoint_close_to_rankAtMostOneProjection` with the hypothesis given as a
high-rank Fourier tail `< η` (which equals the squared distance to the projection). -/
theorem exists_basepoint_close_to_rankAtMostOneProjection_of_highRankTail_lt
    {p q d : ℕ} (f : MatrixSpace p q → ℝ) (V : MatrixSpace q d) (η : ℝ)
    (htail : highRankTail f < η) :
    ∃ T₀ : MatrixSpace p q,
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X -
          affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) < η ∧
      highRankTail (affineRestriction (rankAtMostOneProjection f) T₀ V) = 0 := by
  apply exists_basepoint_close_to_rankAtMostOneProjection f V η
  rw [avg_sq_sub_rankAtMostOneProjection_eq_highRankTail]
  exact htail

/-- If `f` has high-rank tail `< η`, some basepoint `T₀` gives a restriction with high-rank tail
`< η`, within mean squared error `η` of the restricted projection, which has zero tail. -/
theorem exists_basepoint_affineRestriction_highRankTail_lt {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (V : MatrixSpace q d) (η : ℝ)
    (htail : highRankTail f < η) :
    ∃ T₀ : MatrixSpace p q,
      highRankTail (affineRestriction f T₀ V) < η ∧
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X -
          affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) < η ∧
      highRankTail (affineRestriction (rankAtMostOneProjection f) T₀ V) = 0 := by
  obtain ⟨T₀, hclose, hlocalZero⟩ :=
    exists_basepoint_close_to_rankAtMostOneProjection_of_highRankTail_lt f V η htail
  refine ⟨T₀, ?_, hclose, hlocalZero⟩
  apply lt_of_le_of_lt
    (highRankTail_le_avg_sq_sub_of_highRankTail_eq_zero
      (affineRestriction f T₀ V)
      (affineRestriction (rankAtMostOneProjection f) T₀ V) hlocalZero)
  exact hclose

/-- If a finite family of squared errors `𝔼(f_i - h_i)²` has sum `< ε`, a single basepoint makes
every restricted error `< ε`. -/
theorem exists_basepoint_all_affineRestriction_sq_error_lt
    {ι : Type*} [Fintype ι] {p q d : ℕ}
    (V : MatrixSpace q d) (f h : ι → MatrixSpace p q → ℝ) (ε : ℝ)
    (hglobal : (∑ i : ι, Probability.avg (fun T => (f i T - h i T) ^ 2)) < ε) :
    ∃ T₀ : MatrixSpace p q, ∀ i,
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction (f i) T₀ V X - affineRestriction (h i) T₀ V X) ^ 2) < ε := by
  let fiberError : MatrixSpace p q → ι → ℝ := fun T₀ i =>
    Probability.avg (fun X : MatrixSpace p d =>
      (affineRestriction (f i) T₀ V X - affineRestriction (h i) T₀ V X) ^ 2)
  have havgTotal : Probability.avg (fun T₀ : MatrixSpace p q => ∑ i : ι, fiberError T₀ i) =
      ∑ i : ι, Probability.avg (fun T => (f i T - h i T) ^ 2) := by
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact avg_affineRestriction_sq_error V (f i) (h i)
  have hexists : ∃ T₀ : MatrixSpace p q, (∑ i : ι, fiberError T₀ i) < ε := by
    by_contra hnone
    push Not at hnone
    have hlower : ε ≤ Probability.avg (fun T₀ : MatrixSpace p q => ∑ i : ι, fiberError T₀ i) := by
      rw [← Probability.avg_const (α := MatrixSpace p q) ε]
      apply Probability.avg_le_avg
      exact hnone
    rw [havgTotal] at hlower
    exact (not_lt_of_ge hlower) hglobal
  obtain ⟨T₀, hT₀⟩ := hexists
  refine ⟨T₀, ?_⟩
  intro i
  apply lt_of_le_of_lt _ hT₀
  exact Finset.single_le_sum
    (fun j hj => Probability.avg_nonneg fun X => sq_nonneg
      (affineRestriction (f j) T₀ V X - affineRestriction (h j) T₀ V X))
    (Finset.mem_univ i)

end
end Grassmann.BilinearForms
