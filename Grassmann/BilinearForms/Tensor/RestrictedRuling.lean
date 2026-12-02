import Grassmann.BilinearForms.Cross.Distance
import Grassmann.BilinearForms.Tensor.FiniteSpectralGap
import Grassmann.BilinearForms.FixedWidthModulus
import Grassmann.BilinearForms.Cross.DistanceAttainment
import Grassmann.BilinearForms.ProjectionFromTail
import Grassmann.BilinearForms.Stage24.SketchRounding
import Grassmann.BilinearForms.Tensor.MixedFrameRefinement

/-!
# The Segre-restricted Fourier tail and the restricted-ruling theorem

Flatten a three-tensor along `UV | W` to a matrix in `F₂^{(p·r)×q}`. A matrix frequency lies on a
Segre row ruling when it is zero or `(a ⊗ b) wᵀ` with `a, b, w` nonzero; the Segre-restricted tail
(`segreRestrictedTail`) is the squared Fourier mass off these frequencies. This file identifies it
with the non-pure tensor Fourier tail (`segreRestrictedTail_flattenUV_eq_tensorNonPureTail`) and
bounds the matrix high-rank tail by it.

It then shows that, at fixed flattened row width `p·r`, a generalized cross on `F₂^{(p·r)×q}` with
small restricted tail can be changed, at Hamming cost at most that tail, into a generalized cross
with zero restricted tail (`exists_segreRestrictedTail_cleanup_cross`). The cases are row sketches
with nondecomposable direction (close to a constant), column sketches and mixed crosses with
decomposable row direction (a spectral gap independent of `q`, from
`exists_uniform_sq_gap_of_finite`), and mixed crosses with nondecomposable row direction (close to
a column sketch). Combined with the fixed-width stability modulus this gives the quantitative
restricted-ruling theorem `robustTensorRestrictedRuling`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- A flattened matrix frequency lies on a Segre row ruling when it is zero or
is the outer product of a decomposable nonzero row vector and a nonzero column
vector. -/
def IsSegreRankOneMatrixFrequency {p r q : ℕ}
    (A : MatrixSpace (p * r) q) : Prop :=
  A = 0 ∨ ∃ a : NonzeroVector p, ∃ b : NonzeroVector r,
    ∃ c : NonzeroVector q,
      A = outerProduct (tensorPairVector a.1 b.1) c.1

/-- The non-pure tensor Fourier tail `ε_⊗(f)`: the squared Fourier mass of `f` at frequencies that
are neither zero nor pure tensors. -/
def tensorNonPureTail {p r q : ℕ} (f : TensorSpace p r q → ℝ) : ℝ :=
  by
    classical
    exact ∑ A : TensorSpace p r q,
      if IsPureTensorFrequency A then 0 else (tensorFourierCoeff f A) ^ 2

/-- The Segre-restricted tail: the squared matrix Fourier mass at frequencies that do not lie on a
Segre row ruling (`IsSegreRankOneMatrixFrequency`). -/
def segreRestrictedTail {p r q : ℕ}
    (F : MatrixSpace (p * r) q → ℝ) : ℝ :=
  by
    classical
    exact ∑ A : MatrixSpace (p * r) q,
      if IsSegreRankOneMatrixFrequency A then 0 else (matrixFourierCoeff F A) ^ 2

/-- The Segre-restricted tail is bounded by the full squared `L²` mass. -/
theorem segreRestrictedTail_le_full_avg_sq {p r q : ℕ}
    (F : MatrixSpace (p * r) q → ℝ) :
    segreRestrictedTail F ≤ Probability.avg (fun T => F T ^ 2) := by
  classical
  unfold segreRestrictedTail
  calc
    (∑ A : MatrixSpace (p * r) q,
        if IsSegreRankOneMatrixFrequency A then 0
        else (matrixFourierCoeff F A) ^ 2) ≤
        ∑ A : MatrixSpace (p * r) q, (matrixFourierCoeff F A) ^ 2 := by
      apply Finset.sum_le_sum
      intro A _
      by_cases hA : IsSegreRankOneMatrixFrequency A
      · rw [ite_eq_left hA]
        exact sq_nonneg _
      · rw [ite_eq_right hA]
    _ = Probability.avg (fun T => F T ^ 2) := (matrixFourier_parseval F).symm

/-- Stability of the restricted tail under perturbation:
`tail(H) ≤ 2 tail(F) + 2 avg ((H - F)²)`. -/
theorem segreRestrictedTail_le_two_mul_add_avg_sq_sub
    {p r q : ℕ} (F H : MatrixSpace (p * r) q → ℝ) :
    segreRestrictedTail H ≤
      2 * segreRestrictedTail F + 2 * Probability.avg (fun T => (H T - F T) ^ 2) := by
  calc
    segreRestrictedTail H ≤
        2 * segreRestrictedTail F +
          2 * segreRestrictedTail (fun T => H T - F T) := by
      classical
      unfold segreRestrictedTail
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro A _
      by_cases hA : IsSegreRankOneMatrixFrequency A
      · simp [hA]
      · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right hA, matrixFourierCoeff_sub]
        nlinarith [sq_nonneg
          (matrixFourierCoeff H A - 2 * matrixFourierCoeff F A)]
    _ ≤ 2 * segreRestrictedTail F +
        2 * Probability.avg (fun T => (H T - F T) ^ 2) := by
      gcongr
      exact segreRestrictedTail_le_full_avg_sq (fun T => H T - F T)

/-- For sign functions `f, h`: `tail(h) ≤ 2 tail(f) + 8 · dist(f, h)`, where `dist` is the Hamming
distance. -/
theorem segreRestrictedTail_sign_le_two_mul_add_eight_mul_hammingDistance
    {p r q : ℕ} (f h : MatrixSpace (p * r) q → Sign) :
    segreRestrictedTail (fun T => (h T : ℝ)) ≤
      2 * segreRestrictedTail (fun T => (f T : ℝ)) +
        8 * hammingDistance f h := by
  calc
    segreRestrictedTail (fun T => (h T : ℝ)) ≤
        2 * segreRestrictedTail (fun T => (f T : ℝ)) +
          2 * Probability.avg (fun T => ((h T : ℝ) - (f T : ℝ)) ^ 2) :=
      segreRestrictedTail_le_two_mul_add_avg_sq_sub _ _
    _ = 2 * segreRestrictedTail (fun T => (f T : ℝ)) +
        8 * hammingDistance f h := by
      rw [avg_sq_sub_sign_eq_four_mul_hammingDistance h f,
        hammingDistance_symm]
      ring

@[simp] theorem tensorFlattenUV_zero {p r q : ℕ} :
    tensorFlattenUV p r q (0 : TensorSpace p r q) = 0 := by
  rfl

/-- Pure tensor frequencies are exactly the Segre-ruling frequencies after
`UV | W` flattening. -/
theorem isPureTensorFrequency_iff_isSegreRankOneMatrixFrequency_flattenUV
    {p r q : ℕ} (A : TensorSpace p r q) :
    IsPureTensorFrequency A ↔
      IsSegreRankOneMatrixFrequency (tensorFlattenUV p r q A) := by
  constructor
  · rintro (rfl | ⟨a, b, c, rfl⟩)
    · exact Or.inl tensorFlattenUV_zero
    · exact Or.inr ⟨a, b, c, tensorFlattenUV_pureTensor a.1 b.1 c.1⟩
  · rintro (hzero | ⟨a, b, c, hpure⟩)
    · left
      apply (tensorFlattenUV p r q).injective
      rw [hzero, tensorFlattenUV_zero]
    · right
      refine ⟨a, b, c, ?_⟩
      apply (tensorFlattenUV p r q).injective
      rw [tensorFlattenUV_pureTensor]
      exact hpure

/-- After `UV | W` flattening, the Segre-restricted tail is the non-pure tensor Fourier tail. -/
theorem segreRestrictedTail_flattenUV_eq_tensorNonPureTail
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    segreRestrictedTail (fun M => f ((tensorFlattenUV p r q).symm M)) =
      tensorNonPureTail f := by
  classical
  unfold segreRestrictedTail tensorNonPureTail
  rw [← Equiv.sum_comp (tensorFlattenUV p r q)
    (fun M : MatrixSpace (p * r) q =>
      if IsSegreRankOneMatrixFrequency M then 0
      else (matrixFourierCoeff
        (fun N => f ((tensorFlattenUV p r q).symm N)) M) ^ 2)]
  apply Finset.sum_congr rfl
  intro A _
  rw [← isPureTensorFrequency_iff_isSegreRankOneMatrixFrequency_flattenUV A]
  rw [tensorFourierCoeff]

/-- A matrix frequency of rank at least two does not lie on a Segre row ruling. -/
theorem not_isSegreRankOneMatrixFrequency_of_rank_ge_two
    {p r q : ℕ} {A : MatrixSpace (p * r) q} (hA : 2 ≤ A.rank) :
    ¬IsSegreRankOneMatrixFrequency A := by
  rintro (rfl | ⟨a, b, c, rfl⟩)
  · norm_num at hA
  · have hrank := rank_outerProduct_le_one (tensorPairVector a.1 b.1) c.1
    omega

/-- The matrix high-rank tail is at most the Segre-restricted tail. -/
theorem highRankTail_le_segreRestrictedTail {p r q : ℕ}
    (F : MatrixSpace (p * r) q → ℝ) :
    highRankTail F ≤ segreRestrictedTail F := by
  classical
  unfold highRankTail segreRestrictedTail
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro A _
  by_cases hA : 2 ≤ A.rank
  · rw [ite_eq_left hA, ite_eq_right (not_isSegreRankOneMatrixFrequency_of_rank_ge_two hA)]
  · rw [ite_eq_right hA]
    by_cases hSegre : IsSegreRankOneMatrixFrequency A
    · rw [ite_eq_left hSegre]
    · rw [ite_eq_right hSegre]
      exact sq_nonneg _

/-- The high-rank tail of the flattened function is at most the non-pure tensor tail. -/
theorem highRankTail_flattenUV_le_tensorNonPureTail
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    highRankTail (fun M => f ((tensorFlattenUV p r q).symm M)) ≤
      tensorNonPureTail f := by
  rw [← segreRestrictedTail_flattenUV_eq_tensorNonPureTail f]
  exact highRankTail_le_segreRestrictedTail _

/-- A row sketch with nondecomposable row direction has zero Fourier coefficient at every nonzero
frequency on a Segre row ruling. -/
theorem matrixFourierCoeff_rowSketch_eq_zero_of_segre_ne_zero_of_not_tensorPair
    {p r q : ℕ} (u : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector u.1) (phi : (Fin q → F2) → Sign)
    (A : MatrixSpace (p * r) q) (hA : A ≠ 0)
    (hSegre : IsSegreRankOneMatrixFrequency A) :
    matrixFourierCoeff
        (fun M => (Cross.rowSketch u.1 phi M : ℝ)) A = 0 := by
  rcases hSegre with hzero | ⟨a, b, c, houter⟩
  · exact False.elim (hA hzero)
  · change matrixFourierCoeff
      (fun M => (phi (rowReadout u.1 M) : ℝ)) A = 0
    exact matrixFourierCoeff_comp_rowReadout_eq_zero_of_not_ruling
      u.1 (fun z => (phi z : ℝ)) A (by
        intro w hAw
        by_cases hw : w = 0
        · subst w
          apply outerProduct_ne_zero (tensorPairVector_ne_zero a b) c.2
          calc
            outerProduct (tensorPairVector a.1 b.1) c.1 = A := houter.symm
            _ = outerProduct u.1 0 := hAw
            _ = 0 := by
              ext i j
              simp [outerProduct]
        · have hfactors := (outerProduct_eq_outerProduct_iff
              (tensorPairVector_ne_zero a b) u.2 c.2 hw).1
            (houter.symm.trans hAw)
          exact hnot ⟨a, b, hfactors.1.symm⟩)

/-- A row sketch with decomposable row direction `a ⊗ b` has zero Segre-restricted tail. -/
theorem segreRestrictedTail_rowSketch_tensorPair_eq_zero
    {p r q : ℕ} (a : NonzeroVector p) (b : NonzeroVector r)
    (phi : (Fin q → F2) → Sign) :
    segreRestrictedTail
        (fun M => (Cross.rowSketch (tensorPairVector a.1 b.1) phi M : ℝ)) = 0 := by
  classical
  unfold segreRestrictedTail
  apply Finset.sum_eq_zero
  intro A _
  by_cases hSegre : IsSegreRankOneMatrixFrequency A
  · rw [ite_eq_left hSegre]
  · rw [ite_eq_right hSegre]
    have hcoeff : matrixFourierCoeff
        (fun M => (Cross.rowSketch (tensorPairVector a.1 b.1) phi M : ℝ)) A = 0 := by
      change matrixFourierCoeff
        (fun M => (phi (rowReadout (tensorPairVector a.1 b.1) M) : ℝ)) A = 0
      exact matrixFourierCoeff_comp_rowReadout_eq_zero_of_not_ruling
        (tensorPairVector a.1 b.1) (fun z => (phi z : ℝ)) A (by
          intro w hAw
          apply hSegre
          by_cases hw : w = 0
          · left
            subst w
            calc
              A = outerProduct (tensorPairVector a.1 b.1) 0 := hAw
              _ = 0 := by
                ext i j
                simp [outerProduct]
          · exact Or.inr ⟨a, b, ⟨w, hw⟩, hAw⟩)
    rw [hcoeff]
    norm_num

/-- For a row sketch with nondecomposable row direction, the Segre-restricted tail plus the squared
mean is `1`. -/
theorem segreRestrictedTail_rowSketch_add_avg_sq_eq_one_of_not_tensorPair
    {p r q : ℕ} (u : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector u.1) (phi : (Fin q → F2) → Sign) :
    segreRestrictedTail (fun M => (Cross.rowSketch u.1 phi M : ℝ)) +
      (Probability.avg (fun M : MatrixSpace (p * r) q =>
        (Cross.rowSketch u.1 phi M : ℝ))) ^ 2 = 1 := by
  let H : MatrixSpace (p * r) q → ℝ :=
    fun M => (Cross.rowSketch u.1 phi M : ℝ)
  have hsum : segreRestrictedTail H + (matrixFourierCoeff H 0) ^ 2 =
      ∑ A : MatrixSpace (p * r) q, (matrixFourierCoeff H A) ^ 2 := by
    classical
    unfold segreRestrictedTail
    rw [← show (∑ A : MatrixSpace (p * r) q,
        if A = 0 then (matrixFourierCoeff H A) ^ 2 else 0) =
        (matrixFourierCoeff H 0) ^ 2 by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hzero : A = 0
    · subst A
      simp [IsSegreRankOneMatrixFrequency]
    · by_cases hSegre : IsSegreRankOneMatrixFrequency A
      · rw [ite_eq_left hSegre, ite_eq_right hzero]
        rw [matrixFourierCoeff_rowSketch_eq_zero_of_segre_ne_zero_of_not_tensorPair
          u hnot phi A hzero hSegre]
        norm_num
      · simp [hSegre, hzero]
  change segreRestrictedTail H + (Probability.avg H) ^ 2 = 1
  rw [← matrixFourierCoeff_zero H, hsum, ← matrixFourier_parseval]
  calc
    Probability.avg (fun M => H M ^ 2) =
        Probability.avg (fun _ : MatrixSpace (p * r) q => (1 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro M
      change ((Cross.rowSketch u.1 phi M : ℝ) ^ 2) = 1
      rcases (Cross.rowSketch u.1 phi M).2 with h | h <;> rw [h] <;> norm_num
    _ = 1 := Probability.avg_const 1

/-- **Row-sketch cleaning.**

A row sketch whose row direction is not decomposable is within Hamming distance of its
Segre-restricted tail from a constant sign (and constants have zero restricted tail). -/
theorem exists_constant_hammingDistance_le_segreRestrictedTail_of_rowSketch_not_tensorPair
    {p r q : ℕ} (u : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector u.1) (phi : (Fin q → F2) → Sign) :
    ∃ s : Sign,
      hammingDistance (fun M => Cross.rowSketch u.1 phi M)
          (fun _ : MatrixSpace (p * r) q => s) ≤
        segreRestrictedTail (fun M => (Cross.rowSketch u.1 phi M : ℝ)) := by
  let H : MatrixSpace (p * r) q → ℝ :=
    fun M => (Cross.rowSketch u.1 phi M : ℝ)
  let mean : ℝ := Probability.avg H
  let s : Sign := roundSign mean
  refine ⟨s, ?_⟩
  have hround := hammingDistance_roundSign_le_avg_sq_sub
    (fun M => Cross.rowSketch u.1 phi M) (fun _ => mean)
  have hvariance : Probability.avg (fun M => (H M - mean) ^ 2) = 1 - mean ^ 2 := by
    calc
      Probability.avg (fun M => (H M - mean) ^ 2) =
          Probability.avg (fun M => H M ^ 2 - 2 * mean * H M + mean ^ 2) := by
        apply congrArg Probability.avg
        funext M
        ring
      _ = Probability.avg (fun M => H M ^ 2) - 2 * mean * Probability.avg H + mean ^ 2 := by
        rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left, Probability.avg_const]
      _ = 1 - mean ^ 2 := by
        have hHsq : Probability.avg (fun M => H M ^ 2) = 1 := by
          calc
            Probability.avg (fun M => H M ^ 2) =
                Probability.avg (fun _ : MatrixSpace (p * r) q => (1 : ℝ)) := by
              apply Probability.avg_eq_of_const
              intro M
              change ((Cross.rowSketch u.1 phi M : ℝ) ^ 2) = 1
              rcases (Cross.rowSketch u.1 phi M).2 with h | h <;>
                rw [h] <;> norm_num
            _ = 1 := Probability.avg_const 1
        rw [hHsq]
        change 1 - 2 * mean * mean + mean ^ 2 = 1 - mean ^ 2
        ring
  change hammingDistance (fun M => Cross.rowSketch u.1 phi M)
      (fun _ => s) ≤ _
  calc
    hammingDistance (fun M => Cross.rowSketch u.1 phi M) (fun _ => s) ≤
        Probability.avg (fun M => (H M - mean) ^ 2) := hround
    _ = 1 - mean ^ 2 := hvariance
    _ = segreRestrictedTail H := by
      have hidentity :=
        segreRestrictedTail_rowSketch_add_avg_sq_eq_one_of_not_tensorPair
          u hnot phi
      change segreRestrictedTail H + mean ^ 2 = 1 at hidentity
      linarith

/-- For a column sketch with label `ψ` on `F₂^{p·r}`, the squared Fourier coefficient of `ψ` at
each nonzero nondecomposable `x` is at most the Segre-restricted tail of the sketch. -/
theorem vectorFourierCoeff_sq_le_segreRestrictedTail_columnSketch
    {p r q : ℕ} (v : NonzeroVector q)
    (psi : (Fin (p * r) → F2) → Sign) (x : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector x.1) :
    (vectorFourierCoeff (fun z => (psi z : ℝ)) x.1) ^ 2 ≤
      segreRestrictedTail (fun M => (Cross.columnSketch v.1 psi M : ℝ)) := by
  classical
  let A : MatrixSpace (p * r) q := outerProduct x.1 v.1
  have hAne : A ≠ 0 := outerProduct_ne_zero x.2 v.2
  have hnotSegre : ¬IsSegreRankOneMatrixFrequency A := by
    rintro (hzero | ⟨a, b, c, houter⟩)
    · exact hAne hzero
    · have hfactors := (outerProduct_eq_outerProduct_iff
          x.2 (tensorPairVector_ne_zero a b) v.2 c.2).1
        houter
      exact hnot ⟨a, b, hfactors.1⟩
  have hsingle :
      (if IsSegreRankOneMatrixFrequency A then 0
        else (matrixFourierCoeff
          (fun M => (Cross.columnSketch v.1 psi M : ℝ)) A) ^ 2) ≤
      ∑ B : MatrixSpace (p * r) q,
        if IsSegreRankOneMatrixFrequency B then 0
        else (matrixFourierCoeff
          (fun M => (Cross.columnSketch v.1 psi M : ℝ)) B) ^ 2 := by
    exact Finset.single_le_sum (s := Finset.univ) (a := A)
      (f := fun B : MatrixSpace (p * r) q =>
        if IsSegreRankOneMatrixFrequency B then 0
        else (matrixFourierCoeff
          (fun M => (Cross.columnSketch v.1 psi M : ℝ)) B) ^ 2) (by
        intro B _
        by_cases hB : IsSegreRankOneMatrixFrequency B
        · rw [ite_eq_left hB]
        · rw [ite_eq_right hB]
          exact sq_nonneg _) (Finset.mem_univ A)
  unfold segreRestrictedTail
  rw [ite_eq_right hnotSegre] at hsingle
  change matrixFourierCoeff
      (fun M => (psi (columnReadout M v.1) : ℝ)) A ^ 2 ≤ _ at hsingle
  have hcoeff := matrixFourierCoeff_comp_columnReadout
    v (fun z => (psi z : ℝ)) x.1
  change matrixFourierCoeff
      (fun M => (psi (columnReadout M v.1) : ℝ)) A =
    vectorFourierCoeff (fun z => (psi z : ℝ)) x.1 at hcoeff
  rw [hcoeff] at hsingle
  exact hsingle

/-- If the label `ψ` has zero Fourier coefficient at every nonzero nondecomposable frequency, the
column sketch has zero Segre-restricted tail. -/
theorem segreRestrictedTail_columnSketch_eq_zero_of_forbidden_coeff_eq_zero
    {p r q : ℕ} (v : NonzeroVector q)
    (psi : (Fin (p * r) → F2) → Sign)
    (hsupport : ∀ x : Fin (p * r) → F2, x ≠ 0 →
      ¬IsTensorPairVector x →
        vectorFourierCoeff (fun z => (psi z : ℝ)) x = 0) :
    segreRestrictedTail (fun M => (Cross.columnSketch v.1 psi M : ℝ)) = 0 := by
  classical
  unfold segreRestrictedTail
  apply Finset.sum_eq_zero
  intro A _
  by_cases hSegre : IsSegreRankOneMatrixFrequency A
  · rw [ite_eq_left hSegre]
  · rw [ite_eq_right hSegre]
    have hcoeff : matrixFourierCoeff
        (fun M => (Cross.columnSketch v.1 psi M : ℝ)) A = 0 := by
      change matrixFourierCoeff
        (fun M => (psi (columnReadout M v.1) : ℝ)) A = 0
      by_cases hOnRuling : ∃ x : Fin (p * r) → F2,
          A = outerProduct x v.1
      · obtain ⟨x, hxA⟩ := hOnRuling
        have hx : x ≠ 0 := by
          intro hzero
          subst x
          apply hSegre
          left
          calc
            A = outerProduct 0 v.1 := hxA
            _ = 0 := by
              ext i j
              simp [outerProduct]
        have hxNotPair : ¬IsTensorPairVector x := by
          intro hxPair
          obtain ⟨a, b, hab⟩ := hxPair
          apply hSegre
          right
          exact ⟨a, b, v, hxA.trans (congrArg (fun y => outerProduct y v.1) hab)⟩
        rw [hxA]
        exact (matrixFourierCoeff_comp_columnReadout
          v (fun z => (psi z : ℝ)) x).trans (hsupport x hx hxNotPair)
      · exact matrixFourierCoeff_comp_columnReadout_eq_zero_of_not_ruling
          v.1 (fun z => (psi z : ℝ)) A (by
            intro x hAx
            exact hOnRuling ⟨x, hAx⟩)
    rw [hcoeff]
    norm_num

/-- **Column-sketch cleaning.**

For fixed `p, r` there is `γ > 0`, independent of `q`, such that every column sketch on
`F₂^{(p·r)×q}` with Segre-restricted tail below `γ` has restricted tail zero. -/
theorem exists_segreRestrictedTail_gap_columnSketch (p r : ℕ) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ {q : ℕ} (v : NonzeroVector q)
        (psi : (Fin (p * r) → F2) → Sign),
        segreRestrictedTail (fun M => (Cross.columnSketch v.1 psi M : ℝ)) < gamma →
          segreRestrictedTail (fun M => (Cross.columnSketch v.1 psi M : ℝ)) = 0 := by
  let Label := (Fin (p * r) → F2) → Sign
  let Frequency := Fin (p * r) → F2
  obtain ⟨gamma, hgamma, hgap⟩ := exists_uniform_sq_gap_of_finite
    (alpha := Label × Frequency)
    (fun pair => vectorFourierCoeff (fun z => (pair.1 z : ℝ)) pair.2)
  refine ⟨gamma, hgamma, ?_⟩
  intro q v psi htail
  apply segreRestrictedTail_columnSketch_eq_zero_of_forbidden_coeff_eq_zero
  intro x hx hnot
  by_contra hcoeff
  have hlower := hgap (psi, x) hcoeff
  have hupper := vectorFourierCoeff_sq_le_segreRestrictedTail_columnSketch
    v psi ⟨x, hx⟩ hnot
  linarith

/-- For a mixed cross with decomposable row direction `a ⊗ b` and column direction `v`, the Fourier
coefficient at `x vᵀ` with `x` nondecomposable is the Fourier coefficient of the zero-extended
column branch at `x`. -/
theorem matrixFourierCoeff_decomposable_mixedCross_outerProduct_eq_columnBranchGate
    {p r q : ℕ} (a : NonzeroVector p) (b : NonzeroVector r)
    (v : NonzeroVector q) (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign) (x : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector x.1) :
    matrixFourierCoeff
        (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
          (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ))
        (outerProduct x.1 v.1) =
      vectorFourierCoeff
        (columnBranchGate (tensorPairVector a.1 b.1) sigma
          (fun z => (psi z : ℝ))) x.1 := by
  have hsplit : (fun M : MatrixSpace (p * r) q =>
      (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
        (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) =
      fun M =>
        rowBranchGate v.1 sigma (fun z => (phi z : ℝ))
            (rowReadout (tensorPairVector a.1 b.1) M) +
          columnBranchGate (tensorPairVector a.1 b.1) sigma
            (fun z => (psi z : ℝ)) (columnReadout M v.1) := by
    funext M
    exact mixedCross_eq_rowBranchGate_add_columnBranchGate
      (tensorPairVector a.1 b.1) v.1 (tensorPairVector_ne_zero a b) v.2
        sigma phi psi M
  rw [hsplit, matrixFourierCoeff_add]
  have hrow : matrixFourierCoeff
      (fun M : MatrixSpace (p * r) q =>
        rowBranchGate v.1 sigma (fun z => (phi z : ℝ))
          (rowReadout (tensorPairVector a.1 b.1) M))
      (outerProduct x.1 v.1) = 0 := by
    exact matrixFourierCoeff_comp_rowReadout_eq_zero_of_not_ruling
      (tensorPairVector a.1 b.1)
      (rowBranchGate v.1 sigma (fun z => (phi z : ℝ)))
      (outerProduct x.1 v.1) (by
        intro w houter
        by_cases hw : w = 0
        · subst w
          apply outerProduct_ne_zero x.2 v.2
          calc
            outerProduct x.1 v.1 = outerProduct (tensorPairVector a.1 b.1) 0 := houter
            _ = 0 := by
              ext i j
              simp [outerProduct]
        · have hfactors := (outerProduct_eq_outerProduct_iff
              x.2 (tensorPairVector_ne_zero a b) v.2 hw).1 houter
          exact hnot ⟨a, b, hfactors.1⟩)
  rw [hrow, zero_add]
  exact matrixFourierCoeff_comp_columnReadout v
    (columnBranchGate (tensorPairVector a.1 b.1) sigma
      (fun z => (psi z : ℝ))) x.1

/-- For a mixed cross with decomposable row direction, the squared Fourier coefficient of the
zero-extended column branch at each nonzero nondecomposable frequency is at most the cross's
Segre-restricted tail. -/
theorem vectorFourierCoeff_columnBranchGate_sq_le_segreRestrictedTail_mixedCross
    {p r q : ℕ} (a : NonzeroVector p) (b : NonzeroVector r)
    (v : NonzeroVector q) (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign) (x : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector x.1) :
    (vectorFourierCoeff
      (columnBranchGate (tensorPairVector a.1 b.1) sigma
        (fun z => (psi z : ℝ))) x.1) ^ 2 ≤
      segreRestrictedTail
        (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
          (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) := by
  classical
  let A : MatrixSpace (p * r) q := outerProduct x.1 v.1
  have hnotSegre : ¬IsSegreRankOneMatrixFrequency A := by
    rintro (hzero | ⟨a', b', c, houter⟩)
    · exact outerProduct_ne_zero x.2 v.2 hzero
    · have hfactors := (outerProduct_eq_outerProduct_iff
          x.2 (tensorPairVector_ne_zero a' b') v.2 c.2).1 houter
      exact hnot ⟨a', b', hfactors.1⟩
  unfold segreRestrictedTail
  calc
    (vectorFourierCoeff
        (columnBranchGate (tensorPairVector a.1 b.1) sigma
          (fun z => (psi z : ℝ))) x.1) ^ 2 =
        (matrixFourierCoeff
          (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
            (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) A) ^ 2 := by
      rw [matrixFourierCoeff_decomposable_mixedCross_outerProduct_eq_columnBranchGate
        a b v sigma phi psi x hnot]
    _ = (if IsSegreRankOneMatrixFrequency A then 0
        else (matrixFourierCoeff
          (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
            (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) A) ^ 2) := by
      rw [ite_eq_right hnotSegre]
    _ ≤ ∑ B : MatrixSpace (p * r) q,
        if IsSegreRankOneMatrixFrequency B then 0
        else (matrixFourierCoeff
          (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
            (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) B) ^ 2 := by
      exact Finset.single_le_sum (s := Finset.univ) (a := A)
        (f := fun B : MatrixSpace (p * r) q =>
          if IsSegreRankOneMatrixFrequency B then 0
          else (matrixFourierCoeff
            (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
              (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) B) ^ 2) (by
          intro B _
          by_cases hB : IsSegreRankOneMatrixFrequency B
          · rw [ite_eq_left hB]
          · rw [ite_eq_right hB]
            exact sq_nonneg _) (Finset.mem_univ A)

/-- A mixed cross with decomposable row direction has zero Segre-restricted tail if its
zero-extended column branch has zero Fourier coefficient at every nonzero nondecomposable
frequency. -/
theorem segreRestrictedTail_decomposable_mixedCross_eq_zero_of_columnBranch
    {p r q : ℕ} (a : NonzeroVector p) (b : NonzeroVector r)
    (v : NonzeroVector q) (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign)
    (hsupport : ∀ x : Fin (p * r) → F2, x ≠ 0 →
      ¬IsTensorPairVector x →
        vectorFourierCoeff
          (columnBranchGate (tensorPairVector a.1 b.1) sigma
            (fun z => (psi z : ℝ))) x = 0) :
    segreRestrictedTail
        (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
          (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) = 0 := by
  classical
  unfold segreRestrictedTail
  apply Finset.sum_eq_zero
  intro A _
  by_cases hSegre : IsSegreRankOneMatrixFrequency A
  · rw [ite_eq_left hSegre]
  · rw [ite_eq_right hSegre]
    have hsplit := mixedCross_eq_rowBranchGate_add_columnBranchGate
      (tensorPairVector a.1 b.1) v.1 (tensorPairVector_ne_zero a b) v.2
        sigma phi psi
    have hfunction : (fun M : MatrixSpace (p * r) q =>
        (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
          (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) =
        fun M =>
          rowBranchGate v.1 sigma (fun z => (phi z : ℝ))
              (rowReadout (tensorPairVector a.1 b.1) M) +
            columnBranchGate (tensorPairVector a.1 b.1) sigma
              (fun z => (psi z : ℝ)) (columnReadout M v.1) := by
      funext M
      exact hsplit M
    rw [hfunction, matrixFourierCoeff_add]
    have hrow : matrixFourierCoeff
        (fun M : MatrixSpace (p * r) q =>
          rowBranchGate v.1 sigma (fun z => (phi z : ℝ))
            (rowReadout (tensorPairVector a.1 b.1) M)) A = 0 := by
      exact matrixFourierCoeff_comp_rowReadout_eq_zero_of_not_ruling
        (tensorPairVector a.1 b.1)
        (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) A (by
          intro w hAw
          apply hSegre
          by_cases hw : w = 0
          · subst w
            left
            calc
              A = outerProduct (tensorPairVector a.1 b.1) 0 := hAw
              _ = 0 := by
                ext i j
                simp [outerProduct]
          · exact Or.inr ⟨a, b, ⟨w, hw⟩, hAw⟩)
    have hcolumn : matrixFourierCoeff
        (fun M : MatrixSpace (p * r) q =>
          columnBranchGate (tensorPairVector a.1 b.1) sigma
            (fun z => (psi z : ℝ)) (columnReadout M v.1)) A = 0 := by
      by_cases hOn : ∃ x : Fin (p * r) → F2, A = outerProduct x v.1
      · obtain ⟨x, hxA⟩ := hOn
        have hx : x ≠ 0 := by
          intro hzero
          subst x
          apply hSegre
          left
          calc
            A = outerProduct 0 v.1 := hxA
            _ = 0 := by
              ext i j
              simp [outerProduct]
        have hxNotPair : ¬IsTensorPairVector x := by
          intro hxPair
          obtain ⟨a', b', hab⟩ := hxPair
          apply hSegre
          right
          exact ⟨a', b', v, hxA.trans (congrArg (fun y => outerProduct y v.1) hab)⟩
        rw [hxA]
        exact (matrixFourierCoeff_comp_columnReadout v
          (columnBranchGate (tensorPairVector a.1 b.1) sigma
            (fun z => (psi z : ℝ))) x).trans (hsupport x hx hxNotPair)
      · exact matrixFourierCoeff_comp_columnReadout_eq_zero_of_not_ruling
          v.1 (columnBranchGate (tensorPairVector a.1 b.1) sigma
            (fun z => (psi z : ℝ))) A (by
              intro x hAx
              exact hOn ⟨x, hAx⟩)
    rw [hrow, hcolumn]
    norm_num

/-- **Decomposable mixed-cross cleaning.**

For fixed `p, r` there is `γ > 0`, independent of `q`, such that every mixed cross with
decomposable row direction and Segre-restricted tail below `γ` has restricted tail zero. -/
theorem exists_segreRestrictedTail_gap_decomposable_mixedCross (p r : ℕ) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ {q : ℕ} (a : NonzeroVector p) (b : NonzeroVector r)
        (v : NonzeroVector q) (sigma : F2) (phi : (Fin q → F2) → Sign)
        (psi : (Fin (p * r) → F2) → Sign),
        segreRestrictedTail
            (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
              (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) < gamma →
          segreRestrictedTail
            (fun M => (Cross.mixedCross (tensorPairVector a.1 b.1) v.1
              (tensorPairVector_ne_zero a b) v.2 sigma phi psi M : ℝ)) = 0 := by
  let X := Fin (p * r) → F2
  let Label := X → Sign
  obtain ⟨gamma, hgamma, hgap⟩ := exists_uniform_sq_gap_of_finite
    (alpha := X × F2 × Label × X)
    (fun data => vectorFourierCoeff
      (columnBranchGate data.1 data.2.1
        (fun z => (data.2.2.1 z : ℝ))) data.2.2.2)
  refine ⟨gamma, hgamma, ?_⟩
  intro q a b v sigma phi psi htail
  apply segreRestrictedTail_decomposable_mixedCross_eq_zero_of_columnBranch
  intro x hx hnot
  by_contra hcoeff
  have hlower := hgap (tensorPairVector a.1 b.1, sigma, psi, x) hcoeff
  have hupper :=
    vectorFourierCoeff_columnBranchGate_sq_le_segreRestrictedTail_mixedCross
      a b v sigma phi psi ⟨x, hx⟩ hnot
  linarith

/-- For `u ≠ 0`, the map `w ↦ u wᵀ` is injective. -/
theorem outerProduct_left_injective_of_ne_zero {p q : ℕ}
    (u : Fin p → F2) (hu : u ≠ 0) :
    Function.Injective (fun w : Fin q → F2 => outerProduct u w) := by
  obtain ⟨i, hui⟩ := exists_apply_eq_one_of_ne_zero hu
  intro w w' houter
  funext j
  have hij := congrFun (congrFun houter i) j
  simpa [outerProduct, hui] using hij

/-- A nonzero outer product with nondecomposable left factor is a forbidden
Segre frequency. -/
theorem not_isSegreRankOneMatrixFrequency_outerProduct_of_not_tensorPair
    {p r q : ℕ} (u : NonzeroVector (p * r)) (w : NonzeroVector q)
    (hnot : ¬IsTensorPairVector u.1) :
    ¬IsSegreRankOneMatrixFrequency (outerProduct u.1 w.1) := by
  rintro (hzero | ⟨a, b, c, houter⟩)
  · exact outerProduct_ne_zero u.2 w.2 hzero
  · have hfactors := (outerProduct_eq_outerProduct_iff
        u.2 (tensorPairVector_ne_zero a b) w.2 c.2).1 houter
    exact hnot ⟨a, b, hfactors.1⟩

/-- The squared Fourier mass of `F` on `F₂^q` away from the frequencies `0` and `v`. -/
def rowBranchOffSharedTail {q : ℕ} (v : Fin q → F2)
    (F : (Fin q → F2) → ℝ) : ℝ :=
  ∑ w : Fin q → F2 with w ≠ 0 ∧ w ≠ v, (vectorFourierCoeff F w) ^ 2

/-- The orthogonal projection of `F` onto the span of the constant character and the character
indexed by `v`. -/
def twoFrequencyVectorProjection {q : ℕ} (v : Fin q → F2)
    (F : (Fin q → F2) → ℝ) (z : Fin q → F2) : ℝ :=
  vectorFourierCoeff F 0 + vectorFourierCoeff F v *
    Grassmann.f2Sign (dotProduct v z)

/-- Vector Fourier coefficients commute with subtraction. -/
theorem vectorFourierCoeff_sub {q : ℕ} (F H : (Fin q → F2) → ℝ)
    (w : Fin q → F2) :
    vectorFourierCoeff (fun z => F z - H z) w =
      vectorFourierCoeff F w - vectorFourierCoeff H w := by
  unfold vectorFourierCoeff Boolean.fourierCoeff
  rw [show (fun z => (F z - H z) *
      Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) w z) =
      fun z => F z *
        Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) w z -
        H z * Boolean.chi
          (UniqueGames.dotPairing (ι := Fin q)) w z by
    funext z
    ring]
  exact Probability.avg_sub _ _

/-- Parseval's identity on `F₂^q` for `vectorFourierCoeff`. -/
theorem vectorFourier_parseval {q : ℕ} (F : (Fin q → F2) → ℝ) :
    Probability.avg (fun z => F z ^ 2) =
      ∑ w : Fin q → F2, (vectorFourierCoeff F w) ^ 2 := by
  calc
    Probability.avg (fun z => F z ^ 2) = Boolean.l2sq F := by
      unfold Boolean.l2sq Boolean.ip
      apply Probability.avg_eq_of_const
      intro z
      ring
    _ = ∑ w : Fin q → F2, (vectorFourierCoeff F w) ^ 2 := by
      simpa only [vectorFourierCoeff] using
        (Boolean.parseval
          (B := UniqueGames.dotPairing (ι := Fin q))
          UniqueGames.dotPairing_flip_nondegenerate F)

/-- The two-frequency projection retains precisely the Fourier coefficients
at zero and at its nonzero direction. -/
theorem vectorFourierCoeff_twoFrequencyVectorProjection {q : ℕ}
    (v : NonzeroVector q) (F : (Fin q → F2) → ℝ) (w : Fin q → F2) :
    vectorFourierCoeff (twoFrequencyVectorProjection v.1 F) w =
      if w = 0 then vectorFourierCoeff F 0
      else if w = v.1 then vectorFourierCoeff F v.1 else 0 := by
  unfold vectorFourierCoeff
  unfold Boolean.fourierCoeff
  rw [show (fun z =>
      twoFrequencyVectorProjection v.1 F z *
        Boolean.chi
          (UniqueGames.dotPairing (ι := Fin q)) w z) =
      fun z =>
        Boolean.fourierCoeff
            (B := UniqueGames.dotPairing (ι := Fin q)) F 0 *
          Grassmann.f2Sign (dotProduct w z) +
        Boolean.fourierCoeff
            (B := UniqueGames.dotPairing (ι := Fin q)) F v.1 *
          (Grassmann.f2Sign (dotProduct v.1 z) *
            Grassmann.f2Sign (dotProduct w z)) by
    funext z
    have hchi : Boolean.chi
        (UniqueGames.dotPairing (ι := Fin q)) w z =
        Grassmann.f2Sign (dotProduct w z) := rfl
    rw [hchi]
    simp only [twoFrequencyVectorProjection, vectorFourierCoeff]
    ring]
  unfold Boolean.avg
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
  by_cases hwzero : w = 0
  · subst w
    rw [ite_eq_left rfl]
    rw [show Probability.avg (fun z : Fin q → F2 =>
        Grassmann.f2Sign (dotProduct 0 z)) = 1 by
      rw [show (fun z : Fin q → F2 =>
          Grassmann.f2Sign (dotProduct 0 z)) = fun _ => 1 by
        funext z
        simp [dotProduct]]
      exact Probability.avg_const 1]
    rw [show (fun z : Fin q → F2 =>
        Grassmann.f2Sign (dotProduct v.1 z) *
          Grassmann.f2Sign (dotProduct 0 z)) =
        fun z => Grassmann.f2Sign (dotProduct v.1 z) by
      funext z
      simp [dotProduct]]
    rw [avg_f2Sign_dotProduct_eq_zero v.1 v.2, mul_zero, add_zero,
      mul_one]
    rfl
  · rw [ite_eq_right hwzero]
    rw [avg_f2Sign_dotProduct_eq_zero w hwzero, mul_zero, zero_add]
    by_cases hwv : w = v.1
    · subst w
      rw [ite_eq_left rfl]
      rw [show (fun z : Fin q → F2 =>
          Grassmann.f2Sign (dotProduct v.1 z) *
            Grassmann.f2Sign (dotProduct v.1 z)) =
          fun _ => 1 by
        funext z
        simpa only [pow_two] using
          Grassmann.f2Sign_sq (dotProduct v.1 z)]
      rw [Probability.avg_const, mul_one]
      rfl
    · rw [ite_eq_right hwv]
      have hvw : v.1 ≠ w := Ne.symm hwv
      have hsum : v.1 + w ≠ 0 := by
        intro hzero
        apply hvw
        funext i
        have hi := congrFun hzero i
        change v.1 i + w i = 0 at hi
        exact (f2_add_eq_zero_iff_eq _ _).mp hi
      have hchars : (fun z : Fin q → F2 =>
          Grassmann.f2Sign (dotProduct v.1 z) *
            Grassmann.f2Sign (dotProduct w z)) =
          fun z => Grassmann.f2Sign
            (dotProduct (v.1 + w) z) := by
        funext z
        rw [← Grassmann.f2Sign_add]
        congr 1
        rw [dotProduct_comm (v.1 + w) z, dotProduct_add,
          dotProduct_comm z v.1, dotProduct_comm z w]
      rw [hchars, avg_f2Sign_dotProduct_eq_zero (v.1 + w) hsum,
        mul_zero]

/-- The mean-square error of the two-frequency projection is `rowBranchOffSharedTail`. -/
theorem avg_sq_sub_twoFrequencyVectorProjection_eq_rowBranchOffSharedTail
    {q : ℕ} (v : NonzeroVector q) (F : (Fin q → F2) → ℝ) :
    Probability.avg (fun z => (F z - twoFrequencyVectorProjection v.1 F z) ^ 2) =
      rowBranchOffSharedTail v.1 F := by
  rw [vectorFourier_parseval]
  unfold rowBranchOffSharedTail
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  rw [vectorFourierCoeff_sub,
    vectorFourierCoeff_twoFrequencyVectorProjection v F w]
  by_cases hwzero : w = 0
  · subst w
    simp
  · by_cases hwv : w = v.1
    · subst w
      simp [v.2]
    · simp [hwzero, hwv]

/-- For a mixed cross with row direction `u` and column direction `v`, the Fourier coefficient at
`u wᵀ` with `w ∉ {0, v}` is the Fourier coefficient of the zero-extended row branch at `w`. -/
theorem matrixFourierCoeff_nondecomposable_mixedCross_outerProduct_eq_rowBranchGate
    {p r q : ℕ} (u : NonzeroVector (p * r))
    (v : NonzeroVector q) (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign) (w : NonzeroVector q)
    (hwv : w.1 ≠ v.1) :
    matrixFourierCoeff
        (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ))
        (outerProduct u.1 w.1) =
      vectorFourierCoeff
        (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) w.1 := by
  have hsplit : (fun M : MatrixSpace (p * r) q =>
      (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ)) =
      fun M =>
        rowBranchGate v.1 sigma (fun z => (phi z : ℝ)) (rowReadout u.1 M) +
          columnBranchGate u.1 sigma (fun z => (psi z : ℝ))
            (columnReadout M v.1) := by
    funext M
    exact mixedCross_eq_rowBranchGate_add_columnBranchGate
      u.1 v.1 u.2 v.2 sigma phi psi M
  rw [hsplit, matrixFourierCoeff_add]
  have hcolumn : matrixFourierCoeff
      (fun M : MatrixSpace (p * r) q =>
        columnBranchGate u.1 sigma (fun z => (psi z : ℝ))
          (columnReadout M v.1)) (outerProduct u.1 w.1) = 0 := by
    exact matrixFourierCoeff_comp_columnReadout_eq_zero_of_not_ruling
      v.1 (columnBranchGate u.1 sigma (fun z => (psi z : ℝ)))
      (outerProduct u.1 w.1) (by
        intro x houter
        by_cases hx : x = 0
        · subst x
          apply outerProduct_ne_zero u.2 w.2
          calc
            outerProduct u.1 w.1 = outerProduct 0 v.1 := houter
            _ = 0 := by
              ext i j
              simp [outerProduct]
        · have hfactors :=
            (outerProduct_eq_outerProduct_iff u.2 hx w.2 v.2).1 houter
          exact hwv hfactors.2)
  rw [hcolumn, add_zero]
  exact matrixFourierCoeff_comp_rowReadout u
    (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) w.1

/-- **Row-side spectral reduction.**

For a mixed cross with nondecomposable row direction, the row-branch Fourier mass away from the
frequencies `0` and `v` is at most the Segre-restricted tail. -/
theorem rowBranchOffSharedTail_le_segreRestrictedTail_nondecomposable_mixedCross
    {p r q : ℕ} (u : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector u.1) (v : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin (p * r) → F2) → Sign) :
    rowBranchOffSharedTail v.1
        (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) ≤
      segreRestrictedTail
        (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ)) := by
  classical
  let S : Finset (Fin q → F2) := Finset.univ.filter (fun w => w ≠ 0 ∧ w ≠ v.1)
  let embed : (Fin q → F2) → MatrixSpace (p * r) q :=
    fun w => outerProduct u.1 w
  have hinjective : Function.Injective embed :=
    outerProduct_left_injective_of_ne_zero u.1 u.2
  unfold rowBranchOffSharedTail segreRestrictedTail
  change (∑ w ∈ S,
      (vectorFourierCoeff
        (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) w) ^ 2) ≤ _
  calc
    (∑ w ∈ S,
        (vectorFourierCoeff
          (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) w) ^ 2) =
        ∑ w ∈ S, (matrixFourierCoeff
          (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ))
          (embed w)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro w hw
      have hwS := Finset.mem_filter.mp hw |>.2
      rw [matrixFourierCoeff_nondecomposable_mixedCross_outerProduct_eq_rowBranchGate
        u v sigma phi psi ⟨w, hwS.1⟩ hwS.2]
    _ = ∑ A ∈ S.image embed, (matrixFourierCoeff
          (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ))
          A) ^ 2 := by
      rw [Finset.sum_image hinjective.injOn]
    _ ≤ ∑ A : MatrixSpace (p * r) q,
        if IsSegreRankOneMatrixFrequency A then 0
        else (matrixFourierCoeff
          (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ))
          A) ^ 2 := by
      rw [show (∑ A : MatrixSpace (p * r) q,
          if IsSegreRankOneMatrixFrequency A then 0
          else (matrixFourierCoeff
            (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ))
            A) ^ 2) =
          ∑ A : MatrixSpace (p * r) q with ¬IsSegreRankOneMatrixFrequency A,
            (matrixFourierCoeff
              (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ))
              A) ^ 2 by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro A _
        by_cases hA : IsSegreRankOneMatrixFrequency A <;> simp [hA]]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A hA
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hA
        have hwS := Finset.mem_filter.mp hw |>.2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,
          not_isSegreRankOneMatrixFrequency_outerProduct_of_not_tensorPair
            u ⟨w, hwS.1⟩ hnot⟩
      · intro A _ _
        exact sq_nonneg _

/-- The real column profile obtained by moving the constant and `v`-frequency Fourier modes of the
row branch of a mixed cross into its column branch. -/
def mixedCrossAbsorbedColumnProfile {p q : ℕ} (u : Fin p → F2)
    (v : Fin q → F2) (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin p → F2) → Sign) (x : Fin p → F2) : ℝ :=
  let rowGate := rowBranchGate v sigma (fun z => (phi z : ℝ))
  vectorFourierCoeff rowGate 0 + vectorFourierCoeff rowGate v *
      Grassmann.f2Sign (dotProduct u x) +
    columnBranchGate u sigma (fun z => (psi z : ℝ)) x

/-- The mean-square distance between a mixed cross and its absorbed column profile (read through
the column readout) is the off-shared row-branch tail `rowBranchOffSharedTail`. -/
theorem avg_sq_mixedCross_sub_absorbedColumnProfile_eq_rowBranchOffSharedTail
    {p q : ℕ} (u : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin p → F2) → Sign) :
    Probability.avg (fun M : MatrixSpace p q =>
        ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ) -
          mixedCrossAbsorbedColumnProfile u.1 v.1 sigma phi psi
            (columnReadout M v.1)) ^ 2) =
      rowBranchOffSharedTail v.1
        (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) := by
  let rowGate : (Fin q → F2) → ℝ :=
    rowBranchGate v.1 sigma (fun z => (phi z : ℝ))
  have herror : (fun M : MatrixSpace p q =>
      ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ) -
        mixedCrossAbsorbedColumnProfile u.1 v.1 sigma phi psi
          (columnReadout M v.1)) ^ 2) =
      fun M => (rowGate (rowReadout u.1 M) -
        twoFrequencyVectorProjection v.1 rowGate (rowReadout u.1 M)) ^ 2 := by
    funext M
    rw [mixedCross_eq_rowBranchGate_add_columnBranchGate]
    have hdot := dotProduct_rowReadout_eq_dotProduct_columnReadout
      u.1 v.1 M
    simp only [mixedCrossAbsorbedColumnProfile,
      twoFrequencyVectorProjection]
    change ((rowGate (rowReadout u.1 M) +
        columnBranchGate u.1 sigma (fun z => (psi z : ℝ))
          (columnReadout M v.1)) -
      (vectorFourierCoeff rowGate 0 + vectorFourierCoeff rowGate v.1 *
          Grassmann.f2Sign
            (dotProduct u.1 (columnReadout M v.1)) +
        columnBranchGate u.1 sigma (fun z => (psi z : ℝ))
          (columnReadout M v.1))) ^ 2 = _
    rw [← hdot]
    ring
  rw [herror]
  calc
    Probability.avg (fun M : MatrixSpace p q =>
        (rowGate (rowReadout u.1 M) -
          twoFrequencyVectorProjection v.1 rowGate (rowReadout u.1 M)) ^ 2) =
        Probability.avg (fun z : Fin q → F2 =>
          (rowGate z - twoFrequencyVectorProjection v.1 rowGate z) ^ 2) :=
      avg_comp_nonzeroRowReadout u
        (fun z => (rowGate z - twoFrequencyVectorProjection v.1 rowGate z) ^ 2)
    _ = rowBranchOffSharedTail v.1
        (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) := by
      exact avg_sq_sub_twoFrequencyVectorProjection_eq_rowBranchOffSharedTail
        v rowGate

/-- **Quantitative nondecomposable mixed cleanup.**

A mixed cross whose flattened row direction is nondecomposable is within Hamming distance of its
Segre-restricted tail from a function of the column readout `M v`. -/
theorem exists_columnSketch_hammingDistance_le_segreRestrictedTail_of_not_tensorPair
    {p r q : ℕ} (u : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector u.1) (v : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign) :
    ∃ psi' : (Fin (p * r) → F2) → Sign,
      hammingDistance
          (fun M => Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M)
          (fun M => psi' (columnReadout M v.1)) ≤
        segreRestrictedTail
          (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ)) := by
  let Q : (Fin (p * r) → F2) → ℝ :=
    mixedCrossAbsorbedColumnProfile u.1 v.1 sigma phi psi
  let psi' : (Fin (p * r) → F2) → Sign := fun x => roundSign (Q x)
  refine ⟨psi', ?_⟩
  calc
    hammingDistance
        (fun M => Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M)
        (fun M => psi' (columnReadout M v.1)) ≤
        Probability.avg (fun M : MatrixSpace (p * r) q =>
          ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ) -
            Q (columnReadout M v.1)) ^ 2) := by
      exact hammingDistance_roundSign_le_avg_sq_sub
        (fun M => Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M)
        (fun M => Q (columnReadout M v.1))
    _ = rowBranchOffSharedTail v.1
        (rowBranchGate v.1 sigma (fun z => (phi z : ℝ))) := by
      exact avg_sq_mixedCross_sub_absorbedColumnProfile_eq_rowBranchOffSharedTail
        u v sigma phi psi
    _ ≤ segreRestrictedTail
        (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M : ℝ)) :=
      rowBranchOffSharedTail_le_segreRestrictedTail_nondecomposable_mixedCross
        u hnot v sigma phi psi

/-- **Nondecomposable mixed cleanup, exact form.**

For fixed `p, r` there is `γ > 0`, independent of `q`, such that a mixed cross with
nondecomposable row direction and Segre-restricted tail below `γ` is within Hamming distance of its
tail from a column sketch whose restricted tail is zero. -/
theorem exists_segreRestrictedTail_gap_nondecomposable_mixedCross (p r : ℕ) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ {q : ℕ} (u : NonzeroVector (p * r)),
        (¬IsTensorPairVector u.1) →
        ∀ (v : NonzeroVector q) (sigma : F2)
          (phi : (Fin q → F2) → Sign)
          (psi : (Fin (p * r) → F2) → Sign),
          segreRestrictedTail
              (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2
                sigma phi psi M : ℝ)) < gamma →
            ∃ psi' : (Fin (p * r) → F2) → Sign,
              hammingDistance
                  (fun M => Cross.mixedCross u.1 v.1 u.2 v.2
                    sigma phi psi M)
                  (fun M => Cross.columnSketch v.1 psi' M) ≤
                segreRestrictedTail
                  (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2
                    sigma phi psi M : ℝ)) ∧
              segreRestrictedTail
                  (fun M => (Cross.columnSketch v.1 psi' M : ℝ)) = 0 := by
  obtain ⟨columnGamma, hcolumnGamma, hcolumnGap⟩ :=
    exists_segreRestrictedTail_gap_columnSketch p r
  refine ⟨columnGamma / 10, by positivity, ?_⟩
  intro q u hnot v sigma phi psi htail
  obtain ⟨psi', hdistance⟩ :=
    exists_columnSketch_hammingDistance_le_segreRestrictedTail_of_not_tensorPair
      u hnot v sigma phi psi
  change hammingDistance
      (fun M => Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M)
      (fun M => Cross.columnSketch v.1 psi' M) ≤
    segreRestrictedTail
      (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2
        sigma phi psi M : ℝ)) at hdistance
  refine ⟨psi', hdistance, ?_⟩
  have htransfer :=
    segreRestrictedTail_sign_le_two_mul_add_eight_mul_hammingDistance
      (fun M => Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M)
      (fun M => Cross.columnSketch v.1 psi' M)
  have hcolumnTail :
      segreRestrictedTail
          (fun M => (Cross.columnSketch v.1 psi' M : ℝ)) ≤
        10 * segreRestrictedTail
          (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2
            sigma phi psi M : ℝ)) := by
    calc
      segreRestrictedTail
          (fun M => (Cross.columnSketch v.1 psi' M : ℝ)) ≤
          2 * segreRestrictedTail
            (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2
              sigma phi psi M : ℝ)) +
            8 * hammingDistance
              (fun M => Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi M)
              (fun M => Cross.columnSketch v.1 psi' M) := htransfer
      _ ≤ 10 * segreRestrictedTail
          (fun M => (Cross.mixedCross u.1 v.1 u.2 v.2
            sigma phi psi M : ℝ)) := by
        nlinarith
  apply hcolumnGap v psi'
  nlinarith

/-- Constant functions have zero Segre-restricted tail. -/
theorem segreRestrictedTail_const_eq_zero {p r q : ℕ} (c : ℝ) :
    segreRestrictedTail (fun _ : MatrixSpace (p * r) q => c) = 0 := by
  classical
  unfold segreRestrictedTail
  apply Finset.sum_eq_zero
  intro A _
  by_cases hA : IsSegreRankOneMatrixFrequency A
  · rw [ite_eq_left hA]
  · rw [ite_eq_right hA]
    have hzeroA : (0 : MatrixSpace (p * r) q) ≠ A := by
      intro hzero
      apply hA
      exact Or.inl hzero.symm
    rw [show (fun _ : MatrixSpace (p * r) q => c) =
        fun M => c * matrixCharacter 0 M by
      funext M
      simp]
    rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character,
      ite_eq_right hzeroA, mul_zero]
    norm_num

/-- The Segre-restricted tail is nonnegative. -/
theorem segreRestrictedTail_nonneg {p r q : ℕ}
    (F : MatrixSpace (p * r) q → ℝ) : 0 ≤ segreRestrictedTail F := by
  classical
  unfold segreRestrictedTail
  apply Finset.sum_nonneg
  intro A _
  by_cases hA : IsSegreRankOneMatrixFrequency A
  · rw [ite_eq_left hA]
  · rw [ite_eq_right hA]
    exact sq_nonneg _

/-- **Cleanup of generalized crosses.**

For fixed `p, r` there is `γ > 0`, independent of `q`, such that every generalized cross on
`F₂^{(p·r)×q}` with Segre-restricted tail below `γ` is within Hamming distance of its tail from a
generalized cross with restricted tail zero. -/
theorem exists_segreRestrictedTail_cleanup_cross (p r : ℕ) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ {q : ℕ} (G : Cross (p * r) q),
        segreRestrictedTail (fun M => (G M : ℝ)) < gamma →
          ∃ H : Cross (p * r) q,
            hammingDistance (fun M => G M) (fun M => H M) ≤
                segreRestrictedTail (fun M => (G M : ℝ)) ∧
              segreRestrictedTail (fun M => (H M : ℝ)) = 0 := by
  obtain ⟨columnGamma, hcolumnGamma, hcolumnGap⟩ :=
    exists_segreRestrictedTail_gap_columnSketch p r
  obtain ⟨mixedGamma, hmixedGamma, hmixedGap⟩ :=
    exists_segreRestrictedTail_gap_decomposable_mixedCross p r
  obtain ⟨absorbedGamma, habsorbedGamma, habsorbedGap⟩ :=
    exists_segreRestrictedTail_gap_nondecomposable_mixedCross p r
  let gamma := min columnGamma (min mixedGamma absorbedGamma)
  have hgamma : 0 < gamma := by
    exact lt_min hcolumnGamma (lt_min hmixedGamma habsorbedGamma)
  refine ⟨gamma, hgamma, ?_⟩
  intro q G htail
  cases G with
  | rowSketch u phi =>
      by_cases hu : u = 0
      · subst u
        refine ⟨Cross.rowSketch 0 phi, ?_, ?_⟩
        · rw [hammingDistance_self]
          exact segreRestrictedTail_nonneg _
        · rw [show (fun M : MatrixSpace (p * r) q =>
              (Cross.rowSketch 0 phi M : ℝ)) = fun _ => (phi 0 : ℝ) by
            funext M
            simp [rowReadout]]
          exact segreRestrictedTail_const_eq_zero (phi 0 : ℝ)
      · let u' : NonzeroVector (p * r) := ⟨u, hu⟩
        by_cases hpair : IsTensorPairVector u
        · obtain ⟨a, b, hab⟩ := hpair
          refine ⟨Cross.rowSketch u phi, ?_, ?_⟩
          · rw [hammingDistance_self]
            exact segreRestrictedTail_nonneg _
          subst u
          exact segreRestrictedTail_rowSketch_tensorPair_eq_zero a b phi
        · obtain ⟨s, hs⟩ :=
            exists_constant_hammingDistance_le_segreRestrictedTail_of_rowSketch_not_tensorPair
              u' hpair phi
          let H : Cross (p * r) q := Cross.rowSketch 0 (fun _ => s)
          refine ⟨H, ?_, ?_⟩
          · exact hs
          · rw [show (fun M : MatrixSpace (p * r) q => (H M : ℝ)) =
                fun _ => (s : ℝ) by
              funext M
              rfl]
            exact segreRestrictedTail_const_eq_zero (s : ℝ)
  | columnSketch v psi =>
      by_cases hv : v = 0
      · subst v
        refine ⟨Cross.columnSketch 0 psi, ?_, ?_⟩
        · rw [hammingDistance_self]
          exact segreRestrictedTail_nonneg _
        rw [show (fun M : MatrixSpace (p * r) q =>
              (Cross.columnSketch 0 psi M : ℝ)) = fun _ => (psi 0 : ℝ) by
            funext M
            simp [columnReadout]]
        exact segreRestrictedTail_const_eq_zero (psi 0 : ℝ)
      · let v' : NonzeroVector q := ⟨v, hv⟩
        refine ⟨Cross.columnSketch v psi, ?_, ?_⟩
        · rw [hammingDistance_self]
          exact segreRestrictedTail_nonneg _
        apply hcolumnGap v' psi
        exact htail.trans_le (min_le_left _ _)
  | mixedCross u v hu hv sigma phi psi =>
      let u' : NonzeroVector (p * r) := ⟨u, hu⟩
      let v' : NonzeroVector q := ⟨v, hv⟩
      by_cases hpair : IsTensorPairVector u
      · obtain ⟨a, b, hab⟩ := hpair
        refine ⟨Cross.mixedCross u v hu hv sigma phi psi, ?_, ?_⟩
        · rw [hammingDistance_self]
          exact segreRestrictedTail_nonneg _
        subst u
        apply hmixedGap a b v' sigma phi psi
        exact htail.trans_le ((min_le_right columnGamma _).trans
          (min_le_left mixedGamma absorbedGamma))
      · obtain ⟨psi', hdistance, hzero⟩ :=
          habsorbedGap u' hpair v' sigma phi psi
            (htail.trans_le ((min_le_right columnGamma _).trans
              (min_le_right mixedGamma absorbedGamma)))
        exact ⟨Cross.columnSketch v psi', hdistance, hzero⟩

/-- **Restricted-ruling theorem, first reduction.**

If the non-pure tensor tail of `g` is at most `ε`, a nearest generalized cross `G` to the
flattening of `g` is within the fixed-width modulus `fixedWidthGeneralizedCrossModulus (p·r) ε` of
it, and has Segre-restricted tail at most `2ε + 8 · fixedWidthGeneralizedCrossModulus (p·r) ε`. -/
theorem exists_flattenedCross_with_segreRestrictedTail_le
    {p r q : ℕ} (g : TensorSpace p r q → Sign)
    (epsilon : ℝ)
    (htail : tensorNonPureTail (fun T => (g T : ℝ)) ≤ epsilon) :
    ∃ G : Cross (p * r) q,
      hammingDistance
          (fun M => g ((tensorFlattenUV p r q).symm M)) (fun M => G M) ≤
        fixedWidthGeneralizedCrossModulus (p * r) epsilon ∧
      segreRestrictedTail (fun M => (G M : ℝ)) ≤
        2 * epsilon +
          8 * fixedWidthGeneralizedCrossModulus (p * r) epsilon := by
  let flatg : MatrixSpace (p * r) q → Sign :=
    fun M => g ((tensorFlattenUV p r q).symm M)
  have hmatrixTail : highRankTail (fun M => (flatg M : ℝ)) ≤ epsilon := by
    exact (highRankTail_flattenUV_le_tensorNonPureTail
      (fun T => (g T : ℝ))).trans htail
  obtain ⟨G, hG⟩ := exists_cross_realizing_generalizedCrossDistance flatg
  have hdistance : hammingDistance flatg (fun M => G M) ≤
      fixedWidthGeneralizedCrossModulus (p * r) epsilon := by
    rw [hG]
    exact generalizedCrossDistance_le_fixedWidthGeneralizedCrossModulus
      (p * r) q flatg epsilon hmatrixTail
  refine ⟨G, hdistance, ?_⟩
  calc
    segreRestrictedTail (fun M => (G M : ℝ)) ≤
        2 * segreRestrictedTail (fun M => (flatg M : ℝ)) +
          8 * hammingDistance flatg (fun M => G M) :=
      segreRestrictedTail_sign_le_two_mul_add_eight_mul_hammingDistance
        flatg (fun M => G M)
    _ = 2 * tensorNonPureTail (fun T => (g T : ℝ)) +
        8 * hammingDistance flatg (fun M => G M) := by
      rw [← segreRestrictedTail_flattenUV_eq_tensorNonPureTail
        (fun T => (g T : ℝ))]
    _ ≤ 2 * epsilon +
        8 * fixedWidthGeneralizedCrossModulus (p * r) epsilon := by
      gcongr

/-- **Quantitative restricted-ruling theorem.**

For `p, r ≥ 1` there is `η > 0` such that for every `q`, every sign function `g` on `F₂^{p×r×q}` and
every `0 ≤ ε < η` with non-pure tensor tail at most `ε`, there is a generalized cross `H` on
`F₂^{(p·r)×q}` with zero Segre-restricted tail and Hamming distance from the flattening of `g` at
most `2ε + 9 · fixedWidthGeneralizedCrossModulus (p·r) ε`. -/
theorem robustTensorRestrictedRuling
    (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {q : ℕ} (g : TensorSpace p r q → Sign) (epsilon : ℝ),
        0 ≤ epsilon → epsilon < eta →
        tensorNonPureTail (fun T => (g T : ℝ)) ≤ epsilon →
          ∃ H : Cross (p * r) q,
            hammingDistance
                (fun M => g ((tensorFlattenUV p r q).symm M))
                (fun M => H M) ≤
              2 * epsilon +
                9 * fixedWidthGeneralizedCrossModulus (p * r) epsilon ∧
            segreRestrictedTail (fun M => (H M : ℝ)) = 0 := by
  obtain ⟨gamma, hgamma, hcleanup⟩ :=
    exists_segreRestrictedTail_cleanup_cross p r
  have hpr : 1 ≤ p * r := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.ne_zero_of_lt hp) (Nat.ne_zero_of_lt hr))
  obtain ⟨modulusEta, hmodulusEta, hmodulus⟩ :=
    exists_fixedWidthGeneralizedCrossModulus_threshold
      (p * r) hpr (gamma / 16) (by positivity)
  let eta := min modulusEta (gamma / 4)
  have heta : 0 < eta := lt_min hmodulusEta (by positivity)
  refine ⟨eta, heta, ?_⟩
  intro q g epsilon hepsilon hsmall htail
  have hepsilonModulus : epsilon < modulusEta :=
    hsmall.trans_le (min_le_left _ _)
  have hepsilonGamma : epsilon < gamma / 4 :=
    hsmall.trans_le (min_le_right _ _)
  have hmodulusSmall :
      fixedWidthGeneralizedCrossModulus (p * r) epsilon < gamma / 16 :=
    hmodulus epsilon hepsilon hepsilonModulus
  obtain ⟨G, hdistanceG, htailG⟩ :=
    exists_flattenedCross_with_segreRestrictedTail_le g epsilon htail
  have htailGSmall : segreRestrictedTail (fun M => (G M : ℝ)) < gamma :=
    htailG.trans_lt (by nlinarith)
  obtain ⟨H, hdistanceH, htailH⟩ := hcleanup G htailGSmall
  refine ⟨H, ?_, htailH⟩
  calc
    hammingDistance
        (fun M => g ((tensorFlattenUV p r q).symm M))
        (fun M => H M) ≤
        hammingDistance
            (fun M => g ((tensorFlattenUV p r q).symm M))
            (fun M => G M) +
          hammingDistance (fun M => G M) (fun M => H M) :=
      hammingDistance_triangle _ _ _
    _ ≤ fixedWidthGeneralizedCrossModulus (p * r) epsilon +
        segreRestrictedTail (fun M => (G M : ℝ)) :=
      add_le_add hdistanceG hdistanceH
    _ ≤ 2 * epsilon +
        9 * fixedWidthGeneralizedCrossModulus (p * r) epsilon := by
      nlinarith

end
end Grassmann.BilinearForms
