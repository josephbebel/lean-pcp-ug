import Grassmann.BilinearForms.Fano.ConditionalOverlap
import Grassmann.BilinearForms.PhaseKernel.StableTwoSet

/-!
# Rounding the decoded Fano conditional profiles

The decoded conditional overlap profile at each of the seven points `x` of the Fano plane (the
profile of a reference plane through `x`, see `fanoDecodedConditionalOverlapProfile`) takes values
in `[-1,1]`, so rounding it to signs (`roundSign`) gives a sign function of the row readout, the
rounded overlap sketch `fanoRoundedConditionalOverlapSketch`.

The main theorems bound the plane-point squared error between the local conditional profiles and
the rounded sketches by `32` times the average Hamming distance from the local functions to a
common sign function `g`, plus twice the average polarization deficit (how far the decoded profiles
are from sign-valued). The deficit is in turn at most the conditional variance of the reference
plane's function along `x`, which gives
`fanoConditionalPlanePointRoundedError_le_commonAmbient_add_residual`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Every conditional overlap profile is bounded by one because it is an
average of sign values on a nonempty row-readout fiber. -/
theorem abs_fanoConditionalOverlapProfile_le_one {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x)
    (z : Fin q → F2) :
    |fanoConditionalOverlapProfile approx x n z| ≤ 1 := by
  let T₀ : MatrixSpace 3 q :=
    Classical.choose (rowReadoutLinear_surjective (q := q) x.2 z)
  have hT₀ : rowReadout x.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) x.2 z)
  let fiberPoint : {T : MatrixSpace 3 q // rowReadout x.1 T = z} := ⟨T₀, hT₀⟩
  let : Nonempty {T : MatrixSpace 3 q // rowReadout x.1 T = z} := ⟨fiberPoint⟩
  have hbounds := avg_signFunction_bounds
    (fun T : {T : MatrixSpace 3 q // rowReadout x.1 T = z} ↦ approx n.1 T.1)
  unfold fanoConditionalOverlapProfile conditionalRowAverage
  exact abs_le.mpr hbounds

/-- The decoded conditional profile also lies in `[-1,1]`. -/
theorem abs_fanoDecodedConditionalOverlapProfile_le_one {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) (z : Fin q → F2) :
    |fanoDecodedConditionalOverlapProfile approx x z| ≤ 1 := by
  unfold fanoDecodedConditionalOverlapProfile
  exact abs_fanoConditionalOverlapProfile_le_one approx x
    (fanoConditionalOverlapReferencePlane approx x) z

/-- The rounded overlap sketch at `x`: the sign rounding of the decoded conditional profile at
`x`, a sign function on `Fin q → F2`. -/
def fanoRoundedConditionalOverlapSketch {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) : FanoRowSketch q :=
  fun z ↦ roundSign (fanoDecodedConditionalOverlapProfile approx x z)

/-- The polarization deficit at `x`: the squared `L²` distance between the decoded profile at `x`
and its sign rounding. -/
def fanoConditionalPolarizationDeficit {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) : ℝ :=
  realL2DistanceSq (fanoDecodedConditionalOverlapProfile approx x)
    (fun z ↦ ((fanoRoundedConditionalOverlapSketch approx x z : Sign) : ℝ))

/-- The polarization deficit is nonnegative. -/
theorem fanoConditionalPolarizationDeficit_nonneg {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) :
    0 ≤ fanoConditionalPolarizationDeficit approx x := by
  unfold fanoConditionalPolarizationDeficit realL2DistanceSq
  apply Probability.avg_nonneg
  intro z
  positivity

/-- For a real number in `[-1,1]`, squared weak-sign rounding error is at
most its deficit from squared magnitude one. -/
theorem sq_roundSign_sub_le_one_sub_sq {r : ℝ} (hr : |r| ≤ 1) :
    (((roundSign r : Sign) : ℝ) - r) ^ 2 ≤ 1 - r ^ 2 := by
  by_cases hnonneg : 0 ≤ r
  · have hle : r ≤ 1 := le_trans (le_abs_self r) hr
    have hprod : r * (r - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr hle)
    simp [roundSign, hnonneg]
    nlinarith
  · have hneg : r < 0 := lt_of_not_ge hnonneg
    have hge : -1 ≤ r := by
      have hleNeg : -r ≤ 1 := by
        rw [← abs_of_neg hneg]
        exact hr
      linarith
    have hprod : r * (r + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith)
    simp [roundSign, hnonneg]
    nlinarith

/-- The polarization deficit at `x` is at most the average of `1 - P(z)²` over `z`, where `P` is
the decoded profile at `x`. -/
theorem fanoConditionalPolarizationDeficit_le_one_sub_sq {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) :
    fanoConditionalPolarizationDeficit approx x ≤
      Probability.avg (fun z : Fin q → F2 ↦
        1 - fanoDecodedConditionalOverlapProfile approx x z ^ 2) := by
  unfold fanoConditionalPolarizationDeficit realL2DistanceSq
    fanoRoundedConditionalOverlapSketch
  apply Probability.avg_le_avg
  intro z
  calc
    (fanoDecodedConditionalOverlapProfile approx x z -
        ((roundSign (fanoDecodedConditionalOverlapProfile approx x z) : Sign) : ℝ)) ^ 2 =
        (((roundSign (fanoDecodedConditionalOverlapProfile approx x z) : Sign) : ℝ) -
          fanoDecodedConditionalOverlapProfile approx x z) ^ 2 := by
      ring
    _ ≤ 1 - fanoDecodedConditionalOverlapProfile approx x z ^ 2 :=
      sq_roundSign_sub_le_one_sub_sq
        (abs_fanoDecodedConditionalOverlapProfile_le_one approx x z)

/-- Total conditional variance identity for a sign function: the residual
from its row conditional expectation is exactly one minus the squared norm
of that conditional profile. -/
theorem avg_sq_sub_conditionalRowAverage_comp_sign_eq_one_sub_avg_sq
    {p q : ℕ} (u : NonzeroVector p) (f : MatrixSpace p q → Sign) :
    Probability.avg (fun T : MatrixSpace p q ↦
      (((f T : Sign) : ℝ) -
        conditionalRowAverage u.1 (fun S ↦ ((f S : Sign) : ℝ))
          (rowReadout u.1 T)) ^ 2) =
      Probability.avg (fun z : Fin q → F2 ↦
        1 - conditionalRowAverage u.1 (fun T ↦ ((f T : Sign) : ℝ)) z ^ 2) := by
  let profile : (Fin q → F2) → ℝ :=
    conditionalRowAverage u.1 (fun T ↦ ((f T : Sign) : ℝ))
  have hsignSq : Probability.avg (fun T : MatrixSpace p q ↦ (((f T : Sign) : ℝ)) ^ 2) = 1 := by
    calc
      Probability.avg (fun T : MatrixSpace p q ↦ (((f T : Sign) : ℝ)) ^ 2) =
          Probability.avg (fun _ : MatrixSpace p q ↦ (1 : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro T
        rw [← sq_abs, Sign.abs_coe]
        norm_num
      _ = 1 := Probability.avg_const 1
  have hcross := avg_conditionalRowAverage_mul u
    (fun T ↦ ((f T : Sign) : ℝ)) profile
  change Probability.avg (fun z ↦ profile z * profile z) =
    Probability.avg (fun T ↦ ((f T : Sign) : ℝ) * profile (rowReadout u.1 T)) at hcross
  have hmulSq : Probability.avg (fun z ↦ profile z * profile z) =
      Probability.avg (fun z ↦ profile z ^ 2) := by
    apply Probability.avg_eq_of_const
    intro z
    ring
  have hlift := avg_comp_nonzeroRowReadout u (fun z ↦ profile z ^ 2)
  change Probability.avg (fun T : MatrixSpace p q ↦
      (((f T : Sign) : ℝ) - profile (rowReadout u.1 T)) ^ 2) =
    Probability.avg (fun z : Fin q → F2 ↦ 1 - profile z ^ 2)
  calc
    Probability.avg (fun T : MatrixSpace p q ↦
        (((f T : Sign) : ℝ) - profile (rowReadout u.1 T)) ^ 2) =
        Probability.avg (fun T : MatrixSpace p q ↦
          (((f T : Sign) : ℝ)) ^ 2 -
            2 * (((f T : Sign) : ℝ) * profile (rowReadout u.1 T)) +
              profile (rowReadout u.1 T) ^ 2) := by
      apply Probability.avg_eq_of_const
      intro T
      ring
    _ = Probability.avg (fun T : MatrixSpace p q ↦ (((f T : Sign) : ℝ)) ^ 2) -
        2 * Probability.avg (fun T : MatrixSpace p q ↦
          ((f T : Sign) : ℝ) * profile (rowReadout u.1 T)) +
        Probability.avg (fun T : MatrixSpace p q ↦ profile (rowReadout u.1 T) ^ 2) := by
      rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left]
    _ = 1 - 2 * Probability.avg (fun z : Fin q → F2 ↦ profile z ^ 2) +
        Probability.avg (fun z : Fin q → F2 ↦ profile z ^ 2) := by
      rw [hsignSq]
      rw [← hcross]
      rw [hmulSq]
      rw [hlift]
    _ = Probability.avg (fun z : Fin q → F2 ↦ 1 - profile z ^ 2) := by
      rw [Probability.avg_sub, Probability.avg_const]
      ring

/-- The function `T ↦ phi (uᵀ T)` has zero conditional variance along `u`. -/
theorem avg_sq_sub_conditionalRowAverage_comp_rowSketch_eq_zero
    {p q : ℕ} (u : NonzeroVector p) (phi : FanoRowSketch q) :
    Probability.avg (fun T : MatrixSpace p q ↦
      (((phi (rowReadout u.1 T) : Sign) : ℝ) -
        conditionalRowAverage u.1
          (fun S ↦ ((phi (rowReadout u.1 S) : Sign) : ℝ))
          (rowReadout u.1 T)) ^ 2) = 0 := by
  apply (Probability.avg_eq_zero_iff_of_nonneg _ (fun T ↦ sq_nonneg _)).mpr
  intro T
  have hsame := conditionalRowAverage_comp_rowReadout_same u
    (fun z ↦ ((phi z : Sign) : ℝ)) (rowReadout u.1 T)
  change conditionalRowAverage u.1
      (fun S ↦ ((phi (rowReadout u.1 S) : Sign) : ℝ)) (rowReadout u.1 T) =
    ((phi (rowReadout u.1 T) : Sign) : ℝ) at hsame
  rw [hsame]
  ring

/-- For a sign function `f` and any sign function `phi` of the row readout `uᵀ T`, the conditional
variance of `f` along `u` is at most `4` times the Hamming distance from `f` to
`T ↦ phi (uᵀ T)`. -/
theorem avg_sq_sub_conditionalRowAverage_comp_le_four_hamming_rowSketch
    {p q : ℕ} (u : NonzeroVector p) (f : MatrixSpace p q → Sign)
    (phi : FanoRowSketch q) :
    Probability.avg (fun T : MatrixSpace p q ↦
      (((f T : Sign) : ℝ) -
        conditionalRowAverage u.1 (fun S ↦ ((f S : Sign) : ℝ))
          (rowReadout u.1 T)) ^ 2) ≤
      4 * hammingDistance f (fun T ↦ phi (rowReadout u.1 T)) := by
  let profile : (Fin q → F2) → ℝ :=
    conditionalRowAverage u.1 (fun T ↦ ((f T : Sign) : ℝ))
  have hcross := avg_conditionalRowAverage_mul u
    (fun T ↦ ((f T : Sign) : ℝ)) (fun z ↦ ((phi z : Sign) : ℝ))
  change Probability.avg (fun z ↦ profile z * ((phi z : Sign) : ℝ)) =
    Probability.avg (fun T ↦
      ((f T : Sign) : ℝ) * ((phi (rowReadout u.1 T) : Sign) : ℝ)) at hcross
  rw [avg_sq_sub_conditionalRowAverage_comp_sign_eq_one_sub_avg_sq]
  calc
    Probability.avg (fun z : Fin q → F2 ↦ 1 - profile z ^ 2) ≤
        Probability.avg (fun z : Fin q → F2 ↦
          2 - 2 * profile z * ((phi z : Sign) : ℝ)) := by
      apply Probability.avg_le_avg
      intro z
      have hsignSq : (((phi z : Sign) : ℝ)) ^ 2 = 1 := by
        rw [← sq_abs, Sign.abs_coe]
        norm_num
      nlinarith [sq_nonneg (profile z - ((phi z : Sign) : ℝ))]
    _ = Probability.avg (fun T : MatrixSpace p q ↦
        (((f T : Sign) : ℝ) - ((phi (rowReadout u.1 T) : Sign) : ℝ)) ^ 2) := by
      calc
        Probability.avg (fun z : Fin q → F2 ↦
            2 - 2 * profile z * ((phi z : Sign) : ℝ)) =
            2 - 2 * Probability.avg (fun z : Fin q → F2 ↦
              profile z * ((phi z : Sign) : ℝ)) := by
          rw [Probability.avg_sub, Probability.avg_const]
          rw [show (fun z : Fin q → F2 ↦
              2 * profile z * ((phi z : Sign) : ℝ)) =
              (fun z ↦ 2 * (profile z * ((phi z : Sign) : ℝ))) by
            funext z
            ring]
          rw [Probability.avg_mul_left]
        _ = 2 - 2 * Probability.avg (fun T : MatrixSpace p q ↦
            ((f T : Sign) : ℝ) *
              ((phi (rowReadout u.1 T) : Sign) : ℝ)) := by
          rw [hcross]
        _ = Probability.avg (fun T : MatrixSpace p q ↦
            2 - 2 * (((f T : Sign) : ℝ) *
              ((phi (rowReadout u.1 T) : Sign) : ℝ))) := by
          rw [Probability.avg_sub, Probability.avg_const]
          rw [Probability.avg_mul_left]
        _ = Probability.avg (fun T : MatrixSpace p q ↦
            (((f T : Sign) : ℝ) -
              ((phi (rowReadout u.1 T) : Sign) : ℝ)) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro T
          have hfSq : (((f T : Sign) : ℝ)) ^ 2 = 1 := by
            rw [← sq_abs, Sign.abs_coe]
            norm_num
          have hphiSq : (((phi (rowReadout u.1 T) : Sign) : ℝ)) ^ 2 = 1 := by
            rw [← sq_abs, Sign.abs_coe]
            norm_num
          nlinarith
    _ = 4 * hammingDistance f (fun T ↦ phi (rowReadout u.1 T)) :=
      avg_sq_sub_sign_eq_four_mul_hammingDistance _ _

/-- The conditional variance along `x` of the function of the reference plane chosen at `x`: the
average of `(f T - P(xᵀ T))²`, where `P` is the decoded profile at `x`. -/
def fanoReferenceConditionalResidual {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fun T : MatrixSpace 3 q ↦
    (((approx (fanoConditionalOverlapReferencePlane approx x).1 T : Sign) : ℝ) -
      fanoDecodedConditionalOverlapProfile approx x (rowReadout x.1 T)) ^ 2)

/-- The polarization deficit at `x` is at most the conditional variance of the reference plane's
function along `x`. -/
theorem fanoConditionalPolarizationDeficit_le_referenceResidual {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) :
    fanoConditionalPolarizationDeficit approx x ≤
      fanoReferenceConditionalResidual approx x := by
  apply le_trans (fanoConditionalPolarizationDeficit_le_one_sub_sq approx x)
  unfold fanoReferenceConditionalResidual
  change Probability.avg (fun z : Fin q → F2 ↦
      1 - conditionalRowAverage x.1
        (fun T ↦
          ((approx (fanoConditionalOverlapReferencePlane approx x).1 T : Sign) : ℝ)) z ^ 2) ≤
    Probability.avg (fun T : MatrixSpace 3 q ↦
      (((approx (fanoConditionalOverlapReferencePlane approx x).1 T : Sign) : ℝ) -
        conditionalRowAverage x.1
          (fun S ↦
            ((approx (fanoConditionalOverlapReferencePlane approx x).1 S : Sign) : ℝ))
          (rowReadout x.1 T)) ^ 2)
  exact le_of_eq
    (avg_sq_sub_conditionalRowAverage_comp_sign_eq_one_sub_avg_sq
      x (approx (fanoConditionalOverlapReferencePlane approx x).1)).symm

/-- The average of the polarization deficit over the seven points. -/
def fanoAverageConditionalPolarizationDeficit {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fanoConditionalPolarizationDeficit approx)

/-- The average of `fanoReferenceConditionalResidual` over the seven points. -/
def fanoAverageReferenceConditionalResidual {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fanoReferenceConditionalResidual approx)

/-- The average over planes `n` and points `x ∈ n` of the squared distance from the conditional
profile of `n` at `x` to the rounded overlap sketch at `x`. -/
def fanoConditionalPlanePointRoundedError {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      realL2DistanceSq
        (fanoConditionalOverlapProfile approx x.1 ⟨n, x.2⟩)
        (fun z ↦ ((fanoRoundedConditionalOverlapSketch approx x.1 z : Sign) : ℝ))))

/-- The rounded plane-point error is at most twice the decoding error
`fanoConditionalPlanePointDecodingError` plus twice the average polarization deficit. -/
theorem fanoConditionalPlanePointRoundedError_le_decoding_add_polarization
    {q : ℕ} (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign) :
    fanoConditionalPlanePointRoundedError approx ≤
      2 * fanoConditionalPlanePointDecodingError approx +
        2 * fanoAverageConditionalPolarizationDeficit approx := by
  unfold fanoConditionalPlanePointRoundedError
    fanoConditionalPlanePointDecodingError
    fanoAverageConditionalPolarizationDeficit
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          realL2DistanceSq
            (fanoConditionalOverlapProfile approx x.1 ⟨n, x.2⟩)
            (fun z ↦
              ((fanoRoundedConditionalOverlapSketch approx x.1 z : Sign) : ℝ)))) ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            2 * realL2DistanceSq
                (fanoConditionalOverlapProfile approx x.1 ⟨n, x.2⟩)
                (fanoDecodedConditionalOverlapProfile approx x.1) +
              2 * fanoConditionalPolarizationDeficit approx x.1)) := by
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro x
      exact realL2DistanceSq_le_two_add_two _
        (fanoDecodedConditionalOverlapProfile approx x.1) _
    _ = 2 * Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            realL2DistanceSq
              (fanoConditionalOverlapProfile approx x.1 ⟨n, x.2⟩)
              (fanoDecodedConditionalOverlapProfile approx x.1))) +
        2 * Probability.avg (fanoConditionalPolarizationDeficit approx) := by
      simp_rw [Probability.avg_add, Probability.avg_mul_left]
      rw [avg_avg_fanoPlanePoint_eq_avg]

/-- The rounded plane-point error is at most `32` times the average Hamming distance from the
seven local functions to `g` plus twice the average polarization deficit. -/
theorem fanoConditionalPlanePointRoundedError_le_commonAmbient_add_polarization
    {q : ℕ} (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (g : MatrixSpace 3 q → Sign) :
    fanoConditionalPlanePointRoundedError approx ≤
      32 * Probability.avg (fun n : NonzeroVector 3 ↦ hammingDistance (approx n) g) +
        2 * fanoAverageConditionalPolarizationDeficit approx := by
  apply le_trans
    (fanoConditionalPlanePointRoundedError_le_decoding_add_polarization approx)
  have hdecode :=
    fanoConditionalPlanePointDecodingError_le_sixteen_mul_commonAmbient approx g
  linarith

/-- The rounded plane-point error is at most `32` times the average Hamming distance from the
seven local functions to `g` plus twice the average conditional variance of the reference planes'
functions along their points (`fanoAverageReferenceConditionalResidual`). -/
theorem fanoConditionalPlanePointRoundedError_le_commonAmbient_add_residual
    {q : ℕ} (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (g : MatrixSpace 3 q → Sign) :
    fanoConditionalPlanePointRoundedError approx ≤
      32 * Probability.avg (fun n : NonzeroVector 3 ↦ hammingDistance (approx n) g) +
        2 * fanoAverageReferenceConditionalResidual approx := by
  apply le_trans
    (fanoConditionalPlanePointRoundedError_le_commonAmbient_add_polarization approx g)
  unfold fanoAverageConditionalPolarizationDeficit
    fanoAverageReferenceConditionalResidual
  have havg := Probability.avg_le_avg (fun x ↦
    fanoConditionalPolarizationDeficit_le_referenceResidual approx x)
  linarith

end
end Grassmann.BilinearForms
