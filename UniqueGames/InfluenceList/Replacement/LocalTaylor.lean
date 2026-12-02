import UniqueGames.InfluenceList.Replacement.MixedPartialBounds
import UniqueGames.InfluenceList.Replacement.SecondDerivativeConcavity

/-!
# Local Taylor inputs for one-coordinate replacement

The one-coordinate replacement proof only needs third-derivative control on the interval swept
out by each coordinate move.  This file states the scalar input as a segment-local bound rather
than the global `MooUniformThirdDerivBound`, keeping the same quadratic Hessian and
mixed-difference inputs.
-/

namespace UniqueGames
section

noncomputable section

/--
Third-derivative control on the segment from `x` to `x + a`.

The function is still assumed to be `C³` as a scalar section; the bound itself
is local to the swept interval.  This is the form needed for regularized
Borell sections, where only the compact regularized square matters.
-/
structure MooSegmentThirdDerivBound (φ : ℝ → ℝ) (x a M : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 φ
  bound :
    ∀ z : ℝ, z ∈ Set.Icc (min x (x + a)) (max x (x + a)) →
      |iteratedDeriv 3 φ z| ≤ M

/--
Third-derivative control on a fixed interval `[l, r]`: `φ` is `C³` and `|φ'''| ≤ M` on `[l, r]`.

This is the scalar-section form of a bounded-third-derivatives assumption on a compact square.
-/
structure MooIccThirdDerivBound (φ : ℝ → ℝ) (l r M : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 φ
  bound : ∀ z : ℝ, z ∈ Set.Icc l r → |iteratedDeriv 3 φ z| ≤ M

theorem mooSegmentThirdDerivBound_nonneg
    {φ : ℝ → ℝ} {x a M : ℝ}
    (hφ : MooSegmentThirdDerivBound φ x a M) :
    0 ≤ M := by
  have hxmem : x ∈ Set.Icc (min x (x + a)) (max x (x + a)) := by
    constructor
    · exact min_le_left _ _
    · exact le_max_left _ _
  have hbound := hφ.bound x hxmem
  linarith [abs_nonneg (iteratedDeriv 3 φ x)]

theorem mooIccThirdDerivBound_nonneg
    {φ : ℝ → ℝ} {l r M z : ℝ}
    (hφ : MooIccThirdDerivBound φ l r M)
    (hz : z ∈ Set.Icc l r) :
    0 ≤ M := by
  have hbound := hφ.bound z hz
  linarith [abs_nonneg (iteratedDeriv 3 φ z)]

/--
An interval third-derivative bound gives the segment bound for any move whose
endpoints remain in the interval.
-/
theorem segmentThirdDerivBound_of_Icc
    {φ : ℝ → ℝ} {l r x a M : ℝ}
    (hφ : MooIccThirdDerivBound φ l r M)
    (hx : x ∈ Set.Icc l r)
    (hxa : x + a ∈ Set.Icc l r) :
    MooSegmentThirdDerivBound φ x a M where
  contDiff := hφ.contDiff
  bound := by
    intro z hz
    have hzu : z ∈ Set.uIcc x (x + a) := by
      simpa [Set.uIcc] using hz
    exact hφ.bound z (Set.uIcc_subset_Icc hx hxa hzu)

theorem taylorWithinEval_two_eq_explicit_of_segmentThirdDerivBound
    {φ : ℝ → ℝ} {x a M : ℝ}
    (hφ : MooSegmentThirdDerivBound φ x a M) :
    taylorWithinEval φ 2 (Set.uIcc x (x + a)) x (x + a) =
      φ x + deriv φ x * a + (iteratedDeriv 2 φ x / 2) * a ^ (2 : ℕ) := by
  have h :=
    taylorWithinEval_two_eq_explicit_signed
      (Ψ := φ) (x := x) (δ := a) hφ.contDiff
  have hu :
      Set.uIcc x (x + a) =
        Set.Icc (min x (x + a)) (max x (x + a)) := by
    rfl
  simpa [hu] using h

/--
Second-order Taylor remainder with only segment-local third-derivative control.
-/
theorem abs_sub_explicit_taylor_two_le_sixth_segment
    {φ : ℝ → ℝ} {x a M : ℝ}
    (hφ : MooSegmentThirdDerivBound φ x a M) :
    |φ (x + a) -
        (φ x + deriv φ x * a + (iteratedDeriv 2 φ x / 2) * a ^ (2 : ℕ))|
      ≤ M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ) := by
  by_cases hzero : a = 0
  · subst hzero
    simp
  have hlag :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := φ) (x₀ := x) (x := x + a) (n := 2)
      (by
        intro hx
        apply hzero
        linarith)
      hφ.contDiff.contDiffOn
  rcases hlag with ⟨ξ, hξ, hξeq⟩
  have hξseg :
      ξ ∈ Set.Icc (min x (x + a)) (max x (x + a)) := by
    have hξu : ξ ∈ Set.uIcc x (x + a) :=
      Set.uIoo_subset_uIcc_self hξ
    simpa [Set.uIcc] using hξu
  have hbound : |iteratedDeriv 3 φ ξ| ≤ M :=
    hφ.bound ξ hξseg
  have hM : 0 ≤ M := mooSegmentThirdDerivBound_nonneg hφ
  have hexp :=
    taylorWithinEval_two_eq_explicit_of_segmentThirdDerivBound
      (φ := φ) (x := x) (a := a) (M := M) hφ
  rw [← hexp, hξeq]
  have hpow : ((x + a) - x) ^ (2 + 1) = a ^ (3 : ℕ) := by ring
  rw [hpow]
  norm_num [Nat.factorial]
  rw [abs_div, abs_mul, abs_pow]
  have hden_pos : (0 : ℝ) < 6 := by norm_num
  rw [abs_of_pos hden_pos]
  calc
    |iteratedDeriv 3 φ ξ| * |a| ^ (3 : ℕ) / 6
        ≤ M * |a| ^ (3 : ℕ) / 6 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbound (by positivity)) (by norm_num)
    _ = M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ) := by ring

/--
Signed scalar Taylor theorem using segment-local third-derivative control.
-/
theorem pureTaylorPointwise_le_of_segmentThirdDerivBound
    {φ : ℝ → ℝ} {x a M : ℝ}
    (hφ : MooSegmentThirdDerivBound φ x a M) :
    φ (x + a) - φ x
      ≤ deriv φ x * a + (iteratedDeriv 2 φ x / 2) * a ^ (2 : ℕ) +
        M * |a| ^ (3 : ℕ) := by
  let quad : ℝ :=
    φ x + deriv φ x * a + (iteratedDeriv 2 φ x / 2) * a ^ (2 : ℕ)
  have hremAbs :
      |φ (x + a) - quad| ≤ M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ) := by
    simpa [quad] using
      (abs_sub_explicit_taylor_two_le_sixth_segment
        (φ := φ) (x := x) (a := a) (M := M) hφ)
  have hupper :
      φ (x + a) - quad ≤ M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ) :=
    (le_abs_self _).trans hremAbs
  have hM : 0 ≤ M := mooSegmentThirdDerivBound_nonneg hφ
  have hcube : 0 ≤ |a| ^ (3 : ℕ) := by positivity
  have hrem_le :
      M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ)
        ≤ M * |a| ^ (3 : ℕ) := by
    nlinarith
  have hupper' : φ (x + a) - quad ≤ M * |a| ^ (3 : ℕ) :=
    hupper.trans hrem_le
  unfold quad at hupper'
  linarith

/-- First-coordinate pure Taylor input from segment-local third-derivative control. -/
theorem firstCoordinatePureTaylorPointwise_le_of_segmentThirdDerivBound
    (J : ℝ → ℝ → ℝ) (x y a M : ℝ)
    (hJ : MooSegmentThirdDerivBound (fun z : ℝ => J z y) x a M) :
    J (x + a) y - J x y
      ≤ oneCoordJx J x y * a + (1 / 2) * oneCoordJxx J x y * a ^ (2 : ℕ) +
        M * |a| ^ (3 : ℕ) := by
  have h :=
    pureTaylorPointwise_le_of_segmentThirdDerivBound
      (φ := fun z : ℝ => J z y) (x := x) (a := a) (M := M) hJ
  simp [oneCoordJx, oneCoordJxx, div_eq_mul_inv, mul_comm] at h ⊢
  exact h

/-- Second-coordinate pure Taylor input from segment-local third-derivative control. -/
theorem secondCoordinatePureTaylorPointwise_le_of_segmentThirdDerivBound
    (J : ℝ → ℝ → ℝ) (x y b M : ℝ)
    (hJ : MooSegmentThirdDerivBound (fun z : ℝ => J x z) y b M) :
    J x (y + b) - J x y
      ≤ oneCoordJy J x y * b + (1 / 2) * oneCoordJyy J x y * b ^ (2 : ℕ) +
        M * |b| ^ (3 : ℕ) := by
  have h :=
    pureTaylorPointwise_le_of_segmentThirdDerivBound
      (φ := fun z : ℝ => J x z) (x := y) (a := b) (M := M) hJ
  simp [oneCoordJy, oneCoordJyy, div_eq_mul_inv, mul_comm, mul_left_comm] at h ⊢
  exact h

section
open Probability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
Finite-pair one-coordinate replacement with pure Taylor bounds supplied only on the coordinate
segments swept out by the two moves.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorConcavity_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor :
      ∀ u : X, MooSegmentThirdDerivBound (fun z : ℝ => J z y) x (A u) C₃)
    (hJyTaylor :
      ∀ v : Y, MooSegmentThirdDerivBound (fun z : ℝ => J x z) y (B v) C₃)
    (hpureConcaveA :
      ∀ u : X,
        J (x + A u) y - J x y
          ≤ oneCoordJx J x y * A u - (c₀ / 2) * A u ^ (2 : ℕ))
    (hpureConcaveB :
      ∀ v : Y,
        J x (y + B v) - J x y
          ≤ oneCoordJy J x y * B v - (c₀ / 2) * B v ^ (2 : ℕ))
    (hmixedPoint :
      ∀ xy : X × Y,
        mixedSecondDifference J x y (A xy.1) (B xy.2)
          ≤ Jxy * (A xy.1 * B xy.2) +
            C₃ * (|A xy.1| ^ (2 : ℕ) * |B xy.2| +
              |A xy.1| * |B xy.2| ^ (2 : ℕ))) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_pointwiseTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jx := oneCoordJx J x y) (Jy := oneCoordJy J x y)
      (Jxx := oneCoordJxx J x y) (Jxy := Jxy)
      (Jyy := oneCoordJyy J x y) (JxyBound := JxyBound)
      (ρ := ρ) (α := α) (β := β) (cov := cov)
      (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hC₃ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      (fun u =>
        firstCoordinatePureTaylorPointwise_le_of_segmentThirdDerivBound
          (J := J) (x := x) (y := y) (a := A u) (M := C₃) (hJxTaylor u))
      (fun v =>
        secondCoordinatePureTaylorPointwise_le_of_segmentThirdDerivBound
          (J := J) (x := x) (y := y) (b := B v) (M := C₃) (hJyTaylor v))
      hpureConcaveA hpureConcaveB hmixedPoint

/--
Finite-pair one-coordinate replacement from fixed-interval third-derivative bounds.  Every
coordinate move stays in the interval, so the Taylor bound is available on the swept segment.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_IccTaylorConcavity_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor : MooIccThirdDerivBound (fun z : ℝ => J z y) lx rx C₃)
    (hJyTaylor : MooIccThirdDerivBound (fun z : ℝ => J x z) ly ry C₃)
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hpureConcaveA :
      ∀ u : X,
        J (x + A u) y - J x y
          ≤ oneCoordJx J x y * A u - (c₀ / 2) * A u ^ (2 : ℕ))
    (hpureConcaveB :
      ∀ v : Y,
        J x (y + B v) - J x y
          ≤ oneCoordJy J x y * B v - (c₀ / 2) * B v ^ (2 : ℕ))
    (hmixedPoint :
      ∀ xy : X × Y,
        mixedSecondDifference J x y (A xy.1) (B xy.2)
          ≤ Jxy * (A xy.1 * B xy.2) +
            C₃ * (|A xy.1| ^ (2 : ℕ) * |B xy.2| +
              |A xy.1| * |B xy.2| ^ (2 : ℕ))) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hC₃ : 0 ≤ C₃ := mooIccThirdDerivBound_nonneg hJxTaylor hx_mem
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hC₃ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      (fun u =>
        segmentThirdDerivBound_of_Icc
          (φ := fun z : ℝ => J z y) hJxTaylor hx_mem (hA_range u))
      (fun v =>
        segmentThirdDerivBound_of_Icc
          (φ := fun z : ℝ => J x z) hJyTaylor hy_mem (hB_range v))
      hpureConcaveA hpureConcaveB hmixedPoint

/--
Finite-pair one-coordinate replacement with segment-local pure Taylor bounds, Hessian upper
bounds for strong concavity, and `x`-first mixed-partial control.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorSecondDeriv_xMixedPartial_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor :
      ∀ u : X, MooSegmentThirdDerivBound (fun z : ℝ => J z y) x (A u) C₃)
    (hJyTaylor :
      ∀ v : Y, MooSegmentThirdDerivBound (fun z : ℝ => J x z) y (B v) C₃)
    (hJxSec : ContDiff ℝ 2 (fun z : ℝ => J z y))
    (hJySec : ContDiff ℝ 2 (fun z : ℝ => J x z))
    (hJxx_upper :
      ∀ z : ℝ, z ∈ Set.Icc lx rx →
        iteratedDeriv 2 (fun w : ℝ => J w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ z : ℝ, z ∈ Set.Icc ly ry →
        iteratedDeriv 2 (fun w : ℝ => J x w) z ≤ -c₀)
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedPartial : XMixedPartialControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hstrongX :
      StrongConcaveOn (Set.Icc lx rx) c₀ (fun z : ℝ => J z y) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJxSec hJxx_upper
  have hstrongY :
      StrongConcaveOn (Set.Icc ly ry) c₀ (fun z : ℝ => J x z) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJySec hJyy_upper
  have hdiffX :
      DifferentiableAt ℝ (fun z : ℝ => J z y) x :=
    (hJxSec.differentiable (by norm_num)).differentiableAt
  have hdiffY :
      DifferentiableAt ℝ (fun z : ℝ => J x z) y :=
    (hJySec.differentiable (by norm_num)).differentiableAt
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hC₃ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      hJxTaylor hJyTaylor
      (fun u =>
        firstCoordinateStrongConcavityPointwise_le
          (J := J) (x := x) (y := y) (a := A u) (c := c₀)
          hstrongX hx_mem (hA_range u) hdiffX)
      (fun v =>
        secondCoordinateStrongConcavityPointwise_le
          (J := J) (x := x) (y := y) (b := B v) (c := c₀)
          hstrongY hy_mem (hB_range v) hdiffY)
      (fun xy =>
        mixedSecondDifference_le_of_xMixedPartialControl
          (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C₃)
          (a := A xy.1) (b := B xy.2) hmixedPartial)

/--
Symmetric finite-pair one-coordinate replacement with segment-local pure Taylor bounds and
`y`-first mixed-partial control.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorSecondDeriv_yMixedPartial_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor :
      ∀ u : X, MooSegmentThirdDerivBound (fun z : ℝ => J z y) x (A u) C₃)
    (hJyTaylor :
      ∀ v : Y, MooSegmentThirdDerivBound (fun z : ℝ => J x z) y (B v) C₃)
    (hJxSec : ContDiff ℝ 2 (fun z : ℝ => J z y))
    (hJySec : ContDiff ℝ 2 (fun z : ℝ => J x z))
    (hJxx_upper :
      ∀ z : ℝ, z ∈ Set.Icc lx rx →
        iteratedDeriv 2 (fun w : ℝ => J w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ z : ℝ, z ∈ Set.Icc ly ry →
        iteratedDeriv 2 (fun w : ℝ => J x w) z ≤ -c₀)
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedPartial : YMixedPartialControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hstrongX :
      StrongConcaveOn (Set.Icc lx rx) c₀ (fun z : ℝ => J z y) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJxSec hJxx_upper
  have hstrongY :
      StrongConcaveOn (Set.Icc ly ry) c₀ (fun z : ℝ => J x z) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJySec hJyy_upper
  have hdiffX :
      DifferentiableAt ℝ (fun z : ℝ => J z y) x :=
    (hJxSec.differentiable (by norm_num)).differentiableAt
  have hdiffY :
      DifferentiableAt ℝ (fun z : ℝ => J x z) y :=
    (hJySec.differentiable (by norm_num)).differentiableAt
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hC₃ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      hJxTaylor hJyTaylor
      (fun u =>
        firstCoordinateStrongConcavityPointwise_le
          (J := J) (x := x) (y := y) (a := A u) (c := c₀)
          hstrongX hx_mem (hA_range u) hdiffX)
      (fun v =>
        secondCoordinateStrongConcavityPointwise_le
          (J := J) (x := x) (y := y) (b := B v) (c := c₀)
          hstrongY hy_mem (hB_range v) hdiffY)
      (fun xy =>
        mixedSecondDifference_le_of_yMixedPartialControl
          (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C₃)
          (a := A xy.1) (b := B xy.2) hmixedPartial)

/--
Finite-pair one-coordinate replacement from interval third-derivative bounds, coordinate Hessian
upper bounds, and `x`-first mixed-partial control.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_IccTaylorSecondDeriv_xMixedPartial_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor : MooIccThirdDerivBound (fun z : ℝ => J z y) lx rx C₃)
    (hJyTaylor : MooIccThirdDerivBound (fun z : ℝ => J x z) ly ry C₃)
    (hJxx_upper :
      ∀ z : ℝ, z ∈ Set.Icc lx rx →
        iteratedDeriv 2 (fun w : ℝ => J w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ z : ℝ, z ∈ Set.Icc ly ry →
        iteratedDeriv 2 (fun w : ℝ => J x w) z ≤ -c₀)
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedPartial : XMixedPartialControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hC₃ : 0 ≤ C₃ := mooIccThirdDerivBound_nonneg hJxTaylor hx_mem
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorSecondDeriv_xMixedPartial_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (lx := lx) (rx := rx) (ly := ly) (ry := ry)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hC₃ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      (fun u =>
        segmentThirdDerivBound_of_Icc
          (φ := fun z : ℝ => J z y) hJxTaylor hx_mem (hA_range u))
      (fun v =>
        segmentThirdDerivBound_of_Icc
          (φ := fun z : ℝ => J x z) hJyTaylor hy_mem (hB_range v))
      (hJxTaylor.contDiff.of_le (by norm_num))
      (hJyTaylor.contDiff.of_le (by norm_num))
      hJxx_upper hJyy_upper hx_mem hy_mem hA_range hB_range hmixedPartial

/--
Symmetric finite-pair one-coordinate replacement from interval third-derivative bounds,
coordinate Hessian upper bounds, and `y`-first mixed-partial control.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_IccTaylorSecondDeriv_yMixedPartial_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor : MooIccThirdDerivBound (fun z : ℝ => J z y) lx rx C₃)
    (hJyTaylor : MooIccThirdDerivBound (fun z : ℝ => J x z) ly ry C₃)
    (hJxx_upper :
      ∀ z : ℝ, z ∈ Set.Icc lx rx →
        iteratedDeriv 2 (fun w : ℝ => J w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ z : ℝ, z ∈ Set.Icc ly ry →
        iteratedDeriv 2 (fun w : ℝ => J x w) z ≤ -c₀)
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedPartial : YMixedPartialControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hC₃ : 0 ≤ C₃ := mooIccThirdDerivBound_nonneg hJxTaylor hx_mem
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_localTaylorSecondDeriv_yMixedPartial_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (lx := lx) (rx := rx) (ly := ly) (ry := ry)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hC₃ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      (fun u =>
        segmentThirdDerivBound_of_Icc
          (φ := fun z : ℝ => J z y) hJxTaylor hx_mem (hA_range u))
      (fun v =>
        segmentThirdDerivBound_of_Icc
          (φ := fun z : ℝ => J x z) hJyTaylor hy_mem (hB_range v))
      (hJxTaylor.contDiff.of_le (by norm_num))
      (hJyTaylor.contDiff.of_le (by norm_num))
      hJxx_upper hJyy_upper hx_mem hy_mem hA_range hB_range hmixedPartial

end

end

end
end UniqueGames
