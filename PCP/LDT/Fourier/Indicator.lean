import PCP.LDT.Fourier.LineVariance

/-!
# Centered event indicators in finite character Fourier analysis

The line-sampler variance bound of Moshkovitz–Raz (*Sub-constant error low degree test of
almost-linear size*) applies the character expansion to a centered indicator `1_A - μ`. This
file proves the finite algebra behind that step: the centered indicator has zero
trivial-character coefficient, so in the exact line-variance formula only nontrivial characters
contribute. It ends with the resulting variance bound: if every nontrivial character survives a
random line direction with probability at most `κ` (for instance `1 / |K|`) and the centered
indicator has Fourier energy at most `μ`, the centered line averages have second moment at most
`μ κ`.
-/

namespace PCP
section



open scoped BigOperators
open Probability

noncomputable section

variable {G T Y : Type*} [AddCommGroup G] [Fintype G] [AddGroup T] [Fintype T]

/-- Complex-valued indicator of an event. -/
def complexEventIndicator (A : G → Prop) (z : G) : ℂ := by
  classical
  exact if A z then 1 else 0

/-- Centered complex indicator `1_A - E[1_A]`. -/
def complexCenteredEventIndicator (A : G → Prop) (z : G) : ℂ :=
  complexEventIndicator A z - complexAvg (complexEventIndicator A)

/-- Complex averaging commutes with subtracting a constant on a nonempty finite type. -/
theorem complexAvg_sub_const {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℂ) (c : ℂ) :
    complexAvg (fun ω : Ω => f ω - c) = complexAvg f - c := by
  classical
  unfold complexAvg
  rw [Finset.sum_sub_distrib]
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Ω))
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

/-- The centered event indicator has global average zero. -/
theorem complexAvg_centeredEventIndicator_eq_zero (A : G → Prop) :
    complexAvg (complexCenteredEventIndicator A) = 0 := by
  have : Nonempty G := ⟨0⟩
  unfold complexCenteredEventIndicator
  rw [complexAvg_sub_const]
  simp

/-- The trivial-character Fourier coefficient of the centered event indicator is zero. -/
theorem addCharFourierCoeff_centeredEventIndicator_zero (A : G → Prop) :
    addCharFourierCoeff (complexCenteredEventIndicator A) 0 = 0 := by
  rw [addCharFourierCoeff_zero_eq_complexAvg, complexAvg_centeredEventIndicator_eq_zero]

/--
Centering subtracts the global density from every affine-line average.
This is the finite identity turning line averages of `1_A - μ` into centered
line densities.
-/
theorem affineLineAverage_centeredEventIndicator_eq_sub_global
    (A : G → Prop) (L : T →+ G) (z : G) :
    affineLineAverage (complexCenteredEventIndicator A) L z =
      affineLineAverage (complexEventIndicator A) L z -
        complexAvg (complexEventIndicator A) := by
  have : Nonempty T := ⟨0⟩
  unfold affineLineAverage complexCenteredEventIndicator
  rw [complexAvg_sub_const]

/--
Exact centered line-variance formula.  The zero character contributes nothing;
the second moment is the sum of nontrivial coefficient energies times their
line-direction survival probabilities.
-/
theorem ustAvg_normSq_affineLineAverage_centeredEventIndicator_eq_nonzero_sum
    [Fintype Y] (A : G → Prop) (L : Y → T →+ G) :
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (L sample.1) sample.2)) =
      ∑ ψ : AddChar G ℂ,
        if ψ = 0 then 0
        else
          Complex.normSq
            (addCharFourierCoeff (complexCenteredEventIndicator A) ψ) *
            eventProb (fun y : Y => lineDirectionCharacterActive L ψ y) := by
  classical
  rw [ustAvg_normSq_affineLineAverage_eq_sum_survival]
  refine Finset.sum_congr rfl ?_
  intro ψ _hψ
  by_cases hψ : ψ = 0
  · subst ψ
    rw [addCharFourierCoeff_centeredEventIndicator_zero]
    simp
  · simp [hψ]

/--
Abstract form of the Moshkovitz–Raz line-sampler variance bound. If every nontrivial character
survives the sampled line direction with probability at most `κ ≥ 0`, and the Fourier energy of
the centered indicator is at most `μ`, then the centered line-average second moment is at most
`μ κ`.
-/
theorem ustAvg_normSq_affineLineAverage_centeredEventIndicator_le_mul_of_survival
    [Fintype Y] (A : G → Prop) (L : Y → T →+ G) {κ μ : ℝ}
    (hκ_nonneg : 0 ≤ κ)
    (hsurv :
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
        eventProb (fun y : Y => lineDirectionCharacterActive L ψ y) ≤ κ)
    (henergy :
      (∑ ψ : AddChar G ℂ,
        Complex.normSq (addCharFourierCoeff (complexCenteredEventIndicator A) ψ)) ≤ μ) :
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (L sample.1) sample.2)) ≤
      μ * κ := by
  classical
  let coeffEnergy : AddChar G ℂ → ℝ :=
    fun ψ => Complex.normSq
      (addCharFourierCoeff (complexCenteredEventIndicator A) ψ)
  have hcoeff_nonneg : ∀ ψ : AddChar G ℂ, 0 ≤ coeffEnergy ψ := by
    intro ψ
    exact Complex.normSq_nonneg _
  calc
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (L sample.1) sample.2))
        =
      ∑ ψ : AddChar G ℂ,
        if ψ = 0 then 0
        else coeffEnergy ψ *
          eventProb (fun y : Y => lineDirectionCharacterActive L ψ y) := by
        rw [ustAvg_normSq_affineLineAverage_centeredEventIndicator_eq_nonzero_sum]
    _ ≤ ∑ ψ : AddChar G ℂ, coeffEnergy ψ * κ := by
        apply Finset.sum_le_sum
        intro ψ _hψ
        by_cases hzero : ψ = 0
        · rw [hzero]
          simp
          exact mul_nonneg (hcoeff_nonneg 0) hκ_nonneg
        · simp [hzero]
          exact mul_le_mul_of_nonneg_left (hsurv ψ hzero) (hcoeff_nonneg ψ)
    _ = (∑ ψ : AddChar G ℂ, coeffEnergy ψ) * κ := by
        rw [Finset.sum_mul]
    _ ≤ μ * κ := mul_le_mul_of_nonneg_right henergy hκ_nonneg

/--
The bound of `ustAvg_normSq_affineLineAverage_centeredEventIndicator_le_mul_of_survival` with
`κ = 1 / |K|` for a finite type `K`: nontrivial character survival at most `1 / |K|` gives
centered line variance at most `μ / |K|`.
-/
theorem ustAvg_normSq_affineLineAverage_centeredEventIndicator_le_mu_div_card_of_survival
    [Fintype Y] {K : Type*} [Fintype K]
    (A : G → Prop) (L : Y → T →+ G) {μ : ℝ}
    (hsurv :
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
        eventProb (fun y : Y => lineDirectionCharacterActive L ψ y) ≤
          1 / (Fintype.card K : ℝ))
    (henergy :
      (∑ ψ : AddChar G ℂ,
        Complex.normSq (addCharFourierCoeff (complexCenteredEventIndicator A) ψ)) ≤ μ) :
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (L sample.1) sample.2)) ≤
      μ / (Fintype.card K : ℝ) := by
  have hκ_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  simpa [div_eq_mul_inv] using
    ustAvg_normSq_affineLineAverage_centeredEventIndicator_le_mul_of_survival
      (A := A) (L := L) (κ := 1 / (Fintype.card K : ℝ)) (μ := μ)
      hκ_nonneg hsurv henergy

end

end
end PCP
