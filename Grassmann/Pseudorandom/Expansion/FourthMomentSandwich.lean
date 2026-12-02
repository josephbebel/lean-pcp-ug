import Grassmann.Pseudorandom.Expansion.FourthMomentLower

/-!
# Fourth-moment sandwich algebra

TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*) derives low Fourier mass from the lower and upper fourth-moment bounds in
Equation (2). This file isolates the algebraic cancellation:
`η^5 / (2^9 δ^4) ≤ M ≤ 2^(25 r^3) η ε` implies
`η^4 ≤ 2^(25 r^3 + 9) ε δ^4`, and hence the coarser paper constant
`2^(4 * (7 r^3 + 3))`. It then specializes this to the level-`i` Fourier part of a
`{0,1}`-valued function, giving the form used in Theorem 2.13.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/--
Algebraic cancellation in the fourth-moment sandwich: if `η^5 / (2^9 δ^4) ≤ M ≤ C η ε` with
`δ > 0` and `η, ε, C ≥ 0`, then `η^4 ≤ 2^9 C ε δ^4`. This is the power-four form before
substituting the paper's upper-bound constant.
-/
theorem fourthMoment_sandwich_mass_pow_four_le
    {δ η ε C M : ℝ} (hδpos : 0 < δ) (hη_nonneg : 0 ≤ η)
    (hε_nonneg : 0 ≤ ε) (hC_nonneg : 0 ≤ C)
    (hlower : η ^ 5 / ((2 : ℝ) ^ 9 * δ ^ 4) ≤ M)
    (hupper : M ≤ C * η * ε) :
    η ^ 4 ≤ ((2 : ℝ) ^ 9 * C) * ε * δ ^ 4 := by
  by_cases hηzero : η = 0
  · rw [hηzero]
    have hrhs_nonneg : 0 ≤ ((2 : ℝ) ^ 9 * C) * ε * δ ^ 4 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 9) hC_nonneg)
          hε_nonneg)
        (pow_nonneg (le_of_lt hδpos) 4)
    simpa using hrhs_nonneg
  · have hηpos : 0 < η := lt_of_le_of_ne hη_nonneg (Ne.symm hηzero)
    have hden_pos : 0 < (2 : ℝ) ^ 9 * δ ^ 4 := by
      positivity
    have hmain : η ^ 5 / ((2 : ℝ) ^ 9 * δ ^ 4) ≤ C * η * ε :=
      hlower.trans hupper
    have hmul : η ^ 5 ≤ (C * η * ε) * ((2 : ℝ) ^ 9 * δ ^ 4) := by
      rwa [div_le_iff₀ hden_pos] at hmain
    calc
      η ^ 4 = η ^ 5 / η := by
        field_simp [hηpos.ne']
      _ ≤ ((C * η * ε) * ((2 : ℝ) ^ 9 * δ ^ 4)) / η := by
        exact div_le_div_of_nonneg_right hmul (le_of_lt hηpos)
      _ = ((2 : ℝ) ^ 9 * C) * ε * δ ^ 4 := by
        field_simp [hηpos.ne']

/--
The sandwich algebra with the paper's upper-bound constant `2^(25 r^3)`.
-/
theorem fourthMoment_sandwich_mass_pow_four_le_paper
    (r : ℕ) {δ η ε M : ℝ} (hδpos : 0 < δ) (hη_nonneg : 0 ≤ η)
    (hε_nonneg : 0 ≤ ε)
    (hlower : η ^ 5 / ((2 : ℝ) ^ 9 * δ ^ 4) ≤ M)
    (hupper : M ≤ (2 : ℝ) ^ (25 * r ^ 3) * η * ε) :
    η ^ 4 ≤ (2 : ℝ) ^ (25 * r ^ 3 + 9) * ε * δ ^ 4 := by
  have h :=
    fourthMoment_sandwich_mass_pow_four_le hδpos hη_nonneg hε_nonneg
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (25 * r ^ 3)) hlower hupper
  calc
    η ^ 4 ≤ ((2 : ℝ) ^ 9 * (2 : ℝ) ^ (25 * r ^ 3)) * ε * δ ^ 4 := h
    _ = (2 : ℝ) ^ (25 * r ^ 3 + 9) * ε * δ ^ 4 := by
      rw [← pow_add]
      have hadd : 9 + 25 * r ^ 3 = 25 * r ^ 3 + 9 := by omega
      rw [hadd]

/--
The coarser power-four form corresponding to the statement
`η ≤ 2^(7 r^3 + 3) ε^(1/4) δ`.
-/
theorem fourthMoment_sandwich_mass_pow_four_le_coarse
    (r : ℕ) {δ η ε M : ℝ} (hδpos : 0 < δ) (hη_nonneg : 0 ≤ η)
    (hε_nonneg : 0 ≤ ε)
    (hlower : η ^ 5 / ((2 : ℝ) ^ 9 * δ ^ 4) ≤ M)
    (hupper : M ≤ (2 : ℝ) ^ (25 * r ^ 3) * η * ε) :
    η ^ 4 ≤ (2 : ℝ) ^ (4 * (7 * r ^ 3 + 3)) * ε * δ ^ 4 := by
  have hpaper :=
    fourthMoment_sandwich_mass_pow_four_le_paper r hδpos hη_nonneg hε_nonneg
      hlower hupper
  have hexp : 25 * r ^ 3 + 9 ≤ 4 * (7 * r ^ 3 + 3) := by
    omega
  have hpow :
      (2 : ℝ) ^ (25 * r ^ 3 + 9) ≤ (2 : ℝ) ^ (4 * (7 * r ^ 3 + 3)) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hscale_nonneg : 0 ≤ ε * δ ^ 4 :=
    mul_nonneg hε_nonneg (pow_nonneg (le_of_lt hδpos) 4)
  calc
    η ^ 4 ≤ (2 : ℝ) ^ (25 * r ^ 3 + 9) * ε * δ ^ 4 := hpaper
    _ = (2 : ℝ) ^ (25 * r ^ 3 + 9) * (ε * δ ^ 4) := by ring
    _ ≤ (2 : ℝ) ^ (4 * (7 * r ^ 3 + 3)) * (ε * δ ^ 4) := by
      exact mul_le_mul_of_nonneg_right hpow hscale_nonneg
    _ = (2 : ℝ) ^ (4 * (7 * r ^ 3 + 3)) * ε * δ ^ 4 := by ring

/--
Fourth-root extraction for nonnegative quantities, written with nested square
roots to avoid adding analytic content to the TR18-006 algebra step.
-/
theorem le_mul_sqrt_sqrt_mul_of_pow_four_le
    {η C ε δ : ℝ} (hC_nonneg : 0 ≤ C)
    (hε_nonneg : 0 ≤ ε) (hδ_nonneg : 0 ≤ δ)
    (hpow : η ^ 4 ≤ C ^ 4 * ε * δ ^ 4) :
    η ≤ C * Real.sqrt (Real.sqrt ε) * δ := by
  have hmiddle_nonneg : 0 ≤ C ^ 2 * Real.sqrt ε * δ ^ 2 := by
    exact mul_nonneg
      (mul_nonneg (sq_nonneg C) (Real.sqrt_nonneg ε))
      (sq_nonneg δ)
  have hsquare :
      (η ^ 2) ^ 2 ≤ (C ^ 2 * Real.sqrt ε * δ ^ 2) ^ 2 := by
    calc
      (η ^ 2) ^ 2 = η ^ 4 := by ring
      _ ≤ C ^ 4 * ε * δ ^ 4 := hpow
      _ = (C ^ 2 * Real.sqrt ε * δ ^ 2) ^ 2 := by
        calc
          C ^ 4 * ε * δ ^ 4 = C ^ 4 * (Real.sqrt ε) ^ 2 * δ ^ 4 := by
            rw [Real.sq_sqrt hε_nonneg]
          _ = (C ^ 2 * Real.sqrt ε * δ ^ 2) ^ 2 := by ring
  have hη_sq_le :
      η ^ 2 ≤ C ^ 2 * Real.sqrt ε * δ ^ 2 :=
    le_of_sq_le_sq hsquare hmiddle_nonneg
  have hrhs_nonneg : 0 ≤ C * Real.sqrt (Real.sqrt ε) * δ := by
    exact mul_nonneg
      (mul_nonneg hC_nonneg (Real.sqrt_nonneg (Real.sqrt ε)))
      hδ_nonneg
  have hroot_square :
      η ^ 2 ≤ (C * Real.sqrt (Real.sqrt ε) * δ) ^ 2 := by
    calc
      η ^ 2 ≤ C ^ 2 * Real.sqrt ε * δ ^ 2 := hη_sq_le
      _ = (C * Real.sqrt (Real.sqrt ε) * δ) ^ 2 := by
        calc
          C ^ 2 * Real.sqrt ε * δ ^ 2 =
              C ^ 2 * (Real.sqrt (Real.sqrt ε)) ^ 2 * δ ^ 2 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg ε)]
          _ = (C * Real.sqrt (Real.sqrt ε) * δ) ^ 2 := by ring
  exact le_of_sq_le_sq hroot_square hrhs_nonneg

/--
The coarse fourth-moment sandwich in the paper's Theorem 2.13 form:
after Equation (2), take a fourth root.
-/
theorem fourthMoment_sandwich_mass_le_coarse
    (r : ℕ) {δ η ε M : ℝ} (hδpos : 0 < δ) (hη_nonneg : 0 ≤ η)
    (hε_nonneg : 0 ≤ ε)
    (hlower : η ^ 5 / ((2 : ℝ) ^ 9 * δ ^ 4) ≤ M)
    (hupper : M ≤ (2 : ℝ) ^ (25 * r ^ 3) * η * ε) :
    η ≤ (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε) * δ := by
  have hpow :=
    fourthMoment_sandwich_mass_pow_four_le_coarse r hδpos hη_nonneg hε_nonneg
      hlower hupper
  have hconst :
      ((2 : ℝ) ^ (7 * r ^ 3 + 3)) ^ 4 =
        (2 : ℝ) ^ (4 * (7 * r ^ 3 + 3)) := by
    rw [← pow_mul]
    have hmul : (7 * r ^ 3 + 3) * 4 = 4 * (7 * r ^ 3 + 3) := by omega
    rw [hmul]
  have hpow' :
      η ^ 4 ≤ ((2 : ℝ) ^ (7 * r ^ 3 + 3)) ^ 4 * ε * δ ^ 4 := by
    calc
      η ^ 4 ≤ (2 : ℝ) ^ (4 * (7 * r ^ 3 + 3)) * ε * δ ^ 4 := hpow
      _ = ((2 : ℝ) ^ (7 * r ^ 3 + 3)) ^ 4 * ε * δ ^ 4 := by
        rw [hconst]
  exact le_mul_sqrt_sqrt_mul_of_pow_four_le
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (7 * r ^ 3 + 3))
    hε_nonneg (le_of_lt hδpos) hpow'

/--
Fourier-level specialization: for a `{0,1}`-valued `F` of density `δ > 0`, an upper bound
`E[(F^{=i})^4] ≤ 2^(25 r^3) E[(F^{=i})^2] ε` implies `E[(F^{=i})^2]^4 ≤ 2^(25 r^3 + 9) ε δ^4`.
-/
theorem fourierLevel_mass_pow_four_le_of_fourthMoment_upper
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    (i : Fin (Fintype.card ι + 1)) (r : ℕ) {ε : ℝ}
    (hδpos : 0 < Probability.avg F) (hε_nonneg : 0 ≤ ε)
    (hupper :
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 4) ≤
        (2 : ℝ) ^ (25 * r ^ 3) *
          Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) * ε) :
    (Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2)) ^ 4 ≤
      (2 : ℝ) ^ (25 * r ^ 3 + 9) * ε * (Probability.avg F) ^ 4 := by
  have hη_nonneg :
      0 ≤ Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hlower := fourthMoment_fourierLevel_lower B hB F hF i hδpos
  exact fourthMoment_sandwich_mass_pow_four_le_paper r hδpos hη_nonneg hε_nonneg
    hlower hupper

/--
Fourier-level specialization with the coarser exponent `4 * (7 r^3 + 3)`,
matching the fourth-power version of Theorem 2.13.
-/
theorem fourierLevel_mass_pow_four_le_coarse_of_fourthMoment_upper
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    (i : Fin (Fintype.card ι + 1)) (r : ℕ) {ε : ℝ}
    (hδpos : 0 < Probability.avg F) (hε_nonneg : 0 ≤ ε)
    (hupper :
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 4) ≤
        (2 : ℝ) ^ (25 * r ^ 3) *
          Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) * ε) :
    (Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2)) ^ 4 ≤
      (2 : ℝ) ^ (4 * (7 * r ^ 3 + 3)) * ε * (Probability.avg F) ^ 4 := by
  have hη_nonneg :
      0 ≤ Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hlower := fourthMoment_fourierLevel_lower B hB F hF i hδpos
  exact fourthMoment_sandwich_mass_pow_four_le_coarse r hδpos hη_nonneg hε_nonneg
    hlower hupper

/--
Fourier-level specialization in the displayed Theorem 2.13 form, with the
fourth root represented as `sqrt (sqrt ε)`.
-/
theorem fourierLevel_mass_le_coarse_of_fourthMoment_upper
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    (i : Fin (Fintype.card ι + 1)) (r : ℕ) {ε : ℝ}
    (hδpos : 0 < Probability.avg F) (hε_nonneg : 0 ≤ ε)
    (hupper :
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 4) ≤
        (2 : ℝ) ^ (25 * r ^ 3) *
          Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) * ε) :
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) ≤
      (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε) * Probability.avg F := by
  have hη_nonneg :
      0 ≤ Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hlower := fourthMoment_fourierLevel_lower B hB F hF i hδpos
  exact fourthMoment_sandwich_mass_le_coarse r hδpos hη_nonneg hε_nonneg
    hlower hupper

end Grassmann.Pseudorandom
