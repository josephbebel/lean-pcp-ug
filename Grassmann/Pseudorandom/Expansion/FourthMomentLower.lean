import Grassmann.Pseudorandom.Fourier.Parseval

/-!
# Fourth-moment lower bounds for Fourier levels

This file proves the lower bound of Lemma 2.14 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The proof gives a slightly stronger
bound by two applications of Cauchy–Schwarz: if `F` is `0/1`-valued and `G` satisfies
`E[(F - G)^2] = δ - η`, where `δ = E[F]` and `η = E[G^2]`, then `η^4 ≤ δ^3 E[G^4]`
(`fourthMoment_lower_strong_of_boolean_residual`). The paper's bound
`η^5 / (2^9 δ^4) ≤ E[G^4]` follows when `0 < δ` and `η ≤ δ`
(`fourthMoment_lower_paper_of_boolean_residual`). Both are then specialized to a Fourier level
`G = F^{=i}` (`fourthMoment_fourierLevel_lower_strong`, `fourthMoment_fourierLevel_lower`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/-- Squared Cauchy-Schwarz for the finite uniform average. -/
theorem avg_mul_sq_le_avg_sq_mul_avg_sq
    {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) :
    (Probability.avg (fun x : α => f x * g x)) ^ 2 ≤
      Probability.avg (fun x : α => f x ^ 2) * Probability.avg (fun x : α => g x ^ 2) := by
  classical
  unfold Probability.avg
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := hcard_pos.ne'
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  calc
    ((∑ x : α, f x * g x) / (Fintype.card α : ℝ)) ^ 2
        = (∑ x : α, f x * g x) ^ 2 / (Fintype.card α : ℝ) ^ 2 := by
          field_simp [hcard_ne]
    _ ≤ ((∑ x : α, f x ^ 2) * ∑ x : α, g x ^ 2) /
          (Fintype.card α : ℝ) ^ 2 := by
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = ((∑ x : α, f x ^ 2) / (Fintype.card α : ℝ)) *
          ((∑ x : α, g x ^ 2) / (Fintype.card α : ℝ)) := by
          field_simp [hcard_ne]

/-- Pointwise Boolean squaring. -/
theorem sq_eq_self_of_eq_zero_or_one {a : ℝ} (ha : a = 0 ∨ a = 1) :
    a ^ 2 = a := by
  rcases ha with ha | ha
  · rw [ha]
    ring
  · rw [ha]
    ring

/-- Multiplying by a Boolean factor twice is the same as multiplying once. -/
theorem avg_boolean_mul_self_mul_eq_avg_mul
    {α : Type*} [Fintype α] (F G : α → ℝ)
    (hF : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : α => F x * (F x * G x)) =
      Probability.avg (fun x : α => F x * G x) := by
  apply Probability.avg_eq_of_const
  intro x
  rcases hF x with hx | hx
  · rw [hx]
    ring
  · rw [hx]
    ring

/-- A Boolean factor squares out of a product inside a finite average. -/
theorem avg_boolean_mul_sq_eq_avg_mul_square
    {α : Type*} [Fintype α] (F G : α → ℝ)
    (hF : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : α => (F x * G x) ^ 2) =
      Probability.avg (fun x : α => F x * G x ^ 2) := by
  apply Probability.avg_eq_of_const
  intro x
  have hx : F x ^ 2 = F x := sq_eq_self_of_eq_zero_or_one (hF x)
  rw [mul_pow, hx]

/--
If a Boolean `F` and a function `G` satisfy the orthogonal-residual identity,
then the cross term `E[FG]` equals the squared mass `E[G^2]`.
-/
theorem avg_mul_eq_sq_of_boolean_residual
    {α : Type*} [Fintype α] (F G : α → ℝ) {δ η : ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hδ : Probability.avg F = δ)
    (hη : Probability.avg (fun x : α => G x ^ 2) = η)
    (hres : Probability.avg (fun x : α => (F x - G x) ^ 2) = δ - η) :
    Probability.avg (fun x : α => F x * G x) = η := by
  have hF_sq : Probability.avg (fun x : α => F x ^ 2) = δ := by
    rw [avg_sq_eq_avg_of_forall_eq_zero_or_one F hF, hδ]
  have hres_expand :
      Probability.avg (fun x : α => (F x - G x) ^ 2) =
        Probability.avg (fun x : α => F x ^ 2) -
          2 * Probability.avg (fun x : α => F x * G x) +
            Probability.avg (fun x : α => G x ^ 2) := by
    calc
      Probability.avg (fun x : α => (F x - G x) ^ 2)
          = Probability.avg
              (fun x : α => F x ^ 2 - 2 * (F x * G x) + G x ^ 2) := by
            apply Probability.avg_eq_of_const
            intro x
            ring
      _ = Probability.avg (fun x : α => F x ^ 2 - 2 * (F x * G x)) +
            Probability.avg (fun x : α => G x ^ 2) := by
            rw [Probability.avg_add]
      _ = Probability.avg (fun x : α => F x ^ 2) -
            Probability.avg (fun x : α => 2 * (F x * G x)) +
              Probability.avg (fun x : α => G x ^ 2) := by
            rw [Probability.avg_sub]
      _ = Probability.avg (fun x : α => F x ^ 2) -
            2 * Probability.avg (fun x : α => F x * G x) +
              Probability.avg (fun x : α => G x ^ 2) := by
            rw [Probability.avg_mul_left]
  rw [hres_expand, hF_sq, hη] at hres
  linarith

/--
Strengthened fourth-moment lower bound behind Lemma 2.14 of TR18-006: if `F` is `0/1`-valued,
`δ = E[F]`, `η = E[G^2]` and `E[(F - G)^2] = δ - η`, then `η^4 ≤ δ^3 E[G^4]`.

The proof applies Cauchy–Schwarz twice: `η² = E[F · FG]² ≤ δ E[F G²]` and
`E[F G²]² ≤ δ E[G⁴]`.
-/
theorem fourthMoment_lower_strong_of_boolean_residual
    {α : Type*} [Fintype α] [Nonempty α] (F G : α → ℝ) {δ η : ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hδ : Probability.avg F = δ)
    (hη : Probability.avg (fun x : α => G x ^ 2) = η)
    (hres : Probability.avg (fun x : α => (F x - G x) ^ 2) = δ - η) :
    η ^ 4 ≤ δ ^ 3 * Probability.avg (fun x : α => G x ^ 4) := by
  let A : ℝ := Probability.avg (fun x : α => F x * G x ^ 2)
  let B : ℝ := Probability.avg (fun x : α => G x ^ 4)
  have hF_sq : Probability.avg (fun x : α => F x ^ 2) = δ := by
    rw [avg_sq_eq_avg_of_forall_eq_zero_or_one F hF, hδ]
  have hFG :
      Probability.avg (fun x : α => F x * G x) = η :=
    avg_mul_eq_sq_of_boolean_residual F G hF hδ hη hres
  have hleft₁ :
      Probability.avg (fun x : α => F x * (F x * G x)) = η := by
    rw [avg_boolean_mul_self_mul_eq_avg_mul F G hF, hFG]
  have hright₁ :
      Probability.avg (fun x : α => (F x * G x) ^ 2) = A := by
    rw [avg_boolean_mul_sq_eq_avg_mul_square F G hF]
  have hcs₁ := avg_mul_sq_le_avg_sq_mul_avg_sq F (fun x : α => F x * G x)
  rw [hleft₁, hF_sq, hright₁] at hcs₁
  have hright₂ :
      Probability.avg (fun x : α => (G x ^ 2) ^ 2) = B := by
    apply Probability.avg_eq_of_const
    intro x
    ring
  have hcs₂ := avg_mul_sq_le_avg_sq_mul_avg_sq F (fun x : α => G x ^ 2)
  rw [hF_sq, hright₂] at hcs₂
  change A ^ 2 ≤ δ * B at hcs₂
  have hη4_le : η ^ 4 ≤ (δ * A) ^ 2 := by
    calc
      η ^ 4 = (η ^ 2) ^ 2 := by ring
      _ ≤ (δ * A) ^ 2 := by
            exact pow_le_pow_left₀ (sq_nonneg η) hcs₁ 2
  calc
    η ^ 4 ≤ (δ * A) ^ 2 := hη4_le
    _ = δ ^ 2 * A ^ 2 := by ring
    _ ≤ δ ^ 2 * (δ * B) := by
          exact mul_le_mul_of_nonneg_left hcs₂ (sq_nonneg δ)
    _ = δ ^ 3 * B := by ring

/--
The bound of Lemma 2.14 of TR18-006 as displayed in the paper: under the hypotheses of
`fourthMoment_lower_strong_of_boolean_residual` and `0 < δ`, `η ≤ δ`,
`η^5 / (2^9 δ^4) ≤ E[G^4]`.
-/
theorem fourthMoment_lower_paper_of_boolean_residual
    {α : Type*} [Fintype α] [Nonempty α] (F G : α → ℝ) {δ η : ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hδ : Probability.avg F = δ)
    (hη : Probability.avg (fun x : α => G x ^ 2) = η)
    (hres : Probability.avg (fun x : α => (F x - G x) ^ 2) = δ - η)
    (hδpos : 0 < δ) (hη_le_δ : η ≤ δ) :
    η ^ 5 / ((2 : ℝ) ^ 9 * δ ^ 4) ≤ Probability.avg (fun x : α => G x ^ 4) := by
  let B : ℝ := Probability.avg (fun x : α => G x ^ 4)
  have hstrong :
      η ^ 4 ≤ δ ^ 3 * B :=
    fourthMoment_lower_strong_of_boolean_residual F G hF hδ hη hres
  have hη_nonneg : 0 ≤ η := by
    rw [← hη]
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    apply Probability.avg_nonneg
    intro x
    nlinarith [sq_nonneg (G x ^ 2)]
  have hη_le_scaled : η ≤ (2 : ℝ) ^ 9 * δ := by
    calc
      η ≤ δ := hη_le_δ
      _ = 1 * δ := by ring
      _ ≤ (2 : ℝ) ^ 9 * δ := by
            exact mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2 ^ 9)
              (le_of_lt hδpos)
  have hδ3B_nonneg : 0 ≤ δ ^ 3 * B := by
    exact mul_nonneg (pow_nonneg (le_of_lt hδpos) 3) hB_nonneg
  have hden_pos : 0 < (2 : ℝ) ^ 9 * δ ^ 4 := by
    positivity
  rw [div_le_iff₀ hden_pos]
  calc
    η ^ 5 = η * η ^ 4 := by ring
    _ ≤ η * (δ ^ 3 * B) := by
          exact mul_le_mul_of_nonneg_left hstrong hη_nonneg
    _ ≤ ((2 : ℝ) ^ 9 * δ) * (δ ^ 3 * B) := by
          exact mul_le_mul_of_nonneg_right hη_le_scaled hδ3B_nonneg
    _ = B * ((2 : ℝ) ^ 9 * δ ^ 4) := by ring

/-- The strengthened fourth-moment lower bound for a Fourier level: for `0/1`-valued `F` and an
orthogonal pairing `B`, `E[(F^{=i})²]⁴ ≤ E[F]³ · E[(F^{=i})⁴]`. -/
theorem fourthMoment_fourierLevel_lower_strong
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    (i : Fin (Fintype.card ι + 1)) :
    (Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2)) ^ 4 ≤
      (Probability.avg F) ^ 3 *
        Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 4) := by
  let G : HVertex ι V → ℝ := fun x => fourierLevel B F i.1 x
  have hres :
      Probability.avg (fun x : HVertex ι V => (F x - G x) ^ 2) =
        Probability.avg F - Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
    calc
      Probability.avg (fun x : HVertex ι V => (F x - G x) ^ 2)
          = Probability.avg (fun x : HVertex ι V => F x ^ 2) -
              Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
            dsimp [G]
            rw [avg_sub_fourierLevel_sq B hB F i]
      _ = Probability.avg F - Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
            rw [avg_sq_eq_avg_of_forall_eq_zero_or_one F hF]
  exact fourthMoment_lower_strong_of_boolean_residual F G hF rfl rfl hres

/-- Lemma 2.14 of TR18-006 for a Fourier level: for `0/1`-valued `F` with `0 < E[F]` and an
orthogonal pairing `B`, `E[(F^{=i})²]⁵ / (2^9 E[F]⁴) ≤ E[(F^{=i})⁴]`. -/
theorem fourthMoment_fourierLevel_lower
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    (i : Fin (Fintype.card ι + 1))
    (hδpos : 0 < Probability.avg F) :
    (Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2)) ^ 5 /
        ((2 : ℝ) ^ 9 * (Probability.avg F) ^ 4) ≤
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 4) := by
  let G : HVertex ι V → ℝ := fun x => fourierLevel B F i.1 x
  have hres :
      Probability.avg (fun x : HVertex ι V => (F x - G x) ^ 2) =
        Probability.avg F - Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
    calc
      Probability.avg (fun x : HVertex ι V => (F x - G x) ^ 2)
          = Probability.avg (fun x : HVertex ι V => F x ^ 2) -
              Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
            dsimp [G]
            rw [avg_sub_fourierLevel_sq B hB F i]
      _ = Probability.avg F - Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
            rw [avg_sq_eq_avg_of_forall_eq_zero_or_one F hF]
  have hη_le_δ :
      Probability.avg (fun x : HVertex ι V => G x ^ 2) ≤ Probability.avg F := by
    calc
      Probability.avg (fun x : HVertex ι V => G x ^ 2)
          ≤ Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
            dsimp [G]
            exact avg_fourierLevel_sq_le_avg_sq B hB F i
      _ = Probability.avg F := avg_sq_eq_avg_of_forall_eq_zero_or_one F hF
  exact fourthMoment_lower_paper_of_boolean_residual F G hF rfl rfl hres hδpos hη_le_δ

end Grassmann.Pseudorandom
