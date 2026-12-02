import Grassmann.Pseudorandom.Theorem215.FourierBounds.GuardedSummandSignedMajorization

/-!
# Fiber bounds for paired coefficient sums, and vanishing outside the range of a row

Finite inequalities used in the proof of Lemma 7.2 (the bound on `Term₁` in Theorem 2.15) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). A sum `∑_{s,t} a(s) b(t) [f(s) = g(t)]` is regrouped by the common value of `f` and
`g` and bounded by the left fiber sums times a uniform bound on the right fiber sums, possibly
restricted to the values satisfying a predicate `support`. The second half shows that a sum of
paired Fourier coefficients `∑_{T₁,T₂} [M(T₁+T₂) = freq]` vanishes when `freq` is not in the range
of `dualFrequencyAction M`, so the indicator of that range can be inserted.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
If every left fiber sum `∑_{freqLeft s = a} coeffLeft s` is nonnegative and every right fiber sum
`∑_{freqRight t = a} coeffRight t` is at most `mass`, then the sum of
`coeffLeft s * coeffRight t` over the pairs with `freqLeft s = freqRight t` and
`support (freqLeft s)` is at most `mass` times the sum of the left fiber sums over the values
`a` satisfying `support`. The proof regroups by the common value, as in
`sum_pair_coeff_if_freq_eq_le_sum_fiber_mul_bound`.
-/
theorem sum_pair_coeff_if_freq_eq_support_le_sum_fiber_mul_bound
    {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α] [DecidableEq α]
    (support : α → Prop) [DecidablePred support]
    (coeffLeft : σ → ℝ) (coeffRight : τ → ℝ)
    (freqLeft : σ → α) (freqRight : τ → α) (mass : ℝ)
    (hleft_nonneg :
      ∀ a : α, 0 ≤
        ∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0))
    (hright_le :
      ∀ a : α,
        (∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)) ≤ mass) :
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0) *
          (if support (freqLeft s) then 1 else 0)) ≤
      (∑ a : α,
        (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
          (if support a then 1 else 0)) * mass := by
  classical
  let coeffLeftSupported : σ → ℝ := fun s =>
    coeffLeft s * (if support (freqLeft s) then 1 else 0)
  have hfiber : ∀ a : α,
      (∑ s : σ, coeffLeftSupported s * (if freqLeft s = a then 1 else 0)) =
        (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
          (if support a then 1 else 0) := by
    intro a
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : freqLeft s = a
    · simp [coeffLeftSupported, hs]
    · simp [coeffLeftSupported, hs]
  have hleft_nonneg_supported :
      ∀ a : α, 0 ≤
        ∑ s : σ, coeffLeftSupported s * (if freqLeft s = a then 1 else 0) := by
    intro a
    rw [hfiber a]
    by_cases ha : support a
    · rw [ite_eq_left ha, mul_one]
      exact hleft_nonneg a
    · rw [ite_eq_right ha, mul_zero]
  have hmain :=
    sum_pair_coeff_if_freq_eq_le_sum_fiber_mul_bound
      coeffLeftSupported coeffRight freqLeft freqRight mass
      hleft_nonneg_supported hright_le
  have hleft :
      (∑ s : σ, ∑ t : τ,
        coeffLeftSupported s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0)) =
      (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0) *
          (if support (freqLeft s) then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    by_cases hs : support (freqLeft s)
    · simp [coeffLeftSupported, hs]
    · simp [coeffLeftSupported, hs]
  have hright :
      (∑ a : α,
        (∑ s : σ, coeffLeftSupported s * (if freqLeft s = a then 1 else 0))) *
          mass =
      (∑ a : α,
        (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
          (if support a then 1 else 0)) * mass := by
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact hfiber a
  rw [hleft, hright] at hmain
  exact hmain

/--
If `|right a| ≤ mass` for every `a`, then `∑_a left a * right a ≤ (∑_a |left a|) * mass`.
-/
theorem sum_mul_le_sum_abs_mul_bound
    {α : Type*} [Fintype α]
    (left right : α → ℝ) (mass : ℝ)
    (hright_abs_le : ∀ a : α, |right a| ≤ mass) :
    (∑ a : α, left a * right a) ≤
      (∑ a : α, |left a|) * mass := by
  calc
    (∑ a : α, left a * right a)
        ≤ ∑ a : α, |left a| * mass := by
          apply Finset.sum_le_sum
          intro a _
          calc
            left a * right a ≤ |left a * right a| := le_abs_self _
            _ = |left a| * |right a| := by rw [abs_mul]
            _ ≤ |left a| * mass :=
              mul_le_mul_of_nonneg_left (hright_abs_le a) (abs_nonneg _)
    _ = (∑ a : α, |left a|) * mass := by
          rw [Finset.sum_mul]

/--
If every right fiber sum has absolute value at most `mass`, then the sum of
`coeffLeft s * coeffRight t` over the pairs with `freqLeft s = freqRight t` is at most `mass`
times the sum of the absolute values of the left fiber sums.
-/
theorem sum_pair_coeff_if_freq_eq_le_sum_abs_fiber_mul_bound
    {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α] [DecidableEq α]
    (coeffLeft : σ → ℝ) (coeffRight : τ → ℝ)
    (freqLeft : σ → α) (freqRight : τ → α) (mass : ℝ)
    (hright_abs_le :
      ∀ a : α,
        |∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)| ≤ mass) :
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0)) ≤
      (∑ a : α,
        |∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)|) * mass := by
  classical
  let leftFiber : α → ℝ := fun a =>
    ∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)
  let rightFiber : α → ℝ := fun a =>
    ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)
  have hregroup :
      (∑ s : σ, ∑ t : τ,
          coeffLeft s * coeffRight t *
            (if freqLeft s = freqRight t then 1 else 0)) =
        ∑ a : α, leftFiber a * rightFiber a := by
    exact
      sum_pair_coeff_if_freq_eq_eq_sum_fiber_mul
        coeffLeft coeffRight freqLeft freqRight
  exact
    hregroup.le.trans
      (sum_mul_le_sum_abs_mul_bound leftFiber rightFiber mass hright_abs_le)

/--
The bound of `sum_pair_coeff_if_freq_eq_le_sum_abs_fiber_mul_bound` restricted to the pairs with
`support (freqLeft s)`: the right side sums the absolute left fiber sums only over the values `a`
satisfying `support`.
-/
theorem sum_pair_coeff_if_freq_eq_support_le_sum_abs_fiber_mul_bound
    {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α] [DecidableEq α]
    (support : α → Prop) [DecidablePred support]
    (coeffLeft : σ → ℝ) (coeffRight : τ → ℝ)
    (freqLeft : σ → α) (freqRight : τ → α) (mass : ℝ)
    (hright_abs_le :
      ∀ a : α,
        |∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)| ≤ mass) :
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0) *
          (if support (freqLeft s) then 1 else 0)) ≤
      (∑ a : α,
        |∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)| *
          (if support a then 1 else 0)) * mass := by
  classical
  let leftFiber : α → ℝ := fun a =>
    (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
      (if support a then 1 else 0)
  let rightFiber : α → ℝ := fun a =>
    ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)
  have hregroup :
      (∑ s : σ, ∑ t : τ,
          coeffLeft s * coeffRight t *
            (if freqLeft s = freqRight t then 1 else 0) *
            (if support (freqLeft s) then 1 else 0)) =
        ∑ a : α, leftFiber a * rightFiber a := by
    exact
      (sum_pair_coeff_if_freq_eq_support_eq_sum_fiber_mul
        support coeffLeft coeffRight freqLeft freqRight)
  have hbound :
      (∑ a : α, leftFiber a * rightFiber a) ≤
        (∑ a : α, |leftFiber a|) * mass :=
    sum_mul_le_sum_abs_mul_bound leftFiber rightFiber mass hright_abs_le
  have habs :
      (∑ a : α, |leftFiber a|) =
        ∑ a : α,
          |∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)| *
            (if support a then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : support a
    · simp [leftFiber, ha]
    · simp [leftFiber, ha]
  calc
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0) *
          (if support (freqLeft s) then 1 else 0))
        = ∑ a : α, leftFiber a * rightFiber a := hregroup
    _ ≤ (∑ a : α, |leftFiber a|) * mass := hbound
    _ =
        (∑ a : α,
          |∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)| *
            (if support a then 1 else 0)) * mass := by
          rw [habs]

/--
If `freq` is not in the range of `dualFrequencyAction M`, then
`∑_{T₁,T₂} coeffLeft T₁ * coeffRight T₂ * [dualFrequencyAction M (T₁ + T₂) = freq] = 0`, since no
term satisfies the condition.
-/
theorem sum_pair_coeff_if_dualFrequencyAction_eq_of_not_mem_range
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (M : (ι → F2) →ₗ[F2] (κ → F2))
    (coeffLeft coeffRight : (ι → V) → ℝ) (freq : κ → V)
    (hfreq : freq ∉ Set.range (fun T : ι → V => dualFrequencyAction M T)) :
    (∑ T1 : ι → V, ∑ T2 : ι → V,
      coeffLeft T1 * coeffRight T2 *
        (if dualFrequencyAction M (fun k => T1 k + T2 k) = freq then
          1 else 0)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro T1 _
  apply Finset.sum_eq_zero
  intro T2 _
  have hne :
      dualFrequencyAction M (fun k => T1 k + T2 k) ≠ freq := by
    intro h
    exact hfreq ⟨fun k => T1 k + T2 k, h⟩
  rw [ite_eq_right hne]
  ring

open Boolean
/--
The case of `sum_pair_coeff_if_dualFrequencyAction_eq_of_not_mem_range` for the zoom-level
Fourier coefficients and the coefficient map of row `s` of `termOneCreprFin data` (the
coordinates of basis (26)): the paired sum over `T₂, T₄` at a frequency outside the range of that
row vanishes.
-/
theorem MainTheorem.FourierBounds.termOneCreprFin_sourcePair_freq_eq_zero_of_not_mem_range
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4) (freq : Fin (Fintype.card data.form18BasisIndex) → V)
    (hfreq :
      freq ∉ Set.range (fun T : Fin idx.1 → V =>
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s) T)) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
              (fun k => T2 k + T4 k) = freq then
          1 else 0)) = 0 := by
  exact
    sum_pair_coeff_if_dualFrequencyAction_eq_of_not_mem_range
      (M := MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
      (coeffLeft := fun T : Fin idx.1 → V =>
        fourierCoeff B (theorem213ZoomLevelTable F idx) T)
      (coeffRight := fun T : Fin idx.1 → V =>
        fourierCoeff B (theorem213ZoomLevelTable F idx) T)
      freq hfreq

/--
A paired coefficient sum `∑_{T₁,T₂} [dualFrequencyAction M (T₁ + T₂) = freq]` is unchanged when
multiplied by the indicator that `freq` lies in the range of `dualFrequencyAction M`.
-/
theorem sum_pair_coeff_if_dualFrequencyAction_eq_rangeIndicator
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (M : (ι → F2) →ₗ[F2] (κ → F2))
    (coeffLeft coeffRight : (ι → V) → ℝ) (freq : κ → V) :
    (∑ T1 : ι → V, ∑ T2 : ι → V,
      coeffLeft T1 * coeffRight T2 *
        (if dualFrequencyAction M (fun k => T1 k + T2 k) = freq then
          1 else 0)) =
      (∑ T1 : ι → V, ∑ T2 : ι → V,
        coeffLeft T1 * coeffRight T2 *
          (if dualFrequencyAction M (fun k => T1 k + T2 k) = freq then
            1 else 0)) *
        (if freq ∈ Set.range (fun T : ι → V => dualFrequencyAction M T) then
          1 else 0) := by
  classical
  by_cases hfreq : freq ∈ Set.range (fun T : ι → V => dualFrequencyAction M T)
  · rw [ite_eq_left hfreq, mul_one]
  · rw [ite_eq_right hfreq,
      sum_pair_coeff_if_dualFrequencyAction_eq_of_not_mem_range
        M coeffLeft coeffRight freq hfreq]
    ring

open Boolean
/--
For fixed `T₁, T₃`, the sum over `T₂, T₄` of the four zoom-level Fourier coefficients with
`M₃(T₂ + T₄) = M₁(T₁ + T₃)` (rows 2 and 0 of `termOneCreprFin data`) is unchanged when
multiplied by the indicator that `M₁(T₁ + T₃)` lies in the range of the `M₃` row. Used for
`Term₁`.
-/
theorem MainTheorem.FourierBounds.termOne_rowTwoFiber_eq_rowTwoRangeIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k => T1 k + T3 k) then
          1 else 0)) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          (if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                (fun k => T2 k + T4 k) =
              dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                (fun k => T1 k + T3 k) then
            1 else 0) *
          (if
              dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                  (fun k => T1 k + T3 k) ∈
                Set.range (fun T : Fin idx.1 → V =>
                  dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) T) then
            1 else 0) := by
  classical
  let M2 :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2
  let freq : Fin (Fintype.card data.form18BasisIndex) → V :=
    dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
      (fun k => T1 k + T3 k)
  by_cases hfreq : freq ∈ Set.range (fun T : Fin idx.1 → V =>
      dualFrequencyAction M2 T)
  · rw [ite_eq_left hfreq]
    apply Finset.sum_congr rfl
    intro T2 _
    apply Finset.sum_congr rfl
    intro T4 _
    ring
  · have hzero :
        (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T2) *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction M2 (fun k => T2 k + T4 k) = freq then
              1 else 0)) = 0 := by
      exact
        sum_pair_coeff_if_dualFrequencyAction_eq_of_not_mem_range
          (M := M2)
          (coeffLeft := fun T2 : Fin idx.1 → V =>
            fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T2)
          (coeffRight := fun T4 : Fin idx.1 → V =>
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4)
          freq hfreq
    rw [ite_eq_right hfreq]
    calc
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          (if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                (fun k => T2 k + T4 k) =
              dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                (fun k => T1 k + T3 k) then
            1 else 0))
          = ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
              (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                  fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T2) *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                (if dualFrequencyAction M2 (fun k => T2 k + T4 k) = freq then
                  1 else 0) := by
            apply Finset.sum_congr rfl
            intro T2 _
            apply Finset.sum_congr rfl
            intro T4 _
            ring
      _ = 0 := hzero
      _ = ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
              (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
              (if dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                    (fun k => T2 k + T4 k) =
                  dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                    (fun k => T1 k + T3 k) then
                1 else 0) * 0 := by
            simp


end Grassmann.Pseudorandom
