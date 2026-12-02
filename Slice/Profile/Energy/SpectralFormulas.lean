import Probability.Average.Basic
import Slice.Walk
import Mathlib.Basic.Real.Basic
import Slice.CoordIndicator
import Slice.Card
import Slice.Lp.L2Inner
import Slice.Lp.L2InnerCentered
import Slice.MeanCoordIndicator
import Slice.MarkovOp
import Slice.Conditional.Expectation
import Slice.Profile.PsiEigen
import Slice.Profile.Degree1Projection
import Slice.Profile.Degree1Span
import Slice.Profile.Energy.Decomposition
import Slice.Profile.SpectralTheorems

/-!
# Energy in terms of the degree-1 component

The energy bound `E(f) ≥ (n / (m(n-m))) · ‖f^{=1}‖₂²`, with equality for functions of
slice-degree at most 1, and the expression of the conditional expectation `α_i` through the
centered coordinate indicator `ψ_i`.
-/

open Finset

namespace Slice
open Probability

open BigOperators Real Slice

variable {n m : ℕ}

/-! ## Energy-Spectral Formulas -/

/--
Energy of a function in terms of its degree-1 component: for `1 < m < n`,

  E(f) ≥ (1 - λ₁) · ‖f^{=1}‖₂² = (n / (m(n-m))) · ‖f^{=1}‖₂².

Equality holds when `f` has slice-degree at most 1 (`energy_degree1_exact`).

Proof: the energy and the degree-1 projection do not change when the mean is subtracted, and
`energy_ge_energy_degree1` is the Poincaré inequality for zero-mean functions.
-/
lemma energy_degree1_decomposition (hm : 1 < m) (hmn : m < n) (f : Slice n m → ℝ) :
    energy f ≥ spectralGap n m * l2NormSq (f^{=1}) := by
  -- The energy is unchanged by subtracting the mean.
  rw [energy_eq_energy_sub_mean (by omega : 0 < m) hmn f]

  -- The degree-1 projection is the same for `f` and `f - μ(f)`.
  have h_proj_eq : (fun S => f S - mean f)^{=1} = f^{=1} := by
    unfold degree1Projection
    ext S
    -- The projection is linear, and projection of constants is 0
    simp only
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    -- ⟨f - μ(f), ψ_i⟩ = ⟨f, ψ_i⟩ - μ(f)·⟨1, ψ_i⟩ = ⟨f, ψ_i⟩ (since ψ_i has zero mean)
    unfold l2Inner avg
    simp only
    have h_expand : ∑ S' : Slice n m, (f S' - mean f) * centeredCoordIndicator i S' =
                    ∑ S' : Slice n m, f S' * centeredCoordIndicator i S' -
                    mean f * ∑ S' : Slice n m, centeredCoordIndicator i S' := by
      conv_lhs => arg 2; ext S'; rw [sub_mul]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h_expand]
    -- ∑ S', ψ_i(S') = 0 by mean_centeredCoordIndicator
    have h_zero : ∑ S' : Slice n m, centeredCoordIndicator i S' = 0 := by
      have h_mean := mean_centeredCoordIndicator (by omega : 0 < m) (le_of_lt hmn) i
      unfold mean avg at h_mean
      have h_card_pos : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
        simp [Nat.cast_eq_zero]
        exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
      field_simp [h_card_pos] at h_mean
      simp at h_mean
      exact h_mean
    rw [h_zero, mul_zero, sub_zero]

  rw [← h_proj_eq]

  -- Poincaré inequality for the zero-mean function `f - μ(f)`.

  -- g = f - mean f has mean 0
  have h_mean_g : mean (fun S => f S - mean f) = 0 := by
    have h_card_pos_nat : 0 < Fintype.card (Slice n m) := by
      simpa [Slice.card] using (Nat.choose_pos (by omega : m ≤ n))
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n m) := by
      exact_mod_cast h_card_pos_nat
    unfold mean avg
    have h1 : ∑ S : Slice n m, (f S - Finset.univ.sum f / ↑(Fintype.card (Slice n m))) =
              ∑ S : Slice n m, f S - ∑ S : Slice n m, (Finset.univ.sum f / ↑(Fintype.card (Slice n m))) := by
      rw [Finset.sum_sub_distrib]
    rw [h1]
    have h2 : ∑ S : Slice n m, (Finset.univ.sum f / ↑(Fintype.card (Slice n m))) =
              ↑(Fintype.card (Slice n m)) * (Finset.univ.sum f / ↑(Fintype.card (Slice n m))) := by
      rw [Finset.sum_const, Finset.card_univ]
      simp only [nsmul_eq_mul]
    rw [h2]
    field_simp [ne_of_gt h_card_pos]
    ring

  exact energy_ge_energy_degree1 hm hmn (fun S => f S - mean f)

/--
For `1 < m < n` and `f` of degree at most 1, i.e. `f = μ(f) + ∑_i c_i · ψ_i`, the energy
equals `spectralGap n m · ‖f^{=1}‖₂²`.
-/
lemma energy_degree1_exact (hm : 1 < m) (hmn : m < n) (f : Slice n m → ℝ)
    (h_deg1 : ∃ c : Fin n → ℝ, ∀ S, f S = (mean f) + ∑ i : Fin n, c i * centeredCoordIndicator i S) :
    energy f = spectralGap n m * l2NormSq (f^{=1}) := by
  -- The ψ_i are eigenfunctions of the walk operator P with the common eigenvalue
  -- λ_1 = 1 - spectralGap = 1 - n/(m(n-m)). Hence for g ∈ span{ψ_i},
  -- E(g) = ⟨g, (I-P)g⟩ = (1-λ_1)‖g‖² = spectralGap · ‖g‖², and g^{=1} = g.
  obtain ⟨c, hc⟩ := h_deg1

  let g := fun S => f S - mean f

  -- `g` lies in `span{ψ_i}`
  have h_g_span : ∃ d : Fin n → ℝ, ∀ S, g S = ∑ i, d i * centeredCoordIndicator i S := by
    use c
    intro S
    simp only [g]
    rw [hc]
    ring

  -- `g` has mean zero
  have h_mean_g : mean g = 0 := by
    unfold mean avg
    have h_expand : ∑ S : Slice n m, (f S - mean f) = ∑ S : Slice n m, f S - ∑ S : Slice n m, mean f := by
      rw [Finset.sum_sub_distrib]
    rw [h_expand]
    have h_mean_def : ∑ S : Slice n m, f S = mean f * (Fintype.card (Slice n m) : ℝ) := by
      unfold mean avg
      have h_card_pos : (0 : ℝ) < Fintype.card (Slice n m) := by
        have h_pos : 0 < n.choose m := Nat.choose_pos (Nat.le_of_lt hmn)
        have h_slice_card : Fintype.card (Slice n m) = n.choose m := Slice.card
        rw [h_slice_card]
        exact Nat.cast_pos.mpr h_pos
      rw [div_mul_cancel₀ _ (ne_of_gt h_card_pos)]
    rw [h_mean_def]
    have h_sum_const : ∑ S : Slice n m, mean f = mean f * (Fintype.card (Slice n m) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ]
      rw [nsmul_eq_mul]
      ring
    rw [h_sum_const]
    ring

  -- `E(f) = E(g)`
  have h_energy_eq : energy f = energy g := by
    exact energy_eq_energy_sub_mean (by omega : 0 < m) hmn f

  -- `E(g) = spectralGap · ‖g‖²`
  have h_energy_g : energy g = spectralGap n m * l2NormSq g := by
    exact energy_of_span_centeredCoord hm hmn g h_g_span

  -- `g^{=1} = g`: the projection is the identity on its range
  have h_proj_g : g^{=1} = g := by
    exact degree1Proj_eq_self_on_span hm hmn g h_g_span

  -- `f^{=1} = g`
  have h_f_proj_eq_g : f^{=1} = g := by
    rw [← h_proj_g]
    -- Show f^{=1} = g^{=1} by proving ⟨f, ψ_i⟩ = ⟨g, ψ_i⟩ for all i
    funext S
    unfold degree1Projection
    simp only []
    have h_inner_eq : ∀ i : Fin n, l2Inner f (centeredCoordIndicator i) = l2Inner g (centeredCoordIndicator i) := by
      intro i
      unfold l2Inner avg
      have h_expand : ∑ x : Slice n m, f x * centeredCoordIndicator i x =
                      ∑ x : Slice n m, (g x + mean f) * centeredCoordIndicator i x := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [h_expand]
      have h_distrib : ∑ x : Slice n m, (g x + mean f) * centeredCoordIndicator i x =
                       ∑ x : Slice n m, g x * centeredCoordIndicator i x +
                       ∑ x : Slice n m, mean f * centeredCoordIndicator i x := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [h_distrib]
      -- The second term is zero because ∑_x ψ_i(x) = 0
      have h_zero_sum : ∑ x : Slice n m, mean f * centeredCoordIndicator i x = 0 := by
        rw [← Finset.mul_sum]
        have h_mean_zero := mean_centeredCoordIndicator (by omega : 0 < m) (le_of_lt hmn) i
        unfold mean avg at h_mean_zero
        have h_card_pos : (0 : ℝ) < Fintype.card (Slice n m) := by
          have h_pos : 0 < n.choose m := Nat.choose_pos (Nat.le_of_lt hmn)
          have h_slice_card : Fintype.card (Slice n m) = n.choose m := Slice.card
          rw [h_slice_card]
          exact Nat.cast_pos.mpr h_pos
        have h_sum_zero : ∑ x : Slice n m, centeredCoordIndicator i x = 0 := by
          by_contra h_ne
          have : (∑ x : Slice n m, centeredCoordIndicator i x) / Fintype.card (Slice n m) ≠ 0 := by
            rw [div_ne_zero_iff]
            constructor
            · exact h_ne
            · exact ne_of_gt h_card_pos
          contradiction
        rw [h_sum_zero]
        ring
      rw [h_zero_sum, add_zero]
    simp_rw [h_inner_eq]

  calc energy f = energy g := h_energy_eq
    _ = spectralGap n m * l2NormSq g := h_energy_g
    _ = spectralGap n m * l2NormSq (f^{=1}) := by rw [h_f_proj_eq_g]

/--
The conditional expectation in terms of the centered coordinate indicator: for `0 < m ≤ n`,

  α_i = (n/m)·⟨f, ψ_i⟩ + E[f].

This follows from `conditionalExpectation_eq_inner` (`α_i = (n/m)·⟨f, x_i⟩`) and
`x_i = ψ_i + m/n`, which gives `⟨f, x_i⟩ = ⟨f, ψ_i⟩ + (m/n)·E[f]`.
-/
lemma conditionalExpectation_eq_centered (hm : 0 < m) (hmn : m ≤ n) (f : Slice n m → ℝ) (i : Fin n) :
    conditionalExpectation f i =
      ((n : ℝ) / (m : ℝ)) * l2Inner f (centeredCoordIndicator (n := n) (m := m) i) + mean f := by
  rw [conditionalExpectation_eq_inner hm hmn f i]
  -- Expand x_i = ψ_i + m/n
  have h_expand : l2Inner f (coordIndicator (n := n) (m := m) i) =
      l2Inner f (centeredCoordIndicator (n := n) (m := m) i) +
      (m : ℝ) / (n : ℝ) * mean f := by
    unfold l2Inner centeredCoordIndicator coordIndicator avg mean
    have h_split : ∀ S : Slice n m,
        f S * (if i ∈ S.1 then (1:ℝ) else 0) =
        f S * ((if i ∈ S.1 then (1:ℝ) else 0) - (m:ℝ)/(n:ℝ)) + f S * ((m:ℝ)/(n:ℝ)) := by
      intro S; ring
    conv_lhs => arg 1; arg 2; ext S; rw [h_split]
    rw [Finset.sum_add_distrib]
    have h_factor : ∑ S : Slice n m, f S * ((m:ℝ)/(n:ℝ)) =
        ((m:ℝ)/(n:ℝ)) * ∑ S : Slice n m, f S := by
      rw [Finset.mul_sum]; congr 1; ext S; ring
    rw [h_factor]
    rw [add_div]
    rw [mul_div_assoc]
    rfl
  rw [h_expand]
  -- (n/m) · [⟨f, ψ_i⟩ + (m/n)·E[f]] = (n/m)·⟨f, ψ_i⟩ + E[f]
  have h_nonzero_r : (m : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  have h_nonzero_n : (n : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  field_simp [h_nonzero_r, h_nonzero_n]


end Slice
