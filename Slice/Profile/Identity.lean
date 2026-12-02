import Probability.Average.Basic
import Slice.Compression.StepEnergy
import Slice.Walk
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.IdentityHelpers
import Slice.CoordIndicator
import Slice.Card
import Slice.Lp.L2Inner
import Slice.Lp.L2InnerCentered
import Slice.MeanCoordIndicator
import Slice.MarkovOp
import Slice.Profile.Energy.UpperBound
import Slice.Profile.VarianceConvex
import Slice.Profile.Energy.Convex
import Slice.Profile.Variance
import Slice.Profile.PsiEigen
import Slice.Profile.Degree1Projection
import Slice.Profile.Degree1Span
import Slice.Profile.Energy.Decomposition
import Slice.Profile.ProjOrth
import Slice.Profile.SpectralTheorems
import Slice.Profile.Energy.SpectralFormulas
import Slice.Profile.VarianceFormula
import Slice.Profile.VectorInequality

/-!
# The profile inequality

The profile variance of `f` on `Slice n m` is the sum `∑_{p<q} (α_p - α_q)²` of squared
differences of its conditional expectations. This file proves the profile inequality
`E(f) ≥ (n-1)/(n(n-m)²) · ProfileVariance(f)` (`profileInequality`), equality for degree-1
functions (`profileEquality_degree1`), and checks the constant on dictators
(`profileIdentity_dictator`, `profileIdentity_dictator_check`).
-/

open Finset

namespace Slice
open Probability

open BigOperators Real Slice

variable {n m : ℕ}

/-- **Profile inequality.** For `1 < m < n` and every `f : Slice n m → ℝ`,
`E(f) ≥ (n-1) / (n · (n-m)²) · ProfileVariance(f)`. It combines the Poincaré bound
`E(f) ≥ spectralGap · ‖f^{=1}‖₂²` with the formula expressing the profile variance through
`‖f^{=1}‖₂²`. -/
theorem profileInequality (hm : 1 < m) (hmn : m < n)
    (f : Slice n m → ℝ) :
    energy f ≥
      ((n - 1 : ℝ) / ((n : ℝ) * (n - m : ℝ) ^ 2)) * profileVariance f := by
  -- Poincaré: `energy f ≥ spectralGap n m · ‖f^{=1}‖₂²`
  have h_energy_lb : energy f ≥ spectralGap n m * l2NormSq (f^{=1}) :=
    energy_degree1_decomposition hm hmn f

  -- `profileVariance f = n²(n-m)/(m(n-1)) · ‖f^{=1}‖₂²`
  have h_profile : profileVariance f =
      ((n : ℝ) ^ 2 * (n - m : ℝ) / ((m : ℝ) * (n - 1 : ℝ))) * l2NormSq (f^{=1}) :=
    profileVariance_eq_l2norm_degree1 hm hmn f

  -- Solving the second identity for `‖f^{=1}‖₂²` and substituting into the first,
  --   energy f ≥ n/(m(n-m)) · m(n-1)/(n²(n-m)) · profileVariance f
  --            = (n-1)/(n(n-m)²) · profileVariance f

  have hn : (n : ℝ) ≠ 0 := by simp; omega
  have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
  have h_nmr : (n - m : ℝ) ≠ 0 := by
    have h : m < n := hmn
    have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt h)).symm
    rw [this]
    simp
    omega
  have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
    have h1 : 1 < n := by omega
    have h2 : 1 < (n : ℝ) := by exact_mod_cast h1
    linarith

  calc energy f
    _ ≥ spectralGap n m * l2NormSq (f^{=1}) := h_energy_lb
    _ = (n : ℝ) / ((m : ℝ) * (n - m : ℝ)) * l2NormSq (f^{=1}) := by
        rfl  -- spectralGap is defined as n / (m * (n-m))
    _ = (n : ℝ) / ((m : ℝ) * (n - m : ℝ)) *
        (((m : ℝ) * (n - 1 : ℝ)) / ((n : ℝ) ^ 2 * (n - m : ℝ)) * profileVariance f) := by
      -- solve `h_profile` for `‖f^{=1}‖₂²`
      have h_solve : l2NormSq (f^{=1}) =
          ((m : ℝ) * (n - 1 : ℝ)) / ((n : ℝ) ^ 2 * (n - m : ℝ)) * profileVariance f := by
        have h_coeff_nz : ((n : ℝ) ^ 2 * (n - m : ℝ) / ((m : ℝ) * (n - 1 : ℝ))) ≠ 0 := by
          apply div_ne_zero
          · apply mul_ne_zero
            · apply pow_ne_zero; exact hn
            · exact h_nmr
          · apply mul_ne_zero
            · exact hm_pos
            · exact h_nm1
        rw [h_profile]
        field_simp [h_coeff_nz]
      rw [h_solve]
    _ = ((n - 1 : ℝ) / ((n : ℝ) * (n - m : ℝ) ^ 2)) * profileVariance f := by
      -- n/(m(n-m)) · m(n-1)/(n²(n-m)) = (n-1)/(n(n-m)²)
      field_simp [hn, hm_pos, h_nmr, h_nm1]

/--
**Profile equality for degree-1 functions.** For `1 < m < n` and `f` in
`span{1, ψ₁, ..., ψₙ}`, the profile inequality is an equality:

  E(f) = (n-1) / (n · (n-m)²) · ProfileVariance(f).

In particular dictators attain the bound of `profileInequality`.

Proof: for degree-1 functions the Poincaré inequality is an equality, since there is no
component of degree at least 2.
-/
theorem profileEquality_degree1 (hm : 1 < m) (hmn : m < n)
    (f : Slice n m → ℝ)
    (h_deg1 : ∃ c : Fin n → ℝ, ∀ S, f S = mean f + ∑ i, c i * centeredCoordIndicator i S) :
    energy f =
      ((n - 1 : ℝ) / ((n : ℝ) * (n - m : ℝ) ^ 2)) * profileVariance f := by
  -- As in `profileInequality`, but for degree-1 `f` the Poincaré step is an equality.
  have h_energy : energy f = spectralGap n m * l2NormSq (f^{=1}) := by
    obtain ⟨c, hc⟩ := h_deg1

    -- Define g = f - mean(f), which is in span{ψ_i}
    let g := fun S => f S - mean f

    have h_g_span : ∃ d : Fin n → ℝ, ∀ S, g S = ∑ i, d i * centeredCoordIndicator i S := by
      use c
      intro S
      simp only [g]
      rw [hc]
      ring

    -- `E(f) = E(g)`: the energy of a constant is 0
    have h_energy_eq : energy f = energy g := by
      exact energy_eq_energy_sub_mean (by omega : 0 < m) hmn f

    -- `E(g) = spectralGap · ‖g‖²`
    have h_energy_g : energy g = spectralGap n m * l2NormSq g := by
      exact energy_of_span_centeredCoord hm hmn g h_g_span

    -- `g^{=1} = g`: the projection is the identity on the span
    have h_proj_g : g^{=1} = g := by
      exact degree1Proj_eq_self_on_span hm hmn g h_g_span

    -- `f^{=1} = g`, since `⟨f, ψ_i⟩ = ⟨g, ψ_i⟩` for all `i`
    have h_f_proj_eq_g : f^{=1} = g := by
      rw [← h_proj_g]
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
          simp only [g]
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
        have h_const : ∑ x : Slice n m, mean f * centeredCoordIndicator i x =
                       mean f * ∑ x : Slice n m, centeredCoordIndicator i x := by
          rw [← Finset.mul_sum]
        rw [h_const]
        have h_mean_zero : ∑ x : Slice n m, centeredCoordIndicator i x = 0 := by
          have h := mean_centeredCoordIndicator (by omega : 0 < m) (by omega : m ≤ n) i
          unfold mean avg at h
          have h_card_pos : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
            simp [Nat.cast_eq_zero]
            exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
          field_simp [h_card_pos] at h
          simp only [mul_zero] at h
          exact h
        rw [h_mean_zero, mul_zero, add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [h_inner_eq]

    rw [h_energy_eq, h_energy_g, ← h_f_proj_eq_g]

  have h_profile : profileVariance f =
      ((n : ℝ) ^ 2 * (n - m : ℝ) / ((m : ℝ) * (n - 1 : ℝ))) * l2NormSq (f^{=1}) := by
    exact profileVariance_eq_l2norm_degree1 hm hmn f

  rw [h_energy, h_profile]
  unfold spectralGap
  -- Algebraic verification (same as in `profileInequality`)
  have hn : (n : ℝ) ≠ 0 := by simp; omega
  have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
  have h_nmr : (n - m : ℝ) ≠ 0 := by
    have h : m < n := hmn
    have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt h)).symm
    rw [this]
    simp
    omega
  have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
    have h1 : 1 < n := by omega
    have h2 : 1 < (n : ℝ) := by exact_mod_cast h1
    linarith
  field_simp [hn, hm_pos, h_nmr, h_nm1]

/--
Energy and profile variance of a dictator. For `1 < m < n` and the dictator
`x_j = 1_{j ∈ S}`, `E(x_j) = 1/n` and `ProfileVariance(x_j) = (n-m)²/(n-1)`.

The profile of `x_j` is `α_j = 1` and `α_i = (m-1)/(n-1)` for `i ≠ j`. The energy comes from
`x_j = m/n + ψ_j` and the spectral formula `E(ψ_j) = spectralGap · ‖ψ_j‖₂²`; the profile
variance from `profileVariance_eq_l2norm_degree1` and `x_j^{=1} = ψ_j`.
-/
lemma profileIdentity_dictator (hm : 1 < m) (hmn : m < n) (j : Fin n) :
    let U := (Finset.univ : Finset (Slice n m)).filter (fun S => j ∈ S.1)
    energy (indicator U) = (1 : ℝ) / (n : ℝ) ∧
    profileVariance (indicator U) = (n - m : ℝ) ^ 2 / (n - 1 : ℝ) := by
  intro U
  -- `indicator U = coordIndicator j`
  have h_eq : indicator U = coordIndicator j := by
    ext S
    unfold indicator coordIndicator
    simp [U]

  constructor
  · -- Energy of dictator: E(x_j) = 1/n
    rw [h_eq]
    -- x_j = m/n + ψ_j, so energy(x_j) = energy(ψ_j)
    have h_coord_decomp : (coordIndicator (n := n) (m := m) j : Slice n m → ℝ) =
                          (fun _ => (m : ℝ) / (n : ℝ)) + (centeredCoordIndicator (n := n) (m := m) j) := by
      ext S
      simp only [coordIndicator, centeredCoordIndicator, Pi.add_apply]
      by_cases h : j ∈ S.val
      · simp [h]
      · simp [h]
    rw [h_coord_decomp]
    -- energy of constant + centered function = energy of centered function
    have h_energy_const : energy ((fun _ : Slice n m => (m : ℝ) / (n : ℝ)) + centeredCoordIndicator (n := n) (m := m) j) =
                          energy (centeredCoordIndicator (n := n) (m := m) j) := by
      have h := energy_add_const (by omega : 0 < m) hmn (centeredCoordIndicator (n := n) (m := m) j) ((m : ℝ) / (n : ℝ))
      convert h using 2
      ext S
      simp only [Pi.add_apply]
      ring
    rw [h_energy_const]
    -- spectral gap formula: `energy(ψ_j) = spectralGap · ‖ψ_j‖²`
    have h_span : ∃ d : Fin n → ℝ, ∀ S, centeredCoordIndicator (n := n) (m := m) j S = ∑ i, d i * centeredCoordIndicator (n := n) (m := m) i S := by
      use fun i => if i = j then 1 else 0
      intro S
      trans (∑ i : Fin n, (if i = j then (1:ℝ) else 0) * centeredCoordIndicator (n := n) (m := m) i S)
      · symm
        calc ∑ i : Fin n, (if i = j then (1:ℝ) else 0) * centeredCoordIndicator (n := n) (m := m) i S
            = ∑ i : Fin n, if i = j then centeredCoordIndicator (n := n) (m := m) i S else 0 := by
                apply Finset.sum_congr rfl
                intro i _
                by_cases h : i = j <;> simp [h]
          _ = centeredCoordIndicator (n := n) (m := m) j S := by
                have : ∑ i : Fin n, (if i = j then centeredCoordIndicator (n := n) (m := m) i S else 0) =
                       ∑ i ∈ Finset.univ, (if j = i then centeredCoordIndicator (n := n) (m := m) i S else 0) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  by_cases h : i = j
                  · simp [h]
                  · simp [h, Ne.symm h]
                rw [this, Finset.sum_ite_eq]
                simp [Finset.mem_univ]
      · rfl
    have h_energy := energy_of_span_centeredCoord hm hmn (centeredCoordIndicator (n := n) (m := m) j) h_span
    rw [h_energy]
    unfold spectralGap
    -- `‖ψ_j‖² = m(n-m)/n²`
    have h_norm := l2NormSq_centeredCoordIndicator (by omega : 0 < m) hmn j
    rw [h_norm]
    -- [n/(m(n-m))] · [m(n-m)/n²] = 1/n
    have hn : (n : ℝ) ≠ 0 := by simp; omega
    have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
    have h_nmr : (n - m : ℝ) ≠ 0 := by
      have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
      rw [this]; simp; omega
    field_simp [hn, hm_pos, h_nmr]

  · -- Profile variance of dictator: ∑_{p<q} (α_p - α_q)² where α_j = 1, α_i = (m-1)/(n-1) for i ≠ j
    rw [h_eq]
    have h_profile : profileVariance (coordIndicator (n := n) (m := m) j) =
        ((n : ℝ) ^ 2 * (n - m : ℝ) / ((m : ℝ) * (n - 1 : ℝ))) * l2NormSq ((coordIndicator (n := n) (m := m) j)^{=1}) := by
      exact profileVariance_eq_l2norm_degree1 hm hmn (coordIndicator (n := n) (m := m) j)
    rw [h_profile]

    -- `(coordIndicator j)^{=1} = ψ_j`
    have h_deg1_eq : (coordIndicator (n := n) (m := m) j)^{=1} = centeredCoordIndicator (n := n) (m := m) j := by
      have h_span : ∃ d : Fin n → ℝ, ∀ S, centeredCoordIndicator (n := n) (m := m) j S =
                     ∑ i, d i * centeredCoordIndicator (n := n) (m := m) i S := by
        use fun i => if i = j then 1 else 0
        intro S
        have : ∑ i : Fin n, (if i = j then (1:ℝ) else 0) * centeredCoordIndicator (n := n) (m := m) i S =
               centeredCoordIndicator (n := n) (m := m) j S := by
          trans (∑ i : Fin n, if i = j then centeredCoordIndicator (n := n) (m := m) i S else 0)
          · apply Finset.sum_congr rfl
            intro i _
            by_cases h : i = j <;> simp [h]
          · rw [Finset.sum_ite_eq']
            simp
        exact this.symm

      have h_proj_psi : (centeredCoordIndicator (n := n) (m := m) j)^{=1} = centeredCoordIndicator (n := n) (m := m) j :=
        degree1Proj_eq_self_on_span hm hmn (centeredCoordIndicator (n := n) (m := m) j) h_span

      -- `coordIndicator j = m/n + ψ_j`, and constants are orthogonal to each `ψ_i`
      have h_inner_eq : ∀ i : Fin n, l2Inner (coordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) =
                                      l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by
        intro i
        calc l2Inner (coordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i)
            = l2Inner ((fun _ => (m : ℝ) / (n : ℝ)) + centeredCoordIndicator (n := n) (m := m) j)
                      (centeredCoordIndicator (n := n) (m := m) i) := by
                congr 1
                ext S
                unfold coordIndicator centeredCoordIndicator
                simp only [Pi.add_apply]
                split_ifs <;> simp [coordIndicator] <;> assumption
          _ = l2Inner (fun _ => (m : ℝ) / (n : ℝ)) (centeredCoordIndicator (n := n) (m := m) i) +
              l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by
                unfold l2Inner avg
                rw [← add_div]
                congr 1
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro T _
                simp only [Pi.add_apply]
                ring
          _ = 0 + l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by
                congr 1
                -- Constants are orthogonal to centered coordinates
                unfold l2Inner avg
                rw [← Finset.mul_sum]
                have h_mean_zero : ∑ T : Slice n m, centeredCoordIndicator (n := n) (m := m) i T = 0 := by
                  have h := mean_centeredCoordIndicator (by omega : 0 < m) (le_of_lt hmn) i
                  unfold mean avg at h
                  have h_card_pos : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
                    simp; exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
                  field_simp [h_card_pos] at h
                  simpa using h
                simp [h_mean_zero]
          _ = l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by
                simp

      -- Since the inner products agree, the projections agree
      calc (coordIndicator (n := n) (m := m) j)^{=1}
          = (centeredCoordIndicator (n := n) (m := m) j)^{=1} := by
              ext S
              unfold degree1Projection
              simp only
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [h_inner_eq i]
        _ = centeredCoordIndicator (n := n) (m := m) j := by
              exact h_proj_psi

    rw [h_deg1_eq]
    have h_norm := l2NormSq_centeredCoordIndicator (by omega : 0 < m) hmn j
    rw [h_norm]
    -- [(n²(n-m))/(m(n-1))] · [m(n-m)/n²] = (n-m)²/(n-1)
    have hn : (n : ℝ) ≠ 0 := by simp; omega
    have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
    have h_nmr : (n - m : ℝ) ≠ 0 := by
      have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
      rw [this]; simp; omega
    have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
      have : 1 < n := by omega
      have : 1 < (n : ℝ) := by exact_mod_cast this
      linarith
    field_simp [hn, hm_pos, h_nmr, h_nm1]

/--
The profile inequality is an equality for dictators: for `1 < m < n`,
`E(x_j) = (n-1)/(n(n-m)²) · ProfileVariance(x_j)`, since
`1/n = [(n-1)/(n(n-m)²)] · [(n-m)²/(n-1)]` by `profileIdentity_dictator`.
-/
lemma profileIdentity_dictator_check (hm : 1 < m) (hmn : m < n) (j : Fin n) :
    let U := (Finset.univ : Finset (Slice n m)).filter (fun S => j ∈ S.1)
    energy (indicator U) =
      ((n - 1 : ℝ) / ((n : ℝ) * (n - m : ℝ) ^ 2)) * profileVariance (indicator U) := by
  intro U
  have ⟨h_energy, h_profile⟩ := profileIdentity_dictator hm hmn j
  rw [h_energy, h_profile]
  -- 1/n = [(n-1)/(n(n-m)²)] · [(n-m)²/(n-1)]: the (n-1) factors cancel,
  -- leaving (n-m)²/(n(n-m)²) = 1/n
  have hn : (n : ℝ) ≠ 0 := by simp; omega
  have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
    have : 1 < n := by omega
    have : 1 < (n : ℝ) := by exact_mod_cast this
    linarith
  have h_nmr : (n - m : ℝ) ≠ 0 := by
    have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
    rw [this]; simp; omega
  field_simp [hn, h_nm1, h_nmr]

end Slice
