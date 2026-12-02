import Probability.Average.Basic
import Slice.Walk
import Mathlib.Basic.Real.Basic
import Slice.CoordIndicator
import Slice.Card
import Slice.Lp.L2Inner
import Slice.Lp.L2InnerCentered
import Slice.MarkovOp
import Slice.Profile.PsiEigen
import Slice.Profile.Degree1Projection
import Slice.Profile.Degree1Span
import Slice.Profile.Energy.Decomposition
import Slice.Profile.ProjOrth

/-!
# Spectral theorems for the Johnson walk

The degree-1 spectral facts for the one-step walk on `Slice n m`:

* `energy_of_span_centeredCoord`: on `span{ψ_i}`, `E(g) = spectralGap · ‖g‖₂²`.
* `degree1Proj_eq_self_on_span`: the degree-1 projection is the identity on `span{ψ_i}`.
* `energy_degree_decomposition`: `E(g) = E(g^{=1}) + E(g - g^{=1})`.
* `energy_ge_energy_degree1`: the Poincaré inequality `E(g) ≥ spectralGap · ‖g^{=1}‖₂²`.

## References

* P. Diaconis and M. Shahshahani, *Time to reach stationarity in the Bernoulli–Laplace
  diffusion model*, SIAM J. Math. Anal. 18 (1987).
-/

open scoped Slice.Markov
open Finset

namespace Slice
open Probability

open BigOperators Real Slice

variable {n m : ℕ}

/-! ## Spectral Theorems for Johnson Walk -/

/--
Energy on the degree-1 space. For `1 < m < n` and `g ∈ span{ψ_i}`,
`E(g) = spectralGap · ‖g‖₂²`.

Every `ψ_i` is an eigenfunction of the walk operator `P` with the common eigenvalue
`λ₁ = 1 - spectralGap` (`psi_eigen`), so by linearity `P g = λ₁ g`, and the Dirichlet identity
gives `E(g) = ⟨g, (I-P)g⟩ = (1-λ₁)‖g‖₂²`. This is a classical fact about the spectrum of the
Johnson scheme (see Diaconis and Shahshahani on the Bernoulli–Laplace diffusion model).
-/
theorem energy_of_span_centeredCoord (hm : 1 < m) (hmn : m < n)
    (g : Slice n m → ℝ)
    (h_span : ∃ d : Fin n → ℝ, ∀ S, g S = ∑ i, d i * centeredCoordIndicator i S) :
    energy g = spectralGap n m * l2NormSq g := by
    -- the canonical zero-sum representation of `g`
    obtain ⟨c, ⟨hc_sum, hc_rep⟩, _⟩ := span_centeredCoord_canonical_rep hm hmn g h_span

    -- Dirichlet identity
    have h_dirichlet : energy g = l2Inner g (fun S => g S - P g S) :=
      dirichlet_identity (by omega : 0 < m) hmn g

    -- `P g = λ_1 · g`, by linearity and `psi_eigen`
    have h_Pg : ∀ S, P g S = lambda1 n m * g S := by
      intro S
      calc P g S
          = P (fun T => ∑ i, c i * centeredCoordIndicator i T) S := by
            congr 1; ext T; exact hc_rep T
        _ = ((m : ℝ) * (n - m : ℝ))⁻¹ *
            ∑ ab ∈ (transitions S).attach,
              (∑ i, c i * centeredCoordIndicator i (step S ab.1.1 ab.1.2 ab.2)) := by
            unfold markovOp
            rfl
        _ = ((m : ℝ) * (n - m : ℝ))⁻¹ *
            ∑ ab ∈ (transitions S).attach,
              ∑ i, c i * centeredCoordIndicator i (step S ab.1.1 ab.1.2 ab.2) := by
            rfl
        _ = ((m : ℝ) * (n - m : ℝ))⁻¹ *
            ∑ i, c i * (∑ ab ∈ (transitions S).attach,
              centeredCoordIndicator i (step S ab.1.1 ab.1.2 ab.2)) := by
            congr 1
            conv_lhs => rw [Finset.sum_comm]
            congr 1 with i
            rw [← Finset.mul_sum]
        _ = ∑ i, c i * (((m : ℝ) * (n - m : ℝ))⁻¹ *
              (∑ ab ∈ (transitions S).attach,
                centeredCoordIndicator i (step S ab.1.1 ab.1.2 ab.2))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = ∑ i, c i * P (centeredCoordIndicator i) S := by
            apply Finset.sum_congr rfl
            intro i _
            unfold markovOp
            rfl
        _ = ∑ i, c i * (lambda1 n m * centeredCoordIndicator i S) := by
            congr 1; ext i
            rw [psi_eigen hm hmn i S]
        _ = lambda1 n m * (∑ i, c i * centeredCoordIndicator i S) := by
            trans (∑ i, lambda1 n m * (c i * centeredCoordIndicator i S))
            · congr 1; ext i; ring
            · rw [← Finset.mul_sum]
        _ = lambda1 n m * g S := by
            rw [← hc_rep S]

    -- the energy from the eigenfunction property
    calc energy g
        = l2Inner g (fun S => g S - P g S) := h_dirichlet
      _ = l2Inner g (fun S => g S - lambda1 n m * g S) := by
          congr; ext S; rw [h_Pg S]
      _ = l2Inner g (fun S => (1 - lambda1 n m) * g S) := by
          congr; ext S; ring
      _ = (1 - lambda1 n m) * l2Inner g g := by
          unfold l2Inner avg
          simp only
          trans (((1 - lambda1 n m) * ∑ S : Slice n m, g S * g S) / (Fintype.card (Slice n m) : ℝ))
          · congr 1
            calc ∑ S : Slice n m, g S * ((1 - lambda1 n m) * g S)
                = ∑ S : Slice n m, (1 - lambda1 n m) * (g S * g S) := by
                  congr 1; ext S; ring
              _ = (1 - lambda1 n m) * ∑ S : Slice n m, g S * g S := by
                  rw [← Finset.mul_sum]
          · rw [mul_div_assoc]
      _ = spectralGap n m * l2Inner g g := by
          rw [spectralGap_eq]
      _ = spectralGap n m * l2NormSq g := rfl


/--
The degree-1 projection is the identity on `span{ψ_i}`: for `1 < m < n` and `g` in the span,
`g^{=1} = g`.

Write `g = ∑_j c_j ψ_j` with `∑_j c_j = 0` (`span_centeredCoord_canonical_rep`). Then
`⟨g, ψ_i⟩ = c_i · m(n-m)/(n(n-1))` (`span_centeredCoord_inner_formula`), and the normalization
`n(n-1)/(m(n-m))` in `degree1Projection` cancels this factor, so `g^{=1} = ∑_i c_i ψ_i = g`.
-/
theorem degree1Proj_eq_self_on_span (hm : 1 < m) (hmn : m < n)
    (g : Slice n m → ℝ)
    (h_span : ∃ d : Fin n → ℝ, ∀ S, g S = ∑ i, d i * centeredCoordIndicator i S) :
    g^{=1} = g := by
  -- the canonical zero-sum representation of `g`
  obtain ⟨c, ⟨hc_sum, hc_rep⟩, _⟩ := span_centeredCoord_canonical_rep hm hmn g h_span

  ext S

  unfold degree1Projection
  simp only

  -- coeff * ∑_i ⟨g, ψ_i⟩ · ψ_i(S) = ∑_i c_i · ψ_i(S)
  let coeff := (n : ℝ) * (n - 1 : ℝ) / ((m : ℝ) * (n - m : ℝ))

  -- `⟨g, ψ_i⟩` from `span_centeredCoord_inner_formula`
  have h_inner : ∀ i, l2Inner g (centeredCoordIndicator i) =
                       c i * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) := by
    intro i
    exact span_centeredCoord_inner_formula hm hmn c g hc_sum hc_rep i

  calc coeff * ∑ i : Fin n, l2Inner g (centeredCoordIndicator i) * centeredCoordIndicator i S
      = coeff * ∑ i : Fin n, (c i * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)))) * centeredCoordIndicator i S := by
        congr 2 with i
        rw [h_inner i]
    _ = ∑ i : Fin n, coeff * ((c i * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)))) * centeredCoordIndicator i S) := by
        rw [Finset.mul_sum]
    _ = ∑ i : Fin n, (coeff * (c i * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ))))) * centeredCoordIndicator i S := by
        congr 1 with i
        ring
    _ = ∑ i : Fin n, c i * 1 * centeredCoordIndicator i S := by
        -- `coeff · C = 1` with `C = m(n-m)/(n(n-1))`
        congr 1 with i
        have h_cancel : coeff * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) = 1 := by
          unfold coeff
          have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
          have hnr_pos : ((n : ℝ) - (m : ℝ)) ≠ 0 := by
            have : m < n := hmn
            simp [sub_ne_zero]
            omega
          have hn_pos : (n : ℝ) ≠ 0 := by simp; omega
          have hn1_pos : ((n : ℝ) - 1) ≠ 0 := by
            have : 1 < n := Nat.lt_trans hm hmn
            simp [sub_ne_zero]
            omega
          field_simp [hm_pos, hnr_pos, hn_pos, hn1_pos]
        calc coeff * (c i * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)))) * centeredCoordIndicator i S
            = c i * (coeff * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)))) * centeredCoordIndicator i S := by ring
          _ = c i * 1 * centeredCoordIndicator i S := by rw [h_cancel]
    _ = ∑ i : Fin n, c i * centeredCoordIndicator i S := by
        congr 1 with i
        ring
    _ = g S := by
        rw [← hc_rep S]

/--
Polarization of the edge sum:

  edgeSum (f₁ + f₂) = edgeSum f₁ + edgeSum f₂ + 2·crossTerm,

where crossTerm = ∑_S ∑_{(a,b)} [f₁(S)-f₁(S')]·[f₂(S)-f₂(S')].
-/
lemma edgeSum_add (f₁ f₂ : Slice n m → ℝ) :
    edgeSum (fun S => f₁ S + f₂ S) =
    edgeSum f₁ + edgeSum f₂ +
    2 * ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach,
      let hmem := ab.2
      (f₁ S - f₁ (step S ab.1.1 ab.1.2 hmem)) * (f₂ S - f₂ (step S ab.1.1 ab.1.2 hmem)) := by
  unfold edgeSum
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  ext S
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  ext ⟨⟨a, b⟩, hab⟩
  -- (a+b)² = a² + b² + 2ab
  ring

/-- For `1 < m < n`, the residual `g - g^{=1}` is orthogonal to each `ψ_i` (this is
`proj_orth`). -/
lemma degree1_residual_orthogonal_to_basis (hm : 1 < m) (hmn : m < n)
    (g : Slice n m → ℝ) (i : Fin n) :
    l2Inner (fun S => g S - (g^{=1}) S) (centeredCoordIndicator i) = 0 := by
  exact proj_orth hm hmn g i

/--
**Energy decomposes orthogonally into degree-1 and higher-degree parts.** For `1 < m < n` and
every `g`, with `h = g - g^{=1}`,

  energy g = energy(g^{=1}) + energy(h).

This follows from the Dirichlet identity: `g^{=1}` and `h` are L²-orthogonal, `P` is
self-adjoint and maps `span{ψ_i}` to itself, so `P h` is also orthogonal to `g^{=1}` and all
cross terms vanish.
-/
lemma energy_degree_decomposition (hm : 1 < m) (hmn : m < n)
    (g : Slice n m → ℝ) :
    energy g = energy (g^{=1}) + energy (fun S => g S - (g^{=1}) S) := by
  -- `h = g - g^{=1}`, the higher-degree part
  let h := fun S => g S - (g^{=1}) S

  obtain ⟨d, hd⟩ := degree1_in_span g

  -- Dirichlet identities for `g`, `g^{=1}` and `h`
  have h_dirichlet_g : energy g = l2Inner g (fun S => g S - P g S) :=
    dirichlet_identity (by omega : 0 < m) hmn g
  have h_dirichlet_proj : energy (g^{=1}) = l2Inner (g^{=1}) (fun S => (g^{=1}) S - P (g^{=1}) S) :=
    dirichlet_identity (by omega : 0 < m) hmn (g^{=1})
  have h_dirichlet_h : energy h = l2Inner h (fun S => h S - P h S) :=
    dirichlet_identity (by omega : 0 < m) hmn h

  -- `g^{=1}` and `h` are L²-orthogonal
  have h_orthog : l2Inner (g^{=1}) h = 0 := by
    -- g^{=1} = ∑_i d_i ψ_i, and h ⊥ each ψ_i (by proj_orth)
    have h_basis_orthog : ∀ i, l2Inner (centeredCoordIndicator i) h = 0 := by
      intro i
      unfold l2Inner avg
      calc (∑ S : Slice n m, centeredCoordIndicator i S * h S) / (Fintype.card (Slice n m) : ℝ)
          = (∑ S : Slice n m, h S * centeredCoordIndicator i S) / (Fintype.card (Slice n m) : ℝ) := by
            congr 1
            congr 1; ext S
            ring
        _ = l2Inner h (centeredCoordIndicator i) := by
            unfold l2Inner avg; rfl
        _ = l2Inner (fun S => g S - (g^{=1}) S) (centeredCoordIndicator i) := by rfl
        _ = 0 := proj_orth hm hmn g i

    unfold l2Inner avg
    have numerator_eq : ∑ S : Slice n m, (g^{=1}) S * h S = 0 := by
      calc ∑ S : Slice n m, (g^{=1}) S * h S
          = ∑ S : Slice n m, h S * (g^{=1}) S := by
            congr 1; ext S; ring
        _ = ∑ S : Slice n m, h S * (∑ i, d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [hd S]
        _ = ∑ S : Slice n m, ∑ i, h S * (d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [Finset.mul_sum]
        _ = ∑ i, ∑ S : Slice n m, h S * (d i * centeredCoordIndicator i S) := by
            rw [Finset.sum_comm]
        _ = ∑ i, ∑ S : Slice n m, d i * (h S * centeredCoordIndicator i S) := by
            congr 1; ext i; congr 1; ext S; ring
        _ = ∑ i, d i * ∑ S : Slice n m, h S * centeredCoordIndicator i S := by
            congr 1; ext i; rw [← Finset.mul_sum]
        _ = ∑ i, d i * (∑ S : Slice n m, centeredCoordIndicator i S * h S) := by
            congr 1; ext i
            simp only [mul_comm (h _)]
        _ = ∑ i, d i * ((∑ S : Slice n m, centeredCoordIndicator i S * h S) / (Fintype.card (Slice n m) : ℝ) * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            congr 1
            rw [div_mul_cancel₀]
            apply Nat.cast_ne_zero.mpr
            rw [Slice.card]
            exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (Nat.le_of_lt hmn))
        _ = ∑ i, d i * (l2Inner (centeredCoordIndicator i) h * (Fintype.card (Slice n m) : ℝ)) := by
            unfold l2Inner avg; rfl
        _ = ∑ i, d i * (0 * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            rw [h_basis_orthog i]
        _ = 0 := by simp
    rw [numerator_eq]
    simp

  -- `⟨ψ_i, P h⟩ = 0` for all `i`, by the eigenfunction property
  have h_proj_Ph_orthog : ∀ i, l2Inner (centeredCoordIndicator i) (P h) = 0 := by
    intro i
    calc l2Inner (centeredCoordIndicator i) (P h)
        = l2Inner (P (centeredCoordIndicator i)) h := by
          exact markov_selfAdjoint (centeredCoordIndicator i) h
      _ = l2Inner (fun S => lambda1 n m * centeredCoordIndicator i S) h := by
          congr 1
          ext S
          exact psi_eigen hm hmn i S
      _ = lambda1 n m * l2Inner (centeredCoordIndicator i) h := by
          unfold l2Inner avg
          calc ((∑ S : Slice n m, (fun S => lambda1 n m * centeredCoordIndicator i S) S * h S) / ↑(Fintype.card (Slice n m)))
              = ((∑ S : Slice n m, lambda1 n m * centeredCoordIndicator i S * h S) / ↑(Fintype.card (Slice n m))) := by
                rfl
            _ = (lambda1 n m * (∑ S : Slice n m, centeredCoordIndicator i S * h S)) / ↑(Fintype.card (Slice n m)) := by
                congr 1
                calc ∑ S : Slice n m, lambda1 n m * centeredCoordIndicator i S * h S
                    = ∑ S : Slice n m, lambda1 n m * (centeredCoordIndicator i S * h S) := by
                      congr 1; ext S
                      ring
                  _ = lambda1 n m * (∑ S : Slice n m, centeredCoordIndicator i S * h S) := by
                      rw [← Finset.mul_sum]
            _ = lambda1 n m * ((∑ S : Slice n m, centeredCoordIndicator i S * h S) / ↑(Fintype.card (Slice n m))) := by
                rw [mul_div_assoc]
      _ = lambda1 n m * 0 := by
          congr 1
          unfold l2Inner avg
          calc (∑ S : Slice n m, centeredCoordIndicator i S * h S) / ↑(Fintype.card (Slice n m))
              = (∑ S : Slice n m, h S * centeredCoordIndicator i S) / ↑(Fintype.card (Slice n m)) := by
                congr 1
                congr 1; ext S
                ring
            _ = l2Inner (fun S => g S - (g^{=1}) S) (centeredCoordIndicator i) := by
                unfold l2Inner avg; rfl
            _ = 0 := proj_orth hm hmn g i
      _ = 0 := by ring

  -- `⟨g^{=1}, P h⟩ = 0`
  have h_proj_Ph_zero : l2Inner (g^{=1}) (P h) = 0 := by
    unfold l2Inner avg
    have numerator_eq : ∑ S : Slice n m, (g^{=1}) S * P h S = 0 := by
      calc ∑ S : Slice n m, (g^{=1}) S * P h S
          = ∑ S : Slice n m, P h S * (g^{=1}) S := by
            congr 1; ext S; ring
        _ = ∑ S : Slice n m, P h S * (∑ i, d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [hd S]
        _ = ∑ S : Slice n m, ∑ i, P h S * (d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [Finset.mul_sum]
        _ = ∑ i, ∑ S : Slice n m, P h S * (d i * centeredCoordIndicator i S) := by
            rw [Finset.sum_comm]
        _ = ∑ i, ∑ S : Slice n m, d i * (P h S * centeredCoordIndicator i S) := by
            congr 1; ext i; congr 1; ext S; ring
        _ = ∑ i, d i * ∑ S : Slice n m, P h S * centeredCoordIndicator i S := by
            congr 1; ext i; rw [← Finset.mul_sum]
        _ = ∑ i, d i * (∑ S : Slice n m, centeredCoordIndicator i S * P h S) := by
            congr 1; ext i
            simp only [mul_comm (P h _)]
        _ = ∑ i, d i * ((∑ S : Slice n m, centeredCoordIndicator i S * P h S) / (Fintype.card (Slice n m) : ℝ) * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            congr 1
            rw [div_mul_cancel₀]
            apply Nat.cast_ne_zero.mpr
            rw [Slice.card]
            exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (Nat.le_of_lt hmn))
        _ = ∑ i, d i * (l2Inner (centeredCoordIndicator i) (P h) * (Fintype.card (Slice n m) : ℝ)) := by
            unfold l2Inner avg; rfl
        _ = ∑ i, d i * (0 * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            rw [h_proj_Ph_orthog i]
        _ = 0 := by simp
    rw [numerator_eq]
    simp

  -- By self-adjointness, ⟨h, P(g^{=1})⟩ = 0
  have h_cross4 : l2Inner h (P (g^{=1})) = 0 := by
    calc l2Inner h (P (g^{=1}))
        = l2Inner (P h) (g^{=1}) := markov_selfAdjoint h (g^{=1})
      _ = l2Inner (g^{=1}) (P h) := by
          unfold l2Inner avg
          congr 1
          congr 1; ext S
          ring
      _ = 0 := h_proj_Ph_zero

  calc energy g
      = l2Inner g (fun S => g S - P g S) := h_dirichlet_g
    _ = l2Inner (fun S => (g^{=1}) S + h S) (fun S => g S - P g S) := by
        congr 1
        ext S
        unfold h
        ring
    _ = l2Inner (fun S => (g^{=1}) S + h S) (fun S => ((g^{=1}) S + h S) - (P (g^{=1}) S + P h S)) := by
        congr 1
        ext S
        have hg : g S = (g^{=1}) S + h S := by unfold h; ring
        rw [hg]
        have h_P_add : P g S = P (fun S' => (g^{=1}) S' + h S') S := by
          congr 1
          ext S'
          unfold h
          ring
        rw [h_P_add]
        -- P is linear: P(f + g) = P(f) + P(g)
        simp only [markovOp_def, Finset.sum_add_distrib, mul_add]
    _ = l2Inner (fun S => (g^{=1}) S + h S) (fun S => (g^{=1}) S - P (g^{=1}) S + (h S - P h S)) := by
        congr 1
        ext S
        ring
    _ = l2Inner (g^{=1}) (fun S => (g^{=1}) S - P (g^{=1}) S) +
        l2Inner (g^{=1}) (fun S => h S - P h S) +
        l2Inner h (fun S => (g^{=1}) S - P (g^{=1}) S) +
        l2Inner h (fun S => h S - P h S) := by
        unfold l2Inner avg
        rw [← add_div, ← add_div, ← add_div]
        congr 1
        calc ∑ S : Slice n m, ((g^{=1}) S + h S) * (((g^{=1}) S - P (g^{=1}) S) + (h S - P h S))
            = ∑ S : Slice n m, ((g^{=1}) S * ((g^{=1}) S - P (g^{=1}) S) + (g^{=1}) S * (h S - P h S) +
                                h S * ((g^{=1}) S - P (g^{=1}) S) + h S * (h S - P h S)) := by
              congr 1; ext S
              ring
          _ = ∑ S : Slice n m, (g^{=1}) S * ((g^{=1}) S - P (g^{=1}) S) +
              ∑ S : Slice n m, (g^{=1}) S * (h S - P h S) +
              ∑ S : Slice n m, h S * ((g^{=1}) S - P (g^{=1}) S) +
              ∑ S : Slice n m, h S * (h S - P h S) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = l2Inner (g^{=1}) (fun S => (g^{=1}) S - P (g^{=1}) S) +
        l2Inner h (fun S => h S - P h S) := by
        have h_cross_term1 : l2Inner (g^{=1}) (fun S => h S - P h S) = 0 := by
          unfold l2Inner avg
          calc (∑ S : Slice n m, (g^{=1}) S * (h S - P h S)) / (Fintype.card (Slice n m) : ℝ)
              = ((∑ S : Slice n m, (g^{=1}) S * h S) - (∑ S : Slice n m, (g^{=1}) S * P h S)) / (Fintype.card (Slice n m) : ℝ) := by
                congr 1
                conv_lhs => arg 2; ext S; rw [mul_sub]
                rw [Finset.sum_sub_distrib]
            _ = (∑ S : Slice n m, (g^{=1}) S * h S) / (Fintype.card (Slice n m) : ℝ) -
                (∑ S : Slice n m, (g^{=1}) S * P h S) / (Fintype.card (Slice n m) : ℝ) := by
                rw [sub_div]
            _ = l2Inner (g^{=1}) h - l2Inner (g^{=1}) (P h) := by
                unfold l2Inner avg; rfl
            _ = 0 - 0 := by rw [h_orthog, h_proj_Ph_zero]
            _ = 0 := by ring

        have h_cross_term2 : l2Inner h (fun S => (g^{=1}) S - P (g^{=1}) S) = 0 := by
          unfold l2Inner avg
          calc (∑ S : Slice n m, h S * ((g^{=1}) S - P (g^{=1}) S)) / (Fintype.card (Slice n m) : ℝ)
              = ((∑ S : Slice n m, h S * (g^{=1}) S) - (∑ S : Slice n m, h S * P (g^{=1}) S)) / (Fintype.card (Slice n m) : ℝ) := by
                congr 1
                conv_lhs => arg 2; ext S; rw [mul_sub]
                rw [Finset.sum_sub_distrib]
            _ = (∑ S : Slice n m, h S * (g^{=1}) S) / (Fintype.card (Slice n m) : ℝ) -
                (∑ S : Slice n m, h S * P (g^{=1}) S) / (Fintype.card (Slice n m) : ℝ) := by
                rw [sub_div]
            _ = l2Inner h (g^{=1}) - l2Inner h (P (g^{=1})) := by
                unfold l2Inner avg; rfl
            _ = l2Inner (g^{=1}) h - l2Inner h (P (g^{=1})) := by
                congr 1
                unfold l2Inner avg
                congr 1
                congr 1; ext S
                ring
            _ = l2Inner (g^{=1}) h - 0 := by
                rw [h_cross4]
            _ = 0 - 0 := by rw [h_orthog]
            _ = 0 := by ring

        rw [h_cross_term1, h_cross_term2]
        ring
    _ = energy (g^{=1}) + energy h := by
        rw [← h_dirichlet_proj, ← h_dirichlet_h]

/--
**Poincaré inequality for the Johnson walk.** For `1 < m < n` and every `g`,
`E(g) ≥ spectralGap · ‖g^{=1}‖₂²`.

Proof: with `h = g - g^{=1}`, the energy splits as `E(g) = E(g^{=1}) + E(h)` (the argument of
`energy_degree_decomposition`, repeated in the proof), `E(g^{=1}) = spectralGap · ‖g^{=1}‖₂²`
by `energy_of_span_centeredCoord`, and `E(h) ≥ 0`.
-/
theorem energy_ge_energy_degree1 (hm : 1 < m) (hmn : m < n)
    (g : Slice n m → ℝ) :
    energy g ≥ spectralGap n m * l2NormSq (g^{=1}) := by

  -- `E(g^{=1}) = spectralGap · ‖g^{=1}‖²`
  obtain ⟨d, hd⟩ := degree1_in_span g
  have h_energy_proj : energy (g^{=1}) = spectralGap n m * l2NormSq (g^{=1}) := by
    exact energy_of_span_centeredCoord hm hmn (g^{=1}) ⟨d, hd⟩

  -- `h = g - g^{=1}`, the higher-degree part
  let h := fun S => g S - (g^{=1}) S

  -- Dirichlet identities for `g`, `g^{=1}` and `h`
  have h_dirichlet_g : energy g = l2Inner g (fun S => g S - P g S) :=
    dirichlet_identity (by omega : 0 < m) hmn g
  have h_dirichlet_proj : energy (g^{=1}) = l2Inner (g^{=1}) (fun S => (g^{=1}) S - P (g^{=1}) S) :=
    dirichlet_identity (by omega : 0 < m) hmn (g^{=1})
  have h_dirichlet_h : energy h = l2Inner h (fun S => h S - P h S) :=
    dirichlet_identity (by omega : 0 < m) hmn h

  -- `g^{=1}` and `h` are L²-orthogonal
  have h_orthog : l2Inner (g^{=1}) h = 0 := by
    -- g^{=1} = ∑_i d_i ψ_i, and h ⊥ each ψ_i (by proj_orth)
    -- So ⟨g^{=1}, h⟩ = ∑_i d_i ⟨ψ_i, h⟩ = ∑_i d_i * 0 = 0
    have h_basis_orthog : ∀ i, l2Inner (centeredCoordIndicator i) h = 0 := by
      intro i
      unfold l2Inner avg
      calc (∑ S : Slice n m, centeredCoordIndicator i S * h S) / (Fintype.card (Slice n m) : ℝ)
          = (∑ S : Slice n m, h S * centeredCoordIndicator i S) / (Fintype.card (Slice n m) : ℝ) := by
            congr 1
            congr 1; ext S
            ring
        _ = l2Inner h (centeredCoordIndicator i) := by
            unfold l2Inner avg; rfl
        _ = l2Inner (fun S => g S - (g^{=1}) S) (centeredCoordIndicator i) := by rfl
        _ = 0 := proj_orth hm hmn g i

    unfold l2Inner avg
    have numerator_eq : ∑ S : Slice n m, (g^{=1}) S * h S = 0 := by
      calc ∑ S : Slice n m, (g^{=1}) S * h S
          = ∑ S : Slice n m, h S * (g^{=1}) S := by
            congr 1; ext S; ring
        _ = ∑ S : Slice n m, h S * (∑ i, d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [hd S]
        _ = ∑ S : Slice n m, ∑ i, h S * (d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [Finset.mul_sum]
        _ = ∑ i, ∑ S : Slice n m, h S * (d i * centeredCoordIndicator i S) := by
            rw [Finset.sum_comm]
        _ = ∑ i, ∑ S : Slice n m, d i * (h S * centeredCoordIndicator i S) := by
            congr 1; ext i; congr 1; ext S; ring
        _ = ∑ i, d i * ∑ S : Slice n m, h S * centeredCoordIndicator i S := by
            congr 1; ext i; rw [← Finset.mul_sum]
        _ = ∑ i, d i * (∑ S : Slice n m, centeredCoordIndicator i S * h S) := by
            congr 1; ext i
            simp only [mul_comm (h _)]
        _ = ∑ i, d i * ((∑ S : Slice n m, centeredCoordIndicator i S * h S) / (Fintype.card (Slice n m) : ℝ) * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            congr 1
            rw [div_mul_cancel₀]
            apply Nat.cast_ne_zero.mpr
            rw [Slice.card]
            exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (Nat.le_of_lt hmn))
        _ = ∑ i, d i * (l2Inner (centeredCoordIndicator i) h * (Fintype.card (Slice n m) : ℝ)) := by
            unfold l2Inner avg; rfl
        _ = ∑ i, d i * (0 * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            rw [h_basis_orthog i]
        _ = 0 := by simp
    rw [numerator_eq]
    simp

  -- self-adjointness: `⟨g^{=1}, P h⟩ = ⟨P(g^{=1}), h⟩`
  have h_cross1 : l2Inner (g^{=1}) (P h) = l2Inner (P (g^{=1})) h := by
    exact markov_selfAdjoint (g^{=1}) h

  -- The `ψ_i` are eigenfunctions and `h ⊥ ψ_i`, so `P h ⊥ ψ_i`.
  have h_proj_Ph_orthog : ∀ i, l2Inner (centeredCoordIndicator i) (P h) = 0 := by
    intro i
    -- So ⟨ψ_i, P h⟩ = ⟨P ψ_i, h⟩ = ⟨λ_1 ψ_i, h⟩ = λ_1 ⟨ψ_i, h⟩ = 0
    calc l2Inner (centeredCoordIndicator i) (P h)
        = l2Inner (P (centeredCoordIndicator i)) h := by
          exact markov_selfAdjoint (centeredCoordIndicator i) h
      _ = l2Inner (fun S => lambda1 n m * centeredCoordIndicator i S) h := by
          congr 1
          ext S
          exact psi_eigen hm hmn i S
      _ = lambda1 n m * l2Inner (centeredCoordIndicator i) h := by
          unfold l2Inner avg
          calc ((∑ S : Slice n m, (fun S => lambda1 n m * centeredCoordIndicator i S) S * h S) / ↑(Fintype.card (Slice n m)))
              = ((∑ S : Slice n m, lambda1 n m * centeredCoordIndicator i S * h S) / ↑(Fintype.card (Slice n m))) := by
                rfl
            _ = (lambda1 n m * (∑ S : Slice n m, centeredCoordIndicator i S * h S)) / ↑(Fintype.card (Slice n m)) := by
                congr 1
                calc ∑ S : Slice n m, lambda1 n m * centeredCoordIndicator i S * h S
                    = ∑ S : Slice n m, lambda1 n m * (centeredCoordIndicator i S * h S) := by
                      congr 1; ext S
                      ring
                  _ = lambda1 n m * (∑ S : Slice n m, centeredCoordIndicator i S * h S) := by
                      rw [← Finset.mul_sum]
            _ = lambda1 n m * ((∑ S : Slice n m, centeredCoordIndicator i S * h S) / ↑(Fintype.card (Slice n m))) := by
                rw [mul_div_assoc]
      _ = lambda1 n m * 0 := by
          congr 1
          unfold l2Inner avg
          calc (∑ S : Slice n m, centeredCoordIndicator i S * h S) / ↑(Fintype.card (Slice n m))
              = (∑ S : Slice n m, h S * centeredCoordIndicator i S) / ↑(Fintype.card (Slice n m)) := by
                congr 1
                congr 1; ext S
                ring
            _ = l2Inner (fun S => g S - (g^{=1}) S) (centeredCoordIndicator i) := by
                unfold l2Inner avg; rfl
            _ = 0 := proj_orth hm hmn g i
      _ = 0 := by ring

  have h_proj_Ph_zero : l2Inner (g^{=1}) (P h) = 0 := by
    -- as for `h_orthog`, with `P h` in place of `h`
    unfold l2Inner avg
    have numerator_eq : ∑ S : Slice n m, (g^{=1}) S * P h S = 0 := by
      calc ∑ S : Slice n m, (g^{=1}) S * P h S
          = ∑ S : Slice n m, P h S * (g^{=1}) S := by
            congr 1; ext S; ring
        _ = ∑ S : Slice n m, P h S * (∑ i, d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [hd S]
        _ = ∑ S : Slice n m, ∑ i, P h S * (d i * centeredCoordIndicator i S) := by
            congr 1; ext S; rw [Finset.mul_sum]
        _ = ∑ i, ∑ S : Slice n m, P h S * (d i * centeredCoordIndicator i S) := by
            rw [Finset.sum_comm]
        _ = ∑ i, ∑ S : Slice n m, d i * (P h S * centeredCoordIndicator i S) := by
            congr 1; ext i; congr 1; ext S; ring
        _ = ∑ i, d i * ∑ S : Slice n m, P h S * centeredCoordIndicator i S := by
            congr 1; ext i; rw [← Finset.mul_sum]
        _ = ∑ i, d i * (∑ S : Slice n m, centeredCoordIndicator i S * P h S) := by
            congr 1; ext i
            simp only [mul_comm (P h _)]
        _ = ∑ i, d i * ((∑ S : Slice n m, centeredCoordIndicator i S * P h S) / (Fintype.card (Slice n m) : ℝ) * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            congr 1
            rw [div_mul_cancel₀]
            apply Nat.cast_ne_zero.mpr
            rw [Slice.card]
            exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (Nat.le_of_lt hmn))
        _ = ∑ i, d i * (l2Inner (centeredCoordIndicator i) (P h) * (Fintype.card (Slice n m) : ℝ)) := by
            unfold l2Inner avg; rfl
        _ = ∑ i, d i * (0 * (Fintype.card (Slice n m) : ℝ)) := by
            congr 1; ext i
            rw [h_proj_Ph_orthog i]
        _ = 0 := by simp
    rw [numerator_eq]
    simp

  -- self-adjointness: `⟨P(g^{=1}), h⟩ = 0`
  have h_cross2 : l2Inner (P (g^{=1})) h = 0 := by
    calc l2Inner (P (g^{=1})) h
        = l2Inner h (P (g^{=1})) := by
          unfold l2Inner avg
          congr 1
          congr 1; ext S
          ring
      _ = l2Inner (P h) (g^{=1}) := markov_selfAdjoint h (g^{=1})
      _ = l2Inner (g^{=1}) (P h) := by
          unfold l2Inner avg
          congr 1
          congr 1; ext S
          ring
      _ = 0 := h_proj_Ph_zero

  have h_cross3 : l2Inner (g^{=1}) (P h) = 0 := by
    rw [h_cross1, h_cross2]

  -- the other cross term
  have h_cross4 : l2Inner h (P (g^{=1})) = 0 := by
    calc l2Inner h (P (g^{=1}))
        = l2Inner (P h) (g^{=1}) := markov_selfAdjoint h (g^{=1})
      _ = l2Inner (g^{=1}) (P h) := by
          unfold l2Inner avg
          congr 1
          congr 1; ext S
          ring
      _ = 0 := h_cross3

  -- Energy decomposition:
  -- energy g = ⟨g, g - Pg⟩ = ⟨g^{=1} + h, (g^{=1} + h) - P(g^{=1} + h)⟩
  --          = ⟨g^{=1} + h, g^{=1} - P(g^{=1}) + h - P(h)⟩
  --          = ⟨g^{=1}, g^{=1} - P(g^{=1})⟩ + ⟨h, h - P(h)⟩  (by orthogonality)
  --          = energy(g^{=1}) + energy(h)

  have h_decomp_energy : energy g = energy (g^{=1}) + energy h := by
    calc energy g
        = l2Inner g (fun S => g S - P g S) := h_dirichlet_g
      _ = l2Inner (fun S => (g^{=1}) S + h S) (fun S => g S - P g S) := by
          congr 1
          ext S
          unfold h
          ring
      _ = l2Inner (fun S => (g^{=1}) S + h S) (fun S => ((g^{=1}) S + h S) - (P (g^{=1}) S + P h S)) := by
          congr 1
          ext S
          have hg : g S = (g^{=1}) S + h S := by unfold h; ring
          rw [hg]
          have h_P_add : P g S = P (fun S' => (g^{=1}) S' + h S') S := by
            congr 1
            ext S'
            unfold h
            ring
          rw [h_P_add]
          -- P is linear: P(f + g) = P(f) + P(g)
          simp only [markovOp_def, Finset.sum_add_distrib, mul_add]
      _ = l2Inner (fun S => (g^{=1}) S + h S) (fun S => (g^{=1}) S - P (g^{=1}) S + (h S - P h S)) := by
          congr 1
          ext S
          ring
      _ = l2Inner (g^{=1}) (fun S => (g^{=1}) S - P (g^{=1}) S) +
          l2Inner (g^{=1}) (fun S => h S - P h S) +
          l2Inner h (fun S => (g^{=1}) S - P (g^{=1}) S) +
          l2Inner h (fun S => h S - P h S) := by
          unfold l2Inner avg
          rw [← add_div, ← add_div, ← add_div]
          congr 1
          calc ∑ S : Slice n m, ((g^{=1}) S + h S) * (((g^{=1}) S - P (g^{=1}) S) + (h S - P h S))
              = ∑ S : Slice n m, ((g^{=1}) S * ((g^{=1}) S - P (g^{=1}) S) + (g^{=1}) S * (h S - P h S) +
                                  h S * ((g^{=1}) S - P (g^{=1}) S) + h S * (h S - P h S)) := by
                congr 1; ext S
                ring
            _ = ∑ S : Slice n m, (g^{=1}) S * ((g^{=1}) S - P (g^{=1}) S) +
                ∑ S : Slice n m, (g^{=1}) S * (h S - P h S) +
                ∑ S : Slice n m, h S * ((g^{=1}) S - P (g^{=1}) S) +
                ∑ S : Slice n m, h S * (h S - P h S) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = l2Inner (g^{=1}) (fun S => (g^{=1}) S - P (g^{=1}) S) +
          l2Inner h (fun S => h S - P h S) := by
          have h_cross_term1 : l2Inner (g^{=1}) (fun S => h S - P h S) = 0 := by
            unfold l2Inner avg
            calc (∑ S : Slice n m, (g^{=1}) S * (h S - P h S)) / (Fintype.card (Slice n m) : ℝ)
                = ((∑ S : Slice n m, (g^{=1}) S * h S) - (∑ S : Slice n m, (g^{=1}) S * P h S)) / (Fintype.card (Slice n m) : ℝ) := by
                  congr 1
                  conv_lhs => arg 2; ext S; rw [mul_sub]
                  rw [Finset.sum_sub_distrib]
              _ = (∑ S : Slice n m, (g^{=1}) S * h S) / (Fintype.card (Slice n m) : ℝ) -
                  (∑ S : Slice n m, (g^{=1}) S * P h S) / (Fintype.card (Slice n m) : ℝ) := by
                  rw [sub_div]
              _ = l2Inner (g^{=1}) h - l2Inner (g^{=1}) (P h) := by
                  unfold l2Inner avg; rfl
              _ = 0 - 0 := by rw [h_orthog, h_proj_Ph_zero]
              _ = 0 := by ring

          have h_cross_term2 : l2Inner h (fun S => (g^{=1}) S - P (g^{=1}) S) = 0 := by
            unfold l2Inner avg
            calc (∑ S : Slice n m, h S * ((g^{=1}) S - P (g^{=1}) S)) / (Fintype.card (Slice n m) : ℝ)
                = ((∑ S : Slice n m, h S * (g^{=1}) S) - (∑ S : Slice n m, h S * P (g^{=1}) S)) / (Fintype.card (Slice n m) : ℝ) := by
                  congr 1
                  conv_lhs => arg 2; ext S; rw [mul_sub]
                  rw [Finset.sum_sub_distrib]
              _ = (∑ S : Slice n m, h S * (g^{=1}) S) / (Fintype.card (Slice n m) : ℝ) -
                  (∑ S : Slice n m, h S * P (g^{=1}) S) / (Fintype.card (Slice n m) : ℝ) := by
                  rw [sub_div]
              _ = l2Inner h (g^{=1}) - l2Inner h (P (g^{=1})) := by
                  unfold l2Inner avg; rfl
              _ = l2Inner (g^{=1}) h - l2Inner h (P (g^{=1})) := by
                  apply congrArg (· - l2Inner h (P (g^{=1})))
                  unfold l2Inner avg
                  apply congrArg (· / (Fintype.card (Slice n m) : ℝ))
                  exact Finset.sum_congr rfl (fun S _ => mul_comm _ _)
              _ = l2Inner (g^{=1}) h - 0 := by
                  rw [h_cross4]
              _ = 0 - 0 := by rw [h_orthog]
              _ = 0 := by ring

          rw [h_cross_term1, h_cross_term2]
          ring
      _ = energy (g^{=1}) + energy h := by
          rw [← h_dirichlet_proj, ← h_dirichlet_h]

  -- `energy h ≥ 0`, so `energy g ≥ energy(g^{=1}) = spectralGap · ‖g^{=1}‖²`
  calc energy g
      = energy (g^{=1}) + energy h := h_decomp_energy
    _ ≥ energy (g^{=1}) + 0 := by
        simp
        exact energy_nonneg (by omega : 0 < m) hmn h
    _ = energy (g^{=1}) := by ring
    _ = spectralGap n m * l2NormSq (g^{=1}) := h_energy_proj


end Slice
