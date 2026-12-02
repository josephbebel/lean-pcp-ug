import Invariance.FKMW.LevyDistance
open Finset

/-!
# From the Lévy-distance corollary to the CDF corollary

This file contains the distribution-function step of the CDF-distance corollary (Corollary 5.11 of
Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*): if the CDF of `f` under
the endpoint measure increases by at most `A` over every interval of width `η`, then the Lévy
distance bound `η` of Corollary 5.9 (`cor_levy_distance_explicit`) upgrades to the CDF distance
bound `A + η`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Lévy distance plus anti-concentration gives CDF distance. Under the hypotheses of the
Lévy-distance corollary with accuracy `η` (`p = r/n ∈ (0, 1)`, degree at most `d`, variance at
most `1`, influences at most `τslice ≤ X_p^{-d} η^240`, `n ≥ X_p^d / η^240`), if the CDF of `f`
under the endpoint `e` satisfies `F(σ + η) ≤ F(σ) + A` for all `σ`, then the CDFs of `f` under
the slice measure and under `e` differ by at most `A + η` everywhere. -/
theorem cor_cdf_distance_endpoint_explicit_of_anticoncentration
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τslice : ℝ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hτ : τslice ≤ (levyXp p) ^ (-(d : ℝ)) * η ^ (240 : ℝ))
    (hn : (levyXp p) ^ (d : ℝ) / η ^ (240 : ℝ) ≤ (n : ℝ))
    (e : Endpoint)
    (A : ℝ) (hA_nonneg : 0 ≤ A)
    (hanti :
      ∀ σ : ℝ,
        endpointMean (n := n) (r := r) e p f (cdfIndicator (σ + η))
          ≤ endpointMean (n := n) (r := r) e p f (cdfIndicator σ) + A) :
    ∀ σ : ℝ,
      |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
          endpointMean (n := n) (r := r) e p f (cdfIndicator σ)| ≤ A + η := by
  classical
  intro σ
  have hAη_nonneg : 0 ≤ A + η := by
    exact add_nonneg hA_nonneg (le_of_lt hη_pos)
  have hlevy :=
    cor_levy_distance_explicit
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τslice := τslice)
      (hVar := hVar) (h_low_influence := h_low_influence)
      (ε := η) (hε_pos := hη_pos) (hε_lt_half := hη_lt_half)
      (hτ := hτ) (hn := hn) e
  have hupper_levy_shift :
      endpointMean (n := n) (r := r) e p f (cdfIndicator (σ - η))
        ≤ avg (fun S : Slice n r => cdfIndicator σ (f S)) + η :=
    by
      have := (hlevy (σ - η)).2
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  have hlower_levy_shift :
      avg (fun S : Slice n r => cdfIndicator σ (f S)) - η
        ≤ endpointMean (n := n) (r := r) e p f (cdfIndicator (σ + η)) :=
    by
      have := (hlevy (σ + η)).1
      simpa [add_assoc, add_left_comm, add_comm] using this
  have hendpoint_shift_left :
      endpointMean (n := n) (r := r) e p f (cdfIndicator σ)
        ≤ endpointMean (n := n) (r := r) e p f (cdfIndicator (σ - η)) + A := by
    have := hanti (σ - η)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  have hleft :
      avg (fun S : Slice n r => cdfIndicator σ (f S)) -
          endpointMean (n := n) (r := r) e p f (cdfIndicator σ) ≤ A + η := by
    have hs :
        avg (fun S : Slice n r => cdfIndicator σ (f S))
          ≤ endpointMean (n := n) (r := r) e p f (cdfIndicator σ) + (A + η) := by
      have hs1 :
          avg (fun S : Slice n r => cdfIndicator σ (f S))
            ≤ endpointMean (n := n) (r := r) e p f (cdfIndicator (σ + η)) + η := by
        have := add_le_add_right hlower_levy_shift η
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have hs2 :
          endpointMean (n := n) (r := r) e p f (cdfIndicator (σ + η))
            ≤ endpointMean (n := n) (r := r) e p f (cdfIndicator σ) + A :=
        hanti σ
      have hs2η :
          endpointMean (n := n) (r := r) e p f (cdfIndicator (σ + η)) + η
            ≤ endpointMean (n := n) (r := r) e p f (cdfIndicator σ) + (A + η) := by
        have := add_le_add_right hs2 η
        simpa [add_assoc, add_left_comm, add_comm] using this
      exact le_trans hs1 hs2η
    simpa [sub_le_iff_le_add, add_assoc, add_left_comm, add_comm] using hs
  have hright :
      endpointMean (n := n) (r := r) e p f (cdfIndicator σ) -
          avg (fun S : Slice n r => cdfIndicator σ (f S)) ≤ A + η := by
    have hs :
        endpointMean (n := n) (r := r) e p f (cdfIndicator σ)
          ≤ avg (fun S : Slice n r => cdfIndicator σ (f S)) + (A + η) := by
      have hupperA :
          endpointMean (n := n) (r := r) e p f (cdfIndicator (σ - η)) + A
            ≤ avg (fun S : Slice n r => cdfIndicator σ (f S)) + (A + η) := by
        have := add_le_add_right hupper_levy_shift A
        simpa [add_assoc, add_left_comm, add_comm] using this
      exact le_trans hendpoint_shift_left hupperA
    simpa [sub_le_iff_le_add, add_assoc, add_left_comm, add_comm] using hs
  exact (abs_sub_le_iff.2 ⟨hleft, hright⟩)

/-- The Gaussian-endpoint case of `cor_cdf_distance_endpoint_explicit_of_anticoncentration`. -/
theorem cor_cdf_distance_gaussian_explicit_of_anticoncentration
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τslice : ℝ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hτ : τslice ≤ (levyXp p) ^ (-(d : ℝ)) * η ^ (240 : ℝ))
    (hn : (levyXp p) ^ (d : ℝ) / η ^ (240 : ℝ) ≤ (n : ℝ))
    (A : ℝ) (hA_nonneg : 0 ≤ A)
    (hanti :
      ∀ σ : ℝ,
        endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator (σ + η))
          ≤ endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ) + A) :
    ∀ σ : ℝ,
      |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
          endpointMean (n := n) (r := r) Endpoint.gaussian p f (cdfIndicator σ)| ≤ A + η := by
  simpa using
    cor_cdf_distance_endpoint_explicit_of_anticoncentration
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τslice := τslice)
      (hVar := hVar) (h_low_influence := h_low_influence)
      (η := η) (hη_pos := hη_pos) (hη_lt_half := hη_lt_half)
      (hτ := hτ) (hn := hn)
      (e := Endpoint.gaussian)
      (A := A) (hA_nonneg := hA_nonneg) hanti

end

end

end

end Invariance.FKMW
