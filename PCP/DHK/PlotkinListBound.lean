import Codes.ListDecoding.Plotkin
import PCP.DHK.HadLintest.Statement
import PCP.LinearAlgebra.LinearFunctionalAgreement

/-!
# Plotkin-style list bounds for linear Hadamard candidates

This file specializes the Plotkin event-list bound
`Codes.HadLintest.heavy_event_list_card_le_two_div_tau_of_pairwise` to the linear functions
agreeing with a word `B : V → K` on at least a `τ` fraction of points
(`heavyLinearCandidates B τ`), as used in the analysis of the Hadamard linearity test of
Dinur–Harsha–Kindler.  Over a finite field there are at most `2 / τ` such functions once
`1 / |K| ≤ τ² / 4`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability Codes.HadLintest PCP.HadLintest

variable {K V : Type*}

section LinearMaps

variable [Semiring K] [AddCommMonoid V] [Module K V]

/--
If any two distinct linear functions `V → K` agree on at most a `μ` fraction of points and
`μ ≤ τ² / 4`, then at most `2 / τ` linear functions agree with `B` on at least a `τ` fraction of
points.
-/
theorem heavyLinearCandidates_card_le_two_div_tau_of_pairwise_agreement
    [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]
    (B : V → K) {τ μ : ℝ}
    (hτ_pos : 0 < τ)
    (hμ_tau : μ ≤ τ ^ (2 : ℕ) / 4)
    (hcode : ∀ g h : V →ₗ[K] K, g ≠ h →
      eventProb (fun x : V => g x = h x) ≤ μ) :
    ((heavyLinearCandidates B τ).card : ℝ) ≤ 2 / τ := by
  classical
  refine heavy_event_list_card_le_two_div_tau_of_pairwise
    (s := heavyLinearCandidates B τ)
    (P := fun g x => B x = g x)
    hτ_pos hμ_tau ?_ ?_
  · intro g hg
    exact (mem_heavyLinearCandidates B τ g).1 hg
  · intro g h hg hh hgh
    have hsubset :
        ∀ x : V, B x = g x ∧ B x = h x → g x = h x := by
      intro x hx
      exact hx.1.symm.trans hx.2
    exact (eventProb_mono hsubset).trans (hcode g h hgh)

end LinearMaps

section FiniteField

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]

/--
Finite-field Hadamard list bound: if `1 / |K| ≤ τ² / 4`, then the number of linear functions
agreeing with `B` on at least a `τ` fraction of points is at most `2 / τ`.
-/
theorem heavyLinearCandidates_card_le_two_div_tau_finiteField
    (B : V → K) {τ : ℝ}
    (hτ_pos : 0 < τ)
    (hfield_tau : 1 / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4) :
    ((heavyLinearCandidates B τ).card : ℝ) ≤ 2 / τ := by
  exact heavyLinearCandidates_card_le_two_div_tau_of_pairwise_agreement
    (B := B) hτ_pos hfield_tau
    (fun _ _ hgh => linearMap_agreement_eventProb_le (K := K) (V := V) hgh)

/--
The Hadamard list bound in the parameterization of Theorem 19 of Moshkovitz–Raz ("Two-query PCP
with subconstant error"): with heavy threshold `δ³`, the list size is at most `2 / δ³` when
`1 / |K| ≤ δ⁶ / 4`.
-/
theorem heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
    (B : V → K) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hfield_delta : 1 / (Fintype.card K : ℝ) ≤ δ ^ (6 : ℕ) / 4) :
    ((heavyLinearCandidates B (δ ^ (3 : ℕ))).card : ℝ) ≤
      2 / δ ^ (3 : ℕ) := by
  have hτ_pos : 0 < δ ^ (3 : ℕ) := by positivity
  have hfield_tau :
      1 / (Fintype.card K : ℝ) ≤ (δ ^ (3 : ℕ)) ^ (2 : ℕ) / 4 := by
    have hpow : (δ ^ (3 : ℕ)) ^ (2 : ℕ) = δ ^ (6 : ℕ) := by ring
    rw [hpow]
    exact hfield_delta
  exact heavyLinearCandidates_card_le_two_div_tau_finiteField
    (B := B) hτ_pos hfield_tau

end FiniteField

end HadLintest

end

end PCP.DHK
