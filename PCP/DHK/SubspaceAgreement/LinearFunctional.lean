import PCP.DHK.HadLintest.Statement
import PCP.LinearAlgebra.LinearFunctionalAgreement

/-!
# Heavy-list bound for linear functionals over a finite field

The list certificate `hadLintestCertificateOfExtraction` for Lemma 6.11 of Dinur–Harsha–Kindler
(the Hadamard linearity test), in `PCP.DHK.HadLintest.Statement`, assumes that any two distinct
global linear functionals agree on at most a `μ` fraction of the points. Over a finite field `K`
this holds with `μ = 1 / |K|` (`linearMap_agreement_eventProb_le`). This file substitutes that
bound, giving the heavy-list bound and the certificate over a finite field.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open PCP.HadLintest

variable {K V Rand : Type*}

section HadLintestCertificate

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]

/--
Over a finite field `K` with `τ > 0` and `1 / |K| ≤ τ² / 2`, at most `2 / τ²` linear functionals
agree with the table `B` on at least a `τ` fraction of the points.
-/
theorem heavyLinearCandidates_card_le_two_div_tau_sq_finiteField
    (B : V → K) {τ : ℝ}
    (hτ_pos : 0 < τ)
    (hfield_tau : 1 / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 2) :
    ((heavyLinearCandidates B τ).card : ℝ) ≤ 2 / τ ^ (2 : ℕ) := by
  exact heavyLinearCandidates_card_le_two_div_tau_sq_of_pairwise_agreement
    (B := B) hτ_pos hfield_tau
    (fun _ _ hgh => linearMap_agreement_eventProb_le (K := K) (V := V) hgh)

/--
The certificate for Lemma 6.11 of Dinur–Harsha–Kindler over a finite field, with list
`heavyLinearCandidates B τ`. The extraction statement `E : LinearExtraction` is a hypothesis (a
strong universal claim: it quantifies over every `τ`); the agreement bound between distinct linear
functionals and the list-size bound are proved.
-/
def hadLintestCertificateOfExtraction_finiteField
    [Fintype Rand]
    (E : SubspaceAgreement.LinearExtraction (K := K) (V := V) (Rand := Rand))
    (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
    {δ C τ ε : ℝ}
    (hδ_pos : 0 < δ)
    (hC_nonneg : 0 ≤ C)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hτ_pos : 0 < τ)
    (hfield_tau : 1 / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 2)
    (hcard_budget : 2 / τ ^ (2 : ℕ) ≤ C / δ ^ 3) :
    HadLintestCertificate (K := K) (V := V) (Rand := Rand) :=
  hadLintestCertificateOfExtraction
    (E := E) (B := B) (point := point) (accepts := accepts)
    hδ_pos hC_nonneg hε_pos hε_budget hτ_pos hfield_tau
    (fun _ _ hgh => linearMap_agreement_eventProb_le (K := K) (V := V) hgh)
    hcard_budget

end HadLintestCertificate

end HadLintest

end

end PCP.DHK
