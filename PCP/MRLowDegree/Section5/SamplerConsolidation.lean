import PCP.MRLowDegree.Section5.LineEventVariance
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# List decoding with the subfield line sampler

This file instantiates the finite consolidation theorem of Lemma 6.3 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*, with the subfield-direction line
sampler and its variance bound `subfieldLineEventDensity_variance_le_eventProb_div_card`: if
many lines are explained by a short candidate list, one candidate is globally heavy.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {K F Candidate : Type*}
variable [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

/--
MR line-sampler consolidation.  Let `0 < ε ≤ level - τ`, `δ > 0`, and let `Good` be a list of
at most `4 / δ` candidate events `A c ⊆ F^m` such that, with probability at least `γ` over a
random subfield line, some candidate has line density at least `level`.  If
`(4 / δ) · 1 / (|K| ε²) < γ`, then some candidate `c ∈ Good` has `Pr[A c] ≥ τ`.
-/
theorem exists_heavy_candidate_of_subfieldLineSampler
    [DecidableEq Candidate] [DecidableEq F]
    {m : ℕ} (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    {level τ ε γ δ : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        ListSoundness.goodIndexedEvent Good
          (fun c sample => level ≤ subfieldLineEventDensity (K := K) (F := F) (A c) sample)
          sample))
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  classical
  have hH_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  refine exists_heavy_candidate_of_mr_sampler_budget
    (Ω := (Fin m → K) × (Fin m → F)) (ι := Candidate)
    Good
    (fun c sample => subfieldLineEventDensity (K := K) (F := F) (A c) sample)
    (fun c => eventProb (A c))
    (level := level) (τ := τ) (ε := ε) (γ := γ) (δ := δ)
    (H := (Fintype.card K : ℝ))
    hε_pos hδ_pos hH_pos hε_le hCard hMass hBudget ?_
  intro c _hc
  have hvar :=
    subfieldLineEventDensity_variance_le_eventProb_div_card
      (K := K) (F := F) (m := m) (A c)
  have hμ_le_one : eventProb (A c) ≤ 1 := eventProb_le_one (A c)
  calc
    Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        (subfieldLineEventDensity (K := K) (F := F) (A c) sample -
          eventProb (A c)) ^ (2 : ℕ))
        ≤ eventProb (A c) / (Fintype.card K : ℝ) := hvar
    _ ≤ 1 / (Fintype.card K : ℝ) :=
        div_le_div_of_nonneg_right hμ_le_one (Nat.cast_nonneg _)

end

end
end PCP.MRLowDegree
