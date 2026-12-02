import PCP.MRLowDegree.Section5.LineEventVariance
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# Jensen step of Corollary 5.6 for outer samplers

This file extends the variance bound of Corollary 5.6 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*, from the subfield-direction line sampler to an
arbitrary finite outer sampler, by Jensen's inequality.  The outer sampler supplies, for each
outer sample, a family of internal lines whose average event density is the sampled subspace
density; the one distributional hypothesis is that the joint second moment of the internal
line densities is at most the second moment of the uniform subfield-line sampler, bounded in
`PCP.MRLowDegree.Section5.LineEventVariance`.  The main results are the variance bound
`FlattenedSubfieldLineSampler.subspaceVariance_le_eventProb_div_card`, its Chebyshev forms, and
the list-decoding consequence `exists_heavy_candidate_of_flattenedSubfieldJensenSampler`.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {K F Outer Line Candidate : Type*}
variable [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]
variable [Fintype Outer] [Fintype Line] [Nonempty Line]

/-- Density of the event `A` on the internal line `ℓ` of the outer sample `s`. -/
def outerSubfieldLineDensity {m : ℕ}
    (A : (Fin m → F) → Prop)
    (lineSample : Outer → Line → (Fin m → K) × (Fin m → F))
    (s : Outer) (ℓ : Line) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F) A (lineSample s ℓ)

/-- Mean over `(s, ℓ)` of the squared deviation of the internal-line density from
`Pr[A]`. -/
def outerSubfieldLineSecondMoment {m : ℕ}
    (A : (Fin m → F) → Prop)
    (lineSample : Outer → Line → (Fin m → K) × (Fin m → F)) : ℝ :=
  Probability.avg (fun sample : Outer × Line =>
    (outerSubfieldLineDensity (K := K) (F := F)
      (Outer := Outer) (Line := Line) A lineSample sample.1 sample.2 -
        eventProb A) ^ (2 : ℕ))

/-- Mean over a uniform subfield line `(y, z) ∈ K^m × F^m` of the squared deviation of the
line density of `A` from `Pr[A]`. -/
def concreteSubfieldLineSecondMoment {m : ℕ}
    (A : (Fin m → F) → Prop) : ℝ :=
  Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
    (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A) ^ (2 : ℕ))

/--
A finite outer sampler for the Jensen step of Corollary 5.6: each outer sample `s` and index
`ℓ` select a subfield line `lineSample s ℓ`, the subspace density of `s` is the average over
`ℓ` of the line densities, and (field `jointSecondMoment_le_concrete`) the joint second moment
of the line densities is at most that of the uniform subfield-line sampler.
-/
structure FlattenedSubfieldLineSampler
    (K F Outer Line : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] [Fintype Outer] [Fintype Line] [Nonempty Line]
    {m : ℕ} (A : (Fin m → F) → Prop) where
  lineSample : Outer → Line → (Fin m → K) × (Fin m → F)
  subspaceDensity : Outer → ℝ
  subspaceDensity_eq_avg :
    ∀ s : Outer,
      subspaceDensity s =
        Probability.avg (fun ℓ : Line =>
          outerSubfieldLineDensity (K := K) (F := F)
            (Outer := Outer) (Line := Line) A lineSample s ℓ)
  jointSecondMoment_le_concrete :
    outerSubfieldLineSecondMoment (K := K) (F := F)
        (Outer := Outer) (Line := Line) A lineSample ≤
      concreteSubfieldLineSecondMoment (K := K) (F := F) A

namespace FlattenedSubfieldLineSampler

variable {m : ℕ} {A : (Fin m → F) → Prop}

/--
Jensen step of Corollary 5.6: the subspace densities of the outer sampler have variance
around `Pr[A]` at most `Pr[A] / |K|`.
-/
theorem subspaceVariance_le_eventProb_div_card
    [DecidableEq F]
    (sampler : FlattenedSubfieldLineSampler K F Outer Line A) :
    Probability.avg
        (fun s : Outer =>
          (sampler.subspaceDensity s - eventProb A) ^ (2 : ℕ)) ≤
      eventProb A / (Fintype.card K : ℝ) := by
  calc
    Probability.avg
        (fun s : Outer =>
          (sampler.subspaceDensity s - eventProb A) ^ (2 : ℕ))
        ≤
      Probability.avg (fun sample : Outer × Line =>
        (outerSubfieldLineDensity (K := K) (F := F)
          (Outer := Outer) (Line := Line) A sampler.lineSample sample.1 sample.2 -
            eventProb A) ^ (2 : ℕ)) :=
        subspace_density_variance_le_line_density_variance
          (Subspace := Outer) (Line := Line)
          (outerSubfieldLineDensity (K := K) (F := F)
            (Outer := Outer) (Line := Line) A sampler.lineSample)
          sampler.subspaceDensity (eventProb A) sampler.subspaceDensity_eq_avg
    _ =
      outerSubfieldLineSecondMoment (K := K) (F := F)
        (Outer := Outer) (Line := Line) A sampler.lineSample := by
        rfl
    _ ≤ concreteSubfieldLineSecondMoment (K := K) (F := F) A :=
        sampler.jointSecondMoment_le_concrete
    _ =
      Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A) ^
          (2 : ℕ)) := by
        rfl
    _ ≤ eventProb A / (Fintype.card K : ℝ) :=
        subfieldLineEventDensity_variance_le_eventProb_div_card
          (K := K) (F := F) (m := m) A

/--
Chebyshev form: for `ε > 0`, the probability over outer samples that the subspace density
deviates from `Pr[A]` by at least `ε` is at most `Pr[A] / (|K| ε²)`.
-/
theorem deviation_le_eventProb_div_card_mul
    [DecidableEq F]
    (sampler : FlattenedSubfieldLineSampler K F Outer Line A) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun s : Outer =>
          ε ≤ |sampler.subspaceDensity s - eventProb A|) ≤
      eventProb A / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have hcard_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact sampledDensity_deviation_le_mu_div
    (Ω := Outer) (density := sampler.subspaceDensity)
    (globalDensity := eventProb A)
    (ε := ε) (μ := eventProb A) (H := (Fintype.card K : ℝ))
    hε_pos hcard_pos
    (sampler.subspaceVariance_le_eventProb_div_card
      (K := K) (F := F) (Outer := Outer) (Line := Line))

/--
Chebyshev form with `Pr[A] ≤ 1`: the deviation probability is at most `1 / (|K| ε²)`.
-/
theorem deviation_le_inv_card_mul
    [DecidableEq F]
    (sampler : FlattenedSubfieldLineSampler K F Outer Line A) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun s : Outer =>
          ε ≤ |sampler.subspaceDensity s - eventProb A|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have h :=
    sampler.deviation_le_eventProb_div_card_mul
      (K := K) (F := F) (Outer := Outer) (Line := Line) hε_pos
  have hden_nonneg : 0 ≤ (Fintype.card K : ℝ) * ε ^ (2 : ℕ) := by
    positivity
  exact h.trans (div_le_div_of_nonneg_right (eventProb_le_one A) hden_nonneg)

end FlattenedSubfieldLineSampler

/--
List-decoding consequence of Corollary 5.6.  Let `Good` be a list of at most `4 / δ`
candidates, each with its own outer sampler, such that with probability at least `γ` some
candidate in `Good` has subspace density at least `level`.  If `0 < ε ≤ level - τ`, `δ > 0`
and `(4 / δ) · 1 / (|K| ε²) < γ`, then some candidate `c ∈ Good` has `Pr[A c] ≥ τ`.
-/
theorem exists_heavy_candidate_of_flattenedSubfieldJensenSampler
    [DecidableEq Candidate] [DecidableEq F]
    {m : ℕ} (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    (sampler :
      ∀ c : Candidate, FlattenedSubfieldLineSampler K F Outer Line (A c))
    {level τ ε γ δ : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun s : Outer =>
        ListSoundness.goodIndexedEvent Good
          (fun c s => level ≤ (sampler c).subspaceDensity s) s))
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  classical
  have hH_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  refine exists_heavy_candidate_of_mr_sampler_budget
    (Ω := Outer) (ι := Candidate)
    Good
    (fun c s => (sampler c).subspaceDensity s)
    (fun c => eventProb (A c))
    (level := level) (τ := τ) (ε := ε) (γ := γ) (δ := δ)
    (H := (Fintype.card K : ℝ))
    hε_pos hδ_pos hH_pos hε_le hCard hMass hBudget ?_
  intro c _hc
  have hvar :
      Probability.avg
          (fun s : Outer =>
            ((sampler c).subspaceDensity s - eventProb (A c)) ^ (2 : ℕ)) ≤
        eventProb (A c) / (Fintype.card K : ℝ) :=
    FlattenedSubfieldLineSampler.subspaceVariance_le_eventProb_div_card
      (K := K) (F := F) (Outer := Outer) (Line := Line) (sampler c)
  have hμ_le_one : eventProb (A c) ≤ 1 := eventProb_le_one (A c)
  calc
    Probability.avg
        (fun s : Outer =>
          ((sampler c).subspaceDensity s - eventProb (A c)) ^ (2 : ℕ))
        ≤ eventProb (A c) / (Fintype.card K : ℝ) := hvar
    _ ≤ 1 / (Fintype.card K : ℝ) :=
        div_le_div_of_nonneg_right hμ_le_one (Nat.cast_nonneg _)

end

end
end PCP.MRLowDegree
