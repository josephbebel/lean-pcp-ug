import PCP.MRLowDegree.Section7.ListDecoding.HyperplanePairs
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# Section 8 list decoding in the going-up step

This file combines the finite pieces of the Section 8 going-up argument of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*:

* a hyperplane-pair list certificate from the Raz–Safra graph-partition argument;
* the Section 8 two-hyperplane Jensen lower bound;
* the finite list-consolidation (pigeonhole) step.

The geometric inputs are explicit hypotheses: a nonedge with two point successes is
classified as the polynomial (spotting) bad event `BadPoly`, and the bad-geometry event
`BadGeom` is bounded by a separate sampler estimate.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {Core Point Hyper Candidate : Type*}

/--
For a product sample, a candidate explains the pair of sampled hyperplanes if
it explains both endpoints.
-/
def pairSampleExplains
    (pairExplains : Candidate → Hyper → Prop) (c : Candidate)
    (sample : (Core × Point) × (Hyper × Hyper)) : Prop :=
  pairExplains c sample.2.1 ∧ pairExplains c sample.2.2

/-- The event that the hyperplane pair of a Section 8 sample is a consistent edge that no listed
candidate explains. -/
def pairSampleUnexplained
    (E : Hyper → Hyper → Prop) (pairExplains : Candidate → Hyper → Prop)
    (candidates : Finset Candidate)
    (sample : (Core × Point) × (Hyper × Hyper)) : Prop :=
  edgeNotExplainedByCandidates E pairExplains candidates sample.2

/--
Adding an independent dummy first coordinate does not change the probability
of an event depending only on the second coordinate.
-/
theorem eventProb_prod_snd_eq
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (E : B → Prop) :
    eventProb (fun sample : A × B => E sample.2) = eventProb E := by
  rw [eventProb_prod_eq_avg_left]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro b
  by_cases hb : E b
  · unfold Probability.avg
    have hcard : (Fintype.card A : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
    simp [hb, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [hb, Probability.avg]

/--
Lift the edge-unexplained probability bound from the hyperplane-pair
certificate to the full Section 8 sample space.
-/
theorem eventProb_pairSampleUnexplained_le
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper]
    (E : Hyper → Hyper → Prop) (pairExplains : Candidate → Hyper → Prop)
    (candidates : Finset Candidate) {δ : ℝ}
    (hpair :
      eventProb (edgeNotExplainedByCandidates E pairExplains candidates) ≤ δ) :
    eventProb (pairSampleUnexplained
      (Core := Core) (Point := Point) E pairExplains candidates) ≤ δ := by
  unfold pairSampleUnexplained
  rw [eventProb_prod_snd_eq]
  exact hpair

/--
Section 8 list decoding from a hyperplane-pair list certificate. If
one-hyperplane point success has mass at least `γ`, nonedges with two point
successes are absorbed by `BadPoly`, bad geometry has mass at most `βGeom`, and every
non-heavy listed candidate explains at most `η` of the Section 8 samples, then under the
budget `(4 / δPair) η < γ² - (δPair + βGeom + ζ)` the list contains a heavy candidate.
-/
theorem exists_heavy_candidate_of_hyperplanePairCertificate_goingUp
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper] [DecidableEq Candidate]
    (success : Core → Hyper → Point → Prop)
    (E : Hyper → Hyper → Prop)
    (pairExplains : Candidate → Hyper → Prop)
    {δPair : ℝ}
    (cert : HyperplanePairListCertificate E pairExplains δPair)
    (Heavy : Candidate → Prop)
    (BadGeom BadPoly : (Core × Point) × (Hyper × Hyper) → Prop)
    {γ βGeom ζ η : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample →
          ¬ E sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hη_nonneg : 0 ≤ η)
    (hBudget : (4 / δPair) * η < γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hNonheavy :
      ∀ c : Candidate, c ∈ cert.candidates → ¬ Heavy c →
        eventProb (pairSampleExplains
          (Core := Core) (Point := Point) pairExplains c) ≤ η) :
    ∃ c : Candidate, c ∈ cert.candidates ∧ Heavy c := by
  let BadCertOrGeom : (Core × Point) × (Hyper × Hyper) → Prop :=
    fun sample =>
      pairSampleUnexplained
        (Core := Core) (Point := Point) E pairExplains cert.candidates sample ∨
        BadGeom sample
  have hBadCert :
      eventProb (pairSampleUnexplained
        (Core := Core) (Point := Point) E pairExplains cert.candidates) ≤ δPair :=
    eventProb_pairSampleUnexplained_le
      (Core := Core) (Point := Point) E pairExplains cert.candidates
      cert.edge_unexplained_bound
  have hBadCertOrGeom : eventProb BadCertOrGeom ≤ δPair + βGeom := by
    have hor := eventProb_or_le
      (fun sample : (Core × Point) × (Hyper × Hyper) =>
        pairSampleUnexplained
          (Core := Core) (Point := Point) E pairExplains cert.candidates sample)
      BadGeom
    dsimp [BadCertOrGeom] at hor ⊢
    linarith
  apply exists_heavy_candidate_of_goingUp_explanation
    (success := success)
    (Good := cert.candidates)
    (Explains := pairSampleExplains (Core := Core) (Point := Point) pairExplains)
    (Heavy := Heavy)
    (BadGeom := BadCertOrGeom)
    (BadPoly := BadPoly)
    (γ := γ) (β := δPair + βGeom) (ζ := ζ) (η := η) (L := 4 / δPair)
    hγ_nonneg hγ
  · intro sample hsuccess
    by_cases hE : E sample.2.1 sample.2.2
    · by_cases hex :
        ∃ c : Candidate,
          c ∈ cert.candidates ∧
            pairExplains c sample.2.1 ∧ pairExplains c sample.2.2
      · exact Or.inl hex
      · exact Or.inr (Or.inl (Or.inl ⟨hE, hex⟩))
    · exact Or.inr (Or.inr (hnonedge_bad sample hsuccess hE))
  · exact hBadCertOrGeom
  · exact hBadPoly
  · exact hη_nonneg
  · exact cert.card_bound
  · exact hBudget
  · exact hNonheavy

/--
Section 8 list decoding with the Corollary 5.6 sampler budget inlined. Compared
with `exists_heavy_candidate_of_hyperplanePairCertificate_goingUp`, the
per-candidate non-heavy rarity hypothesis is replaced by the variance bound `≤ 1 / H` of
each listed candidate's density around its global value, and the budget becomes
`(4 / δPair) / (H ε²) < γ² - (δPair + βGeom + ζ)`. The conclusion is a listed candidate `c` with
`τ ≤ global c`.
-/
theorem exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper] [DecidableEq Candidate]
    (success : Core → Hyper → Point → Prop)
    (E : Hyper → Hyper → Prop)
    (pairExplains : Candidate → Hyper → Prop)
    {δPair : ℝ}
    (cert : HyperplanePairListCertificate E pairExplains δPair)
    (density : Candidate → (Core × Point) × (Hyper × Hyper) → ℝ)
    (global : Candidate → ℝ)
    (BadGeom BadPoly : (Core × Point) × (Hyper × Hyper) → Prop)
    {level τ ε γ βGeom ζ H : ℝ}
    (hε_pos : 0 < ε) (hδPair_pos : 0 < δPair) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (Hyper × Hyper)),
        pairSampleExplains (Core := Core) (Point := Point) pairExplains c sample →
          level ≤ density c sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample →
          ¬ E sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hvar :
      ∀ c : Candidate, c ∈ cert.candidates →
        Probability.avg (fun sample : (Core × Point) × (Hyper × Hyper) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  let PairExplains :
      Candidate → (Core × Point) × (Hyper × Hyper) → Prop :=
    pairSampleExplains (Core := Core) (Point := Point) pairExplains
  let BadCertOrGeom : (Core × Point) × (Hyper × Hyper) → Prop :=
    fun sample =>
      pairSampleUnexplained
        (Core := Core) (Point := Point) E pairExplains cert.candidates sample ∨
        BadGeom sample
  have hBadCert :
      eventProb (pairSampleUnexplained
        (Core := Core) (Point := Point) E pairExplains cert.candidates) ≤ δPair :=
    eventProb_pairSampleUnexplained_le
      (Core := Core) (Point := Point) E pairExplains cert.candidates
      cert.edge_unexplained_bound
  have hBadCertOrGeom : eventProb BadCertOrGeom ≤ δPair + βGeom := by
    have hor := eventProb_or_le
      (fun sample : (Core × Point) × (Hyper × Hyper) =>
        pairSampleUnexplained
          (Core := Core) (Point := Point) E pairExplains cert.candidates sample)
      BadGeom
    dsimp [BadCertOrGeom] at hor ⊢
    linarith
  have hMassPair :
      γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) ≤
        eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
          ListSoundness.goodIndexedEvent cert.candidates PairExplains sample) := by
    have hMass :
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) ≤
          eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
            ListSoundness.goodIndexedEvent cert.candidates PairExplains sample) :=
      eventProb_actual_ge_sq_sub_two_bad_of_oneHyperplaneSuccess
        success
        (fun sample : (Core × Point) × (Hyper × Hyper) =>
          ListSoundness.goodIndexedEvent cert.candidates PairExplains sample)
        BadCertOrGeom BadPoly hγ_nonneg hγ ?_ hBadCertOrGeom hBadPoly
    · exact hMass
    · intro sample hsuccess
      by_cases hE : E sample.2.1 sample.2.2
      · by_cases hex :
          ∃ c : Candidate,
            c ∈ cert.candidates ∧
              pairExplains c sample.2.1 ∧ pairExplains c sample.2.2
        · exact Or.inl hex
        · exact Or.inr (Or.inl (Or.inl ⟨hE, hex⟩))
      · exact Or.inr (Or.inr (hnonedge_bad sample hsuccess hE))
  have hMassLevel :
      γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) ≤
        eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
          ListSoundness.goodIndexedEvent cert.candidates
            (fun c sample => level ≤ density c sample) sample) := by
    calc
      γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ)
          ≤ eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
              ListSoundness.goodIndexedEvent cert.candidates PairExplains sample) := hMassPair
      _ ≤ eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
              ListSoundness.goodIndexedEvent cert.candidates
                (fun c sample => level ≤ density c sample) sample) := by
            apply eventProb_mono
            intro sample hsample
            rcases hsample with ⟨c, hc, hcx⟩
            exact ⟨c, hc, hExplains_le_density c sample hcx⟩
  exact exists_heavy_candidate_of_mr_sampler_budget
    (Ω := (Core × Point) × (Hyper × Hyper)) (ι := Candidate)
    cert.candidates density global
    (level := level) (τ := τ) (ε := ε)
    (γ := γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (δ := δPair) (H := H)
    hε_pos hδPair_pos hH_pos hε_le cert.card_bound hMassLevel hBudget hvar

end

end
end PCP.MRLowDegree
