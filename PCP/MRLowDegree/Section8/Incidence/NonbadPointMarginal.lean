import Probability.Events.Basic
import PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction

/-!
# Point-marginal domination on good samples

This file defines `NonbadPointMarginalDomination`, domination of a sampler's point marginal by
the uniform distribution after removing a bad event, and proves the finite counting criterion
for it.  This is the form needed by the incidence sampler of Lemma 7.1 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*: the paper only needs domination
after removing the tangent (bad) event, which is weaker than a globally balanced incidence.
-/

namespace PCP.MRLowDegree
section
open Probability

noncomputable section

variable {Ω Point : Type*}

/--
Localized point-marginal domination: for every event `E` on points, the probability that a
sample is not bad and its point lies in `E` is at most the uniform probability of `E`.  The
sampler may behave arbitrarily on `bad` samples.
-/
def NonbadPointMarginalDomination [Fintype Ω] [Fintype Point]
    (bad : Ω → Prop) (point : Ω → Point) : Prop :=
  ∀ E : Point → Prop, eventProb (fun ω : Ω => ¬ bad ω ∧ E (point ω)) ≤ eventProb E

/-- The samples over a target point `p` that are not bad. -/
def nonbadFiberPreimageFinset
    [Fintype Ω] (bad : Ω → Prop) (point : Ω → Point) (p : Point) :
    Finset Ω := by
  classical
  exact (Finset.univ : Finset Ω).filter fun ω => ¬ bad ω ∧ point ω = p

/--
Fiber decomposition of a bad-filtered event preimage: the samples that are not bad and whose
point lies in `E` correspond to pairs of a point in `E` and a good sample over it.
-/
def nonbadPreimageSubtypeEquivSigma
    (bad : Ω → Prop) (point : Ω → Point) (E : Point → Prop) :
    {ω : Ω // ¬ bad ω ∧ E (point ω)} ≃
      Sigma (fun p : {p : Point // E p} =>
        {ω : Ω // ¬ bad ω ∧ point ω = p.1}) where
  toFun ω :=
    ⟨⟨point ω.1, ω.2.2⟩, ⟨ω.1, ω.2.1, rfl⟩⟩
  invFun pω :=
    ⟨pω.2.1, ⟨pω.2.2.1, by
      rw [pω.2.2.2]
      exact pω.1.2⟩⟩
  left_inv ω := by
    rfl
  right_inv pω := by
    rcases pω with ⟨⟨p, hp⟩, ⟨ω, hnotbad, hpoint⟩⟩
    cases hpoint
    rfl

/--
If the sample space has `|Point| * N` elements and every target point has at most `N` good
preimages, then `NonbadPointMarginalDomination bad point` holds: on good samples the point
marginal is dominated by the uniform distribution on `Point`.

This is the localized analogue of `pointMarginalDomination_of_card_fiber_le_expected`.
-/
theorem nonbadPointMarginalDomination_of_card_nonbad_fiber_le_expected
    [Fintype Ω] [Fintype Point]
    (bad : Ω → Prop) (point : Ω → Point) (N : ℕ)
    (hcard : Fintype.card Ω = Fintype.card Point * N)
    (hfiber :
      ∀ p : Point, (nonbadFiberPreimageFinset bad point p).card ≤ N) :
    NonbadPointMarginalDomination bad point := by
  classical
  intro E
  let preimage : Ω → Prop := fun ω => ¬ bad ω ∧ E (point ω)
  let target : Point → Prop := E
  have hfiber_subtype :
      ∀ p : Point, Fintype.card {ω : Ω // ¬ bad ω ∧ point ω = p} ≤ N := by
    intro p
    rw [Fintype.card_subtype]
    exact hfiber p
  have hpre_count :
      Fintype.card {ω : Ω // preimage ω} ≤
        Fintype.card {p : Point // target p} * N := by
    calc
      Fintype.card {ω : Ω // preimage ω} =
          Fintype.card
            (Sigma (fun p : {p : Point // target p} =>
              {ω : Ω // ¬ bad ω ∧ point ω = p.1})) := by
            exact Fintype.card_congr
              (nonbadPreimageSubtypeEquivSigma bad point target)
      _ =
          ∑ p : {p : Point // target p},
            Fintype.card {ω : Ω // ¬ bad ω ∧ point ω = p.1} := by
            rw [Fintype.card_sigma]
      _ ≤ ∑ _p : {p : Point // target p}, N := by
            apply Finset.sum_le_sum
            intro p _hp
            exact hfiber_subtype p.1
      _ = Fintype.card {p : Point // target p} * N := by
            simp [Finset.sum_const]
  have hpre_count_real :
      (Fintype.card {ω : Ω // preimage ω} : ℝ) ≤
        (Fintype.card {p : Point // target p} : ℝ) * (N : ℝ) := by
    exact_mod_cast hpre_count
  have hden_nonneg : 0 ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  calc
    eventProb (fun ω : Ω => ¬ bad ω ∧ E (point ω))
        = (Fintype.card {ω : Ω // preimage ω} : ℝ) /
            (Fintype.card Ω : ℝ) := by
          rw [eventProb_eq_card_subtype_div preimage]
    _ ≤ ((Fintype.card {p : Point // target p} : ℝ) * (N : ℝ)) /
        (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right hpre_count_real hden_nonneg
    _ ≤ (Fintype.card {p : Point // target p} : ℝ) /
        (Fintype.card Point : ℝ) := by
          by_cases hN : (N : ℝ) = 0
          · have hcardΩ_zero : (Fintype.card Ω : ℝ) = 0 := by
              rw [hcard]
              norm_num [hN]
            have hnum_zero :
                (Fintype.card {p : Point // target p} : ℝ) * (N : ℝ) = 0 := by
              simp [hN]
            rw [hnum_zero, hcardΩ_zero, zero_div]
            exact div_nonneg
              (show (0 : ℝ) ≤ Fintype.card {p : Point // target p} from
                Nat.cast_nonneg _)
              (show (0 : ℝ) ≤ Fintype.card Point from Nat.cast_nonneg _)
          · have hcard_real :
                (Fintype.card Ω : ℝ) = (Fintype.card Point : ℝ) * (N : ℝ) := by
              rw [hcard]
              norm_num
            rw [hcard_real]
            exact le_of_eq (by field_simp [hN])
    _ = eventProb E := by
          rw [eventProb_eq_card_subtype_div target]

end

end
end PCP.MRLowDegree
