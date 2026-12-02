import PCP.MRLowDegree.DimensionInduction.GoingUp.Averaging
import Codes.ListDecoding.Soundness

/-!
# Finite list consolidation

Lemma 6.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
and the consolidation step of their Section 8 use the same finite argument: once a list decoder
has produced a bounded candidate list, a large total explanation mass forces some candidate to
have large global agreement.  A sampler theorem supplies the bound on how much a non-heavy
candidate can explain; this file proves the union-bound and pigeonhole part.
-/

namespace PCP.MRLowDegree
section
open Probability Codes


noncomputable section

variable {Ω ι : Type*} [Fintype Ω]

/--
If every candidate in `Good` is non-heavy, and each non-heavy candidate can
explain at most `η` of the local samples, then the whole good list explains at
most `|Good| * η` mass.
-/
theorem goodIndexedEvent_prob_le_card_mul_of_not_heavy
    [DecidableEq ι] (Good : Finset ι) (Explains : ι → Ω → Prop)
    (Heavy : ι → Prop) {η : ℝ}
    (hNonheavy : ∀ i : ι, i ∈ Good → ¬ Heavy i → eventProb (Explains i) ≤ η)
    (hNoHeavy : ∀ i : ι, i ∈ Good → ¬ Heavy i) :
    eventProb (fun ω : Ω => ListSoundness.goodIndexedEvent Good Explains ω) ≤
      (Good.card : ℝ) * η :=
  ListSoundness.goodIndexedEvent_prob_le_card_mul Good Explains
    (fun i hi => hNonheavy i hi (hNoHeavy i hi))

/--
Finite consolidation: if the good list explains local mass at least `γ`, and
`|Good| * η < γ`, then some good candidate is heavy.
-/
theorem exists_heavy_candidate_of_explanation_lower_bound
    [DecidableEq ι] (Good : Finset ι) (Explains : ι → Ω → Prop)
    (Heavy : ι → Prop) {η γ : ℝ}
    (hMass :
      γ ≤ eventProb (fun ω : Ω => ListSoundness.goodIndexedEvent Good Explains ω))
    (hBudget : (Good.card : ℝ) * η < γ)
    (hNonheavy : ∀ i : ι, i ∈ Good → ¬ Heavy i → eventProb (Explains i) ≤ η) :
    ∃ i : ι, i ∈ Good ∧ Heavy i := by
  by_contra hnone
  have hNoHeavy : ∀ i : ι, i ∈ Good → ¬ Heavy i := by
    intro i hi hheavy
    exact hnone ⟨i, hi, hheavy⟩
  have hupper := goodIndexedEvent_prob_le_card_mul_of_not_heavy
    Good Explains Heavy hNonheavy hNoHeavy
  linarith

/--
List-size form of finite consolidation: if `|Good| ≤ L`, every non-heavy candidate explains at
most `η ≥ 0`, the list explains mass at least `γ`, and `L η < γ`, then some candidate in `Good`
is heavy.
-/
theorem exists_heavy_candidate_of_list_size_bound
    [DecidableEq ι] (Good : Finset ι) (Explains : ι → Ω → Prop)
    (Heavy : ι → Prop) {η γ L : ℝ}
    (hη_nonneg : 0 ≤ η)
    (hCard : (Good.card : ℝ) ≤ L)
    (hMass :
      γ ≤ eventProb (fun ω : Ω => ListSoundness.goodIndexedEvent Good Explains ω))
    (hBudget : L * η < γ)
    (hNonheavy : ∀ i : ι, i ∈ Good → ¬ Heavy i → eventProb (Explains i) ≤ η) :
    ∃ i : ι, i ∈ Good ∧ Heavy i := by
  apply exists_heavy_candidate_of_explanation_lower_bound
    Good Explains Heavy hMass ?_ hNonheavy
  exact (mul_le_mul_of_nonneg_right hCard hη_nonneg).trans_lt hBudget

section GoingUp

variable {Core Hyper Point ι : Type*}
variable [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
variable [Fintype Hyper] [Nonempty Hyper] [DecidableEq ι]

/--
Finite Section 8 consolidation.  Suppose one-hyperplane success has probability at least
`γ ≥ 0`, and every two-hyperplane success sample is explained by `Good`, or lies in `BadGeom`
(probability `≤ β`), or in `BadPoly` (probability `≤ ζ`).  If `|Good| ≤ L`, every non-heavy
candidate explains at most `η ≥ 0`, and `L η < γ² - (β + ζ)`, then some candidate in `Good` is
heavy.
-/
theorem exists_heavy_candidate_of_goingUp_explanation
    (success : Core → Hyper → Point → Prop)
    (Good : Finset ι)
    (Explains : ι → (Core × Point) × (Hyper × Hyper) → Prop)
    (Heavy : ι → Prop)
    (BadGeom BadPoly : (Core × Point) × (Hyper × Hyper) → Prop)
    {γ β ζ η L : ℝ}
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hcover :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample →
          ListSoundness.goodIndexedEvent Good Explains sample ∨
            BadGeom sample ∨ BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ β)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hη_nonneg : 0 ≤ η)
    (hCard : (Good.card : ℝ) ≤ L)
    (hBudget : L * η < γ ^ (2 : ℕ) - (β + ζ))
    (hNonheavy : ∀ i : ι, i ∈ Good → ¬ Heavy i → eventProb (Explains i) ≤ η) :
    ∃ i : ι, i ∈ Good ∧ Heavy i := by
  have hMass :
      γ ^ (2 : ℕ) - (β + ζ) ≤
        eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
          ListSoundness.goodIndexedEvent Good Explains sample) :=
    eventProb_actual_ge_sq_sub_two_bad_of_oneHyperplaneSuccess
      success
      (fun sample : (Core × Point) × (Hyper × Hyper) =>
        ListSoundness.goodIndexedEvent Good Explains sample)
      BadGeom BadPoly hγ_nonneg hγ hcover hBadGeom hBadPoly
  exact exists_heavy_candidate_of_list_size_bound
    Good Explains Heavy hη_nonneg hCard hMass hBudget hNonheavy

end GoingUp

end

end
end PCP.MRLowDegree
