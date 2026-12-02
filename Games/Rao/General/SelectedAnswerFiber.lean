import Probability.FDist.Information.PublicFiberTransfer
import Games.Rao.General.AnswerSupport
import Games.Rao.General.QuestionMovement

/-!
# Fiber tensorization with Alice's answers on `S` as the selected variable

The tensorization theorem for fibers of a public variable,
`FDist.mixed_publicFiber_kernel_tv_avg_le_of_smallSupport_subevent_fintype`, needs a bound on the
number of selected values with positive mass in each fiber. In the general-game argument of Anup
Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, the selected value is
Alice's answer string on `S`, so that bound is `2^{c·|S|}` whenever her answer alphabet has at most
`2^c` elements. This file states the theorem with that bound supplied, for an arbitrary public
variable and arbitrary kernels, in a sum form and an `avgOutside` form.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.Game

open scoped BigOperators

/-- Fiber tensorization with Alice's answer strings on `S` as the selected values, for a subevent
with fiber masses `m' ≤ m` and `m' ≤ 1`, both of nonzero total mass. Assume Alice's alphabet has
at most `2^c` elements, `ι` is nonempty, `0 ≤ β`, the subevent has mass at least `2^{-d}`,
`c·|S| + d ≤ β²|ι|`, and on every fiber `x` of positive `m'`-mass the sum over `i` of
`TV(K x i, L x i)` is at most `√(|ι| · log₂(1/m' x))`, where `Kfull` and `Lfull` agree with `K`
and `L` on these fibers. Then the average over `i` of the TV distance between the laws obtained
from the `m`-posterior by `Kfull` and by `Lfull` is at most `β + 2(1 - mass(m')/mass(m))`. -/
theorem _root_.Games.Game.mixed_publicFiber_kernel_tv_avg_le_of_selectedAnswers_subevent
    {ι α ρ A : Type*} [Fintype ι] [Fintype α] [Fintype ρ] [Fintype A]
    {n : ℕ} (S : Finset (Fin n)) (η : FDist ρ)
    {m m' : ρ → SelectedAnswers A S → NNReal}
    (hE : FDist.publicFiberEventMassNNReal η m ≠ 0)
    (hE' : FDist.publicFiberEventMassNNReal η m' ≠ 0)
    (hm_le : ∀ r a, m' r a ≤ m r a)
    (hm' : ∀ r a, (m' r a : ℝ) ≤ 1)
    (K L :
      {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0} → ι → FDist α)
    (Kfull Lfull : ρ × SelectedAnswers A S → ι → FDist α)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hprob : pow2 (-d) ≤ FDist.publicFiberEventMass η m')
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (Fintype.card ι : ℝ))
    (hfiber :
      ∀ x : {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0},
        (∑ i : ι, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) *
            log2 (((m' x.1.1 x.1.2 : ℝ))⁻¹)))
    (hK : ∀ x : {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0},
      ∀ i, Kfull x.1 i = K x i)
    (hL : ∀ x : {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0},
      ∀ i, Lfull x.1 i = L x i) :
    ((∑ i : ι,
      FDist.tv
        ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
          (Kfull x i).map fun a => (x, a))
        ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
          (Lfull x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤
      β + 2 * (1 - FDist.publicFiberEventMass η m' / FDist.publicFiberEventMass η m) := by
  refine
    FDist.mixed_publicFiber_kernel_tv_avg_le_of_smallSupport_subevent_fintype
      η hE hE' hm_le hm' K L Kfull Lfull hι hβ ?_ hprob hbudget hfiber hK hL
  intro r
  exact selectedAnswers_subtype_card_le_pow2_card_mul S hA (fun a => m' r a ≠ 0)

/-- Version of `mixed_publicFiber_kernel_tv_avg_le_of_selectedAnswers_subevent` with `ι` the
coordinates outside `S` (assumed nonempty) and the conclusion written with `avgOutside`. -/
theorem _root_.Games.Game.avgOutside_publicFiber_kernel_tv_le_of_selectedAnswers_subevent
    {α ρ A : Type*} [Fintype α] [Fintype ρ] [Fintype A]
    {n : ℕ} (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (η : FDist ρ)
    {m m' : ρ → SelectedAnswers A S → NNReal}
    (hE : FDist.publicFiberEventMassNNReal η m ≠ 0)
    (hE' : FDist.publicFiberEventMassNNReal η m' ≠ 0)
    (hm_le : ∀ r a, m' r a ≤ m r a)
    (hm' : ∀ r a, (m' r a : ℝ) ≤ 1)
    (K L :
      {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (Kfull Lfull : ρ × SelectedAnswers A S → Fin n → FDist α)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hprob : pow2 (-d) ≤ FDist.publicFiberEventMass η m')
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ))
    (hfiber :
      ∀ x : {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((outsideCard S : ℝ) *
            log2 (((m' x.1.1 x.1.2 : ℝ))⁻¹)))
    (hK : ∀ x : {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Kfull x.1 i.1 = K x i)
    (hL : ∀ x : {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Lfull x.1 i.1 = L x i) :
    avgOutside S
      (fun i =>
        FDist.tv
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Lfull x i).map fun a => (x, a)))
      ≤ β + 2 * (1 - FDist.publicFiberEventMass η m' / FDist.publicFiberEventMass η m) := by
  let Outside := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let f : Fin n → ℝ := fun i =>
    FDist.tv
      ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
        (Kfull x i).map fun a => (x, a))
      ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
        (Lfull x i).map fun a => (x, a))
  have houtside_card_nat :
      Fintype.card Outside = ((Finset.univ : Finset (Fin n)) \ S).card := by
    simp [Outside]
    rw [Finset.card_sdiff_of_subset]
    · simp
    · intro i _hi
      simp
  have houtside_card : (Fintype.card Outside : ℝ) = (outsideCard S : ℝ) := by
    change (Fintype.card Outside : ℝ) =
      (((Finset.univ : Finset (Fin n)) \ S).card : ℝ)
    exact_mod_cast houtside_card_nat
  have houtside_ne : Fintype.card Outside ≠ 0 := by
    rw [houtside_card_nat]
    exact Finset.card_ne_zero.mpr hout
  have hbudget' :
      c * (S.card : ℝ) + d ≤ β ^ 2 * (Fintype.card Outside : ℝ) := by
    rwa [houtside_card]
  have hfiber' :
      ∀ x : {x : ρ × SelectedAnswers A S // m' x.1 x.2 ≠ 0},
        (∑ i : Outside, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((Fintype.card Outside : ℝ) *
            log2 (((m' x.1.1 x.1.2 : ℝ))⁻¹)) := by
    intro x
    rw [houtside_card]
    exact hfiber x
  have hmain :
      ((∑ i : Outside,
        FDist.tv
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Kfull x i.1).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Lfull x i.1).map fun a => (x, a))) /
          (Fintype.card Outside : ℝ)) ≤
        β + 2 * (1 - FDist.publicFiberEventMass η m' / FDist.publicFiberEventMass η m) := by
    exact
      mixed_publicFiber_kernel_tv_avg_le_of_selectedAnswers_subevent
        (ι := Outside) (α := α) (ρ := ρ) (A := A) S η
        hE hE' hm_le hm' K L
        (fun x i => Kfull x i.1)
        (fun x i => Lfull x i.1)
        hA houtside_ne hβ hprob hbudget' hfiber'
        hK hL
  have havg :
      avgOutside S f = (∑ i : Outside, f i.1) / (Fintype.card Outside : ℝ) := by
    simpa [Outside] using avgOutside_eq_subtype_sum_div_of_nonempty S hout f
  rw [show
    avgOutside S
      (fun i =>
        FDist.tv
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Lfull x i).map fun a => (x, a))) = avgOutside S f by rfl]
  rw [havg]
  exact hmain

end

end

end Games.Rao
