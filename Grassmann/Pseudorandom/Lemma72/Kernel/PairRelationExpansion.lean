import Grassmann.Pseudorandom.Lemma72.M1Restriction
import Grassmann.Pseudorandom.Section7.PartialDiagonal

/-!
# Fourier expansion over a set of constrained pairs

In the common-prefix step of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), a square evaluated at the first
static assignment and a square evaluated at the third static assignment are averaged over a
finite type `Pair` of constrained pairs. This file expands that product into Fourier
coefficients, keeping the average over `Pair` as the kernel
(`avg_pair_sq_mul_sq_eq_fourierKernel`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v w

/-- Taking the static Fourier coefficient of a fixed-static live coefficient
recovers the full coefficient, for an arbitrary equivalence between the full index type and a
static/live sum. -/
theorem fourierCoeff_fixedStaticFourierCoeff_ofSplit
    {I : Type u} {S L : Type v} {V : Type w}
    [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (e : I ≃ S ⊕ L)
    (G : HVertex I V → ℝ)
    (staticFrequency : S → V) (liveFrequency : L → V) :
    fourierCoeff B
        (fun static : HVertex S V =>
          fourierCoeff B
            (fun live : HVertex L V =>
              G (fun i => Sum.elim static live (e i)))
            liveFrequency)
        staticFrequency =
      fourierCoeff B G
        (fun i => Sum.elim staticFrequency liveFrequency (e i)) := by
  let Gsplit : HVertex (S ⊕ L) V → ℝ :=
    fun assignment => G (fun i => assignment (e i))
  change fourierCoeff B
      (fun static : HVertex S V =>
        fourierCoeff B
          (fun live : HVertex L V => Gsplit (Sum.elim static live))
          liveFrequency)
      staticFrequency = _
  rw [partialFourierCoeff_fourierCoeff B Gsplit staticFrequency liveFrequency]
  exact fourierCoeff_comp_indexEquiv B G e
    (Sum.elim staticFrequency liveFrequency)

/-- For an orthogonal pairing and maps `first third : Pair → HVertex S V`, the average over
`Pair` of `G(first)² · H(third)²` equals the sum over four frequencies of the product of four
Fourier coefficients with the average over `Pair` of the two characters at `first` and `third`. -/
theorem avg_pair_sq_mul_sq_eq_fourierKernel
    {S : Type u} {V : Type v} {Pair : Type w}
    [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [Fintype Pair]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first third : Pair → HVertex S V)
    (G H : HVertex S V → ℝ) :
    Probability.avg (fun pair : Pair => G (first pair) ^ 2 * H (third pair) ^ 2) =
      ∑ fourth : S → V, ∑ thirdFrequency : S → V,
        ∑ second : S → V, ∑ firstFrequency : S → V,
          fourierCoeff B G firstFrequency *
            fourierCoeff B G second *
            fourierCoeff B H thirdFrequency *
            fourierCoeff B H fourth *
            Probability.avg (fun pair : Pair =>
              hCharacter B
                  (fun i => firstFrequency i + second i) (first pair) *
                hCharacter B
                  (fun i => thirdFrequency i + fourth i) (third pair)) := by
  classical
  have hexpand : ∀ pair : Pair,
      G (first pair) ^ 2 * H (third pair) ^ 2 =
        ∑ fourth : S → V, ∑ thirdFrequency : S → V,
          ∑ second : S → V, ∑ firstFrequency : S → V,
            fourierCoeff B G firstFrequency *
              fourierCoeff B G second *
              fourierCoeff B H thirdFrequency *
              fourierCoeff B H fourth *
              (hCharacter B
                  (fun i => firstFrequency i + second i) (first pair) *
                hCharacter B
                  (fun i => thirdFrequency i + fourth i) (third pair)) := by
    intro pair
    rw [pow_two, pow_two]
    rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB G)
      (first pair)]
    rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB H)
      (third pair)]
    unfold hCharacterCombination
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro fourth _
    apply Finset.sum_congr rfl
    intro thirdFrequency _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro firstFrequency _
    rw [hCharacter_add B firstFrequency second (first pair)]
    rw [hCharacter_add B thirdFrequency fourth (third pair)]
    ring
  simp_rw [hexpand]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro fourth _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro thirdFrequency _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro firstFrequency _
  rw [Probability.avg_mul_left]

end Grassmann.Pseudorandom
