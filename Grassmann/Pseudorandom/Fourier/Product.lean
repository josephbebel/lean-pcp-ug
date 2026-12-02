import Grassmann.Pseudorandom.Fourier.Parseval

/-!
# Fourier products on tuple space

This file proves the convolution law for Fourier coefficients on the tuple space `HVertex ι V`
used in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006): the coefficient of `F * G` at `T` is `∑_S F̂(S) Ĝ(T + S)`. Over `F₂` the
equation `S + U = T` has the unique solution `U = T + S`, which collapses the double sum. The
file also records the square case and two Parseval identities for products.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/-- Over an `F₂`-module, the right summand in `S + U = T` is uniquely `T + S`. -/
theorem tuple_add_eq_iff_right_eq_add
    {ι : Type u} {V : Type v} [AddCommGroup V] [Module F2 V]
    (S U T : ι → V) :
    (fun i => S i + U i) = T ↔ U = fun i => T i + S i := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    calc
      U i = S i + (S i + U i) := by
        rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
      _ = S i + T i := by
        rw [hi]
      _ = T i + S i := by
        rw [add_comm]
  · intro h
    subst U
    funext i
    calc
      S i + (T i + S i) = S i + (S i + T i) := by
        rw [add_comm (T i) (S i)]
      _ = T i := by
        rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

/--
A double sum over pairs of frequencies `(S, U)` restricted to `S + U = T` collapses to a single
sum over `S`, since the unique solution is `U = T + S`.
-/
theorem sum_pair_frequency_add_eq_convolution
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (a b : (ι → V) → ℝ) (T : ι → V) :
    (∑ p : (ι → V) × (ι → V),
        a p.1 * b p.2 *
          (if (fun i => p.1 i + p.2 i) = T then 1 else 0)) =
      ∑ S : ι → V, a S * b (fun i => T i + S i) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single (fun i => T i + S i)]
  · have hfreq : (fun i => S i + (T i + S i)) = T :=
      (tuple_add_eq_iff_right_eq_add S (fun i => T i + S i) T).mpr rfl
    rw [ite_eq_left hfreq]
    ring
  · intro U _ hU
    have hfreq_ne : (fun i => S i + U i) ≠ T := by
      intro hfreq
      exact hU ((tuple_add_eq_iff_right_eq_add S U T).mp hfreq)
    rw [ite_eq_right hfreq_ne]
    ring
  · intro hnot_mem
    exact False.elim (hnot_mem (Finset.mem_univ _))

/--
Pointwise multiplication becomes convolution of Fourier coefficients on tuple space:
`(F * G)^(T) = ∑_S F̂(S) Ĝ(T + S)`. The proof multiplies the Fourier inversion expansions of
`F` and `G` and collects the frequencies with `S + U = T`.
-/
theorem fourierCoeff_mul_eq_sum_fourierCoeff_mul_fourierCoeff_add
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F G : HVertex ι V → ℝ) (T : ι → V) :
    fourierCoeff B (fun x : HVertex ι V => F x * G x) T =
      ∑ S : ι → V,
        fourierCoeff B F S * fourierCoeff B G (fun i => T i + S i) := by
  classical
  let coeffF : (ι → V) → ℝ := fun S => fourierCoeff B F S
  let coeffG : (ι → V) → ℝ := fun U => fourierCoeff B G U
  let coeffPair : ((ι → V) × (ι → V)) → ℝ := fun p => coeffF p.1 * coeffG p.2
  let freqPair : ((ι → V) × (ι → V)) → ι → V := fun p i => p.1 i + p.2 i
  have hprod :
      (fun x : HVertex ι V => F x * G x) =
        hCharacterCombination B coeffPair freqPair := by
    funext x
    have hF :
        hCharacterCombination B coeffF (fun S : ι → V => S) x = F x := by
      simpa [coeffF] using congrFun (hCharacterCombination_fourierCoeff_eq B hB F) x
    have hG :
        hCharacterCombination B coeffG (fun U : ι → V => U) x = G x := by
      simpa [coeffG] using congrFun (hCharacterCombination_fourierCoeff_eq B hB G) x
    rw [← hF, ← hG]
    rw [hCharacterCombination_mul B coeffF coeffG
      (fun S : ι → V => S) (fun U : ι → V => U) x]
    rfl
  rw [hprod]
  rw [fourierCoeff_hCharacterCombination B hB coeffPair freqPair T]
  change
    (∑ p : (ι → V) × (ι → V),
        coeffF p.1 * coeffG p.2 *
          (if (fun i => p.1 i + p.2 i) = T then 1 else 0)) =
      ∑ S : ι → V, coeffF S * coeffG (fun i => T i + S i)
  exact sum_pair_frequency_add_eq_convolution coeffF coeffG T

/--
The Fourier coefficient of a pointwise square is the autocorrelation of the Fourier
coefficients: `(F²)^(T) = ∑_S F̂(S) F̂(T + S)`.
-/
theorem fourierCoeff_sq_eq_sum_fourierCoeff_mul_fourierCoeff_add
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (T : ι → V) :
    fourierCoeff B (fun x : HVertex ι V => F x ^ 2) T =
      ∑ S : ι → V,
        fourierCoeff B F S * fourierCoeff B F (fun i => T i + S i) := by
  have hsq : (fun x : HVertex ι V => F x ^ 2) = fun x => F x * F x := by
    funext x
    ring
  rw [hsq]
  exact fourierCoeff_mul_eq_sum_fourierCoeff_mul_fourierCoeff_add B hB F F T

/--
Parseval applied to `F²` and `G²`, with both coefficients written as autocorrelations:
`∑_T (∑_S F̂(S) F̂(T + S)) (∑_U Ĝ(U) Ĝ(T + U)) = E[F² G²]`.
-/
theorem sum_autocorrelation_convolution_mul_eq_avg_sq_mul_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F G : HVertex ι V → ℝ) :
    (∑ T : ι → V,
        (∑ S : ι → V,
          fourierCoeff B F S * fourierCoeff B F (fun i => T i + S i)) *
        (∑ U : ι → V,
          fourierCoeff B G U * fourierCoeff B G (fun i => T i + U i))) =
      Probability.avg (fun x : HVertex ι V => F x ^ 2 * G x ^ 2) := by
  calc
    (∑ T : ι → V,
        (∑ S : ι → V,
          fourierCoeff B F S * fourierCoeff B F (fun i => T i + S i)) *
        (∑ U : ι → V,
          fourierCoeff B G U * fourierCoeff B G (fun i => T i + U i))) =
        ∑ T : ι → V,
          fourierCoeff B (fun x : HVertex ι V => F x ^ 2) T *
            fourierCoeff B (fun x : HVertex ι V => G x ^ 2) T := by
      apply Finset.sum_congr rfl
      intro T _
      rw [fourierCoeff_sq_eq_sum_fourierCoeff_mul_fourierCoeff_add B hB F T]
      rw [fourierCoeff_sq_eq_sum_fourierCoeff_mul_fourierCoeff_add B hB G T]
    _ = Probability.avg (fun x : HVertex ι V => F x ^ 2 * G x ^ 2) := by
      exact sum_fourierCoeff_mul_eq_avg_mul B hB
        (fun x : HVertex ι V => F x ^ 2) (fun x => G x ^ 2)

/--
Parseval for a pointwise product, with each coefficient written as a convolution:
`E[(F G)²] = ∑_T (∑_S F̂(S) Ĝ(T + S))²`.
-/
theorem avg_mul_sq_eq_sum_convolution_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F G : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex ι V => (F x * G x) ^ 2) =
      ∑ T : ι → V,
        (∑ S : ι → V,
          fourierCoeff B F S * fourierCoeff B G (fun i => T i + S i)) ^ 2 := by
  rw [← sum_fourierCoeff_sq_eq_avg_sq B hB (fun x : HVertex ι V => F x * G x)]
  apply Finset.sum_congr rfl
  intro T _
  rw [fourierCoeff_mul_eq_sum_fourierCoeff_mul_fourierCoeff_add B hB]

end Grassmann.Pseudorandom
