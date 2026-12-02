import Grassmann.Pseudorandom.Eq30.IndicatorReshape.IndicatorProductBoundedWeight

/-!
# The equation-(29) indicator sum over the nine free blocks

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). A cleared equation-(29) frequency has thirteen blocks; the indicator
in equation (29) forces `P2 = Y2`, `Y5 = P5`, `S0 = 0` and `X1 = 0`. This file defines the
projection `Eq29.ClearedFrequency.toForcedProduct` to the nine remaining (free) blocks, counts the
forced support, and rewrites the indicator sum `eq29ClearedIndicatorSum` as a sum over the free
blocks (`eq29ClearedIndicatorSum_eq_sum_forcedProduct`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- The projection of a cleared equation-(29) frequency to its nine free blocks
`(W1, Y2, Z3, B4, Y5, T6, Q0, D0pp, N1)`, forgetting the four forced blocks. -/
def Eq29.ClearedFrequency.toForcedProduct
    {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1 where
  W1 := freq.W1
  Y2 := freq.Y2
  Z3 := freq.Z3
  B4 := freq.B4
  Y5 := freq.Y5
  T6 := freq.T6
  Q0 := freq.Q0
  D0pp := freq.D0pp
  N1 := freq.N1

/-- `toForcedProduct` is a left inverse of `ofForcedProduct`. -/
theorem Eq29.ClearedFrequency.toForcedProduct_ofForcedProduct
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1) :
    Eq29.ClearedFrequency.toForcedProduct
      (Eq29.ClearedFrequency.ofForcedProduct freq) = freq := by
  cases freq
  rfl

/-- `ofForcedProduct` lands in the forced support. -/
theorem Eq29.ClearedFrequency.ofForcedProduct_mem_forcedSupport
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ofForcedProduct freq ∈
      Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1 := by
  simp [Eq29.ClearedFrequency.forcedSupport,
    Eq29.ClearedFrequency.ofForcedProduct]

/-- On the forced support, `ofForcedProduct` is a left inverse of `toForcedProduct`. -/
theorem Eq29.ClearedFrequency.ofForcedProduct_toForcedProduct_of_mem_forcedSupport
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    {freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1}
    (hfreq : freq ∈
      Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ofForcedProduct
      (Eq29.ClearedFrequency.toForcedProduct freq) = freq := by
  simp [Eq29.ClearedFrequency.forcedSupport] at hfreq
  rcases hfreq with ⟨hP2, hP5, hS0, hX1⟩
  rcases freq with
    ⟨W1, P2, Y2, Z3, B4, Y5, P5, T6, Q0, S0, D0pp, N1, X1⟩
  dsimp [Eq29.ClearedFrequency.ofForcedProduct,
    Eq29.ClearedFrequency.toForcedProduct] at *
  rw [hP2, ← hP5, hS0, hX1]

/-- The forced equation-(29) support, cut out by `P2 = Y2`, `Y5 = P5`, `S0 = 0` and `X1 = 0`, has
`|V| ^ (sigma1 + ⋯ + delta1)` elements, as many as `ForcedProduct`. -/
@[simp] theorem Eq29.ClearedFrequency.card_forcedSupport
    (V : Type*) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    (Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1).card =
      Fintype.card V ^
        (sigma1 + sigma2 + sigma3 + sigma4 + phi5 + phi6 + psi7a + d0Right +
          delta1) := by
  classical
  have hcard :
      (Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1).card =
        (Finset.univ :
          Finset
            (Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2
              sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)).card := by
    refine Finset.card_bij'
      (i := fun freq _ => Eq29.ClearedFrequency.toForcedProduct freq)
      (j := fun freq _ =>
        Eq29.ClearedFrequency.ofForcedProduct
          (V := V) (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
          (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
          (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) freq)
      ?_ ?_ ?_ ?_
    · intro freq _
      simp
    · intro freq _
      exact Eq29.ClearedFrequency.ofForcedProduct_mem_forcedSupport freq
    · intro freq hfreq
      exact
        Eq29.ClearedFrequency.ofForcedProduct_toForcedProduct_of_mem_forcedSupport
          hfreq
    · intro freq _
      exact Eq29.ClearedFrequency.toForcedProduct_ofForcedProduct freq
  rw [hcard, Finset.card_univ,
    Eq29.ClearedFrequency.card_forcedProduct]

/-- The cleared equation-(29) indicator sum equals the sum of `coeffMap` over `forcedSupport`:
`indicatorProduct` is the `0/1` indicator of the four forced equalities. This is the first step of
the block-role reduction in Lemmas 7.2 and 7.3. -/
theorem eq29ClearedIndicatorSum_eq_sum_forcedSupport
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    eq29ClearedIndicatorSum coeffMap =
      ∑ freq ∈
        Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1,
        coeffMap freq := by
  unfold eq29ClearedIndicatorSum
    Eq29.ClearedFrequency.forcedSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro freq _
  rw [Eq29.ClearedFrequency.indicatorProduct_eq_if_forced]
  by_cases hcond :
      freq.P2 = freq.Y2 ∧ freq.Y5 = freq.P5 ∧ freq.S0 = 0 ∧ freq.X1 = 0
  · rw [ite_eq_left hcond, ite_eq_left hcond, mul_one]
  · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]

/-- The cleared equation-(29) indicator sum equals the sum of `coeffMap ∘ ofForcedProduct` over all
values of the nine free blocks `(W1, Y2, Z3, B4, Y5, T6, Q0, D0pp, N1)`. -/
theorem eq29ClearedIndicatorSum_eq_sum_forcedProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    eq29ClearedIndicatorSum coeffMap =
      ∑ freq :
        Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1,
        coeffMap (Eq29.ClearedFrequency.ofForcedProduct freq) := by
  rw [eq29ClearedIndicatorSum_eq_sum_forcedSupport coeffMap]
  refine Finset.sum_bij'
    (fun freq _ => Eq29.ClearedFrequency.toForcedProduct freq)
    (fun freq _ => Eq29.ClearedFrequency.ofForcedProduct freq)
    ?_ ?_ ?_ ?_ ?_
  · intro freq _
    simp
  · intro freq _
    exact Eq29.ClearedFrequency.ofForcedProduct_mem_forcedSupport freq
  · intro freq hfreq
    exact
      Eq29.ClearedFrequency.ofForcedProduct_toForcedProduct_of_mem_forcedSupport
        hfreq
  · intro freq _
    exact Eq29.ClearedFrequency.toForcedProduct_ofForcedProduct freq
  · intro freq hfreq
    rw [Eq29.ClearedFrequency.ofForcedProduct_toForcedProduct_of_mem_forcedSupport
      hfreq]


end Fourier.NormalForm
end Grassmann.Pseudorandom
