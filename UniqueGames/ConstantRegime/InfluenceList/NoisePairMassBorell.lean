import UniqueGames.LongCode.NoisePairMass
import UniqueGames.ConstantRegime.InfluenceList.Smoothed.ProductDomination

/-!
# UniqueGames.ConstantRegime.InfluenceList.NoisePairMassBorell

Correlated Borell averages expressed through the long-code noise pair mass.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/--
The correlated regularized Borell average is the pair-mass expectation of
`J_{jRho,δ}(F(X),G(Y))`.
-/
theorem longCodeNoisePairMass_avg_borellJRegularized_eq_correlatedAvg
    {q R : ℕ} [NeZero q]
    {kernelRho jRho δ : ℝ} (hkernel : 0 ≤ kernelRho ∧ kernelRho ≤ 1)
    (F G : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) kernelRho hkernel).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          borellJRegularized jRho δ (F xy.1) (G xy.2))
      =
    longCodeCorrelatedBorellJRegularizedAvg
      (q := q) (R := R) kernelRho jRho δ F G := by
  rw [longCodeNoisePairMass_avg_eq]
  rfl

/--
Regularized product domination in pair-mass form.
-/
theorem longCodeInner_le_noisePairMass_borellJRegularized_add_three_delta
    {q R : ℕ} [NeZero q]
    {kernelRho jRho δ : ℝ}
    (hkernel : 0 ≤ kernelRho ∧ kernelRho ≤ 1)
    (hjRho : 0 < jRho ∧ jRho < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) :
    longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) kernelRho G)
      ≤
    (longCodeNoisePairMass (q := q) (R := R) kernelRho hkernel).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          borellJRegularized jRho δ (F xy.1) (G xy.2)) +
      3 * δ := by
  rw [longCodeNoisePairMass_avg_borellJRegularized_eq_correlatedAvg
    (q := q) (R := R) hkernel F G]
  exact longCodeInner_le_correlatedBorellJRegularizedAvg_add_three_delta
    (q := q) (R := R)
    (kernelRho := kernelRho) (jRho := jRho) (δ := δ)
    hkernel.1 hkernel.2 hjRho hδ F G hF hG

end

end UniqueGames.ConstantRegime
