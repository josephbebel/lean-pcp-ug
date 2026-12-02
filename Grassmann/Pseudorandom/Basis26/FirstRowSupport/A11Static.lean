import Grassmann.Pseudorandom.Basis26.FirstRow.PureLeftCoordinates

/-!
# Static first-row support of the A₁₁ generators

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the A₁₁ generators
(`FinePartition.A11.ConcreteLift.fineA11FullCoefficient`, one for each `ω ∈ Ω₂`, lifting the
row `q_ω` of the family `A₁₁` of Lemma A.3) lie in `fourthA2Kernel`, the fourth-row coefficient
vectors left after removing the Lemma A.2 blocks `A₁ … A₇`. This file computes their image under
the A₇ coordinate change (Step 2 of §5.5) and its simultaneous `q`-side refinement (the same
change of `p_{Δ₀}` repeated on `q_{Δ₀}`): their P coordinates vanish and their Q coordinates
are tied `Omega2` coordinates (the coordinate `q_ω` of the generator indexed by `ω`), so the A₇
shear terms are zero and the remaining coordinates are static in basis (26). The "A₇
remainder" below is the block of coordinates that the A₇ change leaves unchanged, all
coordinates other than `z_{Ψ₇}` and `p_{Δ₀}`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The coordinates of the A₁₁ generator indexed by `omega` on the untouched A₇ remainder
index `S.a7CoefficientRestIndex H`. -/
noncomputable def FinePartition.SevenBlockData.a11GeneratorA7Rest
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2) :
    S.a7CoefficientRestIndex H →₀ F2 :=
  let core := FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
    (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
      (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega))
  let matched : FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2 :=
    Finsupp.mapDomain Sum.inl core
  let separated := Finsupp.domLCongr (R := F2) (M := F2)
    (S.separateA7CoefficientIndexEquiv H) matched
  (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).1

/-- The A₇ coordinate change sends the A₁₁ generator indexed by `omega` entirely into the
untouched A₇ remainder; neither the `z7` nor the P-`Delta0` shear term occurs. -/
theorem FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_a11Generator_rest
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2) :
    S.fullA7CoordinateEquiv A hnormal hUsup H
        (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega) =
      Finsupp.mapDomain Sum.inl (S.a11GeneratorA7Rest A H omega) := by
  let lift := FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H omega
  let core := FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
    (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
      (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega))
  let matched : FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2 :=
    Finsupp.mapDomain Sum.inl core
  have hmatched :
      S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
          (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega) = matched := by
    simpa [lift, core, matched,
      FinePartition.A11.ConcreteLift.fineA11FullCoefficient] using
      S.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel A hnormal hUsup H lift
  let separated := Finsupp.domLCongr (R := F2) (M := F2)
    (S.separateA7CoefficientIndexEquiv H) matched
  have hright :
      (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).2 = 0 := by
    ext pair
    rcases pair with z7 | delta0
    · simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      change Sum.inl k = Sum.inr (Sum.inr z7) at hk
      cases hk
    · have hp := FinePartition.A11.Support.fineA11Generator_matchedCore_p_eq_zero
          A H omega
          ((FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1
            H.deltaTail H.omega1 H.omega2).symm (Sum.inl delta0))
      simpa [separated, matched, core,
        FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective] using hp
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv, LinearEquiv.trans_apply,
    hmatched]
  let pairChange :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
      (S.a7CoefficientCoordinateEquiv H)
  change Basis26.isolateAndRefineRightFinsuppEquiv
      (S.separateA7CoefficientIndexEquiv H) pairChange matched =
        Finsupp.mapDomain Sum.inl
          (S.a11GeneratorA7Rest A H omega)
  rw [Basis26.isolateAndRefineRightFinsuppEquiv_apply_of_right_zero
    (hzero := hright)]
  rfl

/-- The untouched A₇ remainder of an A₁₁ generator has no P-copy non-`Delta0`
coordinates. -/
theorem FinePartition.SevenBlockData.a11GeneratorA7Rest_p_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.a11GeneratorA7Rest A H omega
        (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) = 0 := by
  have hp := FinePartition.A11.Support.fineA11Generator_matchedCore_p_eq_zero
    A H omega
      ((FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
        H.omega1 H.omega2).symm (Sum.inr j))
  simpa [FinePartition.SevenBlockData.a11GeneratorA7Rest,
    FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective] using hp

/-- The untouched A₇ remainder of an A₁₁ generator has exactly its tied
Q-`Omega2` coordinate. -/
theorem FinePartition.SevenBlockData.a11GeneratorA7Rest_q_eq_omega2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    S.a11GeneratorA7Rest A H omega
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) =
      Finsupp.single (Sum.inr omega) 1 j := by
  have hq := FinePartition.A11.Support.fineA11Generator_matchedCore_q_eq_omega2
    A H omega j
  simpa [FinePartition.SevenBlockData.a11GeneratorA7Rest,
    FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective] using hq

/-- The untouched A₇ remainder of an A₁₁ generator has no displayed `a`/`y`/`z`
coordinate. -/
theorem FinePartition.SevenBlockData.a11GeneratorA7Rest_clean_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :
    S.a11GeneratorA7Rest A H omega (Sum.inr j) = 0 := by
  simp only [FinePartition.SevenBlockData.a11GeneratorA7Rest,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, hk⟩
  change Sum.inl k = Sum.inr (Sum.inl j) at hk
  cases hk

/-- The remainder of an A₁₁ generator after separating off the `q`-side A₇ `Delta0`
coordinates (via `S.separateQDelta0Equiv H`). -/
noncomputable def FinePartition.SevenBlockData.a11GeneratorSimultaneousRest
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2) :
    S.a7SimultaneousRestIndex H →₀ F2 :=
  let separated := Finsupp.domLCongr (R := F2) (M := F2)
    (S.separateQDelta0Equiv H) (S.a11GeneratorA7Rest A H omega)
  (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).1

/-- The simultaneous A₇ refinement of an A₁₁ generator has no `q`-side `Delta0` component and
stays in the untouched simultaneous remainder. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_a11Generator
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.mapDomain Sum.inl (S.a11GeneratorA7Rest A H omega)) =
      Finsupp.mapDomain Sum.inl
        (Finsupp.mapDomain Sum.inl (S.a11GeneratorSimultaneousRest A H omega)) := by
  let separated := Finsupp.domLCongr (R := F2) (M := F2)
    (S.separateQDelta0Equiv H) (S.a11GeneratorA7Rest A H omega)
  have hright :
      (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).2 = 0 := by
    ext delta0
    have hq := S.a11GeneratorA7Rest_q_eq_omega2 A H omega
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0))))
    simpa [separated, FinePartition.SevenBlockData.separateQDelta0Equiv] using hq
  rw [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv_apply_mapDomain_left]
  rw [FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv]
  rw [Basis26.isolateAndRefineRightFinsuppEquiv_apply_of_right_zero
    (hzero := hright)]
  rfl

/-- The simultaneous A₁₁ remainder has no P-copy non-`Delta0` coordinate. -/
theorem FinePartition.SevenBlockData.a11GeneratorSimultaneousRest_p_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.a11GeneratorSimultaneousRest A H omega
        (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) = 0 := by
  simpa [FinePartition.SevenBlockData.a11GeneratorSimultaneousRest,
    FinePartition.SevenBlockData.separateQDelta0Equiv] using
    S.a11GeneratorA7Rest_p_eq_zero A H omega j

/-- The Q-copy of the simultaneous A₁₁ remainder is exactly its tied non-`Delta0` `Omega2`
coordinate. -/
theorem FinePartition.SevenBlockData.a11GeneratorSimultaneousRest_q_eq_omega2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.a11GeneratorSimultaneousRest A H omega
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) =
      Finsupp.single (Sum.inr omega) 1 j := by
  rcases j with (((delta1 | deltaTail) | omega1) | omega2)
  all_goals
    simp [FinePartition.SevenBlockData.a11GeneratorSimultaneousRest,
      FinePartition.SevenBlockData.separateQDelta0Equiv,
      FinePartition.SevenBlockData.a11GeneratorA7Rest_q_eq_omega2]
  by_cases h : omega = omega2 <;> simp [h]

/-- The simultaneous A₁₁ remainder has no displayed `a`/`y`/`z` coordinate. -/
theorem FinePartition.SevenBlockData.a11GeneratorSimultaneousRest_clean_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :
    S.a11GeneratorSimultaneousRest A H omega (Sum.inr j) = 0 := by
  simpa [FinePartition.SevenBlockData.a11GeneratorSimultaneousRest,
    FinePartition.SevenBlockData.separateQDelta0Equiv] using
    S.a11GeneratorA7Rest_clean_eq_zero A H omega j

end Grassmann.Pseudorandom
