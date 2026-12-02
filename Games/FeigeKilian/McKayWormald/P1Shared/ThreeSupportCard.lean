import Games.FeigeKilian.McKayWormald.P1Shared.ThreeSupport

/-!
# McKay--Wormald: injection into the shared three-support carrier

Each shared `P₁` intersection is described by a selected double-link endpoint and a selected
single-link endpoint.  Using `P1Shared.ThreeSupport`, this file injects the selected pair carrier
of each shared intersection into the set of pairs whose three-edge carrier contains the fibre's
residual graph `S`, and sums the resulting cardinality bound over a fixed `(D, S)` fibre.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The selected pairs `(a, b)` whose three-edge carrier
`mckayWormaldDSwitchingForwardP1_sharedThreeSupportCarrier p a b` contains the fibre's residual
graph `S` (target of the injection for `p₁p₂ ∩ p₅p₆`). -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2_p5p6SharedThreeSupportWitnessCarrier
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
  {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
      mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
    ∃ x : mckayWormaldDSwitchingForwardP1_sharedThreeSupportCarrier p ab.1 ab.2,
      x.1.1 = S}

noncomputable instance mckayWormaldDSwitchingForwardP1_p1p2_p5p6SharedThreeSupportWitnessCarrierFintype
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype (mckayWormaldDSwitchingForwardP1_p1p2_p5p6SharedThreeSupportWitnessCarrier p) := by
  classical
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p5p6SharedThreeSupportWitnessCarrier
  infer_instance

/-- The selected pairs `(a, b)` whose three-edge carrier contains the fibre's residual graph `S`
(target of the injection for `p₂p₄ ∩ p₆p₈`; the same set as for `p₁p₂ ∩ p₅p₆`). -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p6p8SharedThreeSupportWitnessCarrier
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
  {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
      mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
    ∃ x : mckayWormaldDSwitchingForwardP1_sharedThreeSupportCarrier p ab.1 ab.2,
      x.1.1 = S}

noncomputable instance mckayWormaldDSwitchingForwardP1_p2p4_p6p8SharedThreeSupportWitnessCarrierFintype
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype (mckayWormaldDSwitchingForwardP1_p2p4_p6p8SharedThreeSupportWitnessCarrier p) := by
  classical
  unfold mckayWormaldDSwitchingForwardP1_p2p4_p6p8SharedThreeSupportWitnessCarrier
  infer_instance

set_option linter.constructorNameAsVariable false in
/-- In a class with no loops and no triple links, the `p₁p₂ ∩ p₅p₆` selected pairs inject into
the three-support witness carrier. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier_card_le_sharedThreeSupportWitness_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p) ≤
      Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6SharedThreeSupportWitnessCarrier p) := by
  let f :
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p →
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6SharedThreeSupportWitnessCarrier p :=
    fun z =>
      ⟨z.1,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6_mem_sharedThreeSupportCarrier
          i D S hiell hit p z.1.1 z.1.2 z.2⟩
  apply Fintype.card_le_of_injective f
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z => z.1) hxy

set_option linter.constructorNameAsVariable false in
/-- In a class with no loops and no triple links, the `p₂p₄ ∩ p₆p₈` selected pairs inject into
the three-support witness carrier. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier_card_le_sharedThreeSupportWitness_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p) ≤
      Fintype.card
        (mckayWormaldDSwitchingForwardP1_p2p4_p6p8SharedThreeSupportWitnessCarrier p) := by
  let f :
      mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p →
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8SharedThreeSupportWitnessCarrier p :=
    fun z =>
      ⟨z.1,
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_mem_sharedThreeSupportCarrier
          i D S hiell hit p z.1.1 z.1.2 z.2⟩
  apply Fintype.card_le_of_injective f
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z => z.1) hxy

/-- The sum over the fibre `(i, D, S)` of (size of the `p₁p₂ ∩ p₅p₆` three-support witness
carrier) × (number of single-link endpoints). -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedThreeSupportWitnessAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6SharedThreeSupportWitnessCarrier p) *
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)

/-- The sum over the fibre `(i, D, S)` of (size of the `p₂p₄ ∩ p₆p₈` three-support witness
carrier) × (number of single-link endpoints). -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedThreeSupportWitnessAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p2p4_p6p8SharedThreeSupportWitnessCarrier p) *
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)

set_option linter.constructorNameAsVariable false in
/-- The fixed-`(D,S)` pair-carrier aggregate of `p₁p₂ ∩ p₅p₆` is at most its three-support
witness aggregate. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate_le_sharedThreeSupportWitnessAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
        i D S ≤
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedThreeSupportWitnessAggregate
        i D S := by
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedThreeSupportWitnessAggregate
  apply Finset.sum_le_sum
  intro p hp
  exact Nat.mul_le_mul_right _
    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier_card_le_sharedThreeSupportWitness_card
      i D S hiell hit p)

set_option linter.constructorNameAsVariable false in
/-- The fixed-`(D,S)` pair-carrier aggregate of `p₂p₄ ∩ p₆p₈` is at most its three-support
witness aggregate. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate_le_sharedThreeSupportWitnessAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
        i D S ≤
      mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedThreeSupportWitnessAggregate
        i D S := by
  unfold mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
    mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedThreeSupportWitnessAggregate
  apply Finset.sum_le_sum
  intro p hp
  exact Nat.mul_le_mul_right _
    (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier_card_le_sharedThreeSupportWitness_card
      i D S hiell hit p)

end
end
end Games.FeigeKilian
