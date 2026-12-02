import Games.FeigeKilian.McKayWormald.P1.ActualUnion

/-!
# McKay--Wormald: carrier factorization for the shared `P₁` intersections

In the `P₁` inclusion--exclusion of Lemma 4.4 of McKay--Wormald, the two shared intersections
`p₁p₂ ∩ p₅p₆` and `p₂p₄ ∩ p₆p₈` constrain the selected double-link endpoint and only one of the
two selected single-link endpoints.  This file splits each intersection carrier of initial choices
as (selected pair carrier) × (the other single-link endpoint), and sums the resulting identity over
a fixed `(D, S)` fibre.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The pairs (double-link endpoint, single-link endpoint) of the pairing that satisfy both
`p₁p₂` and `p₅p₆`: the selected pair carrier of the intersection `p₁p₂ ∩ p₅p₆`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
  {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
      mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
    mckayWormaldDSwitchingForwardP1_p1p2Carrier p.1.1.1.1 ab ∧
      mckayWormaldDSwitchingForwardP1_p5p6Carrier p.1.1.1.1 ab}

/-- The initial choices of the forward d-switching that satisfy both `p₁p₂` and `p₅p₆`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
  {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
    mckayWormaldDSwitchingForwardP1_p1p2 p.1.1.1.1 z ∧
      mckayWormaldDSwitchingForwardP1_p5p6 p.1.1.1.1 z}

/-- The pairs (double-link endpoint, single-link endpoint) of the pairing that satisfy both
`p₂p₄` and `p₆p₈`: the selected pair carrier of the intersection `p₂p₄ ∩ p₆p₈`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
  {ab : mckayWormaldDoubleLinkEndpoint p.1.1.1.1 ×
      mckayWormaldSingleLinkEndpoint p.1.1.1.1 //
    mckayWormaldDSwitchingForwardP1_p2p4Carrier p.1.1.1.1 ab ∧
      mckayWormaldDSwitchingForwardP1_p6p8Carrier p.1.1.1.1 ab}

/-- The initial choices of the forward d-switching that satisfy both `p₂p₄` and `p₆p₈`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
  {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1.1.1 //
    mckayWormaldDSwitchingForwardP1_p2p4 p.1.1.1.1 z ∧
      mckayWormaldDSwitchingForwardP1_p6p8 p.1.1.1.1 z}

noncomputable instance mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrierFintype
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p) := by
  classical
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier
  infer_instance

noncomputable instance mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrierFintype
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p) := by
  classical
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier
  infer_instance

noncomputable instance mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrierFintype
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p) := by
  classical
  unfold mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier
  infer_instance

noncomputable instance mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrierFintype
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p) := by
  classical
  unfold mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier
  infer_instance

/-- The `p₁p₂ ∩ p₅p₆` initial choices are the selected pairs times a free choice of the second
single-link endpoint. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_card_eq_sharedPairCarrier_mul
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p) =
      Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p) *
        Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
  classical
  let e :
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p ≃
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p ×
          mckayWormaldSingleLinkEndpoint p.1.1.1.1) :=
    { toFun := fun z => (⟨(z.1.1, z.1.2.1), z.2⟩, z.1.2.2)
      invFun := fun z => ⟨(z.1.1.1, (z.1.1.2, z.2)), z.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]

/-- The `p₂p₄ ∩ p₆p₈` initial choices are the selected pairs times a free choice of the first
single-link endpoint. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8_card_eq_sharedPairCarrier_mul
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p) =
      Fintype.card (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p) *
        Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
  classical
  let e :
      mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p ≃
        (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p ×
          mckayWormaldSingleLinkEndpoint p.1.1.1.1) :=
    { toFun := fun z => (⟨(z.1.1, z.1.2.2), z.2⟩, z.1.2.1)
      invFun := fun z => ⟨(z.1.1.1, (z.2, z.1.1.2)), z.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]

/-- The number of `p₁p₂ ∩ p₅p₆` initial choices, summed over the pairings of the fibre
`(i, D, S)`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedIntersectionAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    Fintype.card
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6IntersectionCarrier p)

/-- The sum over the fibre `(i, D, S)` of (number of `p₁p₂ ∩ p₅p₆` selected pairs) × (number of
single-link endpoints). -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    Fintype.card
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p) *
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)

/-- The number of `p₂p₄ ∩ p₆p₈` initial choices, summed over the pairings of the fibre
`(i, D, S)`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedIntersectionAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    Fintype.card
      (mckayWormaldDSwitchingForwardP1_p2p4_p6p8IntersectionCarrier p)

/-- The sum over the fibre `(i, D, S)` of (number of `p₂p₄ ∩ p₆p₈` selected pairs) × (number of
single-link endpoints). -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    Fintype.card
      (mckayWormaldDSwitchingForwardP1_p2p4_p6p8PairCarrier p) *
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)

set_option linter.constructorNameAsVariable false in
/-- On each fibre `(i, D, S)`, the `p₁p₂ ∩ p₅p₆` intersection aggregate equals its pair-carrier
aggregate. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiber_eq_sharedPairCarrierSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedIntersectionAggregate i D S =
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate i D S := by
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedIntersectionAggregate
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
  apply Finset.sum_congr rfl
  intro p hp
  exact mckayWormaldDSwitchingForwardP1_p1p2_p5p6_card_eq_sharedPairCarrier_mul i D S p

set_option linter.constructorNameAsVariable false in
/-- On each fibre `(i, D, S)`, the `p₂p₄ ∩ p₆p₈` intersection aggregate equals its pair-carrier
aggregate. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiber_eq_sharedPairCarrierSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedIntersectionAggregate i D S =
      mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate i D S := by
  unfold mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedIntersectionAggregate
    mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
  apply Finset.sum_congr rfl
  intro p hp
  exact mckayWormaldDSwitchingForwardP1_p2p4_p6p8_card_eq_sharedPairCarrier_mul i D S p

end
end
end Games.FeigeKilian
