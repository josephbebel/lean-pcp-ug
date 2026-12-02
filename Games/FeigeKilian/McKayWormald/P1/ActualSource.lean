import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage

/-!
# McKay--Wormald: the four `P₁` source events of the d-switching

In the proof of Lemma 4.4 of McKay--Wormald (asymptotic enumeration of graphs with degrees
`o(n^(1/2))`), the forward d-switching starts from an initial choice consisting of one
double-link endpoint `a` and two single-link endpoints `b₁`, `b₂`. The `P₁` term counts four
source events, each saying that the cells of one pair of these points, or of their partners, are
already joined by exactly one pair of the pairing. Each event depends on `a` and on only one of
`b₁`, `b₂`. This file records the resulting exact count of each event as a pair count times the
number of single-link endpoints, before any relaxation to free points or any class averaging.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The `p1p2` event on a pair `(a, b)` of a double-link endpoint and a single-link endpoint:
the cell of `b` and the cell of `a` are joined by exactly one pair of `p`. -/
def mckayWormaldDSwitchingForwardP1_p1p2Carrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (ab : mckayWormaldDoubleLinkEndpoint p ×
      mckayWormaldSingleLinkEndpoint p) : Prop :=
  pairingCellMultiplicity p ab.2.1.1 ab.1.1.1 = 1

/-- The `p1p2` source event on an initial choice `(a, b₁, b₂)`: the `p1p2` event on
`(a, b₁)`. -/
def mckayWormaldDSwitchingForwardP1_p1p2
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingForwardInitialChoice p) : Prop :=
  mckayWormaldDSwitchingForwardP1_p1p2Carrier p (z.1, z.2.1)

/-- The `p2p4` event on a pair `(a, b)` of a double-link endpoint and a single-link endpoint:
the cell of `a` and the cell of `b` are joined by exactly one pair of `p`. -/
def mckayWormaldDSwitchingForwardP1_p2p4Carrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (ab : mckayWormaldDoubleLinkEndpoint p ×
      mckayWormaldSingleLinkEndpoint p) : Prop :=
  pairingCellMultiplicity p ab.1.1.1 ab.2.1.1 = 1

/-- The `p2p4` source event on an initial choice `(a, b₁, b₂)`: the `p2p4` event on
`(a, b₂)`. -/
def mckayWormaldDSwitchingForwardP1_p2p4
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingForwardInitialChoice p) : Prop :=
  mckayWormaldDSwitchingForwardP1_p2p4Carrier p (z.1, z.2.2)

/-- The `p5p6` event on a pair `(a, b)` of a double-link endpoint and a single-link endpoint:
the cells of the partners `p a` and `p b` are joined by exactly one pair of `p`. -/
def mckayWormaldDSwitchingForwardP1_p5p6Carrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (ab : mckayWormaldDoubleLinkEndpoint p ×
      mckayWormaldSingleLinkEndpoint p) : Prop :=
  pairingCellMultiplicity p (p.1 ab.2.1).1 (p.1 ab.1.1).1 = 1

/-- The `p5p6` source event on an initial choice `(a, b₁, b₂)`: the `p5p6` event on
`(a, b₁)`. -/
def mckayWormaldDSwitchingForwardP1_p5p6
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingForwardInitialChoice p) : Prop :=
  mckayWormaldDSwitchingForwardP1_p5p6Carrier p (z.1, z.2.1)

/-- The `p6p8` event on a pair `(a, b)` of a double-link endpoint and a single-link endpoint:
the cells of the partners `p a` and `p b` are joined by exactly one pair of `p` (stated with the
cells in the order `p a`, `p b`). -/
def mckayWormaldDSwitchingForwardP1_p6p8Carrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (ab : mckayWormaldDoubleLinkEndpoint p ×
      mckayWormaldSingleLinkEndpoint p) : Prop :=
  pairingCellMultiplicity p (p.1 ab.1.1).1 (p.1 ab.2.1).1 = 1

/-- The `p6p8` source event on an initial choice `(a, b₁, b₂)`: the `p6p8` event on
`(a, b₂)`. -/
def mckayWormaldDSwitchingForwardP1_p6p8
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingForwardInitialChoice p) : Prop :=
  mckayWormaldDSwitchingForwardP1_p6p8Carrier p (z.1, z.2.2)

/-- An event on initial choices `(a, b₁, b₂)` that depends only on `(a, b₁)` is counted by the
number of pairs `(a, b)` satisfying it times the number of single-link endpoints. -/
theorem mckayWormaldDSwitchingForwardP1_card_eq_leftPairCarrier_mul
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (B : mckayWormaldDoubleLinkEndpoint p ×
      mckayWormaldSingleLinkEndpoint p → Prop) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          B (z.1, z.2.1)} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p // B ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let e :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
          B (z.1, z.2.1)} ≃
        ({ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p // B ab} ×
          mckayWormaldSingleLinkEndpoint p) :=
    { toFun := fun z =>
        (⟨(z.1.1, z.1.2.1), z.2⟩, z.1.2.2)
      invFun := fun z =>
        ⟨(z.1.1.1, (z.1.1.2, z.2)), z.1.2⟩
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

/-- An event on initial choices `(a, b₁, b₂)` that depends only on `(a, b₂)` is counted by the
number of pairs `(a, b)` satisfying it times the number of single-link endpoints. -/
theorem mckayWormaldDSwitchingForwardP1_card_eq_rightPairCarrier_mul
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (B : mckayWormaldDoubleLinkEndpoint p ×
      mckayWormaldSingleLinkEndpoint p → Prop) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          B (z.1, z.2.2)} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p // B ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let e :
      {z : mckayWormaldDSwitchingForwardInitialChoice p //
          B (z.1, z.2.2)} ≃
        ({ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p // B ab} ×
          mckayWormaldSingleLinkEndpoint p) :=
    { toFun := fun z =>
        (⟨(z.1.1, z.1.2.2), z.2⟩, z.1.2.1)
      invFun := fun z =>
        ⟨(z.1.1.1, (z.2, z.1.1.2)), z.1.2⟩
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

/-- Exact count of the `p1p2` source event: pairs `(a, b)` with the `p1p2` event, times the
number of single-link endpoints. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_card_eq_pairCarrier_mul
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p1p2 p z} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  classical
  change
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier p (z.1, z.2.1)} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p1p2Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p)
  exact mckayWormaldDSwitchingForwardP1_card_eq_leftPairCarrier_mul p
    (mckayWormaldDSwitchingForwardP1_p1p2Carrier p)

/-- Exact count of the `p2p4` source event: pairs `(a, b)` with the `p2p4` event, times the
number of single-link endpoints. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_card_eq_pairCarrier_mul
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p2p4 p z} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p2p4Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  classical
  change
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p2p4Carrier p (z.1, z.2.2)} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p2p4Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p)
  exact mckayWormaldDSwitchingForwardP1_card_eq_rightPairCarrier_mul p
    (mckayWormaldDSwitchingForwardP1_p2p4Carrier p)

/-- Exact count of the `p5p6` source event: pairs `(a, b)` with the `p5p6` event, times the
number of single-link endpoints. -/
theorem mckayWormaldDSwitchingForwardP1_p5p6_card_eq_pairCarrier_mul
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p5p6 p z} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p5p6Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  classical
  change
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p5p6Carrier p (z.1, z.2.1)} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p5p6Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p)
  exact mckayWormaldDSwitchingForwardP1_card_eq_leftPairCarrier_mul p
    (mckayWormaldDSwitchingForwardP1_p5p6Carrier p)

/-- Exact count of the `p6p8` source event: pairs `(a, b)` with the `p6p8` event, times the
number of single-link endpoints. -/
theorem mckayWormaldDSwitchingForwardP1_p6p8_card_eq_pairCarrier_mul
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p6p8 p z} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p6p8Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  classical
  change
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p6p8Carrier p (z.1, z.2.2)} =
      Fintype.card
        {ab : mckayWormaldDoubleLinkEndpoint p ×
            mckayWormaldSingleLinkEndpoint p //
          mckayWormaldDSwitchingForwardP1_p6p8Carrier p ab} *
        Fintype.card (mckayWormaldSingleLinkEndpoint p)
  exact mckayWormaldDSwitchingForwardP1_card_eq_rightPairCarrier_mul p
    (mckayWormaldDSwitchingForwardP1_p6p8Carrier p)

end
end
end Games.FeigeKilian
