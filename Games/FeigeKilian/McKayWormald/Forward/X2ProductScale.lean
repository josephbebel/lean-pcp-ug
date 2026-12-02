import Games.FeigeKilian.McKayWormald.Forward.X2Inclusion

/-!
# McKay--Wormald: product-scale bounds for the pairwise `X₂` intersections

In Lemma 4.4 of McKay and Wormald, "Asymptotic enumeration by degree sequence of graphs with
degrees `o(n^(1/2))`", simultaneous `X₂` events are bounded through the product of two
adjacent-cell counts. For a truncated pairing with no loops and no triple links, this file
bounds each such count by `d * d` and deduces bounds for the six pairwise intersections of the
four `X₂` events, summed over a configuration class:

```text
  sum of pairwise intersections ≤ |C| * (8 delta d^2 M + 16 delta d^4),  M = n * d.
```

These are crude product-carrier estimates; the paper's sharper average for the `X₂`
intersections uses the factorial-moment estimates of Lemmas 3.4 and 3.5.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The free points outside the forbidden set whose cell is linked to the cell of the selected
endpoint number at most `d * d`: at most `d` cells are linked to it, each with `d` points. -/
theorem mckayWormaldDSwitchingForwardAdjacentPointCarrier_card_le_degreeSquare
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0)
    (a : mckayWormaldDoubleLinkEndpoint p) :
    Fintype.card
        {x : Fin n × Fin d //
          x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            pairingCellMultiplicity p x.1 a.1.1 ≠ 0} ≤ d * d := by
  let f :
      {x : Fin n × Fin d //
        x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          pairingCellMultiplicity p x.1 a.1.1 ≠ 0} →
      {v : Fin n // pairingCellMultiplicity p v a.1.1 ≠ 0} × Fin d :=
    fun x => (⟨x.1.1, x.2.2⟩, x.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hcell : x.1.1 = y.1.1 :=
      congrArg (fun z => z.1.1) h
    have hport : x.1.2 = y.1.2 :=
      congrArg (fun z => z.2) h
    apply Subtype.ext
    exact Prod.ext hcell hport
  have hcard := Fintype.card_le_of_injective f hf
  have hclean :=
    mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq
      ht hloop htriple a.1.1
  have hcell :
      Fintype.card {v : Fin n // pairingCellMultiplicity p v a.1.1 ≠ 0} ≤ d := by
    omega
  calc
    Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 a.1.1 ≠ 0} ≤
        Fintype.card
          ({v : Fin n // pairingCellMultiplicity p v a.1.1 ≠ 0} × Fin d) := hcard
    _ = Fintype.card {v : Fin n // pairingCellMultiplicity p v a.1.1 ≠ 0} *
          Fintype.card (Fin d) := Fintype.card_prod _ _
    _ = Fintype.card {v : Fin n // pairingCellMultiplicity p v a.1.1 ≠ 0} * d := by
      simp
    _ ≤ d * d := by
      exact Nat.mul_le_mul_right d hcell

/-- The same `d * d` bound for the second free point, with the cell pair in the opposite order. -/
theorem mckayWormaldDSwitchingForwardAdjacentSecondPointCarrier_card_le_degreeSquare
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0)
    (a : mckayWormaldDoubleLinkEndpoint p) :
    Fintype.card
        {y : Fin n × Fin d //
          y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            pairingCellMultiplicity p a.1.1 y.1 ≠ 0} ≤ d * d := by
  let f :
      {y : Fin n × Fin d //
        y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          pairingCellMultiplicity p a.1.1 y.1 ≠ 0} →
      {v : Fin n // pairingCellMultiplicity p a.1.1 v ≠ 0} × Fin d :=
    fun y => (⟨y.1.1, y.2.2⟩, y.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hcell : x.1.1 = y.1.1 :=
      congrArg (fun z => z.1.1) h
    have hport : x.1.2 = y.1.2 :=
      congrArg (fun z => z.2) h
    apply Subtype.ext
    exact Prod.ext hcell hport
  have hcard := Fintype.card_le_of_injective f hf
  have hclean :=
    mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
      ht hloop htriple a.1.1
  have hcell :
      Fintype.card {v : Fin n // pairingCellMultiplicity p a.1.1 v ≠ 0} ≤ d := by
    omega
  calc
    Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p a.1.1 y.1 ≠ 0} ≤
        Fintype.card
          ({v : Fin n // pairingCellMultiplicity p a.1.1 v ≠ 0} × Fin d) := hcard
    _ = Fintype.card {v : Fin n // pairingCellMultiplicity p a.1.1 v ≠ 0} *
          Fintype.card (Fin d) := Fintype.card_prod _ _
    _ = Fintype.card {v : Fin n // pairingCellMultiplicity p a.1.1 v ≠ 0} * d := by
      simp
    _ ≤ d * d := by
      exact Nat.mul_le_mul_right d hcell

/-- The `d * d` bound for the points whose cell is linked to an arbitrary fixed cell `v`. The
bounds for the mate-side events reduce to this statement through the pairing involution. -/
theorem mckayWormaldDSwitchingForwardCellCarrier_card_le_degreeSquare
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0)
    (v : Fin n) :
    Fintype.card
        {x : Fin n × Fin d //
          pairingCellMultiplicity p x.1 v ≠ 0} ≤ d * d := by
  let f :
      {x : Fin n × Fin d //
        pairingCellMultiplicity p x.1 v ≠ 0} →
      {w : Fin n // pairingCellMultiplicity p w v ≠ 0} × Fin d :=
    fun x => (⟨x.1.1, x.2⟩, x.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hcell : x.1.1 = y.1.1 :=
      congrArg (fun z => z.1.1) h
    have hport : x.1.2 = y.1.2 :=
      congrArg (fun z => z.2) h
    apply Subtype.ext
    exact Prod.ext hcell hport
  have hcard := Fintype.card_le_of_injective f hf
  have hclean :=
    mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq
      ht hloop htriple v
  have hcell :
      Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} ≤ d := by
    omega
  calc
    Fintype.card
          {x : Fin n × Fin d //
            pairingCellMultiplicity p x.1 v ≠ 0} ≤
        Fintype.card
          ({w : Fin n // pairingCellMultiplicity p w v ≠ 0} × Fin d) := hcard
    _ = Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} *
          Fintype.card (Fin d) := Fintype.card_prod _ _
    _ = Fintype.card {w : Fin n // pairingCellMultiplicity p w v ≠ 0} * d := by
      simp
    _ ≤ d * d := by
      exact Nat.mul_le_mul_right d hcell

/-- The `d * d` bound for the points whose cell is linked to a fixed cell `v`, with the cell pair
in the opposite order. -/
theorem mckayWormaldDSwitchingForwardCellCarrierRight_card_le_degreeSquare
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0)
    (v : Fin n) :
    Fintype.card
        {x : Fin n × Fin d //
          pairingCellMultiplicity p v x.1 ≠ 0} ≤ d * d := by
  let f :
      {x : Fin n × Fin d //
        pairingCellMultiplicity p v x.1 ≠ 0} →
      {w : Fin n // pairingCellMultiplicity p v w ≠ 0} × Fin d :=
    fun x => (⟨x.1.1, x.2⟩, x.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hcell : x.1.1 = y.1.1 :=
      congrArg (fun z => z.1.1) h
    have hport : x.1.2 = y.1.2 :=
      congrArg (fun z => z.2) h
    apply Subtype.ext
    exact Prod.ext hcell hport
  have hcard := Fintype.card_le_of_injective f hf
  have hclean :=
    mckayWormald_cleanAdjacentCell_card_add_doubleLinkCellDegree_eq_right
      ht hloop htriple v
  have hcell :
      Fintype.card {w : Fin n // pairingCellMultiplicity p v w ≠ 0} ≤ d := by
    omega
  calc
    Fintype.card
          {x : Fin n × Fin d //
            pairingCellMultiplicity p v x.1 ≠ 0} ≤
        Fintype.card
          ({w : Fin n // pairingCellMultiplicity p v w ≠ 0} × Fin d) := hcard
    _ = Fintype.card {w : Fin n // pairingCellMultiplicity p v w ≠ 0} *
          Fintype.card (Fin d) := Fintype.card_prod _ _
    _ = Fintype.card {w : Fin n // pairingCellMultiplicity p v w ≠ 0} * d := by
      simp
    _ ≤ d * d := by
      exact Nat.mul_le_mul_right d hcell

/-- The `d * d` bound for the first free point in the `p5p6` event, whose condition is on the mate
of the free point. The proof drops the forbidden-point condition and moves the free point
through the pairing involution. -/
theorem mckayWormaldDSwitchingForwardAdjacentMateFirstPointCarrier_card_le_degreeSquare
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0)
    (a : mckayWormaldDoubleLinkEndpoint p) :
    Fintype.card
        {x : Fin n × Fin d //
          x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} ≤ d * d := by
  let f :
      {x : Fin n × Fin d //
        x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} →
      {y : Fin n × Fin d //
        pairingCellMultiplicity p y.1 (p.1 a.1).1 ≠ 0} :=
    fun x => ⟨p.1 x.1, x.2.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply mckayWormaldPairing_injective p
    exact congrArg (fun z => z.1) h
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} ≤
        Fintype.card
          {y : Fin n × Fin d //
            pairingCellMultiplicity p y.1 (p.1 a.1).1 ≠ 0} := hcard
    _ ≤ d * d :=
      mckayWormaldDSwitchingForwardCellCarrier_card_le_degreeSquare
        ht hloop htriple (p.1 a.1).1

/-- The `d * d` bound for the second free point in the `p6p8` event, whose condition is on the
mate of the free point. -/
theorem mckayWormaldDSwitchingForwardAdjacentMateSecondPointCarrier_card_le_degreeSquare
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0)
    (a : mckayWormaldDoubleLinkEndpoint p) :
    Fintype.card
        {x : Fin n × Fin d //
          x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            pairingCellMultiplicity p (p.1 a.1).1 (p.1 x).1 ≠ 0} ≤ d * d := by
  let f :
      {x : Fin n × Fin d //
        x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
          pairingCellMultiplicity p (p.1 a.1).1 (p.1 x).1 ≠ 0} →
      {y : Fin n × Fin d //
        pairingCellMultiplicity p (p.1 a.1).1 y.1 ≠ 0} :=
    fun x => ⟨p.1 x.1, x.2.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply mckayWormaldPairing_injective p
    exact congrArg (fun z => z.1) h
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p (p.1 a.1).1 (p.1 x).1 ≠ 0} ≤
        Fintype.card
          {y : Fin n × Fin d //
            pairingCellMultiplicity p (p.1 a.1).1 y.1 ≠ 0} := hcard
    _ ≤ d * d :=
      mckayWormaldDSwitchingForwardCellCarrierRight_card_le_degreeSquare
        ht hloop htriple (p.1 a.1).1

/-- Over a loop-free class with no triple links, the `p1p2 ∩ p2p4` intersection is at most
`|C| * (4 * delta) * d^4`: for each selected double-link endpoint, each free point has at most
`d * d` choices. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_p2p4_classAggregate_le_productScale
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p2p4 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        ((4 * i.2.1.1) * ((d * d) * (d * d))) := by
  have hterm :
      ∀ p : mckayWormaldConfigurationClass i,
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
                mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
          ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
            (d * d) * (d * d) := by
    intro p
    have hle :=
      mckayWormaldDSwitchingForwardRawX2_p1p2_p2p4_card_le_productCarrier
        p.1.1
    have hpLoop :
        mckayWormaldLoopPairCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_loopCount_eq i p, hloop]
    have hpTriple :
        mckayWormaldTripleLinkCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, htriple]
    calc
      Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
                mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
          ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
            Fintype.card
              {x : Fin n × Fin d //
                x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p.1.1 x.1 a.1.1 ≠ 0} *
            Fintype.card
              {y : Fin n × Fin d //
                y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p.1.1 a.1.1 y.1 ≠ 0} := hle
      _ ≤ ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          (d * d) * (d * d) := by
        apply Finset.sum_le_sum
        intro a ha
        exact Nat.mul_le_mul
          (mckayWormaldDSwitchingForwardAdjacentPointCarrier_card_le_degreeSquare
            p.1.2 hpLoop hpTriple a)
          (mckayWormaldDSwitchingForwardAdjacentSecondPointCarrier_card_le_degreeSquare
            p.1.2 hpLoop hpTriple a)
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p2p4 z}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
            (d * d) * (d * d) := by
      exact Finset.sum_le_sum (fun p hp => hterm p)
    _ = ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            ((d * d) * (d * d)) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp
    _ = ∑ p : mckayWormaldConfigurationClass i,
          (4 * i.2.1.1) * ((d * d) * (d * d)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [mckayWormaldDoubleLinkEndpoint_card,
        mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
          ((4 * i.2.1.1) * ((d * d) * (d * d))) := by
      simp

/-- For a single pairing, the `p1p2 ∩ p2p4` intersection is at most `E * d^4`, where `E` is the
number of double-link endpoints. The intersections `p1p2 ∩ p6p8`, `p2p4 ∩ p5p6` and
`p5p6 ∩ p6p8` have the same bound below. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_p2p4_card_le_productScale
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((d * d) * (d * d)) := by
  have hle :=
    mckayWormaldDSwitchingForwardRawX2_p1p2_p2p4_card_le_productCarrier p
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p2p4 z} ≤
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p x.1 a.1.1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0} := hle
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
        (d * d) * (d * d) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Nat.mul_le_mul
        (mckayWormaldDSwitchingForwardAdjacentPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
        (mckayWormaldDSwitchingForwardAdjacentSecondPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          ((d * d) * (d * d)) := by
      simp

theorem mckayWormaldDSwitchingForwardRawX2_p1p2_p6p8_card_le_productScale
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((d * d) * (d * d)) := by
  have hle :=
    mckayWormaldDSwitchingForwardRawX2_p1p2_p6p8_card_le_productCarrier p
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p x.1 a.1.1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0} := hle
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
        (d * d) * (d * d) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Nat.mul_le_mul
        (mckayWormaldDSwitchingForwardAdjacentPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
        (mckayWormaldDSwitchingForwardAdjacentMateSecondPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          ((d * d) * (d * d)) := by
      simp

theorem mckayWormaldDSwitchingForwardRawX2_p2p4_p5p6_card_le_productScale
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((d * d) * (d * d)) := by
  have hle :=
    mckayWormaldDSwitchingForwardRawX2_p2p4_p5p6_card_le_productCarrier p
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
              mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≤
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0} := hle
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
        (d * d) * (d * d) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Nat.mul_le_mul
        (mckayWormaldDSwitchingForwardAdjacentMateFirstPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
        (mckayWormaldDSwitchingForwardAdjacentSecondPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          ((d * d) * (d * d)) := by
      simp

theorem mckayWormaldDSwitchingForwardRawX2_p5p6_p6p8_card_le_productScale
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p5p6 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((d * d) * (d * d)) := by
  have hle :=
    mckayWormaldDSwitchingForwardRawX2_p5p6_p6p8_card_le_productCarrier p
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p5p6 z ∧
              mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p (p.1 x).1 (p.1 a.1).1 ≠ 0} *
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p (p.1 a.1).1 (p.1 y).1 ≠ 0} := hle
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
        (d * d) * (d * d) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Nat.mul_le_mul
        (mckayWormaldDSwitchingForwardAdjacentMateFirstPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
        (mckayWormaldDSwitchingForwardAdjacentMateSecondPointCarrier_card_le_degreeSquare
          ht hloop htriple a)
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          ((d * d) * (d * d)) := by
      simp

/-- The intersection `p1p2 ∩ p5p6`, where both events depend on the first free point, is at most
`E * d^2 * (n * d)`: `d * d` choices of the first point and at most `n * d` of the second. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_p5p6_card_le_sharedScale
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
            mckayWormaldDSwitchingForwardRawX2_p5p6 z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (d * d) * (n * d) := by
  have heq :=
    mckayWormaldDSwitchingForwardRawX2_p1p2_p5p6_card_eq_firstPointCarrier
      p
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p1p2 z ∧
              mckayWormaldDSwitchingForwardRawX2_p5p6 z} =
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p x.1 a.1.1 ≠ 0 ∧
                pairingCellMultiplicity p (p.1 x).1
                  (p.1 a.1).1 ≠ 0} *
          (n * d - 4 - 1) := heq
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
        (d * d) * (n * d) := by
      apply Finset.sum_le_sum
      intro a ha
      have hcarrier :
          Fintype.card
              {x : Fin n × Fin d //
                x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p x.1 a.1.1 ≠ 0 ∧
                  pairingCellMultiplicity p (p.1 x).1
                    (p.1 a.1).1 ≠ 0} ≤ d * d := by
        exact (Fintype.card_subtype_mono _ _ (by
          intro x hx
          exact ⟨hx.1, hx.2.1⟩)).trans
          (mckayWormaldDSwitchingForwardAdjacentPointCarrier_card_le_degreeSquare
            ht hloop htriple a)
      exact Nat.mul_le_mul hcarrier (by omega)
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (d * d) * (n * d) := by
      simp
      ring

/-- The intersection `p2p4 ∩ p6p8`, where both events depend on the second free point, is at most
`E * d^2 * (n * d)`. -/
theorem mckayWormaldDSwitchingForwardRawX2_p2p4_p6p8_card_le_sharedScale
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htriple : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
            mckayWormaldDSwitchingForwardRawX2_p6p8 z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (d * d) * (n * d) := by
  have heq :=
    mckayWormaldDSwitchingForwardRawX2_p2p4_p6p8_card_eq_secondPointCarrier
      p
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2_p2p4 z ∧
              mckayWormaldDSwitchingForwardRawX2_p6p8 z} =
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {y : Fin n × Fin d //
              y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                pairingCellMultiplicity p a.1.1 y.1 ≠ 0 ∧
                pairingCellMultiplicity p (p.1 a.1).1
                  (p.1 y).1 ≠ 0} *
          (n * d - 4 - 1) := heq
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
        (d * d) * (n * d) := by
      apply Finset.sum_le_sum
      intro a ha
      have hcarrier :
          Fintype.card
              {y : Fin n × Fin d //
                y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p a.1.1 y.1 ≠ 0 ∧
                  pairingCellMultiplicity p (p.1 a.1).1
                    (p.1 y).1 ≠ 0} ≤ d * d := by
        exact (Fintype.card_subtype_mono _ _ (by
          intro y hy
          exact ⟨hy.1, hy.2.1⟩)).trans
          (mckayWormaldDSwitchingForwardAdjacentSecondPointCarrier_card_le_degreeSquare
            ht hloop htriple a)
      exact Nat.mul_le_mul hcarrier (by omega)
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (d * d) * (n * d) := by
      simp
      ring
/-- The six pairwise intersections of the four `X₂` events, summed over a loop-free class with no
triple links, are at most `|C| * (8 delta d^2 M + 16 delta d^4)` with `M = n * d`. Four of the
intersections involve two different free points and contribute `4 delta d^4` each; the other two
share a free point and contribute `4 delta d^2 M` each. -/
theorem mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate_le_productScale
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate i ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (8 * i.2.1.1 * (d * d) * (n * d) +
          16 * i.2.1.1 * ((d * d) * (d * d))) := by
  unfold mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate
  calc
    _ ≤ ∑ p : mckayWormaldConfigurationClass i, (
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            ((d * d) * (d * d)) +
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            (d * d) * (n * d) +
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            ((d * d) * (d * d)) +
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            ((d * d) * (d * d)) +
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            (d * d) * (n * d) +
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            ((d * d) * (d * d))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hloop' :
          mckayWormaldLoopPairCount p.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_loopCount_eq i p, hloop]
      have htriple' :
          mckayWormaldTripleLinkCount p.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, htriple]
      have h1 :=
        mckayWormaldDSwitchingForwardRawX2_p1p2_p2p4_card_le_productScale
          p.1.2 hloop' htriple'
      have h2 :=
        mckayWormaldDSwitchingForwardRawX2_p1p2_p5p6_card_le_sharedScale
          p.1.2 hloop' htriple'
      have h3 :=
        mckayWormaldDSwitchingForwardRawX2_p1p2_p6p8_card_le_productScale
          p.1.2 hloop' htriple'
      have h4 :=
        mckayWormaldDSwitchingForwardRawX2_p2p4_p5p6_card_le_productScale
          p.1.2 hloop' htriple'
      have h5 :=
        mckayWormaldDSwitchingForwardRawX2_p2p4_p6p8_card_le_sharedScale
          p.1.2 hloop' htriple'
      have h6 :=
        mckayWormaldDSwitchingForwardRawX2_p5p6_p6p8_card_le_productScale
          p.1.2 hloop' htriple'
      omega
    _ = ∑ p : mckayWormaldConfigurationClass i, (
        (4 * i.2.1.1) * ((d * d) * (d * d)) +
          (4 * i.2.1.1) * (d * d) * (n * d) +
          (4 * i.2.1.1) * ((d * d) * (d * d)) +
          (4 * i.2.1.1) * ((d * d) * (d * d)) +
          (4 * i.2.1.1) * (d * d) * (n * d) +
          (4 * i.2.1.1) * ((d * d) * (d * d))) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [mckayWormaldDoubleLinkEndpoint_card,
        mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (8 * i.2.1.1 * (d * d) * (n * d) +
          16 * i.2.1.1 * ((d * d) * (d * d))) := by
      classical
      by_cases h : Fintype.card (mckayWormaldConfigurationClass i) = 0
      · simp [h]
      · simp [h]
        ring

end
end
end Games.FeigeKilian
