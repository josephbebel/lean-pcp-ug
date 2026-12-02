import Grassmann.Pseudorandom.Lemma72.Kernel.GuardedPairCharacter

/-!
# Four live guards as character averages

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for the first term `Term₁` of equation (30). The
*live* coordinates are the §7 variables `K₁, …, K₄` on which the restrictions are
Fourier-expanded; the *static* ones are the remaining basis-(26) coordinates, held fixed. In the
form-(18) source expansion, four indicators ("guards") require the live frequencies of the
first-row (`M₁`) and third-row (`M₃`) pairs to equal their targets. For orthogonal `B` these
indicators, multiplied by an average of two static character pairs, combine into one average of
full characters over independent live assignments (two applications of
`liveGuards_mul_staticPairCharacter`), before the common-prefix average is reindexed.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- For orthogonal `B`, the four indicators `[firstLive₁ = firstTarget]`,
`[firstLive₂ = firstTarget]`, `[thirdLive₁ = thirdTarget]`, `[thirdLive₂ = thirdTarget]` times the
average over `pair` of the two static character pairs equals the average over `pair` of the
product of two terms, one for the first and one for the third row: the average over two
independent live assignments `a₁, a₂` of the full characters at `(static, a₁)`, `(static, a₂)`
times `χ_target(a₁ + a₂)`. -/
theorem fourLiveGuards_mul_pairCharacterAverage
    {Static Live : Type u} {Pair : Type w} {V : Type v}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [Fintype Pair]
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstStatic₁ firstStatic₂ thirdStatic₁ thirdStatic₂ : Static → V)
    (firstLive₁ firstLive₂ thirdLive₁ thirdLive₂ : Live → V)
    (firstTarget thirdTarget : Live → V)
    (firstAssignment thirdAssignment : Pair → Static → V) :
    (((if firstLive₁ = firstTarget then 1 else 0) *
        (if firstLive₂ = firstTarget then 1 else 0)) *
      ((if thirdLive₁ = thirdTarget then 1 else 0) *
        (if thirdLive₂ = thirdTarget then 1 else 0))) *
        Probability.avg (fun pair : Pair =>
          (hCharacter B firstStatic₁ (firstAssignment pair) *
            hCharacter B firstStatic₂ (firstAssignment pair)) *
          (hCharacter B thirdStatic₁ (thirdAssignment pair) *
            hCharacter B thirdStatic₂ (thirdAssignment pair))) =
      Probability.avg (fun pair : Pair =>
        Probability.avg (fun firstValue₁ : Live → V =>
          Probability.avg (fun firstValue₂ : Live → V =>
            hCharacter B (Sum.elim firstStatic₁ firstLive₁)
                (Sum.elim (firstAssignment pair) firstValue₁) *
              hCharacter B (Sum.elim firstStatic₂ firstLive₂)
                (Sum.elim (firstAssignment pair) firstValue₂) *
              hCharacter B firstTarget (firstValue₁ + firstValue₂))) *
        Probability.avg (fun thirdValue₁ : Live → V =>
          Probability.avg (fun thirdValue₂ : Live → V =>
            hCharacter B (Sum.elim thirdStatic₁ thirdLive₁)
                (Sum.elim (thirdAssignment pair) thirdValue₁) *
              hCharacter B (Sum.elim thirdStatic₂ thirdLive₂)
                (Sum.elim (thirdAssignment pair) thirdValue₂) *
              hCharacter B thirdTarget (thirdValue₁ + thirdValue₂)))) := by
  let firstGuard : ℝ :=
    (if firstLive₁ = firstTarget then 1 else 0) *
      if firstLive₂ = firstTarget then 1 else 0
  let thirdGuard : ℝ :=
    (if thirdLive₁ = thirdTarget then 1 else 0) *
      if thirdLive₂ = thirdTarget then 1 else 0
  have hfirst (pair : Pair) :
      firstGuard *
          (hCharacter B firstStatic₁ (firstAssignment pair) *
            hCharacter B firstStatic₂ (firstAssignment pair)) =
        Probability.avg (fun firstValue₁ : Live → V =>
          Probability.avg (fun firstValue₂ : Live → V =>
            hCharacter B (Sum.elim firstStatic₁ firstLive₁)
                (Sum.elim (firstAssignment pair) firstValue₁) *
              hCharacter B (Sum.elim firstStatic₂ firstLive₂)
                (Sum.elim (firstAssignment pair) firstValue₂) *
              hCharacter B firstTarget (firstValue₁ + firstValue₂))) := by
    exact liveGuards_mul_staticPairCharacter B hB
      firstStatic₁ firstStatic₂ firstLive₁ firstLive₂ firstTarget
        (firstAssignment pair)
  have hthird (pair : Pair) :
      thirdGuard *
          (hCharacter B thirdStatic₁ (thirdAssignment pair) *
            hCharacter B thirdStatic₂ (thirdAssignment pair)) =
        Probability.avg (fun thirdValue₁ : Live → V =>
          Probability.avg (fun thirdValue₂ : Live → V =>
            hCharacter B (Sum.elim thirdStatic₁ thirdLive₁)
                (Sum.elim (thirdAssignment pair) thirdValue₁) *
              hCharacter B (Sum.elim thirdStatic₂ thirdLive₂)
                (Sum.elim (thirdAssignment pair) thirdValue₂) *
              hCharacter B thirdTarget (thirdValue₁ + thirdValue₂))) := by
    exact liveGuards_mul_staticPairCharacter B hB
      thirdStatic₁ thirdStatic₂ thirdLive₁ thirdLive₂ thirdTarget
        (thirdAssignment pair)
  change (firstGuard * thirdGuard) * Probability.avg _ = _
  rw [← Probability.avg_mul_left]
  apply congrArg Probability.avg
  funext pair
  calc
    _ = (firstGuard *
          (hCharacter B firstStatic₁ (firstAssignment pair) *
            hCharacter B firstStatic₂ (firstAssignment pair))) *
        (thirdGuard *
          (hCharacter B thirdStatic₁ (thirdAssignment pair) *
            hCharacter B thirdStatic₂ (thirdAssignment pair))) := by ring
    _ = _ := by rw [hfirst pair, hthird pair]

/-- `fourLiveGuards_mul_pairCharacterAverage` with each static character pair written as the
character of the summed frequency (`hCharacter_add`). -/
theorem fourLiveGuards_mul_pairSumCharacterAverage
    {Static Live : Type u} {Pair : Type w} {V : Type v}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [Fintype Pair]
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstStatic₁ firstStatic₂ thirdStatic₁ thirdStatic₂ : Static → V)
    (firstLive₁ firstLive₂ thirdLive₁ thirdLive₂ : Live → V)
    (firstTarget thirdTarget : Live → V)
    (firstAssignment thirdAssignment : Pair → Static → V) :
    (((if firstLive₁ = firstTarget then 1 else 0) *
        (if firstLive₂ = firstTarget then 1 else 0)) *
      ((if thirdLive₁ = thirdTarget then 1 else 0) *
        (if thirdLive₂ = thirdTarget then 1 else 0))) *
        Probability.avg (fun pair : Pair =>
          hCharacter B
              (fun coordinate =>
                firstStatic₁ coordinate + firstStatic₂ coordinate)
              (firstAssignment pair) *
            hCharacter B
              (fun coordinate =>
                thirdStatic₁ coordinate + thirdStatic₂ coordinate)
              (thirdAssignment pair)) =
      Probability.avg (fun pair : Pair =>
        Probability.avg (fun firstValue₁ : Live → V =>
          Probability.avg (fun firstValue₂ : Live → V =>
            hCharacter B (Sum.elim firstStatic₁ firstLive₁)
                (Sum.elim (firstAssignment pair) firstValue₁) *
              hCharacter B (Sum.elim firstStatic₂ firstLive₂)
                (Sum.elim (firstAssignment pair) firstValue₂) *
              hCharacter B firstTarget (firstValue₁ + firstValue₂))) *
        Probability.avg (fun thirdValue₁ : Live → V =>
          Probability.avg (fun thirdValue₂ : Live → V =>
            hCharacter B (Sum.elim thirdStatic₁ thirdLive₁)
                (Sum.elim (thirdAssignment pair) thirdValue₁) *
              hCharacter B (Sum.elim thirdStatic₂ thirdLive₂)
                (Sum.elim (thirdAssignment pair) thirdValue₂) *
              hCharacter B thirdTarget (thirdValue₁ + thirdValue₂)))) := by
  simp_rw [hCharacter_add]
  exact fourLiveGuards_mul_pairCharacterAverage B hB
    firstStatic₁ firstStatic₂ thirdStatic₁ thirdStatic₂
    firstLive₁ firstLive₂ thirdLive₁ thirdLive₂ firstTarget thirdTarget
    firstAssignment thirdAssignment

/-- `fourLiveGuards_mul_pairSumCharacterAverage` with scalar coefficients `c1, …, c4` attached
to the four indicators, in the factor order of the source expansion of equation (30). -/
theorem fourWeightedLiveGuards_mul_pairSumCharacterAverage
    {Static Live : Type u} {Pair : Type w} {V : Type v}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [Fintype Pair]
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstStatic₁ firstStatic₂ thirdStatic₁ thirdStatic₂ : Static → V)
    (firstLive₁ firstLive₂ thirdLive₁ thirdLive₂ : Live → V)
    (firstTarget thirdTarget : Live → V)
    (firstAssignment thirdAssignment : Pair → Static → V)
    (c1 c2 c3 c4 : ℝ) :
    (c4 * if firstLive₁ = firstTarget then 1 else 0) *
          (c3 * if firstLive₂ = firstTarget then 1 else 0) *
        (c2 * if thirdLive₁ = thirdTarget then 1 else 0) *
      (c1 * if thirdLive₂ = thirdTarget then 1 else 0) *
        Probability.avg (fun pair : Pair =>
          hCharacter B
              (fun coordinate =>
                firstStatic₁ coordinate + firstStatic₂ coordinate)
              (firstAssignment pair) *
            hCharacter B
              (fun coordinate =>
                thirdStatic₁ coordinate + thirdStatic₂ coordinate)
              (thirdAssignment pair)) =
      c1 * c2 * c3 * c4 *
        Probability.avg (fun pair : Pair =>
          Probability.avg (fun firstValue₁ : Live → V =>
            Probability.avg (fun firstValue₂ : Live → V =>
              hCharacter B (Sum.elim firstStatic₁ firstLive₁)
                  (Sum.elim (firstAssignment pair) firstValue₁) *
                hCharacter B (Sum.elim firstStatic₂ firstLive₂)
                  (Sum.elim (firstAssignment pair) firstValue₂) *
                hCharacter B firstTarget (firstValue₁ + firstValue₂))) *
          Probability.avg (fun thirdValue₁ : Live → V =>
            Probability.avg (fun thirdValue₂ : Live → V =>
              hCharacter B (Sum.elim thirdStatic₁ thirdLive₁)
                  (Sum.elim (thirdAssignment pair) thirdValue₁) *
                hCharacter B (Sum.elim thirdStatic₂ thirdLive₂)
                  (Sum.elim (thirdAssignment pair) thirdValue₂) *
                hCharacter B thirdTarget (thirdValue₁ + thirdValue₂)))) := by
  let firstGuard : ℝ :=
    (if firstLive₁ = firstTarget then 1 else 0) *
      if firstLive₂ = firstTarget then 1 else 0
  let thirdGuard : ℝ :=
    (if thirdLive₁ = thirdTarget then 1 else 0) *
      if thirdLive₂ = thirdTarget then 1 else 0
  let pairAverage :=
    Probability.avg (fun pair : Pair =>
      hCharacter B
          (fun coordinate =>
            firstStatic₁ coordinate + firstStatic₂ coordinate)
          (firstAssignment pair) *
        hCharacter B
          (fun coordinate =>
            thirdStatic₁ coordinate + thirdStatic₂ coordinate)
          (thirdAssignment pair))
  let coupledAverage :=
    Probability.avg (fun pair : Pair =>
      Probability.avg (fun firstValue₁ : Live → V =>
        Probability.avg (fun firstValue₂ : Live → V =>
          hCharacter B (Sum.elim firstStatic₁ firstLive₁)
              (Sum.elim (firstAssignment pair) firstValue₁) *
            hCharacter B (Sum.elim firstStatic₂ firstLive₂)
              (Sum.elim (firstAssignment pair) firstValue₂) *
            hCharacter B firstTarget (firstValue₁ + firstValue₂))) *
      Probability.avg (fun thirdValue₁ : Live → V =>
        Probability.avg (fun thirdValue₂ : Live → V =>
          hCharacter B (Sum.elim thirdStatic₁ thirdLive₁)
              (Sum.elim (thirdAssignment pair) thirdValue₁) *
            hCharacter B (Sum.elim thirdStatic₂ thirdLive₂)
              (Sum.elim (thirdAssignment pair) thirdValue₂) *
            hCharacter B thirdTarget (thirdValue₁ + thirdValue₂))))
  have hcouple := fourLiveGuards_mul_pairSumCharacterAverage B hB
    firstStatic₁ firstStatic₂ thirdStatic₁ thirdStatic₂
    firstLive₁ firstLive₂ thirdLive₁ thirdLive₂ firstTarget thirdTarget
    firstAssignment thirdAssignment
  change (c4 * _) * (c3 * _) * (c2 * _) * (c1 * _) * pairAverage =
    c1 * c2 * c3 * c4 * coupledAverage
  change (firstGuard * thirdGuard) * pairAverage = coupledAverage at hcouple
  calc
    (c4 * _) * (c3 * _) * (c2 * _) * (c1 * _) * pairAverage =
        c1 * c2 * c3 * c4 * ((firstGuard * thirdGuard) * pairAverage) := by
      dsimp only [firstGuard, thirdGuard]
      ring
    _ = c1 * c2 * c3 * c4 * coupledAverage := by rw [hcouple]

end Grassmann.Pseudorandom
