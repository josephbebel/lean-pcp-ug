import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage
import Games.FeigeKilian.McKayWormald.Forward.X2ProductScale

/-!
# McKay--Wormald: the illegal forward `d`-switchings at the scale of Lemma 4.4

In Lemma 4.4 of McKay and Wormald, "Asymptotic enumeration by degree sequence of graphs with
degrees `o(n^(1/2))`", the average number of forward `d`-switchings over a configuration class
is compared with the leading candidate count `4 * delta * M^2`, where `delta` is the number of
double links and `M = n * d`. The candidate choices are split into three illegal families:
`X₁` (two of the six selected cells coincide), `X₂` (one of the four new cell pairs is already
linked) and `X₃` (the six cells are distinct and one of the two external source links is a double
link).

This file normalizes the class aggregates of these families. It shows that the clean-class `X₁`
aggregate is at most `11 * d / M` times the leading count, and bounds the `X₃` aggregate above by
`8 * delta / M` times the leading count and below by an explicit signed expression, obtained by
splitting `X₃` into its two external-double cases and applying inclusion--exclusion. For `X₂` it
proves the inclusion--exclusion lower bound with the pairwise overlaps charged at an explicit
product scale, leaving the four single-pair terms for the factorial-moment evaluation. The finite
carrier estimates come from `Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The clean-class `X₁` aggregate, averaged over the class and divided by the leading
candidate count `4 * delta * M^2`, is at most `11 * d / M`, where `M = n * d`. -/
theorem mckayWormaldDSwitching_cleanX1Aggregate_le_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 0 < d)
    (hdelta : 0 < i.2.1.1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i)) :
    (((∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardX1 p.1.1 z}) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (4 * (i.2.1.1 : ℝ) * ((n * d : ℕ) : ℝ) ^ 2) ≤
      11 * (d : ℝ) / ((n * d : ℕ) : ℝ) := by
  let Cn : ℕ := Fintype.card (mckayWormaldConfigurationClass i)
  let Sn : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
        mckayWormaldDSwitchingForwardX1 p.1.1 z}
  let C : ℝ := Cn
  let S : ℝ := Sn
  let delta : ℝ := i.2.1.1
  let M : ℝ := n * d
  have hCn : 0 < Cn := by simpa [Cn] using hcard
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hCn
  have hdeltaR : 0 < delta := by
    dsimp [delta]
    exact_mod_cast hdelta
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast Nat.mul_pos hn hd
  have hrawNat :
      Sn ≤ Cn * (11 * (4 * i.2.1.1) * d * (n * d - 4 * i.2.1.1)) := by
    simpa [Sn, Cn] using
      (mckayWormaldDSwitching_cleanX1Aggregate_le i hloop htriple)
  have hrawNat' :
      Sn ≤ Cn * (11 * (4 * i.2.1.1) * d * (n * d)) := by
    have hsub : n * d - 4 * i.2.1.1 ≤ n * d := Nat.sub_le _ _
    calc
      Sn ≤ Cn * (11 * (4 * i.2.1.1) * d * (n * d - 4 * i.2.1.1)) := hrawNat
      _ ≤ Cn * (11 * (4 * i.2.1.1) * d * (n * d)) := by
        gcongr
  have hraw : S ≤ C * (11 * (4 * delta) * (d : ℝ) * M) := by
    dsimp [S, C, delta, M]
    exact_mod_cast hrawNat'
  have hCdiv : S / C ≤ 11 * (4 * delta) * (d : ℝ) * M := by
    calc
      S / C ≤ (C * (11 * (4 * delta) * (d : ℝ) * M)) / C :=
        div_le_div_of_nonneg_right hraw hC.le
      _ = 11 * (4 * delta) * (d : ℝ) * M := by
        field_simp [ne_of_gt hC]
  have hden : 0 < 4 * delta * M ^ 2 := by positivity
  have hdiv :
      (S / C) / (4 * delta * M ^ 2) ≤
        (11 * (4 * delta) * (d : ℝ) * M) / (4 * delta * M ^ 2) :=
    div_le_div_of_nonneg_right hCdiv hden.le
  have htarget :
      (11 * (4 * delta) * (d : ℝ) * M) / (4 * delta * M ^ 2) =
        11 * (d : ℝ) / M := by
    field_simp [ne_of_gt hdeltaR, ne_of_gt hM]
  dsimp [S, C, delta, M] at hdiv ⊢
  rw [htarget] at hdiv
  simpa only [Cn, Sn, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] using hdiv

/-- The `X₃` aggregate, averaged over the class and divided by the leading candidate count
`4 * delta * M^2`, is at most `8 * delta / M`, where `M = n * d`. -/
theorem mckayWormaldDSwitchingForwardRawX3_classAggregate_le_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 0 < d)
    (hdelta : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i)) :
    (((∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3 z}) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (4 * (i.2.1.1 : ℝ) * ((n * d : ℕ) : ℝ) ^ 2) ≤
      8 * (i.2.1.1 : ℝ) / ((n * d : ℕ) : ℝ) := by
  let Cn : ℕ := Fintype.card (mckayWormaldConfigurationClass i)
  let Sn : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX3 z}
  let C : ℝ := Cn
  let S : ℝ := Sn
  let delta : ℝ := i.2.1.1
  let M : ℝ := n * d
  have hCn : 0 < Cn := by simpa [Cn] using hcard
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hCn
  have hdeltaR : 0 < delta := by
    dsimp [delta]
    exact_mod_cast hdelta
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast Nat.mul_pos hn hd
  have hrawNat :
      Sn ≤ Cn * (32 * i.2.1.1 ^ 2 * (n * d)) := by
    simpa [Sn, Cn] using
      (mckayWormaldDSwitchingForwardRawX3_classAggregate_le i)
  have hraw : S ≤ C * (32 * delta ^ 2 * M) := by
    dsimp [S, C, delta, M]
    exact_mod_cast hrawNat
  have hCdiv : S / C ≤ 32 * delta ^ 2 * M := by
    calc
      S / C ≤ (C * (32 * delta ^ 2 * M)) / C :=
        div_le_div_of_nonneg_right hraw hC.le
      _ = 32 * delta ^ 2 * M := by
        field_simp [ne_of_gt hC]
  have hden : 0 < 4 * delta * M ^ 2 := by positivity
  have hdiv :
      (S / C) / (4 * delta * M ^ 2) ≤
        (32 * delta ^ 2 * M) / (4 * delta * M ^ 2) :=
    div_le_div_of_nonneg_right hCdiv hden.le
  have htarget :
      (32 * delta ^ 2 * M) / (4 * delta * M ^ 2) =
        8 * delta / M := by
    field_simp [ne_of_gt hdeltaR, ne_of_gt hM]
    norm_num
  dsimp [S, C, delta, M] at hdiv ⊢
  rw [htarget] at hdiv
  simpa only [Cn, Sn, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] using hdiv

/-- The first external-double case of `X₃`, without the six-cell distinctness condition: the
cells of `p1` and of its mate `p5` are joined by a double link. -/
def mckayWormaldDSwitchingForwardRawX3_p1p5
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  pairingCellMultiplicity p
    (mckayWormaldDSwitchingForwardRawLabel z).p1.1
    (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2

/-- The second external-double case of `X₃`, without the six-cell distinctness condition: the
cells of `p4` and of its mate `p8` are joined by a double link. -/
def mckayWormaldDSwitchingForwardRawX3_p4p8
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  pairingCellMultiplicity p
    (mckayWormaldDSwitchingForwardRawLabel z).p4.1
    (mckayWormaldDSwitchingForwardRawLabel z).p8.1 = 2

/-- The first unrestricted external-double case counted as a sum over double-link endpoints `a`:
the external-double points `p1` outside the four points forbidden by `a`, times `n * d - 4 - 1`
choices of the second point. -/
theorem mckayWormaldDSwitchingForwardRawX3_p1p5_card_eq_externalDoubleCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p1p5 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 2} *
          (n * d - 4 - 1) := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun _a x => pairingCellMultiplicity p x.1 (p.1 x).1 = 2
  have h :=
    mckayWormaldDSwitchingForwardRawCandidate_card_eq_firstPointPredicateCarrier p P
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p1p5 z} ≃
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          P z.1 z.2.1.1} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX3_p1p5,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX3_p1p5,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [P] using h

/-- The analogue of `mckayWormaldDSwitchingForwardRawX3_p1p5_card_eq_externalDoubleCarrier` for
the second case, where the external-double point is `p4`. -/
theorem mckayWormaldDSwitchingForwardRawX3_p4p8_card_eq_externalDoubleCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p4p8 z} =
      ∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p y.1 (p.1 y).1 = 2} *
          (n * d - 4 - 1) := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun _a y => pairingCellMultiplicity p y.1 (p.1 y).1 = 2
  have h :=
    mckayWormaldDSwitchingForwardRawCandidate_card_eq_secondPointPredicateCarrier p P
  let e :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p4p8 z} ≃
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          P z.1 z.2.1.2} :=
    { toFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX3_p4p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      invFun := fun z => ⟨z.1, by
          simpa [P, mckayWormaldDSwitchingForwardRawX3_p4p8,
            mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
  simpa [P] using h

/-- In a loop-free pairing, the external-double points outside the four forbidden points of a
selected double-link endpoint number at least the total number of double-link endpoints minus
four. This gives the lower bounds on the two unrestricted external-double cases below. -/
theorem mckayWormaldDSwitchingForwardRawX3_externalDoubleOutside_card_ge
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hloop : mckayWormaldLoopPairCount p = 0)
    (a : mckayWormaldDoubleLinkEndpoint p) :
    Fintype.card
        {x : Fin n × Fin d //
          x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
            pairingCellMultiplicity p x.1 (p.1 x).1 = 2} ≥
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4 := by
  let E := {x : Fin n × Fin d //
    pairingCellMultiplicity p x.1 (p.1 x).1 = 2}
  let Bad := {x : E //
    x.1 ∈ mckayWormaldDSwitchingForwardForbiddenPoints a}
  let T := {x : Fin n × Fin d //
    x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
      pairingCellMultiplicity p x.1 (p.1 x).1 = 2}
  let eEndpoint : mckayWormaldDoubleLinkEndpoint p ≃ E :=
    { toFun := fun x => ⟨x.1, x.2.2⟩
      invFun := fun x =>
        ⟨x.1, by
          have hne : x.1.1 ≠ (p.1 x.1).1 := by
            intro h
            have hcell := x.2
            rw [← h] at hcell
            rw [mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
              hloop x.1.1] at hcell
            omega
          exact ⟨hne, x.2⟩⟩
      left_inv := by
        intro x
        apply Subtype.ext
        rfl
      right_inv := by
        intro x
        apply Subtype.ext
        rfl }
  let eGood : T ≃ {x : E // ¬ x.1 ∈
      mckayWormaldDSwitchingForwardForbiddenPoints a} :=
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        rfl
      right_inv := by
        intro x
        apply Subtype.ext
        rfl }
  let fBad :
      Bad → {x : Fin n × Fin d //
        x ∈ mckayWormaldDSwitchingForwardForbiddenPoints a} :=
    fun x => ⟨x.1.1, x.2⟩
  have hfBad : Function.Injective fBad := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z => z.1) hxy
  have hbad :
      Fintype.card Bad ≤
        Fintype.card {x : Fin n × Fin d //
          x ∈ mckayWormaldDSwitchingForwardForbiddenPoints a} := by
    exact Fintype.card_le_of_injective fBad hfBad
  have hbad' :
      Fintype.card Bad ≤
        (mckayWormaldDSwitchingForwardForbiddenPoints a).card := by
    simpa only [Fintype.card_coe] using hbad
  have hpart :
      Fintype.card {x : E // ¬ x.1 ∈
          mckayWormaldDSwitchingForwardForbiddenPoints a} =
        Fintype.card E - Fintype.card Bad := by
    exact Fintype.card_subtype_compl (fun x : E =>
      x.1 ∈ mckayWormaldDSwitchingForwardForbiddenPoints a)
  have hgood :
      Fintype.card T ≥ Fintype.card E - 4 := by
    rw [Fintype.card_congr eGood, hpart]
    rw [mckayWormaldDSwitchingForwardForbiddenPoints_card a] at hbad'
    omega
  have hE :
      Fintype.card E = Fintype.card (mckayWormaldDoubleLinkEndpoint p) := by
    exact (Fintype.card_congr eEndpoint).symm
  exact hE ▸ hgood

/-- In a loop-free pairing with `E` double-link endpoints, the first unrestricted external-double
case has at least `E * ((E - 4) * (n * d - 4 - 1))` candidates. -/
theorem mckayWormaldDSwitchingForwardRawX3_p1p5_card_ge_externalDoubleCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (hloop : mckayWormaldLoopPairCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p1p5 z} ≥
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
          (n * d - 4 - 1)) := by
  have hterm : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 2} *
            (n * d - 4 - 1) ≥
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
            (n * d - 4 - 1) := by
    intro a
    exact Nat.mul_le_mul_right _
      (mckayWormaldDSwitchingForwardRawX3_externalDoubleOutside_card_ge hloop a)
  have hsum :
      (∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 2} *
            (n * d - 4 - 1)) ≥
        ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
            (n * d - 4 - 1)) := by
    exact Finset.sum_le_sum (fun a ha => hterm a)
  rw [mckayWormaldDSwitchingForwardRawX3_p1p5_card_eq_externalDoubleCarrier]
  calc
    (∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 2} *
            (n * d - 4 - 1)) ≥
        ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
            (n * d - 4 - 1)) := hsum
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
          (n * d - 4 - 1)) := by simp

/-- The analogue of `mckayWormaldDSwitchingForwardRawX3_p1p5_card_ge_externalDoubleCarrier` for
the second external-double case. -/
theorem mckayWormaldDSwitchingForwardRawX3_p4p8_card_ge_externalDoubleCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (hloop : mckayWormaldLoopPairCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p4p8 z} ≥
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
          (n * d - 4 - 1)) := by
  have hterm : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p y.1 (p.1 y).1 = 2} *
            (n * d - 4 - 1) ≥
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
            (n * d - 4 - 1) := by
    intro a
    exact Nat.mul_le_mul_right _
      (mckayWormaldDSwitchingForwardRawX3_externalDoubleOutside_card_ge hloop a)
  have hsum :
      (∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p y.1 (p.1 y).1 = 2} *
            (n * d - 4 - 1)) ≥
        ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
            (n * d - 4 - 1)) := by
    exact Finset.sum_le_sum (fun a ha => hterm a)
  rw [mckayWormaldDSwitchingForwardRawX3_p4p8_card_eq_externalDoubleCarrier]
  calc
    (∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {y : Fin n × Fin d //
            y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
              pairingCellMultiplicity p y.1 (p.1 y).1 = 2} *
            (n * d - 4 - 1)) ≥
        ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
            (n * d - 4 - 1)) := hsum
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        ((Fintype.card (mckayWormaldDoubleLinkEndpoint p) - 4) *
          (n * d - 4 - 1)) := by simp

/-- In a loop-free pairing, if the six cells of a raw candidate are not distinct, then the
candidate lies in `X₁` or the cell of `p2` equals the cell of `p5`. The latter collision is not
on the `X₁` list and is counted separately. -/
theorem mckayWormaldDSwitchingForwardRawX3_collision_implies_X1_or_p1p2
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hloop : mckayWormaldLoopPairCount p = 0)
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    ¬ mckayWormaldDSwitchingSixCellsDistinct
        (mckayWormaldDSwitchingForwardRawLabel z).p1
        (mckayWormaldDSwitchingForwardRawLabel z).p2
        (mckayWormaldDSwitchingForwardRawLabel z).p3
        (mckayWormaldDSwitchingForwardRawLabel z).p4
        (mckayWormaldDSwitchingForwardRawLabel z).p5
        (mckayWormaldDSwitchingForwardRawLabel z).p6
        (mckayWormaldDSwitchingForwardRawLabel z).p7
        (mckayWormaldDSwitchingForwardRawLabel z).p8 →
    mckayWormaldDSwitchingForwardRawX1 z ∨
        (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
          (mckayWormaldDSwitchingForwardRawLabel z).p5.1 := by
  intro hbad
  by_contra hnot
  let x := mckayWormaldDSwitchingForwardRawLabel z
  have hnotX1 : ¬ mckayWormaldDSwitchingForwardRawX1 z := by
    intro hz
    exact hnot (Or.inl hz)
  have hnotP25 : ¬ x.p2.1 = x.p5.1 := by
    intro hz
    exact hnot (Or.inr (by simpa [x] using hz))
  have hp1p5 : x.p1.1 ≠ x.p5.1 := by
    intro heq
    have hmem : pairingCellFiber p x.p1.1 x.p1.1 := by
      refine ⟨x.p1.2, ?_⟩
      change (p.1 x.p1).1 = x.p1.1
      simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq.symm
    have hpos : 0 < pairingCellMultiplicity p x.p1.1 x.p1.1 :=
      Fintype.card_pos_iff.mpr ⟨hmem⟩
    rw [mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop x.p1.1] at hpos
    omega
  have hp2p6 : x.p2.1 ≠ x.p6.1 := by
    intro heq
    apply z.1.2.1
    simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq
  have hp4p8 : x.p4.1 ≠ x.p8.1 := by
    intro heq
    have hmem : pairingCellFiber p x.p4.1 x.p4.1 := by
      refine ⟨x.p4.2, ?_⟩
      change (p.1 x.p4).1 = x.p4.1
      simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq.symm
    have hpos : 0 < pairingCellMultiplicity p x.p4.1 x.p4.1 :=
      Fintype.card_pos_iff.mpr ⟨hmem⟩
    rw [mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop x.p4.1] at hpos
    omega
  change ¬ (x.p1.1 = x.p2.1 ∨ x.p1.1 = x.p6.1 ∨
    x.p1.1 = x.p4.1 ∨ x.p1.1 = x.p8.1 ∨
    x.p2.1 = x.p4.1 ∨ x.p2.1 = x.p8.1 ∨
    x.p6.1 = x.p4.1 ∨ x.p6.1 = x.p8.1 ∨
    x.p5.1 = x.p4.1 ∨ x.p5.1 = x.p8.1 ∨
    x.p5.1 = x.p6.1) at hnotX1
  simp only [not_or] at hnotX1
  have hC : mckayWormaldDSwitchingSixCellsDistinct
      x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [mckayWormaldDSwitchingCellMap]
  exact hbad hC

/-- At most `d` points have their mate in a fixed cell `v`: the cell contains `d` points, and
the pairing map is injective because it is an involution. -/
theorem mckayWormaldDSwitchingForward_mateCell_card_le_degree
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (v : Fin n) :
    Fintype.card {x : Fin n × Fin d // (p.1 x).1 = v} ≤ d := by
  let f :
      {x : Fin n × Fin d // (p.1 x).1 = v} →
        {y : Fin n × Fin d // y.1 = v} :=
    fun x => ⟨p.1 x.1, x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply mckayWormaldPairing_injective p
    exact congrArg (fun z => z.1) h
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card {x : Fin n × Fin d // (p.1 x).1 = v} ≤
        Fintype.card {y : Fin n × Fin d // y.1 = v} := hcard
    _ = d := by
      let e : Fin d ≃ {y : Fin n × Fin d // y.1 = v} :=
        { toFun := fun j => ⟨(v, j), rfl⟩
          invFun := fun y => y.1.2
          left_inv := by
            intro j
            rfl
          right_inv := by
            intro y
            apply Subtype.ext
            change (v, y.1.2) = y.1
            apply Prod.ext
            · exact y.2.symm
            · rfl }
      rw [← Fintype.card_congr e]
      simp

/-- In the first external-double case, the candidates with the `p2 = p5` cell collision number at
most `d * (M - 5)` per double-link endpoint, since `p1` must have its mate in the cell of `p2`;
the factor `M - 5` for the second point is kept exactly. -/
theorem mckayWormaldDSwitchingForwardRawX3_p1p5_collision_card_le_mateCellScale
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          pairingCellMultiplicity p
            (mckayWormaldDSwitchingForwardRawLabel z).p1.1
            (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2 ∧
            (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (d * (n * d - 4 - 1)) := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a x =>
      pairingCellMultiplicity p x.1 (p.1 x).1 = 2 ∧
        a.1.1 = (p.1 x).1
  have h :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            pairingCellMultiplicity p
              (mckayWormaldDSwitchingForwardRawLabel z).p1.1
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2 ∧
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1} =
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
            (n * d - 4 - 1) := by
    have h' :=
      mckayWormaldDSwitchingForwardRawCandidate_card_eq_firstPointPredicateCarrier
        p P
    let e :
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            pairingCellMultiplicity p
              (mckayWormaldDSwitchingForwardRawLabel z).p1.1
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2 ∧
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1} ≃
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            P z.1 z.2.1.1} :=
      { toFun := fun z => ⟨z.1, by
            simpa [P, mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
        invFun := fun z => ⟨z.1, by
            simpa [P, mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
        left_inv := by
          intro z
          apply Subtype.ext
          rfl
        right_inv := by
          intro z
          apply Subtype.ext
          rfl }
    rw [Fintype.card_congr e]
    simp only [Fintype.card_subtype, Finset.card_filter] at h' ⊢
    simpa [P] using h'
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ≤ d := by
    intro a
    let f :
        {x : Fin n × Fin d //
          x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} →
        {x : Fin n × Fin d // (p.1 x).1 = a.1.1} :=
      fun x => ⟨x.1, x.2.2.2.symm⟩
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z => z.1) hxy
    calc
      Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ≤
          Fintype.card {x : Fin n × Fin d // (p.1 x).1 = a.1.1} :=
        Fintype.card_le_of_injective f hf
      _ ≤ d := mckayWormaldDSwitchingForward_mateCell_card_le_degree p a.1.1
  have hsum :
      (∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
          (n * d - 4 - 1)) ≤
        ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          d * (n * d - 4 - 1) := by
    exact Finset.sum_le_sum (fun a ha =>
      Nat.mul_le_mul_right _ (hpoint a))
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          pairingCellMultiplicity p
            (mckayWormaldDSwitchingForwardRawLabel z).p1.1
            (mckayWormaldDSwitchingForwardRawLabel z).p5.1 = 2 ∧
            (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1} =
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
            (n * d - 4 - 1) := h
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          d * (n * d - 4 - 1) := hsum
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (d * (n * d - 4 - 1)) := by simp

/-- The same bound as `mckayWormaldDSwitchingForwardRawX3_p1p5_collision_card_le_mateCellScale`
without the external-double condition, so it applies to both external-double cases. -/
theorem mckayWormaldDSwitchingForwardRawX3_p2p5_collision_card_le_mateCellScale
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
            (mckayWormaldDSwitchingForwardRawLabel z).p5.1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (d * (n * d - 4 - 1)) := by
  let P : mckayWormaldDoubleLinkEndpoint p → (Fin n × Fin d) → Prop :=
    fun a x => a.1.1 = (p.1 x).1
  have hcard :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            P z.1 z.2.1.1} =
        ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
            (n * d - 4 - 1) := by
    have h :=
      mckayWormaldDSwitchingForwardRawCandidate_card_eq_firstPointPredicateCarrier
        p P
    simp only [Fintype.card_subtype, Finset.card_filter] at h ⊢
    simpa [P] using h
  have hpoint : ∀ a : mckayWormaldDoubleLinkEndpoint p,
      Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ≤ d := by
    intro a
    let f :
        {x : Fin n × Fin d //
          x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} →
        {x : Fin n × Fin d // (p.1 x).1 = a.1.1} :=
      fun x => ⟨x.1, x.2.2.symm⟩
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z => z.1) hxy
    calc
      Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} ≤
          Fintype.card {x : Fin n × Fin d // (p.1 x).1 = a.1.1} :=
        Fintype.card_le_of_injective f hf
      _ ≤ d := mckayWormaldDSwitchingForward_mateCell_card_le_degree p a.1.1
  have hsum :
      (∑ a : mckayWormaldDoubleLinkEndpoint p,
        Fintype.card
          {x : Fin n × Fin d //
            x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
          (n * d - 4 - 1)) ≤
        ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          d * (n * d - 4 - 1) := by
    exact Finset.sum_le_sum (fun a ha =>
      Nat.mul_le_mul_right _ (hpoint a))
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
          (mckayWormaldDSwitchingForwardRawLabel z).p5.1} →
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        P z.1 z.2.1.1} :=
    fun z => ⟨z.1, by
      simpa [P, mckayWormaldDSwitchingForwardRawLabel] using z.2⟩
  have hf : Function.Injective f := by
    intro z w hzw
    apply Subtype.ext
    exact congrArg (fun q => q.1) hzw
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
            (mckayWormaldDSwitchingForwardRawLabel z).p5.1} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            P z.1 z.2.1.1} :=
      Fintype.card_le_of_injective f hf
    _ = ∑ a : mckayWormaldDoubleLinkEndpoint p,
          Fintype.card
            {x : Fin n × Fin d //
              x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧ P a x} *
            (n * d - 4 - 1) := hcard
    _ ≤ ∑ _a : mckayWormaldDoubleLinkEndpoint p,
          d * (n * d - 4 - 1) := hsum
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (d * (n * d - 4 - 1)) := by simp

/-- For any predicate `B` on raw candidates (one of the two external-double cases), the
candidates in `B` with six distinct cells number at least those in `B`, minus the `X₁`
candidates, minus the candidates with the `p2 = p5` cell collision. -/
theorem mckayWormaldDSwitchingForwardRawX3_sixCell_branch_card_ge_of_collision_split
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {B : mckayWormaldDSwitchingForwardRawCandidateChoice p → Prop}
    (hloop : mckayWormaldLoopPairCount p = 0) :
    Fintype.card
        {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p // B z} //
          mckayWormaldDSwitchingSixCellsDistinct
            (mckayWormaldDSwitchingForwardRawLabel z.1).p1
            (mckayWormaldDSwitchingForwardRawLabel z.1).p2
            (mckayWormaldDSwitchingForwardRawLabel z.1).p3
            (mckayWormaldDSwitchingForwardRawLabel z.1).p4
            (mckayWormaldDSwitchingForwardRawLabel z.1).p5
            (mckayWormaldDSwitchingForwardRawLabel z.1).p6
            (mckayWormaldDSwitchingForwardRawLabel z.1).p7
            (mckayWormaldDSwitchingForwardRawLabel z.1).p8} ≥
      Fintype.card {z : mckayWormaldDSwitchingForwardRawCandidateChoice p // B z} -
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z} -
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1} := by
  let C : mckayWormaldDSwitchingForwardRawCandidateChoice p → Prop :=
    fun z =>
      mckayWormaldDSwitchingSixCellsDistinct
        (mckayWormaldDSwitchingForwardRawLabel z).p1
        (mckayWormaldDSwitchingForwardRawLabel z).p2
        (mckayWormaldDSwitchingForwardRawLabel z).p3
        (mckayWormaldDSwitchingForwardRawLabel z).p4
        (mckayWormaldDSwitchingForwardRawLabel z).p5
        (mckayWormaldDSwitchingForwardRawLabel z).p6
        (mckayWormaldDSwitchingForwardRawLabel z).p7
        (mckayWormaldDSwitchingForwardRawLabel z).p8
  let E : mckayWormaldDSwitchingForwardRawCandidateChoice p → Prop :=
    fun z =>
      (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
        (mckayWormaldDSwitchingForwardRawLabel z).p5.1
  let A := {z : mckayWormaldDSwitchingForwardRawCandidateChoice p // B z}
  let V := {z : A // C z.1}
  let D := {z : A // ¬ C z.1}
  change Fintype.card V ≥
    Fintype.card A -
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1 z} -
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p // E z}
  have hcomp : Fintype.card D = Fintype.card A - Fintype.card V := by
    simp [D, V]
  let f :
      D →
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX1 z ∨ E z} :=
    fun z =>
      ⟨z.1.1, by
        have hc :=
          mckayWormaldDSwitchingForwardRawX3_collision_implies_X1_or_p1p2
            hloop z.1.1
        exact (by
          apply hc
          simpa [C] using z.2)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q => q.1) hxy
  have hDle :
      Fintype.card D ≤
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p // E z} := by
    exact (Fintype.card_le_of_injective f hf).trans
      (Fintype.card_subtype_or _ _)
  omega

/-- Class-aggregate form of
`mckayWormaldDSwitchingForwardRawX3_sixCell_branch_card_ge_of_collision_split` for the second
external-double case (`p4` and `p8`), in a loop-free class. -/
theorem mckayWormaldDSwitchingForwardRawX3_p4p8_sixCell_classAggregate_ge_subtractions
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
          mckayWormaldDSwitchingSixCellsDistinct
            (mckayWormaldDSwitchingForwardRawLabel z.1).p1
            (mckayWormaldDSwitchingForwardRawLabel z.1).p2
            (mckayWormaldDSwitchingForwardRawLabel z.1).p3
            (mckayWormaldDSwitchingForwardRawLabel z.1).p4
            (mckayWormaldDSwitchingForwardRawLabel z.1).p5
            (mckayWormaldDSwitchingForwardRawLabel z.1).p6
            (mckayWormaldDSwitchingForwardRawLabel z.1).p7
            (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) ≥
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p4p8 z}) -
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX1 z}) -
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p4p8 z} ≤
        Fintype.card
            {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                    mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
              mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1} := by
    intro p
    have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_loopCount_eq i p]
      exact hloop
    have hsplit :=
      mckayWormaldDSwitchingForwardRawX3_sixCell_branch_card_ge_of_collision_split
        (B := mckayWormaldDSwitchingForwardRawX3_p4p8) hloop'
    omega
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p4p8 z}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          (Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                  (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) := by
    exact Finset.sum_le_sum (fun p hp => hterm p)
  have hsum' :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p4p8 z}) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                    mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
              mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX1 z}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) := by
    simpa only [Finset.sum_add_distrib] using hsum
  omega

/-- Class-aggregate form of
`mckayWormaldDSwitchingForwardRawX3_sixCell_branch_card_ge_of_collision_split` for the first
external-double case (`p1` and `p5`), in a loop-free class. The three subtracted sums are kept
separate so that the unrestricted case, the `X₁` candidates and the `p2 = p5` collision can each
be bounded at their own scale. -/
theorem mckayWormaldDSwitchingForwardRawX3_p1p5_sixCell_classAggregate_ge_subtractions
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
          mckayWormaldDSwitchingSixCellsDistinct
            (mckayWormaldDSwitchingForwardRawLabel z.1).p1
            (mckayWormaldDSwitchingForwardRawLabel z.1).p2
            (mckayWormaldDSwitchingForwardRawLabel z.1).p3
            (mckayWormaldDSwitchingForwardRawLabel z.1).p4
            (mckayWormaldDSwitchingForwardRawLabel z.1).p5
            (mckayWormaldDSwitchingForwardRawLabel z.1).p6
            (mckayWormaldDSwitchingForwardRawLabel z.1).p7
            (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) ≥
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z}) -
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX1 z}) -
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z} ≤
        Fintype.card
            {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                    mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
              mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1} := by
    intro p
    have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_loopCount_eq i p]
      exact hloop
    have hsplit :=
      mckayWormaldDSwitchingForwardRawX3_sixCell_branch_card_ge_of_collision_split
        (B := mckayWormaldDSwitchingForwardRawX3_p1p5) hloop'
    omega
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          (Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                  (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) := by
    exact Finset.sum_le_sum (fun p hp => hterm p)
  have hsum' :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z}) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                    mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
              mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX1 z}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) := by
    simpa only [Finset.sum_add_distrib] using hsum
  omega

/-- In a loop-free pairing, the candidates in both external-double cases number at most the cube
of the number of double-link endpoints. The candidate is determined by the selected double-link
endpoint together with `p1` and `p4`, each of which is itself a double-link endpoint. -/
theorem mckayWormaldDSwitchingForwardRawX3_branch_intersection_card_le_endpoint_cube
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (hloop : mckayWormaldLoopPairCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
            mckayWormaldDSwitchingForwardRawX3_p4p8 z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          Fintype.card (mckayWormaldDoubleLinkEndpoint p)) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
          mckayWormaldDSwitchingForwardRawX3_p4p8 z} →
      mckayWormaldDoubleLinkEndpoint p ×
        (mckayWormaldDoubleLinkEndpoint p × mckayWormaldDoubleLinkEndpoint p) :=
    fun z =>
      let x := mckayWormaldDSwitchingForwardRawLabel z.1
      have hxcell : x.p1.1 ≠ (p.1 x.p1).1 := by
        intro heq
        have hmem : pairingCellFiber p x.p1.1 x.p1.1 := by
          refine ⟨x.p1.2, ?_⟩
          change (p.1 x.p1).1 = x.p1.1
          simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq.symm
        have hpos : 0 < pairingCellMultiplicity p x.p1.1 x.p1.1 :=
          Fintype.card_pos_iff.mpr ⟨hmem⟩
        rw [mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
          hloop x.p1.1] at hpos
        omega
      have hxm : pairingCellMultiplicity p x.p1.1 (p.1 x.p1).1 = 2 := by
        simpa [x, mckayWormaldDSwitchingForwardRawLabel,
          mckayWormaldDSwitchingForwardRawX3_p1p5] using z.2.1
      have hycell : x.p4.1 ≠ (p.1 x.p4).1 := by
        intro heq
        have hmem : pairingCellFiber p x.p4.1 x.p4.1 := by
          refine ⟨x.p4.2, ?_⟩
          change (p.1 x.p4).1 = x.p4.1
          simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq.symm
        have hpos : 0 < pairingCellMultiplicity p x.p4.1 x.p4.1 :=
          Fintype.card_pos_iff.mpr ⟨hmem⟩
        rw [mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
          hloop x.p4.1] at hpos
        omega
      have hym : pairingCellMultiplicity p x.p4.1 (p.1 x.p4).1 = 2 := by
        simpa [x, mckayWormaldDSwitchingForwardRawLabel,
          mckayWormaldDSwitchingForwardRawX3_p4p8] using z.2.2
      (z.1.1, (⟨x.p1, hxcell, hxm⟩, ⟨x.p4, hycell, hym⟩))
  have hf : Function.Injective f := by
    intro z w hzw
    have ha : z.1.1 = w.1.1 := congrArg Prod.fst hzw
    have hx :
        (mckayWormaldDSwitchingForwardRawLabel z.1).p1 =
          (mckayWormaldDSwitchingForwardRawLabel w.1).p1 := by
      have hh := congrArg (fun q => q.2.1) hzw
      exact congrArg Subtype.val hh
    have hy :
        (mckayWormaldDSwitchingForwardRawLabel z.1).p4 =
          (mckayWormaldDSwitchingForwardRawLabel w.1).p4 := by
      have hh := congrArg (fun q => q.2.2) hzw
      exact congrArg Subtype.val hh
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hx
    · exact hy
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
            mckayWormaldDSwitchingForwardRawX3_p4p8 z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldDoubleLinkEndpoint p × mckayWormaldDoubleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          Fintype.card (mckayWormaldDoubleLinkEndpoint p)) := by simp

/-- Class-aggregate form of the endpoint-cube bound: over a loop-free class with `delta` double
links, the intersection of the two external-double cases is at most `(4 * delta)^3` per
pairing. -/
theorem mckayWormaldDSwitchingForwardRawX3_branch_intersection_classAggregate_le_endpoint_cube
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
            mckayWormaldDSwitchingForwardRawX3_p4p8 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        ((4 * i.2.1.1) * ((4 * i.2.1.1) * (4 * i.2.1.1))) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
              mckayWormaldDSwitchingForwardRawX3_p4p8 z} ≤
        (4 * i.2.1.1) * ((4 * i.2.1.1) * (4 * i.2.1.1)) := by
    intro p
    have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_loopCount_eq i p]
      exact hloop
    have hbound :=
      mckayWormaldDSwitchingForwardRawX3_branch_intersection_card_le_endpoint_cube
        p.1.1 hloop'
    have hendpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by
          rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    rw [hendpoint] at hbound
    exact hbound
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
              mckayWormaldDSwitchingForwardRawX3_p4p8 z}) ≤
        ∑ _p : mckayWormaldConfigurationClass i,
          (4 * i.2.1.1) * ((4 * i.2.1.1) * (4 * i.2.1.1)) := by
      exact Finset.sum_le_sum (fun p hp => hterm p)
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        ((4 * i.2.1.1) * ((4 * i.2.1.1) * (4 * i.2.1.1))) := by
      simp

/-- Inclusion--exclusion for two subtypes, as a lower bound on the union in natural-number
subtraction: `|P| + |Q| - |P ∧ Q| ≤ |P ∨ Q|`. -/
theorem mckayWormald_card_subtype_union_le_add_sub_intersection
    {α : Type*} [Fintype α] (P Q : α → Prop) :
    Fintype.card {x : α // P x} + Fintype.card {x : α // Q x} -
        Fintype.card {x : α // P x ∧ Q x} ≤
      Fintype.card {x : α // P x ∨ Q x} := by
  let s : Finset α := Finset.univ.filter P
  let t : Finset α := Finset.univ.filter Q
  have hsu :
      Fintype.card {x : α // P x ∨ Q x} = (s ∪ t).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [s, t]
  have hsp :
      Fintype.card {x : α // P x} = s.card := by
    rw [Fintype.card_subtype]
  have hsq :
      Fintype.card {x : α // Q x} = t.card := by
    rw [Fintype.card_subtype]
  have hsi :
      Fintype.card {x : α // P x ∧ Q x} = (s ∩ t).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [s, t]
  rw [hsu, hsp, hsq, hsi]
  exact (Finset.card_union s t).ge

/-- The union bound of `mckayWormald_card_subtype_union_le_add_sub_intersection` for nested
carriers: the candidates satisfying `C` and one of `B₁`, `B₂` number at least those of `B₁` with
`C` plus those of `B₂` with `C`, minus those in `B₁ ∧ B₂`. -/
theorem mckayWormald_card_nested_union_ge_sub_raw_intersection
    {α : Type*} [Fintype α] (C B₁ B₂ : α → Prop) :
    Fintype.card {z : α // C z ∧ (B₁ z ∨ B₂ z)} ≥
      Fintype.card {z : {z : α // B₁ z} // C z.1} +
      Fintype.card {z : {z : α // B₂ z} // C z.1} -
      Fintype.card {z : α // B₁ z ∧ B₂ z} := by
  let P : α → Prop := fun z => C z ∧ B₁ z
  let Q : α → Prop := fun z => C z ∧ B₂ z
  let : DecidablePred P := fun z => Classical.propDecidable _
  let : DecidablePred Q := fun z => Classical.propDecidable _
  let e₁ :
      {z : {z : α // B₁ z} // C z.1} ≃
        {z : α // P z} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.2, z.1.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2.1⟩
      left_inv := by intro z; apply Subtype.ext; rfl
      right_inv := by intro z; apply Subtype.ext; rfl }
  let e₂ :
      {z : {z : α // B₂ z} // C z.1} ≃
        {z : α // Q z} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.2, z.1.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2.1⟩
      left_inv := by intro z; apply Subtype.ext; rfl
      right_inv := by intro z; apply Subtype.ext; rfl }
  have h₁ :
      Fintype.card {z : {z : α // B₁ z} // C z.1} =
        Fintype.card {z : α // P z} := Fintype.card_congr e₁
  have h₂ :
      Fintype.card {z : {z : α // B₂ z} // C z.1} =
        Fintype.card {z : α // Q z} := Fintype.card_congr e₂
  have h := mckayWormald_card_subtype_union_le_add_sub_intersection P Q
  have hI :
      Fintype.card {z : α // P z ∧ Q z} ≤
        Fintype.card {z : α // B₁ z ∧ B₂ z} := by
    let f :
        {z : α // P z ∧ Q z} →
          {z : α // B₁ z ∧ B₂ z} :=
      fun z => ⟨z.1, z.2.1.2, z.2.2.2⟩
    have hf : Function.Injective f := by
      intro z w hzw
      apply Subtype.ext
      exact congrArg (fun q => q.1) hzw
    exact Fintype.card_le_of_injective f hf
  let e :
      {z : α // P z ∨ Q z} ≃
        {z : α // C z ∧ (B₁ z ∨ B₂ z)} :=
    { toFun := fun z => ⟨z.1, by
          rcases z.2 with h | h
          · exact ⟨h.1, Or.inl h.2⟩
          · exact ⟨h.1, Or.inr h.2⟩⟩
      invFun := fun z => ⟨z.1, by
          rcases z.2 with ⟨hc, hb⟩
          rcases hb with hb | hb
          · exact Or.inl ⟨hc, hb⟩
          · exact Or.inr ⟨hc, hb⟩⟩
      left_inv := by intro z; apply Subtype.ext; rfl
      right_inv := by intro z; apply Subtype.ext; rfl }
  have hbase :
      Fintype.card {z : {z : α // B₁ z} // C z.1} +
          Fintype.card {z : {z : α // B₂ z} // C z.1} -
        Fintype.card {z : α // P z ∧ Q z} ≤
      Fintype.card {z : α // C z ∧ (B₁ z ∨ B₂ z)} := by
    calc
      Fintype.card {z : {z : α // B₁ z} // C z.1} +
            Fintype.card {z : {z : α // B₂ z} // C z.1} -
          Fintype.card {z : α // P z ∧ Q z} =
          Fintype.card {z : α // P z} +
              Fintype.card {z : α // Q z} -
            Fintype.card {z : α // P z ∧ Q z} := by rw [h₁, h₂]
      _ ≤ Fintype.card {z : α // P z ∨ Q z} := h
      _ = Fintype.card {z : α // C z ∧ (B₁ z ∨ B₂ z)} :=
        Fintype.card_congr e
  omega

/-- The `X₃` class aggregate is at least the sum of the two six-cell-distinct external-double
aggregates minus the aggregate of their intersection. The sum is formed additively before the
natural-number subtraction. -/
theorem mckayWormaldDSwitchingForwardRawX3_sixCell_classAggregate_ge_branch_union
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3 z}) ≥
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
            mckayWormaldDSwitchingSixCellsDistinct
              (mckayWormaldDSwitchingForwardRawLabel z.1).p1
              (mckayWormaldDSwitchingForwardRawLabel z.1).p2
              (mckayWormaldDSwitchingForwardRawLabel z.1).p3
              (mckayWormaldDSwitchingForwardRawLabel z.1).p4
              (mckayWormaldDSwitchingForwardRawLabel z.1).p5
              (mckayWormaldDSwitchingForwardRawLabel z.1).p6
              (mckayWormaldDSwitchingForwardRawLabel z.1).p7
              (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) +
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
            mckayWormaldDSwitchingSixCellsDistinct
              (mckayWormaldDSwitchingForwardRawLabel z.1).p1
              (mckayWormaldDSwitchingForwardRawLabel z.1).p2
              (mckayWormaldDSwitchingForwardRawLabel z.1).p3
              (mckayWormaldDSwitchingForwardRawLabel z.1).p4
              (mckayWormaldDSwitchingForwardRawLabel z.1).p5
              (mckayWormaldDSwitchingForwardRawLabel z.1).p6
              (mckayWormaldDSwitchingForwardRawLabel z.1).p7
              (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) -
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
              mckayWormaldDSwitchingForwardRawX3_p4p8 z}) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
            {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                    mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
              mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
          Fintype.card
            {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                    mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
              mckayWormaldDSwitchingSixCellsDistinct
                (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                (mckayWormaldDSwitchingForwardRawLabel z.1).p8} ≤
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
                mckayWormaldDSwitchingForwardRawX3_p4p8 z} := by
    intro p
    let C : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 → Prop :=
      fun z =>
        mckayWormaldDSwitchingSixCellsDistinct
          (mckayWormaldDSwitchingForwardRawLabel z).p1
          (mckayWormaldDSwitchingForwardRawLabel z).p2
          (mckayWormaldDSwitchingForwardRawLabel z).p3
          (mckayWormaldDSwitchingForwardRawLabel z).p4
          (mckayWormaldDSwitchingForwardRawLabel z).p5
          (mckayWormaldDSwitchingForwardRawLabel z).p6
          (mckayWormaldDSwitchingForwardRawLabel z).p7
          (mckayWormaldDSwitchingForwardRawLabel z).p8
    have h :=
      mckayWormald_card_nested_union_ge_sub_raw_intersection
        C mckayWormaldDSwitchingForwardRawX3_p1p5
          mckayWormaldDSwitchingForwardRawX3_p4p8
    let eX3 :
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          C z ∧
            (mckayWormaldDSwitchingForwardRawX3_p1p5 z ∨
              mckayWormaldDSwitchingForwardRawX3_p4p8 z)} ≃
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3 z} :=
      { toFun := fun z => ⟨z.1, by
            simpa [C, mckayWormaldDSwitchingForwardRawX3,
              mckayWormaldDSwitchingForwardRawX3_p1p5,
              mckayWormaldDSwitchingForwardRawX3_p4p8] using z.2⟩
        invFun := fun z => ⟨z.1, by
            simpa [C, mckayWormaldDSwitchingForwardRawX3,
              mckayWormaldDSwitchingForwardRawX3_p1p5,
              mckayWormaldDSwitchingForwardRawX3_p4p8] using z.2⟩
        left_inv := by intro z; apply Subtype.ext; rfl
        right_inv := by intro z; apply Subtype.ext; rfl }
    have h' :
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3 z} ≥
          Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
            Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8} -
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
                  mckayWormaldDSwitchingForwardRawX3_p4p8 z} := by
      calc
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3 z} =
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                C z ∧
                  (mckayWormaldDSwitchingForwardRawX3_p1p5 z ∨
                    mckayWormaldDSwitchingForwardRawX3_p4p8 z)} :=
          (Fintype.card_congr eX3).symm
        _ ≥
            Fintype.card
                {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                        mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
                  mckayWormaldDSwitchingSixCellsDistinct
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
              Fintype.card
                {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                        mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
                  mckayWormaldDSwitchingSixCellsDistinct
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                    (mckayWormaldDSwitchingForwardRawLabel z.1).p8} -
              Fintype.card
                {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                  mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
                    mckayWormaldDSwitchingForwardRawX3_p4p8 z} := h
    omega
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        (Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8} +
          Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8})) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
                  mckayWormaldDSwitchingForwardRawX3_p4p8 z}) := by
    exact Finset.sum_le_sum (fun p hp => hterm p)
  have hsum' :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p1p5 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
              {z : {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                      mckayWormaldDSwitchingForwardRawX3_p4p8 z} //
                mckayWormaldDSwitchingSixCellsDistinct
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p1
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p2
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p3
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p4
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p5
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p6
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p7
                  (mckayWormaldDSwitchingForwardRawLabel z.1).p8}) ≤
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3 z}) +
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z ∧
              mckayWormaldDSwitchingForwardRawX3_p4p8 z}) := by
    simpa only [Finset.sum_add_distrib] using hsum
  omega

/-- Signed lower bound on the `X₃` class aggregate in a loop-free class with `delta` double
links, writing `C` for the class size and `M = n * d`:
`2 C (4δ)(4δ - 4)(M - 5) - 2 C · 11 (4δ) d M - 2 C (4δ) d (M - 5) - C (4δ)^3`.
The two external-double main terms keep their factor `M - 5`; the `X₁`, `p2 = p5` collision and
intersection terms are subtracted after the two cases are combined. -/
theorem mckayWormaldDSwitchingForwardRawX3_classAggregate_ge_paperScale_signed
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardRawX3 z}) ≥
      2 * (Fintype.card (mckayWormaldConfigurationClass i) *
        ((4 * i.2.1.1) *
          ((4 * i.2.1.1 - 4) * (n * d - 4 - 1)))) -
      2 * (Fintype.card (mckayWormaldConfigurationClass i) *
        (11 * (4 * i.2.1.1) * d * (n * d))) -
      2 * (Fintype.card (mckayWormaldConfigurationClass i) *
        ((4 * i.2.1.1) * (d * (n * d - 4 - 1)))) -
      Fintype.card (mckayWormaldConfigurationClass i) *
        ((4 * i.2.1.1) * ((4 * i.2.1.1) * (4 * i.2.1.1))) := by
  have hendpoint : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
        4 * i.2.1.1 := by
    intro p
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * mckayWormaldDoubleLinkCount p.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card p.1.1
      _ = 4 * i.2.1.1 := by
        rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
  have hB1 :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p1p5 z}) ≥
        Fintype.card (mckayWormaldConfigurationClass i) *
          ((4 * i.2.1.1) *
            ((4 * i.2.1.1 - 4) * (n * d - 4 - 1))) := by
    have hterm : ∀ p : mckayWormaldConfigurationClass i,
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3_p1p5 z} ≥
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) - 4) *
              (n * d - 4 - 1)) := by
      intro p
      have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_loopCount_eq i p]
        exact hloop
      exact
        mckayWormaldDSwitchingForwardRawX3_p1p5_card_ge_externalDoubleCarrier
          p.1.1 hloop'
    calc
      (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3_p1p5 z}) ≥
          ∑ p : mckayWormaldConfigurationClass i,
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
              ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) - 4) *
                (n * d - 4 - 1)) := by
        exact Finset.sum_le_sum (fun p hp => hterm p)
      _ = ∑ _p : mckayWormaldConfigurationClass i,
            (4 * i.2.1.1) *
              ((4 * i.2.1.1 - 4) * (n * d - 4 - 1)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hendpoint p]
      _ = Fintype.card (mckayWormaldConfigurationClass i) *
            ((4 * i.2.1.1) *
              ((4 * i.2.1.1 - 4) * (n * d - 4 - 1))) := by
        simp
  have hB2 :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX3_p4p8 z}) ≥
        Fintype.card (mckayWormaldConfigurationClass i) *
          ((4 * i.2.1.1) *
            ((4 * i.2.1.1 - 4) * (n * d - 4 - 1))) := by
    have hterm : ∀ p : mckayWormaldConfigurationClass i,
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3_p4p8 z} ≥
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) - 4) *
              (n * d - 4 - 1)) := by
      intro p
      have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_loopCount_eq i p]
        exact hloop
      exact
        mckayWormaldDSwitchingForwardRawX3_p4p8_card_ge_externalDoubleCarrier
          p.1.1 hloop'
    calc
      (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawX3_p4p8 z}) ≥
          ∑ p : mckayWormaldConfigurationClass i,
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
              ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) - 4) *
                (n * d - 4 - 1)) := by
        exact Finset.sum_le_sum (fun p hp => hterm p)
      _ = ∑ _p : mckayWormaldConfigurationClass i,
            (4 * i.2.1.1) *
              ((4 * i.2.1.1 - 4) * (n * d - 4 - 1)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hendpoint p]
      _ = Fintype.card (mckayWormaldConfigurationClass i) *
            ((4 * i.2.1.1) *
              ((4 * i.2.1.1 - 4) * (n * d - 4 - 1))) := by
        simp
  have hcollision :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
              (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
          ((4 * i.2.1.1) * (d * (n * d - 4 - 1))) := by
    have hterm : ∀ p : mckayWormaldConfigurationClass i,
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1} ≤
          Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
            (d * (n * d - 4 - 1)) := by
      intro p
      exact
        mckayWormaldDSwitchingForwardRawX3_p2p5_collision_card_le_mateCellScale
          p.1.1
    calc
      (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              (mckayWormaldDSwitchingForwardRawLabel z).p2.1 =
                (mckayWormaldDSwitchingForwardRawLabel z).p5.1}) ≤
          ∑ p : mckayWormaldConfigurationClass i,
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) *
              (d * (n * d - 4 - 1)) := by
        exact Finset.sum_le_sum (fun p hp => hterm p)
      _ = ∑ _p : mckayWormaldConfigurationClass i,
            (4 * i.2.1.1) * (d * (n * d - 4 - 1)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hendpoint p]
      _ = Fintype.card (mckayWormaldConfigurationClass i) *
            ((4 * i.2.1.1) * (d * (n * d - 4 - 1))) := by
        simp
  have hX1 :=
    mckayWormaldDSwitchingForwardRawX1_classAggregate_card_le i
  have hintersection :=
    mckayWormaldDSwitchingForwardRawX3_branch_intersection_classAggregate_le_endpoint_cube
      i hloop
  have hvalidP1P5 :=
    mckayWormaldDSwitchingForwardRawX3_p1p5_sixCell_classAggregate_ge_subtractions
      i hloop
  have hvalidP4P8 :=
    mckayWormaldDSwitchingForwardRawX3_p4p8_sixCell_classAggregate_ge_subtractions
      i hloop
  have hunion :=
    mckayWormaldDSwitchingForwardRawX3_sixCell_classAggregate_ge_branch_union i
  omega

/-- Inclusion--exclusion lower bound for the `X₂` class aggregate in a loop-free class with no
triple links: the sum of the four single-pair aggregates, minus `C * (8 δ d² M + 16 δ d⁴)` for
the six pairwise overlaps, where `C` is the class size and `M = n * d`. The four single-pair terms
are kept exact for the factorial-moment evaluation. -/
theorem mckayWormaldDSwitchingForwardRawX2_classAggregate_ge_actualBranches_sub_paperScale
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate i -
        Fintype.card (mckayWormaldConfigurationClass i) *
          (8 * i.2.1.1 * (d * d) * (n * d) +
            16 * i.2.1.1 * ((d * d) * (d * d))) ≤
      mckayWormaldDSwitchingForwardRawX2_classAggregate i := by
  have hraw :=
    mckayWormaldDSwitchingForwardRawX2_classAggregate_ge_actualBranches_sub_pairwise i
  have hpair :=
    mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate_le_productScale
      i hloop htriple
  have hsub :
      mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate i -
          Fintype.card (mckayWormaldConfigurationClass i) *
            (8 * i.2.1.1 * (d * d) * (n * d) +
              16 * i.2.1.1 * ((d * d) * (d * d))) ≤
        mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate i -
          mckayWormaldDSwitchingForwardRawX2_pairwiseIntersectionClassAggregate i := by
    omega
  exact hsub.trans hraw

/-- The `p1`--`p2` single-pair `X₂` aggregate written over the class as a sum over pairings and
double-link endpoints, with the exact second-point factor `n * d - 4 - 1`. -/
theorem mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate_eq_firstPointCarrier
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          Fintype.card
              {x : Fin n × Fin d //
                x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p.1.1 x.1 a.1.1 ≠ 0} *
            (n * d - 4 - 1) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p1p2_actualClassAggregate
  apply Finset.sum_congr rfl
  intro p hp
  simpa using
    (mckayWormaldDSwitchingForwardRawX2_p1p2_card_eq_firstPointCarrier p.1.1)

/-- The `p2`--`p4` single-pair `X₂` aggregate as a sum over pairings and double-link endpoints. -/
theorem mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate_eq_secondPointCarrier
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          Fintype.card
              {y : Fin n × Fin d //
                y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p.1.1 a.1.1 y.1 ≠ 0} *
            (n * d - 4 - 1) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p2p4_actualClassAggregate
  apply Finset.sum_congr rfl
  intro p hp
  simpa using
    (mckayWormaldDSwitchingForwardRawX2_p2p4_card_eq_secondPointCarrier p.1.1)

/-- The `p5`--`p6` single-pair `X₂` aggregate as a sum over pairings and double-link endpoints. -/
theorem mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate_eq_firstMateCarrier
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          Fintype.card
              {x : Fin n × Fin d //
                x ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p.1.1 (p.1.1.1 x).1
                    (p.1.1.1 a.1).1 ≠ 0} *
            (n * d - 4 - 1) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p5p6_actualClassAggregate
  apply Finset.sum_congr rfl
  intro p hp
  simpa using
    (mckayWormaldDSwitchingForwardRawX2_p5p6_card_eq_firstMateCarrier p.1.1)

/-- The `p6`--`p8` single-pair `X₂` aggregate as a sum over pairings and double-link endpoints. -/
theorem mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate_eq_secondMateCarrier
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate i =
      ∑ p : mckayWormaldConfigurationClass i,
        ∑ a : mckayWormaldDoubleLinkEndpoint p.1.1,
          Fintype.card
              {y : Fin n × Fin d //
                y ∉ mckayWormaldDSwitchingForwardForbiddenPoints a ∧
                  pairingCellMultiplicity p.1.1 (p.1.1.1 a.1).1
                    (p.1.1.1 y).1 ≠ 0} *
            (n * d - 4 - 1) := by
  unfold mckayWormaldDSwitchingForwardRawX2_p6p8_actualClassAggregate
  apply Finset.sum_congr rfl
  intro p hp
  simpa using
    (mckayWormaldDSwitchingForwardRawX2_p6p8_card_eq_secondMateCarrier p.1.1)

end
end
end Games.FeigeKilian
