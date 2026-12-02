import Games.FeigeKilian.McKayWormald.Reverse.Y234PaperScale

/-!
# McKay--Wormald: upper bound on an adjacent class ratio from the reverse switching

In the reverse double-link switching of McKay--Wormald Lemma 4.4, the valid reverse labels are
the complement of the bad choices `Y₁ ∪ Y₂ ∪ Y₃ ∪ Y₄` among the `M₂²` initial choices
(`M₂ = nd(d-1)`).  This file combines the exact complement count with the lower bound `L` on the
normalized `Y₂ ∪ Y₃ ∪ Y₄` aggregate from `Reverse.Y234PaperScale`: the class average `V / C` of
valid reverse labels is at most `M₂² - L M₂²`.  Dividing by the averaged forward count gives an
upper bound on the ratio of the sizes of the class `i` and the class with one fewer double link,
first for fixed `n` and then for all large `n` when `d(n) = o(√n)`.

## Main results
* `mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_reverseY234_signedEndpoint`: the finite
  upper bound.
* `mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_signedEndpoint`: the
  bound for all large `n`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped BigOperators

/-- The upper bound `(M₂² - L M₂²) / (F / |C_i|)` for the adjacent class ratio at class `i`, where
`L` is the lower bound for the normalized `Y₂ ∪ Y₃ ∪ Y₄` aggregate (main terms minus four error
terms of order `(d² + δ) / M₂`) and `F` is the averaged forward endpoint
`mckayWormaldDSwitching_cleanAveragedForwardEndpoint i`. -/
def mckayWormaldDSwitching_cleanReverseY234RatioEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  let M : ℝ := (n * d : ℕ)
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let L : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) +
      16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  (M2 ^ 2 - L * M2 ^ 2) /
    ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))

set_option maxHeartbeats 2400000 in
/-- The class average of valid reverse labels is at most `M₂² - L M₂²`: the lower bound `L` for
the `Y₂ ∪ Y₃ ∪ Y₄` aggregate inserted into the exact complement count.  All four error terms
remain explicit in `L`. -/
theorem mckayWormaldDSwitching_reverseY234_upperEndpoint_normalized
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hdelta : 0 < i.2.1.1)
    (hscaleRaw : d ^ 2 ≤ n)
    (hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hscaleY23 :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hM₄ :
      (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let C : ℝ := Fintype.card P
    let M : ℝ := (n * d : ℕ)
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
    let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let E3 : ℝ :=
      2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let L : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) - E2 +
        (2 * M2 ^ 2 / M ^ 3 - E3) +
        16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let V : ℕ :=
      ∑ q : P,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}
    (V : ℝ) / C ≤ M2 ^ 2 - L * M2 ^ 2 := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℝ := Fintype.card P
  let M : ℝ := (n * d : ℕ)
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let U : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let L : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) +
      16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let V : ℕ := ∑ q : P,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  change (V : ℝ) / C ≤ M2 ^ 2 - L * M2 ^ 2
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hpred
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hden : 0 < C * M2 ^ 2 := mul_pos hC (sq_pos_of_pos hM2)
  have hupperRaw :=
    mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y234_normalized
      i hpred
  dsimp only at hupperRaw
  have hupper : (V : ℝ) / C ≤ M2 ^ 2 - U / C := by
    simpa [V, U, C, P, M2] using hupperRaw
  have hunionRaw :=
    mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_with_y4
      i hn hn2 hd hparity hdelta hscaleRaw hscaleClean hscaleY23 hquad
      hdeltaN hBscale hloop htriple hpred hM₄
  dsimp only at hunionRaw
  have hunion : L ≤ U / (C * M2 ^ 2) := by
    simpa [L, U, C, P, R, M, M2, M3, E2, E3] using hunionRaw
  have hmul := (le_div_iff₀ hden).mp hunion
  have hUlower : L * M2 ^ 2 ≤ U / C := by
    apply (le_div_iff₀ hC).2
    calc
      L * M2 ^ 2 * C = L * (C * M2 ^ 2) := by ring
      _ ≤ U := hmul
  exact hupper.trans (sub_le_sub_left hUlower _)

/-- Any upper bound `U` on the class average of valid reverse labels gives the upper bound
`U / (F / |C_i|)` on the adjacent class ratio `|C_i| / |C_{i'}|`, where `F` is the averaged forward
endpoint and `i'` has one fewer double link.  This uses the exact class-ratio identity
`mckayWormaldDSwitching_classRatio_eq_reverseAverage_div_forwardAverage`. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_of_reverseAverageUpperBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (U : ℝ)
    (hupper :
      ((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤ U) :
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
      U /
        ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let V : ℕ := ∑ q : P,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let F : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let A₀ : ℕ := mckayWormaldDSwitching_cleanAveragedForwardEndpoint i
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) ≤ U /
        ((A₀ : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))
  have hCi : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hCp : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hpred
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA
  have hforward : A₀ ≤ F := by
    simpa [A₀, F, mckayWormaldDSwitching_cleanAveragedForwardEndpoint] using
      (mckayWormaldDSwitching_cleanForwardValidLabelAggregate_ge_averaged
        i hloop htriple)
  have hFnat : 0 < F := lt_of_lt_of_le hA₀ hforward
  have hFpos : (0 : ℝ) <
      (F : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact div_pos (by exact_mod_cast hFnat) hCi
  have hApos : (0 : ℝ) <
      (A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact div_pos (by exact_mod_cast hA₀) hCi
  have hforwardR :
      (A₀ : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        (F : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    apply (div_le_div_iff_of_pos_right hCi).2
    exact_mod_cast hforward
  have hupper' : (V : ℝ) / (C : ℝ) ≤ U := by
    exact hupper
  have hV : (0 : ℝ) ≤ (V : ℝ) / (C : ℝ) :=
    div_nonneg (by exact_mod_cast (Nat.zero_le V)) (le_of_lt hCp)
  have hU : 0 ≤ U := hV.trans hupper'
  have hstep1 :
      ((V : ℝ) / (C : ℝ)) /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
        U /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
    exact (div_le_div_iff_of_pos_right hFpos).2 hupper'
  have hstep2 :
      U /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
        U /
          ((A₀ : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :=
    div_le_div_of_nonneg_left hU hApos hforwardR
  have hratio := mckayWormaldDSwitching_classRatio_eq_reverseAverage_div_forwardAverage
    i hi hcard hpred hFnat
  rw [hratio]
  exact hstep1.trans hstep2

/-- Upper bound on the adjacent class ratio for fixed `n`: for a class with no loops, no triple
links and `δ > 0` double links, `|C_i| / |C_{i'}| ≤ (M₂² - L M₂²) / (F / |C_i|)`.  The numerator
comes from the `Y₂ ∪ Y₃ ∪ Y₄` lower bound and the denominator is the averaged forward
switching count. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_reverseY234_signedEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hdelta : 0 < i.2.1.1)
    (hscaleRaw : d ^ 2 ≤ n)
    (hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hscaleY23 :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (hM₄ :
      (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let M : ℝ := (n * d : ℕ)
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
    let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let E3 : ℝ :=
      2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let L : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) - E2 +
        (2 * M2 ^ 2 / M ^ 3 - E3) +
        16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card P : ℝ)) ≤
      (M2 ^ 2 - L * M2 ^ 2) /
        ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let M : ℝ := (n * d : ℕ)
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let L : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) +
      16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (Fintype.card P : ℝ)) ≤
    (M2 ^ 2 - L * M2 ^ 2) /
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))
  have hupperRaw :=
    mckayWormaldDSwitching_reverseY234_upperEndpoint_normalized
      i hn hn2 hd hparity hdelta hscaleRaw hscaleClean hscaleY23 hquad
      hdeltaN hBscale hloop htriple hpred hM₄
  dsimp only at hupperRaw
  have hupper :
      ((∑ q : P,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) /
        (Fintype.card P : ℝ) ≤ M2 ^ 2 - L * M2 ^ 2 := by
    exact hupperRaw
  exact mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_of_reverseAverageUpperBound
    i hdelta hcard hpred hloop htriple hA (M2 ^ 2 - L * M2 ^ 2) hupper

/-- For `d(n) = o(√n)` and all large `n`, every class index with no loops, no triple links and
`0 < δ ≤ mckayWormaldN2 n (d n)` has a nonempty class, and so does the class with one fewer
double link. -/
theorem mckayWormaldSelectors_eventually_reverseY234_class_cards_pos
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        0 < Fintype.card (mckayWormaldConfigurationClass i) ∧
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hrect] with n hrect
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  have hclassCurrent :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 (by omega) 0 (by omega)
  have hindexCurrent :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hcard :
      0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindexCurrent]
    exact hclassCurrent
  have hclassFixed :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0)) := by
    exact hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0
          (i.2.1.1 - 1) 0 =
        mckayWormaldClassIndexDoublePred i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex,
        mckayWormaldClassIndexDoublePred, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred,
          Nat.min_eq_left
            (show i.2.1.1 - 1 ≤ mckayWormaldN2 n (d n) by omega)]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred, hit]
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    rw [← hindex]
    exact hclassFixed
  exact ⟨hcard, hpred⟩

/-- For the class index `mckayWormaldFixedRectangleClassIndex` with no loops, `0 < b` double
links and no triple links, the averaged forward endpoint is positive whenever the class is
nonempty, `nd ≤ 2 r` and `2 c ≤ r`, where `r` is the switching residual and `c` the collision
coefficient. -/
lemma mckayWormald_fixedRectangle_cleanAveragedForwardEndpoint_pos_of_admissibility
    {n d b : ℕ}
    {hL : mckayWormaldN1 n d <
      Fintype.card (Fin n × Fin d) + 1}
    {hD : mckayWormaldN2 n d <
      Fintype.card (Fin n × Fin n) + 1}
    {hT : mckayWormaldN3 n d <
      Fintype.card (Fin n × Fin n) + 1}
    (hd : 2 ≤ d)
    (hb : b ≤ mckayWormaldN2 n d)
    (hpos : 0 < b)
    (hcard : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0)))
    (hN : n * d ≤
      2 * mckayWormaldDSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0))
    (hcollision : 2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
      mckayWormaldDSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0)) :
    0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint
      (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0) := by
  have hres :
      mckayWormaldDSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0) =
        n * d - 4 * b := by
    simp [mckayWormaldDSwitchingResidual,
      mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hb]
  have hcoord :
      (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1 = b := by
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hb]
  have hN' : n * d ≤ 2 * (n * d - 4 * b) := by
    rw [← hres]
    exact hN
  have hN'' :
      n * d ≤
        2 * (n * d -
          4 * (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1) := by
    rw [hcoord]
    exact hN'
  have hcap' :
      2 * (11 * d + 4 * d ^ 2) ≤ n * d - 4 * b := by
    rw [← hres]
    simpa [mckayWormaldDSwitchingCollisionCoefficient] using hcollision
  have hcap'' :
      2 * (11 * d + 4 * d ^ 2) ≤
        n * d -
          4 * (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1 := by
    rw [hcoord]
    exact hcap'
  have hhi :
      0 < (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1 := by
    rw [hcoord]
    exact hpos
  exact mckayWormaldDSwitching_cleanAveragedForwardEndpoint_pos
    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0)
    hhi hcard hd hN'' hcap''

/-- For `d(n) = o(√n)` and all large `n`, the averaged forward endpoint is positive for every class
index with no loops, no triple links and `0 < δ ≤ mckayWormaldN2 n (d n)`. -/
theorem mckayWormaldSelectors_eventually_reverseY234_forward_pos
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hselector :=
    mckayWormaldSelectors_eventually_fixedRectangle_admissible
      d hd hpar hdegree
  filter_upwards [hrect, hselector, hd] with n hrect hselector hdn
  rcases hrect with ⟨hLcard, hDcard, hTcard, hclasses⟩
  rcases hselector with ⟨hL, hD, hT, hconditions, htail⟩
  intro i hi hpos hiell hit
  have hclassCurrent :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            i.2.1.1 0)) := by
    have hclassCurrent' :=
      hclasses 0 (by omega) i.2.1.1 (by omega) 0 (by omega)
    simpa using hclassCurrent'
  have hclassPred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0)) := by
    have hclassPred' :=
      hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
    simpa using hclassPred'
  have hconditionsI :=
    hconditions 0 (by omega) i.2.1.1 hi 0 (by omega)
  rcases hconditionsI with
    ⟨hLres, hLN, hLC, hDres, hN, hDcollision, hTres, hTN⟩
  have hAFixed :=
    mckayWormald_fixedRectangle_cleanAveragedForwardEndpoint_pos_of_admissibility
      (hL := hL) (hD := hD) (hT := hT) (by omega) hi hpos
      hclassCurrent hN hDcollision
  have hindexCurrent :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  rw [← hindexCurrent]
  exact hAFixed

/-- Algebraic step: `8 (M₂ / C) M₄ ≤ 1536 δ² (d-2)(d-3)` implies
`M₄ / C ≤ 192 δ² nd(d-1)(d-2)(d-3) / (nd(d-1))²` when `M₂ = nd(d-1)`. -/
lemma mckayWormald_M4_div_C_le_of_factorial_correction
    {n d δ : ℕ} {C M2 : ℝ} {M4 : ℕ}
    (hC : 0 < C)
    (hM2 : 0 < M2)
    (hM2eq :
      M2 = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hfactorC :
      8 * (M2 / C) * (M4 : ℝ) ≤
        1536 * (δ : ℝ) ^ 2 * ((d : ℝ) - 2) * ((d : ℝ) - 3)) :
    (M4 : ℝ) / C ≤
      192 * (δ : ℝ) ^ 2 *
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 := by
  have hscaled :
      (M4 : ℝ) / C ≤
        (1536 * (δ : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3)) / (8 * M2) := by
    apply (le_div_iff₀ (by positivity : 0 < (8 : ℝ) * M2)).2
    have hleft :
        ((M4 : ℝ) / C) * (8 * M2) =
          8 * (M2 / C) * (M4 : ℝ) := by
      field_simp [ne_of_gt hC]
    rw [hleft]
    exact hfactorC
  calc
    (M4 : ℝ) / C ≤
        (1536 * (δ : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3)) / (8 * M2) := hscaled
    _ = 192 * (δ : ℝ) ^ 2 *
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 := by
      rw [hM2eq]
      have hprod :
          (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by
        rw [← hM2eq]
        exact ne_of_gt hM2
      field_simp [hprod]
      ring

/-- For `d(n) = o(√n)` and all large `n`, the normalized factorial moment `M₄ / C` satisfies the
bound required as hypothesis `hM₄` of the finite ratio theorem. -/
theorem mckayWormaldSelectors_eventually_reverseY234_M4_normalized
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let C : ℝ := Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i))
        let M4 : ℕ :=
          ∑ D : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkFiber
              (mckayWormaldClassIndexDoublePred i) D) *
              ∑ v : Fin n, D.degree v * (D.degree v - 1)
        (M4 : ℝ) / C ≤
          192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
              ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
            ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by
  have hside :=
    mckayWormaldSelectors_eventually_reverseY234_class_cards_pos
      d hd hpar hdegree
  have hfactor :=
    mckayWormaldSelectors_eventually_reverseY4_factorial_correction_le
      d hd hpar hdegree
  filter_upwards [hside, hfactor, hd, eventually_gt_atTop (0 : ℕ)] with
    n hside hfactor hdn hn
  intro i hi hpos hiell hit
  rcases hside i hi hpos hiell hit with ⟨_, hpred⟩
  have hfactorI := hfactor i hi hiell hit
  dsimp only at hfactorI
  dsimp only
  let C : ℝ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i))
  let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
  let M4 : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  change (M4 : ℝ) / C ≤
    192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
      ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
        ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
      ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2
  have hfactorC :
      8 * (M2 / C) * (M4 : ℝ) ≤
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3) := by
    rw [mckayWormaldDSwitchingOrderedSameCellPair_card] at hfactorI
    simpa only [C, M2, M4]
      using hfactorI
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hpred
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega : 0 < n)
      (by omega : 0 < d n)) (by omega : 0 < d n - 1))
  have hM2eq : M2 =
      (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    dsimp [M2]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d n)]
    ring
  exact mckayWormald_M4_div_C_le_of_factorial_correction
    hC hM2 hM2eq hfactorC

/-- The upper bound on the adjacent class ratio holds for all large `n` and every class index with
no loops, no triple links and `0 < δ ≤ mckayWormaldN2 n (d n)`, when `d(n) ≥ 4`, `n d(n)` is even
and `d(n) = o(√n)`.  The positivity and moment hypotheses of the finite theorem are discharged
from the same fixed rectangle of class indices. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_signedEndpoint
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let P := mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)
        let C : ℝ := Fintype.card P
        let M : ℝ := (n * d n : ℕ)
        let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
        let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
        let E2 : ℝ := 16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        let E3 : ℝ :=
          2000000000026 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        let L : ℝ :=
          M3 ^ 2 / (M * M2 ^ 2) - E2 +
            (2 * M2 ^ 2 / M ^ 3 - E3) +
            16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
            10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            2 * 10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / C) ≤
          (M2 ^ 2 - L * M2 ^ 2) /
            ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
  have hside :=
    mckayWormaldSelectors_eventually_reverseY3_regularEndpoint_sideConditions
      d hd hpar hdegree
  have hconditions :=
    mckayWormaldSelectors_eventually_reverseY234_class_cards_pos
      d hd hpar hdegree
  have hforward :=
    mckayWormaldSelectors_eventually_reverseY234_forward_pos
      d hd hpar hdegree
  have hM4event :=
    mckayWormaldSelectors_eventually_reverseY234_M4_normalized
      d hd hpar hdegree
  filter_upwards [hside, hconditions, hforward, hM4event, hd, hpar] with
    n hside hconditions hforward hM4event hdn hparn
  rcases hside with ⟨hn2, hquad, hBscale, hscaleAll⟩
  intro i hi hpos hiell hit
  have hscaleY23 := (hscaleAll i hi).1
  have hdeltaR := (hscaleAll i hi).2
  have hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d n * (d n + (d n + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d n) / 2) := by
    omega
  have hscaleRawR : (d n : ℝ) ^ 2 ≤ (n : ℝ) := by
    nlinarith [hquad]
  have hscaleRaw : d n ^ 2 ≤ n := by
    exact_mod_cast hscaleRawR
  have hdeltaNat : i.2.1.1 ≤ n := by
    exact_mod_cast hdeltaR
  have hdeltaNnat : i.2.1.1 - 1 ≤ n := by
    exact (Nat.sub_le i.2.1.1 1).trans hdeltaNat
  have hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hdeltaNnat
  rcases hconditions i hi hpos hiell hit with ⟨hcard, hpred⟩
  have hA := hforward i hi hpos hiell hit
  have hM₄ := hM4event i hi hpos hiell hit
  dsimp only at hM₄
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℝ := Fintype.card P
  let M : ℝ := (n * d n : ℕ)
  let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
  let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
  let E2 : ℝ := 16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let L : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) +
      16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      2 * 10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / C) ≤
    (M2 ^ 2 - L * M2 ^ 2) /
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))
  have hfinite :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_reverseY234_signedEndpoint
      i (by omega) hn2 hdn hparn hpos hscaleRaw hscaleClean hscaleY23
      hquad hdeltaN hBscale hiell hit hcard hpred hA hM₄
  dsimp only at hfinite
  exact hfinite

end
end
end Games.FeigeKilian
