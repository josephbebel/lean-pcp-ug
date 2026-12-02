import Games.FeigeKilian.McKayWormald.Reverse.Y4Lower

/-!
# McKay–Wormald: the lower factorial moment in the forward switching bound

Part of Lemma 4.4 of McKay–Wormald. Write `δ` for the number of double links of a class `i` with
no loops and no triple links, and `L` for a lower bound on the class average of
`∑_v δ_v (δ_v - 1)`, where `δ_v` is the number of double links at cell `v`. The average number of
forward `d`-switchings out of the class is then at least

  `4δ (nd - 4δ)² - 44 δ d (nd - 4δ) - 4 d · nd · (4 δ d - 2 (L + 2δ))`.

The file proves this for fixed `n, d`, then eventually in `n` for degree sequences with
`d = o(√n)`, with `L` the lower estimate from Lemma 3.5, and substitutes it into the bound on the
ratio `|C_i| / |C_i'|` of class sizes, where `i'` has one double link fewer.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- For a nonempty class `i` with no loops, no triple links and a positive averaged forward
`d`-switching count, if `L` is at most the class average of
`∑_v δ_v (δ_v - 1)`, then the averaged forward `d`-switching count divided by `|C_i|` is at least
`4δ (nd - 4δ)² - 44 δ d (nd - 4δ) - 4 d · nd · (4 δ d - 2 (L + 2δ))`, where `δ` is the number of
double links of the class. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_lowerFactorialMoment
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (L : ℝ)
    (hL :
      L ≤ ((↑(∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))) :
    4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d : ℝ) - 2 * (L + 2 * (i.2.1.1 : ℝ))) ≤
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
  have hidentity :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_div_card_eq_factorialMoment
      i hloop htriple hcard hA
  rw [hidentity]
  have hbracket :
      4 * (i.2.1.1 : ℝ) * (d : ℝ) -
          2 * (((↑(∑ p : mckayWormaldConfigurationClass i,
            ∑ v : Fin n,
              mckayWormaldDoubleLinkCellDegree p.1.1 v *
                (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) +
            2 * (i.2.1.1 : ℝ)) ≤
        4 * (i.2.1.1 : ℝ) * (d : ℝ) -
          2 * (L + 2 * (i.2.1.1 : ℝ)) := by
    linarith
  have hcoef : 0 ≤ 4 * (d : ℝ) * (n * d : ℝ) := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hbracket hcoef
  exact sub_le_sub_left hmul _

/-- For degree sequences with `4 ≤ d n`, `n · d n` even and `d = o(√n)`: eventually in `n`, every
class `i` with no loops, no triple links and `0 < δ ≤ N₂` double links satisfies the bound of
`mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_lowerFactorialMoment` with `L` the
Lemma 3.5 lower estimate
`∑_v ∑_{r ≤ δ} (|C_i(v, 0)| / |C_i|) Q(r) (1 - E(r)) r (r - 1)`. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_lowerFactorialMoment_of_simpleRegularGraph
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
        let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
        let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
        let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
        let L : ℝ :=
          ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              q r * (1 - E r) * (r * (r - 1) : ℝ)
        4 * (i.2.1.1 : ℝ) *
              (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
            11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
            4 * (d n : ℝ) * (n * d n : ℝ) *
              (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
                2 * (L + 2 * (i.2.1.1 : ℝ))) ≤
          ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) / C := by
  have hmoment :=
    mckayWormaldSelectors_eventually_normalizedDoubleLinkDegreeFactorial_sum_ge_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hforward :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hmoment, hrect, hforward, hd, hpar,
      eventually_gt_atTop (0 : ℕ)] with
    n hmoment hrect hforward hdn hpar' hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  dsimp only
  let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let L : ℝ :=
    ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
        q r * (1 - E r) * (r * (r - 1) : ℝ)
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hA :
      0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i :=
    hforward i hi hpos hiell hit
  have hmoment' :
      L ≤ ((↑(∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
    simpa only [q, E, C, L] using hmoment i hi hiell hit
  exact mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_lowerFactorialMoment
    i hiell hit hclass hA L hmoment'

/-- For a class `i` with no loops, no triple links and `δ > 0` double links, let `D₀` be the
expression in `L` from
`mckayWormaldDSwitching_cleanAveragedForwardEndpoint_ge_of_lowerFactorialMoment`. If `D₀` is a
lower bound for the averaged forward switching count over `|C_i|`, then
`(|C_i| / |C_i'|) · D₀ ≤ M₀ - (4T - 4B - 8 (A / |C_i'|) M₄ - 4R²)`, where `i'` has one double link
fewer and the remaining quantities are the reverse-switching terms named in the statement. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_mul_lowerEndpoint_le_rawY4_signed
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
    (L : ℝ)
    (hD :
      4 * (i.2.1.1 : ℝ) *
            (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
          11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
            (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
          4 * (d : ℝ) * (n * d : ℝ) *
            (4 * (i.2.1.1 : ℝ) * (d : ℝ) -
              2 * (L + 2 * (i.2.1.1 : ℝ))) ≤
        ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :
    let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
    let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
    let B : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M₄ : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let M₀ : ℕ := (n * d * (d - 1)) ^ 2
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (C : ℝ)) *
      (4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d : ℝ) -
            2 * (L + 2 * (i.2.1.1 : ℝ)))) ≤
      ((M₀ : ℝ) -
        (4 * (T : ℝ) - 4 * (B : ℝ) -
          8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
          4 * (R : ℝ) ^ 2)) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) *
        (n * d * (d - 1))
  let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M₄ : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  let A₀ : ℕ := mckayWormaldDSwitching_cleanAveragedForwardEndpoint i
  let D₀ : ℝ :=
    4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d : ℝ) -
            2 * (L + 2 * (i.2.1.1 : ℝ)))
  let U : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
        4 * (R : ℝ) ^ 2)
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) * D₀ ≤ U
  have hCi : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hCp : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hpred
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA
  have hApos : (0 : ℝ) <
      (A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact div_pos (by exact_mod_cast hA₀) hCi
  have hD' : D₀ ≤
      (A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    change D₀ ≤
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)
    exact hD
  have hratio :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_sharpY4_signed
      i hi hcard hpred hloop htriple hA
  dsimp only at hratio
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) ≤
    U /
      ((A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) at hratio
  have hratio_nonneg : (0 : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (C : ℝ) := by
    exact div_nonneg (Nat.cast_nonneg _) hCp.le
  have hDmul :
      ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (C : ℝ)) * D₀ ≤
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (C : ℝ)) *
          ((A₀ : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :=
    mul_le_mul_of_nonneg_left hD' hratio_nonneg
  have hratio_mul :
      ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (C : ℝ)) *
          ((A₀ : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤ U :=
    (le_div_iff₀ hApos).mp hratio
  exact hDmul.trans hratio_mul

/-- For degree sequences with `4 ≤ d n`, `n · d n` even and `d = o(√n)`: eventually in `n`, every
class `i` with no loops, no triple links and `0 < δ ≤ N₂` double links satisfies
`(|C_i| / |C_i'|) · D₀ ≤ M₀ - (4T - 4B - 1536 (δ - 1)² (d - 2)(d - 3) - 4R²)`, with `D₀` built
from the Lemma 3.5 lower estimate `L`. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_mul_lowerFactorialEndpoint_le_sharpY4_signed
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
        let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
        let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
        let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i))
        let L : ℝ :=
          ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
                (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
              q r * (1 - E r) * (r * (r - 1) : ℝ)
        let T : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2) *
          (n * d n * (d n - 1))
        let B : ℕ :=
          n * d n * (d n - 1) * (d n * (d n - 1)) +
            8 * (n * d n * (d n - 1)) * (d n) ^ 2 +
            2 * (2 * i.1.1) * (d n * (d n - 1)) *
              (n * d n * (d n - 1)) +
            6 * (2 * i.1.1) * (d n) * (n * d n * (d n - 1)) +
            8 * (i.2.1.1 - 1) *
              (n * d n * (d n - 1))
        let R : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2)
        let M₀ : ℕ := (n * d n * (d n - 1)) ^ 2
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (C : ℝ)) *
          (4 * (i.2.1.1 : ℝ) *
              (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
            11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
            4 * (d n : ℝ) * (n * d n : ℝ) *
              (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
                2 * (L + 2 * (i.2.1.1 : ℝ)))) ≤
          (M₀ : ℝ) -
            (4 * (T : ℝ) - 4 * (B : ℝ) -
              1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
                ((d n : ℝ) - 2) * ((d n : ℝ) - 3) -
              4 * (R : ℝ) ^ 2) := by
  have hendpoint :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_lowerFactorialMoment_of_simpleRegularGraph
      d hd hpar hdegree
  have hfactor :=
    mckayWormaldSelectors_eventually_reverseY4_factorial_correction_le
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hforward :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hendpoint, hfactor, hrect, hforward,
      eventually_gt_atTop (0 : ℕ)] with
    n hendpoint hfactor hrect hforward hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  dsimp only
  let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
  let L : ℝ :=
    ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        q r * (1 - E r) * (r * (r - 1) : ℝ)
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2) *
    (n * d n * (d n - 1))
  let B : ℕ :=
    n * d n * (d n - 1) * (d n * (d n - 1)) +
      8 * (n * d n * (d n - 1)) * (d n) ^ 2 +
      2 * (2 * i.1.1) * (d n * (d n - 1)) *
        (n * d n * (d n - 1)) +
      6 * (2 * i.1.1) * (d n) * (n * d n * (d n - 1)) +
      8 * (i.2.1.1 - 1) *
        (n * d n * (d n - 1))
  let A : ℕ := Fintype.card
    (mckayWormaldDSwitchingOrderedSameCellPair n (d n))
  let M₄ : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2)
  let M₀ : ℕ := (n * d n * (d n - 1)) ^ 2
  let A₀ : ℕ := mckayWormaldDSwitching_cleanAveragedForwardEndpoint i
  let D₀ : ℝ :=
    4 * (i.2.1.1 : ℝ) *
          (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
          (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d n : ℝ) * (n * d n : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
            2 * (L + 2 * (i.2.1.1 : ℝ)))
  let Uraw : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
        4 * (R : ℝ) ^ 2)
  let U : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    have hclassFixed :
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0
              i.2.1.1 0)) := by
      exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
    have hindex :
        mckayWormaldFixedRectangleClassIndex hL hD hT 0
            i.2.1.1 0 = i := by
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hiell]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, hit]
    rw [← hindex]
    exact hclassFixed
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    have hpredBound :
        ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℕ) ≤
          mckayWormaldN2 n (d n) := by
      simp only [mckayWormaldClassIndexDoublePred]
      omega
    have hpredell :
        ((mckayWormaldClassIndexDoublePred i).1.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hiell
    have hpredtriple :
        ((mckayWormaldClassIndexDoublePred i).2.2.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hit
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
    rw [← hindex]
    exact hclassFixed
  have hA :
      0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i :=
    hforward i hi hpos hiell hit
  have hD : D₀ ≤
      (A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    have h := hendpoint i hi hpos hiell hit
    dsimp only at h
    change D₀ ≤
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) at h
    exact h
  have hraw :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_mul_lowerEndpoint_le_rawY4_signed
      i hpos hcard hpred hiell hit hA L hD
  dsimp only at hraw
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) * D₀ ≤ Uraw at hraw
  have hfactor' := hfactor i hi hiell hit
  dsimp only at hfactor'
  change 8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) ≤
    1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
      ((d n : ℝ) - 2) * ((d n : ℝ) - 3) at hfactor'
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) * D₀ ≤ U
  calc
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (C : ℝ)) * D₀ ≤ Uraw := hraw
    _ ≤ U := by linarith

end
end
end Games.FeigeKilian
