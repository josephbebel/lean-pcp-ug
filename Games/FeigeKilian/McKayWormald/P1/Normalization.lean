import Games.FeigeKilian.McKayWormald.P1.ErrorScale

/-!
# McKay--Wormald: normalizing the signed `P₁` class-ratio inequality

This file divides the class-ratio inequality of Lemma 4.4 of McKay--Wormald by its positive
leading scales: the forward bound by `4 δ (n d)²` and the reverse bound by `(n d (d - 1))²`. The
result is written with two relative corrections, `mckayWormaldP1ForwardRelativeCorrection` and
`mckayWormaldP1ReverseRelativeCorrection`, which remain signed. Their asymptotic comparison with
the paper's `M₃` expression is done elsewhere.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- The relative correction of the forward lower bound with factorial-moment bound `L`: one minus
the ratio of `4 δ (n d - 4 δ)² - 44 δ d (n d - 4 δ) - 4 d (n d) (4 δ d - 2 (L + 2 δ))` to its
leading scale `4 δ (n d)²`. -/
def mckayWormaldP1ForwardRelativeCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (L : ℝ) : ℝ :=
  1 -
    (4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d : ℝ) -
            2 * (L + 2 * (i.2.1.1 : ℝ)))) /
      (4 * (i.2.1.1 : ℝ) * ((n * d : ℕ) : ℝ) ^ 2)

/-- The relative correction of the reverse upper bound (with the `Y₄` factorial correction): one
minus the ratio of `M₀ - (4T - 4B - 1536 (δ - 1)² (d - 2)(d - 3) - 4R²)` to its leading scale
`M₀ = (n d (d - 1))²`. -/
def mckayWormaldP1ReverseRelativeCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  1 -
    ((M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)) /
      (M₀ : ℝ)

set_option maxHeartbeats 2400000 in
/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links,
`(|class i| / |class (i with δ - 1)|) (1 - forward correction)` is at most
`(M₀ / (4 δ (n d)²)) (1 - reverse correction)`. This is
`mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_mul_normalizedP1ProfileEndpoint_le_sharpY4_signed`
divided by the positive leading scales. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_normalizedP1ProfileEndpoint_le_sharpY4_signed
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
        let P : ℝ :=
          (2 * (i.2.1.1 : ℝ) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
              ((d n).descFactorial 3 : ℕ) *
              ∑ j ∈ Finset.range i.2.1.1,
                mckayWormaldLemma35S n (d n) i.2.1.1 j +
            8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
              mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
            2 * (d n : ℝ) *
              (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
        let U : ℝ := (n : ℝ) * P
        let L : ℝ := (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) - U / 2
        let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i))
        let M₀ : ℕ := (n * d n * (d n - 1)) ^ 2
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (C : ℝ)) *
          (1 - mckayWormaldP1ForwardRelativeCorrection i L) ≤
          ((M₀ : ℝ) /
              (4 * (i.2.1.1 : ℝ) * ((n * d n : ℕ) : ℝ) ^ 2)) *
            (1 - mckayWormaldP1ReverseRelativeCorrection i)
        := by
  have hrawEvent :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_mul_normalizedP1ProfileEndpoint_le_sharpY4_signed
      d hd hpar hdegree
  filter_upwards [hrawEvent, hd, eventually_gt_atTop (0 : ℕ)] with
    n hrawEvent hdn hn
  intro i hi hpos hiell hit
  dsimp only
  let P : ℝ :=
    (2 * (i.2.1.1 : ℝ) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
        ((d n).descFactorial 3 : ℕ) *
        ∑ j ∈ Finset.range i.2.1.1,
          mckayWormaldLemma35S n (d n) i.2.1.1 j +
      8 * (i.2.1.1 : ℝ) * (d n : ℝ) *
        mckayWormaldLemma35SelectorBaseError n (d n) / (n : ℝ) +
      2 * (d n : ℝ) *
        (8 * (i.2.1.1 : ℝ) / (n : ℝ)) ^ 2
  let U : ℝ := (n : ℝ) * P
  let L : ℝ := (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) - U / 2
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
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
  let D₀ : ℝ :=
    4 * (i.2.1.1 : ℝ) *
          (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
          (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d n : ℝ) * (n * d n : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
            2 * (L + 2 * (i.2.1.1 : ℝ)))
  let U₀ : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)
  let scale : ℝ :=
    4 * (i.2.1.1 : ℝ) * ((n * d n : ℕ) : ℝ) ^ 2
  have hδR : (0 : ℝ) < (i.2.1.1 : ℝ) := by
    exact_mod_cast hpos
  have hndNat : 0 < n * d n :=
    Nat.mul_pos hn (by omega)
  have hndR : (0 : ℝ) < ((n * d n : ℕ) : ℝ) := by
    exact_mod_cast hndNat
  have hM2Nat : 0 < n * d n * (d n - 1) := by
    apply Nat.mul_pos hndNat
    omega
  have hM2R : (0 : ℝ) < ((n * d n * (d n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hM2Nat
  have hscale : 0 < scale := by
    dsimp [scale]
    positivity
  have hM0 : 0 < (M₀ : ℝ) := by
    dsimp [M₀]
    positivity
  have hforwardCorrection :
      mckayWormaldP1ForwardRelativeCorrection i L =
        1 - D₀ / scale := by
    simp [mckayWormaldP1ForwardRelativeCorrection, D₀, scale]
  have hreverseCorrection :
      mckayWormaldP1ReverseRelativeCorrection i =
        1 - U₀ / (M₀ : ℝ) := by
    simp [mckayWormaldP1ReverseRelativeCorrection, T, B, R, M₀, U₀]
  have hraw := hrawEvent i hi hpos hiell hit
  dsimp only at hraw
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) * D₀ ≤ U₀ at hraw
  rw [hforwardCorrection, hreverseCorrection]
  have hdiv :
      (((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (C : ℝ)) * D₀) / scale ≤ U₀ / scale := by
    exact div_le_div_of_nonneg_right hraw hscale.le
  calc
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (C : ℝ)) * (1 - (1 - D₀ / scale)) =
        (((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (C : ℝ)) * D₀) / scale := by
          rw [sub_sub_cancel]
          ring
    _ ≤ U₀ / scale := hdiv
    _ = ((M₀ : ℝ) / scale) * (1 - (1 - U₀ / (M₀ : ℝ))) := by
          rw [sub_sub_cancel]
          field_simp [ne_of_gt hscale, ne_of_gt hM0]

end
end
end Games.FeigeKilian
