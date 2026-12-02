import Grassmann.Affine.PrimeField.PolynomialBridge
import Mathlib.Analysis.Real.Sqrt

/-!
# Prime-field robust Reed–Muller soundness

Robust soundness of the `(d+1)`-fold finite-difference test over `ZMod p` for `d < p`: if the
test rejects `f : (ZMod p)ⁿ → ZMod p` with probability at most `δ`, then `f` is close to a
polynomial of total degree `≤ d`. It combines the robust finite-difference induction (structure
`RobustSoundness`, built degree by degree from the distance of the degree-`≤ d` code) with the
polynomial representation `zmodPrimeDegreeLEPolynomialBridge`.

Two versions of the induction are given. `zmodPrimeRobustSoundness` uses threshold `1` at every
step. `zmodPrimePaperRobustSoundness` uses threshold `√δ` at each step, and its error bound tends
to zero with the rejection probability (`zmodPrimePaperRobustSoundness_errorBound_tendsto_zero`).
The Reed–Muller forms are `zmodPrimeRobustReedMullerSoundness` and
`zmodPrimePaperRobustReedMullerSoundness`.
-/

namespace Grassmann.Affine

open scoped Topology

noncomputable section

namespace FiniteDifference

/-- For `d < p`, `d / |ZMod p| < 1`, so the Schwartz–Zippel agreement bound `d / p` is
nontrivial. -/
theorem zmod_degree_div_card_lt_one
    {p d : ℕ} [Fact p.Prime] (hd : d < p) :
    (d : ℝ) / (Fintype.card (ZMod p) : ℝ) < 1 := by
  rw [ZMod.card]
  have hp_pos_nat : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pos_nat
  have hd_real : (d : ℝ) < p := by exact_mod_cast hd
  rw [div_lt_iff₀ hp_pos]
  simpa using hd_real

/-- For `d < p`, the distance of the degree-`≤ d` finite-difference code on `(ZMod p)ⁿ`
(`DegreeLECodeDistance`), from the polynomial representation and Schwartz–Zippel. -/
def zmodPrimeDegreeLECodeDistance
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    DegreeLECodeDistance (Fin n → ZMod p) (ZMod p) d :=
  DegreeLEPolynomialBridge.degreeLECodeDistance
    (zmodPrimeDegreeLEPolynomialBridge p n d hd)
    (zmod_degree_div_card_lt_one (p := p) (d := d) hd)

namespace DegreeLECodeDistance

/-- The cocycle exactification error bound is nonnegative for nonnegative input. -/
theorem cocycleErrorBound_nonneg
    {V K : Type*} [Fintype V] [AddCommGroup V] [Ring K] {d : ℕ}
    (D : DegreeLECodeDistance V K d) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    0 ≤ D.cocycleErrorBound ζ := by
  unfold cocycleErrorBound
  by_cases hsmall : 6 * (ζ / D.distanceLower) < 1
  · rw [ite_eq_left hsmall]
    have hdiv : 0 ≤ ζ / D.distanceLower :=
      div_nonneg hζ (le_of_lt D.distanceLower_pos)
    nlinarith
  · rw [ite_eq_right hsmall]
    norm_num

/-- The cocycle exactification error `D.cocycleErrorBound ζ` tends to zero as `ζ → 0`. -/
theorem cocycleErrorBound_tendsto_zero
    {V K : Type*} [Fintype V] [AddCommGroup V] [Ring K] {d : ℕ}
    (D : DegreeLECodeDistance V K d) :
    Filter.Tendsto (fun ζ : ℝ => D.cocycleErrorBound ζ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hlinear :
      Filter.Tendsto
        (fun ζ : ℝ => 3 * (ζ / D.distanceLower)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hid : Filter.Tendsto (fun ζ : ℝ => ζ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      Filter.tendsto_id
    have hdiv :
        Filter.Tendsto
          (fun ζ : ℝ => ζ / D.distanceLower) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hmul :=
        Filter.Tendsto.mul_const D.distanceLower⁻¹ hid
      simpa [div_eq_mul_inv] using hmul
    simpa using Filter.Tendsto.const_mul (3 : ℝ) hdiv
  have hsmall :
      ∀ᶠ ζ : ℝ in 𝓝 (0 : ℝ), 6 * (ζ / D.distanceLower) < 1 := by
    have htend :
        Filter.Tendsto
          (fun ζ : ℝ => 6 * (ζ / D.distanceLower)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hid : Filter.Tendsto (fun ζ : ℝ => ζ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        Filter.tendsto_id
      have hdiv :
          Filter.Tendsto
            (fun ζ : ℝ => ζ / D.distanceLower) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hmul :=
          Filter.Tendsto.mul_const D.distanceLower⁻¹ hid
        simpa [div_eq_mul_inv] using hmul
      simpa using Filter.Tendsto.const_mul (6 : ℝ) hdiv
    exact htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have heq :
      (fun ζ : ℝ => D.cocycleErrorBound ζ) =ᶠ[𝓝 (0 : ℝ)]
        (fun ζ : ℝ => 3 * (ζ / D.distanceLower)) := by
    filter_upwards [hsmall] with ζ hζ
    simp [DegreeLECodeDistance.cocycleErrorBound, hζ]
  exact hlinear.congr' heq.symm

end DegreeLECodeDistance

/--
A robust soundness bound for degree `d` together with nonnegativity of its error bound at `1`,
which the induction step with threshold `1` requires.
-/
structure RobustSoundnessWithOneNonneg
    (V K : Type*) [Fintype V] [AddCommGroup V] [Ring K] (d : ℕ) where
  soundness : RobustSoundness V K d
  errorBound_one_nonneg : 0 ≤ soundness.errorBound 1

/--
Robust finite-difference soundness over `ZMod p` for `d < p`, built by induction on `d` with
threshold `1` at every step, together with nonnegativity of its error bound at `1`.
-/
def zmodPrimeRobustSoundnessWithOneNonneg
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    RobustSoundnessWithOneNonneg (Fin n → ZMod p) (ZMod p) d := by
  induction d with
  | zero =>
      refine ⟨robustSoundnessZero, ?_⟩
      change 0 ≤ (1 : ℝ)
      norm_num
  | succ d ih =>
      have hd' : d < p := Nat.lt_trans (Nat.lt_succ_self d) hd
      let prev := ih hd'
      let D := zmodPrimeDegreeLECodeDistance p n d hd'
      refine
        ⟨robustSoundnessSucc prev.soundness D 1 zero_lt_one
          prev.errorBound_one_nonneg, ?_⟩
      have hbase : 0 ≤ prev.soundness.errorBound 1 + (1 : ℝ) / 1 := by
        nlinarith [prev.errorBound_one_nonneg]
      have harg :
          0 ≤ 3 * (prev.soundness.errorBound 1 + (1 : ℝ) / 1) := by
        nlinarith
      have hcoc :
          0 ≤ D.cocycleErrorBound
              (3 * (prev.soundness.errorBound 1 + (1 : ℝ) / 1)) :=
        DegreeLECodeDistance.cocycleErrorBound_nonneg D harg
      dsimp [robustSoundnessSucc, robustSoundnessSuccError]
      nlinarith

/-- Robust finite-difference soundness over `ZMod p` for `d < p`, with threshold `1` at every
induction step. -/
def zmodPrimeRobustSoundness
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    RobustSoundness (Fin n → ZMod p) (ZMod p) d :=
  (zmodPrimeRobustSoundnessWithOneNonneg p n d hd).soundness

/-- The threshold `√δ` of the induction step, replaced by `1` when `δ ≤ 0`. -/
def positiveSqrtThreshold (δ : ℝ) : ℝ :=
  if 0 < δ then √δ else 1

/-- The `√δ` induction threshold is always positive. -/
theorem positiveSqrtThreshold_pos (δ : ℝ) :
    0 < positiveSqrtThreshold δ := by
  unfold positiveSqrtThreshold
  by_cases hδ : 0 < δ
  · rw [ite_eq_left hδ]
    exact Real.sqrt_pos.mpr hδ
  · rw [ite_eq_right hδ]
    norm_num

/-- The error bound of the induction step with threshold `√δ`: for `δ > 0`,
`B(√δ) + √δ + cocycleError(3(B(√δ) + √δ))`, with `B` the previous error bound; `0` for
`δ ≤ 0`. -/
def robustSoundnessSqrtSuccError
    {V K : Type*} [Fintype V] [AddCommGroup V] [Ring K] {d : ℕ}
    (R : RobustSoundness V K d) (D : DegreeLECodeDistance V K d) (δ : ℝ) : ℝ :=
  if 0 < δ then
    (R.errorBound √δ + √δ) +
      D.cocycleErrorBound (3 * (R.errorBound √δ + √δ))
  else
    0

/--
If the previous robust-soundness error `B(δ)` tends to zero as `δ → 0⁺`, then so does the
successor error `B(√δ) + √δ + cocycleError(3(B(√δ) + √δ))`.
-/
theorem robustSoundnessSqrtSuccError_tendsto_zero
    {V K : Type*} [Fintype V] [AddCommGroup V] [Ring K] {d : ℕ}
    (R : RobustSoundness V K d) (D : DegreeLECodeDistance V K d)
    (hR : Filter.Tendsto (fun δ : ℝ => R.errorBound δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    Filter.Tendsto (fun δ : ℝ => robustSoundnessSqrtSuccError R D δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hsqrt_nhds :
      Filter.Tendsto (fun δ : ℝ => √δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using
      ((Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  have hsqrt_pos :
      Filter.Tendsto (fun δ : ℝ => √δ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact hsqrt_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Real.sqrt_pos.mpr hδ
  have hprev :
      Filter.Tendsto (fun δ : ℝ => R.errorBound √δ)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hR.comp hsqrt_pos
  have hsum :
      Filter.Tendsto (fun δ : ℝ => R.errorBound √δ + √δ)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hprev.add hsqrt_nhds
  have harg :
      Filter.Tendsto (fun δ : ℝ => 3 * (R.errorBound √δ + √δ))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using Filter.Tendsto.const_mul (3 : ℝ) hsum
  have hcoc :
      Filter.Tendsto
        (fun δ : ℝ => D.cocycleErrorBound (3 * (R.errorBound √δ + √δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (DegreeLECodeDistance.cocycleErrorBound_tendsto_zero D).comp harg
  have hmain :
      Filter.Tendsto
        (fun δ : ℝ =>
          (R.errorBound √δ + √δ) +
            D.cocycleErrorBound (3 * (R.errorBound √δ + √δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hsum.add hcoc
  have heq :
      (fun δ : ℝ => robustSoundnessSqrtSuccError R D δ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ : ℝ =>
          (R.errorBound √δ + √δ) +
            D.cocycleErrorBound (3 * (R.errorBound √δ + √δ))) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    simp [robustSoundnessSqrtSuccError, hδpos]
  exact hmain.congr' heq.symm

/--
A robust soundness bound whose error bound is nonnegative at every nonnegative argument, as the
induction step with threshold `√δ` requires.
-/
structure RobustSoundnessWithNonneg
    (V K : Type*) [Fintype V] [AddCommGroup V] [Ring K] (d : ℕ) where
  soundness : RobustSoundness V K d
  errorBound_nonneg : ∀ {δ : ℝ}, 0 ≤ δ → 0 ≤ soundness.errorBound δ

/--
Robust finite-difference soundness over `ZMod p` for `d < p` with threshold `√δ`, together with
nonnegativity of its error bound. The step from degree `d` to `d + 1` uses threshold `√δ` when
`δ > 0`. When `δ ≤ 0` the rejection probability is `0`, so `f` itself has finite-difference
degree `≤ d + 1` and the error bound is `0`.
-/
def zmodPrimePaperRobustSoundnessWithNonneg
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    RobustSoundnessWithNonneg (Fin n → ZMod p) (ZMod p) d := by
  induction d with
  | zero =>
      refine ⟨robustSoundnessZero, ?_⟩
      intro δ hδ
      change 0 ≤ δ
      exact hδ
  | succ d ih =>
      have hd' : d < p := Nat.lt_trans (Nat.lt_succ_self d) hd
      let prev := ih hd'
      let D := zmodPrimeDegreeLECodeDistance p n d hd'
      let stepError : ℝ → ℝ := fun δ =>
        robustSoundnessSqrtSuccError prev.soundness D δ
      refine
        ⟨{ errorBound := stepError
           close_of_reject_le := ?_ }, ?_⟩
      · intro f δ hreject
        by_cases hδ : 0 < δ
        · have hτ : 0 < √δ := Real.sqrt_pos.mpr hδ
          have hRτ : 0 ≤ prev.soundness.errorBound √δ :=
            prev.errorBound_nonneg (Real.sqrt_nonneg δ)
          simpa [stepError, robustSoundnessSqrtSuccError, hδ] using
            exists_degreeLE_succ_close_of_fullDerivativeReject_succ_le
              prev.soundness D f hτ hRτ hreject
        · have hδle : δ ≤ 0 := le_of_not_gt hδ
          have hreject_zero :
              Probability.eventProb (fullDerivativeReject (d := d + 1) f) = 0 := by
            exact le_antisymm (hreject.trans hδle) (Probability.eventProb_nonneg _)
          have hdeg : DegreeLE (d + 1) f :=
            (fullDerivativeReject_eventProb_eq_zero_iff_degreeLE
              (d := d + 1) (f := f)).1 hreject_zero
          refine ⟨f, hdeg, ?_⟩
          simp [stepError, robustSoundnessSqrtSuccError, hδ]
      · intro δ hδ_nonneg
        by_cases hδ : 0 < δ
        · have hprev : 0 ≤ prev.soundness.errorBound √δ :=
            prev.errorBound_nonneg (Real.sqrt_nonneg δ)
          have hsqrt_nonneg : 0 ≤ √δ := Real.sqrt_nonneg δ
          have hsum :
              0 ≤ prev.soundness.errorBound √δ + √δ := by
            nlinarith
          have hcoc :
              0 ≤ D.cocycleErrorBound
                  (3 * (prev.soundness.errorBound √δ + √δ)) :=
            DegreeLECodeDistance.cocycleErrorBound_nonneg D (by nlinarith)
          dsimp [stepError]
          simp [robustSoundnessSqrtSuccError, hδ]
          nlinarith
        · dsimp [stepError]
          simp [robustSoundnessSqrtSuccError, hδ]

/-- Prime-field robust finite-difference soundness with the `√δ` induction threshold. -/
def zmodPrimePaperRobustSoundness
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    RobustSoundness (Fin n → ZMod p) (ZMod p) d :=
  (zmodPrimePaperRobustSoundnessWithNonneg p n d hd).soundness

/--
The error bound of `zmodPrimePaperRobustSoundness` tends to zero as the rejection probability
`δ → 0⁺`.
-/
theorem zmodPrimePaperRobustSoundness_errorBound_tendsto_zero
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    Filter.Tendsto
      (fun δ : ℝ => (zmodPrimePaperRobustSoundness p n d hd).errorBound δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  induction d with
  | zero =>
      change Filter.Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))
      exact Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  | succ d ih =>
      have hd' : d < p := Nat.lt_trans (Nat.lt_succ_self d) hd
      change Filter.Tendsto
        (fun δ : ℝ =>
          robustSoundnessSqrtSuccError
            (zmodPrimePaperRobustSoundness p n d hd')
            (zmodPrimeDegreeLECodeDistance p n d hd') δ)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))
      exact robustSoundnessSqrtSuccError_tendsto_zero
        (zmodPrimePaperRobustSoundness p n d hd')
        (zmodPrimeDegreeLECodeDistance p n d hd') (ih hd')

/--
Robust Reed–Muller soundness over `ZMod p` for `d < p`, with threshold `1` in the induction: low
rejection probability of the full finite-difference test gives a nearby polynomial of total
degree at most `d`.
-/
def zmodPrimeRobustReedMullerSoundness
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    RobustReedMullerSoundness (ZMod p) n d :=
  DegreeLEPolynomialBridge.robustReedMullerSoundness
    (zmodPrimeDegreeLEPolynomialBridge p n d hd)
    (zmodPrimeRobustSoundness p n d hd)

/--
Robust Reed–Muller soundness over `ZMod p` for `d < p`, with threshold `√δ` in the induction.
-/
def zmodPrimePaperRobustReedMullerSoundness
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    RobustReedMullerSoundness (ZMod p) n d :=
  DegreeLEPolynomialBridge.robustReedMullerSoundness
    (zmodPrimeDegreeLEPolynomialBridge p n d hd)
    (zmodPrimePaperRobustSoundness p n d hd)

/--
The error bound of `zmodPrimePaperRobustReedMullerSoundness` tends to zero as the rejection
probability `δ → 0⁺`.
-/
theorem zmodPrimePaperRobustReedMullerSoundness_errorBound_tendsto_zero
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    Filter.Tendsto
      (fun δ : ℝ =>
        (zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa [zmodPrimePaperRobustReedMullerSoundness,
    DegreeLEPolynomialBridge.robustReedMullerSoundness] using
    zmodPrimePaperRobustSoundness_errorBound_tendsto_zero p n d hd

end FiniteDifference

end

end Grassmann.Affine
