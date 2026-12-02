import Gaussian.RobustBorell.TimeReversal.SmallS.PaperHelpers

/-!
# Time reversal: the small-`s` synchronization proposition

The small-`s` synchronization proposition (Proposition 5.3) of Mossel–Neeman, *Robust optimality
of Gaussian noise stability*. Let `A, A'` be measurable sets of Gaussian measure in `(0,1)` and `B, B'` parallel
halfspaces with `γ(A) = γ(B)` and `γ(A') = γ(B')`. If `P_t 1_A` is `ε₁`-close in `L²` to
`P_{t+s} 1_B`, and the crossflow `E[1_A P_t 1_{A'}]` is at least `E[1_B P_t 1_{B'}] - ε₂`, then
`P_t 1_A` is close to `P_t 1_B` at the same time `t`, with error
`C (ε₁ + ε₂) / (I(γ(A)) I(γ(A')))^C`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The small-`s` synchronization proposition with the explicit constant
`C = small_s_synchronization_paper_C t`: for `t, s > 0`, `ε₁, ε₂ ≥ 0` and `A, A', B, B'` as in
the module docstring, `‖P_t 1_A - P_t 1_B‖₂ ≤ C (ε₁ + ε₂) / (I(γ(A)) I(γ(A')))^C`. -/
theorem small_s_synchronization_paper_bound
    (t : ℝ) (ht : 0 < t) :
    ∀ (A A' B B' : Set (Fin n → ℝ)),
      MeasurableSet A →
      MeasurableSet A' →
      IsHalfspace B →
      IsHalfspace B' →
      gaussianMeasure' n A ∈ Set.Ioo (0 : ℝ) 1 →
      gaussianMeasure' n A' ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (s : ℝ), 0 < s →
        ∀ (ε₁ ε₂ : ℝ), 0 ≤ ε₁ → 0 ≤ ε₂ →
          gaussianMeasure' n A = gaussianMeasure' n B →
          gaussianMeasure' n A' = gaussianMeasure' n B' →
          (∃ (a : Fin n → ℝ) (b c : ℝ),
            B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
            B' = {x | ∑ i : Fin n, a i * x i ≥ c}) →
          l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁ →
          gaussianMean n (fun x => gaussianIndicator (n := n) A x *
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) ≥
            gaussianMean n (fun x => gaussianIndicator (n := n) B x *
              ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) - ε₂ →
          l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤
            small_s_synchronization_paper_C t * (ε₁ + ε₂) /
              ((gaussianIsoProfile (gaussianMeasure' n A) *
                  gaussianIsoProfile (gaussianMeasure' n A')) ^
                (small_s_synchronization_paper_C t)) := by
  classical
  set C0 : ℝ := norm_noise_sens_paper_C t with hC0_def
  have hC0_pos : 0 < C0 := by
    simpa [hC0_def] using (norm_noise_sens_paper_C_pos (t := t) ht)
  have hC0 :
      ∀ (B B' : Set (Fin n → ℝ)),
        IsHalfspace B →
        IsHalfspace B' →
        gaussianMeasure' n B ∈ Set.Ioo (0 : ℝ) 1 →
        gaussianMeasure' n B' ∈ Set.Ioo (0 : ℝ) 1 →
        (∃ (a : Fin n → ℝ) (b c : ℝ),
          B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
          B' = {x | ∑ i : Fin n, a i * x i ≥ c}) →
        ∀ (s : ℝ), 0 < s →
          l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
              (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
            C0 *
              (gaussianMean n (fun x =>
                gaussianIndicator (n := n) B x *
                  (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
                    ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x))) /
              ((gaussianIsoProfile (gaussianMeasure' n B) *
                  gaussianIsoProfile (gaussianMeasure' n B')) ^ C0) := by
    intro B B' hB hB' hμB hμB' hparallel s hs
    simpa [hC0_def] using
      (norm_noise_sens_paper_bound (n := n) (t := t) ht B B' hB hB' hμB hμB' hparallel s hs)

  set C : ℝ := small_s_synchronization_paper_C t with hC_def
  have hC_pos : 0 < C := by
    simpa [hC_def] using (small_s_synchronization_paper_C_pos (t := t))

  intro A A' B B' hA hA' hB hB' hAμ hA'μ s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross

  let PtA : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A)
  let PtB : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)
  let PtsB : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)
  have ht' : 0 < t + s := by linarith
  have hB_meas : MeasurableSet B := measurableSet_of_IsHalfspace (n := n) B hB
  have hB'_meas : MeasurableSet B' := measurableSet_of_IsHalfspace (n := n) B' hB'
  have hμB : gaussianMeasure' n B ∈ Set.Ioo (0 : ℝ) 1 := by simpa [hvol] using hAμ
  have hμB' : gaussianMeasure' n B' ∈ Set.Ioo (0 : ℝ) 1 := by simpa [hvol'] using hA'μ

  have hPtA01 : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) A t
  have hPtB01 : ∀ x, 0 ≤ PtB x ∧ PtB x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) B t
  have hPtsB01 : ∀ x, 0 ≤ PtsB x ∧ PtsB x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) B (t + s)

  have hPtA_meas : Measurable PtA := by
    have : Measurable (gaussianIndicator (n := n) A) := Gaussian.measurable_gaussianIndicator (n := n) A hA
    exact measurable_ornsteinUhlenbeck' (n := n) (t := t) (f := gaussianIndicator (n := n) A) this
  have hPtB_meas : Measurable PtB := by
    have : Measurable (gaussianIndicator (n := n) B) := Gaussian.measurable_gaussianIndicator (n := n) B hB_meas
    exact measurable_ornsteinUhlenbeck' (n := n) (t := t) (f := gaussianIndicator (n := n) B) this
  have hPtsB_meas : Measurable PtsB := by
    have : Measurable (gaussianIndicator (n := n) B) := Gaussian.measurable_gaussianIndicator (n := n) B hB_meas
    exact measurable_ornsteinUhlenbeck' (n := n) (t := t + s) (f := gaussianIndicator (n := n) B) this

  -- Convert `L²` closeness to `L¹` closeness.
  have hL1_le :
      gaussianL1Distance' n PtA PtsB ≤ gaussianL2Distance' n PtA PtsB :=
    gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n) PtA PtsB hPtA01 hPtsB01 hPtA_meas hPtsB_meas
  have hL1_close : gaussianL1Distance' n PtA PtsB ≤ ε₁ := by
    have : gaussianL2Distance' n PtA PtsB ≤ ε₁ := by
      simpa [l2Dist, PtA, PtsB] using hclose
    exact le_trans hL1_le this

  -- Self-adjointness for indicators.
  have hswap_A :=
    gaussianMean_indicator_mul_ornsteinUhlenbeck'_indicator_eq (n := n) t ht A A' hA hA'
  have hswap_B :=
    gaussianMean_indicator_mul_ornsteinUhlenbeck'_indicator_eq (n := n) t ht B B' hB_meas hB'_meas
  have hcross' :
      gaussianMean n (fun x => PtA x * gaussianIndicator (n := n) A' x) ≥
        gaussianMean n (fun x => PtB x * gaussianIndicator (n := n) B' x) - ε₂ := by
    simpa [PtA, PtB, hswap_A, hswap_B] using hcross

  have hCS_step :
      gaussianMean n (fun x => PtA x * gaussianIndicator (n := n) A' x) ≤
        gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) A' x) + ε₁ := by
    simpa [PtA, PtsB] using
      small_s_indicator_l1_cross_step (n := n) t s ε₁ A A' B hA hA' hB_meas hclose

  have hmax :
      gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) A' x) ≤
        gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) B' x) := by
    simpa [PtsB] using
      small_s_parallel_superlevel_max (n := n) t s ht' A' B B' hA' hB hB' hvol' hμB hparallel

  rcases hparallel with ⟨a, b, c, hB_def, hB'_def⟩

  -- Control the difference term in the norm/noise-sensitivity bound.
  have hdiff_cross :
      gaussianMean n (fun x => PtB x * gaussianIndicator (n := n) B' x) ≤
        gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) B' x) + (ε₁ + ε₂) := by
    have h1 :
        gaussianMean n (fun x => PtB x * gaussianIndicator (n := n) B' x) ≤
          gaussianMean n (fun x => PtA x * gaussianIndicator (n := n) A' x) + ε₂ := by
      linarith [hcross']
    exact small_s_parallel_difference_bound (n := n) t s ε₁ ε₂ A A' B B' h1 hCS_step hmax

  -- Apply the norm/noise-sensitivity lemma.
  have hnoise :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
          (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
        C0 * (ε₁ + ε₂) /
          ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C0) := by
    have hswapBt :=
      gaussianMean_indicator_mul_ornsteinUhlenbeck'_indicator_eq (n := n) t ht B B' hB_meas hB'_meas
    have hswapBts :=
      gaussianMean_indicator_mul_ornsteinUhlenbeck'_indicator_eq (n := n) (t + s) ht' B B' hB_meas hB'_meas
    have hdiff :
        gaussianMean n (fun x => PtB x * gaussianIndicator (n := n) B' x) -
            gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) B' x) ≤ ε₁ + ε₂ := by
      have := hdiff_cross
      linarith
    have htmp :
        gaussianMean n (fun x =>
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x *
              gaussianIndicator (n := n) B' x) -
          gaussianMean n (fun x =>
            ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
              gaussianIndicator (n := n) B' x) ≤ ε₁ + ε₂ := by
      simpa [PtB, PtsB] using hdiff
    have hdiff' :
        gaussianMean n (fun x =>
            gaussianIndicator (n := n) B x *
              ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) -
          gaussianMean n (fun x =>
            gaussianIndicator (n := n) B x *
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x) ≤ ε₁ + ε₂ := by
      have htmp' := htmp
      rw [← hswapBt, ← hswapBts] at htmp'
      exact htmp'
    have hIntProd (r : ℝ) :
        MeasureTheory.Integrable
            (fun x =>
              gaussianIndicator (n := n) B x *
                ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x) (gaussianPi n) := by
      have hmeas :
          MeasureTheory.AEStronglyMeasurable
              (fun x =>
                gaussianIndicator (n := n) B x *
                  ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x) (gaussianPi n) := by
        have h1 : Measurable (gaussianIndicator (n := n) B) :=
          Gaussian.measurable_gaussianIndicator (n := n) B hB_meas
        have h2 : Measurable (ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B')) := by
          have : Measurable (gaussianIndicator (n := n) B') :=
            Gaussian.measurable_gaussianIndicator (n := n) B' hB'_meas
          exact measurable_ornsteinUhlenbeck' (n := n) (t := r) (f := gaussianIndicator (n := n) B') this
        exact (h1.mul h2).aestronglyMeasurable
      have hbdd :
          ∀ x : Fin n → ℝ,
            ‖gaussianIndicator (n := n) B x *
                  ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x‖ ≤ (1 : ℝ) := by
        intro x
        have hB0 : 0 ≤ gaussianIndicator (n := n) B x ∧ gaussianIndicator (n := n) B x ≤ 1 := by
          by_cases hx : x ∈ B <;> simp [gaussianIndicator, setIndicator', hx]
        have hOU0 :
            0 ≤ ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x ∧
              ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x ≤ 1 :=
          range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) B' r x
        have hBabs : |gaussianIndicator (n := n) B x| ≤ 1 := by
          simpa [abs_of_nonneg hB0.1] using hB0.2
        have hOUabs : |ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x| ≤ 1 := by
          simpa [abs_of_nonneg hOU0.1] using hOU0.2
        have habs :
            |gaussianIndicator (n := n) B x *
                ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x| ≤ 1 := by
          calc
            |gaussianIndicator (n := n) B x *
                ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x|
                = |gaussianIndicator (n := n) B x| *
                    |ornsteinUhlenbeck' n r (gaussianIndicator (n := n) B') x| := by
                    simp [abs_mul]
            _ ≤ 1 * 1 := by
                  exact mul_le_mul hBabs hOUabs (abs_nonneg _) (by linarith)
            _ = 1 := by ring
        simpa [Real.norm_eq_abs] using habs
      exact MeasureTheory.Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall hbdd)
    have hmean_sub :
        gaussianMean n (fun x =>
            gaussianIndicator (n := n) B x *
              (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
                ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x)) =
          gaussianMean n (fun x =>
            gaussianIndicator (n := n) B x *
              ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) -
            gaussianMean n (fun x =>
              gaussianIndicator (n := n) B x *
                ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x) := by
      simpa [gaussianMean, mul_sub] using
        (MeasureTheory.integral_sub (hIntProd t) (hIntProd (t + s)))
    have hnum_le :
        gaussianMean n (fun x =>
            gaussianIndicator (n := n) B x *
              (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
                ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x)) ≤
          ε₁ + ε₂ := by
      simpa [hmean_sub] using hdiff'
    simpa [C0, hC0_def] using
      small_s_parallel_noise_bound (n := n) t ht s hs ε₁ ε₂ A A' B B'
        hB hB' hμB hμB' hvol hvol' ⟨a, b, c, hB_def, hB'_def⟩ hnum_le

  -- Synchronize times via a lossy triangle inequality.
  have htri :
      gaussianL2Distance' n PtA PtB ≤ 2 * (gaussianL2Distance' n PtA PtsB + gaussianL2Distance' n PtB PtsB) :=
    gaussianL2Distance'_triangle_lossy (n := n) PtA PtB PtsB hPtA01 hPtB01 hPtsB01 hPtA_meas hPtB_meas hPtsB_meas
  have hclose' : gaussianL2Distance' n PtA PtsB ≤ ε₁ := by simpa [l2Dist, PtA, PtsB] using hclose
  have htri' :
      gaussianL2Distance' n PtA PtB ≤ 2 * (ε₁ + (C0 * (ε₁ + ε₂) /
        ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C0))) := by
    have := add_le_add hclose' (by simpa [l2Dist, PtB, PtsB] using hnoise)
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ (2 : ℝ))
    exact le_trans htri (by simpa [mul_add, add_assoc] using this)

  -- Inflate the RHS: using `gaussianIsoProfile ≤ 1`, increasing the exponent makes the RHS larger.
  have hbase_le_one :
      gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A') ≤ 1 :=
    gaussianIsoProfile_mul_le_one (gaussianMeasure' n A) (gaussianMeasure' n A')
  have hsum_nonneg : 0 ≤ ε₁ + ε₂ := by linarith [hε₁, hε₂]
  have hPtA_PtB :
      gaussianL2Distance' n PtA PtB ≤
        C * (ε₁ + ε₂) /
          ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C) := by
    -- Use `htri'` and absorb all constants into `C`.
    have h1 :
        gaussianL2Distance' n PtA PtB ≤
          (2 * (ε₁ + ε₂)) + 2 * (C0 * (ε₁ + ε₂) /
            ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C0)) := by
      have hmono :
          (ε₁ + (C0 * (ε₁ + ε₂) /
            ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C0))) ≤
            ((ε₁ + ε₂) + (C0 * (ε₁ + ε₂) /
              ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C0))) := by
        linarith [hε₂]
      have htri'' :
          gaussianL2Distance' n PtA PtB ≤
            2 * ((ε₁ + ε₂) + (C0 * (ε₁ + ε₂) /
              ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C0))) :=
        le_trans htri' (by
          have := mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ (2 : ℝ))
          simpa [mul_add, add_assoc] using this)
      simpa [mul_add, add_assoc, add_left_comm, add_comm] using htri''
    have hC_ge_four : (4 : ℝ) ≤ C := by
      simp [hC_def, small_s_synchronization_paper_C]
    have hC_ge_fourC0 : (4 * C0 + 4 : ℝ) ≤ C := by
      simp [hC_def, hC0_def, small_s_synchronization_paper_C]
    have hC_ge_C0 : C0 ≤ C := by linarith [hC_ge_fourC0]
    have hC_div2_ge_two : (2 : ℝ) ≤ C / 2 := by nlinarith [hC_ge_four]
    have hcoeff : (2 : ℝ) * C0 ≤ C / 2 := by
      have h4C0_le : (4 : ℝ) * C0 ≤ C := by linarith [hC_ge_fourC0]
      have hdiv : ((4 : ℝ) * C0) / 2 ≤ C / 2 :=
        div_le_div_of_nonneg_right h4C0_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
      have hleft : ((4 : ℝ) * C0) / 2 = (2 : ℝ) * C0 := by ring
      simpa [hleft] using hdiv

    have hbase_pos :
        0 < gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A') :=
      mul_pos (gaussianIsoProfile_pos hAμ) (gaussianIsoProfile_pos hA'μ)

    have habsorb :
        (2 * (ε₁ + ε₂)) + 2 * (C0 * (ε₁ + ε₂) /
            ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C0)) ≤
          C * (ε₁ + ε₂) /
            ((gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) ^ C) :=
      small_s_synchronization_absorb_constants
        (C0 := C0) (C := C)
        (base := gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A'))
        (ε := ε₁ + ε₂)
        hC_ge_C0 hC_div2_ge_two hcoeff hbase_pos hbase_le_one hsum_nonneg

    exact le_trans h1 habsorb

  dsimp [PtA, PtB] at hPtA_PtB
  simpa [l2Dist, hC_def] using hPtA_PtB

/-- The small-`s` synchronization proposition with the constant hidden behind an existential;
see `small_s_synchronization_paper_bound`. -/
theorem small_s_synchronization_paper
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A A' B B' : Set (Fin n → ℝ)),
        MeasurableSet A →
        MeasurableSet A' →
        IsHalfspace B →
        IsHalfspace B' →
        gaussianMeasure' n A ∈ Set.Ioo (0 : ℝ) 1 →
        gaussianMeasure' n A' ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ (s : ℝ), 0 < s →
          ∀ (ε₁ ε₂ : ℝ), 0 ≤ ε₁ → 0 ≤ ε₂ →
            gaussianMeasure' n A = gaussianMeasure' n B →
            gaussianMeasure' n A' = gaussianMeasure' n B' →
            (∃ (a : Fin n → ℝ) (b c : ℝ),
              B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
              B' = {x | ∑ i : Fin n, a i * x i ≥ c}) →
            l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁ →
            gaussianMean n (fun x => gaussianIndicator (n := n) A x *
              ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A') x) ≥
              gaussianMean n (fun x => gaussianIndicator (n := n) B x *
                ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x) - ε₂ →
            l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
                (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤
              C * (ε₁ + ε₂) /
                ((gaussianIsoProfile (gaussianMeasure' n A) *
                    gaussianIsoProfile (gaussianMeasure' n A')) ^ C) := by
  classical
  refine ⟨small_s_synchronization_paper_C t, small_s_synchronization_paper_C_pos (t := t), ?_⟩
  intro A A' B B' hA hA' hB hB' hAμ hA'μ s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross
  simpa using
    (small_s_synchronization_paper_bound
      (n := n) (t := t) ht A A' B B' hA hA' hB hB' hAμ hA'μ
      s hs ε₁ ε₂ hε₁ hε₂ hvol hvol' hparallel hclose hcross)

end

end Gaussian.RobustBorell
