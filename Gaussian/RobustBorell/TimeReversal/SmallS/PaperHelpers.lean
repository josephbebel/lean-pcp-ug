import Gaussian.RobustBorell.TimeReversal.SmallS.Support

/-!
# Small-`s` synchronization: the crossflow inequalities

Steps of the proof of `small_s_synchronization_paper_bound`: moving the `L²` closeness of
`P_t 1_A` and `P_{t+s} 1_B` to the crossflow against `1_{A'}`
(`small_s_indicator_l1_cross_step`); the extremality of the parallel halfspace `B'` among sets of
the same measure, which is a superlevel set of `P_{t+s} 1_B` (`small_s_parallel_superlevel_max`);
and the resulting bounds on the parallel crossflow difference
(`small_s_parallel_difference_bound`, `small_s_parallel_noise_bound`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- If `‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ ε₁`, then
`E[P_t 1_A · 1_{A'}] ≤ E[P_{t+s} 1_B · 1_{A'}] + ε₁`. -/
lemma small_s_indicator_l1_cross_step
    (t s ε₁ : ℝ)
    (A A' B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hA' : MeasurableSet A')
    (hB : MeasurableSet B)
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ ε₁) :
    gaussianMean n (fun x =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x *
          gaussianIndicator (n := n) A' x) ≤
      gaussianMean n (fun x =>
        ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) A' x) + ε₁ := by
  let PtA : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A)
  let PtsB : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)
  have hPtA01 : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) A t
  have hPtsB01 : ∀ x, 0 ≤ PtsB x ∧ PtsB x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) B (t + s)
  have hPtA_meas : Measurable PtA := by
    have : Measurable (gaussianIndicator (n := n) A) :=
      Gaussian.measurable_gaussianIndicator (n := n) A hA
    exact measurable_ornsteinUhlenbeck' (n := n) (t := t)
      (f := gaussianIndicator (n := n) A) this
  have hPtsB_meas : Measurable PtsB := by
    have : Measurable (gaussianIndicator (n := n) B) :=
      Gaussian.measurable_gaussianIndicator (n := n) B hB
    exact measurable_ornsteinUhlenbeck' (n := n) (t := t + s)
      (f := gaussianIndicator (n := n) B) this
  have hL1_le :
      gaussianL1Distance' n PtA PtsB ≤ gaussianL2Distance' n PtA PtsB :=
    gaussianL1Distance'_le_gaussianL2Distance'_of_range01
      (n := n) PtA PtsB hPtA01 hPtsB01 hPtA_meas hPtsB_meas
  have hL1_close : gaussianL1Distance' n PtA PtsB ≤ ε₁ := by
    have : gaussianL2Distance' n PtA PtsB ≤ ε₁ := by
      simpa [l2Dist, PtA, PtsB] using hclose
    exact le_trans hL1_le this
  have habs :=
    abs_gaussianMean_mul_indicator_sub_le_gaussianL1Distance'
      (n := n) PtA PtsB hPtA01 hPtsB01 hPtA_meas hPtsB_meas A' hA'
  have habs' :
      |gaussianMean n (fun x => PtA x * gaussianIndicator (n := n) A' x) -
          gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) A' x)| ≤ ε₁ :=
    le_trans habs hL1_close
  have hdiff :
      gaussianMean n (fun x => PtA x * gaussianIndicator (n := n) A' x) -
          gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) A' x) ≤ ε₁ :=
    le_trans (le_abs_self _) habs'
  have hle :
      gaussianMean n (fun x => PtA x * gaussianIndicator (n := n) A' x) ≤
        ε₁ + gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) A' x) :=
    (sub_le_iff_le_add).1 hdiff
  simpa [PtA, PtsB, add_assoc, add_left_comm, add_comm] using hle

/-- For parallel halfspaces `B, B'` with `γ(B) ∈ (0,1)` and `t + s > 0`, and a measurable `A'` with
`γ(A') = γ(B')`: `E[P_{t+s} 1_B · 1_{A'}] ≤ E[P_{t+s} 1_B · 1_{B'}]`, since `B'` is a superlevel
set of `P_{t+s} 1_B`. -/
lemma small_s_parallel_superlevel_max
    (t s : ℝ) (hts : 0 < t + s)
    (A' B B' : Set (Fin n → ℝ))
    (hA' : MeasurableSet A')
    (hB : IsHalfspace B)
    (hB' : IsHalfspace B')
    (hμA'B' : gaussianMeasure' n A' = gaussianMeasure' n B')
    (hμB : gaussianMeasure' n B ∈ Set.Ioo (0 : ℝ) 1)
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B' = {x | ∑ i : Fin n, a i * x i ≥ c}) :
    gaussianMean n (fun x =>
        ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) A' x) ≤
      gaussianMean n (fun x =>
        ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) B' x) := by
  let PtsB : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)
  have hB_meas : MeasurableSet B := measurableSet_of_IsHalfspace (n := n) B hB
  have hB'_meas : MeasurableSet B' := measurableSet_of_IsHalfspace (n := n) B' hB'
  have hsuperlevel :
      ∃ θ : ℝ, B' = {x | θ ≤ PtsB x} := by
    rcases hparallel with ⟨a, b, c, hB_def, hB'_def⟩
    have hσ_pos :
        0 < ∑ i : Fin n, (a i) ^ 2 := by
      have : gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) ∈
          Set.Ioo (0 : ℝ) 1 := by
        simpa [hB_def] using hμB
      exact sum_sq_pos_of_gaussianMeasure'_Ioo_of_halfspace (n := n) a b this
    rcases halfspace_eq_superlevel_ornsteinUhlenbeck'_halfspace
        (n := n) (t := t + s) (ht := hts) (a := a) (b := b) (c := c) hσ_pos with
      ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    simpa [PtsB, hB_def, hB'_def] using hθ
  rcases hsuperlevel with ⟨θ, hB'_eq⟩
  have hμ_eq : (gaussianPi n) A' = (gaussianPi n) B' :=
    gaussianPi_eq_of_gaussianMeasure'_eq (n := n) A' B' hμA'B'
  have hg_int : MeasureTheory.Integrable PtsB (gaussianPi n) := by
    simpa [PtsB] using
      ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) B hB_meas (t + s)
  have hA'_int :
      gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) A' x) =
        ∫ x in A', PtsB x ∂(gaussianPi n) := by
    simpa [PtsB] using
      gaussianMean_mul_gaussianIndicator_eq_integral_restrict (n := n) PtsB A' hA'
  have hB'_int :
      gaussianMean n (fun x => PtsB x * gaussianIndicator (n := n) B' x) =
        ∫ x in B', PtsB x ∂(gaussianPi n) := by
    simpa [PtsB] using
      gaussianMean_mul_gaussianIndicator_eq_integral_restrict (n := n) PtsB B' hB'_meas
  have hI :
      (∫ x in A', PtsB x ∂(gaussianPi n)) ≤ ∫ x in B', PtsB x ∂(gaussianPi n) :=
    integral_restrict_le_integral_restrict_of_superlevel
      (n := n) PtsB hg_int θ A' B' hA' hB'_meas hμ_eq
      (by simpa [Set.ext_iff] using hB'_eq)
  rw [hA'_int, hB'_int]
  exact hI

/-- Chaining three crossflow inequalities: if `E[P_t 1_B · 1_{B'}] ≤ E[P_t 1_A · 1_{A'}] + ε₂`,
`E[P_t 1_A · 1_{A'}] ≤ E[P_{t+s} 1_B · 1_{A'}] + ε₁` and
`E[P_{t+s} 1_B · 1_{A'}] ≤ E[P_{t+s} 1_B · 1_{B'}]`, then
`E[P_t 1_B · 1_{B'}] ≤ E[P_{t+s} 1_B · 1_{B'}] + (ε₁ + ε₂)`. -/
lemma small_s_parallel_difference_bound
    (t s ε₁ ε₂ : ℝ)
    (A A' B B' : Set (Fin n → ℝ)) :
    gaussianMean n (fun x =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) B' x) ≤
      gaussianMean n (fun x =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x *
          gaussianIndicator (n := n) A' x) + ε₂ →
    gaussianMean n (fun x =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x *
          gaussianIndicator (n := n) A' x) ≤
      gaussianMean n (fun x =>
        ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) A' x) + ε₁ →
    gaussianMean n (fun x =>
        ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) A' x) ≤
      gaussianMean n (fun x =>
        ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) B' x) →
    gaussianMean n (fun x =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) B' x) ≤
      gaussianMean n (fun x =>
        ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B) x *
          gaussianIndicator (n := n) B' x) + (ε₁ + ε₂) := by
  intro h1 h2 h3
  linarith

/-- If the parallel crossflow difference `E[1_B (P_t 1_{B'} - P_{t+s} 1_{B'})]` is at most
`ε₁ + ε₂`, then `‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ C(t) (ε₁ + ε₂) / (I(γ(A)) I(γ(A')))^{C(t)}`, where
`γ(A) = γ(B)`, `γ(A') = γ(B')` and `C(t) = norm_noise_sens_paper_C t`. -/
lemma small_s_parallel_noise_bound
    (t : ℝ) (ht : 0 < t)
    (s : ℝ) (hs : 0 < s)
    (ε₁ ε₂ : ℝ)
    (A A' B B' : Set (Fin n → ℝ))
    (hB : IsHalfspace B)
    (hB' : IsHalfspace B')
    (hμB : gaussianMeasure' n B ∈ Set.Ioo (0 : ℝ) 1)
    (hμB' : gaussianMeasure' n B' ∈ Set.Ioo (0 : ℝ) 1)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hvol' : gaussianMeasure' n A' = gaussianMeasure' n B')
    (hparallel :
      ∃ (a : Fin n → ℝ) (b c : ℝ),
        B = {x | ∑ i : Fin n, a i * x i ≥ b} ∧
        B' = {x | ∑ i : Fin n, a i * x i ≥ c})
    (hnum_le :
      gaussianMean n (fun x =>
          gaussianIndicator (n := n) B x *
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x)) ≤
        ε₁ + ε₂) :
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
      norm_noise_sens_paper_C t * (ε₁ + ε₂) /
        ((gaussianIsoProfile (gaussianMeasure' n A) *
            gaussianIsoProfile (gaussianMeasure' n A')) ^
          (norm_noise_sens_paper_C t)) := by
  let C0 : ℝ := norm_noise_sens_paper_C t
  have hB_meas : MeasurableSet B := measurableSet_of_IsHalfspace (n := n) B hB
  have hB'_meas : MeasurableSet B' := measurableSet_of_IsHalfspace (n := n) B' hB'
  have h0 :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
          (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
        C0 *
          (gaussianMean n (fun x =>
            gaussianIndicator (n := n) B x *
              (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
                ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x))) /
          ((gaussianIsoProfile (gaussianMeasure' n B) *
              gaussianIsoProfile (gaussianMeasure' n B')) ^ C0) := by
    simpa [C0] using
      norm_noise_sens_paper_bound (n := n) (t := t) ht B B' hB hB' hμB hμB' hparallel s hs
  have hden_rewrite :
      (gaussianIsoProfile (gaussianMeasure' n B) * gaussianIsoProfile (gaussianMeasure' n B')) =
        (gaussianIsoProfile (gaussianMeasure' n A) * gaussianIsoProfile (gaussianMeasure' n A')) := by
    simp [hvol, hvol']
  have hC0_nonneg : 0 ≤ C0 := by
    exact le_of_lt (by simpa [C0] using norm_noise_sens_paper_C_pos (t := t) ht)
  have hden_nonneg :
      0 ≤ (gaussianIsoProfile (gaussianMeasure' n B) * gaussianIsoProfile (gaussianMeasure' n B')) ^ C0 := by
    exact Real.rpow_nonneg (mul_nonneg (gaussianIsoProfile_nonneg _) (gaussianIsoProfile_nonneg _)) _
  have hnum_mul_le :
      C0 *
        gaussianMean n (fun x =>
          gaussianIndicator (n := n) B x *
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B') x -
              ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B') x)) ≤
        C0 * (ε₁ + ε₂) :=
    mul_le_mul_of_nonneg_left hnum_le hC0_nonneg
  have hdiv :=
    div_le_div_of_nonneg_right hnum_mul_le hden_nonneg
  have hmain :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
          (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤
        C0 * (ε₁ + ε₂) /
          ((gaussianIsoProfile (gaussianMeasure' n B) * gaussianIsoProfile (gaussianMeasure' n B')) ^ C0) :=
    le_trans h0 hdiv
  simpa [C0, hden_rewrite] using hmain

end

end Gaussian.RobustBorell
