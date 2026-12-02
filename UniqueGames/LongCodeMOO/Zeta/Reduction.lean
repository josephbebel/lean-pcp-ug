import UniqueGames.LongCodeMOO.Analytic.BoundedDegreeReduction

/-!
# From `ζ`-invariance to the degree-dependent clipped approximation

Let `ζ(t) = dist(t, [0, 1])²`. This file proves the degree-dependent clipped approximation estimate
`MooRawLowDegreeClippedApproxQary q ρ` of the Mossel–O'Donnell–Oleszkiewicz (MOO) analysis of the
long-code test from two analytic inputs:

* a family of measurable approximants within `2 lam²` of `ζ` (`MooZetaSmoothApproximationFamily`);
* a bounded-degree low-influence invariance estimate in which one Gaussian witness matches the
  noise stability, the mean and the expectations of all approximants
  (`MooBoundedDegreeZetaInvarianceQary`).

It then derives single-function local soundness, folded local soundness and the existence of
low-degree influential candidate labels from the same inputs.
-/

namespace UniqueGames
section

noncomputable section

lemma abs_avg_sub_le_of_pointwise_abs_sub_le
    {α : Type*} [Fintype α] [Nonempty α] (F G : α → ℝ) {δ : ℝ}
    (hFG : ∀ x, |F x - G x| ≤ δ) :
    |Probability.avg F - Probability.avg G| ≤ δ := by
  classical
  have hsub :
      Probability.avg (fun x => F x - G x) = Probability.avg F - Probability.avg G := by
    unfold Probability.avg
    rw [Finset.sum_sub_distrib]
    ring
  rw [← hsub]
  have habs :
      |Probability.avg (fun x => F x - G x)| ≤ Probability.avg (fun x => |F x - G x|) := by
    unfold Probability.avg
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [abs_div, abs_of_nonneg (le_of_lt hcard_pos)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hcard_pos)
  have hbound : Probability.avg (fun x => |F x - G x|) ≤ δ := by
    have havg :
        Probability.avg (fun x => |F x - G x|) ≤ Probability.avg (fun _ : α => δ) := by
      refine Slice.avg_le_avg_of_mono ?_
      intro x _
      exact hFG x
    have hconst : Probability.avg (fun _ : α => δ) = δ := by
      simpa using Probability.avg_const (α := α) (c := δ)
    rwa [hconst] at havg
  exact le_trans habs hbound

/-- `zetaSmooth` is a family of measurable approximants of `ζ(t) = dist(t, [0, 1])²`: for every
`lam > 0`, `zetaSmooth lam` is uniformly within `2 lam²` of `ζ`. (The constant `B` in the statement
is not constrained further.) -/
def MooZetaSmoothApproximationFamily
    (zetaSmooth : ℝ → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧
    (∀ lam : ℝ, Measurable (zetaSmooth lam)) ∧
    ∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ,
        |(Gaussian.distToUnitInterval t) ^ 2 - zetaSmooth lam t| ≤ 2 * lam ^ 2

/-- Bounded-degree low-influence invariance against the approximation family `zetaSmooth`: there
are `K > 0` and `η > 1` such that for all `0 < γ < 1`, degrees `d` and `0 < τ < 1/2`, every
`[0, 1]`-valued `h` on `[q]^R` with mean `1/q` and degree-`≤ d` influences at most `τ` has a single
Gaussian function `s` (with `s - clamp s` and its square integrable) for which, with
`E = K d η^d τ^(1/2)`,

* the noise stabilities `⟨h, T_ρ h⟩` and `S_ρ(s)` differ by at most `E`;
* the mean of `s` is within `E` of `1/q`;
* for every `lam > 0`, the expectation of `zetaSmooth lam` on the smoothed degree-`≤ d` part of `h`
  is within `E / lam` of its Gaussian expectation under `s`.

This is a strong universal hypothesis on `q`, `ρ` and `zetaSmooth`.
-/
def MooBoundedDegreeZetaInvarianceQary
    (q : ℕ) [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ) : Prop :=
  ∃ K η : ℝ, 0 < K ∧ 1 < η ∧
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        ∃ n : ℕ, ∃ s : (Fin n → ℝ) → ℝ,
          Measurable s ∧
          MeasureTheory.Integrable
            (fun x => s x - Gaussian.clampFunction s x)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          |longCodeInner (q := q) (R := R) h
              (longCodeNoise (q := q) (R := R) ρ h) -
              Gaussian.gaussianNoiseStability n ρ s|
            ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) ∧
          |gaussianMean n s - 1 / q|
            ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) ∧
          ∀ lam : ℝ, 0 < lam →
            |Probability.avg (fun x : LongCodePoint q R =>
                zetaSmooth lam
                  (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
                gaussianMean n (fun z => zetaSmooth lam (s z))|
              ≤
            K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam

lemma nat_mul_pow_le_two_mul_pow
    {C η : ℝ} (hC : 1 ≤ C) (hη : 1 ≤ η) :
    ∀ d : ℕ, C * d * η ^ d ≤ (2 * C * η) ^ d
  | 0 => by
      simp
  | d + 1 => by
      have hd_le_nat : d + 2 ≤ 2 ^ (d + 1) := by
        exact Nat.succ_le_of_lt (n := d + 1) (Nat.lt_two_pow_self)
      have hd_le : (((d + 1 : ℕ) : ℝ) + 1) ≤ 2 ^ (d + 1) := by
        exact_mod_cast hd_le_nat
      have hηpow_one : (1 : ℝ) ≤ η ^ (d + 1) := by
        calc
          (1 : ℝ) = 1 ^ (d + 1) := by simp
          _ ≤ η ^ (d + 1) := by
                gcongr
      have hCpow : C ≤ C ^ (d + 1) := by
        calc
          C = C * 1 := by ring
          _ ≤ C * C ^ d := by
                gcongr
                calc
                  (1 : ℝ) = 1 ^ d := by simp
                  _ ≤ C ^ d := by gcongr
          _ = C ^ (d + 1) := by rw [pow_succ']
      calc
        C * ((d + 1 : ℕ) : ℝ) * η ^ (d + 1)
          ≤ C * ((((d + 1 : ℕ) : ℝ) + 1)) * η ^ (d + 1) := by
              nlinarith
        _ ≤ C * (2 ^ (d + 1) : ℝ) * η ^ (d + 1) := by
              gcongr
        _ ≤ C ^ (d + 1) * (2 ^ (d + 1) : ℝ) * η ^ (d + 1) := by
              gcongr
        _ = (2 * C * η) ^ (d + 1) := by
              rw [pow_succ', pow_succ', pow_succ']
              ring

lemma one_add_mul_nat_mul_pow_le_two_mul_pow
    {C η : ℝ} (hC : 1 ≤ C) (hη : 1 ≤ η) :
    ∀ d : ℕ, 1 + C * d * η ^ d ≤ (2 * C * η) ^ d
  | 0 => by
      simp
  | d + 1 => by
      have hηpow_one : (1 : ℝ) ≤ η ^ (d + 1) := by
        calc
          (1 : ℝ) = 1 ^ (d + 1) := by simp
          _ ≤ η ^ (d + 1) := by
                gcongr
      have hbase :
          1 + C * ((d + 1 : ℕ) : ℝ) * η ^ (d + 1)
            ≤
          C * ((((d + 1 : ℕ) : ℝ) + 1)) * η ^ (d + 1) := by
        have hCη : 1 ≤ C * η ^ (d + 1) := by
          nlinarith
        nlinarith
      have hd_le_nat : d + 2 ≤ 2 ^ (d + 1) := by
        exact Nat.succ_le_of_lt (n := d + 1) (Nat.lt_two_pow_self)
      have hd_le : (((d + 1 : ℕ) : ℝ) + 1) ≤ 2 ^ (d + 1) := by
        exact_mod_cast hd_le_nat
      calc
        1 + C * ((d + 1 : ℕ) : ℝ) * η ^ (d + 1)
          ≤ C * ((((d + 1 : ℕ) : ℝ) + 1)) * η ^ (d + 1) := hbase
        _ ≤ C * (2 ^ (d + 1) : ℝ) * η ^ (d + 1) := by
              gcongr
        _ ≤ C ^ (d + 1) * (2 ^ (d + 1) : ℝ) * η ^ (d + 1) := by
              have hCpow : C ≤ C ^ (d + 1) := by
                calc
                  C = C * 1 := by ring
                  _ ≤ C * C ^ d := by
                        gcongr
                        calc
                          (1 : ℝ) = 1 ^ d := by simp
                          _ ≤ C ^ d := by gcongr
                  _ = C ^ (d + 1) := by rw [pow_succ']
              gcongr
        _ = (2 * C * η) ^ (d + 1) := by
              rw [pow_succ', pow_succ', pow_succ']
              ring

lemma le_add_of_abs_sub_le {a b e : ℝ} (h : |a - b| ≤ e) : b ≤ a + e := by
  exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h).2

lemma one_add_two_mul_nat_mul_pow_le_four_mul_pow
    {C η : ℝ} (hC : 1 ≤ C) (hη : 1 ≤ η) :
    ∀ d : ℕ, 1 + 2 * C * d * η ^ d ≤ (4 * C * η) ^ d
  | d => by
      have h2C1 : 1 ≤ 2 * C := by
        nlinarith
      convert
        (one_add_mul_nat_mul_pow_le_two_mul_pow (C := 2 * C) h2C1 hη d :
          1 + (2 * C) * d * η ^ d ≤ (2 * (2 * C) * η) ^ d) using 1
      ring

lemma zeta_err_coeff_le
    {K C η A : ℝ} {d : ℕ}
    (hK_le : K ≤ C) (hC1 : 1 ≤ C) (hη : 1 ≤ η) (hA : A = 4 * C * η) :
    1 + 2 * K * d * η ^ d ≤ A ^ d := by
  have hη_nonneg : 0 ≤ η := le_trans (by norm_num) hη
  have hdη_nonneg : 0 ≤ (d : ℝ) * η ^ d := by
    exact mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hη_nonneg d)
  have hKterm : 2 * K * d * η ^ d ≤ 2 * C * d * η ^ d := by
    have h2K : 2 * K ≤ 2 * C := by
      exact mul_le_mul_of_nonneg_left hK_le (by norm_num)
    calc
      2 * K * d * η ^ d = (2 * K) * ((d : ℝ) * η ^ d) := by ring
      _ ≤ (2 * C) * ((d : ℝ) * η ^ d) :=
        mul_le_mul_of_nonneg_right h2K hdη_nonneg
      _ = 2 * C * d * η ^ d := by ring
  have hKterm' :
      1 + 2 * K * d * η ^ d ≤ 1 + (2 * C) * d * η ^ d :=
    by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hKterm 1
  calc
    1 + 2 * K * d * η ^ d ≤ 1 + (2 * C) * d * η ^ d := hKterm'
    _ ≤ (4 * C * η) ^ d := by
          exact one_add_two_mul_nat_mul_pow_le_four_mul_pow hC1 hη d
    _ = A ^ d := by rw [hA]

lemma add_assoc_eq (a b c : ℝ) : a + b + c = a + (b + c) := by
  ac_rfl

lemma mul_div_assoc_eq (a b c : ℝ) : a * b / c = a * (b / c) := by
  ring

lemma mul_two_mul_eq (a b : ℝ) : a * (2 * b) = 2 * a * b := by
  ring

lemma zeta_err_term_rewrite
    {K η τ lam : ℝ} {d : ℕ}
    (hfrac :
      K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam =
        2 * K * d * η ^ d * τ ^ (1 / 3 : ℝ))
    (hsq : 2 * lam ^ 2 + 2 * lam ^ 2 = τ ^ (1 / 3 : ℝ)) :
    K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam + (2 * lam ^ 2 + 2 * lam ^ 2) =
      (1 + 2 * K * d * η ^ d) * τ ^ (1 / 3 : ℝ) := by
  rw [hfrac, hsq]
  ring

lemma zeta_hfrac
    {K η τ lam : ℝ} {d : ℕ}
    (hlam : lam = τ ^ (1 / 6 : ℝ) / 2)
    (hpow_lam :
      τ ^ (1 / 2 : ℝ) / (τ ^ (1 / 6 : ℝ) / 2) = 2 * τ ^ (1 / 3 : ℝ)) :
    K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam = 2 * K * d * η ^ d * τ ^ (1 / 3 : ℝ) := by
  rw [hlam, mul_div_assoc_eq, hpow_lam, mul_two_mul_eq]
  ring

/-- A `ζ`-approximation family together with bounded-degree `ζ`-invariance implies the
degree-dependent clipped approximation estimate `MooRawLowDegreeClippedApproxQary q ρ`. -/
theorem mooRawLowDegreeClippedApproxQary_of_zetaInvariance
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hzeta : MooZetaSmoothApproximationFamily zetaSmooth)
    (hinv : MooBoundedDegreeZetaInvarianceQary q ρ zetaSmooth) :
    MooRawLowDegreeClippedApproxQary q ρ := by
  rcases hzeta with ⟨B, hB0, hzeta_meas, hzeta⟩
  rcases hinv with ⟨K, η, hK0, hη1, hinv⟩
  let C : ℝ := max K (max 1 (1 + 2 * K * B))
  let A : ℝ := 4 * C * η
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_le : K ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hA1 : 1 < A := by
    dsimp [A]
    have hηpos : 0 < η := lt_trans zero_lt_one hη1
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    nlinarith
  refine ⟨A, hA1, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hinv γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf with
    ⟨n, s, hs_meas, hs_int, hs_sq_int, hstab, hs_mean, hzetaInv⟩
  let lam : ℝ := τ ^ (1 / 6 : ℝ) / 2
  have hlam0 : 0 < lam := by
    unfold lam
    positivity
  have hzetaDisc :
      ∀ x : LongCodePoint q R,
        |(Gaussian.distToUnitInterval
            (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2 -
            zetaSmooth lam
              (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)| ≤
          2 * lam ^ 2 :=
    fun x => hzeta lam hlam0 _
  have hzetaGauss :
      ∀ z,
        |(Gaussian.distToUnitInterval (s z)) ^ 2 - zetaSmooth lam (s z)| ≤ 2 * lam ^ 2 :=
    fun z => hzeta lam hlam0 _
  have hdiscApprox :
      |Probability.avg (fun x : LongCodePoint q R =>
          (Gaussian.distToUnitInterval
            (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2) -
          Probability.avg (fun x : LongCodePoint q R =>
            zetaSmooth lam
              (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x))|
        ≤ 2 * lam ^ 2 := by
    exact abs_avg_sub_le_of_pointwise_abs_sub_le
      (fun x : LongCodePoint q R =>
        (Gaussian.distToUnitInterval
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2)
      (fun x : LongCodePoint q R =>
        zetaSmooth lam
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x))
      hzetaDisc
  have hgaussApprox :
      |gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2) -
          gaussianMean n (fun z => zetaSmooth lam (s z))|
        ≤ 2 * lam ^ 2 := by
    let F : (Fin n → ℝ) → ℝ := fun z => (Gaussian.distToUnitInterval (s z)) ^ 2
    let G : (Fin n → ℝ) → ℝ := fun z => zetaSmooth lam (s z)
    let γn : MeasureTheory.Measure (Fin n → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    have hF_meas : Measurable F := by
      have hdist : Measurable (fun z : Fin n → ℝ => Gaussian.distToUnitInterval (s z)) :=
        _root_.Gaussian.distToUnitInterval_lipschitz.continuous.measurable.comp hs_meas
      change Measurable (fun z : Fin n → ℝ => Gaussian.distToUnitInterval (s z) ^ 2)
      exact hdist.pow_const 2
    have hG_meas : Measurable G := by
      dsimp [G]
      exact (hzeta_meas lam).comp hs_meas
    have hF_int :
        MeasureTheory.Integrable F γn := by
      have hF :
          F = fun z : Fin n → ℝ => (s z - Gaussian.clampFunction s z) ^ 2 := by
        funext z
        simp [F, Gaussian.distToUnitInterval_eq_abs_sub_clamp, Gaussian.clampFunction, sq_abs]
      rw [hF]
      exact hs_sq_int
    have hdiff_int :
        MeasureTheory.Integrable (fun z => F z - G z) γn := by
      refine MeasureTheory.Integrable.of_bound ((hF_meas.sub hG_meas).aestronglyMeasurable)
        (2 * lam ^ 2) ?_
      filter_upwards with z
      exact hzetaGauss z
    have hG_int :
        MeasureTheory.Integrable G γn := by
      refine (hF_int.sub hdiff_int).congr ?_
      filter_upwards with z
      dsimp [F, G]
      ring
    have hsub :
        gaussianMean n F - gaussianMean n G = ∫ z, (F z - G z) ∂γn := by
      simp [gaussianMean, γn, MeasureTheory.integral_sub hF_int hG_int]
    rw [hsub]
    have : MeasureTheory.IsProbabilityMeasure γn := by
      dsimp [γn]
      infer_instance
    calc
      |∫ z, (F z - G z) ∂γn|
        ≤ ∫ z, |F z - G z| ∂γn := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _z, 2 * lam ^ 2 ∂γn := by
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
          · exact MeasureTheory.integrable_const (2 * lam ^ 2)
          · exact Filter.Eventually.of_forall (fun z => by
              simpa [F, G] using hzetaGauss z)
      _ = 2 * lam ^ 2 := by
          rw [MeasureTheory.integral_const]
          simp [MeasureTheory.probReal_univ]
  have hzetaInv' := hzetaInv lam hlam0
  have hclipApprox :
      |Probability.avg (fun x : LongCodePoint q R =>
          (Gaussian.distToUnitInterval
            (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2) -
        gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2)|
        ≤
      K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam +
        2 * lam ^ 2 + 2 * lam ^ 2 := by
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          (Gaussian.distToUnitInterval
            (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2) -
        gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2)|
        ≤
        |Probability.avg (fun x : LongCodePoint q R =>
            (Gaussian.distToUnitInterval
              (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2) -
          Probability.avg (fun x : LongCodePoint q R =>
            zetaSmooth lam
              (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x))| +
          |Probability.avg (fun x : LongCodePoint q R =>
              zetaSmooth lam
                (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
            gaussianMean n (fun z => zetaSmooth lam (s z))| +
          |gaussianMean n (fun z => zetaSmooth lam (s z)) -
            gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2)| := by
          have htri1 :=
            abs_sub_le
              (Probability.avg (fun x : LongCodePoint q R =>
                (Gaussian.distToUnitInterval
                  (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2))
              (Probability.avg (fun x : LongCodePoint q R =>
                zetaSmooth lam
                  (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)))
              (gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2))
          have htri2 :=
            abs_sub_le
              (Probability.avg (fun x : LongCodePoint q R =>
                zetaSmooth lam
                  (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)))
              (gaussianMean n (fun z => zetaSmooth lam (s z)))
              (gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2))
          linarith
      _ ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam + 2 * lam ^ 2 + 2 * lam ^ 2 := by
          have hgaussApprox' :
              |gaussianMean n (fun z => zetaSmooth lam (s z)) -
                  gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2)|
                ≤ 2 * lam ^ 2 := by
            simpa [abs_sub_comm] using hgaussApprox
          linarith
  have hlamSq : 4 * lam ^ 2 = τ ^ (1 / 3 : ℝ) := by
    unfold lam
    have hτ_nonneg : 0 ≤ τ := le_of_lt hτ0
    rw [pow_two]
    have hrpow : (τ ^ (1 / 6 : ℝ)) ^ 2 = τ ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hτ_nonneg]
      norm_num
    field_simp
    ring_nf
    rw [hrpow]
  have hconst_le :
      1 + 2 * K * B * d * η ^ d ≤ A ^ d := by
    by_cases hd0 : d = 0
    · subst hd0
      simp [A]
    · have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hd0)
      have hη_ge : 1 ≤ η := le_of_lt hη1
      have hstep :
          1 + 2 * K * B * d * η ^ d ≤ 1 + C * d * η ^ d := by
        dsimp [C]
        have hCd : 2 * K * B ≤ C := by
          dsimp [C]
          exact le_trans (le_of_lt (by nlinarith [hB0, hK0]))
            (le_trans (le_max_right _ _) (le_max_right _ _))
        gcongr
      calc
        1 + 2 * K * B * d * η ^ d ≤ 1 + C * d * η ^ d := hstep
        _ ≤ (2 * C * η) ^ d := one_add_mul_nat_mul_pow_le_two_mul_pow hC1 hη_ge d
        _ ≤ A ^ d := by
              have hA_ge : 2 * C * η ≤ A := by
                dsimp [A]
                nlinarith [le_of_lt hη1, hC1]
              gcongr
  refine ⟨n, s, hs_meas, hs_int, hs_sq_int, ?_, ?_, ?_⟩
  · have hexp_nonneg : 0 ≤ Real.exp (-γ * d) := by positivity
    have hτlt1 : τ < 1 := lt_trans hτ1 (by norm_num)
    calc
      |longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) -
          Gaussian.gaussianNoiseStability n ρ s|
        ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) := hstab
      _ ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
            have hτmono : τ ^ (1 / 2 : ℝ) ≤ τ ^ (1 / 3 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_ge hτ0 (le_of_lt hτlt1)
              norm_num
            calc
              K * d * η ^ d * τ ^ (1 / 2 : ℝ)
                ≤ K * d * η ^ d * τ ^ (1 / 3 : ℝ) := by gcongr
              _ ≤ (C * d * η ^ d) * τ ^ (1 / 3 : ℝ) := by
                    have hcoeff : K * d * η ^ d ≤ C * d * η ^ d := by
                      gcongr
                    gcongr
              _ ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
                    have hη_ge : 1 ≤ η := le_of_lt hη1
                    have hpowC : C * d * η ^ d ≤ (2 * C * η) ^ d := by
                      exact nat_mul_pow_le_two_mul_pow hC1 hη_ge d
                    have hA_ge : (2 * C * η) ^ d ≤ A ^ d := by
                      have hbase : 2 * C * η ≤ A := by
                        dsimp [A]
                        nlinarith [le_of_lt hη1, hC1]
                      gcongr
                    have hpowC' : C * d * η ^ d * τ ^ (1 / 3 : ℝ) ≤ (2 * C * η) ^ d * τ ^ (1 / 3 : ℝ) := by
                      gcongr
                    exact le_trans hpowC' (by gcongr)
      _ ≤ A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d) := by linarith
  · have hdiscTail :
        Probability.avg (fun x : LongCodePoint q R =>
            (Gaussian.distToUnitInterval
              (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2)
          ≤
        Real.exp (-γ * d) := by
      exact avg_distToUnitInterval_sq_smoothedLowDegreePart_le_noteExp
        (q := q) (R := R) γ d hγ0.le hγ1.le hh0 hh1
    have hpow_lam :
        τ ^ (1 / 2 : ℝ) / (τ ^ (1 / 6 : ℝ) / 2) = 2 * τ ^ (1 / 3 : ℝ) := by
      have hrpow :
          τ ^ (1 / 2 : ℝ) = τ ^ (1 / 6 : ℝ) * τ ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hτ0]
        norm_num
      calc
        τ ^ (1 / 2 : ℝ) / (τ ^ (1 / 6 : ℝ) / 2)
            = (τ ^ (1 / 6 : ℝ) * τ ^ (1 / 3 : ℝ)) / (τ ^ (1 / 6 : ℝ) / 2) := by rw [hrpow]
        _ = 2 * τ ^ (1 / 3 : ℝ) := by
              field_simp [hτ0.ne']
    have hmain :
        K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
      unfold lam
      calc
        K * d * η ^ d * τ ^ (1 / 2 : ℝ) / (τ ^ (1 / 6 : ℝ) / 2)
          = 2 * K * d * η ^ d * τ ^ (1 / 3 : ℝ) := by
              have hrewrite :
                  K * d * η ^ d * τ ^ (1 / 2 : ℝ) / (τ ^ (1 / 6 : ℝ) / 2)
                    = K * d * η ^ d * (τ ^ (1 / 2 : ℝ) / (τ ^ (1 / 6 : ℝ) / 2)) := by
                  ring
              rw [hrewrite, hpow_lam]
              ring
        _ ≤ (2 * C * d * η ^ d) * τ ^ (1 / 3 : ℝ) := by
              have hcoeff : 2 * K * d * η ^ d ≤ 2 * C * d * η ^ d := by
                gcongr
              gcongr
        _ ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
              have hη_ge : 1 ≤ η := le_of_lt hη1
              have h2C1 : 1 ≤ 2 * C := by nlinarith [hC1]
              have hpowA :
                  2 * C * d * η ^ d ≤ A ^ d := by
                calc
                  2 * C * d * η ^ d
                    ≤ (2 * (2 * C) * η) ^ d := nat_mul_pow_le_two_mul_pow h2C1 hη_ge d
                  _ = A ^ d := by
                        congr 1
                        ring
              gcongr
    have hlamSq' : 2 * lam ^ 2 + 2 * lam ^ 2 = τ ^ (1 / 3 : ℝ) := by
      calc
        2 * lam ^ 2 + 2 * lam ^ 2 = 4 * lam ^ 2 := by ring
        _ = τ ^ (1 / 3 : ℝ) := hlamSq
    let discTerm : ℝ :=
      Probability.avg (fun x : LongCodePoint q R =>
        (Gaussian.distToUnitInterval
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2)
    let gaussTerm : ℝ :=
      gaussianMean n (fun z => (Gaussian.distToUnitInterval (s z)) ^ 2)
    let errTerm : ℝ :=
      K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam + (2 * lam ^ 2 + 2 * lam ^ 2)
    have hclipApprox_term :
        |discTerm - gaussTerm| ≤ errTerm := by
      dsimp [errTerm]
      simpa [discTerm, gaussTerm, add_assoc] using hclipApprox
    have hgauss_from_clip :
        gaussTerm ≤ discTerm + errTerm := by
      exact le_add_of_abs_sub_le hclipApprox_term
    have hsum_le :
        errTerm ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
      have hτthird_nonneg : 0 ≤ τ ^ (1 / 3 : ℝ) := by
        exact Real.rpow_nonneg hτ0.le _
      have hη_ge : 1 ≤ η := le_of_lt hη1
      have hcoeff :
          1 + 2 * K * d * η ^ d ≤ A ^ d := by
        exact zeta_err_coeff_le hK_le hC1 hη_ge rfl
      have hfrac :
          K * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam = 2 * K * d * η ^ d * τ ^ (1 / 3 : ℝ) := by
        exact zeta_hfrac (K := K) (η := η) (τ := τ) (lam := lam) (d := d) rfl hpow_lam
      dsimp [errTerm]
      rw [zeta_err_term_rewrite hfrac hlamSq']
      exact mul_le_mul_of_nonneg_right hcoeff hτthird_nonneg
    calc
      gaussTerm ≤ discTerm + errTerm := hgauss_from_clip
      _ ≤ Real.exp (-γ * d) + errTerm := by
            have hdiscTail' : discTerm ≤ Real.exp (-γ * d) := by
              change Probability.avg (fun x : LongCodePoint q R =>
                (Gaussian.distToUnitInterval
                  (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ^ 2)
                ≤ Real.exp (-γ * d)
              exact hdiscTail
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_right hdiscTail' errTerm
      _ ≤ Real.exp (-γ * d) + A ^ d * τ ^ (1 / 3 : ℝ) := by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left hsum_le (Real.exp (-γ * d))
      _ = A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d) := by rw [add_comm]
  · calc
      |gaussianMean n s - 1 / q| ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) := hs_mean
      _ ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
            have hτlt1 : τ < 1 := lt_trans hτ1 (by norm_num)
            have hτmono : τ ^ (1 / 2 : ℝ) ≤ τ ^ (1 / 3 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_ge hτ0 (le_of_lt hτlt1)
              norm_num
            calc
              K * d * η ^ d * τ ^ (1 / 2 : ℝ)
                ≤ K * d * η ^ d * τ ^ (1 / 3 : ℝ) := by gcongr
              _ ≤ (C * d * η ^ d) * τ ^ (1 / 3 : ℝ) := by
                    have hcoeff : K * d * η ^ d ≤ C * d * η ^ d := by
                      gcongr
                    gcongr
              _ ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
                    have hη_ge : 1 ≤ η := le_of_lt hη1
                    have hpowC : C * d * η ^ d ≤ (2 * C * η) ^ d := by
                      exact nat_mul_pow_le_two_mul_pow hC1 hη_ge d
                    have hA_ge : (2 * C * η) ^ d ≤ A ^ d := by
                      have hbase : 2 * C * η ≤ A := by
                        dsimp [A]
                        nlinarith [le_of_lt hη1, hC1]
                      gcongr
                    have hpowC' : C * d * η ^ d * τ ^ (1 / 3 : ℝ) ≤ (2 * C * η) ^ d * τ ^ (1 / 3 : ℝ) := by
                      gcongr
                    exact le_trans hpowC' (by gcongr)
      _ ≤ A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d) := by
            have hexp_nonneg : 0 ≤ Real.exp (-γ * d) := by positivity
            linarith

/-- Single-function local soundness for `q ≥ 2` and `0 < ρ < 1`, from a `ζ`-approximation family
and bounded-degree `ζ`-invariance. -/
theorem singleFunctionLocalSoundness_qary_of_zetaInvariance_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hzeta : MooZetaSmoothApproximationFamily zetaSmooth)
    (hinv : MooBoundedDegreeZetaInvarianceQary q ρ zetaSmooth) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_rawLowDegreeApprox_of_two_le
    (q := q) ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_zetaInvariance (q := q) ρ zetaSmooth hzeta hinv)

/-- Folded local soundness with baseline `q · Γ_ρ(1/q)` and error `δ > 0`, for some `τ > 0` and
degree `L`, from a `ζ`-approximation family and bounded-degree `ζ`-invariance. -/
theorem foldedLongCodeLocalSoundness_of_zetaInvariance_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hzeta : MooZetaSmoothApproximationFamily zetaSmooth)
    (hinv : MooBoundedDegreeZetaInvarianceQary q ρ zetaSmooth)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_rawLowDegreeApprox_of_two_le
    (q := q) (R := R) ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_zetaInvariance (q := q) ρ zetaSmooth hzeta hinv)
    δ hδ

/-- If the acceptance probability of the long-code test on the cloud of `u` exceeds
`q · Γ_ρ(1/q) + δ`, then for some `τ > 0` and degree `L` some coordinate has degree-`≤ L` influence
at least `τ` on some answer fiber of the cloud (the candidate set is nonempty). The hypotheses are a
`ζ`-approximation family and bounded-degree `ζ`-invariance. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_zetaInvariance_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hzeta : MooZetaSmoothApproximationFamily zetaSmooth)
    (hinv : MooBoundedDegreeZetaInvarianceQary q ρ zetaSmooth)
    (δ : ℝ) (hδ : 0 < δ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc :
      ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) + δ <
        longCodeCloudAcceptance (q := q) G ρ F u) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      (longCodeCandidateSet
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_of_rawLowDegreeApprox_of_two_le
    (q := q) (R := R) G ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_zetaInvariance (q := q) ρ zetaSmooth hzeta hinv)
    δ hδ F hF hacc

end

end
end UniqueGames
