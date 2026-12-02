import Games.DinurSteurer.Relaxation
import Probability.FDist.CorrelatedSampling.Basic

/-!
# Correlated sampling in the Dinur–Steurer rounding proof

This file formalizes the last step of the proof of the approximation theorem for general
projection games in Dinur–Steurer, *Analytical approach to parallel repetition*
(arXiv:1305.1979), §4.1: from a vector assignment whose slices cover every vertex uniformly,
correlated sampling over the slices produces a single assignment of large value (Lemma 4.4).

The file starts with the `min`-versus-`max` inequality (Lemma 4.7), then builds the threshold
slices of Lemma 4.3, the equalization that adds one slice per vertex so that every vertex is
covered equally, and the finite first-common-hit sampler over a histogram of slice weights. Its
bound passes to the limit of infinitely many trials, and the resulting ratio is written in the
paper's `φ(x) = 2√x / (1 + x)` form.

## Main results

* `dinurSteurer_min_vs_max`: Lemma 4.7.
* `dinurSteurer_vectorCollisionSquareFor_le_phi_collisionValueSq`: the correlated-sampling bound
  for a vector assignment, in `φ` form.
* `dinurSteurer_tensorCollisionSquareFor_le_phi_collisionValueSq`: the same bound for the
  relaxation of a tensor product game.
* `dinurSteurer_collisionValueSq_tensor_le_phi`: Theorem 1.8,
  `‖G ⊗ H‖² ≤ φ(‖G‖²) · ‖H‖²` for projection games `G`, `H`.
-/

namespace Games.DinurSteurer

open scoped BigOperators

noncomputable section

namespace Relaxation
open Probability

open FDist.CorrProtocolApprox
open MeasureTheory

/--
Lemma 4.7 of Dinur–Steurer (`min` versus `max`), for a finite law `μ`.  Let `A, B ≥ 0` be the
two endpoint masses and `0 ≤ Z ≤ 1` the acceptance indicator.  If
`E[Z · min A B] ≥ (1 - γ) · E[(A + B) / 2]` with `0 ≤ γ ≤ 1`, then
`E[Z · min A B] ≥ (1 - γ) / (1 + γ) · E[max A B]`.  The `max` term is the mass of the union event
that serves as denominator of the same-first-hit probability in correlated sampling.
-/
theorem dinurSteurer_min_vs_max
    {Ω : Type*} [Fintype Ω]
    (μ : FDist Ω) (A B Z : Ω → ℝ)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcond :
      (∑ ω, (μ.p ω : ℝ) * (Z ω * min (A ω) (B ω))) ≥
        (1 - γ) * (∑ ω, (μ.p ω : ℝ) * ((A ω + B ω) / 2))) :
    (∑ ω, (μ.p ω : ℝ) * (Z ω * min (A ω) (B ω))) ≥
      ((1 - γ) / (1 + γ)) *
        (∑ ω, (μ.p ω : ℝ) * max (A ω) (B ω)) := by
  let M : ℝ := ∑ ω, (μ.p ω : ℝ) * (Z ω * min (A ω) (B ω))
  let C : ℝ := ∑ ω, (μ.p ω : ℝ) * ((A ω + B ω) / 2)
  let Emax : ℝ := ∑ ω, (μ.p ω : ℝ) * max (A ω) (B ω)
  let Emin : ℝ := ∑ ω, (μ.p ω : ℝ) * min (A ω) (B ω)
  have hp0 : ∀ ω, 0 ≤ (μ.p ω : ℝ) := fun ω => NNReal.coe_nonneg _
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp0 ω)
      (mul_nonneg (hZ0 ω) (le_min (hA0 ω) (hB0 ω)))
  have hM_le_Emin : M ≤ Emin := by
    dsimp [M, Emin]
    exact Finset.sum_le_sum fun ω _ => by
      have hmin : 0 ≤ min (A ω) (B ω) := le_min (hA0 ω) (hB0 ω)
      have hpoint := mul_le_mul_of_nonneg_right (hZ1 ω) hmin
      have hpoint' : Z ω * min (A ω) (B ω) ≤ min (A ω) (B ω) := by
        simpa using hpoint
      exact mul_le_mul_of_nonneg_left hpoint' (hp0 ω)
  have hsum : Emax + Emin = 2 * C := by
    dsimp [Emax, Emin, C]
    calc
      (∑ ω, (μ.p ω : ℝ) * max (A ω) (B ω)) +
          ∑ ω, (μ.p ω : ℝ) * min (A ω) (B ω) =
          ∑ ω, (μ.p ω : ℝ) *
            (max (A ω) (B ω) + min (A ω) (B ω)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro ω _hω
              rw [← mul_add]
      _ = ∑ ω, (μ.p ω : ℝ) * (A ω + B ω) := by
            apply Finset.sum_congr rfl
            intro ω _hω
            rw [max_add_min]
      _ = 2 * (∑ ω, (μ.p ω : ℝ) * ((A ω + B ω) / 2)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
  have hM_C : M ≥ (1 - γ) * C := by
    simpa [M, C] using hcond
  have hEmax : Emax ≤ 2 * C - M := by
    linarith [hsum, hM_le_Emin]
  have hden : 0 < 1 + γ := by
    linarith
  have hnum : 0 ≤ 1 - γ := by
    linarith
  have hcross : M * (1 + γ) ≥ (1 - γ) * Emax := by
    nlinarith [hM_C, hEmax]
  have hquot : ((1 - γ) * Emax) / (1 + γ) ≤ M := by
    apply (div_le_iff₀ hden).2
    nlinarith [hcross]
  calc
    M ≥ ((1 - γ) * Emax) / (1 + γ) := hquot
    _ = ((1 - γ) / (1 + γ)) * Emax := by ring

/-- For a vector assignment whose slices cover every vertex with the same total mass `lam > 0`,
the label distribution at `y` with weights `b ↦ (∑ ω, ρ(ω) · F(y, b, ω)) / lam`. -/

noncomputable def dinurSteurer_normalizedSliceLabelDist
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) = lam)
    (y : Y) : FDist B := by
  classical
  have hnum0 (b : B) :
      0 ≤ ∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω := by
    apply Finset.sum_nonneg
    intro ω _hω
    exact mul_nonneg (NNReal.coe_nonneg _) (F.nonneg y b ω)
  have hdiv0 (b : B) :
      0 ≤ (∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam :=
    div_nonneg (hnum0 b) (le_of_lt hlam)
  have hmass :
      ∑ b : B, Real.toNNReal
          ((∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_sum]
    calc
      (∑ b : B, (Real.toNNReal
          ((∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam) : ℝ)) =
          ∑ b : B,
            (∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Real.coe_toNNReal _ (hdiv0 b)]
      _ =
          (∑ b : B, ∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam := by
        rw [Finset.sum_div]
      _ =
          (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω)) / lam := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [Finset.mul_sum]
      _ = lam / lam := by rw [hcoverage y]
      _ = 1 := by field_simp
  exact
    { p := fun b =>
        Real.toNNReal
          ((∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam)
      mass_one := hmass }

@[simp]
theorem dinurSteurer_normalizedSliceLabelDist_apply
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) = lam)
    (y : Y) (b : B) :
    ((dinurSteurer_normalizedSliceLabelDist F hlam hcoverage y).p b : ℝ) =
      (∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam := by
  classical
  have hnum0 :
      0 ≤ ∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω := by
    apply Finset.sum_nonneg
    intro ω _hω
    exact mul_nonneg (NNReal.coe_nonneg _) (F.nonneg y b ω)
  have hdiv0 :
      0 ≤ (∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam :=
    div_nonneg hnum0 (le_of_lt hlam)
  change (Real.toNNReal
      ((∑ ω, (F.ρ.p ω : ℝ) * F.f y b ω) / lam) : ℝ) = _
  rw [Real.coe_toNNReal _ hdiv0]

/-- For a `0/1`-valued deterministic vector assignment, squared coverage equals coverage: if
every vertex has squared coverage `lam`, its unsquared coverage is also `lam`.  This converts the
squared coverage used by the vector relaxation into the coverage needed by correlated sampling. -/
theorem dinurSteurer_deterministicSlice_coverage
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω)
    (h01 : ∀ y b ω, F.f y b ω = 0 ∨ F.f y b ω = 1)
    (hdet : ∀ y b₁ b₂ ω,
      F.f y b₁ ω ≠ 0 → F.f y b₂ ω ≠ 0 → b₁ = b₂)
    {lam : ℝ}
    (hcoverageSq : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 = lam) :
    ∀ y : Y, ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) = lam := by
  classical
  have hsq : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 =
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) := by
    intro y
    have hpoint : ∀ ω : Ω, (∑ b, F.f y b ω) ^ 2 = ∑ b, F.f y b ω := by
      intro ω
      by_cases hsupport : ∃ b, F.f y b ω ≠ 0
      · obtain ⟨b₀, hb₀⟩ := hsupport
        have hb₀one : F.f y b₀ ω = 1 :=
          (h01 y b₀ ω).resolve_left hb₀
        have hsum : ∑ b, F.f y b ω = 1 := by
          rw [Finset.sum_eq_single b₀]
          · exact hb₀one
          · intro b _hb hne
            have hzero : F.f y b ω = 0 := by
              by_contra hnonzero
              exact hne (hdet y b₀ b ω hb₀ hnonzero).symm
            exact hzero
          · intro hb₀mem
            exact False.elim (hb₀mem (Finset.mem_univ b₀))
        rw [hsum]
        norm_num
      · have hzero : ∀ b, F.f y b ω = 0 := by
          intro b
          by_contra hnonzero
          exact hsupport ⟨b, hnonzero⟩
        simp [hzero]
    apply Finset.sum_congr rfl
    intro ω _hω
    rw [hpoint ω]
  intro y
  rw [← hsq y, hcoverageSq y]

/-- Integrating the threshold indicator `1[τ < h(y, b)²]` over `τ ∈ [0, 1]` gives `h(y, b)²`,
for `0 ≤ h ≤ 1`. -/

theorem dinurSteurer_threshold_label_integral
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1)
    (y : Y) (b : B) :
    (∫ τ in (0 : ℝ)..1,
      dinurSteurer_thresholdAssignment h τ y b) =
      (h y b) ^ 2 := by
  calc
    (∫ τ in (0 : ℝ)..1,
      dinurSteurer_thresholdAssignment h τ y b) =
        ∫ τ in (0 : ℝ)..1,
          dinurSteurer_thresholdAssignment h τ y b *
            dinurSteurer_thresholdAssignment h τ y b := by
              apply intervalIntegral.integral_congr
              intro τ _hτ
              by_cases ht : τ < (h y b) ^ 2 <;>
                simp [dinurSteurer_thresholdAssignment, ht]
    _ = (h y b) ^ 2 := by
      simpa [dinurSteurer_thresholdAssignment] using
        (dinurSteurer_threshold_overlap_strict
          (h0 y b) (h1 y b) (h0 y b) (h1 y b))

/-- For a fractional assignment with `∑ b, h(y, b)² = lam > 0` at every vertex, the label
distribution at `y` with weights `h(y, b)² / lam`: the integrated threshold law. -/

noncomputable def dinurSteurer_thresholdLabelDist
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y, ∑ b, h y b ^ 2 = lam)
    (y : Y) : FDist B := by
  classical
  have hnum0 (b : B) : 0 ≤ h y b ^ 2 := sq_nonneg _
  have hdiv0 (b : B) : 0 ≤ h y b ^ 2 / lam :=
    div_nonneg (hnum0 b) (le_of_lt hlam)
  have hmass : ∑ b : B, Real.toNNReal (h y b ^ 2 / lam) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_sum]
    calc
      (∑ b : B, (Real.toNNReal (h y b ^ 2 / lam) : ℝ)) =
          ∑ b : B, h y b ^ 2 / lam := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Real.coe_toNNReal _ (hdiv0 b)]
      _ = (∑ b : B, h y b ^ 2) / lam := by
        rw [Finset.sum_div]
      _ = lam / lam := by rw [hcoverage y]
      _ = 1 := by field_simp
  exact
    { p := fun b => Real.toNNReal (h y b ^ 2 / lam)
      mass_one := hmass }

@[simp]
theorem dinurSteurer_thresholdLabelDist_apply
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y, ∑ b, h y b ^ 2 = lam)
    (y : Y) (b : B) :
    ((dinurSteurer_thresholdLabelDist h hlam hcoverage y).p b : ℝ) =
      h y b ^ 2 / lam := by
  classical
  have hdiv0 : 0 ≤ h y b ^ 2 / lam :=
    div_nonneg (sq_nonneg _) (le_of_lt hlam)
  change (Real.toNNReal (h y b ^ 2 / lam) : ℝ) = _
  rw [Real.coe_toNNReal _ hdiv0]

/-- For a vector assignment with selected labels `σ` and selected-label coverage `lam > 0` at
every vertex, the slice distribution at `y` with weights `ρ(ω) · F(y, σ ω y, ω)² / lam`.  The
slice index is kept because the constraint is evaluated on the labels that slice selects. -/
noncomputable def dinurSteurer_thresholdSliceDist
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 = lam)
    (y : Y) : FDist Ω := by
  classical
  have hnum0 (ω : Ω) :
      0 ≤ (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 :=
    mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  have hdiv0 (ω : Ω) :
      0 ≤ ((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam :=
    div_nonneg (hnum0 ω) (le_of_lt hlam)
  have hmass :
      ∑ ω : Ω, Real.toNNReal
          (((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_sum]
    calc
      (∑ ω : Ω, (Real.toNNReal
          (((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam) : ℝ)) =
          ∑ ω : Ω,
            ((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [Real.coe_toNNReal _ (hdiv0 ω)]
      _ =
          (∑ ω : Ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam := by
        rw [Finset.sum_div]
      _ = lam / lam := by rw [hcoverage y]
      _ = 1 := by field_simp
  exact
    { p := fun ω =>
        Real.toNNReal
          (((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam)
      mass_one := hmass }

@[simp]
theorem dinurSteurer_thresholdSliceDist_apply
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 = lam)
    (y : Y) (ω : Ω) :
    ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y).p ω : ℝ) =
      ((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam := by
  classical
  have hdiv0 :
      0 ≤ ((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam :=
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
      (le_of_lt hlam)
  change (Real.toNNReal
      (((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / lam) : ℝ) = _
  rw [Real.coe_toNNReal _ hdiv0]

/-- One histogram trial hits both `D` and `E` at a symbol satisfying `Q` with probability
`(1/|S|) · ∑_{s ∈ Q} min (D s) (E s)`, when all point masses are cutpoints. -/

theorem dinurSteurer_histTrial_intersection_prob
    {S : Type*} [Fintype S] [Nonempty S]
    {Cuts : Finset ℝ}
    (D E : FDist S)
    (hcutsD : ∀ s : S, (D.p s : ℝ) ∈ Cuts)
    (hcutsE : ∀ s : S, (E.p s : ℝ) ∈ Cuts)
    (h0 : 0 ∈ Cuts) (h1 : 1 ∈ Cuts)
    (hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1)
    (Q : S → Prop)
    [DecidablePred Q]
    [DecidablePred (fun a : HistAtom S Cuts =>
      Q a.1 ∧ histHit D a ∧ histHit E a)] :
    (histTrial S Cuts h0 h1 hCuts01).prob
        (fun a => Q a.1 ∧ histHit D a ∧ histHit E a)
      =
        (1 / (Fintype.card S : ℝ)) *
          ∑ s : S, if Q s then
            min (D.p s : ℝ) (E.p s : ℝ) else 0 := by
  classical
  have hprob :
      (histTrial S Cuts h0 h1 hCuts01).prob
          (fun a : HistAtom S Cuts =>
            Q a.1 ∧ histHit D a ∧ histHit E a)
        =
        (histTrial S Cuts h0 h1 hCuts01).prob
          (fun a : HistAtom S Cuts =>
            (fun s c => Q s ∧ histHit D (s, c) ∧ histHit E (s, c)) a.1 a.2) := by
    apply FDist.prob_congr
    intro a
    cases a
    rfl
  rw [hprob]
  rw [histTrial_event_prob_eq_sum_len
    (E := fun s c => Q s ∧ histHit D (s, c) ∧ histHit E (s, c))
    h0 h1 hCuts01]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro s _hs
  by_cases hQ : Q s
  · simp only [hQ, true_and]
    have hmin : min (D.p s : ℝ) (E.p s : ℝ) ∈ Cuts := by
      rcases le_total (D.p s : ℝ) (E.p s : ℝ) with h | h
      · simpa [min_eq_left h] using hcutsD s
      · simpa [min_eq_right h] using hcutsE s
    have hfilter :
        (Finset.univ.filter (fun c : HistCell Cuts =>
          histHit D (s, c) ∧ histHit E (s, c))) =
          Finset.univ.filter (fun c : HistCell Cuts =>
            c.hi.1 ≤ min (D.p s : ℝ) (E.p s : ℝ)) := by
      ext c
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, histHit]
      by_cases hDE : (D.p s : ℝ) ≤ (E.p s : ℝ)
      · rw [min_eq_left hDE]
        constructor
        · intro h
          exact h.1
        · intro h
          exact ⟨h, le_trans h hDE⟩
      · have hED : (E.p s : ℝ) ≤ (D.p s : ℝ) := le_of_not_ge hDE
        rw [min_eq_right hED]
        constructor
        · intro h
          exact h.2
        · intro h
          exact ⟨le_trans h hED, h⟩
    rw [hfilter]
    exact HistCell.sum_len_below_cut hmin h0 hCuts01
  · simp [hQ]

/-- One histogram trial hits `D` or `E` with probability `(1/|S|) · ∑ s, max (D s) (E s)`, when
all point masses are cutpoints.  This is the denominator of the first-hit probability. -/

theorem dinurSteurer_histTrial_union_prob
    {S : Type*} [Fintype S] [Nonempty S]
    {Cuts : Finset ℝ}
    (D E : FDist S)
    (hcutsD : ∀ s : S, (D.p s : ℝ) ∈ Cuts)
    (hcutsE : ∀ s : S, (E.p s : ℝ) ∈ Cuts)
    (h0 : 0 ∈ Cuts) (h1 : 1 ∈ Cuts)
    (hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1)
    [DecidablePred (fun a : HistAtom S Cuts => histUnionHit D E a)] :
    (histTrial S Cuts h0 h1 hCuts01).prob (fun a => histUnionHit D E a)
      =
        (1 / (Fintype.card S : ℝ)) *
          ∑ s : S, max (D.p s : ℝ) (E.p s : ℝ) := by
  classical
  have hprob :
      (histTrial S Cuts h0 h1 hCuts01).prob
          (fun a : HistAtom S Cuts => histUnionHit D E a)
        =
        (histTrial S Cuts h0 h1 hCuts01).prob
          (fun a : HistAtom S Cuts =>
            (fun s c => histHit D (s, c) ∨ histHit E (s, c)) a.1 a.2) := by
    apply FDist.prob_congr
    intro a
    cases a
    rfl
  rw [hprob]
  rw [histTrial_event_prob_eq_sum_len
    (E := fun s c => histHit D (s, c) ∨ histHit E (s, c))
    h0 h1 hCuts01]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro s _hs
  have hmax : max (D.p s : ℝ) (E.p s : ℝ) ∈ Cuts := by
    rcases le_total (D.p s : ℝ) (E.p s : ℝ) with h | h
    · simpa [max_eq_right h] using hcutsE s
    · simpa [max_eq_left h] using hcutsD s
  have hfilter :
      (Finset.univ.filter (fun c : HistCell Cuts =>
        histHit D (s, c) ∨ histHit E (s, c))) =
        Finset.univ.filter (fun c : HistCell Cuts =>
          c.hi.1 ≤ max (D.p s : ℝ) (E.p s : ℝ)) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, histHit]
    by_cases hDE : (D.p s : ℝ) ≤ (E.p s : ℝ)
    · rw [max_eq_right hDE]
      constructor
      · intro h
        rcases h with hD | hE
        · exact le_trans hD hDE
        · exact hE
      · intro h
        exact Or.inr h
    · have hED : (E.p s : ℝ) ≤ (D.p s : ℝ) := le_of_not_ge hDE
      rw [max_eq_left hED]
      constructor
      · intro h
        rcases h with hD | hE
        · exact hD
        · exact le_trans hE hED
      · intro h
        exact Or.inl h
  rw [hfilter]
  exact HistCell.sum_len_below_cut hmax h0 hCuts01

/-- The probability that one histogram trial hits both threshold slice distributions at a
slice satisfying `Q` is the scaled `min` of the two endpoint square masses, summed over the slices
in `Q`.  The predicate `Q` is on the slice index so that it can be the projection constraint on
the labels selected by `σ`. -/
theorem dinurSteurer_thresholdSlice_intersection_prob
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty Ω]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 = lam)
    (y₁ y₂ : Y)
    {Cuts : Finset ℝ}
    (hcuts₁ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁).p ω : ℝ) ∈ Cuts)
    (hcuts₂ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂).p ω : ℝ) ∈ Cuts)
    (h0 : 0 ∈ Cuts) (h1 : 1 ∈ Cuts)
    (hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1)
    (Q : Ω → Prop) [DecidablePred Q]
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        Q a.1 ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)] :
    (histTrial Ω Cuts h0 h1 hCuts01).prob
        (fun a => Q a.1 ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)
      =
        (1 / (Fintype.card Ω : ℝ)) *
          ((∑ ω : Ω, if Q ω then
            (F.ρ.p ω : ℝ) *
              min ((F.f y₁ (σ ω y₁) ω) ^ 2)
                ((F.f y₂ (σ ω y₂) ω) ^ 2)
            else 0) / lam) := by
  classical
  let D₁ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁
  let D₂ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂
  have hbase :=
    dinurSteurer_histTrial_intersection_prob
      (S := Ω) D₁ D₂ hcuts₁ hcuts₂ h0 h1 hCuts01 Q
  have hD₁ : ∀ ω : Ω,
      (D₁.p ω : ℝ) =
        ((F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2) / lam := by
    intro ω
    exact dinurSteurer_thresholdSliceDist_apply
      F σ hlam hcoverage y₁ ω
  have hD₂ : ∀ ω : Ω,
      (D₂.p ω : ℝ) =
        ((F.ρ.p ω : ℝ) * (F.f y₂ (σ ω y₂) ω) ^ 2) / lam := by
    intro ω
    exact dinurSteurer_thresholdSliceDist_apply
      F σ hlam hcoverage y₂ ω
  have hmin : ∀ ω : Ω,
      min (D₁.p ω : ℝ) (D₂.p ω : ℝ) =
        ((F.ρ.p ω : ℝ) *
          min ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam := by
    intro ω
    rw [hD₁ ω, hD₂ ω]
    have hp : 0 ≤ (F.ρ.p ω : ℝ) := NNReal.coe_nonneg _
    have hc : 0 ≤ (F.ρ.p ω : ℝ) / lam :=
      div_nonneg hp hlam.le
    calc
      min (((F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2) / lam)
          (((F.ρ.p ω : ℝ) * (F.f y₂ (σ ω y₂) ω) ^ 2) / lam) =
          min (((F.ρ.p ω : ℝ) / lam) * ((F.f y₁ (σ ω y₁) ω) ^ 2))
            (((F.ρ.p ω : ℝ) / lam) * ((F.f y₂ (σ ω y₂) ω) ^ 2)) := by
              congr 1 <;> ring
      _ = ((F.ρ.p ω : ℝ) / lam) *
          min ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2) := by
              rw [mul_min_of_nonneg _ _ hc]
      _ = ((F.ρ.p ω : ℝ) *
          min ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam := by ring
  have hsum :
      (∑ ω : Ω, if Q ω then min (D₁.p ω : ℝ) (D₂.p ω : ℝ) else 0) =
        (∑ ω : Ω, if Q ω then
          ((F.ρ.p ω : ℝ) *
            min ((F.f y₁ (σ ω y₁) ω) ^ 2)
              ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam else 0) := by
    apply Finset.sum_congr rfl
    intro ω _hω
    by_cases hQ : Q ω <;> simp [hQ, hmin ω]
  have hsumdiv :
      (∑ ω : Ω, if Q ω then
        ((F.ρ.p ω : ℝ) *
          min ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam else 0) =
      (∑ ω : Ω, if Q ω then
        (F.ρ.p ω : ℝ) *
          min ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2) else 0) / lam := by
    calc
      (∑ ω : Ω, if Q ω then
        ((F.ρ.p ω : ℝ) *
          min ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam else 0) =
          ∑ ω : Ω, (if Q ω then
            (F.ρ.p ω : ℝ) *
              min ((F.f y₁ (σ ω y₁) ω) ^ 2)
                ((F.f y₂ (σ ω y₂) ω) ^ 2) else 0) / lam := by
            apply Finset.sum_congr rfl
            intro ω _hω
            by_cases hQ : Q ω <;> simp [hQ]
      _ = (∑ ω : Ω, if Q ω then
          (F.ρ.p ω : ℝ) *
            min ((F.f y₁ (σ ω y₁) ω) ^ 2)
              ((F.f y₂ (σ ω y₂) ω) ^ 2) else 0) / lam := by
            rw [Finset.sum_div]
  rw [hbase, hsum, hsumdiv]

/-- The probability that one histogram trial hits either threshold slice distribution is the
scaled sum of the `max` of the two endpoint square masses. -/

theorem dinurSteurer_thresholdSlice_union_prob
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty Ω]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 = lam)
    (y₁ y₂ : Y)
    {Cuts : Finset ℝ}
    (hcuts₁ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁).p ω : ℝ) ∈ Cuts)
    (hcuts₂ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂).p ω : ℝ) ∈ Cuts)
    (h0 : 0 ∈ Cuts) (h1 : 1 ∈ Cuts)
    (hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1)
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        histUnionHit
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)] :
    (histTrial Ω Cuts h0 h1 hCuts01).prob
        (fun a =>
          histUnionHit
            (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
            (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)
      =
        (1 / (Fintype.card Ω : ℝ)) *
          ((∑ ω : Ω,
            (F.ρ.p ω : ℝ) *
              max ((F.f y₁ (σ ω y₁) ω) ^ 2)
                ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam) := by
  classical
  let D₁ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁
  let D₂ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂
  have hbase :=
    dinurSteurer_histTrial_union_prob
      (S := Ω) D₁ D₂ hcuts₁ hcuts₂ h0 h1 hCuts01
  have hD₁ : ∀ ω : Ω,
      (D₁.p ω : ℝ) =
        ((F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2) / lam := by
    intro ω
    exact dinurSteurer_thresholdSliceDist_apply
      F σ hlam hcoverage y₁ ω
  have hD₂ : ∀ ω : Ω,
      (D₂.p ω : ℝ) =
        ((F.ρ.p ω : ℝ) * (F.f y₂ (σ ω y₂) ω) ^ 2) / lam := by
    intro ω
    exact dinurSteurer_thresholdSliceDist_apply
      F σ hlam hcoverage y₂ ω
  have hmax : ∀ ω : Ω,
      max (D₁.p ω : ℝ) (D₂.p ω : ℝ) =
        ((F.ρ.p ω : ℝ) *
          max ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam := by
    intro ω
    rw [hD₁ ω, hD₂ ω]
    have hp : 0 ≤ (F.ρ.p ω : ℝ) := NNReal.coe_nonneg _
    have hc : 0 ≤ (F.ρ.p ω : ℝ) / lam :=
      div_nonneg hp hlam.le
    calc
      max (((F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2) / lam)
          (((F.ρ.p ω : ℝ) * (F.f y₂ (σ ω y₂) ω) ^ 2) / lam) =
          max (((F.ρ.p ω : ℝ) / lam) * ((F.f y₁ (σ ω y₁) ω) ^ 2))
            (((F.ρ.p ω : ℝ) / lam) * ((F.f y₂ (σ ω y₂) ω) ^ 2)) := by
              congr 1 <;> ring
      _ = ((F.ρ.p ω : ℝ) / lam) *
          max ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2) := by
              rw [mul_max_of_nonneg _ _ hc]
      _ = ((F.ρ.p ω : ℝ) *
          max ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam := by ring
  have hsumdiv :
      (∑ ω : Ω,
        ((F.ρ.p ω : ℝ) *
          max ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam) =
      (∑ ω : Ω,
        (F.ρ.p ω : ℝ) *
          max ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam := by
    rw [Finset.sum_div]
  rw [hbase]
  change
    (1 / (Fintype.card Ω : ℝ)) *
        ∑ ω : Ω, max (D₁.p ω : ℝ) (D₂.p ω : ℝ) =
      _
  apply congrArg (fun z : ℝ => (1 / (Fintype.card Ω : ℝ)) * z)
  rw [show (∑ ω : Ω, max (D₁.p ω : ℝ) (D₂.p ω : ℝ)) =
      ∑ ω : Ω, ((F.ρ.p ω : ℝ) *
        max ((F.f y₁ (σ ω y₁) ω) ^ 2)
          ((F.f y₂ (σ ω y₂) ω) ^ 2)) / lam by
        apply Finset.sum_congr rfl
        intro ω _hω
        exact hmax ω]
  exact hsumdiv

/-- One-trial ratio for an edge: Lemma 4.7 applied after the threshold integral.  The
hypothesis keeps the constraint predicate on the slice index; the conclusion is a lower bound on
the probability of the constrained intersection event relative to the union event, the two events
used by the first-hit recursion. -/
theorem dinurSteurer_thresholdSlice_oneShot_ratio
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty Ω]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 = lam)
    (y₁ y₂ : Y)
    {Cuts : Finset ℝ}
    (hcuts₁ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁).p ω : ℝ) ∈ Cuts)
    (hcuts₂ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂).p ω : ℝ) ∈ Cuts)
    (h0 : 0 ∈ Cuts) (h1 : 1 ∈ Cuts)
    (hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1)
    (Q : Ω → Prop) [DecidablePred Q]
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        Q a.1 ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)]
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        histUnionHit
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcond :
      ∑ ω, (F.ρ.p ω : ℝ) *
          ((if Q ω then (1 : ℝ) else 0) *
            min ((F.f y₁ (σ ω y₁) ω) ^ 2)
              ((F.f y₂ (σ ω y₂) ω) ^ 2)) ≥
        (1 - γ) *
          (∑ ω, (F.ρ.p ω : ℝ) *
            (((F.f y₁ (σ ω y₁) ω) ^ 2 +
                (F.f y₂ (σ ω y₂) ω) ^ 2) / 2))) :
    (histTrial Ω Cuts h0 h1 hCuts01).prob
        (fun a => Q a.1 ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a) ≥
      ((1 - γ) / (1 + γ)) *
        (histTrial Ω Cuts h0 h1 hCuts01).prob
          (fun a =>
            histUnionHit
              (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
              (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a) := by
  classical
  let D₁ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁
  let D₂ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂
  let ν : FDist (HistAtom Ω Cuts) := histTrial Ω Cuts h0 h1 hCuts01
  let H : HistAtom Ω Cuts → Prop := fun a =>
    Q a.1 ∧ histHit D₁ a ∧ histHit D₂ a
  let U : HistAtom Ω Cuts → Prop := fun a => histUnionHit D₁ D₂ a
  let A : Ω → ℝ := fun ω => (F.f y₁ (σ ω y₁) ω) ^ 2
  let B : Ω → ℝ := fun ω => (F.f y₂ (σ ω y₂) ω) ^ 2
  let Z : Ω → ℝ := fun ω => if Q ω then 1 else 0
  let M : ℝ := ∑ ω, (F.ρ.p ω : ℝ) * (Z ω * min (A ω) (B ω))
  let E : ℝ := ∑ ω, (F.ρ.p ω : ℝ) * max (A ω) (B ω)
  have hA0 : ∀ ω, 0 ≤ A ω := by
    intro ω
    exact sq_nonneg _
  have hB0 : ∀ ω, 0 ≤ B ω := by
    intro ω
    exact sq_nonneg _
  have hZ0 : ∀ ω, 0 ≤ Z ω := by
    intro ω
    by_cases hQ : Q ω <;> simp [Z, hQ]
  have hZ1 : ∀ ω, Z ω ≤ 1 := by
    intro ω
    by_cases hQ : Q ω <;> simp [Z, hQ]
  have hcond' :
      (∑ ω, (F.ρ.p ω : ℝ) * (Z ω * min (A ω) (B ω))) ≥
        (1 - γ) *
          (∑ ω, (F.ρ.p ω : ℝ) * ((A ω + B ω) / 2)) := by
    simpa [A, B, Z] using hcond
  have hratio' :=
    dinurSteurer_min_vs_max F.ρ A B Z hA0 hB0 hZ0 hZ1 hγ0 hγ1 hcond'
  have hratio : M ≥ ((1 - γ) / (1 + γ)) * E := by
    simpa [M, E] using hratio'
  have hgood :=
    dinurSteurer_thresholdSlice_intersection_prob
      F σ hlam hcoverage y₁ y₂ hcuts₁ hcuts₂ h0 h1 hCuts01 Q
  have hunion :=
    dinurSteurer_thresholdSlice_union_prob
      F σ hlam hcoverage y₁ y₂ hcuts₁ hcuts₂ h0 h1 hCuts01
  have hgood' : ν.prob H = (1 / (Fintype.card Ω : ℝ)) * (M / lam) := by
    simpa [ν, H, D₁, D₂, M, A, B, Z] using hgood
  have hunion' : ν.prob U = (1 / (Fintype.card Ω : ℝ)) * (E / lam) := by
    simpa [ν, U, D₁, D₂, E, A, B] using hunion
  have hcard : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hscale : 0 ≤ (1 / (Fintype.card Ω : ℝ)) / lam :=
    div_nonneg (by positivity) hlam.le
  have hprob :
      (1 / (Fintype.card Ω : ℝ)) * (M / lam) ≥
        ((1 - γ) / (1 + γ)) *
          ((1 / (Fintype.card Ω : ℝ)) * (E / lam)) := by
    have hmul := mul_le_mul_of_nonneg_left hratio hscale
    calc
      (1 / (Fintype.card Ω : ℝ)) * (M / lam) =
          ((1 / (Fintype.card Ω : ℝ)) / lam) * M := by ring
      _ ≥ ((1 / (Fintype.card Ω : ℝ)) / lam) *
          (((1 - γ) / (1 + γ)) * E) := hmul
      _ = ((1 - γ) / (1 + γ)) *
          ((1 / (Fintype.card Ω : ℝ)) * (E / lam)) := by ring
  calc
    (histTrial Ω Cuts h0 h1 hCuts01).prob
          (fun a => Q a.1 ∧
            histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
            histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a) =
        ν.prob H := by rfl
    _ ≥ ((1 - γ) / (1 + γ)) * ν.prob U := by
      rw [hgood', hunion']
      exact hprob
    _ = ((1 - γ) / (1 + γ)) *
        (histTrial Ω Cuts h0 h1 hCuts01).prob
          (fun a =>
            histUnionHit
              (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
              (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a) := by
      rfl

/-- The first-common-hit event for `N` histogram trials: some trial `k` satisfies `H`, and no
earlier trial hits `D` or `E`.  This is the finite version of the paper's event that the first
sample accepted by either player is accepted by both. -/

def dinurSteurer_firstUnionEvent
    {N : ℕ} {S : Type*} [Fintype S] {Cuts : Finset ℝ}
    (D E : FDist S) (H : HistAtom S Cuts → Prop)
    (trials : Fin N → HistAtom S Cuts) : Prop :=
  ∃ k : Fin N, H (trials k) ∧
    ∀ l : Fin N, l < k → ¬ histUnionHit D E (trials l)

/-- The first-common-hit event is decidable. -/
instance dinurSteurer_firstUnionEvent_decidable
    {N : ℕ} {S : Type*} [Fintype S] {Cuts : Finset ℝ}
    (D E : FDist S) (H : HistAtom S Cuts → Prop)
    [DecidablePred (fun a : HistAtom S Cuts => histUnionHit D E a)]
    [DecidablePred H] :
    DecidablePred (fun trials : Fin N → HistAtom S Cuts =>
      dinurSteurer_firstUnionEvent D E H trials) := by
  classical
  unfold dinurSteurer_firstUnionEvent
  infer_instance

theorem dinurSteurer_firstUnionEvent_finSnoc_iff
    {N : ℕ} {S : Type*} [Fintype S] {Cuts : Finset ℝ}
    (D E : FDist S) (H : HistAtom S Cuts → Prop)
    (trials : Fin N → HistAtom S Cuts) (a : HistAtom S Cuts) :
    dinurSteurer_firstUnionEvent D E H (FDist.finSnoc trials a) ↔
      dinurSteurer_firstUnionEvent D E H trials ∨
        ((∀ k : Fin N, ¬ histUnionHit D E (trials k)) ∧ H a) := by
  classical
  constructor
  · intro h
    rcases h with ⟨k, hHk, hprev⟩
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · left
      refine ⟨i, by simpa using hHk, ?_⟩
      intro j hji hU
      exact hprev j.castSucc hji (by simpa using hU)
    · right
      constructor
      · intro j hU
        exact hprev j.castSucc (Fin.castSucc_lt_last j) (by simpa using hU)
      · simpa [FDist.finSnoc] using hHk
  · intro h
    rcases h with hprefix | ⟨hno, hHa⟩
    · rcases hprefix with ⟨k, hk, hprev⟩
      refine ⟨k.castSucc, by simpa using hk, ?_⟩
      intro l hlt hU
      rcases Fin.eq_castSucc_or_eq_last l with ⟨j, rfl⟩ | rfl
      · exact hprev j hlt (by simpa using hU)
      · exact False.elim ((not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last k))) hlt)
    · refine ⟨Fin.last N, by simpa [FDist.finSnoc] using hHa, ?_⟩
      intro l hlt hU
      rcases Fin.eq_castSucc_or_eq_last l with ⟨j, rfl⟩ | rfl
      · exact hno j (by simpa using hU)
      · exact False.elim ((not_lt_of_ge le_rfl) hlt)

theorem dinurSteurer_firstUnionEvent_prob
    {N : ℕ} {S : Type*} [Fintype S] {Cuts : Finset ℝ}
    [Fintype (HistAtom S Cuts)]
    (ν : FDist (HistAtom S Cuts)) (D E : FDist S)
    (H : HistAtom S Cuts → Prop)
    [DecidablePred (fun a : HistAtom S Cuts => histUnionHit D E a)]
    [DecidablePred (fun a : HistAtom S Cuts => ¬ histUnionHit D E a)]
    [DecidablePred H]
    (hH : ∀ z, H z → histUnionHit D E z) :
    (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D E H) =
      ν.prob H *
        ∑ j ∈ Finset.range N, (ν.prob (fun a => ¬ histUnionHit D E a)) ^ j := by
  induction N with
  | zero =>
      have hfalse : ∀ trials : Fin 0 → HistAtom S Cuts,
          ¬ dinurSteurer_firstUnionEvent D E H trials := by
        intro trials h
        rcases h with ⟨k, _⟩
        exact Fin.elim0 k
      calc
        (FDist.iid ν 0).prob (dinurSteurer_firstUnionEvent D E H)
            = 0 := by
              unfold FDist.prob FDist.probNNReal
              simp [hfalse]
        _ = ν.prob H * ∑ j ∈ Finset.range 0,
              (ν.prob (fun a => ¬ histUnionHit D E a)) ^ j := by simp
  | succ n ih =>
      change
        ((((FDist.iid ν n).prod ν).map (fun z => FDist.finSnoc z.1 z.2)).prob
            (dinurSteurer_firstUnionEvent D E H)) =
          ν.prob H * ∑ j ∈ Finset.range (n + 1),
            (ν.prob (fun a => ¬ histUnionHit D E a)) ^ j
      rw [FDist.prob_map_preimage]
      have hrec :
          (((FDist.iid ν n).prod ν).prob
              (fun z : (Fin n → HistAtom S Cuts) × HistAtom S Cuts =>
                dinurSteurer_firstUnionEvent D E H (FDist.finSnoc z.1 z.2)))
            =
              ((FDist.iid ν n).prod ν).prob
                (fun z =>
                  dinurSteurer_firstUnionEvent D E H z.1 ∨
                    ((∀ k : Fin n, ¬ histUnionHit D E (z.1 k)) ∧ H z.2)) := by
        apply FDist.prob_congr
        intro z
        exact dinurSteurer_firstUnionEvent_finSnoc_iff D E H z.1 z.2
      rw [hrec]
      rw [prob_prod_or_fst_snd_of_disjoint
        (FDist.iid ν n) ν
        (fun trials => dinurSteurer_firstUnionEvent D E H trials)
        (fun trials => ∀ k : Fin n, ¬ histUnionHit D E (trials k))
        H]
      · have hno :
            (FDist.iid ν n).prob
                (fun trials => ∀ k : Fin n, ¬ histUnionHit D E (trials k))
              = (ν.prob (fun a => ¬ histUnionHit D E a)) ^ n := by
            exact histTrials_no_unionHit_prob (N := n) ν D E
        rw [ih, hno, Finset.sum_range_succ]
        ring
      · intro trials hfirst hno
        rcases hfirst with ⟨k, hk, _hprev⟩
        exact hno k (hH _ hk)

theorem dinurSteurer_firstUnionEvent_prob_ge
    {N : ℕ} {S : Type*} [Fintype S] {Cuts : Finset ℝ}
    [Fintype (HistAtom S Cuts)]
    (ν : FDist (HistAtom S Cuts)) (D E : FDist S)
    (H : HistAtom S Cuts → Prop)
    [DecidablePred (fun a : HistAtom S Cuts => histUnionHit D E a)]
    [DecidablePred H]
    (hH : ∀ z, H z → histUnionHit D E z)
    {r : ℝ}
    (hmass :
      ν.prob H ≥ r * ν.prob (fun a => histUnionHit D E a)) :
    (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D E H) ≥
      r * (1 - (1 - ν.prob (fun a => histUnionHit D E a)) ^ N) := by
  have hsum0 :
      0 ≤ ∑ j ∈ Finset.range N,
        (ν.prob (fun a => ¬ histUnionHit D E a)) ^ j := by
    apply Finset.sum_nonneg
    intro j _hj
    exact pow_nonneg (ν.prob_nonneg _) _
  rw [dinurSteurer_firstUnionEvent_prob ν D E H hH]
  calc
    ν.prob H *
          ∑ j ∈ Finset.range N,
            (ν.prob (fun a => ¬ histUnionHit D E a)) ^ j
        ≥ (r * ν.prob (fun a => histUnionHit D E a)) *
          ∑ j ∈ Finset.range N,
            (ν.prob (fun a => ¬ histUnionHit D E a)) ^ j := by
              exact mul_le_mul_of_nonneg_right hmass hsum0
    _ = r * (ν.prob (fun a => histUnionHit D E a) *
          ∑ j ∈ Finset.range N,
            (ν.prob (fun a => ¬ histUnionHit D E a)) ^ j) := by ring
    _ = r * (1 - (1 - ν.prob (fun a => histUnionHit D E a)) ^ N) := by
      rw [prob_not_eq_one_sub_prob]
      exact congrArg (fun x => r * x)
        (geom_mul_sum_range_eq_one_sub_pow
          (ν.prob (fun a => histUnionHit D E a)) N)

/-- The one-trial edge ratio, fed into the finite first-common-hit recursion.  The event
predicate is the constrained same-slice event, so the finite statement has the same numerator and
union denominator as the paper's sampler with infinitely many trials. -/
theorem dinurSteurer_thresholdSlice_firstUnion_prob_ge
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty Ω]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 = lam)
    (y₁ y₂ : Y)
    {Cuts : Finset ℝ}
    (hcuts₁ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁).p ω : ℝ) ∈ Cuts)
    (hcuts₂ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂).p ω : ℝ) ∈ Cuts)
    (h0 : 0 ∈ Cuts) (h1 : 1 ∈ Cuts)
    (hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1)
    (Q : Ω → Prop) [DecidablePred Q]
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        Q a.1 ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)]
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        histUnionHit
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcond :
      ∑ ω, (F.ρ.p ω : ℝ) *
          ((if Q ω then (1 : ℝ) else 0) *
            min ((F.f y₁ (σ ω y₁) ω) ^ 2)
              ((F.f y₂ (σ ω y₂) ω) ^ 2)) ≥
        (1 - γ) *
          (∑ ω, (F.ρ.p ω : ℝ) *
            (((F.f y₁ (σ ω y₁) ω) ^ 2 +
                (F.f y₂ (σ ω y₂) ω) ^ 2) / 2)))
    (N : ℕ) :
    (FDist.iid (histTrial Ω Cuts h0 h1 hCuts01) N).prob
        (dinurSteurer_firstUnionEvent
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂)
          (fun a => Q a.1 ∧
            histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
            histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)) ≥
      ((1 - γ) / (1 + γ)) *
        (1 - (1 -
          (histTrial Ω Cuts h0 h1 hCuts01).prob
            (fun a =>
              histUnionHit
                (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
                (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)) ^ N) := by
  classical
  let D₁ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁
  let D₂ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂
  let ν : FDist (HistAtom Ω Cuts) := histTrial Ω Cuts h0 h1 hCuts01
  let H : HistAtom Ω Cuts → Prop := fun a =>
    Q a.1 ∧ histHit D₁ a ∧ histHit D₂ a
  let U : HistAtom Ω Cuts → Prop := fun a => histUnionHit D₁ D₂ a
  have hratio :=
    dinurSteurer_thresholdSlice_oneShot_ratio
      F σ hlam hcoverage y₁ y₂ hcuts₁ hcuts₂ h0 h1 hCuts01 Q hγ0 hγ1 hcond
  have hmass : ν.prob H ≥ ((1 - γ) / (1 + γ)) * ν.prob U := by
    simpa [ν, H, U, D₁, D₂] using hratio
  have hH : ∀ z, H z → histUnionHit D₁ D₂ z := by
    intro z hz
    exact Or.inl hz.2.1
  have hfirst :=
    dinurSteurer_firstUnionEvent_prob_ge
      (N := N) ν D₁ D₂ H hH hmass
  simpa [ν, H, U, D₁, D₂] using hfirst

/-- The first-hit bound with the edge parameter `γ` of the correlated-sampling lemma
computed from the data.  The common selected-slice coverage makes the average of the two endpoint
square masses equal to `lam`, so the accepted same-slice `min` mass determines `γ` without a
further hypothesis. -/
theorem dinurSteurer_thresholdSlice_firstUnion_prob_ge_of_coverage
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty Ω]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoverage : ∀ y : Y,
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2 = lam)
    (y₁ y₂ : Y)
    {Cuts : Finset ℝ}
    (hcuts₁ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁).p ω : ℝ) ∈ Cuts)
    (hcuts₂ : ∀ ω : Ω,
      ((dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂).p ω : ℝ) ∈ Cuts)
    (h0 : 0 ∈ Cuts) (h1 : 1 ∈ Cuts)
    (hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1)
    (Q : Ω → Prop) [DecidablePred Q]
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        Q a.1 ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
          histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)]
    [DecidablePred
      (fun a : HistAtom Ω Cuts =>
        histUnionHit
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)]
    (N : ℕ) :
    let γ : ℝ :=
      1 -
        (∑ ω, (F.ρ.p ω : ℝ) *
          ((if Q ω then (1 : ℝ) else 0) *
            min ((F.f y₁ (σ ω y₁) ω) ^ 2)
              ((F.f y₂ (σ ω y₂) ω) ^ 2))) / lam
    (FDist.iid (histTrial Ω Cuts h0 h1 hCuts01) N).prob
        (dinurSteurer_firstUnionEvent
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
          (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂)
          (fun a => Q a.1 ∧
            histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁) a ∧
            histHit (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)) ≥
      ((1 - γ) / (1 + γ)) *
        (1 - (1 -
          (histTrial Ω Cuts h0 h1 hCuts01).prob
            (fun a =>
              histUnionHit
                (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁)
                (dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂) a)) ^ N) := by
  classical
  let D₁ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₁
  let D₂ := dinurSteurer_thresholdSliceDist F σ hlam hcoverage y₂
  let M : ℝ :=
    ∑ ω, (F.ρ.p ω : ℝ) *
      ((if Q ω then (1 : ℝ) else 0) *
        min ((F.f y₁ (σ ω y₁) ω) ^ 2)
          ((F.f y₂ (σ ω y₂) ω) ^ 2))
  let γ : ℝ := 1 - M / lam
  have hM0 : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro ω _hω
    by_cases hQ : Q ω
    · have hmin : 0 ≤ min ((F.f y₁ (σ ω y₁) ω) ^ 2)
          ((F.f y₂ (σ ω y₂) ω) ^ 2) :=
        le_min (sq_nonneg _) (sq_nonneg _)
      simpa [hQ] using
        (mul_nonneg (NNReal.coe_nonneg (F.ρ.p ω)) hmin)
    · simp [hQ]
  have hMle : M ≤ lam := by
    have hpoint : ∀ ω : Ω,
        (F.ρ.p ω : ℝ) *
            ((if Q ω then (1 : ℝ) else 0) *
              min ((F.f y₁ (σ ω y₁) ω) ^ 2)
                ((F.f y₂ (σ ω y₂) ω) ^ 2)) ≤
          (F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2 := by
      intro ω
      by_cases hQ : Q ω
      · have hmin := min_le_left
            ((F.f y₁ (σ ω y₁) ω) ^ 2)
            ((F.f y₂ (σ ω y₂) ω) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F.ρ.p ω)))
      · have hright : 0 ≤ (F.ρ.p ω : ℝ) *
            (F.f y₁ (σ ω y₁) ω) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F.ρ.p ω)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M ≤ ∑ ω, (F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun ω _hω => hpoint ω)
      _ = lam := hcoverage y₁
  have hγ0 : 0 ≤ γ := by
    dsimp [γ]
    have hdiv : M / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle
    linarith
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]
    have hdiv : 0 ≤ M / lam := div_nonneg hM0 hlam.le
    linarith
  have havg :
      (∑ ω, (F.ρ.p ω : ℝ) *
        (((F.f y₁ (σ ω y₁) ω) ^ 2 +
            (F.f y₂ (σ ω y₂) ω) ^ 2) / 2)) = lam := by
    calc
      (∑ ω, (F.ρ.p ω : ℝ) *
        (((F.f y₁ (σ ω y₁) ω) ^ 2 +
            (F.f y₂ (σ ω y₂) ω) ^ 2) / 2)) =
          ∑ ω, (((F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2 +
              (F.ρ.p ω : ℝ) * (F.f y₂ (σ ω y₂) ω) ^ 2) / 2) := by
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
      _ = (∑ ω, ((F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2 +
            (F.ρ.p ω : ℝ) * (F.f y₂ (σ ω y₂) ω) ^ 2)) / 2 := by
            rw [Finset.sum_div]
      _ = ((∑ ω, (F.ρ.p ω : ℝ) * (F.f y₁ (σ ω y₁) ω) ^ 2) +
            (∑ ω, (F.ρ.p ω : ℝ) * (F.f y₂ (σ ω y₂) ω) ^ 2)) / 2 := by
            rw [Finset.sum_add_distrib]
      _ = lam := by rw [hcoverage y₁, hcoverage y₂]; ring
  have hcond :
      (∑ ω, (F.ρ.p ω : ℝ) *
          ((if Q ω then (1 : ℝ) else 0) *
            min ((F.f y₁ (σ ω y₁) ω) ^ 2)
              ((F.f y₂ (σ ω y₂) ω) ^ 2))) ≥
        (1 - γ) *
          (∑ ω, (F.ρ.p ω : ℝ) *
            (((F.f y₁ (σ ω y₁) ω) ^ 2 +
                (F.f y₂ (σ ω y₂) ω) ^ 2) / 2)) := by
    calc
      (∑ ω, (F.ρ.p ω : ℝ) *
          ((if Q ω then (1 : ℝ) else 0) *
            min ((F.f y₁ (σ ω y₁) ω) ^ 2)
              ((F.f y₂ (σ ω y₂) ω) ^ 2))) = M := by rfl
      _ = (1 - γ) * lam := by
        dsimp [γ]
        field_simp [ne_of_gt hlam]
        ring
      _ ≥ (1 - γ) *
          (∑ ω, (F.ρ.p ω : ℝ) *
            (((F.f y₁ (σ ω y₁) ω) ^ 2 +
                (F.f y₂ (σ ω y₂) ω) ^ 2) / 2)) := by rw [havg]
  have hfirst :=
    dinurSteurer_thresholdSlice_firstUnion_prob_ge
      F σ hlam hcoverage y₁ y₂ hcuts₁ hcuts₂ h0 h1 hCuts01 Q hγ0 hγ1 hcond N
  simpa [γ, M, D₁, D₂] using hfirst

/-- A sum over `Ω ⊕ Y` splits into the sum over the original slices and the sum over the added
per-vertex slices. -/
theorem dinurSteurer_sum_sum
    {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    (g : Sum Ω Y → ℝ) :
    (∑ z, g z) = (∑ ω, g (Sum.inl ω)) + ∑ y, g (Sum.inr y) := by
  let g₁ : Sum Ω Y → ℝ := fun z => match z with
    | Sum.inl ω => g (Sum.inl ω)
    | Sum.inr _ => 0
  let g₂ : Sum Ω Y → ℝ := fun z => match z with
    | Sum.inl _ => 0
    | Sum.inr y => g (Sum.inr y)
  have hsplit : ∀ z, g z = g₁ z + g₂ z := by
    intro z
    cases z <;> simp [g₁, g₂]
  calc
    ∑ z, g z = ∑ z, (g₁ z + g₂ z) := by
      apply Finset.sum_congr rfl
      intro z _hz
      rw [hsplit]
    _ = (∑ z, g₁ z) + ∑ z, g₂ z := by rw [Finset.sum_add_distrib]
    _ = (∑ ω, g (Sum.inl ω)) + ∑ y, g (Sum.inr y) := by
      simp [g₁, g₂]

/-- The equalization scale `C = 1 + ∑ y, (1 - c y)`: the total mass after adding one slice per
vertex `y` carrying its coverage deficit `1 - c y`. -/
def dinurSteurer_equalizedScale
    {Y : Type*} [Fintype Y] (c : Y → ℝ) : ℝ :=
  1 + ∑ y, (1 - c y)

theorem dinurSteurer_equalizedScale_pos
    {Y : Type*} [Fintype Y] (c : Y → ℝ)
    (hc : ∀ y, c y ≤ 1) :
    0 < dinurSteurer_equalizedScale c := by
  have hdef0 : ∀ y : Y, 0 ≤ 1 - c y := by
    intro y
    linarith [hc y]
  have hsum0 : 0 ≤ ∑ y : Y, (1 - c y) :=
    Finset.sum_nonneg fun y _hy => hdef0 y
  dsimp [dinurSteurer_equalizedScale]
  linarith

/-- The slice distribution of the equalized assignment on `Ω ⊕ Y`: an original slice `ω` gets
weight `ρ(ω) / C`, and the added slice for `y` gets the coverage deficit `(1 - c y) / C`, where
`C = dinurSteurer_equalizedScale c`. -/
noncomputable def dinurSteurer_equalizedSliceDist
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (c : Y → ℝ)
    (hc : ∀ y, c y ≤ 1) : FDist (Sum Ω Y) := by
  classical
  let C : ℝ := dinurSteurer_equalizedScale c
  have hdef0 : ∀ y : Y, 0 ≤ 1 - c y := by
    intro y
    linarith [hc y]
  have hC : 0 < C := by
    exact dinurSteurer_equalizedScale_pos c hc
  let w : Sum Ω Y → ℝ := fun z =>
    match z with
    | Sum.inl ω => (F.ρ.p ω : ℝ) / C
    | Sum.inr y => (1 - c y) / C
  have hw : ∀ z, 0 ≤ w z := by
    intro z
    cases z with
    | inl ω =>
        dsimp [w]
        exact div_nonneg (NNReal.coe_nonneg _) hC.le
    | inr y =>
        dsimp [w]
        exact div_nonneg (hdef0 y) hC.le
  have hmassReal : ∑ z : Sum Ω Y, w z = 1 := by
    rw [dinurSteurer_sum_sum]
    calc
      (∑ ω, w (Sum.inl ω)) + ∑ y, w (Sum.inr y) =
          (∑ ω, (F.ρ.p ω : ℝ)) / C +
            (∑ y, (1 - c y)) / C := by
              congr 1
              · rw [Finset.sum_div]
              · rw [Finset.sum_div]
      _ = ((∑ ω, (F.ρ.p ω : ℝ)) + ∑ y, (1 - c y)) / C := by ring
      _ = 1 := by
        have hρ : (∑ ω : Ω, (F.ρ.p ω : ℝ)) = 1 := by
          exact_mod_cast F.ρ.mass_one
        have hC' : 0 < 1 + ∑ y : Y, (1 - c y) := by
          simpa [C, dinurSteurer_equalizedScale] using hC
        dsimp [C, dinurSteurer_equalizedScale]
        rw [hρ]
        exact div_self (ne_of_gt hC')
  have hmass : ∑ z : Sum Ω Y, Real.toNNReal (w z) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_sum]
    calc
      (∑ z : Sum Ω Y, (Real.toNNReal (w z) : ℝ)) = ∑ z, w z := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [Real.coe_toNNReal _ (hw z)]
      _ = 1 := hmassReal
  exact
    { p := fun z => Real.toNNReal (w z)
      mass_one := hmass }

@[simp]
theorem dinurSteurer_equalizedSliceDist_inl_apply
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (c : Y → ℝ)
    (hc : ∀ y, c y ≤ 1) (ω : Ω) :
    ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inl ω) : ℝ) =
      (F.ρ.p ω : ℝ) / dinurSteurer_equalizedScale c := by
  classical
  have hC : 0 < dinurSteurer_equalizedScale c :=
    dinurSteurer_equalizedScale_pos c hc
  change (Real.toNNReal
      ((F.ρ.p ω : ℝ) / dinurSteurer_equalizedScale c) : ℝ) = _
  rw [Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg _) hC.le)]

@[simp]
theorem dinurSteurer_equalizedSliceDist_inr_apply
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (c : Y → ℝ)
    (hc : ∀ y, c y ≤ 1) (y : Y) :
    ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inr y) : ℝ) =
      (1 - c y) / dinurSteurer_equalizedScale c := by
  classical
  have hC : 0 < dinurSteurer_equalizedScale c :=
    dinurSteurer_equalizedScale_pos c hc
  have hdef0 : 0 ≤ 1 - c y := by
    linarith [hc y]
  change (Real.toNNReal
      ((1 - c y) / dinurSteurer_equalizedScale c) : ℝ) = _
  rw [Real.coe_toNNReal _ (div_nonneg hdef0 hC.le)]

/-- The equalized assignment on `Ω ⊕ Y`: it agrees with `F` on the original slices, and the
added slice for `y'` is the indicator of the label `σ₀ y'` at the vertex `y'` alone. -/
noncomputable def dinurSteurer_equalizedAssignment
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (σ₀ : Y → B) :
    Y → B → Sum Ω Y → ℝ := by
  classical
  exact fun y b z =>
    match z with
    | Sum.inl ω => F.f y b ω
    | Sum.inr y' => if y = y' ∧ b = σ₀ y then 1 else 0

/-- The selected labels of the equalized assignment: `σ ω` on an original slice `ω`, and `σ₀` on
the added slices. -/
def dinurSteurer_equalizedSelector
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (σ : Ω → Y → B) (σ₀ : Y → B) : Sum Ω Y → Y → B :=
  fun z y =>
    match z with
    | Sum.inl ω => σ ω y
    | Sum.inr _ => σ₀ y

theorem dinurSteurer_equalized_selected_coverage
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (σ : Ω → Y → B) (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y : Y,
      c y = ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) (y : Y) :
    ∑ z : Sum Ω Y,
        ((dinurSteurer_equalizedSliceDist F c hc).p z : ℝ) *
          (dinurSteurer_equalizedAssignment F σ₀ y
            (dinurSteurer_equalizedSelector σ σ₀ z y) z) ^ 2 =
      1 / dinurSteurer_equalizedScale c := by
  classical
  let C : ℝ := dinurSteurer_equalizedScale c
  have hC : 0 < C := dinurSteurer_equalizedScale_pos c hc
  have hinl :
      ∀ ω : Ω,
        ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inl ω) : ℝ) *
            (dinurSteurer_equalizedAssignment F σ₀ y
              (dinurSteurer_equalizedSelector σ σ₀ (Sum.inl ω) y) (Sum.inl ω)) ^ 2 =
          ((F.ρ.p ω : ℝ) / C) * (F.f y (σ ω y) ω) ^ 2 := by
    intro ω
    rw [dinurSteurer_equalizedSliceDist_inl_apply]
    simp [dinurSteurer_equalizedAssignment, dinurSteurer_equalizedSelector, C]
  have hinr :
      ∀ y' : Y,
        ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inr y') : ℝ) *
            (dinurSteurer_equalizedAssignment F σ₀ y
              (dinurSteurer_equalizedSelector σ σ₀ (Sum.inr y') y) (Sum.inr y')) ^ 2 =
          ((1 - c y') / C) * (if y = y' then 1 else 0) := by
    intro y'
    rw [dinurSteurer_equalizedSliceDist_inr_apply]
    by_cases hyy' : y = y'
    · subst hyy'
      simp [dinurSteurer_equalizedAssignment, dinurSteurer_equalizedSelector, C]
    · simp [dinurSteurer_equalizedAssignment, dinurSteurer_equalizedSelector, C, hyy']
  rw [dinurSteurer_sum_sum]
  have hleft :
      (∑ ω, ((F.ρ.p ω : ℝ) / C) * (F.f y (σ ω y) ω) ^ 2) =
        c y / C := by
    calc
      (∑ ω, ((F.ρ.p ω : ℝ) / C) * (F.f y (σ ω y) ω) ^ 2) =
          ∑ ω, (((F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / C) := by
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
      _ = (∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) / C := by
            rw [Finset.sum_div]
      _ = c y / C := by rw [hcdef y]
  calc
    (∑ ω, ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inl ω) : ℝ) *
          (dinurSteurer_equalizedAssignment F σ₀ y
            (dinurSteurer_equalizedSelector σ σ₀ (Sum.inl ω) y) (Sum.inl ω)) ^ 2) +
        ∑ y', ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inr y') : ℝ) *
          (dinurSteurer_equalizedAssignment F σ₀ y
            (dinurSteurer_equalizedSelector σ σ₀ (Sum.inr y') y) (Sum.inr y')) ^ 2 =
      (∑ ω, ((F.ρ.p ω : ℝ) / C) * (F.f y (σ ω y) ω) ^ 2) +
        ∑ y', ((1 - c y') / C) * (if y = y' then 1 else 0) := by
          congr 1
          · apply Finset.sum_congr rfl
            intro ω _hω
            exact hinl ω
          · apply Finset.sum_congr rfl
            intro y' _hy'
            exact hinr y'
    _ = c y / C + ∑ y', ((1 - c y') / C) * (if y = y' then 1 else 0) := by
          rw [hleft]
    _ = c y / C + (1 - c y) / C := by
          congr 1
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _hy' hne
            simp [Ne.symm hne]
          · intro hy
            exact False.elim (hy (Finset.mem_univ y))
    _ = 1 / C := by
          field_simp [ne_of_gt hC]
          ring
    _ = 1 / dinurSteurer_equalizedScale c := by rfl

theorem dinurSteurer_equalized_normalized
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1) :
    ∀ y : Y,
      ∑ z : Sum Ω Y, ((dinurSteurer_equalizedSliceDist F c hc).p z : ℝ) *
        (∑ b, dinurSteurer_equalizedAssignment F σ₀ y b z) ^ 2 ≤ 1 := by
  classical
  let C : ℝ := dinurSteurer_equalizedScale c
  have hC : 0 < C := dinurSteurer_equalizedScale_pos c hc
  intro y
  have hinl :
      ∀ ω : Ω,
        ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inl ω) : ℝ) *
            (∑ b, dinurSteurer_equalizedAssignment F σ₀ y b (Sum.inl ω)) ^ 2 =
          ((F.ρ.p ω : ℝ) / C) * (∑ b, F.f y b ω) ^ 2 := by
    intro ω
    rw [dinurSteurer_equalizedSliceDist_inl_apply]
    simp [dinurSteurer_equalizedAssignment, C]
  have hinr :
      ∀ y' : Y,
        ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inr y') : ℝ) *
            (∑ b, dinurSteurer_equalizedAssignment F σ₀ y b (Sum.inr y')) ^ 2 =
          ((1 - c y') / C) * (if y = y' then 1 else 0) := by
    intro y'
    rw [dinurSteurer_equalizedSliceDist_inr_apply]
    by_cases hyy' : y = y'
    · subst hyy'
      simp [dinurSteurer_equalizedAssignment, C]
    · simp [dinurSteurer_equalizedAssignment, C, hyy']
  rw [dinurSteurer_sum_sum]
  have hleft :
      (∑ ω, ((F.ρ.p ω : ℝ) / C) * (∑ b, F.f y b ω) ^ 2) =
        (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) / C := by
    calc
      (∑ ω, ((F.ρ.p ω : ℝ) / C) * (∑ b, F.f y b ω) ^ 2) =
          ∑ ω, (((F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) / C) := by
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
      _ = (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) / C := by
            rw [Finset.sum_div]
  calc
    (∑ ω, ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inl ω) : ℝ) *
          (∑ b, dinurSteurer_equalizedAssignment F σ₀ y b (Sum.inl ω)) ^ 2) +
        ∑ y', ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inr y') : ℝ) *
          (∑ b, dinurSteurer_equalizedAssignment F σ₀ y b (Sum.inr y')) ^ 2 =
      (∑ ω, ((F.ρ.p ω : ℝ) / C) * (∑ b, F.f y b ω) ^ 2) +
        ∑ y', ((1 - c y') / C) * (if y = y' then 1 else 0) := by
          congr 1
          · apply Finset.sum_congr rfl
            intro ω _hω
            exact hinl ω
          · apply Finset.sum_congr rfl
            intro y' _hy'
            exact hinr y'
    _ = (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) / C +
        ∑ y', ((1 - c y') / C) * (if y = y' then 1 else 0) := by
          rw [hleft]
    _ = (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) / C +
        (1 - c y) / C := by
          congr 1
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _hy' hne
            simp [Ne.symm hne]
          · intro hy
            exact False.elim (hy (Finset.mem_univ y))
    _ ≤ 1 / C + (∑ y', (1 - c y')) / C := by
          apply add_le_add
          · exact div_le_div_of_nonneg_right (F.normalized y) hC.le
          · have hdef0 : ∀ y' : Y, 0 ≤ 1 - c y' := by
              intro y'
              linarith [hc y']
            have hsingle :
                1 - c y ≤ ∑ y', (1 - c y') :=
              Finset.single_le_sum (fun y' _hy' => hdef0 y')
                (Finset.mem_univ y)
            exact div_le_div_of_nonneg_right hsingle hC.le
    _ = 1 := by
          have hC' : 0 < 1 + ∑ y' : Y, (1 - c y') := by
            simpa [C, dinurSteurer_equalizedScale] using hC
          dsimp [C, dinurSteurer_equalizedScale]
          field_simp [ne_of_gt hC']

/-- The equalized vector assignment on `Ω ⊕ Y`, with slice law `dinurSteurer_equalizedSliceDist`
and values `dinurSteurer_equalizedAssignment`.  When `c y` is the selected-label coverage of `y`,
every vertex has selected-label coverage `1 / C`. -/
noncomputable def dinurSteurer_equalizedVectorAssignment
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1) :
    VectorAssignment Y B (Sum Ω Y) where
  ρ := dinurSteurer_equalizedSliceDist F c hc
  f := dinurSteurer_equalizedAssignment F σ₀
  nonneg := by
    intro y b z
    cases z with
    | inl ω => exact F.nonneg y b ω
    | inr y' =>
        by_cases h : y = y' ∧ b = σ₀ y <;>
          simp [dinurSteurer_equalizedAssignment, h]
  normalized := dinurSteurer_equalized_normalized F σ₀ c hc

theorem dinurSteurer_equalizedVectorAssignment_selected_coverage
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (σ : Ω → Y → B) (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y : Y,
      c y = ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) (y : Y) :
    ∑ z : Sum Ω Y,
        ((dinurSteurer_equalizedVectorAssignment F σ₀ c hc).ρ.p z : ℝ) *
          (dinurSteurer_equalizedVectorAssignment F σ₀ c hc).f y
            (dinurSteurer_equalizedSelector σ σ₀ z y) z ^ 2 =
      1 / dinurSteurer_equalizedScale c := by
  simpa [dinurSteurer_equalizedVectorAssignment] using
    (dinurSteurer_equalized_selected_coverage F σ σ₀ c hc hcdef y)

/-- Equalization keeps the original collision aggregate up to the factor `1 / C`. -/
theorem dinurSteurer_equalized_collisionSquare_ge
    {X Y A B Ω : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (F : VectorAssignment Y B Ω) (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1) :
    (∑ z : Sum Ω Y,
        ((dinurSteurer_equalizedSliceDist F c hc).p z : ℝ) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => dinurSteurer_equalizedAssignment F σ₀ y b z)) ≥
      (1 / dinurSteurer_equalizedScale c) *
        ∑ ω : Ω, ((F.ρ.p ω : ℝ)) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => F.f y b ω) := by
  classical
  let C : ℝ := dinurSteurer_equalizedScale c
  have hcollision_nonneg :
      ∀ (g : Y → B → ℝ), (∀ y b, 0 ≤ g y b) →
        0 ≤ dinurSteurer_fractionalCollisionSquareFor G g := by
    intro g hg
    unfold dinurSteurer_fractionalCollisionSquareFor
    apply Finset.sum_nonneg
    intro x _hx
    apply mul_nonneg
    · exact NNReal.coe_nonneg _
    · apply Finset.sum_nonneg
      intro y₁ _hy₁
      apply mul_nonneg
      · exact NNReal.coe_nonneg _
      · apply Finset.sum_nonneg
        intro y₂ _hy₂
        apply mul_nonneg
        · exact NNReal.coe_nonneg _
        · apply Finset.sum_nonneg
          intro b₁ _hb₁
          apply Finset.sum_nonneg
          intro b₂ _hb₂
          by_cases hproj : G.proj x y₁ b₁ = G.proj x y₂ b₂
          · simpa [hproj] using
              (mul_nonneg (hg y₁ b₁) (hg y₂ b₂))
          · simp [hproj]
  have hded : ∀ y' : Y,
      0 ≤ dinurSteurer_fractionalCollisionSquareFor G
        (fun y₀ b =>
          dinurSteurer_equalizedAssignment F σ₀ y₀ b (Sum.inr y')) := by
    intro y'
    apply hcollision_nonneg
    intro y b
    by_cases h : y = y' ∧ b = σ₀ y
    · rw [show y' = y from h.1.symm, show b = σ₀ y from h.2]
      simp [dinurSteurer_equalizedAssignment]
    · change 0 ≤ (if y = y' ∧ b = σ₀ y then (1 : ℝ) else 0)
      simp [h]
  rw [dinurSteurer_sum_sum]
  calc
    _ =
      (∑ ω : Ω,
        ((F.ρ.p ω : ℝ) / C) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => F.f y b ω)) +
        ∑ y' : Y,
          ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inr y') : ℝ) *
            dinurSteurer_fractionalCollisionSquareFor G
              (fun y₀ b =>
                dinurSteurer_equalizedAssignment F σ₀ y₀ b (Sum.inr y')) := by
          congr 1
          apply Finset.sum_congr rfl
          intro ω _hω
          rw [dinurSteurer_equalizedSliceDist_inl_apply]
          simp [dinurSteurer_equalizedAssignment, C]
    _ ≥ ∑ ω : Ω,
        ((F.ρ.p ω : ℝ) / C) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => F.f y b ω) := by
          exact le_add_of_nonneg_right
            (Finset.sum_nonneg fun y' _hy' =>
              mul_nonneg
                (NNReal.coe_nonneg _)
                (hded y'))
    _ = (1 / C) *
        ∑ ω : Ω, ((F.ρ.p ω : ℝ)) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => F.f y b ω) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω _hω
          ring
    _ = (1 / dinurSteurer_equalizedScale c) *
        ∑ ω : Ω, ((F.ρ.p ω : ℝ)) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => F.f y b ω) := by
          rfl

/-- The midpoint of a histogram cell.  It replaces the continuous threshold parameter by the
finite law on adjacent cells between threshold values: the midpoint is an interior point, so a
strict threshold comparison at it agrees with the comparison anywhere in the open cell. -/
noncomputable def dinurSteurer_thresholdCellMidpoint
    {Cuts : Finset ℝ} (c : HistCell Cuts) : ℝ :=
  (c.lo.1 + c.hi.1) / 2

theorem dinurSteurer_thresholdCellMidpoint_lt_cut_iff
    {Cuts : Finset ℝ} (c : HistCell Cuts) {t : ℝ} (ht : t ∈ Cuts) :
    dinurSteurer_thresholdCellMidpoint c < t ↔ c.hi.1 ≤ t := by
  constructor
  · intro hmid
    rcases c.adjacent t ht with hleft | hright
    · have hlo : c.lo.1 < dinurSteurer_thresholdCellMidpoint c := by
        dsimp [dinurSteurer_thresholdCellMidpoint]
        linarith [c.lt_lo_hi]
      linarith
    · exact hright
  · intro hhi
    have hmidhi : dinurSteurer_thresholdCellMidpoint c < c.hi.1 := by
      dsimp [dinurSteurer_thresholdCellMidpoint]
      linarith [c.lt_lo_hi]
    exact lt_of_lt_of_le hmidhi hhi

/-- The cutpoints of the threshold histogram for `h`: `0`, `1` and the squared values
`h(y, b)²`. -/
noncomputable def dinurSteurer_thresholdCuts
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) : Finset ℝ :=
  insert 0 (insert 1 (Finset.univ.image fun yb : Y × B => h yb.1 yb.2 ^ 2))

@[simp]
theorem dinurSteurer_thresholdCuts_zero_mem
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) : 0 ∈ dinurSteurer_thresholdCuts h := by
  simp [dinurSteurer_thresholdCuts]

@[simp]
theorem dinurSteurer_thresholdCuts_one_mem
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) : 1 ∈ dinurSteurer_thresholdCuts h := by
  simp [dinurSteurer_thresholdCuts]

theorem dinurSteurer_thresholdCuts_value_mem
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) (y : Y) (b : B) :
    h y b ^ 2 ∈ dinurSteurer_thresholdCuts h := by
  simp [dinurSteurer_thresholdCuts]

theorem dinurSteurer_thresholdCuts_mem_Icc
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1) :
    ∀ t ∈ dinurSteurer_thresholdCuts h, 0 ≤ t ∧ t ≤ 1 := by
  intro t ht
  simp only [dinurSteurer_thresholdCuts, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and] at ht
  rcases ht with rfl | rfl | ⟨yb, rfl⟩
  · norm_num
  · norm_num
  · constructor
    · exact sq_nonneg _
    · nlinarith [h1 yb.1 yb.2, h0 yb.1 yb.2]

/-- The threshold-cell assignment: on the cell `c`, the threshold rounding of `h` at the
midpoint of `c`, i.e. `1[mid c < h(y, b)²]`. -/
noncomputable def dinurSteurer_thresholdCellAssignment
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) :
    Y → B → HistCell (dinurSteurer_thresholdCuts h) → ℝ :=
  fun y b c => dinurSteurer_thresholdAssignment h
    (dinurSteurer_thresholdCellMidpoint c) y b

theorem dinurSteurer_thresholdCellMidpoint_nonneg
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1)
    (c : HistCell (dinurSteurer_thresholdCuts h)) :
    0 ≤ dinurSteurer_thresholdCellMidpoint c := by
  have hlo := (dinurSteurer_thresholdCuts_mem_Icc h h0 h1 c.lo.1 c.lo.2).1
  have hhi := (dinurSteurer_thresholdCuts_mem_Icc h h0 h1 c.hi.1 c.hi.2).1
  dsimp [dinurSteurer_thresholdCellMidpoint]
  linarith [c.lt_lo_hi]

/-- The cell-length average of one threshold indicator is the squared value `h(y, b)²`. -/
theorem dinurSteurer_thresholdCell_indicator_mass
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1) (y : Y) (b : B) :
    ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
        dinurSteurer_thresholdCellAssignment h y b c = h y b ^ 2 := by
  have hcell : ∀ c : HistCell (dinurSteurer_thresholdCuts h),
      (if dinurSteurer_thresholdCellMidpoint c < h y b ^ 2 then (1 : ℝ) else 0) =
        if c.hi.1 ≤ h y b ^ 2 then (1 : ℝ) else 0 := by
    intro c
    rw [if_congr (dinurSteurer_thresholdCellMidpoint_lt_cut_iff c
      (dinurSteurer_thresholdCuts_value_mem h y b)) rfl rfl]
  have hsum :
      (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
        (if dinurSteurer_thresholdCellMidpoint c < h y b ^ 2 then (1 : ℝ) else 0)) =
        h y b ^ 2 := by
    have hpoint := HistCell.sum_len_below_cut
      (dinurSteurer_thresholdCuts_value_mem h y b)
      (dinurSteurer_thresholdCuts_zero_mem h)
      (dinurSteurer_thresholdCuts_mem_Icc h h0 h1)
    simp_rw [hcell]
    calc
      (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
          (if c.hi.1 ≤ h y b ^ 2 then (1 : ℝ) else 0)) =
          ∑ c : HistCell (dinurSteurer_thresholdCuts h),
            if c.hi.1 ≤ h y b ^ 2 then c.len else 0 := by
              apply Finset.sum_congr rfl
              intro c _hc
              by_cases hcut : c.hi.1 ≤ h y b ^ 2 <;> simp [hcut]
      _ = ∑ c ∈ (Finset.univ.filter
          (fun c : HistCell (dinurSteurer_thresholdCuts h) =>
            c.hi.1 ≤ h y b ^ 2)), c.len := by
              rw [Finset.sum_filter]
      _ = h y b ^ 2 := hpoint
  simpa [dinurSteurer_thresholdCellAssignment, dinurSteurer_thresholdAssignment] using hsum

/-- The cell-length average of a product of two threshold indicators is
`min (h(y₁, b₁)²) (h(y₂, b₂)²)`. -/
theorem dinurSteurer_thresholdCell_overlap_mass
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1)
    (y₁ y₂ : Y) (b₁ b₂ : B) :
    ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
        dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
          dinurSteurer_thresholdCellAssignment h y₂ b₂ c =
      min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) := by
  by_cases hmin : h y₁ b₁ ^ 2 ≤ h y₂ b₂ ^ 2
  · have hpoint : ∀ c : HistCell (dinurSteurer_thresholdCuts h),
        dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
            dinurSteurer_thresholdCellAssignment h y₂ b₂ c =
          dinurSteurer_thresholdCellAssignment h y₁ b₁ c := by
      intro c
      by_cases ht₁ : dinurSteurer_thresholdCellMidpoint c < h y₁ b₁ ^ 2
      · have ht₂ : dinurSteurer_thresholdCellMidpoint c < h y₂ b₂ ^ 2 :=
          lt_of_lt_of_le ht₁ hmin
        simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht₁, ht₂]
      · simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht₁]
    calc
      (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
          dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
            dinurSteurer_thresholdCellAssignment h y₂ b₂ c) =
          ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
            dinurSteurer_thresholdCellAssignment h y₁ b₁ c := by
              apply Finset.sum_congr rfl
              intro c _hc
              rw [mul_assoc, hpoint c]
      _ = min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) := by
        rw [min_eq_left hmin]
        exact dinurSteurer_thresholdCell_indicator_mass h h0 h1 y₁ b₁
  · have hmin' : h y₂ b₂ ^ 2 ≤ h y₁ b₁ ^ 2 := le_of_not_ge hmin
    have hpoint : ∀ c : HistCell (dinurSteurer_thresholdCuts h),
        dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
            dinurSteurer_thresholdCellAssignment h y₂ b₂ c =
          dinurSteurer_thresholdCellAssignment h y₂ b₂ c := by
      intro c
      by_cases ht₂ : dinurSteurer_thresholdCellMidpoint c < h y₂ b₂ ^ 2
      · have ht₁ : dinurSteurer_thresholdCellMidpoint c < h y₁ b₁ ^ 2 :=
          lt_of_lt_of_le ht₂ hmin'
        simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht₁, ht₂]
      · simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht₂]
    calc
      (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
          dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
            dinurSteurer_thresholdCellAssignment h y₂ b₂ c) =
          ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
            dinurSteurer_thresholdCellAssignment h y₂ b₂ c := by
              apply Finset.sum_congr rfl
              intro c _hc
              rw [mul_assoc, hpoint c]
      _ = min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) := by
        rw [min_eq_right hmin']
        exact dinurSteurer_thresholdCell_indicator_mass h h0 h1 y₂ b₂

/-- The threshold-cell slices satisfy the per-vertex normalization of `VectorAssignment`: their
squared coverage at `y` is `∑ b, h(y, b)²`. -/
theorem dinurSteurer_thresholdCell_vertex_square_sum
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y) (y : Y) :
    (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
        (∑ b, dinurSteurer_thresholdCellAssignment h y b c) ^ 2) =
      ∑ b, h y b ^ 2 := by
  have hpoint : ∀ c : HistCell (dinurSteurer_thresholdCuts h),
      (∑ b, dinurSteurer_thresholdCellAssignment h y b c) ^ 2 =
        dinurSteurer_thresholdCellAssignment h y (σ y) c := by
    intro c
    rw [Finset.sum_eq_single_of_mem (σ y) (by simp)]
    · by_cases ht : dinurSteurer_thresholdCellMidpoint c < h y (σ y) ^ 2 <;>
        simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht]
    · intro b _hb hne
      have hz : h y b = 0 := by
        by_contra hnonzero
        exact hne (hsupp y b hnonzero)
      have hτ0 : 0 ≤ dinurSteurer_thresholdCellMidpoint c :=
        dinurSteurer_thresholdCellMidpoint_nonneg h h0 h1 c
      simp [dinurSteurer_thresholdCellAssignment,
        dinurSteurer_thresholdAssignment, hz, not_lt_of_ge hτ0]
  calc
    (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
        (∑ b, dinurSteurer_thresholdCellAssignment h y b c) ^ 2) =
        ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
          dinurSteurer_thresholdCellAssignment h y (σ y) c := by
            apply Finset.sum_congr rfl
            intro c _hc
            rw [hpoint c]
    _ = h y (σ y) ^ 2 :=
      dinurSteurer_thresholdCell_indicator_mass h h0 h1 y (σ y)
    _ = ∑ b, h y b ^ 2 := by
      symm
      rw [Finset.sum_eq_single_of_mem (σ y) (by simp)]
      intro b _hb hne
      have hz : h y b = 0 := by
        by_contra hnonzero
        exact hne (hsupp y b hnonzero)
      simp [hz]

/-- The threshold-cell vector assignment: slices are the cells between consecutive cutpoints,
weighted by their lengths, and the slice at a cell is the threshold rounding of `h` at its
midpoint.  This is the finite form of the distribution over partial assignments in Lemma 4.3. -/
noncomputable def dinurSteurer_thresholdCellVectorAssignment
    {Y B : Type*} [Fintype Y] [Fintype B] [Nonempty B]
    (h : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B) (hsupp : ∀ y b, h y b ≠ 0 → b = σ y) :
    VectorAssignment Y B (HistCell (dinurSteurer_thresholdCuts h)) where
  ρ := histCellLengthDistOfCuts
    (dinurSteurer_thresholdCuts_zero_mem h)
    (dinurSteurer_thresholdCuts_one_mem h)
    (dinurSteurer_thresholdCuts_mem_Icc h h0 h1)
  f := dinurSteurer_thresholdCellAssignment h
  nonneg := by
    intro y b c
    by_cases ht : dinurSteurer_thresholdCellMidpoint c < h y b ^ 2 <;>
      simp [dinurSteurer_thresholdCellAssignment,
        dinurSteurer_thresholdAssignment, ht]
  normalized := by
    intro y
    have hsum := dinurSteurer_thresholdCell_vertex_square_sum h h0 h1 σ hsupp y
    have hmass :
        ∑ c : HistCell (dinurSteurer_thresholdCuts h),
            ((histCellLengthDistOfCuts
              (dinurSteurer_thresholdCuts_zero_mem h)
              (dinurSteurer_thresholdCuts_one_mem h)
              (dinurSteurer_thresholdCuts_mem_Icc h h0 h1)).p c : ℝ) *
              (∑ b, dinurSteurer_thresholdCellAssignment h y b c) ^ 2 =
          ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
            (∑ b, dinurSteurer_thresholdCellAssignment h y b c) ^ 2 := by
      apply Finset.sum_congr rfl
      intro c _hc
      simp [histCellLengthDistOfCuts, histCellLengthDist, HistCell.len_nonneg c]
    rw [hmass, hsum]
    rw [Finset.sum_eq_single_of_mem (σ y) (by simp)]
    · nlinarith [h1 y (σ y), h0 y (σ y)]
    · intro b _hb hne
      have hz : h y b = 0 := by
        by_contra hnonzero
        exact hne (hsupp y b hnonzero)
      simp [hz]

theorem dinurSteurer_thresholdCellVectorAssignment_nonempty
    {Y B : Type*} [Fintype Y] [Fintype B]
    (h : Y → B → ℝ) :
    Nonempty (HistCell (dinurSteurer_thresholdCuts h)) := by
  classical
  have hpair : ({0, 1} : Finset ℝ) ⊆ dinurSteurer_thresholdCuts h := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact dinurSteurer_thresholdCuts_zero_mem h
    · exact dinurSteurer_thresholdCuts_one_mem h
  have hcardpair : ({0, 1} : Finset ℝ).card ≤
      (dinurSteurer_thresholdCuts h).card := Finset.card_le_card hpair
  have hcardtwo : 1 < (dinurSteurer_thresholdCuts h).card := by
    norm_num at hcardpair ⊢
    omega
  let i : Fin ((dinurSteurer_thresholdCuts h).card - 1) :=
    ⟨0, by omega⟩
  exact ⟨HistCell.ofIndex (dinurSteurer_thresholdCuts h) i⟩

/-- The equalized threshold-cell assignment has selected-slice coverage exactly `1 / C` at every
vertex, the common coverage required by correlated sampling. -/
theorem dinurSteurer_equalized_thresholdCell_selected_coverage
    {Y B : Type*} [Fintype Y] [Fintype B] [Nonempty Y] [Nonempty B]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y = ∑ b, h y b ^ 2) :
    let F := dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
    ∀ y : Y,
      (∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
        ((dinurSteurer_equalizedVectorAssignment F σ₀ c hc).ρ.p z : ℝ) *
          (dinurSteurer_equalizedVectorAssignment F σ₀ c hc).f y
            (dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀ z y) z ^ 2) =
        1 / dinurSteurer_equalizedScale c := by
  classical
  let F : VectorAssignment Y B (HistCell (dinurSteurer_thresholdCuts h)) :=
    dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
  change ∀ y : Y,
      (∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
        ((dinurSteurer_equalizedVectorAssignment F σ₀ c hc).ρ.p z : ℝ) *
          (dinurSteurer_equalizedVectorAssignment F σ₀ c hc).f y
            (dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀ z y) z ^ 2) =
        1 / dinurSteurer_equalizedScale c
  have hsum_support : ∀ y : Y,
      (∑ b, h y b ^ 2) = h y (σ y) ^ 2 := by
    intro y
    rw [Finset.sum_eq_single_of_mem (σ y) (by simp)]
    intro b _hb hne
    have hz : h y b = 0 := by
      by_contra hnonzero
      exact hne (hsupp y b hnonzero)
    simp [hz]
  have hcellcov : ∀ y : Y,
      c y = ∑ cell : HistCell (dinurSteurer_thresholdCuts h),
        (F.ρ.p cell : ℝ) * (F.f y (σ y) cell) ^ 2 := by
    intro y
    calc
      c y = h y (σ y) ^ 2 := by
        rw [hcdef y, hsum_support y]
      _ = ∑ cell : HistCell (dinurSteurer_thresholdCuts h), cell.len *
          dinurSteurer_thresholdCellAssignment h y (σ y) cell := by
        symm
        exact dinurSteurer_thresholdCell_indicator_mass h h0 h1 y (σ y)
      _ = ∑ cell : HistCell (dinurSteurer_thresholdCuts h),
          (F.ρ.p cell : ℝ) * (F.f y (σ y) cell) ^ 2 := by
        apply Finset.sum_congr rfl
        intro cell _hcell
        have hcell :
            (F.ρ.p cell : ℝ) = cell.len := by
          simp [F, dinurSteurer_thresholdCellVectorAssignment,
            histCellLengthDistOfCuts, histCellLengthDist, HistCell.len_nonneg cell]
        have hsq :
            dinurSteurer_thresholdCellAssignment h y (σ y) cell ^ 2 =
              dinurSteurer_thresholdCellAssignment h y (σ y) cell := by
          by_cases ht : dinurSteurer_thresholdCellMidpoint cell < h y (σ y) ^ 2
          · simp [dinurSteurer_thresholdCellAssignment,
              dinurSteurer_thresholdAssignment, ht]
          · simp [dinurSteurer_thresholdCellAssignment,
              dinurSteurer_thresholdAssignment, ht]
        rw [hcell]
        change cell.len * dinurSteurer_thresholdCellAssignment h y (σ y) cell =
          cell.len * dinurSteurer_thresholdCellAssignment h y (σ y) cell ^ 2
        rw [hsq]
  intro y
  simpa [F, dinurSteurer_equalizedVectorAssignment,
    dinurSteurer_equalizedSelector] using
    (dinurSteurer_equalizedVectorAssignment_selected_coverage
      F (fun _ y => σ y) σ₀ c hc hcellcov y)

/-- The first-hit bound for one edge of the equalized assignment, with the histogram cutpoints
built from its slice distributions.  The projection constraint stays attached to the shared
slice. -/
theorem dinurSteurer_equalized_firstUnion_prob_ge_of_coverage
    {X Y A B Ω : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (F : VectorAssignment Y B Ω) (σ : Ω → Y → B) (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y : Y,
      c y = ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2)
    (x : X) (y₁ y₂ : Y) (N : ℕ) :
    let F' := dinurSteurer_equalizedVectorAssignment F σ₀ c hc
    let σ' := dinurSteurer_equalizedSelector σ σ₀
    let C := dinurSteurer_equalizedScale c
    let lam : ℝ := 1 / C
    let hlam : 0 < lam := by
      dsimp [lam, C]
      exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
    let hcoverage : ∀ y : Y,
        ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
      intro y
      dsimp [F', σ', lam, C]
      simpa using dinurSteurer_equalizedVectorAssignment_selected_coverage
        F σ σ₀ c hc hcdef y
    let D₁ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₁
    let D₂ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₂
    let Ds : Finset (FDist (Sum Ω Y)) := by
      classical
      exact {D₁, D₂}
    let Cuts : Finset ℝ := familyCuts Ds
    let h0 : 0 ∈ Cuts := by
      exact zero_mem_familyCuts Ds
    let h1 : 1 ∈ Cuts := by
      exact one_mem_familyCuts Ds
    let hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
      intro t ht
      exact familyCuts_mem_Icc Ds t ht
    let ν := histTrial (Sum Ω Y) Cuts h0 h1 hCuts01
    let Q : Sum Ω Y → Prop := fun z =>
      G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
    let H : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
      Q a.1 ∧ histHit D₁ a ∧ histHit D₂ a
    let U : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
      histUnionHit D₁ D₂ a
    letI : DecidablePred (fun a : HistAtom (Sum Ω Y) Cuts =>
        histUnionHit D₁ D₂ a) := Classical.decPred _
    letI : DecidablePred H := Classical.decPred H
    letI : DecidablePred U := Classical.decPred U
    let γ : ℝ :=
      1 - (∑ z, (F'.ρ.p z : ℝ) *
        ((if Q z then (1 : ℝ) else 0) *
          min ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
    (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) ≥
      ((1 - γ) / (1 + γ)) * (1 - (1 - ν.prob U) ^ N) := by
  classical
  dsimp
  let F' := dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' := dinurSteurer_equalizedSelector σ σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    dsimp [F', σ', lam, C]
    simpa using dinurSteurer_equalizedVectorAssignment_selected_coverage
      F σ σ₀ c hc hcdef y
  let D₁ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₁
  let D₂ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₂
  let Ds : Finset (FDist (Sum Ω Y)) := by
    classical
    exact {D₁, D₂}
  let Cuts : Finset ℝ := familyCuts Ds
  have h0 : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1 : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let ν := histTrial (Sum Ω Y) Cuts h0 h1 hCuts01
  let Q : Sum Ω Y → Prop := fun z =>
    G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
  let H : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
    Q a.1 ∧ histHit D₁ a ∧ histHit D₂ a
  let U : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
    histUnionHit D₁ D₂ a
  let : DecidablePred (fun a : HistAtom (Sum Ω Y) Cuts =>
      histUnionHit D₁ D₂ a) := Classical.decPred _
  let : DecidablePred H := Classical.decPred H
  let : DecidablePred U := Classical.decPred U
  let γ : ℝ :=
    1 - (∑ z, (F'.ρ.p z : ℝ) *
      ((if Q z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
  have hcuts₁ : ∀ z : Sum Ω Y, (D₁.p z : ℝ) ∈ Cuts := by
    intro z
    exact pointMass_mem_familyCuts (Ds := Ds) (D := D₁)
      (by simp [Ds]) z
  have hcuts₂ : ∀ z : Sum Ω Y, (D₂.p z : ℝ) ∈ Cuts := by
    intro z
    exact pointMass_mem_familyCuts (Ds := Ds) (D := D₂)
      (by simp [Ds]) z
  have hmain :=
    dinurSteurer_thresholdSlice_firstUnion_prob_ge_of_coverage
      F' σ' hlam hcoverage y₁ y₂ hcuts₁ hcuts₂ h0 h1 hCuts01 Q N
  simpa [F', σ', C, lam, D₁, D₂, Ds, Cuts, ν, Q, H, U, γ] using hmain

/-- The first-hit bound of `dinurSteurer_equalized_firstUnion_prob_ge_of_coverage` with a
positive lower bound on the union probability that does not depend on the edge, so that one
finite-trial amplification factor serves every edge. -/
theorem dinurSteurer_equalized_firstUnion_prob_ge_of_coverage_uniform
    {X Y A B Ω : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (F : VectorAssignment Y B Ω) (σ : Ω → Y → B) (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y : Y,
      c y = ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2)
    (x : X) (y₁ y₂ : Y) (N : ℕ) :
    let F' := dinurSteurer_equalizedVectorAssignment F σ₀ c hc
    let σ' := dinurSteurer_equalizedSelector σ σ₀
    let C := dinurSteurer_equalizedScale c
    let lam : ℝ := 1 / C
    let hlam : 0 < lam := by
      dsimp [lam, C]
      exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
    let hcoverage : ∀ y : Y,
        ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
      intro y
      dsimp [F', σ', lam, C]
      simpa using dinurSteurer_equalizedVectorAssignment_selected_coverage
        F σ σ₀ c hc hcdef y
    let D₁ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₁
    let D₂ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₂
    let Ds : Finset (FDist (Sum Ω Y)) := by
      classical
      exact {D₁, D₂}
    let Cuts : Finset ℝ := familyCuts Ds
    let h0 : 0 ∈ Cuts := by
      exact zero_mem_familyCuts Ds
    let h1 : 1 ∈ Cuts := by
      exact one_mem_familyCuts Ds
    let hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
      intro t ht
      exact familyCuts_mem_Icc Ds t ht
    let ν := histTrial (Sum Ω Y) Cuts h0 h1 hCuts01
    let Q : Sum Ω Y → Prop := fun z =>
      G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
    let H : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
      Q a.1 ∧ histHit D₁ a ∧ histHit D₂ a
    let U : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
      histUnionHit D₁ D₂ a
    letI : DecidablePred (fun a : HistAtom (Sum Ω Y) Cuts =>
        histUnionHit D₁ D₂ a) := Classical.decPred _
    letI : DecidablePred H := Classical.decPred H
    letI : DecidablePred U := Classical.decPred U
    let γ : ℝ :=
      1 - (∑ z, (F'.ρ.p z : ℝ) *
        ((if Q z then (1 : ℝ) else 0) *
          min ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
    (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) ≥
      ((1 - γ) / (1 + γ)) *
        (1 - (1 - (1 / (Fintype.card (Sum Ω Y) : ℝ))) ^ N) := by
  classical
  dsimp
  let F' := dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' := dinurSteurer_equalizedSelector σ σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    dsimp [F', σ', lam, C]
    simpa using dinurSteurer_equalizedVectorAssignment_selected_coverage
      F σ σ₀ c hc hcdef y
  let D₁ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₁
  let D₂ := dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₂
  let Ds : Finset (FDist (Sum Ω Y)) := by
    classical
    exact {D₁, D₂}
  let Cuts : Finset ℝ := familyCuts Ds
  have h0 : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1 : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let ν := histTrial (Sum Ω Y) Cuts h0 h1 hCuts01
  let Q : Sum Ω Y → Prop := fun z =>
    G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
  let H : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
    Q a.1 ∧ histHit D₁ a ∧ histHit D₂ a
  let U : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
    histUnionHit D₁ D₂ a
  let : DecidablePred (fun a : HistAtom (Sum Ω Y) Cuts =>
      histUnionHit D₁ D₂ a) := Classical.decPred _
  let : DecidablePred H := Classical.decPred H
  let : DecidablePred U := Classical.decPred U
  let γ : ℝ :=
    1 - (∑ z, (F'.ρ.p z : ℝ) *
      ((if Q z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
  let M : ℝ :=
    ∑ z, (F'.ρ.p z : ℝ) *
      ((if Q z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))
  have hM0 : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro z _hz
    by_cases hQ : Q z
    · have hmin : 0 ≤ min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2) :=
        le_min (sq_nonneg _) (sq_nonneg _)
      simpa [hQ] using
        (mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) hmin)
    · simp [hQ]
  have hMle : M ≤ lam := by
    have hpoint : ∀ z : Sum Ω Y,
        (F'.ρ.p z : ℝ) *
            ((if Q z then (1 : ℝ) else 0) *
              min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                ((F'.f y₂ (σ' z y₂) z) ^ 2)) ≤
          (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
      intro z
      by_cases hQ : Q z
      · have hmin := min_le_left
            ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F'.ρ.p z)))
      · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
            (F'.f y₁ (σ' z y₁) z) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M ≤ ∑ z, (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun z _hz => hpoint z)
      _ = lam := hcoverage y₁
  have hγ0 : 0 ≤ γ := by
    dsimp [γ]
    have hdiv : M / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle
    linarith
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]
    have hdiv : 0 ≤ M / lam := div_nonneg hM0 hlam.le
    linarith
  have hcuts₁ : ∀ z : Sum Ω Y, (D₁.p z : ℝ) ∈ Cuts := by
    intro z
    exact pointMass_mem_familyCuts (Ds := Ds) (D := D₁)
      (by simp [Ds]) z
  have hunion : 1 / (Fintype.card (Sum Ω Y) : ℝ) ≤ ν.prob U := by
    dsimp [ν, U]
    exact histTrial_union_prob_ge D₁ D₂ hcuts₁ h0 h1 hCuts01
  have hU0 : 0 ≤ ν.prob U := ν.prob_nonneg U
  have hU1 : ν.prob U ≤ 1 := ν.prob_le_one U
  have hpow :
      (1 - ν.prob U) ^ N ≤
        (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N := by
    apply pow_le_pow_left₀
    · linarith
    · linarith [hunion]
  have hsuccess :
      1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N ≤
        1 - (1 - ν.prob U) ^ N := by
    linarith
  have hratio0 : 0 ≤ (1 - γ) / (1 + γ) := by
    apply div_nonneg
    · linarith
    · linarith
  have hmain :=
    dinurSteurer_equalized_firstUnion_prob_ge_of_coverage
      G F σ σ₀ c hc hcdef x y₁ y₂ N
  calc
    (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) ≥
        ((1 - γ) / (1 + γ)) * (1 - (1 - ν.prob U) ^ N) := by
          simpa [F', σ', C, lam, D₁, D₂, Ds, Cuts, ν, Q, H, U, γ] using hmain
    _ ≥ ((1 - γ) / (1 + γ)) *
        (1 - (1 - (1 / (Fintype.card (Sum Ω Y) : ℝ))) ^ N) :=
      mul_le_mul_of_nonneg_left hsuccess hratio0

/-- Convexity of the correlated-sampling ratio: for weights `w ≥ 0` summing to `1` and `γ ≥ 0`,
`∑ i, w i · (1 - γ i)/(1 + γ i) ≥ (1 - ∑ w γ)/(1 + ∑ w γ)`.  The paper uses this to average over
edges; the proof is Cauchy–Schwarz after writing the ratio through `1 / (1 + γ)`. -/
theorem dinurSteurer_correlatedSampling_ratio_convexity
    {I : Type*} [Fintype I]
    (w γ : I → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hγ0 : ∀ i, 0 ≤ γ i) :
    (∑ i, w i * ((1 - γ i) / (1 + γ i))) ≥
      (1 - ∑ i, w i * γ i) / (1 + ∑ i, w i * γ i) := by
  let d : I → ℝ := fun i => 1 + γ i
  let f : I → ℝ := fun i => Real.sqrt (w i * d i)
  let g : I → ℝ := fun i => Real.sqrt (w i / d i)
  have hd0 : ∀ i, 0 < d i := by
    intro i
    dsimp [d]
    linarith [hγ0 i]
  have hfg : ∑ i, f i * g i = 1 := by
    calc
      (∑ i, f i * g i) = ∑ i, w i := by
        apply Finset.sum_congr rfl
        intro i _hi
        dsimp [f, g]
        rw [Real.sqrt_mul (hw0 i), Real.sqrt_div (hw0 i)]
        have hsqrt : Real.sqrt (d i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hd0 i))
        field_simp [hsqrt]
        rw [Real.sq_sqrt (hw0 i)]
      _ = 1 := hwsum
  have hff : ∑ i, f i ^ 2 = ∑ i, w i * d i := by
    apply Finset.sum_congr rfl
    intro i _hi
    dsimp [f]
    exact Real.sq_sqrt (mul_nonneg (hw0 i) (le_of_lt (hd0 i)))
  have hgg : ∑ i, g i ^ 2 = ∑ i, w i / d i := by
    apply Finset.sum_congr rfl
    intro i _hi
    dsimp [g]
    exact Real.sq_sqrt (div_nonneg (hw0 i) (le_of_lt (hd0 i)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset I)) f g
  have hDE :
      1 ≤ (∑ i, w i * d i) * (∑ i, w i / d i) := by
    simpa [hfg, hff, hgg] using hcs
  have hDpos : 0 < ∑ i, w i * d i := by
    have hpoint : ∀ i, w i ≤ w i * d i := by
      intro i
      have hd1 : 1 ≤ d i := by
        dsimp [d]
        linarith [hγ0 i]
      nlinarith [hw0 i]
    have hsum : ∑ i, w i ≤ ∑ i, w i * d i :=
      Finset.sum_le_sum (fun i _hi => hpoint i)
    rw [hwsum] at hsum
    linarith
  have hinv :
      1 / (∑ i, w i * d i) ≤ ∑ i, w i / d i := by
    apply (div_le_iff₀ hDpos).2
    have hDE' :
        1 ≤ (∑ i, w i / d i) * (∑ i, w i * d i) := by
      simpa [mul_comm] using hDE
    simpa [one_mul] using hDE'
  have hleft :
      (∑ i, w i * ((1 - γ i) / (1 + γ i))) =
        2 * (∑ i, w i / d i) - 1 := by
    calc
      (∑ i, w i * ((1 - γ i) / (1 + γ i))) =
          ∑ i, (2 * (w i / d i) - w i) := by
            apply Finset.sum_congr rfl
            intro i _hi
            have hden : (1 : ℝ) + γ i ≠ 0 := by
              linarith [hγ0 i]
            dsimp [d]
            field_simp [hden]; ring
      _ = 2 * (∑ i, w i / d i) - 1 := by
        rw [Finset.sum_sub_distrib]
        rw [← Finset.mul_sum]
        simp [hwsum]
  have hright :
      (1 - ∑ i, w i * γ i) / (1 + ∑ i, w i * γ i) =
        2 / (∑ i, w i * d i) - 1 := by
    have hD :
        (∑ i, w i * d i) = 1 + ∑ i, w i * γ i := by
      calc
        (∑ i, w i * d i) =
            ∑ i, (w i + w i * γ i) := by
              apply Finset.sum_congr rfl
              intro i _hi
              dsimp [d]
              ring
        _ = (∑ i, w i) + ∑ i, w i * γ i := by
              rw [Finset.sum_add_distrib]
        _ = 1 + ∑ i, w i * γ i := by rw [hwsum]
    rw [hD]
    have hden : (1 : ℝ) + ∑ i, w i * γ i ≠ 0 := by
      linarith [hDpos]
    field_simp [hden]; ring
  rw [hleft, hright]
  have hinv2 : 2 / (∑ i, w i * d i) ≤ 2 * (∑ i, w i / d i) := by
    have h := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
    simpa [div_eq_mul_inv] using h
  linarith [hinv2]

/-- On the first-common-hit event the two players' samples from the shared seed coincide. -/
theorem dinurSteurer_firstUnionEvent_histSeedSample_eq
    {N : ℕ} {S : Type*} [Fintype S] {Cuts : Finset ℝ}
    {Ds : Finset (FDist S)}
    (D E : {D : FDist S // D ∈ Ds})
    (H : HistAtom S Cuts → Prop)
    (r : HistSeed N S Cuts Ds)
    (hH : ∀ a, H a → histHit D.val a ∧ histHit E.val a)
    (hfirst : dinurSteurer_firstUnionEvent D.val E.val H r.1) :
    histSeedSample D r = histSeedSample E r := by
  rcases hfirst with ⟨k, hkH, hkprev⟩
  have hkD :
      histFirstHit? D.val r.1 = some k := by
    apply (histFirstHit?_eq_some_iff_first D.val r.1 k).mpr
    refine ⟨(hH (r.1 k) hkH).1, ?_⟩
    intro l hlt hhit
    exact hkprev l hlt (Or.inl hhit)
  have hkE :
      histFirstHit? E.val r.1 = some k := by
    apply (histFirstHit?_eq_some_iff_first E.val r.1 k).mpr
    refine ⟨(hH (r.1 k) hkH).2, ?_⟩
    intro l hlt hhit
    exact hkprev l hlt (Or.inr hhit)
  exact histSeedSample_eq_of_same_firstHit D E r hkD hkE

/-- On a first-common-hit event whose atoms satisfy the projection constraint, the labels the
two players select from the shared seed project to the same answer. -/
theorem dinurSteurer_firstUnionEvent_implies_selector_projection_agreement
    {N : ℕ} {X Y A B S : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A]
    {Cuts : Finset ℝ} {Ds : Finset (FDist S)}
    (G : ProjectionGame X Y A B) (x : X) (y₁ y₂ : Y)
    (σ : S → Y → B)
    (D E : {D : FDist S // D ∈ Ds})
    (H : HistAtom S Cuts → Prop)
    (r : HistSeed N S Cuts Ds)
    (hH : ∀ a, H a → histHit D.val a ∧ histHit E.val a)
    (hQ : ∀ a, H a →
      G.proj x y₁ (σ a.1 y₁) = G.proj x y₂ (σ a.1 y₂))
    (hfirst : dinurSteurer_firstUnionEvent D.val E.val H r.1) :
    G.proj x y₁ (σ (histSeedSample D r) y₁) =
      G.proj x y₂ (σ (histSeedSample E r) y₂) := by
  rcases hfirst with ⟨k, hkH, hkprev⟩
  have hkD :
      histFirstHit? D.val r.1 = some k := by
    apply (histFirstHit?_eq_some_iff_first D.val r.1 k).mpr
    refine ⟨(hH (r.1 k) hkH).1, ?_⟩
    intro l hlt hhit
    exact hkprev l hlt (Or.inl hhit)
  have hkE :
      histFirstHit? E.val r.1 = some k := by
    apply (histFirstHit?_eq_some_iff_first E.val r.1 k).mpr
    refine ⟨(hH (r.1 k) hkH).2, ?_⟩
    intro l hlt hhit
    exact hkprev l hlt (Or.inr hhit)
  have hsame :
      histSeedSample D r = histSeedSample E r := by
    exact histSeedSample_eq_of_same_firstHit D E r hkD hkE
  have hsampleD : histSeedSample D r = (r.1 k).1 := by
    simp [histSeedSample, hkD]
  have hsampleE : histSeedSample E r = (r.1 k).1 := by
    calc
      histSeedSample E r = histSeedSample D r := hsame.symm
      _ = (r.1 k).1 := hsampleD
  calc
    G.proj x y₁ (σ (histSeedSample D r) y₁) =
        G.proj x y₁ (σ (r.1 k).1 y₁) := by rw [hsampleD]
    _ = G.proj x y₂ (σ (r.1 k).1 y₂) := hQ (r.1 k) hkH
    _ = G.proj x y₂ (σ (histSeedSample E r) y₂) := by rw [hsampleE]

/-- The collision square of a deterministic assignment `b` is the probability, over a left
question `x` and two independent right questions `y₁, y₂` drawn given `x`, that `b y₁` and `b y₂`
project to the same answer. -/
theorem dinurSteurer_collisionSquareFor_eq_conditionalProjectionAgreement
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A]
    (G : ProjectionGame X Y A B) (b : Y → B) :
    DinurSteurer.collisionSquareFor G b =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            (if G.proj x y₁ (b y₁) = G.proj x y₂ (b y₂)
              then (1 : ℝ) else 0) := by
  classical
  let q : X → Y → ℝ := fun x y => (G.q.condFst x).p y
  let I : X → Y → A → ℝ := fun x y a =>
    if G.proj x y (b y) = a then 1 else 0
  have hinner : ∀ x : X,
      (∑ a, (∑ y, q x y * I x y a) ^ 2) =
        ∑ y₁, q x y₁ * ∑ y₂, q x y₂ *
          (if G.proj x y₁ (b y₁) = G.proj x y₂ (b y₂)
            then (1 : ℝ) else 0) := by
    intro x
    have hsumIndicator : ∀ y₁ y₂ : Y,
        (∑ a, I x y₁ a * I x y₂ a) =
          (if G.proj x y₁ (b y₁) = G.proj x y₂ (b y₂)
            then (1 : ℝ) else 0) := by
      intro y₁ y₂
      by_cases h :
          G.proj x y₁ (b y₁) = G.proj x y₂ (b y₂)
      · simp [I, h]
      · simp [I, h]
    calc
      (∑ a, (∑ y, q x y * I x y a) ^ 2) =
          ∑ a, (∑ y₁, q x y₁ * I x y₁ a) *
            (∑ y₂, q x y₂ * I x y₂ a) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [pow_two]
      _ = ∑ a, ∑ y₁, (q x y₁ * I x y₁ a) *
            (∑ y₂, q x y₂ * I x y₂ a) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [Finset.sum_mul]
      _ = ∑ y₁, ∑ a, (q x y₁ * I x y₁ a) *
            (∑ y₂, q x y₂ * I x y₂ a) := by
              rw [Finset.sum_comm]
      _ = ∑ y₁, q x y₁ * ∑ a, I x y₁ a *
            (∑ y₂, q x y₂ * I x y₂ a) := by
              apply Finset.sum_congr rfl
              intro y₁ _hy₁
              calc
                (∑ a, (q x y₁ * I x y₁ a) *
                    (∑ y₂, q x y₂ * I x y₂ a)) =
                    ∑ a, q x y₁ *
                      (I x y₁ a * (∑ y₂, q x y₂ * I x y₂ a)) := by
                        apply Finset.sum_congr rfl
                        intro a _ha
                        ring
                _ = q x y₁ * ∑ a, I x y₁ a *
                    (∑ y₂, q x y₂ * I x y₂ a) := by
                        rw [Finset.mul_sum]
      _ = ∑ y₁, q x y₁ * ∑ y₂, q x y₂ *
            ∑ a, I x y₁ a * I x y₂ a := by
              apply Finset.sum_congr rfl
              intro y₁ _hy₁
              congr 1
              calc
                ∑ a, I x y₁ a * (∑ y₂, q x y₂ * I x y₂ a) =
                    ∑ a, ∑ y₂, I x y₁ a * (q x y₂ * I x y₂ a) := by
                      apply Finset.sum_congr rfl
                      intro a _ha
                      rw [Finset.mul_sum]
                _ = ∑ y₂, ∑ a, I x y₁ a *
                    (q x y₂ * I x y₂ a) := by
                      rw [Finset.sum_comm]
                _ = ∑ y₂, q x y₂ * ∑ a, I x y₁ a * I x y₂ a := by
                      apply Finset.sum_congr rfl
                      intro y₂ _hy₂
                      calc
                        ∑ a, I x y₁ a * (q x y₂ * I x y₂ a) =
                            ∑ a, q x y₂ * (I x y₁ a * I x y₂ a) := by
                              apply Finset.sum_congr rfl
                              intro a _ha
                              ring
                        _ = q x y₂ * ∑ a, I x y₁ a * I x y₂ a := by
                              rw [Finset.mul_sum]
      _ = ∑ y₁, q x y₁ * ∑ y₂, q x y₂ *
            (if G.proj x y₁ (b y₁) = G.proj x y₂ (b y₂)
              then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro y₁ _hy₁
              congr 1
              apply Finset.sum_congr rfl
              intro y₂ _hy₂
              rw [hsumIndicator]
  unfold DinurSteurer.collisionSquareFor
  calc
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, (DinurSteurer.collisionMass G b x a) ^ 2) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ a, (∑ y, q x y * I x y a) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply congrArg (fun z => ((G.q.map Prod.fst).p x : ℝ) * z)
            apply Finset.sum_congr rfl
            intro a _ha
            simp [DinurSteurer.collisionMass, q, I]
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          (∑ y₁, q x y₁ * ∑ y₂, q x y₂ *
            (if G.proj x y₁ (b y₁) = G.proj x y₂ (b y₂)
              then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [hinner x]
    _ = _ := by
            dsimp [q]

/-- An event on the shared seed that forces projection agreement has probability at most the
shared-seed projection-agreement probability. -/
theorem dinurSteurer_event_prob_le_sharedSeedProjectionAgreement
    {X Y A B R : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq Y]
    (G : ProjectionGame X Y A B) (ρ : FDist R) (b : R → Y → B)
    (E : X × (Y × (Y × R)) → Prop) [DecidablePred E]
    (hE : ∀ r x y₁ y₂, E (x, (y₁, (y₂, r))) →
      G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂)) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ρ.prob (fun r => E (x, (y₁, (y₂, r))))) ≤
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ r, (ρ.p r : ℝ) *
              (if G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂)
                then (1 : ℝ) else 0) := by
  classical
  let agree : X → Y → Y → R → ℝ := fun x y₁ y₂ r =>
    if G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂) then 1 else 0
  have hprob : ∀ x y₁ y₂,
      ρ.prob (fun r => E (x, (y₁, (y₂, r)))) ≤
        ∑ r, (ρ.p r : ℝ) * agree x y₁ y₂ r := by
    intro x y₁ y₂
    calc
      ρ.prob (fun r => E (x, (y₁, (y₂, r)))) ≤
          ρ.prob (fun r =>
            G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂)) := by
              apply ρ.prob_mono
              intro r hr
              exact hE r x y₁ y₂ hr
      _ = ∑ r, (ρ.p r : ℝ) * agree x y₁ y₂ r := by
            unfold FDist.prob FDist.probNNReal
            rw [NNReal.coe_sum]
            apply Finset.sum_congr rfl
            intro r _hr
            by_cases h :
                G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂) <;>
              simp [agree, h]
  have hagg :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ρ.prob (fun r => E (x, (y₁, (y₂, r))))) ≤
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ r, (ρ.p r : ℝ) * agree x y₁ y₂ r := by
    apply Finset.sum_le_sum
    intro x _hx
    apply mul_le_mul_of_nonneg_left
    · apply Finset.sum_le_sum
      intro y₁ _hy₁
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro y₂ _hy₂
        exact mul_le_mul_of_nonneg_left (hprob x y₁ y₂)
          (NNReal.coe_nonneg _)
      · exact NNReal.coe_nonneg _
    · exact NNReal.coe_nonneg _
  simpa [agree] using hagg

/-- An average of collision squares of deterministic assignments is at most the game value. -/
theorem dinurSteurer_weighted_collisionSquareFor_le_value
    {X Y A B R : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq Y]
    (G : ProjectionGame X Y A B) (ρ : FDist R) (b : R → Y → B) :
    (∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r)) ≤ G.value := by
  calc
    (∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r)) ≤
        ∑ r, (ρ.p r : ℝ) * G.value := by
          apply Finset.sum_le_sum
          intro r _hr
          exact mul_le_mul_of_nonneg_left
            (DinurSteurer.collisionSquareFor_le_value G (b r))
            (NNReal.coe_nonneg _)
    _ = (∑ r, (ρ.p r : ℝ)) * G.value := by
          rw [Finset.sum_mul]
    _ = G.value := by
          have hmass : (∑ r, (ρ.p r : ℝ)) = 1 := by
            exact_mod_cast ρ.mass_one
          simp [hmass]

/-- An average of collision squares of deterministic assignments is at most the squared
collision value `collisionValueSq`. -/
theorem dinurSteurer_weighted_collisionSquareFor_le_collisionValueSq
    {X Y A B R : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq Y]
    (G : ProjectionGame X Y A B) (ρ : FDist R) (b : R → Y → B) :
    (∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r)) ≤
      DinurSteurer.collisionValueSq G := by
  calc
    (∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r)) ≤
        ∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionValueSq G := by
          apply Finset.sum_le_sum
          intro r _hr
          exact mul_le_mul_of_nonneg_left
            (DinurSteurer.collisionSquareFor_le_collisionValueSq G (b r))
            (NNReal.coe_nonneg _)
    _ = (∑ r, (ρ.p r : ℝ)) * DinurSteurer.collisionValueSq G := by
          rw [Finset.sum_mul]
    _ = DinurSteurer.collisionValueSq G := by
          have hmass : (∑ r, (ρ.p r : ℝ)) = 1 := by
            exact_mod_cast ρ.mass_one
          simp [hmass]

/-- Exchanging a weighted double sum: `∑ c, w c · ∑ x, q x · r c x = ∑ x, q x · ∑ c, w c · r c x`.
-/
theorem dinurSteurer_sum_weighted_reindex
    {C X R : Type*} [Fintype C] [Fintype X] [CommRing R]
    (w : C → R) (q : X → R) (r : C → X → R) :
    (∑ c, w c * ∑ x, q x * r c x) =
      ∑ x, q x * ∑ c, w c * r c x := by
  calc
    (∑ c, w c * ∑ x, q x * r c x) =
        ∑ c, ∑ x, w c * (q x * r c x) := by
          apply Finset.sum_congr rfl
          intro c _hc
          rw [Finset.mul_sum]
    _ = ∑ x, ∑ c, w c * (q x * r c x) := by
          rw [Finset.sum_comm]
    _ = ∑ x, ∑ c, q x * (w c * r c x) := by
          apply Finset.sum_congr rfl
          intro x _hx
          apply Finset.sum_congr rfl
          intro c _hc
          ring
    _ = ∑ x, q x * ∑ c, w c * r c x := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [Finset.mul_sum]

/-- The shared-seed projection-agreement probability equals the seed-weighted average of the
collision squares of the deterministic assignments `b r`. -/
theorem dinurSteurer_sharedSeedProjectionAgreement_eq_weighted_collisionSquareFor
    {X Y A B R : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq Y]
    (G : ProjectionGame X Y A B) (ρ : FDist R) (b : R → Y → B) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ r, (ρ.p r : ℝ) *
            (if G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂)
              then (1 : ℝ) else 0)) =
      ∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r) := by
  classical
  let agree : X → Y → Y → R → ℝ := fun x y₁ y₂ r =>
    if G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂) then 1 else 0
  calc
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ r, (ρ.p r : ℝ) * agree x y₁ y₂ r) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ r, (ρ.p r : ℝ) *
              (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * agree x y₁ y₂ r) := by
          apply Finset.sum_congr rfl
          intro x _hx
          refine congrArg (fun z => ((G.q.map Prod.fst).p x : ℝ) * z) ?_
          apply Finset.sum_congr rfl
          intro y₁ _hy₁
          refine congrArg (fun z => ((G.q.condFst x).p y₁ : ℝ) * z) ?_
          have hrex := dinurSteurer_sum_weighted_reindex
            (fun r => (ρ.p r : ℝ))
            (fun y₂ => ((G.q.condFst x).p y₂ : ℝ))
            (fun r y₂ => agree x y₁ y₂ r)
          exact hrex.symm
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ r, (ρ.p r : ℝ) *
            (∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * agree x y₁ y₂ r)) := by
          apply Finset.sum_congr rfl
          intro x _hx
          refine congrArg (fun z => ((G.q.map Prod.fst).p x : ℝ) * z) ?_
          let K : R → Y → ℝ := fun r y₁ =>
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * agree x y₁ y₂ r
          have hrex := dinurSteurer_sum_weighted_reindex
            (fun r => (ρ.p r : ℝ))
            (fun y₁ => ((G.q.condFst x).p y₁ : ℝ))
            K
          simpa [K] using hrex.symm
    _ = ∑ r, (ρ.p r : ℝ) *
          (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            (∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * agree x y₁ y₂ r))) := by
          let K : R → X → ℝ := fun r x =>
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * agree x y₁ y₂ r)
          have hrex := dinurSteurer_sum_weighted_reindex
            (fun r => (ρ.p r : ℝ))
            (fun x => ((G.q.map Prod.fst).p x : ℝ))
            K
          simpa [K] using hrex.symm
    _ = ∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r) := by
          apply Finset.sum_congr rfl
          intro r _hr
          rw [dinurSteurer_collisionSquareFor_eq_conditionalProjectionAgreement]

/-- Averaging over edges: if for every edge the shared-seed event has probability at least
`(1 - γ)/(1 + γ) · s`, then the game value is at least `(1 - E γ)/(1 + E γ) · s`, with `E γ` the
average of `γ` over edges. -/
theorem dinurSteurer_global_firstUnion_value_ge_of_edge_bounds
    {X Y A B R : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq Y]
    (G : ProjectionGame X Y A B) (ρ : FDist R) (b : R → Y → B)
    (E : X × (Y × (Y × R)) → Prop) [DecidablePred E]
    (hE : ∀ r x y₁ y₂, E (x, (y₁, (y₂, r))) →
      G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂))
    (s : ℝ) (hs : 0 ≤ s)
    (γ : X → Y → Y → ℝ)
    (hγ0 : ∀ x y₁ y₂, 0 ≤ γ x y₁ y₂)
    (hprob : ∀ x y₁ y₂,
      ρ.prob (fun r => E (x, (y₁, (y₂, r)))) ≥
        ((1 - γ x y₁ y₂) / (1 + γ x y₁ y₂)) * s) :
    G.value ≥
      ((1 -
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂) /
        (1 +
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂)) * s := by
  classical
  let w : X × (Y × Y) → ℝ := fun i =>
    (G.q.map Prod.fst).p i.1 *
      (G.q.condFst i.1).p i.2.1 *
      (G.q.condFst i.1).p i.2.2
  let g : X × (Y × Y) → ℝ := fun i => γ i.1 i.2.1 i.2.2
  have hqx : ∑ x : X, ((G.q.map Prod.fst).p x : ℝ) = 1 := by
    exact_mod_cast (G.q.map Prod.fst).mass_one
  have hqy : ∀ x : X, ∑ y : Y, ((G.q.condFst x).p y : ℝ) = 1 := by
    intro x
    exact_mod_cast (G.q.condFst x).mass_one
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w]
    positivity
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    exact hγ0 i.1 i.2.1 i.2.2
  have hwsum : ∑ i : X × (Y × Y), w i = 1 := by
    simp_rw [Fintype.sum_prod_type]
    dsimp [w]
    calc
      (∑ x, ∑ y, ∑ y',
          ((G.q.map Prod.fst).p x : ℝ) *
            ((G.q.condFst x).p y : ℝ) *
              ((G.q.condFst x).p y' : ℝ)) =
          ∑ x, ∑ y,
            ((G.q.map Prod.fst).p x : ℝ) *
              ((G.q.condFst x).p y : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply Finset.sum_congr rfl
            intro y _hy
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = 1 := hqx
  have hP :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ρ.prob (fun r => E (x, (y₁, (y₂, r))))) ≤ G.value := by
    calc
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ρ.prob (fun r => E (x, (y₁, (y₂, r))))) ≤
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ r, (ρ.p r : ℝ) *
                  (if G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂)
                    then (1 : ℝ) else 0) :=
        dinurSteurer_event_prob_le_sharedSeedProjectionAgreement G ρ b E hE
      _ = ∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r) :=
        dinurSteurer_sharedSeedProjectionAgreement_eq_weighted_collisionSquareFor G ρ b
      _ ≤ G.value :=
        dinurSteurer_weighted_collisionSquareFor_le_value G ρ b
  have hPlower :
      s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) ≤
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ρ.prob (fun r => E (x, (y₁, (y₂, r))))) := by
    have htransport :
        s * (∑ i : X × (Y × Y), w i *
          ((1 - g i) / (1 + g i))) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              (((1 - γ x y₁ y₂) / (1 + γ x y₁ y₂)) * s) := by
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      dsimp [w, g]
      ring_nf
    calc
      s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) =
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                (((1 - γ x y₁ y₂) / (1 + γ x y₁ y₂)) * s) := htransport
      _ ≤
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ρ.prob (fun r => E (x, (y₁, (y₂, r)))) := by
          apply Finset.sum_le_sum
          intro x _hx
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro y₁ _hy₁
            apply mul_le_mul_of_nonneg_left
            · apply Finset.sum_le_sum
              intro y₂ _hy₂
              exact mul_le_mul_of_nonneg_left
                (hprob x y₁ y₂)
                (NNReal.coe_nonneg _)
            · exact NNReal.coe_nonneg _
          · exact NNReal.coe_nonneg _
  have hconv := dinurSteurer_correlatedSampling_ratio_convexity
    (w := w) (γ := g) hw0 hwsum hg0
  have hratio :
      (1 - ∑ i : X × (Y × Y), w i * g i) /
        (1 + ∑ i : X × (Y × Y), w i * g i) * s ≤
      s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) := by
    have h := mul_le_mul_of_nonneg_right hconv hs
    nlinarith
  have hgamma :
      ∑ i : X × (Y × Y), w i * g i =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂ := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, g]
    ring_nf
  calc
    G.value ≥
        (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ρ.prob (fun r => E (x, (y₁, (y₂, r))))) := hP
    _ ≥ s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) := hPlower
    _ ≥ (1 - ∑ i : X × (Y × Y), w i * g i) /
        (1 + ∑ i : X × (Y × Y), w i * g i) * s := hratio
    _ = ((1 -
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂) /
        (1 +
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂)) * s := by
          rw [hgamma]

/-- The edge average of `dinurSteurer_global_firstUnion_value_ge_of_edge_bounds`, with the
squared collision value in place of the game value. -/
theorem dinurSteurer_global_firstUnion_collisionValueSq_ge_of_edge_bounds
    {X Y A B R : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq Y]
    (G : ProjectionGame X Y A B) (ρ : FDist R) (b : R → Y → B)
    (E : X × (Y × (Y × R)) → Prop) [DecidablePred E]
    (hE : ∀ r x y₁ y₂, E (x, (y₁, (y₂, r))) →
      G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂))
    (s : ℝ) (hs : 0 ≤ s)
    (γ : X → Y → Y → ℝ)
    (hγ0 : ∀ x y₁ y₂, 0 ≤ γ x y₁ y₂)
    (hprob : ∀ x y₁ y₂,
      ρ.prob (fun r => E (x, (y₁, (y₂, r)))) ≥
        ((1 - γ x y₁ y₂) / (1 + γ x y₁ y₂)) * s) :
    DinurSteurer.collisionValueSq G ≥
      ((1 -
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂) /
        (1 +
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂)) * s := by
  classical
  let w : X × (Y × Y) → ℝ := fun i =>
    (G.q.map Prod.fst).p i.1 *
      (G.q.condFst i.1).p i.2.1 *
      (G.q.condFst i.1).p i.2.2
  let g : X × (Y × Y) → ℝ := fun i => γ i.1 i.2.1 i.2.2
  have hqx : ∑ x : X, ((G.q.map Prod.fst).p x : ℝ) = 1 := by
    exact_mod_cast (G.q.map Prod.fst).mass_one
  have hqy : ∀ x : X, ∑ y : Y, ((G.q.condFst x).p y : ℝ) = 1 := by
    intro x
    exact_mod_cast (G.q.condFst x).mass_one
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w]
    positivity
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    exact hγ0 i.1 i.2.1 i.2.2
  have hwsum : ∑ i : X × (Y × Y), w i = 1 := by
    simp_rw [Fintype.sum_prod_type]
    dsimp [w]
    calc
      (∑ x, ∑ y, ∑ y',
          ((G.q.map Prod.fst).p x : ℝ) *
            ((G.q.condFst x).p y : ℝ) *
              ((G.q.condFst x).p y' : ℝ)) =
          ∑ x, ∑ y,
            ((G.q.map Prod.fst).p x : ℝ) *
              ((G.q.condFst x).p y : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply Finset.sum_congr rfl
            intro y _hy
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = 1 := hqx
  have hP :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ρ.prob (fun r => E (x, (y₁, (y₂, r))))) ≤
      DinurSteurer.collisionValueSq G := by
    calc
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ρ.prob (fun r => E (x, (y₁, (y₂, r))))) ≤
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ r, (ρ.p r : ℝ) *
                  (if G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂)
                    then (1 : ℝ) else 0) :=
        dinurSteurer_event_prob_le_sharedSeedProjectionAgreement G ρ b E hE
      _ = ∑ r, (ρ.p r : ℝ) * DinurSteurer.collisionSquareFor G (b r) :=
        dinurSteurer_sharedSeedProjectionAgreement_eq_weighted_collisionSquareFor G ρ b
      _ ≤ DinurSteurer.collisionValueSq G :=
        dinurSteurer_weighted_collisionSquareFor_le_collisionValueSq G ρ b
  have hPlower :
      s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) ≤
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ρ.prob (fun r => E (x, (y₁, (y₂, r))))) := by
    have htransport :
        s * (∑ i : X × (Y × Y), w i *
          ((1 - g i) / (1 + g i))) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              (((1 - γ x y₁ y₂) / (1 + γ x y₁ y₂)) * s) := by
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      dsimp [w, g]
      ring_nf
    calc
      s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) =
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                (((1 - γ x y₁ y₂) / (1 + γ x y₁ y₂)) * s) := htransport
      _ ≤
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ρ.prob (fun r => E (x, (y₁, (y₂, r)))) := by
          apply Finset.sum_le_sum
          intro x _hx
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro y₁ _hy₁
            apply mul_le_mul_of_nonneg_left
            · apply Finset.sum_le_sum
              intro y₂ _hy₂
              exact mul_le_mul_of_nonneg_left
                (hprob x y₁ y₂)
                (NNReal.coe_nonneg _)
            · exact NNReal.coe_nonneg _
          · exact NNReal.coe_nonneg _
  have hconv := dinurSteurer_correlatedSampling_ratio_convexity
    (w := w) (γ := g) hw0 hwsum hg0
  have hratio :
      (1 - ∑ i : X × (Y × Y), w i * g i) /
        (1 + ∑ i : X × (Y × Y), w i * g i) * s ≤
      s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) := by
    have h := mul_le_mul_of_nonneg_right hconv hs
    nlinarith
  have hgamma :
      ∑ i : X × (Y × Y), w i * g i =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂ := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, g]
    ring_nf
  calc
    DinurSteurer.collisionValueSq G ≥
        (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ρ.prob (fun r => E (x, (y₁, (y₂, r))))) := hP
    _ ≥ s * (∑ i : X × (Y × Y), w i *
        ((1 - g i) / (1 + g i))) := hPlower
    _ ≥ (1 - ∑ i : X × (Y × Y), w i * g i) /
        (1 + ∑ i : X × (Y × Y), w i * g i) * s := hratio
    _ = ((1 -
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂) /
        (1 +
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γ x y₁ y₂)) * s := by
          rw [hgamma]

/-- For the equalized threshold-cell assignment, one histogram seed serves every edge: the
first-hit bound holds simultaneously for all edges. -/
theorem dinurSteurer_equalized_global_firstUnion_prob_ge
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y = ∑ b, h y b ^ 2)
    (N : ℕ) :
    let Cells := HistCell (dinurSteurer_thresholdCuts h)
    let F : VectorAssignment Y B Cells :=
      dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
    let F' : VectorAssignment Y B (Sum Cells Y) :=
      dinurSteurer_equalizedVectorAssignment F σ₀ c hc
    let σ' : Sum Cells Y → Y → B :=
      dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀
    let C := dinurSteurer_equalizedScale c
    let lam : ℝ := 1 / C
    let hlam : 0 < lam := by
      dsimp [lam, C]
      exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
    let hcoverage : ∀ y : Y,
        ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
      intro y
      simpa [F, F', σ', lam, C] using
        (dinurSteurer_equalized_thresholdCell_selected_coverage
          h h0 h1 σ hsupp σ₀ c hc hcdef y)
    let D : Y → FDist (Sum Cells Y) := fun y =>
      dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
    let Ds : Finset (FDist (Sum Cells Y)) := by
      classical
      exact Finset.univ.image D
    let Cuts : Finset ℝ := familyCuts Ds
    letI : DecidableEq (FDist (Sum Cells Y)) := by
      classical
      exact Classical.decEq _
    let ν : FDist (HistAtom (Sum Cells Y) Cuts) :=
      histTrial (Sum Cells Y) Cuts
        (zero_mem_familyCuts Ds) (one_mem_familyCuts Ds)
        (fun t ht => familyCuts_mem_Icc Ds t ht)
    let ρseed : FDist (HistSeed N (Sum Cells Y) Cuts Ds) := by
      classical
      exact histSeedDist Ds ν
    let Dsub : Y → {D : FDist (Sum Cells Y) // D ∈ Ds} := by
      classical
      exact fun y =>
        ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
    let Qxy : X → Y → Y → Sum Cells Y → Prop := fun x y₁ y₂ z =>
      G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
    let Hxy : X → Y → Y → HistAtom (Sum Cells Y) Cuts → Prop := fun x y₁ y₂ a =>
      Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
    let E : X × (Y × (Y × HistSeed N (Sum Cells Y) Cuts Ds)) → Prop := fun e =>
      dinurSteurer_firstUnionEvent
        (Dsub e.2.1).val (Dsub e.2.2.1).val
        (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
    letI : DecidablePred E := by
      classical
      exact Classical.decPred _
    let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
      1 - (∑ z, (F'.ρ.p z : ℝ) *
        ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
          min ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
    ∀ x y₁ y₂,
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) ≥
        ((1 - γxy x y₁ y₂) / (1 + γxy x y₁ y₂)) *
          (1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N) := by
  classical
  dsimp
  let Cells := HistCell (dinurSteurer_thresholdCuts h)
  let F : VectorAssignment Y B Cells :=
    dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
  let F' : VectorAssignment Y B (Sum Cells Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum Cells Y → Y → B :=
    dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    simpa [F, F', σ', lam, C] using
      (dinurSteurer_equalized_thresholdCell_selected_coverage
        h h0 h1 σ hsupp σ₀ c hc hcdef y)
  let D : Y → FDist (Sum Cells Y) := fun y =>
    dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
  let Ds : Finset (FDist (Sum Cells Y)) := Finset.univ.image D
  let Dsub : Y → {D : FDist (Sum Cells Y) // D ∈ Ds} := fun y =>
    ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  let Cuts : Finset ℝ := familyCuts Ds
  have h0cut : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1cut : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let : DecidableEq (FDist (Sum Cells Y)) := Classical.decEq _
  let ν : FDist (HistAtom (Sum Cells Y) Cuts) :=
    histTrial (Sum Cells Y) Cuts h0cut h1cut hCuts01
  let ρseed : FDist (HistSeed N (Sum Cells Y) Cuts Ds) :=
    histSeedDist Ds ν
  let Qxy : X → Y → Y → Sum Cells Y → Prop := fun x y₁ y₂ z =>
    G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
  let Hxy : X → Y → Y → HistAtom (Sum Cells Y) Cuts → Prop := fun x y₁ y₂ a =>
    Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
  let E : X × (Y × (Y × HistSeed N (Sum Cells Y) Cuts Ds)) → Prop := fun e =>
    dinurSteurer_firstUnionEvent
      (Dsub e.2.1).val (Dsub e.2.2.1).val
      (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
  let : DecidablePred E := Classical.decPred _
  let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
    1 - (∑ z, (F'.ρ.p z : ℝ) *
      ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
  intro x y₁ y₂
  let D₁ := (Dsub y₁).val
  let D₂ := (Dsub y₂).val
  let Q := Qxy x y₁ y₂
  let H := Hxy x y₁ y₂
  let U : HistAtom (Sum Cells Y) Cuts → Prop := fun a =>
    histUnionHit D₁ D₂ a
  let M : ℝ :=
    ∑ z, (F'.ρ.p z : ℝ) *
      ((if Q z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))
  let γ : ℝ := 1 - M / lam
  let : DecidablePred Q := Classical.decPred _
  let : DecidablePred H := Classical.decPred _
  let : DecidablePred U := Classical.decPred _
  have hcuts₁ : ∀ z : Sum Cells Y,
      ((dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₁).p z : ℝ) ∈ Cuts := by
    intro z
    change ((Dsub y₁).val.p z : ℝ) ∈ Cuts
    exact pointMass_mem_familyCuts (Ds := Ds) (D := Dsub y₁)
      (Dsub y₁).property z
  have hcuts₂ : ∀ z : Sum Cells Y,
      ((dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₂).p z : ℝ) ∈ Cuts := by
    intro z
    change ((Dsub y₂).val.p z : ℝ) ∈ Cuts
    exact pointMass_mem_familyCuts (Ds := Ds) (D := Dsub y₂)
      (Dsub y₂).property z
  have hmain :=
    dinurSteurer_thresholdSlice_firstUnion_prob_ge_of_coverage
      F' σ' hlam hcoverage y₁ y₂ hcuts₁ hcuts₂ h0cut h1cut hCuts01 Q N
  have hM0 : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro z _hz
    by_cases hQ : Q z
    · have hmin : 0 ≤ min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2) :=
        le_min (sq_nonneg _) (sq_nonneg _)
      simpa [hQ] using
        (mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) hmin)
    · simp [hQ]
  have hMle : M ≤ lam := by
    have hpoint : ∀ z : Sum Cells Y,
        (F'.ρ.p z : ℝ) *
            ((if Q z then (1 : ℝ) else 0) *
              min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                ((F'.f y₂ (σ' z y₂) z) ^ 2)) ≤
          (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
      intro z
      by_cases hQ : Q z
      · have hmin := min_le_left
            ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F'.ρ.p z)))
      · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
            (F'.f y₁ (σ' z y₁) z) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M ≤ ∑ z, (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun z _hz => by simpa [Q] using hpoint z)
      _ = lam := hcoverage y₁
  have hγ0 : 0 ≤ γ := by
    dsimp [γ]
    have hdiv : M / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle
    linarith
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]
    have hdiv : 0 ≤ M / lam := div_nonneg hM0 hlam.le
    linarith
  have hmain' :
      (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) ≥
        ((1 - γ) / (1 + γ)) * (1 - (1 - ν.prob U) ^ N) := by
    simpa [ν, D, D₁, D₂, Q, H, U, M, γ] using hmain
  have hcuts₁' : ∀ z : Sum Cells Y, (D₁.p z : ℝ) ∈ Cuts := by
    exact fun z => pointMass_mem_familyCuts (Ds := Ds) (D := Dsub y₁)
      (Dsub y₁).property z
  have hunion : 1 / (Fintype.card (Sum Cells Y) : ℝ) ≤ ν.prob U := by
    dsimp [ν, U]
    exact histTrial_union_prob_ge D₁ D₂ hcuts₁' h0cut h1cut hCuts01
  have hU0 : 0 ≤ ν.prob U := ν.prob_nonneg U
  have hU1 : ν.prob U ≤ 1 := ν.prob_le_one U
  have hpow :
      (1 - ν.prob U) ^ N ≤
        (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N := by
    apply pow_le_pow_left₀
    · linarith
    · linarith [hunion]
  have hsuccess :
      1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N ≤
        1 - (1 - ν.prob U) ^ N := by
    linarith
  have hratio0 : 0 ≤ (1 - γ) / (1 + γ) := by
    apply div_nonneg
    · linarith
    · linarith
  have hseed :
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) =
        (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) := by
    have heq :=
      histSeedDist_prob_trials_event (N := N) Ds ν
        (fun trials => dinurSteurer_firstUnionEvent D₁ D₂ H trials)
    calc
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) =
          ρseed.prob (fun r => dinurSteurer_firstUnionEvent D₁ D₂ H r.1) := by
            apply FDist.prob_congr
            intro r
            simp [E, Dsub, D₁, D₂, H, Hxy, Qxy]
      _ = (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) := by
            simpa [ρseed] using heq
  calc
    ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) =
        (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) := hseed
    _ ≥ ((1 - γ) / (1 + γ)) * (1 - (1 - ν.prob U) ^ N) := hmain'
    _ ≥ ((1 - γ) / (1 + γ)) *
        (1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N) :=
      mul_le_mul_of_nonneg_left hsuccess hratio0
    _ = ((1 - γxy x y₁ y₂) / (1 + γxy x y₁ y₂)) *
        (1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N) := by
          rfl

theorem dinurSteurer_sum_weighted_reindex5
    {C X Y₁ Y₂ B₁ B₂ R : Type*}
    [Fintype C] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype B₁] [Fintype B₂]
    [CommRing R]
    (w : C → R) (qx : X → R) (q₁ : X → Y₁ → R)
    (q₂ : X → Y₁ → Y₂ → R)
    (qb₁ : X → Y₁ → Y₂ → B₁ → R)
    (qb₂ : X → Y₁ → Y₂ → B₁ → B₂ → R)
    (k : C → X → Y₁ → Y₂ → B₁ → B₂ → R) :
    (∑ c, w c * ∑ x, qx x *
      ∑ y₁, q₁ x y₁ * ∑ y₂, q₂ x y₁ y₂ *
        ∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
          k c x y₁ y₂ b₁ b₂) =
      ∑ x, qx x * ∑ y₁, q₁ x y₁ * ∑ y₂, q₂ x y₁ y₂ *
        ∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
          ∑ c, w c * k c x y₁ y₂ b₁ b₂ := by
  calc
    (∑ c, w c * ∑ x, qx x *
      ∑ y₁, q₁ x y₁ * ∑ y₂, q₂ x y₁ y₂ *
        ∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
          k c x y₁ y₂ b₁ b₂) =
        ∑ x, qx x * ∑ c, w c *
          (∑ y₁, q₁ x y₁ * ∑ y₂, q₂ x y₁ y₂ *
            ∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
              k c x y₁ y₂ b₁ b₂) := by
            exact dinurSteurer_sum_weighted_reindex w qx (fun c x => _)
    _ = ∑ x, qx x * ∑ y₁, q₁ x y₁ * ∑ c, w c *
          (∑ y₂, q₂ x y₁ y₂ *
            ∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
              k c x y₁ y₂ b₁ b₂) := by
            apply Finset.sum_congr rfl
            intro x _hx
            refine congrArg (fun z => qx x * z) ?_
            exact dinurSteurer_sum_weighted_reindex (fun c => w c)
              (fun y₁ => q₁ x y₁) (fun c y₁ => _)
    _ = ∑ x, qx x * ∑ y₁, q₁ x y₁ * ∑ y₂, q₂ x y₁ y₂ *
          ∑ c, w c *
            (∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
              k c x y₁ y₂ b₁ b₂) := by
            apply Finset.sum_congr rfl
            intro x _hx
            refine congrArg (fun z => qx x * z) ?_
            apply Finset.sum_congr rfl
            intro y₁ _hy₁
            refine congrArg (fun z => q₁ x y₁ * z) ?_
            exact dinurSteurer_sum_weighted_reindex (fun c => w c)
              (fun y₂ => q₂ x y₁ y₂) (fun c y₂ => _)
    _ = ∑ x, qx x * ∑ y₁, q₁ x y₁ * ∑ y₂, q₂ x y₁ y₂ *
          ∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ c, w c *
            (∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
              k c x y₁ y₂ b₁ b₂) := by
            apply Finset.sum_congr rfl
            intro x _hx
            refine congrArg (fun z => qx x * z) ?_
            apply Finset.sum_congr rfl
            intro y₁ _hy₁
            refine congrArg (fun z => q₁ x y₁ * z) ?_
            apply Finset.sum_congr rfl
            intro y₂ _hy₂
            refine congrArg (fun z => q₂ x y₁ y₂ * z) ?_
            exact dinurSteurer_sum_weighted_reindex (fun c => w c)
              (fun b₁ => qb₁ x y₁ y₂ b₁) (fun c b₁ => _)
    _ = ∑ x, qx x * ∑ y₁, q₁ x y₁ * ∑ y₂, q₂ x y₁ y₂ *
          ∑ b₁, qb₁ x y₁ y₂ b₁ * ∑ b₂, qb₂ x y₁ y₂ b₁ b₂ *
            ∑ c, w c * k c x y₁ y₂ b₁ b₂ := by
            apply Finset.sum_congr rfl
            intro x _hx
            refine congrArg (fun z => qx x * z) ?_
            apply Finset.sum_congr rfl
            intro y₁ _hy₁
            refine congrArg (fun z => q₁ x y₁ * z) ?_
            apply Finset.sum_congr rfl
            intro y₂ _hy₂
            refine congrArg (fun z => q₂ x y₁ y₂ * z) ?_
            apply Finset.sum_congr rfl
            intro b₁ _hb₁
            refine congrArg (fun z => qb₁ x y₁ y₂ b₁ * z) ?_
            exact dinurSteurer_sum_weighted_reindex (fun c => w c)
              (fun b₂ => qb₂ x y₁ y₂ b₁ b₂)
              (fun c b₂ => k c x y₁ y₂ b₁ b₂)

/-- For a `0/1`-valued slice family with selected labels `σ`, the slice-averaged collision
square equals the edge mass: the edge average of the slice-averaged agreement indicator times the
`min` of the two endpoint square masses. -/
theorem dinurSteurer_supported_collisionSquare_eq_edgeMass
    {X Y A B Ω : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (F : VectorAssignment Y B Ω) (σ : Ω → Y → B)
    (h01 : ∀ z y b, F.f y b z = 0 ∨ F.f y b z = 1)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y) :
    (∑ z : Ω, (F.ρ.p z : ℝ) *
      dinurSteurer_fractionalCollisionSquareFor G (fun y b => F.f y b z)) =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ z, (F.ρ.p z : ℝ) *
              ((if G.proj x y₁ (σ z y₁) = G.proj x y₂ (σ z y₂)
                then (1 : ℝ) else 0) *
                min (F.f y₁ (σ z y₁) z ^ 2)
                  (F.f y₂ (σ z y₂) z ^ 2)) := by
  classical
  let k : Ω → X → Y → Y → ℝ := fun z x y₁ y₂ =>
    F.f y₁ (σ z y₁) z * F.f y₂ (σ z y₂) z *
      (if G.proj x y₁ (σ z y₁) = G.proj x y₂ (σ z y₂) then (1 : ℝ) else 0)
  have hcollapse : ∀ z : Ω,
      dinurSteurer_fractionalCollisionSquareFor G (fun y b => F.f y b z) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              k z x y₁ y₂ := by
    intro z
    simpa [k] using
      (dinurSteurer_fractionalCollisionSquareFor_supported G
        (fun y b => F.f y b z) (σ z) (hsupp z))
  have hmin01 : ∀ z y₁ y₂,
      min (F.f y₁ (σ z y₁) z ^ 2) (F.f y₂ (σ z y₂) z ^ 2) =
        F.f y₁ (σ z y₁) z * F.f y₂ (σ z y₂) z := by
    intro z y₁ y₂
    rcases h01 z y₁ (σ z y₁) with h₁ | h₁ <;>
      rcases h01 z y₂ (σ z y₂) with h₂ | h₂ <;>
      simp [h₁, h₂]
  have hreindex :
      (∑ z : Ω, (F.ρ.p z : ℝ) *
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              k z x y₁ y₂) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ z, (F.ρ.p z : ℝ) * k z x y₁ y₂ := by
    calc
      (∑ z : Ω, (F.ρ.p z : ℝ) *
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              k z x y₁ y₂) =
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ z, (F.ρ.p z : ℝ) *
              (∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
                ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * k z x y₁ y₂) := by
            exact dinurSteurer_sum_weighted_reindex
              (fun z : Ω => (F.ρ.p z : ℝ))
              (fun x : X => ((G.q.map Prod.fst).p x : ℝ))
              (fun z x => ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
                ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * k z x y₁ y₂)
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ z, (F.ρ.p z : ℝ) *
                (∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * k z x y₁ y₂) := by
            apply Finset.sum_congr rfl
            intro x _hx
            refine congrArg (fun t => ((G.q.map Prod.fst).p x : ℝ) * t) ?_
            exact dinurSteurer_sum_weighted_reindex
              (fun z : Ω => (F.ρ.p z : ℝ))
              (fun y₁ : Y => ((G.q.condFst x).p y₁ : ℝ))
              (fun z y₁ => ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * k z x y₁ y₂)
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ z, (F.ρ.p z : ℝ) * k z x y₁ y₂ := by
            apply Finset.sum_congr rfl
            intro x _hx
            refine congrArg (fun t => ((G.q.map Prod.fst).p x : ℝ) * t) ?_
            apply Finset.sum_congr rfl
            intro y₁ _hy₁
            refine congrArg (fun t => ((G.q.condFst x).p y₁ : ℝ) * t) ?_
            exact dinurSteurer_sum_weighted_reindex
              (fun z : Ω => (F.ρ.p z : ℝ))
              (fun y₂ : Y => ((G.q.condFst x).p y₂ : ℝ))
              (fun z y₂ => k z x y₁ y₂)
  calc
    (∑ z : Ω, (F.ρ.p z : ℝ) *
      dinurSteurer_fractionalCollisionSquareFor G (fun y b => F.f y b z)) =
        ∑ z : Ω, (F.ρ.p z : ℝ) *
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                k z x y₁ y₂ := by
      apply Finset.sum_congr rfl
      intro z _hz
      rw [hcollapse z]
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ z, (F.ρ.p z : ℝ) * k z x y₁ y₂ := hreindex
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _hx
      congr 1
      apply Finset.sum_congr rfl
      intro y₁ _hy₁
      congr 1
      apply Finset.sum_congr rfl
      intro y₂ _hy₂
      refine congrArg (fun t => ((G.q.condFst x).p y₂ : ℝ) * t) ?_
      apply Finset.sum_congr rfl
      intro z _hz
      rw [hmin01 z y₁ y₂]
      dsimp [k]
      ring

theorem dinurSteurer_thresholdCell_collision_integral_eq
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty Y]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (h : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ h y b)
    (h1 : ∀ y b, h y b ≤ 1) :
    (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
        dinurSteurer_fractionalCollisionSquareFor G
          (fun y b => dinurSteurer_thresholdCellAssignment h y b c)) =
      ∫ τ in (0 : ℝ)..1,
        dinurSteurer_fractionalCollisionSquareFor G
          (dinurSteurer_thresholdAssignment h τ) := by
  let instA : DecidableEq A := inferInstance
  classical
  let : DecidableEq A := instA
  let K : HistCell (dinurSteurer_thresholdCuts h) → X → Y → Y → B → B → ℝ :=
    fun c x y₁ y₂ b₁ b₂ =>
      dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
        dinurSteurer_thresholdCellAssignment h y₂ b₂ c *
          (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0)
  have hreindex :
      (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ b₁, ∑ b₂, K c x y₁ y₂ b₁ b₂) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂, ∑ c, c.len * K c x y₁ y₂ b₁ b₂ := by
    have hgen := dinurSteurer_sum_weighted_reindex5
      (w := fun c : HistCell (dinurSteurer_thresholdCuts h) => c.len)
      (qx := fun x : X => (G.q.map Prod.fst).p x)
      (q₁ := fun x y₁ => (G.q.condFst x).p y₁)
      (q₂ := fun x _y₁ y₂ => (G.q.condFst x).p y₂)
      (qb₁ := fun (_x : X) (_y₁ : Y) (_y₂ : Y) (_b₁ : B) => (1 : ℝ))
      (qb₂ := fun (_x : X) (_y₁ : Y) (_y₂ : Y) (_b₁ : B) (_b₂ : B) => (1 : ℝ))
      (k := K)
    simpa [K] using hgen
  have hmin :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂, ∑ c, c.len * K c x y₁ y₂ b₁ b₂) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂,
                (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                  min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) := by
    apply Finset.sum_congr rfl
    intro x _hx
    refine congrArg (fun z => ((G.q.map Prod.fst).p x : ℝ) * z) ?_
    apply Finset.sum_congr rfl
    intro y₁ _hy₁
    refine congrArg (fun z => ((G.q.condFst x).p y₁ : ℝ) * z) ?_
    apply Finset.sum_congr rfl
    intro y₂ _hy₂
    refine congrArg (fun z => ((G.q.condFst x).p y₂ : ℝ) * z) ?_
    apply Finset.sum_congr rfl
    intro b₁ _hb₁
    apply Finset.sum_congr rfl
    intro b₂ _hb₂
    dsimp [K]
    calc
      (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
          (dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
            dinurSteurer_thresholdCellAssignment h y₂ b₂ c *
              (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0))) =
          (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
            ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
              (dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
                dinurSteurer_thresholdCellAssignment h y₂ b₂ c) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c _hc
            ring
      _ = (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
            min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) := by
            have hoverlap :
                (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
                  (dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
                    dinurSteurer_thresholdCellAssignment h y₂ b₂ c)) =
                  min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) := by
              calc
                (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
                    (dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
                      dinurSteurer_thresholdCellAssignment h y₂ b₂ c)) =
                    ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
                      dinurSteurer_thresholdCellAssignment h y₁ b₁ c *
                        dinurSteurer_thresholdCellAssignment h y₂ b₂ c := by
                          apply Finset.sum_congr rfl
                          intro c _hc
                          ring
                _ = min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) :=
                  dinurSteurer_thresholdCell_overlap_mass h h0 h1 y₁ y₂ b₁ b₂
            rw [hoverlap]
  calc
    (∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
        dinurSteurer_fractionalCollisionSquareFor G
          (fun y b => dinurSteurer_thresholdCellAssignment h y b c)) =
        ∑ c : HistCell (dinurSteurer_thresholdCuts h), c.len *
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ b₁, ∑ b₂, K c x y₁ y₂ b₁ b₂ := by
          apply Finset.sum_congr rfl
          intro c _hc
          simp [dinurSteurer_fractionalCollisionSquareFor, K]
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂, ∑ c, c.len * K c x y₁ y₂ b₁ b₂ := hreindex
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ b₁, ∑ b₂,
                (if G.proj x y₁ b₁ = G.proj x y₂ b₂ then (1 : ℝ) else 0) *
                  min (h y₁ b₁ ^ 2) (h y₂ b₂ ^ 2) := hmin
    _ = ∫ τ in (0 : ℝ)..1,
          dinurSteurer_fractionalCollisionSquareFor G
            (dinurSteurer_thresholdAssignment h τ) := by
          symm
          exact dinurSteurer_threshold_collisionSquare_integral_eq_min G h h0 h1

/-- The equalized threshold-cell assignment keeps the collision lower bound of Lemma 4.3: its
collision aggregate is at least `(1 / C) · (1 - √(1 - ρ²)) · ‖h‖²` when `h` has collision ratio
`ρ`. -/
theorem dinurSteurer_equalized_thresholdCell_collision_ge
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty Y] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : dinurSteurer_fractionalCollisionSquareFor G h =
      ρ * dinurSteurer_fractionalNormSq G h)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1) :
    let F := dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
    (∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
        ((dinurSteurer_equalizedSliceDist F c hc).p z : ℝ) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => dinurSteurer_equalizedAssignment F σ₀ y b z)) ≥
      (1 / dinurSteurer_equalizedScale c) *
        ((1 - Real.sqrt (1 - ρ ^ 2)) *
          dinurSteurer_fractionalNormSq G h) := by
  classical
  let F : VectorAssignment Y B (HistCell (dinurSteurer_thresholdCuts h)) :=
    dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
  change
    (∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
        ((dinurSteurer_equalizedSliceDist F c hc).p z : ℝ) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => dinurSteurer_equalizedAssignment F σ₀ y b z)) ≥
      (1 / dinurSteurer_equalizedScale c) *
        ((1 - Real.sqrt (1 - ρ ^ 2)) *
          dinurSteurer_fractionalNormSq G h)
  have hdet : ∀ y b₁ b₂, h y b₁ ≠ 0 → h y b₂ ≠ 0 → b₁ = b₂ := by
    intro y b₁ b₂ hb₁ hb₂
    exact (hsupp y b₁ hb₁).trans (hsupp y b₂ hb₂).symm
  have hbridge :=
    dinurSteurer_equalized_collisionSquare_ge G F σ₀ c hc
  have hcellmass :
      (∑ cell : HistCell (dinurSteurer_thresholdCuts h),
          (F.ρ.p cell : ℝ) *
            dinurSteurer_fractionalCollisionSquareFor G
              (fun y b => F.f y b cell)) =
        ∑ cell : HistCell (dinurSteurer_thresholdCuts h), cell.len *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => dinurSteurer_thresholdCellAssignment h y b cell) := by
    apply Finset.sum_congr rfl
    intro cell _hcell
    simp [F, dinurSteurer_thresholdCellVectorAssignment,
      histCellLengthDistOfCuts, histCellLengthDist, HistCell.len_nonneg cell]
  have hlemma :=
    (dinurSteurer_lemma_4_3 G h h0 h1 hdet hρ0 hgeom).2
  have hC : 0 ≤ 1 / dinurSteurer_equalizedScale c := by
    exact div_nonneg (by norm_num) (dinurSteurer_equalizedScale_pos c hc).le
  calc
    (∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
        ((dinurSteurer_equalizedSliceDist F c hc).p z : ℝ) *
          dinurSteurer_fractionalCollisionSquareFor G
            (fun y b => dinurSteurer_equalizedAssignment F σ₀ y b z)) ≥
        (1 / dinurSteurer_equalizedScale c) *
          ∑ cell : HistCell (dinurSteurer_thresholdCuts h),
            (F.ρ.p cell : ℝ) *
              dinurSteurer_fractionalCollisionSquareFor G
                (fun y b => F.f y b cell) := hbridge
    _ = (1 / dinurSteurer_equalizedScale c) *
          ∑ cell : HistCell (dinurSteurer_thresholdCuts h), cell.len *
            dinurSteurer_fractionalCollisionSquareFor G
              (fun y b => dinurSteurer_thresholdCellAssignment h y b cell) := by
          rw [hcellmass]
    _ = (1 / dinurSteurer_equalizedScale c) *
          (∫ τ in (0 : ℝ)..1,
            dinurSteurer_fractionalCollisionSquareFor G
              (dinurSteurer_thresholdAssignment h τ)) := by
          rw [dinurSteurer_thresholdCell_collision_integral_eq G h h0 h1]
    _ ≥ (1 / dinurSteurer_equalizedScale c) *
          ((1 - Real.sqrt (1 - ρ ^ 2)) *
            dinurSteurer_fractionalNormSq G h) := by
          exact mul_le_mul_of_nonneg_left hlemma hC

/-- The edge-mass form of `dinurSteurer_equalized_thresholdCell_collision_ge`: the edge mass of
the equalized threshold-cell assignment is at least `(1 / C) · (1 - √(1 - ρ²)) · ‖h‖²`. -/
theorem dinurSteurer_equalized_thresholdCell_edgeMass_ge
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty Y] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : dinurSteurer_fractionalCollisionSquareFor G h =
      ρ * dinurSteurer_fractionalNormSq G h)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1) :
    let F := dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
    let F' := dinurSteurer_equalizedVectorAssignment F σ₀ c hc
    let σ' := dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
            (F'.ρ.p z : ℝ) *
              ((if G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
                then (1 : ℝ) else 0) *
                min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                  ((F'.f y₂ (σ' z y₂) z) ^ 2))) ≥
      (1 / dinurSteurer_equalizedScale c) *
        ((1 - Real.sqrt (1 - ρ ^ 2)) *
          dinurSteurer_fractionalNormSq G h) := by
  classical
  let F : VectorAssignment Y B (HistCell (dinurSteurer_thresholdCuts h)) :=
    dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
  let F' : VectorAssignment Y B (Sum (HistCell (dinurSteurer_thresholdCuts h)) Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y → Y → B :=
    dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀
  change
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
            (F'.ρ.p z : ℝ) *
              ((if G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
                then (1 : ℝ) else 0) *
                min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                  ((F'.f y₂ (σ' z y₂) z) ^ 2))) ≥
      (1 / dinurSteurer_equalizedScale c) *
        ((1 - Real.sqrt (1 - ρ ^ 2)) *
          dinurSteurer_fractionalNormSq G h)
  have h01 : ∀ z y b, F'.f y b z = 0 ∨ F'.f y b z = 1 := by
    intro z y b
    rcases z with cell | y'
    · change dinurSteurer_thresholdCellAssignment h y b cell = 0 ∨
        dinurSteurer_thresholdCellAssignment h y b cell = 1
      by_cases ht : dinurSteurer_thresholdCellMidpoint cell < h y b ^ 2
      · simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht]
      · simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht]
    · change (if y = y' ∧ b = σ₀ y then (1 : ℝ) else 0) = 0 ∨
        (if y = y' ∧ b = σ₀ y then (1 : ℝ) else 0) = 1
      by_cases hcond : y = y' ∧ b = σ₀ y <;> simp [hcond]
  have hsupport : ∀ z y b, F'.f y b z ≠ 0 → b = σ' z y := by
    intro z y b hb
    rcases z with cell | y'
    · change dinurSteurer_thresholdCellAssignment h y b cell ≠ 0 at hb
      change b = σ y
      by_cases ht : dinurSteurer_thresholdCellMidpoint cell < h y b ^ 2
      · simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht] at hb
        have hsq : h y b ^ 2 ≠ 0 := by
          have hmid : 0 ≤ dinurSteurer_thresholdCellMidpoint cell :=
            dinurSteurer_thresholdCellMidpoint_nonneg h h0 h1 cell
          by_contra hz
          rw [hz] at ht
          linarith
        exact hsupp y b (by
          intro hz
          rw [hz] at hsq
          norm_num at hsq)
      · simp [dinurSteurer_thresholdCellAssignment,
          dinurSteurer_thresholdAssignment, ht] at hb
    · change (if y = y' ∧ b = σ₀ y then (1 : ℝ) else 0) ≠ 0 at hb
      change b = σ₀ y
      have hcond : y = y' ∧ b = σ₀ y := by simpa using hb
      exact hcond.2
  have hmass :=
    dinurSteurer_supported_collisionSquare_eq_edgeMass G F' σ' h01 hsupport
  have hcollision :
      (∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
          (F'.ρ.p z : ℝ) *
            dinurSteurer_fractionalCollisionSquareFor G
              (fun y b => F'.f y b z)) ≥
        (1 / dinurSteurer_equalizedScale c) *
          ((1 - Real.sqrt (1 - ρ ^ 2)) *
            dinurSteurer_fractionalNormSq G h) := by
    simpa [F', F, dinurSteurer_equalizedVectorAssignment] using
      (dinurSteurer_equalized_thresholdCell_collision_ge
        G h h0 h1 σ hsupp hρ0 hgeom σ₀ c hc)
  calc
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
            (F'.ρ.p z : ℝ) *
              ((if G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
                then (1 : ℝ) else 0) *
                min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                  ((F'.f y₂ (σ' z y₂) z) ^ 2))) =
        ∑ z : Sum (HistCell (dinurSteurer_thresholdCuts h)) Y,
          (F'.ρ.p z : ℝ) *
            dinurSteurer_fractionalCollisionSquareFor G
              (fun y b => F'.f y b z) := hmass.symm
    _ ≥ _ := hcollision

/-- For the equalized threshold-cell assignment, the first-hit bound on the common seed gives a
lower bound on the game value. -/
theorem dinurSteurer_equalized_global_firstUnion_value_ge
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y = ∑ b, h y b ^ 2)
    (N : ℕ) :
    let Cells := HistCell (dinurSteurer_thresholdCuts h)
    let F : VectorAssignment Y B Cells :=
      dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
    let F' : VectorAssignment Y B (Sum Cells Y) :=
      dinurSteurer_equalizedVectorAssignment F σ₀ c hc
    let σ' : Sum Cells Y → Y → B :=
      dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀
    let C := dinurSteurer_equalizedScale c
    let lam : ℝ := 1 / C
    let hlam : 0 < lam := by
      dsimp [lam, C]
      exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
    let hcoverage : ∀ y : Y,
        ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
      intro y
      simpa [F, F', σ', lam, C] using
        (dinurSteurer_equalized_thresholdCell_selected_coverage
          h h0 h1 σ hsupp σ₀ c hc hcdef y)
    let D : Y → FDist (Sum Cells Y) := fun y =>
      dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
    let Ds : Finset (FDist (Sum Cells Y)) := by
      classical
      exact Finset.univ.image D
    let Cuts : Finset ℝ := familyCuts Ds
    letI : DecidableEq (FDist (Sum Cells Y)) := by
      classical
      exact Classical.decEq _
    let Dsub : Y → {D : FDist (Sum Cells Y) // D ∈ Ds} := by
      classical
      exact fun y =>
        ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
    let Qxy : X → Y → Y → Sum Cells Y → Prop := fun x y₁ y₂ z =>
      G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
    let Hxy : X → Y → Y → HistAtom (Sum Cells Y) Cuts → Prop := fun x y₁ y₂ a =>
      Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
    let E : X × (Y × (Y × HistSeed N (Sum Cells Y) Cuts Ds)) → Prop := fun e =>
      dinurSteurer_firstUnionEvent
        (Dsub e.2.1).val (Dsub e.2.2.1).val
        (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
    letI : DecidablePred E := by
      classical
      exact Classical.decPred _
    let M : X → Y → Y → ℝ := fun x y₁ y₂ =>
      ∑ z, (F'.ρ.p z : ℝ) *
        ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
          min ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2))
    let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
      1 - M x y₁ y₂ / lam
    let s : ℝ :=
      1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N
    G.value ≥
      ((1 -
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γxy x y₁ y₂) /
        (1 +
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γxy x y₁ y₂)) * s := by
  classical
  dsimp
  let Cells := HistCell (dinurSteurer_thresholdCuts h)
  let F : VectorAssignment Y B Cells :=
    dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
  let F' : VectorAssignment Y B (Sum Cells Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum Cells Y → Y → B :=
    dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    simpa [F, F', σ', lam, C] using
      (dinurSteurer_equalized_thresholdCell_selected_coverage
        h h0 h1 σ hsupp σ₀ c hc hcdef y)
  let D : Y → FDist (Sum Cells Y) := fun y =>
    dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
  let Ds : Finset (FDist (Sum Cells Y)) := Finset.univ.image D
  let Dsub : Y → {D : FDist (Sum Cells Y) // D ∈ Ds} := fun y =>
    ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  let Cuts : Finset ℝ := familyCuts Ds
  have h0cut : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1cut : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let : DecidableEq (FDist (Sum Cells Y)) := Classical.decEq _
  let ν : FDist (HistAtom (Sum Cells Y) Cuts) :=
    histTrial (Sum Cells Y) Cuts h0cut h1cut hCuts01
  let ρseed : FDist (HistSeed N (Sum Cells Y) Cuts Ds) :=
    histSeedDist Ds ν
  let Qxy : X → Y → Y → Sum Cells Y → Prop := fun x y₁ y₂ z =>
    G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
  let Hxy : X → Y → Y → HistAtom (Sum Cells Y) Cuts → Prop := fun x y₁ y₂ a =>
    Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
  let E : X × (Y × (Y × HistSeed N (Sum Cells Y) Cuts Ds)) → Prop := fun e =>
    dinurSteurer_firstUnionEvent
      (Dsub e.2.1).val (Dsub e.2.2.1).val
      (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
  let : DecidablePred E := Classical.decPred _
  let M : X → Y → Y → ℝ := fun x y₁ y₂ =>
    ∑ z, (F'.ρ.p z : ℝ) *
      ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))
  let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
    1 - M x y₁ y₂ / lam
  let s : ℝ :=
    1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N
  have hM0 : ∀ x y₁ y₂, 0 ≤ M x y₁ y₂ := by
    intro x y₁ y₂
    dsimp [M]
    apply Finset.sum_nonneg
    intro z _hz
    by_cases hQ : Qxy x y₁ y₂ z
    · have hmin : 0 ≤ min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2) :=
        le_min (sq_nonneg _) (sq_nonneg _)
      simpa [hQ] using
        (mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) hmin)
    · simp [hQ]
  have hMle : ∀ x y₁ y₂, M x y₁ y₂ ≤ lam := by
    intro x y₁ y₂
    have hpoint : ∀ z : Sum Cells Y,
        (F'.ρ.p z : ℝ) *
            ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
              min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                ((F'.f y₂ (σ' z y₂) z) ^ 2)) ≤
          (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
      intro z
      by_cases hQ : Qxy x y₁ y₂ z
      · have hmin := min_le_left
            ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F'.ρ.p z)))
      · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
            (F'.f y₁ (σ' z y₁) z) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M x y₁ y₂ ≤ ∑ z, (F'.ρ.p z : ℝ) *
          (F'.f y₁ (σ' z y₁) z) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun z _hz => hpoint z)
      _ = lam := hcoverage y₁
  have hγ0 : ∀ x y₁ y₂, 0 ≤ γxy x y₁ y₂ := by
    intro x y₁ y₂
    change 0 ≤ 1 - M x y₁ y₂ / lam
    have hdiv : M x y₁ y₂ / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle x y₁ y₂
    linarith
  have hs : 0 ≤ s := by
    dsimp [s]
    have hcard : 0 < (Fintype.card (Sum Cells Y) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcard1_nat : 1 ≤ Fintype.card (Sum Cells Y) := by
      exact Nat.succ_le_iff.mpr Fintype.card_pos
    have hcard1 : (1 : ℝ) ≤ (Fintype.card (Sum Cells Y) : ℝ) := by
      exact_mod_cast hcard1_nat
    have hinv : (1 / (Fintype.card (Sum Cells Y) : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ hcard).2
      nlinarith
    have hbase0 : 0 ≤ (1 : ℝ) - 1 / (Fintype.card (Sum Cells Y) : ℝ) :=
      sub_nonneg.mpr hinv
    have hbase1 : (1 : ℝ) - 1 / (Fintype.card (Sum Cells Y) : ℝ) ≤ 1 := by
      have hinv0 : 0 ≤ (1 / (Fintype.card (Sum Cells Y) : ℝ)) := by positivity
      linarith
    have hpow :
        (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N ≤ (1 : ℝ) ^ N := by
      apply pow_le_pow_left₀
      · exact hbase0
      · exact hbase1
    simpa using (sub_nonneg.mpr hpow)
  let b : HistSeed N (Sum Cells Y) Cuts Ds → Y → B := fun r y =>
    σ' (histSeedSample (Dsub y) r) y
  have hE : ∀ r x y₁ y₂, E (x, (y₁, (y₂, r))) →
      G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂) := by
    intro r x y₁ y₂ hfirst
    dsimp [b]
    apply dinurSteurer_firstUnionEvent_implies_selector_projection_agreement
      G x y₁ y₂ σ' (Dsub y₁) (Dsub y₂) (Hxy x y₁ y₂) r
    · intro a ha
      exact ⟨ha.2.1, ha.2.2⟩
    · intro a ha
      exact ha.1
    · simpa [E] using hfirst
  have hprob : ∀ x y₁ y₂,
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) ≥
        ((1 - γxy x y₁ y₂) / (1 + γxy x y₁ y₂)) * s := by
    intro x y₁ y₂
    have hp :=
      dinurSteurer_equalized_global_firstUnion_prob_ge
        G h h0 h1 σ hsupp σ₀ c hc hcdef N x y₁ y₂
    simpa [Cells, F, F', σ', C, lam, D, Ds, Dsub, Cuts, ν, ρseed,
      Qxy, Hxy, E, M, γxy, s] using hp
  have hglobal :=
    dinurSteurer_global_firstUnion_value_ge_of_edge_bounds
      G ρseed b E hE s hs γxy hγ0 hprob
  exact hglobal

/-- The edge-mass bound inserted into the correlated-sampling ratio: the game-value bound of
Lemma 4.4 for the equalized threshold-cell assignment, at `N` trials. -/
theorem dinurSteurer_equalized_correlatedSampling_endpoint_ge
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    (h : Y → B → ℝ)
    (h0 : ∀ y b, 0 ≤ h y b) (h1 : ∀ y b, h y b ≤ 1)
    (σ : Y → B)
    (hsupp : ∀ y b, h y b ≠ 0 → b = σ y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : dinurSteurer_fractionalCollisionSquareFor G h =
      ρ * dinurSteurer_fractionalNormSq G h)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y = ∑ b, h y b ^ 2)
    (N : ℕ) :
    let Cells := HistCell (dinurSteurer_thresholdCuts h)
    let L : ℝ :=
      (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_fractionalNormSq G h
    let s : ℝ :=
      1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N
    G.value ≥ L / (2 - L) * s := by
  classical
  dsimp
  let Cells := HistCell (dinurSteurer_thresholdCuts h)
  let F : VectorAssignment Y B Cells :=
    dinurSteurer_thresholdCellVectorAssignment h h0 h1 σ hsupp
  let F' : VectorAssignment Y B (Sum Cells Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum Cells Y → Y → B :=
    dinurSteurer_equalizedSelector (fun _ y => σ y) σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    simpa [F, F', σ', lam, C] using
      (dinurSteurer_equalized_thresholdCell_selected_coverage
        h h0 h1 σ hsupp σ₀ c hc hcdef y)
  let D : Y → FDist (Sum Cells Y) := fun y =>
    dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
  let Ds : Finset (FDist (Sum Cells Y)) := Finset.univ.image D
  let Dsub : Y → {D : FDist (Sum Cells Y) // D ∈ Ds} := fun y =>
    ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  let Cuts : Finset ℝ := familyCuts Ds
  have h0cut : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1cut : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let : DecidableEq (FDist (Sum Cells Y)) := Classical.decEq _
  let ν : FDist (HistAtom (Sum Cells Y) Cuts) :=
    histTrial (Sum Cells Y) Cuts h0cut h1cut hCuts01
  let ρseed : FDist (HistSeed N (Sum Cells Y) Cuts Ds) :=
    histSeedDist Ds ν
  let Qxy : X → Y → Y → Sum Cells Y → Prop := fun x y₁ y₂ z =>
    G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
  let Hxy : X → Y → Y → HistAtom (Sum Cells Y) Cuts → Prop := fun x y₁ y₂ a =>
    Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
  let E : X × (Y × (Y × HistSeed N (Sum Cells Y) Cuts Ds)) → Prop := fun e =>
    dinurSteurer_firstUnionEvent
      (Dsub e.2.1).val (Dsub e.2.2.1).val
      (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
  let : DecidablePred E := Classical.decPred _
  let M : X → Y → Y → ℝ := fun x y₁ y₂ =>
    ∑ z, (F'.ρ.p z : ℝ) *
      ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))
  let Mavg : ℝ :=
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * M x y₁ y₂
  let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
    1 - M x y₁ y₂ / lam
  let Γ : ℝ :=
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γxy x y₁ y₂
  let L : ℝ :=
    (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_fractionalNormSq G h
  let s : ℝ :=
    1 - (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N
  have hMle : ∀ x y₁ y₂, M x y₁ y₂ ≤ lam := by
    intro x y₁ y₂
    have hpoint : ∀ z : Sum Cells Y,
        (F'.ρ.p z : ℝ) *
            ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
              min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                ((F'.f y₂ (σ' z y₂) z) ^ 2)) ≤
          (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
      intro z
      by_cases hQ : Qxy x y₁ y₂ z
      · have hmin := min_le_left
            ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F'.ρ.p z)))
      · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
            (F'.f y₁ (σ' z y₁) z) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M x y₁ y₂ ≤ ∑ z, (F'.ρ.p z : ℝ) *
          (F'.f y₁ (σ' z y₁) z) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun z _hz => hpoint z)
      _ = lam := hcoverage y₁
  have hγ0 : ∀ x y₁ y₂, 0 ≤ γxy x y₁ y₂ := by
    intro x y₁ y₂
    change 0 ≤ 1 - M x y₁ y₂ / lam
    have hdiv : M x y₁ y₂ / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle x y₁ y₂
    linarith
  let w : X × (Y × Y) → ℝ := fun i =>
    ((G.q.map Prod.fst).p i.1 : ℝ) *
      (G.q.condFst i.1).p i.2.1 *
        (G.q.condFst i.1).p i.2.2
  let mm : X × (Y × Y) → ℝ := fun i => M i.1 i.2.1 i.2.2
  let gg : X × (Y × Y) → ℝ := fun i => γxy i.1 i.2.1 i.2.2
  have hqx : ∑ x : X, ((G.q.map Prod.fst).p x : ℝ) = 1 := by
    exact_mod_cast (G.q.map Prod.fst).mass_one
  have hqy : ∀ x : X, ∑ y : Y, ((G.q.condFst x).p y : ℝ) = 1 := by
    intro x
    exact_mod_cast (G.q.condFst x).mass_one
  have hwsum : ∑ i : X × (Y × Y), w i = 1 := by
    simp_rw [Fintype.sum_prod_type]
    dsimp [w]
    calc
      (∑ x, ∑ y, ∑ y',
          ((G.q.map Prod.fst).p x : ℝ) *
            ((G.q.condFst x).p y : ℝ) *
              ((G.q.condFst x).p y' : ℝ)) =
          ∑ x, ∑ y,
            ((G.q.map Prod.fst).p x : ℝ) *
              ((G.q.condFst x).p y : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply Finset.sum_congr rfl
            intro y _hy
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = 1 := hqx
  have htransport :
      (∑ i : X × (Y × Y), w i * gg i) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γxy x y₁ y₂ := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, gg]
    ring_nf
  have htransportM :
      (∑ i : X × (Y × Y), w i * mm i) = Mavg := by
    dsimp [Mavg]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, mm]
    ring_nf
  have hdivM :
      (∑ i : X × (Y × Y), w i * (mm i / lam)) =
        (∑ i, w i * mm i) / lam := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hΓformula : Γ = 1 - Mavg / lam := by
    calc
      Γ = ∑ i : X × (Y × Y), w i * gg i := htransport.symm
      _ = ∑ i, w i * (1 - mm i / lam) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rfl
      _ = (∑ i, w i) - ∑ i, w i * (mm i / lam) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            simp
      _ = (∑ i, w i) - (∑ i, w i * mm i) / lam := by rw [hdivM]
      _ = 1 - (∑ i, w i * mm i) / lam := by rw [hwsum]
      _ = 1 - Mavg / lam := by rw [htransportM]
  have hΓ0 : 0 ≤ Γ := by
    dsimp [Γ]
    apply Finset.sum_nonneg
    intro x _hx
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro y₁ _hy₁
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        intro y₂ _hy₂
        exact mul_nonneg (NNReal.coe_nonneg _) (hγ0 x y₁ y₂)
  have hEdge : lam * L ≤ Mavg := by
    have hmass :=
      dinurSteurer_equalized_thresholdCell_edgeMass_ge
        G h h0 h1 σ hsupp hρ0 hgeom σ₀ c hc
    simpa [F, F', σ', C, lam, M, Mavg, L] using hmass
  have hΓle : Γ ≤ 1 - L := by
    have hEL : L ≤ Mavg / lam := by
      apply (le_div_iff₀ hlam).2
      nlinarith [hEdge]
    rw [hΓformula]
    linarith
  have hratio : L / (2 - L) ≤ (1 - Γ) / (1 + Γ) := by
    have hL1 : L ≤ 1 := by linarith [hΓ0, hΓle]
    have hdenL : 0 < 2 - L := by linarith
    have hdenΓ : 0 < 1 + Γ := by linarith
    apply (div_le_div_iff₀ hdenL hdenΓ).2
    nlinarith [hΓle]
  have hs : 0 ≤ s := by
    dsimp [s]
    have hcard : 0 < (Fintype.card (Sum Cells Y) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcard1_nat : 1 ≤ Fintype.card (Sum Cells Y) := by
      exact Nat.succ_le_iff.mpr Fintype.card_pos
    have hcard1 : (1 : ℝ) ≤ (Fintype.card (Sum Cells Y) : ℝ) := by
      exact_mod_cast hcard1_nat
    have hinv : (1 / (Fintype.card (Sum Cells Y) : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ hcard).2
      nlinarith
    have hbase0 : 0 ≤ (1 : ℝ) - 1 / (Fintype.card (Sum Cells Y) : ℝ) :=
      sub_nonneg.mpr hinv
    have hbase1 : (1 : ℝ) - 1 / (Fintype.card (Sum Cells Y) : ℝ) ≤ 1 := by
      have hinv0 : 0 ≤ (1 / (Fintype.card (Sum Cells Y) : ℝ)) := by positivity
      linarith
    have hpow :
        (1 - 1 / (Fintype.card (Sum Cells Y) : ℝ)) ^ N ≤ (1 : ℝ) ^ N := by
      apply pow_le_pow_left₀
      · exact hbase0
      · exact hbase1
    simpa using (sub_nonneg.mpr hpow)
  have hvalue : G.value ≥ (1 - Γ) / (1 + Γ) * s := by
    exact
      dinurSteurer_equalized_global_firstUnion_value_ge
        G h h0 h1 σ hsupp σ₀ c hc hcdef N
  calc
    G.value ≥ (1 - Γ) / (1 + Γ) * s := hvalue
    _ ≥ L / (2 - L) * s := mul_le_mul_of_nonneg_right hratio hs

/-- The label distribution at `y` of slice `ω` used to make a vector assignment deterministic:
weights `F(y, b, ω) / ∑ b', F(y, b', ω)`, or a point mass when the slice is zero at `y`.  This is
the random choice in the proof of Lemma 4.1. -/
noncomputable def dinurSteurer_vectorSliceLabelDist
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty B]
    [DecidableEq Y] [DecidableEq B]
    (F : VectorAssignment Y B Ω) (ω : Ω) (y : Y) : FDist B := by
  classical
  let s : ℝ := ∑ b, F.f y b ω
  by_cases hs : s = 0
  · exact FDist.pure (Classical.choice inferInstance)
  · have hspos : 0 < s := by
      dsimp [s]
      exact lt_of_le_of_ne
        (Finset.sum_nonneg (fun b _hb => F.nonneg y b ω)) (Ne.symm hs)
    let p : B → NNReal := fun b => Real.toNNReal (F.f y b ω / s)
    have hp : ∑ b, p b = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_sum]
      calc
        (∑ b, (p b : ℝ)) = ∑ b, F.f y b ω / s := by
          apply Finset.sum_congr rfl
          intro b _hb
          dsimp [p]
          exact max_eq_left (div_nonneg (F.nonneg y b ω) hspos.le)
        _ = (∑ b, F.f y b ω) / s := by rw [Finset.sum_div]
        _ = 1 := by
          dsimp [s]
          exact div_self (ne_of_gt hspos)
    exact {p := p, mass_one := hp}

/-- The slice law of the determinized assignment on `Ω × (Y → B)`: draw `ω ∼ ρ`, then a label for
each vertex independently from `dinurSteurer_vectorSliceLabelDist F ω`. -/
noncomputable def dinurSteurer_vectorSliceDeterminization
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty B]
    [DecidableEq Y] [DecidableEq B]
    (F : VectorAssignment Y B Ω) : FDist (Ω × (Y → B)) := by
  classical
  let κ : Ω → FDist (Y → B) :=
    fun ω => FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)
  refine
    { p := fun z => F.ρ.p z.1 * (κ z.1).p z.2
      mass_one := ?_ }
  rw [Fintype.sum_prod_type]
  calc
    (∑ x, ∑ x_1, F.ρ.p x * (κ x).p x_1) =
        ∑ x, F.ρ.p x * ∑ x_1, (κ x).p x_1 := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [Finset.mul_sum]
    _ = ∑ x, F.ρ.p x := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [(κ x).mass_one]
          simp
    _ = 1 := F.ρ.mass_one

/-- The deterministic vector assignment of Lemma 4.1: on the slice `(ω, σ)` the vertex `y` puts
all its mass `∑ b', F(y, b', ω)` on the single label `σ y`.  It keeps every per-vertex norm, and
by Jensen's inequality it does not decrease the collision square
(`dinurSteurer_vectorSliceDeterminization_collisionSquare_ge`). -/
noncomputable def dinurSteurer_determinizedVectorAssignment
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty B]
    [DecidableEq Y] [DecidableEq B]
    (F : VectorAssignment Y B Ω) :
    VectorAssignment Y B (Ω × (Y → B)) where
  ρ := dinurSteurer_vectorSliceDeterminization F
  f := fun y b z =>
    (∑ b', F.f y b' z.1) * (if z.2 y = b then 1 else 0)
  nonneg := by
    intro y b z
    have hsum : 0 ≤ ∑ b', F.f y b' z.1 :=
      Finset.sum_nonneg (fun b' _hb' => F.nonneg y b' z.1)
    positivity
  normalized := by
    classical
    intro y
    have hsum : ∀ (ω : Ω) (σ : Y → B),
        ∑ b, (∑ b', F.f y b' ω) * (if σ y = b then (1 : ℝ) else 0) =
          ∑ b', F.f y b' ω := by
      intro ω σ
      rw [Finset.sum_eq_single (σ y)]
      · simp
      · intro b _hb hne
        have hne' : σ y ≠ b := Ne.symm hne
        simp [hne']
      · simp
    have hterm : ∀ (ω : Ω) (σ : Y → B),
        ((dinurSteurer_vectorSliceDeterminization F).p (ω, σ) : ℝ) *
            (∑ b, (∑ b', F.f y b' ω) * (if σ y = b then (1 : ℝ) else 0)) ^ 2 =
          ((F.ρ.p ω : ℝ) *
            (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (∑ b', F.f y b' ω) ^ 2 := by
      intro ω σ
      change
        ((F.ρ.p ω : ℝ) *
            (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (∑ b, (∑ b', F.f y b' ω) * (if σ y = b then (1 : ℝ) else 0)) ^ 2 =
          _
      rw [hsum]
    calc
      ∑ z : Ω × (Y → B),
          ((dinurSteurer_vectorSliceDeterminization F).p z : ℝ) *
            (∑ b, (∑ b', F.f y b' z.1) *
              (if z.2 y = b then (1 : ℝ) else 0)) ^ 2 =
          ∑ ω, ∑ σ,
            ((F.ρ.p ω : ℝ) *
              (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
              (∑ b', F.f y b' ω) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            refine Finset.sum_congr rfl ?_
            intro σ _hσ
            exact hterm ω σ
      _ = ∑ ω, ((F.ρ.p ω : ℝ) *
            (∑ σ, (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ)) *
              (∑ b', F.f y b' ω) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            calc
              ∑ σ, ((F.ρ.p ω : ℝ) *
                  (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ) *
                  (∑ b', F.f y b' ω) ^ 2 =
                  ∑ σ, ((F.ρ.p ω : ℝ) *
                    ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ *
                      (∑ b', F.f y b' ω) ^ 2)) := by
                    apply Finset.sum_congr rfl
                    intro σ _hσ
                    ring
              _ = (F.ρ.p ω : ℝ) *
                    ∑ σ, ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ *
                      (∑ b', F.f y b' ω) ^ 2) := by
                    rw [Finset.mul_sum]
              _ = ((F.ρ.p ω : ℝ) *
                    ∑ σ, (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ) *
                    (∑ b', F.f y b' ω) ^ 2 := by
                    rw [← Finset.sum_mul]
                    simp only [NNReal.coe_sum]
                    ring
      _ = ∑ ω, (F.ρ.p ω : ℝ) * (∑ b', F.f y b' ω) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            rw [(FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).mass_one]
            norm_num
      _ ≤ 1 := F.normalized y

theorem dinurSteurer_determinized_coverage_eq
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty B]
    [DecidableEq Y] [DecidableEq B]
    (F : VectorAssignment Y B Ω) (y : Y) :
    ∑ z : Ω × (Y → B),
        ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) *
          (∑ b, (dinurSteurer_determinizedVectorAssignment F).f y b z) ^ 2 =
      ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
  classical
  have hsum : ∀ (ω : Ω) (σ : Y → B),
      ∑ b, (∑ b', F.f y b' ω) * (if σ y = b then (1 : ℝ) else 0) =
        ∑ b', F.f y b' ω := by
    intro ω σ
    rw [Finset.sum_eq_single (σ y)]
    · simp
    · intro b _hb hne
      have hne' : σ y ≠ b := Ne.symm hne
      simp [hne']
    · simp
  have hterm : ∀ (ω : Ω) (σ : Y → B),
      ((dinurSteurer_determinizedVectorAssignment F).ρ.p (ω, σ) : ℝ) *
          (∑ b, (dinurSteurer_determinizedVectorAssignment F).f y b (ω, σ)) ^ 2 =
        ((F.ρ.p ω : ℝ) *
          (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (∑ b', F.f y b' ω) ^ 2 := by
    intro ω σ
    change
      ((F.ρ.p ω : ℝ) *
          (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (∑ b, (∑ b', F.f y b' ω) *
            (if σ y = b then (1 : ℝ) else 0)) ^ 2 = _
    rw [hsum]
  calc
    ∑ z : Ω × (Y → B),
        ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) *
          (∑ b, (dinurSteurer_determinizedVectorAssignment F).f y b z) ^ 2 =
        ∑ ω, ∑ σ,
          ((F.ρ.p ω : ℝ) *
            (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (∑ b', F.f y b' ω) ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro ω _hω
      apply Finset.sum_congr rfl
      intro σ _hσ
      exact hterm ω σ
    _ = ∑ ω, ((F.ρ.p ω : ℝ) *
          ∑ σ, (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ) *
          (∑ b', F.f y b' ω) ^ 2 := by
      apply Finset.sum_congr rfl
      intro ω _hω
      calc
        ∑ σ, ((F.ρ.p ω : ℝ) *
            (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (∑ b', F.f y b' ω) ^ 2 =
            ∑ σ, ((F.ρ.p ω : ℝ) *
              (((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
                (∑ b', F.f y b' ω) ^ 2)) := by
                apply Finset.sum_congr rfl
                intro σ _hσ
                ring
        _ = (F.ρ.p ω : ℝ) * ∑ σ,
              ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
                (∑ b', F.f y b' ω) ^ 2 := by
              rw [Finset.mul_sum]
        _ = ((F.ρ.p ω : ℝ) *
              ∑ σ, (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ) *
              (∑ b', F.f y b' ω) ^ 2 := by
                rw [← Finset.sum_mul]
                simp only [NNReal.coe_sum]
                ring
    _ = ∑ ω, (F.ρ.p ω : ℝ) * (∑ b', F.f y b' ω) ^ 2 := by
      apply Finset.sum_congr rfl
      intro ω _hω
      rw [(FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).mass_one]
      norm_num

theorem dinurSteurer_vectorSliceLabelDist_fiber
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω] [Nonempty B]
    [DecidableEq Y] [DecidableEq B]
    (F : VectorAssignment Y B Ω) (ω : Ω) (y : Y) (b : B) :
    ∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (if σ y = b then (1 : ℝ) else 0) =
      (dinurSteurer_vectorSliceLabelDist F ω y).p b := by
  classical
  calc
    ∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (if σ y = b then (1 : ℝ) else 0) =
        ∑ σ : Y → B,
          (if σ y = b then
            ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ)
            else 0) := by
              apply Finset.sum_congr rfl
              intro σ _hσ
              by_cases h : σ y = b <;> simp [h]
    _ = ((∑ σ : Y → B,
          if σ y = b then
            (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ
            else 0 : NNReal) : ℝ) := by
          rw [NNReal.coe_sum]
          apply Finset.sum_congr rfl
          intro σ _hσ
          by_cases h : σ y = b <;> simp [h]
    _ = (dinurSteurer_vectorSliceLabelDist F ω y).p b := by
          change
            ((∑ σ : Y → B,
              if σ y = b then
                ∏ j : Y, (dinurSteurer_vectorSliceLabelDist F ω j).p (σ j)
                else 0 : NNReal) : ℝ) =
              (dinurSteurer_vectorSliceLabelDist F ω y).p b
          rw [FDist.pi_fiber_sum]

theorem dinurSteurer_vectorSliceDeterminization_mass
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω)
    (x : X) (a : A) (ω : Ω) :
    ∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ) =
      vectorCollisionMass G F x a ω := by
  classical
  have hlabel : ∀ (y : Y) (b : B),
      (∑ b', F.f y b' ω) *
          (dinurSteurer_vectorSliceLabelDist F ω y).p b =
        F.f y b ω := by
    intro y b
    let s : ℝ := ∑ b', F.f y b' ω
    by_cases hs : s = 0
    · have hsum0 : (∑ b', F.f y b' ω) = 0 := by
        simpa [s] using hs
      have hle : F.f y b ω ≤ ∑ b', F.f y b' ω :=
        Finset.single_le_sum
          (fun b' _hb' => F.nonneg y b' ω) (Finset.mem_univ b)
      have hb0 : F.f y b ω = 0 := by
        apply le_antisymm
        · simpa [hsum0] using hle
        · exact F.nonneg y b ω
      change s * (dinurSteurer_vectorSliceLabelDist F ω y).p b = _
      rw [hs, hb0]
      norm_num
    · have hspos : 0 < s := by
        dsimp [s]
        exact lt_of_le_of_ne
          (Finset.sum_nonneg (fun b' _hb' => F.nonneg y b' ω)) (Ne.symm hs)
      change s * (dinurSteurer_vectorSliceLabelDist F ω y).p b = _
      simp [dinurSteurer_vectorSliceLabelDist, hs, s]
      rw [max_eq_left (div_nonneg (F.nonneg y b ω)
        (le_of_lt hspos))]
      field_simp
      ring
  have hmass : ∀ (y : Y) (b : B),
      ∑ σ : Y → B,
          ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            ((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) =
        F.f y b ω := by
    intro y b
    calc
      _ = ∑ σ : Y → B,
        (∑ b', F.f y b' ω) *
          (((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (if σ y = b then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro σ _hσ
          ring
      _ = (∑ b', F.f y b' ω) *
          ∑ σ : Y → B,
            ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
              (if σ y = b then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
      _ = F.f y b ω := by
          rw [dinurSteurer_vectorSliceLabelDist_fiber]
          exact hlabel y b
  have hswapY (p : (Y → B) → ℝ) (f : (Y → B) → Y → ℝ) :
      ∑ σ, p σ * ∑ y, f σ y =
        ∑ y, ∑ σ, p σ * f σ y := by
    calc
      _ = ∑ σ, ∑ y, p σ * f σ y := by
            apply Finset.sum_congr rfl
            intro σ _hσ
            rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  have hswapB (p : (Y → B) → ℝ) (f : (Y → B) → B → ℝ) :
      ∑ σ, p σ * ∑ b, f σ b =
        ∑ b, ∑ σ, p σ * f σ b := by
    calc
      _ = ∑ σ, ∑ b, p σ * f σ b := by
            apply Finset.sum_congr rfl
            intro σ _hσ
            rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  have hinner : ∀ (y : Y) (b : B),
      ∑ σ : Y → B,
          ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) *
              (if G.proj x y b = a then (1 : ℝ) else 0)) =
        F.f y b ω * (if G.proj x y b = a then (1 : ℝ) else 0) := by
    intro y b
    let p : (Y → B) → ℝ :=
      fun σ => ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ)
    let s : ℝ := ∑ b', F.f y b' ω
    let i : (Y → B) → ℝ := fun σ => if σ y = b then 1 else 0
    let j : ℝ := if G.proj x y b = a then 1 else 0
    have hmass' : ∑ σ, p σ * (s * i σ) = F.f y b ω := by
      simpa [p, s, i] using hmass y b
    have h := congrArg (fun z : ℝ => z * j) hmass'
    calc
      ∑ σ, p σ * ((s * i σ) * j) =
          ∑ σ, (p σ * (s * i σ)) * j := by
            apply Finset.sum_congr rfl
            intro σ _hσ
            ring
      _ = (∑ σ, p σ * (s * i σ)) * j := by
            symm
            exact Finset.sum_mul (Finset.univ : Finset (Y → B))
              (fun σ => p σ * (s * i σ)) j
      _ = F.f y b ω * j := h
      _ = F.f y b ω * (if G.proj x y b = a then 1 else 0) := by rfl
  unfold vectorCollisionMass
  simp_rw [dinurSteurer_determinizedVectorAssignment]
  calc
    (∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          ∑ y, ((G.q.condFst x).p y : ℝ) *
            ∑ b, ((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) *
              (if G.proj x y b = a then 1 else 0)) =
      ∑ y, ∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (((G.q.condFst x).p y : ℝ) *
            ∑ b, ((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) *
              (if G.proj x y b = a then 1 else 0)) := by
            simpa using
              (hswapY
                (fun σ : Y → B =>
                  ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ))
                (fun σ (y : Y) =>
                  ((G.q.condFst x).p y : ℝ) *
                    ∑ b, ((∑ b', F.f y b' ω) *
                      (if σ y = b then (1 : ℝ) else 0)) *
                      (if G.proj x y b = a then 1 else 0)))
    _ = ∑ y, ((G.q.condFst x).p y : ℝ) *
        ∑ σ : Y → B,
          ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            ∑ b, ((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) *
              (if G.proj x y b = a then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro y _hy
            calc
              _ = ∑ σ : Y → B,
                  ((G.q.condFst x).p y : ℝ) *
                    (((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
                      ∑ b, ((∑ b', F.f y b' ω) *
                        (if σ y = b then (1 : ℝ) else 0)) *
                        (if G.proj x y b = a then 1 else 0)) := by
                    apply Finset.sum_congr rfl
                    intro σ _hσ
                    ring
              _ = _ := by simp only [Finset.mul_sum]
    _ = ∑ y, ((G.q.condFst x).p y : ℝ) *
        ∑ b, ∑ σ : Y → B,
          ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) *
              (if G.proj x y b = a then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            simpa using
              (hswapB
                (fun σ : Y → B =>
                  ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ))
                (fun σ (b : B) =>
                  ((∑ b', F.f y b' ω) *
                    (if σ y = b then (1 : ℝ) else 0)) *
                    (if G.proj x y b = a then 1 else 0)))
    _ = vectorCollisionMass G F x a ω := by
            simp_rw [hinner]
            rfl

theorem dinurSteurer_vectorSliceDeterminization_collisionSquare_ge
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω) :
    vectorCollisionSquareFor G F ≤
      vectorCollisionSquareFor G (dinurSteurer_determinizedVectorAssignment F) := by
  classical
  have hjensen : ∀ (x : X) (a : A) (ω : Ω),
      (∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ)) ^ 2 ≤
      ∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ)) ^ 2 := by
    intro x a ω
    exact DinurSteurer.weighted_average_sq_le_weighted_square
      (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y))
      (fun σ : Y → B =>
        vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
          x a (ω, σ))
  unfold vectorCollisionSquareFor
  simp only [Fintype.sum_prod_type]
  change
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
        (vectorCollisionMass G F x a ω) ^ 2) ≤
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ a, ∑ ω, ∑ σ : Y → B,
        ((F.ρ.p ω) *
          (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ)) ^ 2
  refine Finset.sum_le_sum ?_
  intro x _hx
  apply mul_le_mul_of_nonneg_left
  · refine Finset.sum_le_sum ?_
    intro a _ha
    refine Finset.sum_le_sum ?_
    intro ω _hω
    calc
      (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2 =
        (F.ρ.p ω : ℝ) *
          (∑ σ : Y → B,
            ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
              vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
                x a (ω, σ)) ^ 2 := by
                  rw [← dinurSteurer_vectorSliceDeterminization_mass G F x a ω]
      _ ≤ (F.ρ.p ω : ℝ) *
          ∑ σ : Y → B,
            ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
              (vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
                x a (ω, σ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hjensen x a ω) (NNReal.coe_nonneg _)
      _ = ∑ σ : Y → B,
          ((F.ρ.p ω : ℝ) *
            (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (vectorCollisionMass G (dinurSteurer_determinizedVectorAssignment F)
              x a (ω, σ)) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro σ _hσ
            ring
  · exact NNReal.coe_nonneg _

/-- Expansion of a sum over answers of products of indicator sums: the pair product summed over
answers `a` is the sum over pairs `y₁, y₂` of the products whose labels agree. -/
theorem dinurSteurer_indicatorPairAggregate
    {A Y Ω : Type*} [Fintype A] [Fintype Y] [Fintype Ω] [DecidableEq A]
    (q : Y → ℝ) (r : Ω → ℝ) (u : Ω → Y → ℝ) (p : Ω → Y → A) :
    (∑ a : A, ∑ z : Ω, r z *
      (∑ y₁ : Y, q y₁ * (u z y₁ * (if p z y₁ = a then (1 : ℝ) else 0))) *
      (∑ y₂ : Y, q y₂ * (u z y₂ * (if p z y₂ = a then (1 : ℝ) else 0)))) =
      ∑ y₁ : Y, q y₁ *
        ∑ y₂ : Y, q y₂ *
          ∑ z : Ω, r z *
            (u z y₁ * u z y₂ *
              (if p z y₁ = p z y₂ then (1 : ℝ) else 0)) := by
  classical
  have hlabel : ∀ (v₁ v₂ : A),
      (∑ a : A, (if v₁ = a then (1 : ℝ) else 0) *
        (if v₂ = a then 1 else 0)) =
        (if v₁ = v₂ then 1 else 0) := by
    intro v₁ v₂
    by_cases hv : v₁ = v₂
    · subst v₂
      simp
    · rw [Finset.sum_eq_single v₁]
      · simp [hv, eq_comm]
      · intro a _ha hne
        simp [Ne.symm hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
  let t : A → Ω → Y → Y → ℝ := fun a z y₁ y₂ =>
    r z * (q y₁ * (u z y₁ * (if p z y₁ = a then (1 : ℝ) else 0))) *
      (q y₂ * (u z y₂ * (if p z y₂ = a then (1 : ℝ) else 0)))
  have hexpand :
      (∑ a : A, ∑ z : Ω, r z *
        (∑ y₁ : Y, q y₁ * (u z y₁ * (if p z y₁ = a then (1 : ℝ) else 0))) *
        (∑ y₂ : Y, q y₂ * (u z y₂ * (if p z y₂ = a then (1 : ℝ) else 0)))) =
        ∑ a : A, ∑ z : Ω, ∑ y₁ : Y, ∑ y₂ : Y, t a z y₁ y₂ := by
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro z _hz
    calc
      r z *
          (∑ y₁ : Y, q y₁ * (u z y₁ * (if p z y₁ = a then (1 : ℝ) else 0))) *
          (∑ y₂ : Y, q y₂ * (u z y₂ * (if p z y₂ = a then (1 : ℝ) else 0))) =
        r z *
          ((∑ y₁ : Y, q y₁ * (u z y₁ * (if p z y₁ = a then (1 : ℝ) else 0))) *
            (∑ y₂ : Y, q y₂ * (u z y₂ * (if p z y₂ = a then (1 : ℝ) else 0)))) := by
              ring
      _ = r z *
          (∑ y₁ : Y, ∑ y₂ : Y,
            (q y₁ * (u z y₁ * (if p z y₁ = a then (1 : ℝ) else 0))) *
              (q y₂ * (u z y₂ * (if p z y₂ = a then (1 : ℝ) else 0)))) := by
              rw [Finset.sum_mul_sum]
      _ = ∑ y₁ : Y, ∑ y₂ : Y, t a z y₁ y₂ := by
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y₁ _hy₁
              apply Finset.sum_congr rfl
              intro y₂ _hy₂
              dsimp [t]
              ring
  have hperm :
      (∑ a : A, ∑ z : Ω, ∑ y₁ : Y, ∑ y₂ : Y, t a z y₁ y₂) =
        ∑ y₁ : Y, ∑ y₂ : Y, ∑ z : Ω, ∑ a : A, t a z y₁ y₂ := by
    calc
      (∑ a : A, ∑ z : Ω, ∑ y₁ : Y, ∑ y₂ : Y, t a z y₁ y₂) =
          ∑ z : Ω, ∑ a : A, ∑ y₁ : Y, ∑ y₂ : Y, t a z y₁ y₂ := by
            exact Finset.sum_comm
              (s := (Finset.univ : Finset A))
              (t := (Finset.univ : Finset Ω))
              (f := fun a z => ∑ y₁ : Y, ∑ y₂ : Y, t a z y₁ y₂)
      _ = ∑ z : Ω, ∑ y₁ : Y, ∑ a : A, ∑ y₂ : Y, t a z y₁ y₂ := by
            apply Finset.sum_congr rfl
            intro z _hz
            exact Finset.sum_comm
              (s := (Finset.univ : Finset A))
              (t := (Finset.univ : Finset Y))
              (f := fun a y₁ => ∑ y₂ : Y, t a z y₁ y₂)
      _ = ∑ z : Ω, ∑ y₁ : Y, ∑ y₂ : Y, ∑ a : A, t a z y₁ y₂ := by
            apply Finset.sum_congr rfl
            intro z _hz
            apply Finset.sum_congr rfl
            intro y₁ _hy₁
            exact Finset.sum_comm
              (s := (Finset.univ : Finset A))
              (t := (Finset.univ : Finset Y))
              (f := fun a y₂ => t a z y₁ y₂)
      _ = ∑ y₁ : Y, ∑ z : Ω, ∑ y₂ : Y, ∑ a : A, t a z y₁ y₂ := by
            exact Finset.sum_comm
              (s := (Finset.univ : Finset Ω))
              (t := (Finset.univ : Finset Y))
              (f := fun z y₁ => ∑ y₂ : Y, ∑ a : A, t a z y₁ y₂)
      _ = ∑ y₁ : Y, ∑ y₂ : Y, ∑ z : Ω, ∑ a : A, t a z y₁ y₂ := by
            apply Finset.sum_congr rfl
            intro y₁ _hy₁
            exact Finset.sum_comm
              (s := (Finset.univ : Finset Ω))
              (t := (Finset.univ : Finset Y))
              (f := fun z y₂ => ∑ a : A, t a z y₁ y₂)
  have hcollapse (y₁ y₂ : Y) (z : Ω) :
      (∑ a : A, t a z y₁ y₂) =
        q y₁ * (q y₂ * (r z * (u z y₁ * u z y₂ *
          ∑ a : A, (if p z y₁ = a then (1 : ℝ) else 0) *
            (if p z y₂ = a then 1 else 0)))) := by
    calc
      (∑ a : A, t a z y₁ y₂) =
          ∑ a : A,
            (q y₁ * (q y₂ * (r z * (u z y₁ * u z y₂)))) *
              ((if p z y₁ = a then (1 : ℝ) else 0) *
                (if p z y₂ = a then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro a _ha
              dsimp [t]
              ring
      _ = (q y₁ * (q y₂ * (r z * (u z y₁ * u z y₂)))) *
          ∑ a : A, (if p z y₁ = a then (1 : ℝ) else 0) *
            (if p z y₂ = a then 1 else 0) := by
              rw [Finset.mul_sum]
      _ = q y₁ * (q y₂ * (r z * (u z y₁ * u z y₂ *
          ∑ a : A, (if p z y₁ = a then (1 : ℝ) else 0) *
            (if p z y₂ = a then 1 else 0)))) := by
              rw [hlabel]
              ring
  calc
    _ = ∑ a : A, ∑ z : Ω, ∑ y₁ : Y, ∑ y₂ : Y, t a z y₁ y₂ := hexpand
    _ = ∑ y₁ : Y, ∑ y₂ : Y, ∑ z : Ω, ∑ a : A, t a z y₁ y₂ := hperm
    _ = ∑ y₁ : Y, ∑ y₂ : Y, ∑ z : Ω,
        q y₁ * (q y₂ * (r z * (u z y₁ * u z y₂ *
          ∑ a : A, (if p z y₁ = a then (1 : ℝ) else 0) *
            (if p z y₂ = a then 1 else 0)))) := by
          apply Finset.sum_congr rfl
          intro y₁ _hy₁
          apply Finset.sum_congr rfl
          intro y₂ _hy₂
          apply Finset.sum_congr rfl
          intro z _hz
          rw [hcollapse]
    _ = ∑ y₁ : Y, ∑ y₂ : Y, ∑ z : Ω,
        q y₁ * (q y₂ * (r z * (u z y₁ * u z y₂ *
          (if p z y₁ = p z y₂ then (1 : ℝ) else 0)))) := by
          apply Finset.sum_congr rfl
          intro y₁ _hy₁
          apply Finset.sum_congr rfl
          intro y₂ _hy₂
          apply Finset.sum_congr rfl
          intro z _hz
          rw [hlabel]
    _ = _ := by
          simp only [Finset.mul_sum]

/-- For a vector assignment supported on the labels `σ`, the vector collision square is the
edge average, over slices, of the product of the two selected-label values times the projection
agreement indicator. -/
theorem dinurSteurer_vectorCollisionSquareFor_supported
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq A] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y) :
    vectorCollisionSquareFor G F =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ z, (F.ρ.p z : ℝ) *
              (F.f y₁ (σ z y₁) z * F.f y₂ (σ z y₂) z *
                (if G.proj x y₁ (σ z y₁) =
                    G.proj x y₂ (σ z y₂) then (1 : ℝ) else 0)) := by
  classical
  have hmass : ∀ (z : Ω) (x : X) (a : A),
      vectorCollisionMass G F x a z =
        ∑ y, ((G.q.condFst x).p y : ℝ) *
          (F.f y (σ z y) z *
            (if G.proj x y (σ z y) = a then (1 : ℝ) else 0)) := by
    intro z x a
    unfold vectorCollisionMass
    apply Finset.sum_congr rfl
    intro y _hy
    congr 1
    rw [Finset.sum_eq_single (σ z y)]
    · simp
    · intro b _hb hne
      have hz : F.f y b z = 0 := by
        by_contra hnonzero
        exact hne (hsupp z y b hnonzero)
      rw [hz]
      ring
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  unfold vectorCollisionSquareFor
  simp_rw [hmass, pow_two]
  apply Finset.sum_congr rfl
  intro x _hx
  congr 1
  simpa [mul_assoc] using
    (dinurSteurer_indicatorPairAggregate
      (q := fun y : Y => ((G.q.condFst x).p y : ℝ))
      (r := fun z : Ω => (F.ρ.p z : ℝ))
      (u := fun z y => F.f y (σ z y) z)
      (p := fun z y => G.proj x y (σ z y)))

/-- The squared norm of a vector assignment: `∑ y, q(y) · ∑ ω, ρ(ω) · (∑ b, F(y, b, ω))²`, with
`q` the right-question marginal.  The square is taken after summing over labels; for a
deterministic assignment it is the average of the fractional norms of the slices. -/
noncomputable def dinurSteurer_vectorNormSq
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω) : ℝ :=
  ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
    ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω)^2

theorem dinurSteurer_determinized_vectorNormSq_eq_vectorNormSq
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω) :
    dinurSteurer_vectorNormSq G (dinurSteurer_determinizedVectorAssignment F) =
      dinurSteurer_vectorNormSq G F := by
  unfold dinurSteurer_vectorNormSq
  apply Finset.sum_congr rfl
  intro y _hy
  rw [dinurSteurer_determinized_coverage_eq]

/-- The vector assignment `r · F`, for `r ≥ 0` small enough that the scaled assignment still
satisfies the normalization of `VectorAssignment`. -/
def dinurSteurer_scaledVectorAssignment
    {Y B Ω : Type*} [Fintype Y] [Fintype B] [Fintype Ω]
    (F : VectorAssignment Y B Ω) (r : ℝ) (hr0 : 0 ≤ r)
    (hrnorm : ∀ y, r ^ 2 *
      (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) ≤ 1) :
    VectorAssignment Y B Ω where
  ρ := F.ρ
  f := fun y b ω => r * F.f y b ω
  nonneg := by
    intro y b ω
    exact mul_nonneg hr0 (F.nonneg y b ω)
  normalized := by
    intro y
    calc
      ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, r * F.f y b ω) ^ 2 =
          ∑ ω, (F.ρ.p ω : ℝ) *
            (r * ∑ b, F.f y b ω) ^ 2 := by
              apply Finset.sum_congr rfl
              intro ω _hω
              rw [Finset.mul_sum]
      _ = ∑ ω, r ^ 2 *
            ((F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) := by
              apply Finset.sum_congr rfl
              intro ω _hω
              ring
      _ = r ^ 2 * (∑ ω, (F.ρ.p ω : ℝ) *
            (∑ b, F.f y b ω) ^ 2) := by
              rw [Finset.mul_sum]
      _ ≤ 1 := hrnorm y

theorem dinurSteurer_vectorCollisionSquareFor_scaled
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω)
    (r : ℝ) (hr0 : 0 ≤ r)
    (hrnorm : ∀ y, r ^ 2 *
      (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) ≤ 1) :
    vectorCollisionSquareFor G (dinurSteurer_scaledVectorAssignment F r hr0 hrnorm) =
      r ^ 2 * vectorCollisionSquareFor G F := by
  classical
  have hmass : ∀ x a ω,
      vectorCollisionMass G (dinurSteurer_scaledVectorAssignment F r hr0 hrnorm)
          x a ω = r * vectorCollisionMass G F x a ω := by
    intro x a ω
    simp only [vectorCollisionMass]
    calc
      (∑ y, ((G.q.condFst x).p y : ℝ) *
          ∑ b, r * F.f y b ω * (if G.proj x y b = a then 1 else 0)) =
        ∑ y, ((G.q.condFst x).p y : ℝ) *
          (r * ∑ b, F.f y b ω * (if G.proj x y b = a then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _hb
            ring
      _ = r * (∑ y, ((G.q.condFst x).p y : ℝ) *
          ∑ b, F.f y b ω * (if G.proj x y b = a then 1 else 0)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _hy
            ring
  unfold vectorCollisionSquareFor
  simp_rw [hmass]
  simp only [dinurSteurer_scaledVectorAssignment]
  calc
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (r * vectorCollisionMass G F x a ω) ^ 2 =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, ∑ ω, r ^ 2 *
          ((F.ρ.p ω : ℝ) * (vectorCollisionMass G F x a ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _hx
            congr 1
            apply Finset.sum_congr rfl
            intro a _ha
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, r ^ 2 * ∑ ω, (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x _hx
            congr 1
            apply Finset.sum_congr rfl
            intro a _ha
            rw [Finset.mul_sum]
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        (r ^ 2 * ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _hx
            congr 1
            rw [Finset.mul_sum]
    _ = ∑ x, r ^ 2 * (((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _hx
            ring
    _ = r ^ 2 * ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2 := by
            rw [Finset.mul_sum]

theorem dinurSteurer_vectorNormSq_scaled
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω)
    (r : ℝ) (hr0 : 0 ≤ r)
    (hrnorm : ∀ y, r ^ 2 *
      (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) ≤ 1) :
    dinurSteurer_vectorNormSq G
        (dinurSteurer_scaledVectorAssignment F r hr0 hrnorm) =
      r ^ 2 * dinurSteurer_vectorNormSq G F := by
  classical
  unfold dinurSteurer_vectorNormSq
  simp only [dinurSteurer_scaledVectorAssignment]
  have hsum : ∀ y ω, ∑ b, r * F.f y b ω = r * ∑ b, F.f y b ω := by
    intro y ω
    rw [Finset.mul_sum]
  calc
    ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, r * F.f y b ω) ^ 2 =
      ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) *
          (r * ∑ b, F.f y b ω) ^ 2 := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            apply Finset.sum_congr rfl
            intro ω _hω
            rw [hsum]
    _ = ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
        ∑ ω, r ^ 2 * ((F.ρ.p ω : ℝ) *
          (∑ b, F.f y b ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
    _ = ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
        (r ^ 2 * ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ b, F.f y b ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            rw [Finset.mul_sum]
    _ = ∑ y, r ^ 2 * (((G.q.map Prod.snd).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro y _hy
            ring
    _ = r ^ 2 * ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
          rw [Finset.mul_sum]

theorem dinurSteurer_vectorCollisionSquareFor_le_vectorNormSq
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [DecidableEq A]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω) :
    vectorCollisionSquareFor G F ≤ dinurSteurer_vectorNormSq G F := by
  classical
  let g : X → Y → A → Ω → ℝ := fun x y a ω =>
    ∑ b, F.f y b ω * (if G.proj x y b = a then 1 else 0)
  have hlabel : ∀ (x : X) (y : Y) (ω : Ω),
      ∑ a, (g x y a ω) ^ 2 ≤ (∑ b, F.f y b ω) ^ 2 := by
    intro x y ω
    have hnonneg : ∀ a : A, 0 ≤ g x y a ω := by
      intro a
      dsimp [g]
      exact Finset.sum_nonneg (fun b _hb =>
        mul_nonneg (F.nonneg y b ω) (by split_ifs <;> norm_num))
    have hsum : ∑ a, g x y a ω = ∑ b, F.f y b ω := by
      dsimp [g]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _hb
      rw [Finset.sum_eq_single (G.proj x y b)]
      · simp
      · intro a _ha hne
        have hne' : G.proj x y b ≠ a := Ne.symm hne
        simp [hne']
      · simp
    calc
      ∑ a, (g x y a ω) ^ 2 ≤ (∑ a, g x y a ω) ^ 2 := by
        simpa [pow_two] using
          (Finset.sum_sq_le_sq_sum_of_nonneg
            (s := (Finset.univ : Finset A)) (f := fun a => g x y a ω)
            (fun a _ha => hnonneg a))
      _ = (∑ b, F.f y b ω) ^ 2 := by rw [hsum]
  have hpoint : ∀ (x : X) (ω : Ω),
      ∑ a, (vectorCollisionMass G F x a ω) ^ 2 ≤
        ∑ y, ((G.q.condFst x).p y : ℝ) *
          (∑ b, F.f y b ω) ^ 2 := by
    intro x ω
    calc
      ∑ a, (vectorCollisionMass G F x a ω) ^ 2 =
          ∑ a, (∑ y, ((G.q.condFst x).p y : ℝ) * g x y a ω) ^ 2 := by
            simp [vectorCollisionMass, g]
      _ ≤ ∑ a, ∑ y, ((G.q.condFst x).p y : ℝ) *
          (g x y a ω) ^ 2 := by
            apply Finset.sum_le_sum
            intro a _ha
            exact DinurSteurer.weighted_average_sq_le_weighted_square
              (G.q.condFst x) (fun y => g x y a ω)
      _ = ∑ y, ((G.q.condFst x).p y : ℝ) * ∑ a, (g x y a ω) ^ 2 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y _hy
            rw [Finset.mul_sum]
      _ ≤ ∑ y, ((G.q.condFst x).p y : ℝ) *
          (∑ b, F.f y b ω) ^ 2 := by
            apply Finset.sum_le_sum
            intro y _hy
            exact mul_le_mul_of_nonneg_left (hlabel x y ω) (NNReal.coe_nonneg _)
  have hpoint' : ∀ (x : X),
      ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2 ≤
        ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ y, ((G.q.condFst x).p y : ℝ) *
            (∑ b, F.f y b ω) ^ 2) := by
    intro x
    calc
      ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2 =
          ∑ ω, (F.ρ.p ω : ℝ) *
            ∑ a, (vectorCollisionMass G F x a ω) ^ 2 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro ω _hω
              rw [Finset.mul_sum]
      _ ≤ ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ y, ((G.q.condFst x).p y : ℝ) *
            (∑ b, F.f y b ω) ^ 2) := by
              apply Finset.sum_le_sum
              intro ω _hω
              exact mul_le_mul_of_nonneg_left (hpoint x ω) (NNReal.coe_nonneg _)
  have hswap : ∀ x : X,
      ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ y, ((G.q.condFst x).p y : ℝ) *
            (∑ b, F.f y b ω) ^ 2) =
        ∑ y, ((G.q.condFst x).p y : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
    intro x
    calc
      ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ y, ((G.q.condFst x).p y : ℝ) *
            (∑ b, F.f y b ω) ^ 2) =
        ∑ ω, ∑ y, (F.ρ.p ω : ℝ) *
          (((G.q.condFst x).p y : ℝ) * (∑ b, F.f y b ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro ω _hω
            rw [Finset.mul_sum]
      _ = ∑ y, ∑ ω, (F.ρ.p ω : ℝ) *
          (((G.q.condFst x).p y : ℝ) * (∑ b, F.f y b ω) ^ 2) := by
            rw [Finset.sum_comm]
      _ = ∑ y, ((G.q.condFst x).p y : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
            apply Finset.sum_congr rfl
            intro y _hy
            calc
              ∑ ω, (F.ρ.p ω : ℝ) *
                  (((G.q.condFst x).p y : ℝ) * (∑ b, F.f y b ω) ^ 2) =
                ∑ ω, ((G.q.condFst x).p y : ℝ) *
                  ((F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) := by
                    apply Finset.sum_congr rfl
                    intro ω _hω
                    ring
              _ = ((G.q.condFst x).p y : ℝ) *
                  ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
                    rw [Finset.mul_sum]
  unfold vectorCollisionSquareFor
  calc
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (vectorCollisionMass G F x a ω) ^ 2 ≤
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        (∑ ω, (F.ρ.p ω : ℝ) *
          (∑ y, ((G.q.condFst x).p y : ℝ) *
            (∑ b, F.f y b ω) ^ 2)) := by
          apply Finset.sum_le_sum
          intro x _hx
          exact mul_le_mul_of_nonneg_left (hpoint' x)
            (NNReal.coe_nonneg _)
    _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y, ((G.q.condFst x).p y : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [hswap]
    _ = ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
          exact dinurSteurer_condFst_weighted_eq_rightMarginal G
            (fun y => ∑ ω, (F.ρ.p ω : ℝ) *
              (∑ b, F.f y b ω) ^ 2)
    _ = dinurSteurer_vectorNormSq G F := by
          rfl

/-- For a vector assignment supported on the labels `σ`, the squared norm is the edge average of
the arithmetic mean of the two endpoint square masses, the quantity on the right of
Corollary 4.6. -/
theorem dinurSteurer_vectorNormSq_supported
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq A] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y) :
    dinurSteurer_vectorNormSq G F =
      ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ z, (F.ρ.p z : ℝ) *
              ((F.f y₁ (σ z y₁) z ^ 2 +
                F.f y₂ (σ z y₂) z ^ 2) / 2) := by
  classical
  let avg : Ω → X → Y → Y → ℝ := fun z x y₁ y₂ =>
    (F.f y₁ (σ z y₁) z ^ 2 + F.f y₂ (σ z y₂) z ^ 2) / 2
  have hsum : ∀ (z : Ω) (y : Y),
      (∑ b, F.f y b z) = F.f y (σ z y) z := by
    intro z y
    apply Finset.sum_eq_single_of_mem (σ z y) (by simp)
    intro b _hb hne
    have hz : F.f y b z = 0 := by
      by_contra hnonzero
      exact hne (hsupp z y b hnonzero)
    exact hz
  have hmain :
      dinurSteurer_vectorNormSq G F =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ z, (F.ρ.p z : ℝ) * avg z x y₁ y₂ := by
    calc
      dinurSteurer_vectorNormSq G F =
          ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
            ∑ z, (F.ρ.p z : ℝ) * (F.f y (σ z y) z) ^ 2 := by
        unfold dinurSteurer_vectorNormSq
        apply Finset.sum_congr rfl
        intro y _hy
        congr 1
        apply Finset.sum_congr rfl
        intro z _hz
        rw [hsum]
      _ = ∑ z, (F.ρ.p z : ℝ) *
            ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
              (F.f y (σ z y) z) ^ 2 := by
        symm
        exact dinurSteurer_sum_weighted_reindex
          (w := fun z : Ω => (F.ρ.p z : ℝ))
          (q := fun y : Y => ((G.q.map Prod.snd).p y : ℝ))
          (r := fun z y => (F.f y (σ z y) z) ^ 2)
      _ = ∑ z, (F.ρ.p z : ℝ) *
            dinurSteurer_fractionalNormSq G
              (fun y b => F.f y b z) := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [dinurSteurer_fractionalNormSq_supported G
          (fun y b => F.f y b z) (σ z) (hsupp z)]
      _ = ∑ z, (F.ρ.p z : ℝ) *
            (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
              ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
                ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * avg z x y₁ y₂) := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [← dinurSteurer_selectedArithmeticMean_eq_fractionalNormSq
          G (fun y b => F.f y b z) (σ z) (hsupp z)]
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ z, (F.ρ.p z : ℝ) *
              (∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
                ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * avg z x y₁ y₂) := by
        exact dinurSteurer_sum_weighted_reindex
          (w := fun z : Ω => (F.ρ.p z : ℝ))
          (q := fun x : X => ((G.q.map Prod.fst).p x : ℝ))
          (r := fun z x =>
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * avg z x y₁ y₂)
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ z, (F.ρ.p z : ℝ) *
                ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * avg z x y₁ y₂ := by
        apply Finset.sum_congr rfl
        intro x _hx
        refine congrArg (fun t : ℝ => ((G.q.map Prod.fst).p x : ℝ) * t) ?_
        exact dinurSteurer_sum_weighted_reindex
          (w := fun z : Ω => (F.ρ.p z : ℝ))
          (q := fun y₁ : Y => ((G.q.condFst x).p y₁ : ℝ))
          (r := fun z y₁ =>
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * avg z x y₁ y₂)
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ z, (F.ρ.p z : ℝ) * avg z x y₁ y₂ := by
        apply Finset.sum_congr rfl
        intro x _hx
        refine congrArg (fun t : ℝ => ((G.q.map Prod.fst).p x : ℝ) * t) ?_
        apply Finset.sum_congr rfl
        intro y₁ _hy₁
        refine congrArg (fun t : ℝ => ((G.q.condFst x).p y₁ : ℝ) * t) ?_
        exact dinurSteurer_sum_weighted_reindex
          (w := fun z : Ω => (F.ρ.p z : ℝ))
          (q := fun y₂ : Y => ((G.q.condFst x).p y₂ : ℝ))
          (r := fun z y₂ => avg z x y₁ y₂)
  simpa [avg] using hmain

/-- Corollary 4.6 applied before thresholding: if the vector collision square is `ρ` times the
squared norm, the edge mass (agreement indicator times the `min` of the endpoint square masses) is
at least `(1 - √(1 - ρ²))` times the squared norm. -/
theorem dinurSteurer_vectorMinCollisionAggregate_ge
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq A] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : vectorCollisionSquareFor G F =
      ρ * dinurSteurer_vectorNormSq G F) :
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z, (F.ρ.p z : ℝ) *
            (if G.proj x y₁ (σ z y₁) = G.proj x y₂ (σ z y₂)
              then (1 : ℝ) else 0) *
            min ((F.f y₁ (σ z y₁) z) ^ 2)
              ((F.f y₂ (σ z y₂) z) ^ 2)) ≥
      (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F := by
  classical
  let w : X × Y × Y × Ω → ℝ := fun ω =>
    ((G.q.map Prod.fst).p ω.1 : ℝ) *
      ((G.q.condFst ω.1).p ω.2.1 : ℝ) *
        ((G.q.condFst ω.1).p ω.2.2.1 : ℝ) *
          (F.ρ.p ω.2.2.2 : ℝ)
  let A : X × Y × Y × Ω → ℝ := fun ω =>
    (F.f ω.2.1 (σ ω.2.2.2 ω.2.1) ω.2.2.2) ^ 2
  let B : X × Y × Y × Ω → ℝ := fun ω =>
    (F.f ω.2.2.1 (σ ω.2.2.2 ω.2.2.1) ω.2.2.2) ^ 2
  let z : X × Y × Y × Ω → ℝ := fun ω =>
    if G.proj ω.1 ω.2.1 (σ ω.2.2.2 ω.2.1) =
        G.proj ω.1 ω.2.2.1 (σ ω.2.2.2 ω.2.2.1) then 1 else 0
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    dsimp [w]
    positivity
  have hA : ∀ ω, 0 ≤ A ω := by
    intro ω
    dsimp [A]
    exact sq_nonneg _
  have hB : ∀ ω, 0 ≤ B ω := by
    intro ω
    dsimp [B]
    exact sq_nonneg _
  have hz01 : ∀ ω, z ω = 0 ∨ z ω = 1 := by
    intro ω
    by_cases h : G.proj ω.1 ω.2.1 (σ ω.2.2.2 ω.2.1) =
        G.proj ω.1 ω.2.2.1 (σ ω.2.2.2 ω.2.2.1) <;>
      simp [z, h]
  have hleft :
      (∑ ω, w ω * z ω * Real.sqrt (A ω * B ω)) =
        vectorCollisionSquareFor G F := by
    have hsq : ∀ (z₀ : Ω) (y₁ y₂ : Y),
        Real.sqrt ((F.f y₁ (σ z₀ y₁) z₀) ^ 2 *
          (F.f y₂ (σ z₀ y₂) z₀) ^ 2) =
          F.f y₁ (σ z₀ y₁) z₀ * F.f y₂ (σ z₀ y₂) z₀ := by
      intro z₀ y₁ y₂
      rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (F.nonneg _ _ _), Real.sqrt_sq (F.nonneg _ _ _)]
    have hprod :
        (∑ ω, w ω * z ω * Real.sqrt (A ω * B ω)) =
          ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
            ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
              ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
                ∑ z₀, (F.ρ.p z₀ : ℝ) *
                  (F.f y₁ (σ z₀ y₁) z₀ * F.f y₂ (σ z₀ y₂) z₀ *
                    (if G.proj x y₁ (σ z₀ y₁) =
                        G.proj x y₂ (σ z₀ y₂) then (1 : ℝ) else 0)) := by
      dsimp [w, z, A, B]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [hsq]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _hx
      apply Finset.sum_congr rfl
      intro y₁ _hy₁
      apply Finset.sum_congr rfl
      intro y₂ _hy₂
      apply Finset.sum_congr rfl
      intro z₀ _hz₀
      ring
    rw [hprod, dinurSteurer_vectorCollisionSquareFor_supported G F σ hsupp]
  have hright :
      (∑ ω, w ω * ((A ω + B ω) / 2)) =
        dinurSteurer_vectorNormSq G F := by
    have hnorm := dinurSteurer_vectorNormSq_supported G F σ hsupp
    dsimp [w, A, B]
    simp_rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z, (F.ρ.p z : ℝ) *
            ((F.f y₁ (σ z y₁) z ^ 2 +
              F.f y₂ (σ z y₂) z ^ 2) / 2) := by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _hx
            apply Finset.sum_congr rfl
            intro y₁ _hy₁
            apply Finset.sum_congr rfl
            intro y₂ _hy₂
            apply Finset.sum_congr rfl
            intro z _hz
            ring
      _ = dinurSteurer_vectorNormSq G F := hnorm.symm
  have hcor_geom :
      (∑ ω, w ω * z ω * Real.sqrt (A ω * B ω)) =
        ρ * (∑ ω, w ω * ((A ω + B ω) / 2)) := by
    calc
      _ = vectorCollisionSquareFor G F := hleft
      _ = ρ * dinurSteurer_vectorNormSq G F := hgeom
      _ = ρ * (∑ ω, w ω * ((A ω + B ω) / 2)) := by rw [hright]
  have hcor := dinurSteurer_corollary_4_6 w A B z hw hA hB hz01 hρ0 hcor_geom
  have hmin :
      (∑ ω, w ω * z ω * min (A ω) (B ω)) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ z₀, (F.ρ.p z₀ : ℝ) *
                ((if G.proj x y₁ (σ z₀ y₁) =
                    G.proj x y₂ (σ z₀ y₂) then (1 : ℝ) else 0) *
                  min ((F.f y₁ (σ z₀ y₁) z₀) ^ 2)
                    ((F.f y₂ (σ z₀ y₂) z₀) ^ 2)) := by
    dsimp [w, z, A, B]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _hx
    apply Finset.sum_congr rfl
    intro y₁ _hy₁
    apply Finset.sum_congr rfl
    intro y₂ _hy₂
    apply Finset.sum_congr rfl
    intro z₀ _hz₀
    ring
  calc
    (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F =
        (1 - Real.sqrt (1 - ρ ^ 2)) *
          (∑ ω, w ω * ((A ω + B ω) / 2)) := by rw [hright]
    _ ≤ ∑ ω, w ω * z ω * min (A ω) (B ω) := hcor
    _ = _ := by simpa [mul_assoc] using hmin

/-- Equalization keeps the bound of `dinurSteurer_vectorMinCollisionAggregate_ge` up to the
factor `1 / C`. -/
theorem dinurSteurer_equalized_vectorMinCollisionAggregate_ge
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq A] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : vectorCollisionSquareFor G F =
      ρ * dinurSteurer_vectorNormSq G F)
    (σ₀ : Y → B) (c : Y → ℝ) (hc : ∀ y, c y ≤ 1) :
    let F' := dinurSteurer_equalizedVectorAssignment F σ₀ c hc
    let σ' := dinurSteurer_equalizedSelector σ σ₀
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) *
            ((if G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
              then (1 : ℝ) else 0) *
              min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                ((F'.f y₂ (σ' z y₂) z) ^ 2))) ≥
      (1 / dinurSteurer_equalizedScale c) *
        ((1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F) := by
  classical
  dsimp
  let F' : VectorAssignment Y B (Sum Ω Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum Ω Y → Y → B :=
    dinurSteurer_equalizedSelector σ σ₀
  let C : ℝ := dinurSteurer_equalizedScale c
  let K : X → Y → Y → Ω → ℝ := fun x y₁ y₂ ω =>
    (if G.proj x y₁ (σ ω y₁) = G.proj x y₂ (σ ω y₂)
      then (1 : ℝ) else 0) *
      min ((F.f y₁ (σ ω y₁) ω) ^ 2)
        ((F.f y₂ (σ ω y₂) ω) ^ 2)
  let K' : X → Y → Y → Sum Ω Y → ℝ := fun x y₁ y₂ z =>
    (if G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
      then (1 : ℝ) else 0) *
      min ((F'.f y₁ (σ' z y₁) z) ^ 2)
        ((F'.f y₂ (σ' z y₂) z) ^ 2)
  have hC : 0 < C := dinurSteurer_equalizedScale_pos c hc
  change
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) * K' x y₁ y₂ z) ≥
      (1 / C) *
        ((1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F)
  have hsplit_point : ∀ x y₁ y₂,
      (∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) * K' x y₁ y₂ z) =
        (∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) * K' x y₁ y₂ (Sum.inl ω)) +
          ∑ y' : Y, (F'.ρ.p (Sum.inr y') : ℝ) * K' x y₁ y₂ (Sum.inr y') := by
    intro x y₁ y₂
    exact dinurSteurer_sum_sum (fun z => (F'.ρ.p z : ℝ) * K' x y₁ y₂ z)
  have hsplit :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) * K' x y₁ y₂ z) =
        (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) *
                K' x y₁ y₂ (Sum.inl ω)) +
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ y' : Y, (F'.ρ.p (Sum.inr y') : ℝ) *
                K' x y₁ y₂ (Sum.inr y') := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _hx
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y₁ _hy₁
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y₂ _hy₂
    rw [← mul_add]
    congr 1
    exact hsplit_point x y₁ y₂
  have hinl_point : ∀ x y₁ y₂ ω,
      (F'.ρ.p (Sum.inl ω) : ℝ) * K' x y₁ y₂ (Sum.inl ω) =
        ((F.ρ.p ω : ℝ) / C) * K x y₁ y₂ ω := by
    intro x y₁ y₂ ω
    change
      ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inl ω) : ℝ) *
          K' x y₁ y₂ (Sum.inl ω) =
        ((F.ρ.p ω : ℝ) / C) * K x y₁ y₂ ω
    rw [dinurSteurer_equalizedSliceDist_inl_apply]
    simp [F', σ', K', K, dinurSteurer_equalizedVectorAssignment,
      dinurSteurer_equalizedAssignment, dinurSteurer_equalizedSelector, C]
    by_cases hproj :
        G.proj x y₁ (σ ω y₁) = G.proj x y₂ (σ ω y₂) <;>
      simp [hproj]
  have hinl :
      (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) *
              K' x y₁ y₂ (Sum.inl ω)) =
      (1 / C) *
        (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ ω : Ω, (F.ρ.p ω : ℝ) * K x y₁ y₂ ω) := by
    calc
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ ω : Ω, ((F.ρ.p ω : ℝ) / C) * K x y₁ y₂ ω := by
        apply Finset.sum_congr rfl
        intro x _hx
        congr 1
        apply Finset.sum_congr rfl
        intro y₁ _hy₁
        congr 1
        apply Finset.sum_congr rfl
        intro y₂ _hy₂
        congr 1
        apply Finset.sum_congr rfl
        intro ω _hω
        exact hinl_point x y₁ y₂ ω
      _ = _ := by
        simp [div_eq_mul_inv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _hx
        apply Finset.sum_congr rfl
        intro y₁ _hy₁
        apply Finset.sum_congr rfl
        intro y₂ _hy₂
        apply Finset.sum_congr rfl
        intro ω _hω
        ring
  have hK'nonneg : ∀ x y₁ y₂ z,
      0 ≤ (F'.ρ.p z : ℝ) * K' x y₁ y₂ z := by
    intro x y₁ y₂ z
    apply mul_nonneg
    · exact NNReal.coe_nonneg _
    · dsimp [K']
      by_cases hproj :
          G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
      · rw [ite_eq_left hproj, one_mul]
        exact le_min
          (sq_nonneg (F'.f y₁ (σ' z y₁) z))
          (sq_nonneg (F'.f y₂ (σ' z y₂) z))
      · simp [hproj]
  have hinr :
      0 ≤ ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
        ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
          ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
            ∑ y' : Y, (F'.ρ.p (Sum.inr y') : ℝ) *
              K' x y₁ y₂ (Sum.inr y') := by
    apply Finset.sum_nonneg
    intro x _hx
    apply mul_nonneg
    · exact NNReal.coe_nonneg _
    · apply Finset.sum_nonneg
      intro y₁ _hy₁
      apply mul_nonneg
      · exact NNReal.coe_nonneg _
      · apply Finset.sum_nonneg
        intro y₂ _hy₂
        apply mul_nonneg
        · exact NNReal.coe_nonneg _
        · apply Finset.sum_nonneg
          intro y' _hy'
          exact hK'nonneg x y₁ y₂ (Sum.inr y')
  have hmin :=
    dinurSteurer_vectorMinCollisionAggregate_ge G F σ hsupp hρ0 hgeom
  have hminK :
      (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F ≤
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ ω : Ω, (F.ρ.p ω : ℝ) * K x y₁ y₂ ω := by
    simpa [K, mul_assoc] using hmin
  have hC0 : 0 ≤ 1 / C := by positivity
  calc
    (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
          ∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) * K' x y₁ y₂ z) ≥
        (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) *
                K' x y₁ y₂ (Sum.inl ω)) := by
          rw [hsplit]
          exact le_add_of_nonneg_right hinr
    _ = (1 / C) *
        (∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) *
              ∑ ω : Ω, (F.ρ.p ω : ℝ) * K x y₁ y₂ ω) := hinl
    _ ≥ (1 / C) *
        ((1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F) := by
          exact mul_le_mul_of_nonneg_left hminK hC0

/-- For an arbitrary vector assignment, the equalized assignment supports one histogram seed for
which the first-hit bound holds on every edge. -/
theorem dinurSteurer_vector_equalized_global_firstUnion_prob_ge
    {X Y A B Ω : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty Ω]
    (G : ProjectionGame X Y A B) [DecidableEq A]
    [instFDist : DecidableEq (FDist (Sum Ω Y))]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y = ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2)
    (N : ℕ) :
    let F' := dinurSteurer_equalizedVectorAssignment F σ₀ c hc
    let σ' := dinurSteurer_equalizedSelector σ σ₀
    let C := dinurSteurer_equalizedScale c
    let lam : ℝ := 1 / C
    let hlam : 0 < lam := by
      dsimp [lam, C]
      exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
    let hcoverage : ∀ y : Y,
        ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
      intro y
      simpa [F', σ', lam, C] using
        (dinurSteurer_equalizedVectorAssignment_selected_coverage
          F σ σ₀ c hc hcdef y)
    let D : Y → FDist (Sum Ω Y) := fun y =>
      dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
    let Ds : Finset (FDist (Sum Ω Y)) := Finset.univ.image D
    let Cuts : Finset ℝ := familyCuts Ds
    let ν : FDist (HistAtom (Sum Ω Y) Cuts) :=
      histTrial (Sum Ω Y) Cuts
        (zero_mem_familyCuts Ds) (one_mem_familyCuts Ds)
        (fun t ht => familyCuts_mem_Icc Ds t ht)
    let ρseed : FDist (HistSeed N (Sum Ω Y) Cuts Ds) := by
      classical
      exact histSeedDist Ds ν
    let Dsub : Y → {D : FDist (Sum Ω Y) // D ∈ Ds} := by
      classical
      exact fun y =>
        ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
    let Qxy : X → Y → Y → Sum Ω Y → Prop := fun x y₁ y₂ z =>
      G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
    let Hxy : X → Y → Y → HistAtom (Sum Ω Y) Cuts → Prop := fun x y₁ y₂ a =>
      Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
    let E : X × (Y × (Y × HistSeed N (Sum Ω Y) Cuts Ds)) → Prop := fun e =>
      dinurSteurer_firstUnionEvent
        (Dsub e.2.1).val (Dsub e.2.2.1).val
        (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
    letI : DecidablePred E := by
      classical
      exact Classical.decPred _
    let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
      1 - (∑ z, (F'.ρ.p z : ℝ) *
        ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
          min ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
    ∀ x y₁ y₂,
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) ≥
        ((1 - γxy x y₁ y₂) / (1 + γxy x y₁ y₂)) *
          (1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N) := by
  classical
  dsimp
  let F' : VectorAssignment Y B (Sum Ω Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum Ω Y → Y → B :=
    dinurSteurer_equalizedSelector σ σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    simpa [F', σ', lam, C] using
      (dinurSteurer_equalizedVectorAssignment_selected_coverage
        F σ σ₀ c hc hcdef y)
  let : DecidableEq (FDist (Sum Ω Y)) := instFDist
  let D : Y → FDist (Sum Ω Y) := fun y =>
    dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
  let Ds : Finset (FDist (Sum Ω Y)) := Finset.univ.image D
  let Dsub : Y → {D : FDist (Sum Ω Y) // D ∈ Ds} := fun y =>
    ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  let Cuts : Finset ℝ := familyCuts Ds
  have h0cut : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1cut : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let ν : FDist (HistAtom (Sum Ω Y) Cuts) :=
    histTrial (Sum Ω Y) Cuts h0cut h1cut hCuts01
  let ρseed : FDist (HistSeed N (Sum Ω Y) Cuts Ds) :=
    histSeedDist Ds ν
  let Qxy : X → Y → Y → Sum Ω Y → Prop := fun x y₁ y₂ z =>
    G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
  let Hxy : X → Y → Y → HistAtom (Sum Ω Y) Cuts → Prop := fun x y₁ y₂ a =>
    Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
  let E : X × (Y × (Y × HistSeed N (Sum Ω Y) Cuts Ds)) → Prop := fun e =>
    dinurSteurer_firstUnionEvent
      (Dsub e.2.1).val (Dsub e.2.2.1).val
      (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
  let : DecidablePred E := Classical.decPred _
  let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
    1 - (∑ z, (F'.ρ.p z : ℝ) *
      ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))) / lam
  intro x y₁ y₂
  let D₁ := (Dsub y₁).val
  let D₂ := (Dsub y₂).val
  let Q := Qxy x y₁ y₂
  let H := Hxy x y₁ y₂
  let U : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
    histUnionHit D₁ D₂ a
  let M : ℝ :=
    ∑ z, (F'.ρ.p z : ℝ) *
      ((if Q z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))
  let γ : ℝ := 1 - M / lam
  let : DecidablePred Q := Classical.decPred _
  let : DecidablePred H := Classical.decPred _
  let : DecidablePred U := Classical.decPred _
  have hcuts₁ : ∀ z : Sum Ω Y,
      ((dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₁).p z : ℝ) ∈ Cuts := by
    intro z
    change ((Dsub y₁).val.p z : ℝ) ∈ Cuts
    exact pointMass_mem_familyCuts (Ds := Ds) (D := Dsub y₁)
      (Dsub y₁).property z
  have hcuts₂ : ∀ z : Sum Ω Y,
      ((dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y₂).p z : ℝ) ∈ Cuts := by
    intro z
    change ((Dsub y₂).val.p z : ℝ) ∈ Cuts
    exact pointMass_mem_familyCuts (Ds := Ds) (D := Dsub y₂)
      (Dsub y₂).property z
  have hmain :=
    dinurSteurer_thresholdSlice_firstUnion_prob_ge_of_coverage
      F' σ' hlam hcoverage y₁ y₂ hcuts₁ hcuts₂ h0cut h1cut hCuts01 Q N
  have hM0 : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro z _hz
    by_cases hQ : Q z
    · have hmin : 0 ≤ min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2) :=
        le_min (sq_nonneg _) (sq_nonneg _)
      simpa [hQ] using
        (mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) hmin)
    · simp [hQ]
  have hMle : M ≤ lam := by
    have hpoint : ∀ z : Sum Ω Y,
        (F'.ρ.p z : ℝ) *
            ((if Q z then (1 : ℝ) else 0) *
              min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                ((F'.f y₂ (σ' z y₂) z) ^ 2)) ≤
          (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
      intro z
      by_cases hQ : Q z
      · have hmin := min_le_left
            ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F'.ρ.p z)))
      · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
            (F'.f y₁ (σ' z y₁) z) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M ≤ ∑ z, (F'.ρ.p z : ℝ) *
          (F'.f y₁ (σ' z y₁) z) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun z _hz => by simpa [Q] using hpoint z)
      _ = lam := hcoverage y₁
  have hγ0 : 0 ≤ γ := by
    dsimp [γ]
    have hdiv : M / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle
    linarith
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]
    have hdiv : 0 ≤ M / lam := div_nonneg hM0 hlam.le
    linarith
  have hmain' :
      (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) ≥
        ((1 - γ) / (1 + γ)) * (1 - (1 - ν.prob U) ^ N) := by
    simpa [ν, D, D₁, D₂, Q, H, U, M, γ] using hmain
  have hcuts₁' : ∀ z : Sum Ω Y, (D₁.p z : ℝ) ∈ Cuts := by
    exact fun z => pointMass_mem_familyCuts (Ds := Ds) (D := Dsub y₁)
      (Dsub y₁).property z
  have hunion : 1 / (Fintype.card (Sum Ω Y) : ℝ) ≤ ν.prob U := by
    dsimp [ν, U]
    exact histTrial_union_prob_ge D₁ D₂ hcuts₁' h0cut h1cut hCuts01
  have hU0 : 0 ≤ ν.prob U := ν.prob_nonneg U
  have hU1 : ν.prob U ≤ 1 := ν.prob_le_one U
  have hpow :
      (1 - ν.prob U) ^ N ≤
        (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N := by
    apply pow_le_pow_left₀
    · linarith
    · linarith [hunion]
  have hsuccess :
      1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N ≤
        1 - (1 - ν.prob U) ^ N := by
    linarith
  have hratio0 : 0 ≤ (1 - γ) / (1 + γ) := by
    apply div_nonneg
    · linarith
    · linarith
  have hseed :
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) =
        (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) := by
    have heq :=
      histSeedDist_prob_trials_event (N := N) Ds ν
        (fun trials => dinurSteurer_firstUnionEvent D₁ D₂ H trials)
    calc
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) =
          ρseed.prob (fun r => dinurSteurer_firstUnionEvent D₁ D₂ H r.1) := by
            apply FDist.prob_congr
            intro r
            simp [E, Dsub, D₁, D₂, H, Hxy, Qxy]
      _ = (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) := by
            simpa [ρseed] using heq
  calc
    ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) =
        (FDist.iid ν N).prob (dinurSteurer_firstUnionEvent D₁ D₂ H) := hseed
    _ ≥ ((1 - γ) / (1 + γ)) * (1 - (1 - ν.prob U) ^ N) := hmain'
    _ ≥ ((1 - γ) / (1 + γ)) *
        (1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N) :=
      mul_le_mul_of_nonneg_left hsuccess hratio0
    _ = ((1 - γxy x y₁ y₂) / (1 + γxy x y₁ y₂)) *
        (1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N) := by
          rfl

/-- The equalized vector edge mass inserted into the correlated-sampling ratio, at `N` trials. -/
theorem dinurSteurer_vector_equalized_correlatedSampling_endpoint_ge
    {X Y A B Ω : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty Ω]
    (G : ProjectionGame X Y A B) [DecidableEq A] [DecidableEq Y]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : vectorCollisionSquareFor G F =
      ρ * dinurSteurer_vectorNormSq G F)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y =
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2)
    (N : ℕ) :
    let L : ℝ :=
      (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F
    let s : ℝ :=
      1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N
    DinurSteurer.collisionValueSq G ≥ L / (2 - L) * s := by
  classical
  dsimp
  let F' : VectorAssignment Y B (Sum Ω Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum Ω Y → Y → B :=
    dinurSteurer_equalizedSelector σ σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    simpa [F', σ', lam, C] using
      (dinurSteurer_equalizedVectorAssignment_selected_coverage
        F σ σ₀ c hc hcdef y)
  let : DecidableEq (FDist (Sum Ω Y)) := Classical.decEq _
  let D : Y → FDist (Sum Ω Y) := fun y =>
    dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
  let Ds : Finset (FDist (Sum Ω Y)) := Finset.univ.image D
  let Dsub : Y → {D : FDist (Sum Ω Y) // D ∈ Ds} := fun y =>
    ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  let Cuts : Finset ℝ := familyCuts Ds
  have h0cut : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1cut : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let ν : FDist (HistAtom (Sum Ω Y) Cuts) :=
    histTrial (Sum Ω Y) Cuts h0cut h1cut hCuts01
  let ρseed : FDist (HistSeed N (Sum Ω Y) Cuts Ds) :=
    histSeedDist Ds ν
  let Qxy : X → Y → Y → Sum Ω Y → Prop := fun x y₁ y₂ z =>
    G.proj x y₁ (σ' z y₁) = G.proj x y₂ (σ' z y₂)
  let Hxy : X → Y → Y → HistAtom (Sum Ω Y) Cuts → Prop := fun x y₁ y₂ a =>
    Qxy x y₁ y₂ a.1 ∧ histHit (Dsub y₁).val a ∧ histHit (Dsub y₂).val a
  let E : X × (Y × (Y × HistSeed N (Sum Ω Y) Cuts Ds)) → Prop := fun e =>
    dinurSteurer_firstUnionEvent
      (Dsub e.2.1).val (Dsub e.2.2.1).val
      (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
  let : DecidablePred E := Classical.decPred _
  let M : X → Y → Y → ℝ := fun x y₁ y₂ =>
    ∑ z, (F'.ρ.p z : ℝ) *
      ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
        min ((F'.f y₁ (σ' z y₁) z) ^ 2)
          ((F'.f y₂ (σ' z y₂) z) ^ 2))
  let Mavg : ℝ :=
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * M x y₁ y₂
  let γxy : X → Y → Y → ℝ := fun x y₁ y₂ =>
    1 - M x y₁ y₂ / lam
  let Γ : ℝ :=
    ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
      ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
        ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γxy x y₁ y₂
  let L : ℝ :=
    (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F
  let s : ℝ :=
    1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N
  have hMle : ∀ x y₁ y₂, M x y₁ y₂ ≤ lam := by
    intro x y₁ y₂
    have hpoint : ∀ z : Sum Ω Y,
        (F'.ρ.p z : ℝ) *
            ((if Qxy x y₁ y₂ z then (1 : ℝ) else 0) *
              min ((F'.f y₁ (σ' z y₁) z) ^ 2)
                ((F'.f y₂ (σ' z y₂) z) ^ 2)) ≤
          (F'.ρ.p z : ℝ) * (F'.f y₁ (σ' z y₁) z) ^ 2 := by
      intro z
      by_cases hQ : Qxy x y₁ y₂ z
      · have hmin := min_le_left
            ((F'.f y₁ (σ' z y₁) z) ^ 2)
            ((F'.f y₂ (σ' z y₂) z) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F'.ρ.p z)))
      · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
            (F'.f y₁ (σ' z y₁) z) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M x y₁ y₂ ≤ ∑ z, (F'.ρ.p z : ℝ) *
          (F'.f y₁ (σ' z y₁) z) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun z _hz => hpoint z)
      _ = lam := hcoverage y₁
  have hγ0 : ∀ x y₁ y₂, 0 ≤ γxy x y₁ y₂ := by
    intro x y₁ y₂
    change 0 ≤ 1 - M x y₁ y₂ / lam
    have hdiv : M x y₁ y₂ / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle x y₁ y₂
    linarith
  let w : X × (Y × Y) → ℝ := fun i =>
    ((G.q.map Prod.fst).p i.1 : ℝ) *
      (G.q.condFst i.1).p i.2.1 *
        (G.q.condFst i.1).p i.2.2
  let mm : X × (Y × Y) → ℝ := fun i => M i.1 i.2.1 i.2.2
  let gg : X × (Y × Y) → ℝ := fun i => γxy i.1 i.2.1 i.2.2
  have hqx : ∑ x : X, ((G.q.map Prod.fst).p x : ℝ) = 1 := by
    exact_mod_cast (G.q.map Prod.fst).mass_one
  have hqy : ∀ x : X, ∑ y : Y, ((G.q.condFst x).p y : ℝ) = 1 := by
    intro x
    exact_mod_cast (G.q.condFst x).mass_one
  have hwsum : ∑ i : X × (Y × Y), w i = 1 := by
    simp_rw [Fintype.sum_prod_type]
    dsimp [w]
    calc
      (∑ x, ∑ y, ∑ y',
          ((G.q.map Prod.fst).p x : ℝ) *
            ((G.q.condFst x).p y : ℝ) *
              ((G.q.condFst x).p y' : ℝ)) =
          ∑ x, ∑ y,
            ((G.q.map Prod.fst).p x : ℝ) *
              ((G.q.condFst x).p y : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply Finset.sum_congr rfl
            intro y _hy
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = ∑ x, ((G.q.map Prod.fst).p x : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [← Finset.mul_sum, hqy x]
            ring
      _ = 1 := hqx
  have htransport :
      (∑ i : X × (Y × Y), w i * gg i) =
        ∑ x, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ y₁, ((G.q.condFst x).p y₁ : ℝ) *
            ∑ y₂, ((G.q.condFst x).p y₂ : ℝ) * γxy x y₁ y₂ := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, gg]
    ring_nf
  have htransportM :
      (∑ i : X × (Y × Y), w i * mm i) = Mavg := by
    dsimp [Mavg]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, mm]
    ring_nf
  have hdivM :
      (∑ i : X × (Y × Y), w i * (mm i / lam)) =
        (∑ i, w i * mm i) / lam := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hΓformula : Γ = 1 - Mavg / lam := by
    calc
      Γ = ∑ i : X × (Y × Y), w i * gg i := htransport.symm
      _ = ∑ i, w i * (1 - mm i / lam) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rfl
      _ = (∑ i, w i) - ∑ i, w i * (mm i / lam) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            simp
      _ = (∑ i, w i) - (∑ i, w i * mm i) / lam := by rw [hdivM]
      _ = 1 - (∑ i, w i * mm i) / lam := by rw [hwsum]
      _ = 1 - Mavg / lam := by rw [htransportM]
  have hΓ0 : 0 ≤ Γ := by
    dsimp [Γ]
    apply Finset.sum_nonneg
    intro x _hx
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro y₁ _hy₁
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        intro y₂ _hy₂
        exact mul_nonneg (NNReal.coe_nonneg _) (hγ0 x y₁ y₂)
  have hEdge : lam * L ≤ Mavg := by
    have hmass :=
      dinurSteurer_equalized_vectorMinCollisionAggregate_ge
        G F σ hsupp hρ0 hgeom σ₀ c hc
    simpa [F', σ', C, lam, M, Mavg, L] using hmass
  have hΓle : Γ ≤ 1 - L := by
    have hEL : L ≤ Mavg / lam := by
      apply (le_div_iff₀ hlam).2
      nlinarith [hEdge]
    rw [hΓformula]
    linarith
  have hratio : L / (2 - L) ≤ (1 - Γ) / (1 + Γ) := by
    have hL1 : L ≤ 1 := by linarith [hΓ0, hΓle]
    have hdenL : 0 < 2 - L := by linarith
    have hdenΓ : 0 < 1 + Γ := by linarith
    apply (div_le_div_iff₀ hdenL hdenΓ).2
    nlinarith [hΓle]
  have hs : 0 ≤ s := by
    dsimp [s]
    have hcard : 0 < (Fintype.card (Sum Ω Y) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcard1_nat : 1 ≤ Fintype.card (Sum Ω Y) := by
      exact Nat.succ_le_iff.mpr Fintype.card_pos
    have hcard1 : (1 : ℝ) ≤ (Fintype.card (Sum Ω Y) : ℝ) := by
      exact_mod_cast hcard1_nat
    have hinv : (1 / (Fintype.card (Sum Ω Y) : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ hcard).2
      nlinarith
    have hbase0 : 0 ≤ (1 : ℝ) - 1 / (Fintype.card (Sum Ω Y) : ℝ) :=
      sub_nonneg.mpr hinv
    have hbase1 : (1 : ℝ) - 1 / (Fintype.card (Sum Ω Y) : ℝ) ≤ 1 := by
      have hinv0 : 0 ≤ (1 / (Fintype.card (Sum Ω Y) : ℝ)) := by positivity
      linarith
    have hpow :
        (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N ≤ (1 : ℝ) ^ N := by
      apply pow_le_pow_left₀
      · exact hbase0
      · exact hbase1
    simpa using (sub_nonneg.mpr hpow)
  let b : HistSeed N (Sum Ω Y) Cuts Ds → Y → B := fun r y =>
    σ' (histSeedSample (Dsub y) r) y
  have hE : ∀ r x y₁ y₂, E (x, (y₁, (y₂, r))) →
      G.proj x y₁ (b r y₁) = G.proj x y₂ (b r y₂) := by
    intro r x y₁ y₂ hfirst
    dsimp [b]
    apply dinurSteurer_firstUnionEvent_implies_selector_projection_agreement
      G x y₁ y₂ σ' (Dsub y₁) (Dsub y₂) (Hxy x y₁ y₂) r
    · intro a ha
      exact ⟨ha.2.1, ha.2.2⟩
    · intro a ha
      exact ha.1
    · simpa [E] using hfirst
  have hprob : ∀ x y₁ y₂,
      ρseed.prob (fun r => E (x, (y₁, (y₂, r)))) ≥
        ((1 - γxy x y₁ y₂) / (1 + γxy x y₁ y₂)) * s := by
    intro x y₁ y₂
    have hp :=
      dinurSteurer_vector_equalized_global_firstUnion_prob_ge
        G F σ σ₀ c hc hcdef N x y₁ y₂
    convert hp using 1; simp [F', σ', C, lam, D, Ds, Dsub, Cuts, ν, ρseed,
      Qxy, Hxy, E]
    congr 1
  have hvalue : DinurSteurer.collisionValueSq G ≥ (1 - Γ) / (1 + Γ) * s := by
    exact dinurSteurer_global_firstUnion_collisionValueSq_ge_of_edge_bounds
      G ρseed b E hE s hs γxy hγ0 hprob
  calc
    DinurSteurer.collisionValueSq G ≥ (1 - Γ) / (1 + Γ) * s := hvalue
    _ ≥ L / (2 - L) * s := mul_le_mul_of_nonneg_right hratio hs

/-- Lemma 4.4 (correlated sampling) for a vector assignment: letting the number of trials tend
to infinity, `‖G‖² ≥ ψ N / (2 - ψ N)` with `ψ = 1 - √(1 - ρ²)` and `N` the squared norm. -/
theorem dinurSteurer_vector_equalized_correlatedSampling_collisionValueSq_ge
    {X Y A B Ω : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty Ω]
    (G : ProjectionGame X Y A B) [DecidableEq A] [DecidableEq Y]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : vectorCollisionSquareFor G F =
      ρ * dinurSteurer_vectorNormSq G F)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y =
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) :
    DinurSteurer.collisionValueSq G ≥
      ((1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F) /
        (2 - (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F) := by
  classical
  let q : ℝ := 1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)
  let K : ℝ :=
    ((1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F) /
      (2 - (1 - Real.sqrt (1 - ρ ^ 2)) * dinurSteurer_vectorNormSq G F)
  have hcard0 : 0 < (Fintype.card (Sum Ω Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcard1 : (1 : ℝ) ≤ (Fintype.card (Sum Ω Y) : ℝ) := by
    have hcard1_nat : 1 ≤ Fintype.card (Sum Ω Y) :=
      Nat.succ_le_iff.mpr Fintype.card_pos
    exact_mod_cast hcard1_nat
  have hinv : 1 / (Fintype.card (Sum Ω Y) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hcard0).2
    nlinarith
  have hq0 : 0 ≤ q := by
    dsimp [q]
    linarith
  have hq1 : q < 1 := by
    dsimp [q]
    have hinvpos : 0 < 1 / (Fintype.card (Sum Ω Y) : ℝ) := by
      positivity
    linarith
  have hfinite : ∀ N : ℕ,
      K * (1 - q ^ N) ≤ DinurSteurer.collisionValueSq G := by
    intro N
    have hN :=
      dinurSteurer_vector_equalized_correlatedSampling_endpoint_ge
        G F σ hsupp hρ0 hgeom σ₀ c hc hcdef N
    simpa [K, q] using hN
  have hpow_tendsto :
      Filter.Tendsto (fun N : ℕ => q ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hfactor_tendsto :
      Filter.Tendsto (fun N : ℕ => K * (1 - q ^ N))
        Filter.atTop (nhds K) := by
    have hsub :
        Filter.Tendsto (fun N : ℕ => (1 : ℝ) - q ^ N)
          Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub hpow_tendsto)
    simpa using hsub.const_mul K
  exact le_of_tendsto' hfactor_tendsto hfinite

/-- The limiting ratio inverted: if `ψ N / (2 - ψ N) ≤ δ` with `ψ = 1 - √(1 - ρ²)` and
`ρ, N, δ ∈ [0, 1]`, then `ρ N ≤ φ(δ) = 2√δ / (1 + δ)`. -/
theorem dinurSteurer_collision_endpoint_le_phi {ρ N δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hN0 : 0 ≤ N) (hN1 : N ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hbound :
      (1 - Real.sqrt (1 - ρ ^ 2)) * N /
          (2 - (1 - Real.sqrt (1 - ρ ^ 2)) * N) ≤ δ) :
    ρ * N ≤ 2 * Real.sqrt δ / (1 + δ) := by
  let t : ℝ := ρ * N
  let a : ℝ := 1 - Real.sqrt (1 - ρ ^ 2)
  let atv : ℝ := 1 - Real.sqrt (1 - t ^ 2)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact mul_nonneg hρ0 hN0
  have ht1 : t ≤ 1 := by
    dsimp [t]
    calc
      ρ * N ≤ 1 * N := by gcongr
      _ ≤ 1 := by simpa using hN1
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have hs : Real.sqrt (1 - ρ ^ 2) ≤ 1 := by
      have hsq : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := by
        rw [Real.sq_sqrt]
        nlinarith
      nlinarith [Real.sqrt_nonneg (1 - ρ ^ 2)]
    linarith
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hs : 0 ≤ Real.sqrt (1 - ρ ^ 2) := Real.sqrt_nonneg _
    linarith
  have hat0 : 0 ≤ atv := by
    dsimp [atv]
    have hs : Real.sqrt (1 - t ^ 2) ≤ 1 := by
      have hsq : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 := by
        rw [Real.sq_sqrt]
        nlinarith
      nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
    linarith
  have hat1 : atv ≤ 1 := by
    dsimp [atv]
    have hs : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
    linarith
  have hat_scale : atv ≤ N * a := by
    dsimp [atv, t, a]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (dinurSteurer_phi_scale_le hN0 hN1 hρ0 hρ1)
  have hNa : N * a ≤ 1 := by
    calc
      N * a ≤ 1 * a := mul_le_mul_of_nonneg_right hN1 ha0
      _ ≤ 1 := by simpa using ha1
  have hdena : 0 < 2 - N * a := by linarith
  have hdenat : 0 < 2 - atv := by linarith
  have hfrac :
      atv / (2 - atv) ≤ (N * a) / (2 - N * a) := by
    apply (div_le_div_iff₀ hdenat hdena).2
    nlinarith [hat_scale]
  have hbound' : atv / (2 - atv) ≤ δ := by
    calc
      atv / (2 - atv) ≤ (N * a) / (2 - N * a) := hfrac
      _ = (1 - Real.sqrt (1 - ρ ^ 2)) * N /
          (2 - (1 - Real.sqrt (1 - ρ ^ 2)) * N) := by
        dsimp [a]
        ring_nf
      _ ≤ δ := hbound
  have hs0 : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
  have hs_sq : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 := by
    rw [Real.sq_sqrt]
    nlinarith
  have hcross :
      1 - δ ≤ (1 + δ) * Real.sqrt (1 - t ^ 2) := by
    have hcross' := (div_le_iff₀ hdenat).mp hbound'
    dsimp [atv] at hcross'
    nlinarith
  have hleft0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hright0 : 0 ≤ (1 + δ) * Real.sqrt (1 - t ^ 2) :=
    mul_nonneg (by linarith) hs0
  have hsq :
      (1 - δ) ^ 2 ≤ ((1 + δ) * Real.sqrt (1 - t ^ 2)) ^ 2 :=
    (sq_le_sq₀ hleft0 hright0).mpr hcross
  have htarget_sq :
      (t * (1 + δ)) ^ 2 ≤ (2 * Real.sqrt δ) ^ 2 := by
    nlinarith [hs_sq, hsq, Real.sq_sqrt hδ0]
  have htarget_nonneg : 0 ≤ 2 * Real.sqrt δ := by positivity
  apply (le_div_iff₀ (by linarith : 0 < 1 + δ)).2
  change t * (1 + δ) ≤ 2 * Real.sqrt δ
  exact (sq_le_sq₀ (mul_nonneg ht0 (by linarith)) htarget_nonneg).mp htarget_sq

/-- The correlated-sampling bound in the paper's `φ` form: a vector assignment supported on `σ`,
with collision ratio `ρ ∈ [0, 1]` and squared norm at most `1`, has vector collision square at
most `φ(‖G‖²) = 2‖G‖ / (1 + ‖G‖²)`. -/
theorem dinurSteurer_vectorCollisionSquareFor_le_phi_collisionValueSq
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty Ω]
    (G : ProjectionGame X Y A B) [DecidableEq A] [DecidableEq Y]
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hgeom : vectorCollisionSquareFor G F =
      ρ * dinurSteurer_vectorNormSq G F)
    (hnorm : dinurSteurer_vectorNormSq G F ≤ 1)
    (σ₀ : Y → B) (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y =
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) :
    vectorCollisionSquareFor G F ≤
      2 * Real.sqrt (DinurSteurer.collisionValueSq G) /
        (1 + DinurSteurer.collisionValueSq G) := by
  classical
  have hendpoint :=
    dinurSteurer_vector_equalized_correlatedSampling_collisionValueSq_ge
      G F σ hsupp hρ0 hgeom σ₀ c hc hcdef
  have hN0 : 0 ≤ dinurSteurer_vectorNormSq G F := by
    unfold dinurSteurer_vectorNormSq
    positivity
  have hδ0 : 0 ≤ DinurSteurer.collisionValueSq G := by
    exact le_trans (sq_nonneg G.value)
      (DinurSteurer.value_sq_le_collisionValueSq G)
  have hδ1 : DinurSteurer.collisionValueSq G ≤ 1 := by
    exact le_trans (DinurSteurer.collisionValueSq_le_value G) G.value_le_one
  calc
    vectorCollisionSquareFor G F = ρ * dinurSteurer_vectorNormSq G F := hgeom
    _ ≤ 2 * Real.sqrt (DinurSteurer.collisionValueSq G) /
        (1 + DinurSteurer.collisionValueSq G) :=
      dinurSteurer_collision_endpoint_le_phi hρ0 hρ1 hN0 hnorm hδ0 hδ1 hendpoint

theorem dinurSteurer_tensorProjectedVectorNormSq_le_collisionValueSq
    {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
    [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq Y₁] [DecidableEq Y₂]
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    dinurSteurer_vectorNormSq G₁ (tensorProjectedVectorAssignment G₂ κ) ≤
      DinurSteurer.collisionValueSq G₂ := by
  classical
  unfold dinurSteurer_vectorNormSq
  calc
    ∑ y₁, ((G₁.q.map Prod.snd).p y₁ : ℝ) *
        ∑ ω, ((tensorProjectedVectorAssignment G₂ κ).ρ.p ω : ℝ) *
          (∑ b₁, (tensorProjectedVectorAssignment G₂ κ).f y₁ b₁ ω)^2 =
      ∑ y₁, ((G₁.q.map Prod.snd).p y₁ : ℝ) *
        tensorProjectedVectorNorm G₂ κ y₁ := by
          apply Finset.sum_congr rfl
          intro y₁ _hy₁
          rfl
    _ = ∑ y₁, ((G₁.q.map Prod.snd).p y₁ : ℝ) *
        DinurSteurer.randomizedCollisionSquareFor G₂
          (tensorSecondMarginal κ y₁) := by
          apply Finset.sum_congr rfl
          intro y₁ _hy₁
          rw [tensorProjectedVectorNorm_eq_randomizedCollisionSquare]
    _ ≤ ∑ y₁, ((G₁.q.map Prod.snd).p y₁ : ℝ) *
        DinurSteurer.collisionValueSq G₂ := by
          apply Finset.sum_le_sum
          intro y₁ _hy₁
          exact mul_le_mul_of_nonneg_left
            (DinurSteurer.randomizedCollisionSquareFor_le_collisionValueSq G₂
              (tensorSecondMarginal κ y₁))
            (NNReal.coe_nonneg _)
    _ = DinurSteurer.collisionValueSq G₂ := by
          rw [← Finset.sum_mul]
          have hmass : ∑ y₁, ((G₁.q.map Prod.snd).p y₁ : ℝ) = 1 := by
            exact_mod_cast (G₁.q.map Prod.snd).mass_one
          rw [hmass]
          ring

/-- The relaxation of the tensor product: for every randomized assignment `κ` of
`G₁ ⊗ G₂`, its tensor collision square is at most `φ(‖G₁‖²) · ‖G₂‖²`. -/
theorem dinurSteurer_tensorCollisionSquareFor_le_phi_collisionValueSq
    {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
    [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq Y₁] [DecidableEq Y₂]
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    Games.DinurSteurer.Tensor.tensorCollisionSquareFor G₁ G₂ κ ≤
      (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
        (1 + DinurSteurer.collisionValueSq G₁)) *
          DinurSteurer.collisionValueSq G₂ := by
  classical
  let δ₂ : ℝ := DinurSteurer.collisionValueSq G₂
  let F₀ : VectorAssignment Y₁ B₁ (X₂ × A₂) :=
    tensorProjectedVectorAssignment G₂ κ
  let F₁ : VectorAssignment Y₁ B₁ ((X₂ × A₂) × (Y₁ → B₁)) :=
    dinurSteurer_determinizedVectorAssignment F₀
  let σ₁ : ((X₂ × A₂) × (Y₁ → B₁)) → Y₁ → B₁ := fun z y => z.2 y
  have hδ₂0 : 0 ≤ δ₂ := by
    dsimp [δ₂]
    exact le_trans (sq_nonneg G₂.value)
      (DinurSteurer.value_sq_le_collisionValueSq G₂)
  have hcoverage₀ : ∀ y : Y₁,
      ∑ ω, (F₀.ρ.p ω : ℝ) * (∑ b, F₀.f y b ω) ^ 2 ≤ δ₂ := by
    intro y
    change tensorProjectedVectorNorm G₂ κ y ≤ δ₂
    rw [tensorProjectedVectorNorm_eq_randomizedCollisionSquare]
    exact DinurSteurer.randomizedCollisionSquareFor_le_collisionValueSq G₂
      (tensorSecondMarginal κ y)
  have hnorm₀bound : dinurSteurer_vectorNormSq G₁ F₀ ≤ δ₂ := by
    simpa [F₀, δ₂] using
      (dinurSteurer_tensorProjectedVectorNormSq_le_collisionValueSq G₁ G₂ κ)
  have hnorm₀nonneg : 0 ≤ dinurSteurer_vectorNormSq G₁ F₀ := by
    unfold dinurSteurer_vectorNormSq
    positivity
  have hcollision₀le : vectorCollisionSquareFor G₁ F₀ ≤
      dinurSteurer_vectorNormSq G₁ F₀ :=
    dinurSteurer_vectorCollisionSquareFor_le_vectorNormSq G₁ F₀
  have htensor : Games.DinurSteurer.Tensor.tensorCollisionSquareFor G₁ G₂ κ =
      vectorCollisionSquareFor G₁ F₀ := by
    simpa [F₀] using
      (vectorCollisionSquareFor_tensorProjectedVectorAssignment_eq_tensorCollisionSquareFor
        G₁ G₂ κ).symm
  have hcollision₀leδ₂ : vectorCollisionSquareFor G₁ F₀ ≤ δ₂ := by
    calc
      vectorCollisionSquareFor G₁ F₀ ≤ dinurSteurer_vectorNormSq G₁ F₀ := hcollision₀le
      _ ≤ δ₂ := hnorm₀bound
  by_cases hδ₂zero : δ₂ = 0
  · calc
      Games.DinurSteurer.Tensor.tensorCollisionSquareFor G₁ G₂ κ =
          vectorCollisionSquareFor G₁ F₀ := htensor
      _ ≤ 0 := by simpa [hδ₂zero] using hcollision₀leδ₂
      _ = (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
            (1 + DinurSteurer.collisionValueSq G₁)) *
            DinurSteurer.collisionValueSq G₂ := by simp [δ₂, hδ₂zero]
  · have hδ₂pos : 0 < δ₂ := lt_of_le_of_ne hδ₂0 (Ne.symm hδ₂zero)
    let r₂ : ℝ := 1 / Real.sqrt δ₂
    have hsqrtδ₂pos : 0 < Real.sqrt δ₂ := Real.sqrt_pos.2 hδ₂pos
    have hr₂0 : 0 ≤ r₂ := by
      dsimp [r₂]
      positivity
    have hr₂sq : r₂ ^ 2 * δ₂ = 1 := by
      dsimp [r₂]
      field_simp [ne_of_gt hsqrtδ₂pos, Real.sq_sqrt hδ₂pos.le]
      exact (Real.sq_sqrt hδ₂pos.le).symm
    have hnorm₁eq : dinurSteurer_vectorNormSq G₁ F₁ =
        dinurSteurer_vectorNormSq G₁ F₀ := by
      simpa [F₁] using
        (dinurSteurer_determinized_vectorNormSq_eq_vectorNormSq G₁ F₀)
    have hnorm₁bound : dinurSteurer_vectorNormSq G₁ F₁ ≤ δ₂ := by
      rw [hnorm₁eq]
      exact hnorm₀bound
    have hcollision₀le₁' : vectorCollisionSquareFor G₁ F₀ ≤
        vectorCollisionSquareFor G₁ F₁ := by
      simpa [F₁] using
        (dinurSteurer_vectorSliceDeterminization_collisionSquare_ge G₁ F₀)
    have hsupp₁ : ∀ z y b, F₁.f y b z ≠ 0 → b = σ₁ z y := by
      intro z y b hb
      by_cases hzb : z.2 y = b
      · exact hzb.symm
      · simp [F₁, dinurSteurer_determinizedVectorAssignment, hzb] at hb
    have hsum₁ : ∀ (z : (X₂ × A₂) × (Y₁ → B₁)) (y : Y₁),
        ∑ b, F₁.f y b z = F₁.f y (σ₁ z y) z := by
      intro z y
      apply Finset.sum_eq_single_of_mem (σ₁ z y) (by simp)
      intro b _hb hne
      have hb0 : F₁.f y b z = 0 := by
        by_contra hnonzero
        exact hne (hsupp₁ z y b hnonzero)
      exact hb0
    let c₁ : Y₁ → ℝ := fun y =>
      ∑ z, (F₁.ρ.p z : ℝ) * (F₁.f y (σ₁ z y) z) ^ 2
    have hselected₁ : ∀ y,
        (∑ z, (F₁.ρ.p z : ℝ) * (∑ b, F₁.f y b z) ^ 2) = c₁ y := by
      intro y
      dsimp [c₁]
      apply Finset.sum_congr rfl
      intro z _hz
      rw [hsum₁ z y]
    have hcoverage₁ : ∀ y, c₁ y =
        ∑ ω, (F₀.ρ.p ω : ℝ) * (∑ b, F₀.f y b ω) ^ 2 := by
      intro y
      calc
        c₁ y = ∑ z, (F₁.ρ.p z : ℝ) * (∑ b, F₁.f y b z) ^ 2 :=
          (hselected₁ y).symm
        _ = ∑ ω, (F₀.ρ.p ω : ℝ) * (∑ b, F₀.f y b ω) ^ 2 := by
          simpa [F₁] using (dinurSteurer_determinized_coverage_eq F₀ y)
    have hc₁ : ∀ y, c₁ y ≤ 1 := by
      intro y
      calc
        c₁ y = ∑ z, (F₁.ρ.p z : ℝ) * (∑ b, F₁.f y b z) ^ 2 :=
          (hselected₁ y).symm
        _ ≤ 1 := F₁.normalized y
    have hrnorm : ∀ y,
        r₂ ^ 2 * (∑ z, (F₁.ρ.p z : ℝ) * (∑ b, F₁.f y b z) ^ 2) ≤ 1 := by
      intro y
      calc
        r₂ ^ 2 * (∑ z, (F₁.ρ.p z : ℝ) * (∑ b, F₁.f y b z) ^ 2) =
            r₂ ^ 2 * c₁ y := by rw [hselected₁ y]
        _ = r₂ ^ 2 * (∑ ω, (F₀.ρ.p ω : ℝ) * (∑ b, F₀.f y b ω) ^ 2) := by
              rw [hcoverage₁ y]
        _ ≤ r₂ ^ 2 * δ₂ := by
              exact mul_le_mul_of_nonneg_left (hcoverage₀ y) (sq_nonneg _)
        _ = 1 := hr₂sq
    let F₂ : VectorAssignment Y₁ B₁ ((X₂ × A₂) × (Y₁ → B₁)) :=
      dinurSteurer_scaledVectorAssignment F₁ r₂ hr₂0 hrnorm
    have hcollision₂scale : vectorCollisionSquareFor G₁ F₂ =
        r₂ ^ 2 * vectorCollisionSquareFor G₁ F₁ := by
      simpa [F₂] using
        (dinurSteurer_vectorCollisionSquareFor_scaled G₁ F₁ r₂ hr₂0 hrnorm)
    have hnorm₂scale : dinurSteurer_vectorNormSq G₁ F₂ =
        r₂ ^ 2 * dinurSteurer_vectorNormSq G₁ F₁ := by
      simpa [F₂] using
        (dinurSteurer_vectorNormSq_scaled G₁ F₁ r₂ hr₂0 hrnorm)
    have hnorm₂bound : dinurSteurer_vectorNormSq G₁ F₂ ≤ 1 := by
      calc
        dinurSteurer_vectorNormSq G₁ F₂ =
            r₂ ^ 2 * dinurSteurer_vectorNormSq G₁ F₁ := hnorm₂scale
        _ ≤ r₂ ^ 2 * δ₂ :=
          mul_le_mul_of_nonneg_left hnorm₁bound (sq_nonneg _)
        _ = 1 := hr₂sq
    have hcollision₁nonneg : 0 ≤ vectorCollisionSquareFor G₁ F₁ := by
      unfold vectorCollisionSquareFor
      apply Finset.sum_nonneg
      intro x _hx
      apply mul_nonneg
      · exact NNReal.coe_nonneg _
      · apply Finset.sum_nonneg
        intro a _ha
        apply Finset.sum_nonneg
        intro z _hz
        exact mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
    have hcollision₁le : vectorCollisionSquareFor G₁ F₁ ≤
        dinurSteurer_vectorNormSq G₁ F₁ :=
      dinurSteurer_vectorCollisionSquareFor_le_vectorNormSq G₁ F₁
    have hnorm₁nonneg : 0 ≤ dinurSteurer_vectorNormSq G₁ F₁ := by
      rw [hnorm₁eq]
      exact hnorm₀nonneg
    by_cases hnorm₁zero : dinurSteurer_vectorNormSq G₁ F₁ = 0
    · have hcollision₁zero : vectorCollisionSquareFor G₁ F₁ = 0 := by
        exact le_antisymm (by simpa [hnorm₁zero] using hcollision₁le)
          hcollision₁nonneg
      calc
        Games.DinurSteurer.Tensor.tensorCollisionSquareFor G₁ G₂ κ =
            vectorCollisionSquareFor G₁ F₀ := htensor
        _ ≤ vectorCollisionSquareFor G₁ F₁ := hcollision₀le₁'
        _ = 0 := hcollision₁zero
        _ ≤ (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
              (1 + DinurSteurer.collisionValueSq G₁)) *
              DinurSteurer.collisionValueSq G₂ := by
                have hδ₁0 : 0 ≤ DinurSteurer.collisionValueSq G₁ := by
                  exact le_trans (sq_nonneg G₁.value)
                    (DinurSteurer.value_sq_le_collisionValueSq G₁)
                have hden : 0 < 1 + DinurSteurer.collisionValueSq G₁ := by
                  linarith
                have hphi0 : 0 ≤
                    2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
                      (1 + DinurSteurer.collisionValueSq G₁) := by
                  exact div_nonneg (by positivity) hden.le
                have hδ₂pos' : 0 < DinurSteurer.collisionValueSq G₂ := by
                  simpa [δ₂] using hδ₂pos
                exact mul_nonneg hphi0 hδ₂pos'.le
    · have hnorm₁pos : 0 < dinurSteurer_vectorNormSq G₁ F₁ :=
        lt_of_le_of_ne hnorm₁nonneg (Ne.symm hnorm₁zero)
      let ρ₁ : ℝ :=
        vectorCollisionSquareFor G₁ F₁ / dinurSteurer_vectorNormSq G₁ F₁
      have hρ₁0 : 0 ≤ ρ₁ := by
        dsimp [ρ₁]
        exact div_nonneg hcollision₁nonneg hnorm₁nonneg
      have hρ₁1 : ρ₁ ≤ 1 := by
        dsimp [ρ₁]
        exact (div_le_iff₀ hnorm₁pos).2 (by simpa using hcollision₁le)
      have hgeom₂ : vectorCollisionSquareFor G₁ F₂ =
          ρ₁ * dinurSteurer_vectorNormSq G₁ F₂ := by
        have hgeom₁ : vectorCollisionSquareFor G₁ F₁ =
            ρ₁ * dinurSteurer_vectorNormSq G₁ F₁ := by
          dsimp [ρ₁]
          field_simp [ne_of_gt hnorm₁pos]
        calc
          vectorCollisionSquareFor G₁ F₂ =
              r₂ ^ 2 * vectorCollisionSquareFor G₁ F₁ := hcollision₂scale
          _ = r₂ ^ 2 * (ρ₁ * dinurSteurer_vectorNormSq G₁ F₁) := by
                rw [hgeom₁]
          _ = ρ₁ * (r₂ ^ 2 * dinurSteurer_vectorNormSq G₁ F₁) := by ring
          _ = ρ₁ * dinurSteurer_vectorNormSq G₁ F₂ := by
                rw [hnorm₂scale]
      let σ₂ : ((X₂ × A₂) × (Y₁ → B₁)) → Y₁ → B₁ := fun z y => z.2 y
      have hsupp₂ : ∀ z y b, F₂.f y b z ≠ 0 → b = σ₂ z y := by
        intro z y b hb
        by_cases hzb : z.2 y = b
        · exact hzb.symm
        · have hF₁ : F₁.f y b z ≠ 0 := by
            intro hzero
            apply hb
            change r₂ * F₁.f y b z = 0
            rw [hzero, mul_zero]
          exact hsupp₁ z y b hF₁
      have hsum₂ : ∀ (z : (X₂ × A₂) × (Y₁ → B₁)) (y : Y₁),
          ∑ b, F₂.f y b z = F₂.f y (σ₂ z y) z := by
        intro z y
        apply Finset.sum_eq_single_of_mem (σ₂ z y) (by simp)
        intro b _hb hne
        have hb0 : F₂.f y b z = 0 := by
          by_contra hnonzero
          exact hne (hsupp₂ z y b hnonzero)
        exact hb0
      let c₂ : Y₁ → ℝ := fun y =>
        ∑ z, (F₂.ρ.p z : ℝ) * (F₂.f y (σ₂ z y) z) ^ 2
      have hc₂ : ∀ y, c₂ y ≤ 1 := by
        intro y
        calc
          c₂ y = ∑ z, (F₂.ρ.p z : ℝ) * (∑ b, F₂.f y b z) ^ 2 := by
            dsimp [c₂]
            apply Finset.sum_congr rfl
            intro z _hz
            rw [hsum₂ z y]
          _ ≤ 1 := F₂.normalized y
      have hcdef₂ : ∀ y, c₂ y =
          ∑ ω, (F₂.ρ.p ω : ℝ) * (F₂.f y (σ₂ ω y) ω) ^ 2 := by
        intro y
        rfl
      let σ₀ : Y₁ → B₁ := fun _ => Classical.choice (inferInstance : Nonempty B₁)
      have hendpoint₂ :=
        dinurSteurer_vectorCollisionSquareFor_le_phi_collisionValueSq
          G₁ F₂ σ₂ hsupp₂ hρ₁0 hρ₁1 hgeom₂ hnorm₂bound σ₀ c₂ hc₂ hcdef₂
      have hundo : DinurSteurer.collisionValueSq G₂ *
          vectorCollisionSquareFor G₁ F₂ =
          vectorCollisionSquareFor G₁ F₁ := by
        calc
          DinurSteurer.collisionValueSq G₂ * vectorCollisionSquareFor G₁ F₂ =
              δ₂ * vectorCollisionSquareFor G₁ F₂ := by rfl
          _ = δ₂ * (r₂ ^ 2 * vectorCollisionSquareFor G₁ F₁) := by
                rw [hcollision₂scale]
          _ = (r₂ ^ 2 * δ₂) * vectorCollisionSquareFor G₁ F₁ := by ring
          _ = vectorCollisionSquareFor G₁ F₁ := by rw [hr₂sq, one_mul]
      have hcollision₁bound : vectorCollisionSquareFor G₁ F₁ ≤
          (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
            (1 + DinurSteurer.collisionValueSq G₁)) *
            DinurSteurer.collisionValueSq G₂ := by
        calc
          vectorCollisionSquareFor G₁ F₁ =
              DinurSteurer.collisionValueSq G₂ * vectorCollisionSquareFor G₁ F₂ :=
            hundo.symm
          _ ≤ DinurSteurer.collisionValueSq G₂ *
              (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
                (1 + DinurSteurer.collisionValueSq G₁)) := by
            exact mul_le_mul_of_nonneg_left hendpoint₂ hδ₂pos.le
          _ = (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
              (1 + DinurSteurer.collisionValueSq G₁)) *
              DinurSteurer.collisionValueSq G₂ := by
                dsimp [δ₂] at hδ₂pos ⊢
                ring
      calc
        Games.DinurSteurer.Tensor.tensorCollisionSquareFor G₁ G₂ κ =
            vectorCollisionSquareFor G₁ F₀ := htensor
        _ ≤ vectorCollisionSquareFor G₁ F₁ := hcollision₀le₁'
        _ ≤ (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
              (1 + DinurSteurer.collisionValueSq G₁)) *
              DinurSteurer.collisionValueSq G₂ := hcollision₁bound

/-- **Theorem 1.8 of Dinur–Steurer.** For projection games `G₁` and `G₂`,
`‖G₁ ⊗ G₂‖² ≤ φ(‖G₁‖²) · ‖G₂‖²` with `φ(x) = 2√x / (1 + x)`.  The bound for arbitrary
randomized assignments specializes to deterministic product assignments, which give the
collision value of the tensor game. -/
theorem dinurSteurer_collisionValueSq_tensor_le_phi
    {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
    [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq Y₁] [DecidableEq Y₂]
    (G₁ : ProjectionGame X₁ Y₁ A₁ B₁)
    (G₂ : ProjectionGame X₂ Y₂ A₂ B₂) :
    DinurSteurer.collisionValueSq (ProjectionGame.tensor G₁ G₂) ≤
      (2 * Real.sqrt (DinurSteurer.collisionValueSq G₁) /
        (1 + DinurSteurer.collisionValueSq G₁)) *
          DinurSteurer.collisionValueSq G₂ := by
  classical
  unfold DinurSteurer.collisionValueSq
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨b, _hb, rfl⟩
  let κ : (Y₁ × Y₂) → FDist (B₁ × B₂) := fun y => FDist.pure (b y)
  have h := dinurSteurer_tensorCollisionSquareFor_le_phi_collisionValueSq G₁ G₂ κ
  rw [← Games.DinurSteurer.Tensor.randomizedCollisionSquareFor_pure
    (ProjectionGame.tensor G₁ G₂) b]
  rw [← Games.DinurSteurer.Tensor.tensorCollisionSquareFor_eq_randomizedCollisionSquareFor_tensor
    G₁ G₂ κ]
  exact h

theorem dinurSteurer_determinized_vectorNormSq_eq_fractionalNormSq_average
    {X Y A B Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq Y] [DecidableEq B]
    (G : ProjectionGame X Y A B) (F : VectorAssignment Y B Ω) :
    dinurSteurer_vectorNormSq G (dinurSteurer_determinizedVectorAssignment F) =
      ∑ z : Ω × (Y → B),
        ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) *
          dinurSteurer_fractionalNormSq G
            (fun y b => (dinurSteurer_determinizedVectorAssignment F).f y b z) := by
  classical
  have hsupp : ∀ (z : Ω × (Y → B)) (y : Y) (b : B),
      (dinurSteurer_determinizedVectorAssignment F).f y b z ≠ 0 → b = z.2 y := by
    intro z y b hb
    by_cases hzb : z.2 y = b
    · exact hzb.symm
    · simp [dinurSteurer_determinizedVectorAssignment, hzb] at hb
  calc
    dinurSteurer_vectorNormSq G (dinurSteurer_determinizedVectorAssignment F) =
        ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
          ∑ z : Ω × (Y → B),
            ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) *
              ((∑ b, (dinurSteurer_determinizedVectorAssignment F).f y b z)^2) := by
          rfl
    _ = ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
          ∑ z : Ω × (Y → B),
            ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) *
              ∑ b, ((dinurSteurer_determinizedVectorAssignment F).f y b z)^2 := by
          apply Finset.sum_congr rfl
          intro y _hy
          apply congrArg (fun t : ℝ => ((G.q.map Prod.snd).p y : ℝ) * t) ?_
          apply Finset.sum_congr rfl
          intro z _hz
          apply congrArg
            (fun t : ℝ =>
              ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) * t)
          have hsum : ∑ b, (dinurSteurer_determinizedVectorAssignment F).f y b z =
              (dinurSteurer_determinizedVectorAssignment F).f y (z.2 y) z := by
            apply Finset.sum_eq_single_of_mem (z.2 y) (by simp)
            intro b _hb hne
            have hb0 : (dinurSteurer_determinizedVectorAssignment F).f y b z = 0 := by
              by_contra hnonzero
              exact hne (hsupp z y b hnonzero)
            exact hb0
          have hsquares :
              ∑ b, (dinurSteurer_determinizedVectorAssignment F).f y b z ^ 2 =
                (dinurSteurer_determinizedVectorAssignment F).f y (z.2 y) z ^ 2 := by
            apply Finset.sum_eq_single_of_mem (z.2 y) (by simp)
            intro b _hb hne
            have hb0 : (dinurSteurer_determinizedVectorAssignment F).f y b z = 0 := by
              by_contra hnonzero
              exact hne (hsupp z y b hnonzero)
            simp [hb0]
          rw [hsum, hsquares]
    _ = ∑ z : Ω × (Y → B),
          ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) *
            ∑ y, ((G.q.map Prod.snd).p y : ℝ) *
              ∑ b, ((dinurSteurer_determinizedVectorAssignment F).f y b z)^2 := by
          have hrex := dinurSteurer_sum_weighted_reindex
            (w := fun y : Y => ((G.q.map Prod.snd).p y : ℝ))
            (q := fun z : Ω × (Y → B) =>
              ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ))
            (r := fun y z =>
              ∑ b, ((dinurSteurer_determinizedVectorAssignment F).f y b z)^2)
          simpa [mul_assoc] using hrex
    _ = ∑ z : Ω × (Y → B),
          ((dinurSteurer_determinizedVectorAssignment F).ρ.p z : ℝ) *
            dinurSteurer_fractionalNormSq G
              (fun y b => (dinurSteurer_determinizedVectorAssignment F).f y b z) := by
          apply Finset.sum_congr rfl
          intro z _hz
          rfl

end Relaxation

end

end Games.DinurSteurer
