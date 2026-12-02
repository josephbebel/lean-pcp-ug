import Invariance.Mossel.RhoBound.Sequence
import Gaussian.Borell.J.BaselineBound
import Gaussian.Borell.J.ContinuousAtBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gaussian-tail facts for Mossel's Lemma 5.4

Non-asymptotic Gaussian calculus for the recursive threshold sequence `B_k(ρ, μ)` of Lemma 5.4
in Mossel's "Gaussian bounds for noise correlation of functions": the two Mills-ratio bounds in
the form displayed in the paper, the derivative of the one-step deficit
`B - StabThrmax_ρ(μ, B)` as a Gaussian upper tail, strict monotonicity of the deficit, strict
positivity and strict decrease of the sequence, and a finite-difference lower bound for the
deficit. The power-law rate needs a sharper tail asymptotic, proved in
`Invariance.Mossel.RhoBound.Asymptotic`.
-/

namespace Invariance.Mossel
open Gaussian

open Real

noncomputable section

/--
The lower Mills-ratio estimate in the displayed form used in the proof of
Mossel's Lemma 5.4:
`(t / (1 + t²)) φ(t) ≤ Φ̄(t)`.
-/
theorem gaussianUpperTail_mills_lower_paper {t : ℝ} (ht : 0 < t) :
    (t / (1 + t ^ (2 : ℕ))) * stdNormalPDF t ≤ Gaussian.gaussianUpperTail t := by
  have hbase := Gaussian.stdNormalPDF_div_add_inv_le_gaussianUpperTail ht
  have hden_pos : 0 < 1 + t ^ (2 : ℕ) := by positivity
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hrewrite :
      stdNormalPDF t / (t + t⁻¹) =
        (t / (1 + t ^ (2 : ℕ))) * stdNormalPDF t := by
    field_simp [ht_ne, hden_pos.ne']
    ring
  rwa [hrewrite] at hbase

/--
The upper Mills-ratio estimate in the displayed form used in the proof of
Mossel's Lemma 5.4:
`Φ̄(t) ≤ φ(t) / t`.
-/
theorem gaussianUpperTail_mills_upper_paper {t : ℝ} (ht : 0 < t) :
    Gaussian.gaussianUpperTail t ≤ stdNormalPDF t / t :=
  Gaussian.gaussianUpperTail_le_stdNormalPDF_div ht

/-- The one-step deficit `B - StabThrmax_ρ(μ,B)`. -/
def rhoBoundDefect (ρ μ B : ℝ) : ℝ :=
  B - stabThrMax₂ ρ μ B

/-- The Gaussian upper tail `Φ̄((Φ⁻¹(μ) - ρ Φ⁻¹(B)) / √(1 - ρ²))`; it is the derivative of
`rhoBoundDefect ρ μ` at `B` (`rhoBoundDefect_hasDerivAt_upperTail`). -/
def rhoBoundDerivativeTail (ρ μ B : ℝ) : ℝ :=
  Gaussian.gaussianUpperTail
    ((stdNormalQuantile μ - ρ * stdNormalQuantile B) /
      Real.sqrt (1 - ρ ^ (2 : ℕ)))

/-- For `0 < ρ, μ, B < 1`, the derivative of `B ↦ StabThrmax_ρ(μ,B)` is
`Φ((Φ⁻¹(μ) - ρ Φ⁻¹(B)) / √(1 - ρ²))`. -/
theorem stabThrMax₂_hasDerivAt_right
    {ρ μ B : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hB : 0 < B ∧ B < 1) :
    HasDerivAt (fun v => stabThrMax₂ ρ μ v)
      (stdNormalCDF
        ((stdNormalQuantile μ - ρ * stdNormalQuantile B) /
          Real.sqrt (1 - ρ ^ (2 : ℕ)))) B := by
  have hρabs : |ρ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  exact Gaussian.borellJ_hasDerivAt_y μ B ρ hρabs hμ hB

/-- Derivative of the rho-bound deficit, written as `1 -` the conditional CDF. -/
theorem rhoBoundDefect_hasDerivAt
    {ρ μ B : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hB : 0 < B ∧ B < 1) :
    HasDerivAt (fun v => rhoBoundDefect ρ μ v)
      (1 -
        stdNormalCDF
          ((stdNormalQuantile μ - ρ * stdNormalQuantile B) /
            Real.sqrt (1 - ρ ^ (2 : ℕ)))) B := by
  change
    HasDerivAt (id - fun v : ℝ => stabThrMax₂ ρ μ v)
      (1 -
        stdNormalCDF
          ((stdNormalQuantile μ - ρ * stdNormalQuantile B) /
            Real.sqrt (1 - ρ ^ (2 : ℕ)))) B
  exact (hasDerivAt_id B).sub (stabThrMax₂_hasDerivAt_right hρ hμ hB)

/--
Derivative of the rho-bound deficit as a Gaussian upper tail.  This is the
calculus identity behind the strict decrease of the Lemma 5.4 recursion.
-/
theorem rhoBoundDefect_hasDerivAt_upperTail
    {ρ μ B : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hB : 0 < B ∧ B < 1) :
    HasDerivAt (fun v => rhoBoundDefect ρ μ v)
      (rhoBoundDerivativeTail ρ μ B) B := by
  convert rhoBoundDefect_hasDerivAt hρ hμ hB using 1
  dsimp [rhoBoundDerivativeTail]
  unfold Gaussian.gaussianUpperTail
  rw [stdNormalCDF_neg]

/-- The deficit derivative is strictly positive throughout the interior. -/
theorem rhoBoundDefect_deriv_pos
    {ρ μ B : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hB : 0 < B ∧ B < 1) :
    0 < deriv (fun v => rhoBoundDefect ρ μ v) B := by
  rw [(rhoBoundDefect_hasDerivAt_upperTail hρ hμ hB).deriv]
  exact Gaussian.gaussianUpperTail_pos _

/-- The Gaussian upper tail is antitone in its threshold. -/
theorem gaussianUpperTail_antitone :
    Antitone Gaussian.gaussianUpperTail := by
  intro s t hst
  unfold Gaussian.gaussianUpperTail
  exact stdNormalCDF_strictMono.monotone (neg_le_neg hst)

/--
The deficit derivative profile is monotone in the mass variable `B`.  This is
the monotonicity needed to turn the pointwise derivative identity into a
finite-difference lower bound on `B - StabThrmax_ρ(μ,B)`.
-/
theorem rhoBoundDerivativeTail_monotoneOn_Ioo
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    MonotoneOn (fun B => rhoBoundDerivativeTail ρ μ B) (Set.Ioo (0 : ℝ) 1) := by
  intro B₁ hB₁ B₂ hB₂ hle
  dsimp [rhoBoundDerivativeTail]
  have hqle :
      stdNormalQuantile B₁ ≤ stdNormalQuantile B₂ :=
    stdNormalQuantile_monotone_on B₁ B₂ hB₁.1 hB₁.2 hB₂.1 hB₂.2 hle
  have hden_pos : 0 < Real.sqrt (1 - ρ ^ (2 : ℕ)) := by
    apply Real.sqrt_pos.2
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hρ.1), hρ.2]
  have hmul :
      ρ * stdNormalQuantile B₁ ≤ ρ * stdNormalQuantile B₂ :=
    mul_le_mul_of_nonneg_left hqle (le_of_lt hρ.1)
  have hnum :
      stdNormalQuantile μ - ρ * stdNormalQuantile B₂ ≤
        stdNormalQuantile μ - ρ * stdNormalQuantile B₁ := by
    linarith
  have harg :
      (stdNormalQuantile μ - ρ * stdNormalQuantile B₂) /
          Real.sqrt (1 - ρ ^ (2 : ℕ)) ≤
        (stdNormalQuantile μ - ρ * stdNormalQuantile B₁) /
          Real.sqrt (1 - ρ ^ (2 : ℕ)) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  exact gaussianUpperTail_antitone harg

/-- The deficit is continuous on the closed unit interval in its third argument. -/
theorem rhoBoundDefect_continuousOn_Icc
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) :
    ContinuousOn (fun B => rhoBoundDefect ρ μ B) (Set.Icc (0 : ℝ) 1) := by
  intro B hB
  have hcomp :
      ContinuousAt (fun B : ℝ => stabThrMax₂ ρ μ B) B :=
    stabThrMax₂_continuousAt_right_Icc hρ
      ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ hB
  exact ((continuousAt_id.sub hcomp).continuousWithinAt)

/-- The deficit is differentiable on the open unit interval in its third argument. -/
theorem rhoBoundDefect_differentiableOn_Ioo
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) :
    DifferentiableOn ℝ (fun B => rhoBoundDefect ρ μ B) (Set.Ioo (0 : ℝ) 1) := by
  intro B hB
  exact (rhoBoundDefect_hasDerivAt hρ hμ hB).differentiableAt.differentiableWithinAt

/--
For fixed `0 < ρ, μ < 1`, the one-step deficit is strictly increasing on
`[0,1]`.  This formalizes the paper's observation that the recursion has no
interior fixed point.
-/
theorem rhoBoundDefect_strictMonoOn_Icc
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) :
    StrictMonoOn (fun B => rhoBoundDefect ρ μ B) (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (rhoBoundDefect_continuousOn_Icc hρ hμ) ?_
  intro B hB
  have hB' : 0 < B ∧ B < 1 := by
    simpa [interior_Icc] using hB
  exact rhoBoundDefect_deriv_pos hρ hμ hB'

/-- `StabThrmax_ρ(μ,B)` is strictly below `B` for `0 < ρ, μ, B < 1`. -/
theorem stabThrMax₂_lt_right
    {ρ μ B : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hB : 0 < B ∧ B < 1) :
    stabThrMax₂ ρ μ B < B := by
  have hstrict := rhoBoundDefect_strictMonoOn_Icc hρ hμ
    (by simp) ⟨le_of_lt hB.1, le_of_lt hB.2⟩ hB.1
  have hpos : 0 < B - stabThrMax₂ ρ μ B := by
    simpa [rhoBoundDefect, stabThrMax₂, borellJ] using hstrict
  linarith

/-- The Lemma 5.4 sequence stays strictly positive. -/
theorem rhoBoundSequence_pos
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) :
    ∀ n : ℕ, 0 < rhoBoundSequence ρ μ n
  | 0 => by
      simp [hμ.1]
  | n + 1 => by
      have hnpos := rhoBoundSequence_pos hρ hμ n
      have hnle := rhoBoundSequence_le_mu hρ ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ n
      have hnlt : rhoBoundSequence ρ μ n < 1 := lt_of_le_of_lt hnle hμ.2
      have hlower :
          μ * rhoBoundSequence ρ μ n ≤
            borellJ μ (rhoBoundSequence ρ μ n) ρ :=
        Gaussian.borellJ_fkg_lower_bound hμ.1 hμ.2 hnpos hnlt hρ
      calc
        0 < μ * rhoBoundSequence ρ μ n := mul_pos hμ.1 hnpos
        _ ≤ borellJ μ (rhoBoundSequence ρ μ n) ρ := hlower
        _ = rhoBoundSequence ρ μ (n + 1) := by rfl

/-- The Lemma 5.4 sequence is strictly decreasing. -/
theorem rhoBoundSequence_succ_lt_self
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (n : ℕ) :
    rhoBoundSequence ρ μ (n + 1) < rhoBoundSequence ρ μ n := by
  have hnpos := rhoBoundSequence_pos hρ hμ n
  have hnle := rhoBoundSequence_le_mu hρ ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ n
  have hnlt : rhoBoundSequence ρ μ n < 1 := lt_of_le_of_lt hnle hμ.2
  exact stabThrMax₂_lt_right hρ hμ ⟨hnpos, hnlt⟩

/--
Finite-difference lower bound for the one-step rho-bound decrement.  It is the
non-asymptotic calculus step used before inserting Mills estimates:
the decrement at `B` is at least `(B/2)` times the derivative profile at
`B/2`.
-/
theorem rhoBoundDefect_lower_half_derivativeTail
    {ρ μ B : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hB : 0 < B ∧ B < 1) :
    (B / 2) * rhoBoundDerivativeTail ρ μ (B / 2) ≤
      rhoBoundDefect ρ μ B := by
  let C := rhoBoundDerivativeTail ρ μ (B / 2)
  have hhalf_D : B / 2 ∈ Set.Icc (B / 2) B := by
    constructor
    · rfl
    · linarith
  have hB_D : B ∈ Set.Icc (B / 2) B := by
    constructor
    · linarith
    · rfl
  have hcont :
      ContinuousOn (fun x => rhoBoundDefect ρ μ x) (Set.Icc (B / 2) B) := by
    refine (rhoBoundDefect_continuousOn_Icc hρ hμ).mono ?_
    intro x hx
    exact ⟨by linarith [hx.1, hB.1], by linarith [hx.2, hB.2]⟩
  have hdiff :
      DifferentiableOn ℝ (fun x => rhoBoundDefect ρ μ x)
        (interior (Set.Icc (B / 2) B)) := by
    intro x hx
    have hx' : x ∈ Set.Ioo (B / 2) B := by
      simpa [interior_Icc] using hx
    have hx01 : 0 < x ∧ x < 1 := ⟨by linarith [hx'.1, hB.1], by linarith [hx'.2, hB.2]⟩
    exact (rhoBoundDefect_hasDerivAt hρ hμ hx01).differentiableAt.differentiableWithinAt
  have hderiv :
      ∀ x ∈ interior (Set.Icc (B / 2) B),
        C ≤ deriv (fun y => rhoBoundDefect ρ μ y) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (B / 2) B := by
      simpa [interior_Icc] using hx
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hx'.1, hB.1], by linarith [hx'.2, hB.2]⟩
    have hhalf01 : B / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hB.1], by linarith [hB.2]⟩
    have hmon :=
      rhoBoundDerivativeTail_monotoneOn_Ioo (ρ := ρ) (μ := μ) hρ
        hhalf01 hx01 (le_of_lt hx'.1)
    rw [(rhoBoundDefect_hasDerivAt_upperTail hρ hμ hx01).deriv]
    exact hmon
  have hmv :=
    (convex_Icc (B / 2) B).mul_sub_le_image_sub_of_le_deriv
      hcont hdiff hderiv (B / 2) hhalf_D B hB_D (by linarith [hB.1])
  have hhalf_pos : 0 < B / 2 ∧ B / 2 < 1 := by
    constructor <;> linarith
  have hdef_half_nonneg : 0 ≤ rhoBoundDefect ρ μ (B / 2) := by
    have hlt := stabThrMax₂_lt_right hρ hμ hhalf_pos
    dsimp [rhoBoundDefect]
    linarith
  have hmain :
      (B / 2) * C ≤
        rhoBoundDefect ρ μ B - rhoBoundDefect ρ μ (B / 2) := by
    convert hmv using 1
    ring_nf
  calc
    (B / 2) * rhoBoundDerivativeTail ρ μ (B / 2)
        = (B / 2) * C := rfl
    _ ≤ rhoBoundDefect ρ μ B - rhoBoundDefect ρ μ (B / 2) := hmain
    _ ≤ rhoBoundDefect ρ μ B := by
      linarith

end

end Invariance.Mossel
