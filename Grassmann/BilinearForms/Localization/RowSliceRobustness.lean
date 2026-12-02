import Probability.Hellinger.Averaging
import Grassmann.BilinearForms.Localization.RowSliceFourier
import Grassmann.BilinearForms.Stage24.ImprovedFinalAssembly

/-!
# Robust generalized-cross structure on affine two-row slices

The two-row robust theorem (every `f : F₂^{2×q} → {±1}` is within `300 · tail(f)^{1/4}` of a
generalized cross, where `tail` is the high-rank Fourier mass) is applied on every affine two-row
slice `T₀ + U X` of a sign function on `F₂^{p×q}`.  Jensen's inequality for the fourth root then
bounds the average slice distance by `300 · tail(g)^{1/4}`
(`avg_generalizedCrossDistance_injectiveTwoRowRestriction_le`).  In the other direction, the
average slice distance is at least `twoRowDetectionAlpha p / 4` times the global tail
(`twoRowDetectionAlpha_div_four_mul_highRankTail_le_avg_distance`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Real-valued form of one affine restriction of a sign function. -/
def rowAffineLocalRealRestriction {p q : ℕ} (g : MatrixSpace p q → Sign)
    (T₀ : MatrixSpace p q) (U : MatrixSpace p 2) : MatrixSpace 2 q → ℝ :=
  rowAffineRestriction (fun T ↦ (g T : ℝ)) T₀ U

/-- The high-rank Fourier tail on one affine two-row restriction. -/
def rowAffineLocalTail {p q : ℕ} (g : MatrixSpace p q → Sign)
    (T₀ : MatrixSpace p q) (U : MatrixSpace p 2) : ℝ :=
  highRankTail (rowAffineLocalRealRestriction g T₀ U)

/-- Finite Jensen inequality for the fourth-root function represented as two
nested square roots. -/
theorem avg_sqrt_sqrt_le_sqrt_sqrt_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (x : Ω → ℝ) (hx : ∀ ω, 0 ≤ x ω) :
    Probability.avg (fun ω ↦ Real.sqrt (Real.sqrt (x ω))) ≤
      Real.sqrt (Real.sqrt (Probability.avg x)) := by
  have houter := Probability.Hellinger.avg_sqrt_le_sqrt_avg
    (fun ω ↦ Real.sqrt (x ω)) (fun ω ↦ Real.sqrt_nonneg (x ω))
  have hinner := Probability.Hellinger.avg_sqrt_le_sqrt_avg x hx
  exact houter.trans (Real.sqrt_le_sqrt hinner)

/-- Iterated finite Jensen inequality for fourth roots. -/
theorem avg_avg_sqrt_sqrt_le_sqrt_sqrt_avg_avg
    {Ω Ψ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ψ] [Nonempty Ψ]
    (x : Ω → Ψ → ℝ) (hx : ∀ ω ψ, 0 ≤ x ω ψ) :
    Probability.avg (fun ω ↦ Probability.avg (fun ψ ↦ Real.sqrt (Real.sqrt (x ω ψ)))) ≤
      Real.sqrt (Real.sqrt (Probability.avg (fun ω ↦ Probability.avg (x ω)))) := by
  have hinner : ∀ ω,
      Probability.avg (fun ψ ↦ Real.sqrt (Real.sqrt (x ω ψ))) ≤
        Real.sqrt (Real.sqrt (Probability.avg (x ω))) := by
    intro ω
    exact avg_sqrt_sqrt_le_sqrt_sqrt_avg (x ω) (hx ω)
  have havgNonneg : ∀ ω, 0 ≤ Probability.avg (x ω) := by
    intro ω
    exact Probability.avg_nonneg (hx ω)
  calc
    Probability.avg (fun ω ↦ Probability.avg (fun ψ ↦ Real.sqrt (Real.sqrt (x ω ψ)))) ≤
      Probability.avg (fun ω ↦ Real.sqrt (Real.sqrt (Probability.avg (x ω)))) :=
        Probability.avg_le_avg hinner
    _ ≤ Real.sqrt (Real.sqrt (Probability.avg (fun ω ↦ Probability.avg (x ω)))) :=
      avg_sqrt_sqrt_le_sqrt_sqrt_avg (fun ω ↦ Probability.avg (x ω)) havgNonneg

/-- Two-row robust theorem in distance form: every `f : F₂^{2×q} → {±1}` has distance at most
`300 · tail(f)^{1/4}` from the generalized crosses. -/
theorem generalizedCrossDistance_le_threeHundred_sqrt_sqrt_highRankTail
    {q : ℕ} (f : MatrixSpace 2 q → Sign) :
    generalizedCrossDistance f ≤
      300 * Real.sqrt (Real.sqrt (highRankTail (fun X ↦ (f X : ℝ)))) := by
  have htailNonneg := highRankTail_nonneg (fun X ↦ (f X : ℝ))
  obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_stage24_improved f
    (highRankTail (fun X ↦ (f X : ℝ))) htailNonneg le_rfl
  calc
    generalizedCrossDistance f ≤ hammingDistance f (fun X ↦ G X) := by
      unfold generalizedCrossDistance
      apply csInf_le (generalizedCrossDistance_wellFounded f).2
      exact ⟨G, rfl⟩
    _ ≤ 300 * Real.sqrt (Real.sqrt (highRankTail (fun X ↦ (f X : ℝ)))) := hG

/-- Every affine two-row slice of `g` has distance at most `300 · (local tail)^{1/4}` from the
generalized crosses. -/
theorem generalizedCrossDistance_rowAffineRestriction_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (T₀ : MatrixSpace p q) (U : MatrixSpace p 2) :
    generalizedCrossDistance (rowAffineRestriction g T₀ U) ≤
      300 * Real.sqrt (Real.sqrt (rowAffineLocalTail g T₀ U)) := by
  have htail : rowAffineLocalTail g T₀ U =
      highRankTail (fun X ↦ ((rowAffineRestriction g T₀ U X : Sign) : ℝ)) := by
    unfold rowAffineLocalTail rowAffineLocalRealRestriction
    congr 1
  rw [htail]
  exact generalizedCrossDistance_le_threeHundred_sqrt_sqrt_highRankTail
    (rowAffineRestriction g T₀ U)

/-- Averaged over injective two-row maps `U` and basepoints `T₀`, the high-rank tail of the slice
restriction is at most the high-rank tail of `g`. -/
theorem avg_avg_rowAffineLocalTail_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (hp : 2 ≤ p) :
    Probability.avg (fun U : InjectiveTwoRowMap p ↦
      Probability.avg (fun T₀ : MatrixSpace p q ↦ rowAffineLocalTail g T₀ U.1)) ≤
        highRankTail (fun T ↦ (g T : ℝ)) := by
  unfold rowAffineLocalTail rowAffineLocalRealRestriction
  exact avg_avg_highRankTail_injectiveTwoRowRestriction_le
    (fun T ↦ (g T : ℝ)) hp

/-- Averaged over injective two-row maps `U` and basepoints `T₀`, the distance of the slice
restriction of `g` to the generalized crosses is at most `300 · tail(g)^{1/4}`. -/
theorem avg_generalizedCrossDistance_injectiveTwoRowRestriction_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (hp : 2 ≤ p) :
    Probability.avg (fun U : InjectiveTwoRowMap p ↦
      Probability.avg (fun T₀ : MatrixSpace p q ↦
        generalizedCrossDistance (rowAffineRestriction g T₀ U.1))) ≤
      300 * Real.sqrt (Real.sqrt (highRankTail (fun T ↦ (g T : ℝ)))) := by
  let : Nonempty (InjectiveTwoRowMap p) := nonempty_injectiveTwoRowMap p hp
  let localTail : InjectiveTwoRowMap p → MatrixSpace p q → ℝ :=
    fun U T₀ ↦ rowAffineLocalTail g T₀ U.1
  have hlocalTailNonneg : ∀ U T₀, 0 ≤ localTail U T₀ := by
    intro U T₀
    unfold localTail rowAffineLocalTail
    exact highRankTail_nonneg _
  have hJensen :
      Probability.avg (fun U ↦ Probability.avg (fun T₀ ↦
        Real.sqrt (Real.sqrt (localTail U T₀)))) ≤
        Real.sqrt (Real.sqrt (Probability.avg (fun U ↦ Probability.avg (localTail U)))) :=
    avg_avg_sqrt_sqrt_le_sqrt_sqrt_avg_avg localTail hlocalTailNonneg
  have htailAvg : Probability.avg (fun U ↦ Probability.avg (localTail U)) ≤
      highRankTail (fun T ↦ (g T : ℝ)) := by
    exact avg_avg_rowAffineLocalTail_le g hp
  have hrootTailAvg :
      Real.sqrt (Real.sqrt (Probability.avg (fun U ↦ Probability.avg (localTail U)))) ≤
        Real.sqrt (Real.sqrt (highRankTail (fun T ↦ (g T : ℝ)))) := by
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt htailAvg)
  calc
    Probability.avg (fun U : InjectiveTwoRowMap p ↦
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          generalizedCrossDistance (rowAffineRestriction g T₀ U.1))) ≤
      Probability.avg (fun U : InjectiveTwoRowMap p ↦
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          300 * Real.sqrt (Real.sqrt (rowAffineLocalTail g T₀ U.1)))) := by
        apply Probability.avg_le_avg
        intro U
        apply Probability.avg_le_avg
        intro T₀
        exact generalizedCrossDistance_rowAffineRestriction_le g T₀ U.1
    _ = 300 * Probability.avg (fun U : InjectiveTwoRowMap p ↦
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          Real.sqrt (Real.sqrt (rowAffineLocalTail g T₀ U.1)))) := by
      simp_rw [Probability.avg_mul_left]
    _ ≤ 300 * Real.sqrt (Real.sqrt
        (Probability.avg (fun U ↦ Probability.avg (localTail U)))) := by
      exact mul_le_mul_of_nonneg_left hJensen (by norm_num)
    _ ≤ 300 * Real.sqrt (Real.sqrt (highRankTail (fun T ↦ (g T : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hrootTailAvg (by norm_num)

/-- On one affine two-row slice, the high-rank tail is at most four times the distance to the
generalized crosses. -/
theorem rowAffineLocalTail_le_four_mul_generalizedCrossDistance {p q : ℕ}
    (g : MatrixSpace p q → Sign) (T₀ : MatrixSpace p q) (U : MatrixSpace p 2) :
    rowAffineLocalTail g T₀ U ≤
      4 * generalizedCrossDistance (rowAffineRestriction g T₀ U) := by
  have htail : rowAffineLocalTail g T₀ U =
      highRankTail (fun X ↦ ((rowAffineRestriction g T₀ U X : Sign) : ℝ)) := by
    unfold rowAffineLocalTail rowAffineLocalRealRestriction
    congr 1
  rw [htail]
  exact highRankTail_le_four_mul_generalizedCrossDistance
    (rowAffineRestriction g T₀ U)

/-- Lower bound complementing `avg_generalizedCrossDistance_injectiveTwoRowRestriction_le`: the
average slice distance to the generalized crosses is at least `twoRowDetectionAlpha p / 4` times
the high-rank tail of `g`. -/
theorem twoRowDetectionAlpha_div_four_mul_highRankTail_le_avg_distance
    {p q : ℕ} (g : MatrixSpace p q → Sign) (hp : 2 ≤ p) :
    twoRowDetectionAlpha p / 4 * highRankTail (fun T ↦ (g T : ℝ)) ≤
      Probability.avg (fun U : InjectiveTwoRowMap p ↦
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          generalizedCrossDistance (rowAffineRestriction g T₀ U.1))) := by
  let : Nonempty (InjectiveTwoRowMap p) := nonempty_injectiveTwoRowMap p hp
  have htailLower :
      twoRowDetectionAlpha p * highRankTail (fun T ↦ (g T : ℝ)) ≤
        Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦ rowAffineLocalTail g T₀ U.1)) := by
    exact twoRowDetectionAlpha_mul_highRankTail_le_avg
      (fun T ↦ (g T : ℝ)) hp
  have hlocalUpper :
      Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦ rowAffineLocalTail g T₀ U.1)) ≤
        4 * Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦
            generalizedCrossDistance (rowAffineRestriction g T₀ U.1))) := by
    calc
      Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦ rowAffineLocalTail g T₀ U.1)) ≤
        Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦
            4 * generalizedCrossDistance (rowAffineRestriction g T₀ U.1))) := by
          apply Probability.avg_le_avg
          intro U
          apply Probability.avg_le_avg
          intro T₀
          exact rowAffineLocalTail_le_four_mul_generalizedCrossDistance g T₀ U.1
      _ = 4 * Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦
            generalizedCrossDistance (rowAffineRestriction g T₀ U.1))) := by
        simp_rw [Probability.avg_mul_left]
  have hfour := htailLower.trans hlocalUpper
  rw [show twoRowDetectionAlpha p / 4 * highRankTail (fun T ↦ (g T : ℝ)) =
      (twoRowDetectionAlpha p * highRankTail (fun T ↦ (g T : ℝ))) / 4 by ring]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  simpa [mul_comm] using hfour

end
end Grassmann.BilinearForms
