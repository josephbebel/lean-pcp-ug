import Grassmann.Pseudorandom.FourWise.FourierExpansion

/-!
# Four-source delta Fubini

Before equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), four Fourier sums over frequencies `ℓ ∈ L` appear whose
coefficients are themselves sums over source indices `s` with a given transported frequency
`freq s = ℓ`. This file proves the finite Fubini identities that replace the sum over
`(ℓ₁, …, ℓ₄)` subject to `ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄ = 0` by a sum over the sources subject to
`freq₁ s₁ + … + freq₄ s₄ = 0`, and the two-source variant used in equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators

universe u v

/-- The fiber sum `∑_{s : freq s = ℓ} c s · phase s` of a weighted source family over the
frequency `ℓ = liveFreq`. -/
noncomputable def deltaFiberWeight
    {S : Type u} {L : Type v} [Fintype S] [DecidableEq L]
    (c phase : S → ℝ) (freq : S → L) (liveFreq : L) : ℝ :=
  ∑ source : S,
    if freq source = liveFreq then c source * phase source else 0

/-- Fubini for one fiber:
`∑_ℓ deltaFiberWeight c phase freq ℓ · g ℓ = ∑_s c s · phase s · g (freq s)`. -/
theorem sum_deltaFiberWeight_mul
    {S : Type u} {L : Type v} [Fintype S] [Fintype L] [DecidableEq L]
    (c phase : S → ℝ) (freq : S → L) (g : L → ℝ) :
    (∑ liveFreq : L, deltaFiberWeight c phase freq liveFreq * g liveFreq) =
      ∑ source : S, c source * phase source * g (freq source) := by
  classical
  unfold deltaFiberWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro source _
  rw [Finset.sum_eq_single (freq source)]
  · rw [ite_eq_left rfl]
  · intro liveFreq _ hne
    rw [ite_eq_right (Ne.symm hne), zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ (freq source)))

/-- The product of four independent transported-frequency fibers is the
single fiber weight on the product source and product frequency. -/
theorem deltaFiberWeight_product_four
    {S1 S2 S3 S4 : Type u} {L : Type v}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [Fintype L] [DecidableEq L]
    (c1 phase1 : S1 → ℝ) (freq1 : S1 → L)
    (c2 phase2 : S2 → ℝ) (freq2 : S2 → L)
    (c3 phase3 : S3 → ℝ) (freq3 : S3 → L)
    (c4 phase4 : S4 → ℝ) (freq4 : S4 → L)
    (live1 live2 live3 live4 : L) :
    deltaFiberWeight c1 phase1 freq1 live1 *
          deltaFiberWeight c2 phase2 freq2 live2 *
        deltaFiberWeight c3 phase3 freq3 live3 *
          deltaFiberWeight c4 phase4 freq4 live4 =
      deltaFiberWeight
        (fun source : S1 × S4 × S3 × S2 =>
          c1 source.1 * c4 source.2.1 * c3 source.2.2.1 * c2 source.2.2.2)
        (fun source : S1 × S4 × S3 × S2 =>
          phase1 source.1 * phase4 source.2.1 *
            phase3 source.2.2.1 * phase2 source.2.2.2)
        (fun source : S1 × S4 × S3 × S2 =>
          (freq1 source.1, freq2 source.2.2.2,
            freq3 source.2.2.1, freq4 source.2.1))
        (live1, live2, live3, live4) := by
  classical
  unfold deltaFiberWeight
  simp only [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro source1 _
  apply Finset.sum_congr rfl
  intro source4 _
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro source3 _
  apply Finset.sum_congr rfl
  intro source2 _
  simp only [Prod.mk.injEq]
  by_cases h1 : freq1 source1 = live1
  all_goals by_cases h2 : freq2 source2 = live2
  all_goals by_cases h3 : freq3 source3 = live3
  all_goals by_cases h4 : freq4 source4 = live4
  all_goals simp_all
  all_goals ring

/-- Summing the product of four fiber weights over all `(ℓ₁, ℓ₂, ℓ₃, ℓ₄)` with
`ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄ = 0` equals summing the product of the four source weights over all sources
with `freq₁ s₁ + freq₂ s₂ + freq₃ s₃ + freq₄ s₄ = 0`. This is the reindexing between the
Fourier diagonal at fixed static coordinates and the source kernel of equation (29). -/
theorem sum_four_deltaFiberWeight_indicator_eq
    {S1 S2 S3 S4 : Type u} {L : Type v}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [Fintype L] [DecidableEq L] [AddCommGroup L]
    (c1 phase1 : S1 → ℝ) (freq1 : S1 → L)
    (c2 phase2 : S2 → ℝ) (freq2 : S2 → L)
    (c3 phase3 : S3 → ℝ) (freq3 : S3 → L)
    (c4 phase4 : S4 → ℝ) (freq4 : S4 → L) :
    (∑ live1 : L, ∑ live2 : L, ∑ live3 : L, ∑ live4 : L,
      deltaFiberWeight c1 phase1 freq1 live1 *
          deltaFiberWeight c2 phase2 freq2 live2 *
        deltaFiberWeight c3 phase3 freq3 live3 *
          deltaFiberWeight c4 phase4 freq4 live4 *
        (if live1 + live2 + live3 + live4 = 0 then 1 else 0)) =
      ∑ source1 : S1, ∑ source4 : S4, ∑ source3 : S3,
        ∑ source2 : S2,
          c1 source1 * phase1 source1 *
              (c2 source2 * phase2 source2) *
            (c3 source3 * phase3 source3) *
              (c4 source4 * phase4 source4) *
            (if freq1 source1 + freq2 source2 + freq3 source3 +
                freq4 source4 = 0 then 1 else 0) := by
  classical
  let jointCoeff : S1 × S4 × S3 × S2 → ℝ := fun source =>
    c1 source.1 * c4 source.2.1 * c3 source.2.2.1 * c2 source.2.2.2
  let jointPhase : S1 × S4 × S3 × S2 → ℝ := fun source =>
    phase1 source.1 * phase4 source.2.1 *
      phase3 source.2.2.1 * phase2 source.2.2.2
  let jointFreq : S1 × S4 × S3 × S2 → L × L × L × L :=
    fun source =>
      (freq1 source.1, freq2 source.2.2.2,
        freq3 source.2.2.1, freq4 source.2.1)
  let zeroIndicator : L × L × L × L → ℝ := fun live =>
    if live.1 + live.2.1 + live.2.2.1 + live.2.2.2 = 0 then 1 else 0
  calc
    _ = ∑ live : L × L × L × L,
        deltaFiberWeight jointCoeff jointPhase jointFreq live *
          zeroIndicator live := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro live1 _
      apply Finset.sum_congr rfl
      intro live2 _
      apply Finset.sum_congr rfl
      intro live3 _
      apply Finset.sum_congr rfl
      intro live4 _
      rw [← deltaFiberWeight_product_four c1 phase1 freq1 c2 phase2 freq2
        c3 phase3 freq3 c4 phase4 freq4]
    _ = ∑ source : S1 × S4 × S3 × S2,
        jointCoeff source * jointPhase source *
          zeroIndicator (jointFreq source) := by
      exact sum_deltaFiberWeight_mul jointCoeff jointPhase jointFreq zeroIndicator
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro source1 _
      apply Finset.sum_congr rfl
      intro source4 _
      apply Finset.sum_congr rfl
      intro source3 _
      apply Finset.sum_congr rfl
      intro source2 _
      unfold jointCoeff jointPhase jointFreq zeroIndicator
      ring

/-- The fiber sum `∑_{s : freq s = ℓ} amplitude s` over the frequency `ℓ = liveFreq`;
`deltaFiberWeight` with the phase absorbed into the amplitude. -/
noncomputable def deltaFiberValue
    {S : Type u} {L : Type v} [Fintype S] [DecidableEq L]
    (amplitude : S → ℝ) (freq : S → L) (liveFreq : L) : ℝ :=
  ∑ source : S, if freq source = liveFreq then amplitude source else 0

/-- Fubini for one fiber:
`∑_ℓ deltaFiberValue amplitude freq ℓ · g ℓ = ∑_s amplitude s · g (freq s)`. -/
theorem sum_deltaFiberValue_mul
    {S : Type u} {L : Type v} [Fintype S] [Fintype L] [DecidableEq L]
    (amplitude : S → ℝ) (freq : S → L) (g : L → ℝ) :
    (∑ liveFreq : L, deltaFiberValue amplitude freq liveFreq * g liveFreq) =
      ∑ source : S, amplitude source * g (freq source) := by
  have h := sum_deltaFiberWeight_mul amplitude (fun _ => 1) freq g
  simpa [deltaFiberValue, deltaFiberWeight] using h

/-- Two-source form of the delta Fubini identity: in the sum over `(ℓ₁, ℓ₂, ℓ₃, ℓ₄)` with
`ℓ₄ + ℓ₃ + ℓ₂ + ℓ₁ = 0`, the two outer fiber values for `ℓ₁` and `ℓ₄` are expanded into sums over
their sources while `ℓ₂, ℓ₃` stay free. This is the Fubini step of equation (30), where `M₁` and
`M₄` are expanded in their source variables and the `M₂`, `M₃` Fourier frequencies remain free. -/
theorem sum_two_deltaFiberValue_indicator_eq
    {S1 S4 : Type u} {L : Type v}
    [Fintype S1] [Fintype S4] [Fintype L] [DecidableEq L] [AddCommGroup L]
    (amplitude1 : S1 → ℝ) (freq1 : S1 → L)
    (amplitude4 : S4 → ℝ) (freq4 : S4 → L)
    (middle2 middle3 : L → ℝ) :
    (∑ live3 : L, ∑ live2 : L, ∑ live1 : L, ∑ live4 : L,
      deltaFiberValue amplitude4 freq4 live4 * middle3 live3 * middle2 live2 *
          deltaFiberValue amplitude1 freq1 live1 *
        (if live4 + live3 + live2 + live1 = 0 then 1 else 0)) =
      ∑ source4 : S4, ∑ source1 : S1, ∑ live3 : L, ∑ live2 : L,
        amplitude4 source4 * middle3 live3 * middle2 live2 * amplitude1 source1 *
          (if freq4 source4 + live3 + live2 + freq1 source1 = 0 then 1 else 0) := by
  classical
  calc
    _ = ∑ live3 : L, ∑ live2 : L, ∑ live1 : L, ∑ source4 : S4,
        amplitude4 source4 *
          (middle3 live3 * middle2 live2 *
            deltaFiberValue amplitude1 freq1 live1 *
              (if freq4 source4 + live3 + live2 + live1 = 0 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro live3 _
      apply Finset.sum_congr rfl
      intro live2 _
      apply Finset.sum_congr rfl
      intro live1 _
      rw [show (∑ live4 : L,
          deltaFiberValue amplitude4 freq4 live4 * middle3 live3 * middle2 live2 *
              deltaFiberValue amplitude1 freq1 live1 *
            (if live4 + live3 + live2 + live1 = 0 then 1 else 0)) =
          ∑ live4 : L, deltaFiberValue amplitude4 freq4 live4 *
            (middle3 live3 * middle2 live2 *
              deltaFiberValue amplitude1 freq1 live1 *
                (if live4 + live3 + live2 + live1 = 0 then 1 else 0)) by
        apply Finset.sum_congr rfl
        intro live4 _
        ring]
      exact sum_deltaFiberValue_mul amplitude4 freq4 _
    _ = ∑ source4 : S4, ∑ live3 : L, ∑ live2 : L, ∑ live1 : L,
        amplitude4 source4 *
          (middle3 live3 * middle2 live2 *
            deltaFiberValue amplitude1 freq1 live1 *
              (if freq4 source4 + live3 + live2 + live1 = 0 then 1 else 0)) := by
      calc
        _ = ∑ live3 : L, ∑ live2 : L, ∑ source4 : S4, ∑ live1 : L,
            amplitude4 source4 *
              (middle3 live3 * middle2 live2 *
                deltaFiberValue amplitude1 freq1 live1 *
                  (if freq4 source4 + live3 + live2 + live1 = 0
                    then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro live3 _
          apply Finset.sum_congr rfl
          intro live2 _
          rw [Finset.sum_comm]
        _ = ∑ live3 : L, ∑ source4 : S4, ∑ live2 : L, ∑ live1 : L,
            amplitude4 source4 *
              (middle3 live3 * middle2 live2 *
                deltaFiberValue amplitude1 freq1 live1 *
                  (if freq4 source4 + live3 + live2 + live1 = 0
                    then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro live3 _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = ∑ source4 : S4, ∑ live3 : L, ∑ live2 : L, ∑ source1 : S1,
        amplitude4 source4 *
          (middle3 live3 * middle2 live2 * amplitude1 source1 *
            (if freq4 source4 + live3 + live2 + freq1 source1 = 0 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro source4 _
      apply Finset.sum_congr rfl
      intro live3 _
      apply Finset.sum_congr rfl
      intro live2 _
      rw [show (∑ live1 : L,
          amplitude4 source4 *
            (middle3 live3 * middle2 live2 *
              deltaFiberValue amplitude1 freq1 live1 *
                (if freq4 source4 + live3 + live2 + live1 = 0 then 1 else 0))) =
          amplitude4 source4 * middle3 live3 * middle2 live2 *
            ∑ live1 : L, deltaFiberValue amplitude1 freq1 live1 *
              (if freq4 source4 + live3 + live2 + live1 = 0 then 1 else 0) by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro live1 _
        ring]
      rw [sum_deltaFiberValue_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro source1 _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro source4 _
      calc
        _ = ∑ live3 : L, ∑ source1 : S1, ∑ live2 : L,
            amplitude4 source4 * middle3 live3 * middle2 live2 *
                amplitude1 source1 *
              (if freq4 source4 + live3 + live2 + freq1 source1 = 0
                then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro live3 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro source1 _
          apply Finset.sum_congr rfl
          intro live2 _
          ring
        _ = _ := by rw [Finset.sum_comm]

/-- `sum_four_deltaFiberWeight_indicator_eq` for `deltaFiberValue`, with each phase absorbed into
its amplitude. -/
theorem sum_four_deltaFiberValue_indicator_eq
    {S1 S2 S3 S4 : Type u} {L : Type v}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [Fintype L] [DecidableEq L] [AddCommGroup L]
    (amplitude1 : S1 → ℝ) (freq1 : S1 → L)
    (amplitude2 : S2 → ℝ) (freq2 : S2 → L)
    (amplitude3 : S3 → ℝ) (freq3 : S3 → L)
    (amplitude4 : S4 → ℝ) (freq4 : S4 → L) :
    (∑ live1 : L, ∑ live2 : L, ∑ live3 : L, ∑ live4 : L,
      deltaFiberValue amplitude1 freq1 live1 *
          deltaFiberValue amplitude2 freq2 live2 *
        deltaFiberValue amplitude3 freq3 live3 *
          deltaFiberValue amplitude4 freq4 live4 *
        (if live1 + live2 + live3 + live4 = 0 then 1 else 0)) =
      ∑ source1 : S1, ∑ source4 : S4, ∑ source3 : S3,
        ∑ source2 : S2,
          amplitude1 source1 * amplitude2 source2 * amplitude3 source3 *
              amplitude4 source4 *
            (if freq1 source1 + freq2 source2 + freq3 source3 +
                freq4 source4 = 0 then 1 else 0) := by
  have h := sum_four_deltaFiberWeight_indicator_eq
    amplitude1 (fun _ => 1) freq1 amplitude2 (fun _ => 1) freq2
    amplitude3 (fun _ => 1) freq3 amplitude4 (fun _ => 1) freq4
  simpa [deltaFiberValue, deltaFiberWeight] using h

end Grassmann.Pseudorandom
