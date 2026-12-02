import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicWolff
import UniqueGames.ConstantRegime.Coordinates.TailBasis.ScaledCubeWolff

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffWolffReduction

Fixed-`γ` cubic reduction at the Wolff-aligned smoothing parameter

`γ = 1 - mooPaperWolffEta q`.

The recursive Wolff route closes the scaled tail-basis cube theorem exactly at this smoothing
parameter. This file derives the averaged coefficient-cube theorem for the
actual Gaussian-label coefficients at that fixed `γ`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

theorem sum_longCodePaperCoordinateWolffScaledFourierMass_le_lowDegreeInfluence
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1)) :
    (∑ a : LongCodePaperGaussianLabel q,
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then
            Complex.normSq
              ((((mooPaperWolffEta q : ℝ) : ℂ) *
                longCodeFourierCoeffReal (q := q) (R := R + 1) h
                  (longCodePointInsertAt (q := q) k a.1 β)))
          else
            0)
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k := by
  classical
  let G : LongCodeValue q → ℝ := fun b =>
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then
        Complex.normSq
          ((((mooPaperWolffEta q : ℝ) : ℂ) *
            longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k b β)))
      else
        0
  have hsub :
      (∑ a : LongCodePaperGaussianLabel q,
          ∑ β : LongCodePoint q R,
            if longCodeDegree (q := q) β < d then
              Complex.normSq
                ((((mooPaperWolffEta q : ℝ) : ℂ) *
                  longCodeFourierCoeffReal (q := q) (R := R + 1) h
                    (longCodePointInsertAt (q := q) k a.1 β)))
            else
              0)
        =
      ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0), G b := by
    symm
    simpa [G] using
      (Finset.sum_subtype
        (s := Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
        (h := by
          intro b
          simp)
        (f := G))
  have hscale_le_one :
      Complex.normSq (((mooPaperWolffEta q : ℝ) : ℂ)) ≤ 1 := by
    have hη0 : 0 ≤ mooPaperWolffEta q := le_of_lt (mooPaperWolffEta_pos q)
    have hη1 : mooPaperWolffEta q ≤ 1 := mooPaperWolffEta_le_one q
    simp [Complex.normSq]
    nlinarith
  have hpointwise :
      ∀ b : LongCodeValue q,
        b ≠ 0 →
        G b
          ≤
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0 := by
    intro b hb
    unfold G
    refine Finset.sum_le_sum ?_
    intro β hβ
    by_cases hdeg : longCodeDegree (q := q) β < d
    · have hdeg' :
          longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β)
            ≤ d := by
        rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
        exact Nat.succ_le_of_lt hdeg
      calc
        (if longCodeDegree (q := q) β < d then
            Complex.normSq
              ((((mooPaperWolffEta q : ℝ) : ℂ) *
                longCodeFourierCoeffReal (q := q) (R := R + 1) h
                  (longCodePointInsertAt (q := q) k b β)))
          else
            0)
          =
        Complex.normSq
          ((((mooPaperWolffEta q : ℝ) : ℂ) *
            longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k b β))) := by
              simp [hdeg]
        _ =
        Complex.normSq (((mooPaperWolffEta q : ℝ) : ℂ)) *
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k b β)) := by
              simp [Complex.normSq_mul]
        _ ≤
        1 *
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k b β)) := by
              exact
                mul_le_mul_of_nonneg_right hscale_le_one
                  (Complex.normSq_nonneg _)
        _ =
        Complex.normSq
          (longCodeFourierCoeffReal (q := q) (R := R + 1) h
            (longCodePointInsertAt (q := q) k b β)) := by
              ring
        _ =
        (if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0) := by
              rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
              simp [Nat.succ_le_of_lt hdeg]
    · have hdeg' :
          ¬ longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β)
            ≤ d := by
        intro hle
        rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β] at hle
        exact hdeg (Nat.lt_of_succ_le hle)
      rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
      simp [hdeg]
  have hinfl_eq :
      longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k
        =
      ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0),
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q)
                (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0 := by
    unfold longCodeLowDegreeInfluence
    rw [show
      ∑ α ∈ Finset.univ.filter
        (fun α : LongCodePoint q (R + 1) =>
          α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d),
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
      =
      ∑ α : LongCodePoint q (R + 1),
        if α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
        else
          0 by
        simpa [Finset.mem_univ] using
          (Finset.sum_filter
            (s := (Finset.univ : Finset (LongCodePoint q (R + 1))))
            (p := fun α : LongCodePoint q (R + 1) =>
              α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
            (f := fun α : LongCodePoint q (R + 1) =>
              Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)))]
    rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
      (fun α : LongCodePoint q (R + 1) =>
        if α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
        else
          0)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b hb
    by_cases hb0 : b ≠ 0
    · simp [hb0, longCodePointInsertAt_apply_self]
    · simp [hb0, longCodePointInsertAt_apply_self]
  calc
    (∑ a : LongCodePaperGaussianLabel q,
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then
            Complex.normSq
              ((((mooPaperWolffEta q : ℝ) : ℂ) *
                longCodeFourierCoeffReal (q := q) (R := R + 1) h
                  (longCodePointInsertAt (q := q) k a.1 β)))
          else
            0)
      =
    ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0), G b := hsub
    _ ≤
    (∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0),
      ∑ β : LongCodePoint q R,
        if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k b β))
        else
          0) := by
            refine Finset.sum_le_sum ?_
            intro b hb
            exact hpointwise b ((Finset.mem_filter.mp hb).2)
    _ =
    longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k := hinfl_eq.symm

theorem sum_longCodePaperCoordinateFourierMass_le_lowDegreeInfluence
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1)) :
    (∑ a : LongCodePaperGaussianLabel q,
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k a.1 β))
          else
            0)
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k := by
  classical
  let G : LongCodeValue q → ℝ := fun b =>
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then
        Complex.normSq
          (longCodeFourierCoeffReal (q := q) (R := R + 1) h
            (longCodePointInsertAt (q := q) k b β))
      else
        0
  have hsub :
      (∑ a : LongCodePaperGaussianLabel q,
          ∑ β : LongCodePoint q R,
            if longCodeDegree (q := q) β < d then
              Complex.normSq
                (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                  (longCodePointInsertAt (q := q) k a.1 β))
            else
              0)
        =
      ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0), G b := by
    symm
    simpa [G] using
      (Finset.sum_subtype
        (s := Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
        (h := by
          intro b
          simp)
        (f := G))
  have hpointwise :
      ∀ b : LongCodeValue q,
        b ≠ 0 →
        G b
          ≤
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0 := by
    intro b hb
    unfold G
    refine Finset.sum_le_sum ?_
    intro β hβ
    by_cases hdeg : longCodeDegree (q := q) β < d
    · rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
      simp [hdeg, Nat.succ_le_of_lt hdeg]
    · have hdeg' :
          ¬ longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β)
            ≤ d := by
        intro hle
        rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β] at hle
        exact hdeg (Nat.lt_of_succ_le hle)
      rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
      simp [hdeg]
  have hinfl_eq :
      longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k
        =
      ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0),
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q)
                (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0 := by
    unfold longCodeLowDegreeInfluence
    rw [show
      ∑ α ∈ Finset.univ.filter
        (fun α : LongCodePoint q (R + 1) =>
          α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d),
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
      =
      ∑ α : LongCodePoint q (R + 1),
        if α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
        else
          0 by
        simpa [Finset.mem_univ] using
          (Finset.sum_filter
            (s := (Finset.univ : Finset (LongCodePoint q (R + 1))))
            (p := fun α : LongCodePoint q (R + 1) =>
              α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
            (f := fun α : LongCodePoint q (R + 1) =>
              Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)))]
    rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
      (fun α : LongCodePoint q (R + 1) =>
        if α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
        else
          0)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b hb
    by_cases hb0 : b ≠ 0
    · simp [hb0, longCodePointInsertAt_apply_self]
    · simp [hb0, longCodePointInsertAt_apply_self]
  calc
    (∑ a : LongCodePaperGaussianLabel q,
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k a.1 β))
          else
            0)
      =
    ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0), G b := hsub
    _ ≤
    (∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0),
      ∑ β : LongCodePoint q R,
        if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k b β))
        else
          0) := by
            refine Finset.sum_le_sum ?_
            intro b hb
            exact hpointwise b ((Finset.mem_filter.mp hb).2)
    _ =
    longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k := hinfl_eq.symm

/-- Fixed-`γ` averaged coefficient-cube theorem at the Wolff-aligned smoothing parameter
`γ = 1 - mooPaperWolffEta q`. -/
def MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, ∀ τ : ℝ,
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        ∃ C : ℝ, ∃ m2 : LongCodePaperGaussianLabel q → ℝ,
          0 ≤ C ∧
          (∀ a, 0 ≤ m2 a) ∧
          let μx : Measure (LongCodePoint q R) :=
            Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q R))
          let μz : Measure (Fin (longCodePaperGaussianDim q R) → ℝ) :=
            Gaussian.gaussianPi (longCodePaperGaussianDim q R)
          let μ := μx.prod μz
          (∀ a : LongCodePaperGaussianLabel q,
            MemLp
              (fun p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ) =>
                longCodePaperCoordinateGaussianLabelCoeffC
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h a p.1 p.2)
              3
              μ) ∧
          (∀ a : LongCodePaperGaussianLabel q,
            ∫ p : LongCodePoint q R × (Fin (longCodePaperGaussianDim q R) → ℝ),
                ‖longCodePaperCoordinateGaussianLabelCoeffC
                    (q := q) (R := R) (mooPaperWolffGamma q) d i h a p.1 p.2‖ ^ (3 : ℝ)
              ∂μ
              ≤
            C * (m2 a) ^ (3 / 2 : ℝ)) ∧
          (Real.sqrt q + 2) * (C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ))
            ≤
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma_recursive
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hR0 : R ≠ 0 := NeZero.ne R
  cases' Nat.exists_eq_succ_of_ne_zero hR0 with S hR
  subst hR
  let η : ℝ := mooPaperWolffEta q
  let C : ℝ := η ^ (3 : ℕ) * (η⁻¹ : ℝ) ^ (3 * d : ℕ)
  let m2 : LongCodePaperGaussianLabel q → ℝ := fun a =>
    ∑ β : LongCodePoint q S,
      if longCodeDegree (q := q) β < d then
        Complex.normSq
          (longCodeFourierCoeffReal (q := q) (R := S + 1) h
            (longCodePointInsertAt (q := q) i a.1 β))
      else
        0
  refine ⟨C, m2, ?_, ?_, ?_, ?_, ?_⟩
  · have hηpos : 0 < η := mooPaperWolffEta_pos q
    dsimp [C, η]
    positivity
  · intro a
    dsimp [m2]
    exact Finset.sum_nonneg fun β _ => by split_ifs <;> simp [Complex.normSq_nonneg]
  ·
    let μx : Measure (LongCodePoint q (S + 1)) :=
      Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (S + 1)))
    let μz : Measure (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) :=
      Gaussian.gaussianPi (longCodePaperGaussianDim q (S + 1))
    let μ : Measure (LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ)) :=
      μx.prod μz
    intro a
    let c : LongCodePoint q S → ℂ := fun β =>
      longCodeFourierCoeffReal (q := q) (R := S + 1) h
        (longCodePointInsertAt (q := q) i a.1 β)
    let F :
        LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) → ℂ := fun p =>
      longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i
        (fun β =>
          (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
        p.1 p.2
    have hcoeff_eq :
        ∀ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := S + 1) (mooPaperWolffGamma q) d i h a p.1 p.2
            =
          (((η : ℝ) : ℂ) * F p) := by
      intro p
      rcases p with ⟨x, z⟩
      simpa [η, c, F, longCodePaperCoordinateTailBasisSumC, mul_assoc, mul_left_comm, mul_comm]
        using
          longCodePaperCoordinateGaussianLabelCoeffC_eq_wolffEta_mul_scaledFourierTailBasisSum
            (q := q) (R := S) d i h a x z
    have hmemF :
        MemLp F 3 μ := by
      simpa [μx, μz, μ, F] using
        (mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundWolff_recursive (q := q)
          (d := d) i c).1
    have hmemCoeff :
        MemLp (fun p => (((η : ℝ) : ℂ) * F p)) 3 μ := by
      simpa using hmemF.const_mul (((η : ℝ) : ℂ))
    convert hmemCoeff using 1
    funext p
    exact hcoeff_eq p
  ·
    let μx : Measure (LongCodePoint q (S + 1)) :=
      Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (S + 1)))
    let μz : Measure (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) :=
      Gaussian.gaussianPi (longCodePaperGaussianDim q (S + 1))
    let μ : Measure (LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ)) :=
      μx.prod μz
    intro a
    let c : LongCodePoint q S → ℂ := fun β =>
      longCodeFourierCoeffReal (q := q) (R := S + 1) h
        (longCodePointInsertAt (q := q) i a.1 β)
    let F :
        LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) → ℂ := fun p =>
      longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i
        (fun β =>
          (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
        p.1 p.2
    have hcoeff_eq :
        ∀ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := S + 1) (mooPaperWolffGamma q) d i h a p.1 p.2
            =
          (((η : ℝ) : ℂ) * F p) := by
      intro p
      rcases p with ⟨x, z⟩
      simpa [η, c, F, longCodePaperCoordinateTailBasisSumC, mul_assoc, mul_left_comm, mul_comm]
        using
          longCodePaperCoordinateGaussianLabelCoeffC_eq_wolffEta_mul_scaledFourierTailBasisSum
            (q := q) (R := S) d i h a x z
    have hint_eq :
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖longCodePaperCoordinateGaussianLabelCoeffC
                (q := q) (R := S + 1) (mooPaperWolffGamma q) d i h a p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
          =
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖(((η : ℝ) : ℂ) * F p)‖ ^ (3 : ℝ)
          ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards with p
      rw [hcoeff_eq p]
    have hscaled :=
      (mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundWolff_recursive (q := q)
        (d := d) i c).2
    have hη0 : 0 ≤ η := le_of_lt (mooPaperWolffEta_pos q)
    have hm2_nonneg : 0 ≤ m2 a := by
      dsimp [m2]
      exact Finset.sum_nonneg fun β _ => by split_ifs <;> simp [Complex.normSq_nonneg]
    have hη_cube :
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖(((η : ℝ) : ℂ) * F p)‖ ^ (3 : ℝ)
          ∂μ
          =
        η ^ (3 : ℕ) *
          ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖F p‖ ^ (3 : ℝ)
          ∂μ := by
      calc
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖(((η : ℝ) : ℂ) * F p)‖ ^ (3 : ℝ)
          ∂μ
          =
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            (η ^ (3 : ℕ)) * ‖F p‖ ^ (3 : ℝ)
          ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards with p
            have hηnorm : ‖(((η : ℝ) : ℂ))‖ = η := by
              simp [Real.norm_of_nonneg hη0]
            calc
              ‖(((η : ℝ) : ℂ) * F p)‖ ^ (3 : ℝ)
                  = (|η| * ‖F p‖) ^ (3 : ℝ) := by
                      simp
              _ = (η * ‖F p‖) ^ (3 : ℝ) := by
                    rw [abs_of_nonneg hη0]
              _ = η ^ (3 : ℝ) * ‖F p‖ ^ (3 : ℝ) := by
                    rw [Real.mul_rpow hη0 (norm_nonneg _)]
              _ = (η ^ (3 : ℕ)) * ‖F p‖ ^ (3 : ℝ) := by
                    simp
        _ =
        η ^ (3 : ℕ) *
          ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖F p‖ ^ (3 : ℝ)
          ∂μ := by
            rw [MeasureTheory.integral_const_mul]
    rw [hint_eq]
    calc
      ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          ‖(((η : ℝ) : ℂ) * F p)‖ ^ (3 : ℝ)
        ∂μ
        =
      η ^ (3 : ℕ) *
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          ‖F p‖ ^ (3 : ℝ)
        ∂μ := hη_cube
      _ =
      η ^ (3 : ℕ) *
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i
              (fun β =>
                (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              p.1 p.2‖ ^ (3 : ℝ)
        ∂μ := by rfl
      _ ≤
      η ^ (3 : ℕ) *
        ((η⁻¹ : ℝ) ^ (3 * d : ℕ) * (m2 a) ^ (3 / 2 : ℝ)) := by
            have hscaled' :
                ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
                    ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i
                        (fun β =>
                          (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                        p.1 p.2‖ ^ (3 : ℝ)
                  ∂μ
                  ≤
                (η⁻¹ : ℝ) ^ (3 * d : ℕ) * (m2 a) ^ (3 / 2 : ℝ) := by
              simpa [μx, μz, μ, c, m2, η] using hscaled
            exact mul_le_mul_of_nonneg_left hscaled' (by positivity)
      _ = C * (m2 a) ^ (3 / 2 : ℝ) := by
            unfold C
            ring
  ·
    have hsum_m2 :
        ∑ a : LongCodePaperGaussianLabel q, m2 a
          ≤
        longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i := by
      simpa [m2] using
        sum_longCodePaperCoordinateFourierMass_le_lowDegreeInfluence
          (q := q) (R := S) d i h
    have hm2_nonneg :
        0 ≤ ∑ a : LongCodePaperGaussianLabel q, m2 a := by
      exact Finset.sum_nonneg fun a _ => by
        exact show 0 ≤ m2 a by
          unfold m2
          exact Finset.sum_nonneg fun β _ => by
            split_ifs <;> simp [Complex.normSq_nonneg]
    have hinf_nonneg :
        0 ≤ longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i := by
      unfold longCodeLowDegreeInfluence
      exact Finset.sum_nonneg fun α _ => Complex.normSq_nonneg _
    have hrpow :
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ)
          ≤
        (longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i) ^ (3 / 2 : ℝ) := by
      exact Real.rpow_le_rpow hm2_nonneg hsum_m2 (by norm_num)
    have hsqrt_ge_one : 1 ≤ Real.sqrt q := by
      have hq1 : (1 : ℝ) ≤ q := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_neZero q)
      have hsq : (Real.sqrt q) ^ (2 : ℕ) = q := by
        simp [pow_two]
      have hsqrt_nonneg : 0 ≤ Real.sqrt q := by positivity
      nlinarith
    have hsqrt_le :
        Real.sqrt q + 2 ≤ ((η⁻¹ : ℝ) ^ (3 : ℕ)) := by
      have haux : Real.sqrt q + 2 ≤ 8 * Real.sqrt q := by
        nlinarith
      calc
        Real.sqrt q + 2 ≤ 8 * Real.sqrt q := haux
        _ = ((η⁻¹ : ℝ) ^ (3 : ℕ)) := by
              rw [mooPaperWolffEta_inv_cube]
    have hηpos : 0 < η := mooPaperWolffEta_pos q
    have hpref :
        (Real.sqrt q + 2) * C ≤ (8 * Real.sqrt q) ^ d := by
      have hη3_nonneg : 0 ≤ η ^ (3 : ℕ) := by positivity
      calc
        (Real.sqrt q + 2) * C
          = ((Real.sqrt q + 2) * η ^ (3 : ℕ)) * (η⁻¹ : ℝ) ^ (3 * d : ℕ) := by
              unfold C
              ring
        _ ≤ (((η⁻¹ : ℝ) ^ (3 : ℕ)) * η ^ (3 : ℕ)) * (η⁻¹ : ℝ) ^ (3 * d : ℕ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right hsqrt_le hη3_nonneg
        _ = (η⁻¹ : ℝ) ^ (3 * d : ℕ) := by
              have hcancel : ((η⁻¹ : ℝ) ^ (3 : ℕ)) * η ^ (3 : ℕ) = 1 := by
                rw [← mul_pow]
                field_simp [hηpos.ne']
              rw [hcancel, one_mul]
        _ = (8 * Real.sqrt q) ^ d := by
              have hpow :
                  (η⁻¹ : ℝ) ^ (3 * d : ℕ) = (((η⁻¹ : ℝ) ^ (3 : ℕ)) ^ d) := by
                rw [pow_mul]
              rw [hpow, mooPaperWolffEta_inv_cube]
    calc
      (Real.sqrt q + 2) * (C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ))
        =
      ((Real.sqrt q + 2) * C) *
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by ring
      _ ≤
      ((8 * Real.sqrt q) ^ d) *
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right hpref (by positivity)
      _ ≤
      ((8 * Real.sqrt q) ^ d) *
        (longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i ^ (3 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hrpow (by positivity)

end

end UniqueGames.ConstantRegime
