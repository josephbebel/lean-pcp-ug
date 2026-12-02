import Probability.Average.Basic
import Probability.Average.Fubini
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.SourceMass.RStaticRowPullback

/-!
# The signed common-R partial-Fourier diagonal

The first three equation-(26) row coefficients share the literal `R`
background.  This file keeps their K coefficients intact, regards them as
partial coefficients of the proved `K_s ⊕ R` pullbacks, and performs only the
complete common-`R` average.  Character orthogonality gives the exact signed
zero-sum R-frequency diagonal used between equations (29) and (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

namespace MainTheorem.Eq30

local instance jointRPartialFourierDecidableEq
    {K R : Type*} [DecidableEq K] [DecidableEq R] :
    DecidableEq (K ⊕ R) :=
  instDecidableEqSum

/-- Fubini for a partial Fourier coefficient when the live coordinates occur
before the shared coordinates in the full carrier. -/
theorem liveFirstPartialFourierCoeff_fourierCoeff
    {S L V : Type*}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (L ⊕ S) V → ℝ)
    (staticFrequency : S → V) (liveFrequency : L → V) :
    fourierCoeff B
        (fun static : HVertex S V =>
          fourierCoeff B
            (fun live : HVertex L V => G (Sum.elim live static))
            liveFrequency)
        staticFrequency =
      fourierCoeff B G (Sum.elim liveFrequency staticFrequency) := by
  classical
  unfold fourierCoeff
  calc
    Probability.avg (fun static : HVertex S V =>
        Probability.avg (fun live : HVertex L V =>
          G (Sum.elim live static) * hCharacter B liveFrequency live) *
          hCharacter B staticFrequency static) =
      Probability.avg (fun static : HVertex S V =>
        Probability.avg (fun live : HVertex L V =>
          G (Sum.elim live static) *
            hCharacter B (Sum.elim liveFrequency staticFrequency)
              (Sum.elim live static))) := by
        apply Probability.avg_eq_of_const
        intro static
        rw [mul_comm, ← Probability.avg_mul_left]
        apply Probability.avg_eq_of_const
        intro live
        rw [hCharacter_sumElim]
        simp only [Sum.elim_inl, Sum.elim_inr]
        ring
    _ = Probability.avg (fun live : HVertex L V =>
        Probability.avg (fun static : HVertex S V =>
          G (Sum.elim live static) *
            hCharacter B (Sum.elim liveFrequency staticFrequency)
              (Sum.elim live static))) := by
        exact Probability.avg_avg_comm _
    _ = Probability.avg (fun pair : HVertex L V × HVertex S V =>
        G (Sum.elim pair.1 pair.2) *
          hCharacter B (Sum.elim liveFrequency staticFrequency)
            (Sum.elim pair.1 pair.2)) := by
        exact (Probability.avg_prod_eq_avg_avg
          (fun live : HVertex L V => fun static : HVertex S V =>
            G (Sum.elim live static) *
              hCharacter B (Sum.elim liveFrequency staticFrequency)
                (Sum.elim live static))).symm
    _ = Probability.avg (fun assignment : HVertex (L ⊕ S) V =>
        G assignment *
          hCharacter B (Sum.elim liveFrequency staticFrequency)
            assignment) := by
        exact avg_comp_equiv
          (Equiv.sumArrowEquivProdArrow L S V).symm
          (fun assignment : HVertex (L ⊕ S) V =>
            G assignment *
              hCharacter B (Sum.elim liveFrequency staticFrequency)
                assignment)

/-- A tuple character has one Fourier coefficient, at its own frequency. -/
theorem fourierCoeff_hCharacter_eq_if_eq
    {S V : Type*}
    [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (frequency target : S → V) :
    fourierCoeff B (hCharacter B frequency) target =
      if frequency = target then 1 else 0 := by
  classical
  have hrepresentation :
      hCharacter B frequency =
        hCharacterCombination B (fun _ : Unit => (1 : ℝ))
          (fun _ : Unit => frequency) := by
    funext assignment
    simp [hCharacterCombination]
  rw [hrepresentation]
  rw [fourierCoeff_hCharacterCombination B hB]
  simp

/-- Averaging three genuine live-first partial coefficients against one
shared character gives the exact signed common-frequency diagonal. -/
theorem avg_liveFirstPartialFourierCoeff_product_three_mul_character
    {S L₁ L₂ L₃ V : Type*}
    [Fintype S] [DecidableEq S]
    [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂]
    [Fintype L₃] [DecidableEq L₃]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G₁ : HVertex (L₁ ⊕ S) V → ℝ)
    (G₂ : HVertex (L₂ ⊕ S) V → ℝ)
    (G₃ : HVertex (L₃ ⊕ S) V → ℝ)
    (live₁ : L₁ → V) (live₂ : L₂ → V) (live₃ : L₃ → V)
    (sharedFrequency : S → V) :
    Probability.avg (fun shared : HVertex S V =>
      fourierCoeff B (fun live => G₁ (Sum.elim live shared)) live₁ *
        fourierCoeff B (fun live => G₂ (Sum.elim live shared)) live₂ *
        fourierCoeff B (fun live => G₃ (Sum.elim live shared)) live₃ *
        hCharacter B sharedFrequency shared) =
      ∑ shared₃ : S → V, ∑ shared₂ : S → V, ∑ shared₁ : S → V,
        fourierCoeff B G₁ (Sum.elim live₁ shared₁) *
          fourierCoeff B G₂ (Sum.elim live₂ shared₂) *
          fourierCoeff B G₃ (Sum.elim live₃ shared₃) *
          (if ∀ i,
              shared₁ i + shared₂ i + shared₃ i + sharedFrequency i = 0
            then 1 else 0) := by
  classical
  rw [avg_fourierExpansion_product_four B hB]
  simp_rw [liveFirstPartialFourierCoeff_fourierCoeff]
  simp_rw [fourierCoeff_hCharacter_eq_if_eq B hB]
  simp_rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
  rw [Finset.sum_eq_single sharedFrequency]
  · simp
  · intro other _ hne
    simp [show sharedFrequency ≠ other from fun heq => hne heq.symm]
  · simp

/-- The actual first-three equation-(26) row factors acquire their joint
common-`R` frequencies only after the complete `R` average is taken. -/
theorem avg_firstThreeRestrictedFactors_mul_rCharacter_eq_jointDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (C₁ C₂ C₃ : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hr₁ : data.paperRRowsMap C₁ =
      LinearMap.funLeft F2 F2 (Basis26.FirstRow.rRowsSourceRows data))
    (hr₂ : data.paperRRowsMap C₂ =
      LinearMap.funLeft F2 F2 (Basis26.SecondRow.rRowsSourceRows data))
    (hr₃ : data.paperRRowsMap C₃ =
      LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data))
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (rest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V)
    (frequency₁ : Eq29.ClearedK1Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V)
    (frequency₂ : Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V)
    (frequency₃ : Eq29.ClearedK3Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V)
    (rFrequency : data.RRowsIndex → V) :
    Probability.avg (fun r : data.RRowsIndex → V =>
      fourierCoeff B
          (restrictedPaperRowFactor data F C₁
            (Basis26.FirstRow.sourceMap data)
            (staticAssignmentOfBatches data V
              ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
              gammaBarValues psiValues deltaP deltaQ))
          frequency₁ *
        fourierCoeff B
          (restrictedPaperRowFactor data F C₂
            (Basis26.SecondRow.sourceMap data hnormal)
            (staticAssignmentOfBatches data V
              ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
              gammaBarValues psiValues deltaP deltaQ))
          frequency₂ *
        fourierCoeff B
          (restrictedPaperRowFactor data F C₃
            (Basis26.ThirdRow.sourceMap data hnormal)
            (staticAssignmentOfBatches data V
              ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
              gammaBarValues psiValues deltaP deltaQ))
          frequency₃ *
        hCharacter B rFrequency r) =
      ∑ r₃ : data.RRowsIndex → V,
        ∑ r₂ : data.RRowsIndex → V,
          ∑ r₁ : data.RRowsIndex → V,
            fourierCoeff B
                (restrictedPaperRowFactor data F C₁
                  (firstLiveRSourceMap data)
                  (staticAssignmentOfBatches data V
                    ((step1KernelOuterEquiv data).symm
                      (Sum.elim g (0 : data.RRowsIndex → V), rest))
                    gammaBarValues psiValues deltaP deltaQ))
                (Sum.elim frequency₁ r₁) *
              fourierCoeff B
                (restrictedPaperRowFactor data F C₂
                  (secondLiveRSourceMap data hnormal)
                  (staticAssignmentOfBatches data V
                    ((step1KernelOuterEquiv data).symm
                      (Sum.elim g (0 : data.RRowsIndex → V), rest))
                    gammaBarValues psiValues deltaP deltaQ))
                (Sum.elim frequency₂ r₂) *
              fourierCoeff B
                (restrictedPaperRowFactor data F C₃
                  (thirdLiveRSourceMap data hnormal)
                  (staticAssignmentOfBatches data V
                    ((step1KernelOuterEquiv data).symm
                      (Sum.elim g (0 : data.RRowsIndex → V), rest))
                    gammaBarValues psiValues deltaP deltaQ))
                (Sum.elim frequency₃ r₃) *
              (if ∀ i, r₁ i + r₂ i + r₃ i + rFrequency i = 0
                then 1 else 0) := by
  classical
  let staticZero := staticAssignmentOfBatches data V
    ((step1KernelOuterEquiv data).symm
      (Sum.elim g (0 : data.RRowsIndex → V), rest))
    gammaBarValues psiValues deltaP deltaQ
  let G₁ := restrictedPaperRowFactor data F C₁
    (firstLiveRSourceMap data) staticZero
  let G₂ := restrictedPaperRowFactor data F C₂
    (secondLiveRSourceMap data hnormal) staticZero
  let G₃ := restrictedPaperRowFactor data F C₃
    (thirdLiveRSourceMap data hnormal) staticZero
  have hfirst (r : data.RRowsIndex → V) :
      restrictedPaperRowFactor data F C₁
          (Basis26.FirstRow.sourceMap data)
          (staticAssignmentOfBatches data V
            ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
            gammaBarValues psiValues deltaP deltaQ) =
        fun k => G₁ (Sum.elim k r) := by
    funext k
    exact firstRestrictedPaperRowFactor_split_rRows data F C₁ hr₁
      g r rest gammaBarValues psiValues deltaP deltaQ k
  have hsecond (r : data.RRowsIndex → V) :
      restrictedPaperRowFactor data F C₂
          (Basis26.SecondRow.sourceMap data hnormal)
          (staticAssignmentOfBatches data V
            ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
            gammaBarValues psiValues deltaP deltaQ) =
        fun k => G₂ (Sum.elim k r) := by
    funext k
    exact secondRestrictedPaperRowFactor_split_rRows data hnormal F C₂ hr₂
      g r rest gammaBarValues psiValues deltaP deltaQ k
  have hthird (r : data.RRowsIndex → V) :
      restrictedPaperRowFactor data F C₃
          (Basis26.ThirdRow.sourceMap data hnormal)
          (staticAssignmentOfBatches data V
            ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
            gammaBarValues psiValues deltaP deltaQ) =
        fun k => G₃ (Sum.elim k r) := by
    funext k
    exact thirdRestrictedPaperRowFactor_split_rRows data hnormal F C₃ hr₃
      g r rest gammaBarValues psiValues deltaP deltaQ k
  calc
    _ = Probability.avg (fun r : data.RRowsIndex → V =>
        fourierCoeff B (fun k => G₁ (Sum.elim k r)) frequency₁ *
          fourierCoeff B (fun k => G₂ (Sum.elim k r)) frequency₂ *
          fourierCoeff B (fun k => G₃ (Sum.elim k r)) frequency₃ *
          hCharacter B rFrequency r) := by
        apply Probability.avg_eq_of_const
        intro r
        rw [hfirst r, hsecond r, hthird r]
    _ = _ := by
      rw [avg_liveFirstPartialFourierCoeff_product_three_mul_character
        B hB G₁ G₂ G₃ frequency₁ frequency₂ frequency₃ rFrequency]
      dsimp only [G₁, G₂, G₃, staticZero]
      apply Finset.sum_congr rfl
      intro r₃ _
      apply Finset.sum_congr rfl
      intro r₂ _
      apply Finset.sum_congr rfl
      intro r₁ _
      congr 1
      by_cases hzero :
          ∀ i, r₁ i + r₂ i + r₃ i + rFrequency i = 0
      · simp [hzero]
      · simp [hzero]

end MainTheorem.Eq30

end Grassmann.Pseudorandom
