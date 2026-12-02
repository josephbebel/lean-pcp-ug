import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteOuterLive

/-!
# Lemma 7.3 fourth-row Fourier fiber

The completed Section 5 basis identifies the M4 source selected by an M2
frequency and the translated M1/M3 target.  Applying that exact source
collapse to the signed Fourier fiber forms the compression-prefix square used
in Term2.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open NormalForm.Generated
open scoped BigOperators

universe v

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The constrained M4 square mass at a fixed M2 frequency and translated
M1/M3 target, expressed in the paper's eight M4 roles and retained static
source. -/
noncomputable def NormalForm.Generated.CompleteBasis26.termTwoFourthFiberMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    [DecidableEq construction.fourth.FinalSection5Index]
    [DecidableEq construction.fourth.ClearedStaticIndex]
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (shared : Eq29.ClearedFrequency.TermTwoShared V construction.fourth.n1
      construction.fourth.n3 construction.fourth.n5
      (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap)))
    (secondLiveFrequency : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) : ℝ := by
  classical
  exact ∑ left : Eq29.ClearedFrequency.TermTwoLeft V construction.fourth.n2
      construction.fourth.n4 construction.fourth.n6
      (Nat.card construction.fourth.core.partition.delta1),
    ∑ static : construction.fourth.ClearedStaticIndex → V,
      let live := Eq29.PaperFrequency.termTwoFourthSourceEquiv V
        construction.fourth.n1 construction.fourth.n2 construction.fourth.n3
        construction.fourth.n4 construction.fourth.n5 construction.fourth.n6
        (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap))
        (Nat.card construction.fourth.core.partition.delta1) |>.symm (shared, left)
      let source := construction.fourth.clearedSourceFunctionEquiv.symm (live, static)
      @ite ℝ (construction.finalSection5Frequency source =
          secondLiveFrequency + target)
        (Classical.propDecidable _)
        (MainTheorem.Eq30.completeRowSourceFiber construction hnormal B F 3 outer
          (construction.finalSection5Frequency source) ^ 2) 0

/-- TR18-006 Lemma 7.3, translated M4 source-square formation.  Under the
transported M4/M2 constraint, the completed role/static mass is exactly the
square of the signed physical live Fourier coefficient. -/
theorem NormalForm.Generated.CompleteBasis26.termTwoFourthFiberMass_eq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    [DecidableEq construction.fourth.FinalSection5Index]
    [DecidableEq construction.fourth.ClearedStaticIndex]
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (secondLiveFrequency : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    (∑ shared : Eq29.ClearedFrequency.TermTwoShared V construction.fourth.n1
        construction.fourth.n3 construction.fourth.n5
        (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap)),
      construction.termTwoFourthFiberMass
        hnormal B F outer shared secondLiveFrequency target) =
      MainTheorem.Eq30.completeOuterRowFourierCoeff
        construction hnormal B F 3 outer
          (secondLiveFrequency + target) ^ 2 := by
  classical
  unfold CompleteBasis26.termTwoFourthFiberMass
  let roleEquiv := Eq29.PaperFrequency.termTwoFourthSourceEquiv V
    construction.fourth.n1 construction.fourth.n2 construction.fourth.n3
    construction.fourth.n4 construction.fourth.n5 construction.fourth.n6
    (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap))
    (Nat.card construction.fourth.core.partition.delta1)
  let shiftedTarget := secondLiveFrequency + target
  let weight : (construction.fourth.FinalSection5Index → V) → ℝ := fun source =>
    MainTheorem.Eq30.completeRowSourceFiber construction hnormal B F 3 outer
      (construction.finalSection5Frequency source) ^ 2
  by_cases hexists : ∃ source,
      construction.finalSection5Frequency source = shiftedTarget
  · obtain ⟨source, hsource⟩ := hexists
    let sourceExists : ∃ candidate,
        construction.finalSection5Frequency candidate = shiftedTarget :=
      ⟨source, hsource⟩
    calc
      _ = ∑ roles :
          (Eq29.ClearedFrequency.TermTwoShared V construction.fourth.n1
            construction.fourth.n3 construction.fourth.n5
            (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap)) ×
          Eq29.ClearedFrequency.TermTwoLeft V construction.fourth.n2
            construction.fourth.n4 construction.fourth.n6
            (Nat.card construction.fourth.core.partition.delta1)),
          ∑ static : construction.fourth.ClearedStaticIndex → V,
            let live := roleEquiv.symm roles
            let source := construction.fourth.clearedSourceFunctionEquiv.symm (live, static)
            @ite ℝ (construction.finalSection5Frequency source = shiftedTarget)
              (Classical.propDecidable _) (weight source) 0 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ live : construction.fourth.ClearedLiveIndex → V,
          ∑ static : construction.fourth.ClearedStaticIndex → V,
            let source := construction.fourth.clearedSourceFunctionEquiv.symm (live, static)
            @ite ℝ (construction.finalSection5Frequency source = shiftedTarget)
              (Classical.propDecidable _) (weight source) 0 := by
        apply Fintype.sum_equiv roleEquiv.symm
        intro roles
        rfl
      _ = weight source := by
        let constrainedWeight : (construction.fourth.FinalSection5Index → V) → ℝ :=
          fun candidate =>
            @ite ℝ (construction.finalSection5Frequency candidate = shiftedTarget)
              (Classical.propDecidable _) (weight candidate) 0
        rw [← construction.fourth.sum_finalSource_eq_live_static constrainedWeight]
        have hchosen : Classical.choose sourceExists = source :=
          construction.finalSection5Frequency_injective
            ((Classical.choose_spec sourceExists).trans hsource.symm)
        have hcollapse :=
          (construction.finalSection5Frequency_fiberSum shiftedTarget weight).1 sourceExists
        simp [hchosen] at hcollapse
        exact hcollapse
      _ = MainTheorem.Eq30.completeRowSourceFiber construction hnormal B F 3 outer
          shiftedTarget ^ 2 := by
        unfold weight
        rw [hsource]
      _ = _ := by
        rw [MainTheorem.Eq30.completeOuterRowFactor_fourierCoeff_eq_sourceFiber
          construction hnormal B hB F 3 outer]
  · have hnone : ∀ source, construction.finalSection5Frequency source ≠ shiftedTarget :=
      fun source hsource => hexists ⟨source, hsource⟩
    have hfiber : MainTheorem.Eq30.completeRowSourceFiber
        construction hnormal B F 3 outer shiftedTarget = 0 := by
      unfold MainTheorem.Eq30.completeRowSourceFiber deltaFiberValue
      apply Finset.sum_eq_zero
      intro frequency _
      rw [ite_eq_right]
      intro hfrequency
      apply hexists
      refine ⟨construction.finalFourthSource hnormal frequency, ?_⟩
      rw [← MainTheorem.Eq30.completeFourthLiveFrequency_eq_finalSection5]
      exact hfrequency
    calc
      _ = ∑ roles :
          (Eq29.ClearedFrequency.TermTwoShared V construction.fourth.n1
            construction.fourth.n3 construction.fourth.n5
            (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap)) ×
          Eq29.ClearedFrequency.TermTwoLeft V construction.fourth.n2
            construction.fourth.n4 construction.fourth.n6
            (Nat.card construction.fourth.core.partition.delta1)),
          ∑ static : construction.fourth.ClearedStaticIndex → V,
            let live := roleEquiv.symm roles
            let source := construction.fourth.clearedSourceFunctionEquiv.symm (live, static)
            @ite ℝ (construction.finalSection5Frequency source = shiftedTarget)
              (Classical.propDecidable _) (weight source) 0 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ live : construction.fourth.ClearedLiveIndex → V,
          ∑ static : construction.fourth.ClearedStaticIndex → V,
            let source := construction.fourth.clearedSourceFunctionEquiv.symm (live, static)
            @ite ℝ (construction.finalSection5Frequency source = shiftedTarget)
              (Classical.propDecidable _) (weight source) 0 := by
        apply Fintype.sum_equiv roleEquiv.symm
        intro roles
        rfl
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro live _
        apply Finset.sum_eq_zero
        intro static _
        dsimp only
        rw [ite_eq_right (hnone _)]
      _ = MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 3 outer shiftedTarget ^ 2 := by
        rw [MainTheorem.Eq30.completeOuterRowFactor_fourierCoeff_eq_sourceFiber
          construction hnormal B hB F 3 outer, hfiber]
        ring

end

end Grassmann.Pseudorandom
