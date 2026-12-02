import Grassmann.Pseudorandom.Eq29.Fourier.Reindex

/-!
# Equation (29) reindex with an additional fourth source

In equation (29) of Khot–Minzer–Safra (ECCC TR18-006, Section 7), the fourth-row term may depend
both on the `K4` source and on a further source indexed by a finite type `Static`. This file
absorbs a linear residual of the combined `K4 ⊕ Static` frequency into the first three sources
(`fullFourthSourceFrequency_translation`) and then reindexes the constrained sum by the
eleven frequency blocks of equation (29), with the `Static` source as an outer summation
variable (`fullFourthConstraint_reindex`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm
namespace Eq29


open scoped BigOperators
open Boolean

/-- The four cleared equation-(29) sources together with an extra fourth-row source indexed
by `Static`. -/
abbrev FullFourthSource
    (V : Type*) (Static : Type*)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 ×
    (Static → V)

/-- The combined fourth-row frequency on `K4 ⊕ Static`, assembled from the `K4` source and the
`Static` source. -/
def fullFourthFrequency
    {V Static : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (source : FullFourthSource V Static sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1) :
    ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
        Static → V :=
  Sum.elim source.1.2.2.2 source.2

/-- The four-source frequency with residual `0`, plus the dual frequency action of `residual`
on the combined fourth-row frequency `fullFourthFrequency`. -/
def fullFourthSourceFrequency
    {V Static : Type*} [Fintype Static] [DecidableEq Static]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
          Static → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)))
    (source : FullFourthSource V Static sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V :=
  fourSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 0 source.1 +
    dualFrequencyAction residual (fullFourthFrequency source)

/-- The involution of `FullFourthSource` that shifts the first three sources by the dual
frequency actions of the components of `firstThreeSection ∘ residual` on the combined fourth
frequency, and fixes the `K4` and `Static` sources. -/
def fullFourthResidualTranslation
    {V Static : Type*} [Fintype Static] [DecidableEq Static]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
          Static → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2))) :
    FullFourthSource V Static sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 ≃
      FullFourthSource V Static sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 := by
  let sourceSection := firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1
  let shifts := sourceSection.comp residual
  let shift1 := (LinearMap.fst F2 _ _).comp shifts
  let shift23 := (LinearMap.snd F2 _ _).comp shifts
  let shift2 := (LinearMap.fst F2 _ _).comp shift23
  let shift3 := (LinearMap.snd F2 _ _).comp shift23
  let translate :
      FullFourthSource V Static sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 →
        FullFourthSource V Static sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 :=
    fun source =>
      ((source.1.1 +
            dualFrequencyAction shift1 (fullFourthFrequency source),
          source.1.2.1 +
            dualFrequencyAction shift2 (fullFourthFrequency source),
          source.1.2.2.1 +
            dualFrequencyAction shift3 (fullFourthFrequency source),
          source.1.2.2.2), source.2)
  have hinvolutive : Function.Involutive translate := by
    intro source
    apply Prod.ext
    · apply Prod.ext
      · funext k
        simp [translate, fullFourthFrequency, add_assoc,
          add_self_eq_zero_of_f2]
      · apply Prod.ext
        · funext k
          simp [translate, fullFourthFrequency, add_assoc,
            add_self_eq_zero_of_f2]
        · apply Prod.ext
          · funext k
            simp [translate, fullFourthFrequency, add_assoc,
              add_self_eq_zero_of_f2]
          · rfl
    · rfl
  exact
    { toFun := translate
      invFun := translate
      left_inv := hinvolutive
      right_inv := hinvolutive }

/-- Explicit formula for `fullFourthResidualTranslation`. -/
theorem fullFourthResidualTranslation_apply
    {V Static : Type*} [Fintype Static] [DecidableEq Static]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
          Static → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)))
    (source : FullFourthSource V Static sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1) :
    fullFourthResidualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 residual source =
      ((source.1.1 +
            dualFrequencyAction
              ((LinearMap.fst F2 _ _).comp
                ((firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6
                  psi7a d0Right delta1).comp residual))
              (fullFourthFrequency source),
          source.1.2.1 +
            dualFrequencyAction
              ((LinearMap.fst F2 _ _).comp
                ((LinearMap.snd F2 _ _).comp
                  ((firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6
                    psi7a d0Right delta1).comp residual)))
              (fullFourthFrequency source),
          source.1.2.2.1 +
            dualFrequencyAction
              ((LinearMap.snd F2 _ _).comp
                ((LinearMap.snd F2 _ _).comp
                  ((firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6
                    psi7a d0Right delta1).comp residual)))
              (fullFourthFrequency source),
          source.1.2.2.2), source.2) := by
  rfl

/-- The translation `fullFourthResidualTranslation` absorbs the residual: the frequency with
`residual` at the translated source equals the frequency with residual `0` at the original
source. -/
theorem fullFourthSourceFrequency_translation
    {V Static : Type*} [Fintype Static] [DecidableEq Static]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
          Static → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)))
    (source : FullFourthSource V Static sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1) :
    fullFourthSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 residual
        (fullFourthResidualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 residual source) =
      fullFourthSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 0 source := by
  let K1 := eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
  let K2 := eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
  let K3 := eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
  let sourceSection := firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1
  let shifts := sourceSection.comp residual
  let shift1 := (LinearMap.fst F2 _ _).comp shifts
  let shift23 := (LinearMap.snd F2 _ _).comp shifts
  let shift2 := (LinearMap.fst F2 _ _).comp shift23
  let shift3 := (LinearMap.snd F2 _ _).comp shift23
  have hfactor : K1.comp shift1 + K2.comp shift2 + K3.comp shift3 = residual := by
    apply LinearMap.ext
    intro w
    change
      K1 (sourceSection (residual w)).1 +
          K2 (sourceSection (residual w)).2.1 +
        K3 (sourceSection (residual w)).2.2 = residual w
    simpa only [K1, K2, K3, sourceSection,
      dualFrequencyAction_eq_linearMap_apply]
      using dualFrequencyAction_firstThreeSection sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1 (residual w)
  have habsorb :
      dualFrequencyAction K1
            (dualFrequencyAction shift1 (fullFourthFrequency source)) +
          dualFrequencyAction K2
            (dualFrequencyAction shift2 (fullFourthFrequency source)) +
        dualFrequencyAction K3
          (dualFrequencyAction shift3 (fullFourthFrequency source)) =
      dualFrequencyAction residual (fullFourthFrequency source) := by
    rw [dualFrequencyAction_comp, dualFrequencyAction_comp,
      dualFrequencyAction_comp]
    rw [← dualFrequencyAction_addMap, ← dualFrequencyAction_addMap]
    rw [hfactor]
  rw [show fullFourthResidualTranslation sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a d0Right delta1 residual source =
        ((source.1.1 +
              dualFrequencyAction shift1 (fullFourthFrequency source),
            source.1.2.1 +
              dualFrequencyAction shift2 (fullFourthFrequency source),
            source.1.2.2.1 +
              dualFrequencyAction shift3 (fullFourthFrequency source),
            source.1.2.2.2), source.2) by
    rfl]
  unfold fullFourthSourceFrequency
  rw [fourSourceFrequency_zeroResidual, fourSourceFrequency_zeroResidual]
  dsimp only [Prod.fst, Prod.snd]
  have hK1 :
      dualFrequencyAction K1
          (source.1.1 + dualFrequencyAction shift1 (fullFourthFrequency source)) =
        dualFrequencyAction K1 source.1.1 +
          dualFrequencyAction K1
            (dualFrequencyAction shift1 (fullFourthFrequency source)) := by
    exact dualFrequencyAction_add K1 source.1.1
      (dualFrequencyAction shift1 (fullFourthFrequency source))
  have hK2 :
      dualFrequencyAction K2
          (source.1.2.1 + dualFrequencyAction shift2 (fullFourthFrequency source)) =
        dualFrequencyAction K2 source.1.2.1 +
          dualFrequencyAction K2
            (dualFrequencyAction shift2 (fullFourthFrequency source)) := by
    exact dualFrequencyAction_add K2 source.1.2.1
      (dualFrequencyAction shift2 (fullFourthFrequency source))
  have hK3 :
      dualFrequencyAction K3
          (source.1.2.2.1 +
            dualFrequencyAction shift3 (fullFourthFrequency source)) =
        dualFrequencyAction K3 source.1.2.2.1 +
          dualFrequencyAction K3
            (dualFrequencyAction shift3 (fullFourthFrequency source)) := by
    exact dualFrequencyAction_add K3 source.1.2.2.1
      (dualFrequencyAction shift3 (fullFourthFrequency source))
  rw [hK1, hK2, hK3]
  have hzero :
      dualFrequencyAction
          (0 :
            ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                delta1 ⊕ Static → F2) →ₗ[F2]
              (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1 → F2)))
          (fullFourthFrequency source) = 0 := by
    funext i
    simp [dualFrequencyAction]
  rw [hzero, add_zero]
  funext i
  have hi := congrFun habsorb i
  simp only [Pi.add_apply] at hi ⊢
  rw [show dualFrequencyAction residual
      (fullFourthFrequency
        ((source.1.1 +
              dualFrequencyAction shift1 (fullFourthFrequency source),
            source.1.2.1 +
              dualFrequencyAction shift2 (fullFourthFrequency source),
            source.1.2.2.1 +
              dualFrequencyAction shift3 (fullFourthFrequency source),
            source.1.2.2.2), source.2)) =
          dualFrequencyAction residual (fullFourthFrequency source) by
    rfl]
  rw [← hi]
  abel_nf
  simp only [two_smul, add_self_eq_zero_of_f2, zero_add]
  abel

/-- The indicator (`1` or `0`) that `fullFourthSourceFrequency` vanishes at every coordinate. -/
def fullFourthConstraintIndicator
    {V Static : Type*} [Fintype Static] [DecidableEq Static] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
          Static → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)))
    (source : FullFourthSource V Static sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1) : ℝ :=
  if ∀ i, fullFourthSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 residual source i = 0 then 1 else 0

/-- The sum over all `FullFourthSource` tuples of `weight` times the zero-frequency indicator
`fullFourthConstraintIndicator`. -/
noncomputable def fullFourthConstraintSum
    {V Static : Type*} [Fintype V] [DecidableEq V]
    [Fintype Static] [DecidableEq Static]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
          Static → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)))
    (weight : FullFourthSource V Static sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1 → ℝ) : ℝ := by
  exact ∑ source, weight source *
    fullFourthConstraintIndicator sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 residual source

/-- Reindexing the constrained sum `fullFourthConstraintSum`: it equals the sum over the
`Static` source and over the eleven equation-(29) blocks of `weight` at the
`fullFourthResidualTranslation` of the corresponding source tuple. -/
theorem fullFourthConstraint_reindex
    {V Static : Type*} [Fintype V] [DecidableEq V]
    [Fintype Static] [DecidableEq Static]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ⊕
          Static → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)))
    (weight : FullFourthSource V Static sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1 → ℝ) :
    fullFourthConstraintSum sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 residual weight =
      ∑ static : Static → V,
        ∑ freq : PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1,
          weight
            (fullFourthResidualTranslation sigma1 sigma2 sigma3 sigma4 phi5
              phi6 psi7a d0Right delta1 residual
              (PaperFrequency.kSourceFourOfProduct freq, static)) := by
  classical
  unfold fullFourthConstraintSum
  let translate := fullFourthResidualTranslation
    (V := V) (Static := Static) sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1 residual
  calc
    _ = ∑ source, weight (translate source) *
        fullFourthConstraintIndicator sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 residual (translate source) := by
      exact (Equiv.sum_comp translate
        (fun source => weight source *
          fullFourthConstraintIndicator sigma1 sigma2 sigma3 sigma4 phi5
            phi6 psi7a d0Right delta1 residual source)).symm
    _ = ∑ source, weight (translate source) * constraintIndicator 0 source.1 := by
      apply Finset.sum_congr rfl
      intro source _
      unfold fullFourthConstraintIndicator constraintIndicator
      rw [fullFourthSourceFrequency_translation]
      unfold fullFourthSourceFrequency
      have hzero :
          dualFrequencyAction
              (0 :
                ((ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
                    psi7a delta1 ⊕ Static → F2) →ₗ[F2]
                  (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5
                    phi6 psi7a d0Right delta1 → F2)))
              (fullFourthFrequency source) = 0 := by
        funext i
        simp [dualFrequencyAction]
      rw [hzero, add_zero]
    _ = ∑ static : Static → V,
        ∑ source : ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1,
          weight (translate (source, static)) * constraintIndicator 0 source := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro static _
      exact cleanConstraint_reindex B hB sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1
          (fun source => weight (translate (source, static)))

end Eq29
end Fourier.NormalForm
end Grassmann.Pseudorandom
