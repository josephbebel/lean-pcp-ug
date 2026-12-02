import Grassmann.Pseudorandom.Eq29.Fourier.Kernel
import Grassmann.Pseudorandom.Fourier.Pullback

/-!
# A linear section of the first three equation-(29) maps

In the Fourier analysis of equation (29) of Khot–Minzer–Safra (ECCC TR18-006), four
coefficient maps `eq29ClearedK1Map`, …, `eq29ClearedK4Map` send sources to frequencies indexed
by the cleaned `K` variables `CleanKVariableIndex`. The first three maps together cover every
such variable. This file gives an explicit linear section `Eq29.firstThreeSection`: the `K1`
source reads the `Y` and `P` coordinates, the `K2` source the `Z` and `Q` coordinates, and the
`K3` source the `A` coordinates; the mixed `P+Q` inputs of `K3` are set to zero, since `K1`
and `K2` already cover those coordinates.

Using the section, an extra linear map `residual` added to the fourth row is absorbed by the
involution `Eq29.residualTranslation`, which shifts the first three sources and fixes the
fourth (`Eq29.fourSourceFrequency_residualTranslation`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- A linear map choosing `K1`, `K2`, `K3` sources whose images under the three cleaned
equation-(29) maps sum to a prescribed vector `x` on the cleaned `K` variables (see
`dualFrequencyAction_firstThreeSection`). -/
def Eq29.firstThreeSection
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) →ₗ[F2]
      ((Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → F2) ×
        (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → F2) ×
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 →
          F2)) where
  toFun x :=
    (fun k => x (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) k),
      fun k => x (eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
        (phi6 := phi6) k),
      fun
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
            x (Sum.inl (cleanKAYZ_A1Index i))
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
            x (Sum.inl (cleanKAYZ_A2Index i))
        | Sum.inl (Sum.inl (Sum.inr i)) =>
            x (Sum.inl (cleanKAYZ_A3Index i))
        | Sum.inl (Sum.inr i) =>
            x (Sum.inl (cleanKAYZ_A4Index i))
        | Sum.inr _ => 0)
  map_add' x y := by
    apply Prod.ext
    · funext k
      rfl
    · apply Prod.ext
      · funext k
        rfl
      · funext k
        rcases k with (((k | k) | k) | k) | ((k | k) | k) <;> simp
  map_smul' a x := by
    apply Prod.ext
    · funext k
      rfl
    · apply Prod.ext
      · funext k
        rfl
      · funext k
        rcases k with (((k | k) | k) | k) | ((k | k) | k) <;> simp

/-- The sources chosen by `Eq29.firstThreeSection` reconstruct `x`: the sum of the three
dual frequency actions of `eq29ClearedK1Map`, `eq29ClearedK2Map`, `eq29ClearedK3Map` on them
is `x`. This is used to absorb a fourth-row residual in the equation-(29) Fourier sum. -/
theorem dualFrequencyAction_firstThreeSection
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (x :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) :
    dualFrequencyAction
          (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1)
          (Eq29.firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 x).1 +
        dualFrequencyAction
          (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1)
          (Eq29.firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 x).2.1 +
      dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1)
        (Eq29.firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 x).2.2 =
      x := by
  rw [dualFrequencyAction_eq29ClearedK1Map,
    dualFrequencyAction_eq29ClearedK2Map,
    dualFrequencyAction_eq29ClearedK3Map]
  funext c
  rcases c with c | c
  · rcases c with ((((((c | c) | c) | (c | c)) | (c | c)) | c) | (c | c)) | c
    all_goals
      simp [Eq29.firstThreeSection, eq29ClearedT1, eq29ClearedT2,
        eq29ClearedT3, cleanKVariableAssignmentEquiv,
        cleanKAYZAssignmentEquiv, cleanKPQAssignmentEquiv,
        eq29ClearedK1Target, eq29ClearedK2Target,
        eq29ClearedK1_Y1, eq29ClearedK1_Y2, eq29ClearedK1_Y5,
        eq29ClearedK1_Y6, eq29ClearedK1_P0, eq29ClearedK1_P0pp,
        eq29ClearedK1_P1, eq29ClearedK2_Z1, eq29ClearedK2_Z3,
        eq29ClearedK2_Z5, eq29ClearedK2_Q0, eq29ClearedK2_Z0,
        eq29ClearedK2_Q0pp, eq29ClearedK2_Q1, eq29ClearedK3_A1,
        eq29ClearedK3_A2, eq29ClearedK3_A3, eq29ClearedK3_A4,
        cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Z1Index,
        cleanKAYZ_A2Index, cleanKAYZ_Y2Index, cleanKAYZ_A3Index,
        cleanKAYZ_Z3Index, cleanKAYZ_A4Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Z5Index, cleanKAYZ_Y6Index]
  · rcases c with (((c | c) | c) | (c | c)) | (c | c)
    all_goals
      simp [Eq29.firstThreeSection, eq29ClearedT1, eq29ClearedT2,
        eq29ClearedT3, cleanKVariableAssignmentEquiv,
        cleanKAYZAssignmentEquiv, cleanKPQAssignmentEquiv,
        eq29ClearedK1Target, eq29ClearedK2Target,
        eq29ClearedK1_P0, eq29ClearedK1_P0pp, eq29ClearedK1_P1,
        eq29ClearedK2_Q0, eq29ClearedK2_Z0, eq29ClearedK2_Q0pp,
        eq29ClearedK2_Q1, eq29ClearedK3_PQ0,
        eq29ClearedK3_PQ0pp, eq29ClearedK3_PQ1,
        cleanKPQ_P0Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
        cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex, cleanKPQ_P1Index,
        cleanKPQ_Q1Index]

/-- Dual frequency action is additive in the coefficient map. -/
theorem dualFrequencyAction_addMap
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid V] [Module F2 V]
    (A B : (κ → F2) →ₗ[F2] (ι → F2)) (T : κ → V) :
    dualFrequencyAction (A + B) T =
      dualFrequencyAction A T + dualFrequencyAction B T := by
  classical
  funext i
  simp only [dualFrequencyAction, LinearMap.add_apply, Pi.add_apply,
    add_smul, Finset.sum_add_distrib]

/-- The three source corrections induced by an extra fourth-row map `residual`: the
composite of `residual` with `Eq29.firstThreeSection`. -/
noncomputable def Eq29.residualShiftTriple
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)) :=
  (Eq29.firstThreeSection sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1).comp residual

/-- The K1 component of `residualShiftTriple`. -/
noncomputable def Eq29.residualShift1
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)) :=
  (LinearMap.fst F2 _ _).comp
    (Eq29.residualShiftTriple sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 residual)

/-- The K2 component of `residualShiftTriple`. -/
noncomputable def Eq29.residualShift2
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)) :=
  (LinearMap.fst F2 _ _).comp
    ((LinearMap.snd F2 _ _).comp
      (Eq29.residualShiftTriple sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 residual))

/-- The K3 component of `residualShiftTriple`. -/
noncomputable def Eq29.residualShift3
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)) :=
  (LinearMap.snd F2 _ _).comp
    ((LinearMap.snd F2 _ _).comp
      (Eq29.residualShiftTriple sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 residual))

/-- The triangular source translation that absorbs an extra fourth-row map `residual` into
the first three equation-(29) sources: source `j ∈ {1,2,3}` is shifted by the dual frequency
action of `residualShiftj` on the fourth source, which is fixed. Over `F2` this translation is
its own inverse. -/
noncomputable def Eq29.residualTranslation
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2)) :
    Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 ≃
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 := by
  let translate :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 →
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 :=
    fun source =>
      (source.1 + dualFrequencyAction
          (Eq29.residualShift1 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 residual) source.2.2.2,
        source.2.1 + dualFrequencyAction
          (Eq29.residualShift2 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 residual) source.2.2.2,
        source.2.2.1 + dualFrequencyAction
          (Eq29.residualShift3 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 residual) source.2.2.2,
        source.2.2.2)
  have hinvolutive : Function.Involutive translate := by
    intro source
    apply Prod.ext
    · funext k
      simp [translate, add_assoc, add_self_eq_zero_of_f2]
    · apply Prod.ext
      · funext k
        simp [translate, add_assoc, add_self_eq_zero_of_f2]
      · apply Prod.ext
        · funext k
          simp [translate, add_assoc, add_self_eq_zero_of_f2]
        · rfl
  exact
    { toFun := translate
      invFun := translate
      left_inv := hinvolutive
      right_inv := hinvolutive }

/-- `Eq29.residualTranslation` shifts the first three sources by the dual frequency actions of
`residualShift1`, `residualShift2`, `residualShift3` on the fourth source and fixes the
fourth source. -/
theorem Eq29.residualTranslation_apply
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2))
    (source : Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1) :
    Eq29.residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 residual source =
      (source.1 + dualFrequencyAction
          (Eq29.residualShift1 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 residual) source.2.2.2,
        source.2.1 + dualFrequencyAction
          (Eq29.residualShift2 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 residual) source.2.2.2,
        source.2.2.1 + dualFrequencyAction
          (Eq29.residualShift3 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1 residual) source.2.2.2,
        source.2.2.2) := by
  rfl

/-- The total frequency of four equation-(29) sources: the sum of the dual frequency actions
of the four cleaned maps `eq29ClearedK1Map`, …, `eq29ClearedK4Map`, plus that of an extra map
`residual` on the fourth source. -/
def Eq29.fourSourceFrequency
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2))
    (source :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V :=
  dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) source.1 +
    dualFrequencyAction
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) source.2.1 +
    dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) source.2.2.1 +
    dualFrequencyAction
        (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) source.2.2.2 +
    dualFrequencyAction residual source.2.2.2

/-- Translating the sources by `Eq29.residualTranslation` absorbs the fourth-row residual:
the four-source frequency with `residual` at the translated source equals the frequency with
residual `0` at the original source. -/
theorem Eq29.fourSourceFrequency_residualTranslation
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2))
    (source :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.fourSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 residual
        (Eq29.residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 residual source) =
      Eq29.fourSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 0 source := by
  let K1 := eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
  let K2 := eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
  let K3 := eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
  let K4 := eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
  let sourceSection := Eq29.firstThreeSection sigma1 sigma2 sigma3 sigma4
    phi5 phi6 psi7a d0Right delta1
  let shifts := sourceSection.comp residual
  let shift1 := (LinearMap.fst F2 _ _).comp shifts
  let shift23 := (LinearMap.snd F2 _ _).comp shifts
  let shift2 := (LinearMap.fst F2 _ _).comp shift23
  let shift3 := (LinearMap.snd F2 _ _).comp shift23
  have hfactor :
      K1.comp shift1 + K2.comp shift2 + K3.comp shift3 = residual := by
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
      dualFrequencyAction K1 (dualFrequencyAction shift1 source.2.2.2) +
          dualFrequencyAction K2 (dualFrequencyAction shift2 source.2.2.2) +
        dualFrequencyAction K3 (dualFrequencyAction shift3 source.2.2.2) =
      dualFrequencyAction residual source.2.2.2 := by
    rw [dualFrequencyAction_comp, dualFrequencyAction_comp,
      dualFrequencyAction_comp]
    rw [← dualFrequencyAction_addMap,
      ← dualFrequencyAction_addMap]
    rw [hfactor]
  change
    dualFrequencyAction K1
          (fun k => source.1 k +
            dualFrequencyAction shift1 source.2.2.2 k) +
        dualFrequencyAction K2
          (fun k => source.2.1 k +
            dualFrequencyAction shift2 source.2.2.2 k) +
      dualFrequencyAction K3
          (fun k => source.2.2.1 k +
            dualFrequencyAction shift3 source.2.2.2 k) +
      dualFrequencyAction K4 source.2.2.2 +
      dualFrequencyAction residual source.2.2.2 =
    dualFrequencyAction K1 source.1 +
        dualFrequencyAction K2 source.2.1 +
      dualFrequencyAction K3 source.2.2.1 +
      dualFrequencyAction K4 source.2.2.2 +
      dualFrequencyAction 0 source.2.2.2
  rw [dualFrequencyAction_add, dualFrequencyAction_add,
    dualFrequencyAction_add]
  funext i
  simp only [Pi.add_apply]
  have hcancel :
      (dualFrequencyAction K1 (dualFrequencyAction shift1 source.2.2.2) i +
            dualFrequencyAction K2
              (dualFrequencyAction shift2 source.2.2.2) i +
          dualFrequencyAction K3
            (dualFrequencyAction shift3 source.2.2.2) i) +
        dualFrequencyAction residual source.2.2.2 i = 0 := by
    have hi := congrFun habsorb i
    simp only [Pi.add_apply] at hi
    rw [hi, add_self_eq_zero_of_f2]
  rw [show
    (dualFrequencyAction K1 source.1 i +
            dualFrequencyAction K1
              (dualFrequencyAction shift1 source.2.2.2) i) +
          (dualFrequencyAction K2 source.2.1 i +
            dualFrequencyAction K2
              (dualFrequencyAction shift2 source.2.2.2) i) +
        (dualFrequencyAction K3 source.2.2.1 i +
          dualFrequencyAction K3
            (dualFrequencyAction shift3 source.2.2.2) i) +
        dualFrequencyAction K4 source.2.2.2 i +
        dualFrequencyAction residual source.2.2.2 i =
      (dualFrequencyAction K1 source.1 i +
            dualFrequencyAction K2 source.2.1 i +
          dualFrequencyAction K3 source.2.2.1 i +
          dualFrequencyAction K4 source.2.2.2 i) +
        ((dualFrequencyAction K1
                  (dualFrequencyAction shift1 source.2.2.2) i +
              dualFrequencyAction K2
                (dualFrequencyAction shift2 source.2.2.2) i +
            dualFrequencyAction K3
              (dualFrequencyAction shift3 source.2.2.2) i) +
          dualFrequencyAction residual source.2.2.2 i) by abel]
  rw [hcancel, add_zero]
  simp [dualFrequencyAction]

/-- The zero-frequency constraint with residual `0` holds at a source if and only if the
constraint with `residual` holds at its translation by `Eq29.residualTranslation`. -/
theorem Eq29.fourSourceFrequency_zero_residualTranslation_iff
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → F2))
    (source :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    (∀ i, Eq29.fourSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 0 source i = 0) ↔
      (∀ i, Eq29.fourSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 residual
          (Eq29.residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1 residual source) i = 0) := by
  rw [Eq29.fourSourceFrequency_residualTranslation]

end Fourier.NormalForm
end Grassmann.Pseudorandom
