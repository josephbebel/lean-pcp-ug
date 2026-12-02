import Grassmann.Pseudorandom.Expansion.Theorem213
import Grassmann.Pseudorandom.Fourier.Pullback

/-!
# The common-ambient factor of Theorem 2.15 and changes of ambient coordinates

For Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), this module defines the factor
`CommonAmbient.Factor.commonAmbientFactor` (the zoom-level table pulled back along a full-row-rank
map into a common ambient space) and computes its Fourier coefficients. It also defines two ways
of changing the ambient coordinates of a `FullRowRankMap`: relabeling the coordinate type
(`FullRowRankMap.codomainEquivAction`) and an arbitrary linear change of basis
(`FullRowRankMap.codomainLinEquivAction`), with their effect on row spaces, tuple evaluation and
dual frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/--
One factor of the Theorem 2.15 correlation in a common ambient coordinate space: the zoom-level
table `theorem213ZoomLevelTable F idx` evaluated at the image of `y ∈ V^d` under the `s`-th map
`C s`.

The ambient maps are arbitrary, so the Section 5 normal-form representatives can be substituted
for them using row-space invariance.
-/
def CommonAmbient.Factor.commonAmbientFactor
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4)
    (y : HVertex (Fin d) V) : ℝ :=
  theorem213ZoomLevelTable F idx
    (tupleLinearMapAction
      ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
        (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y)

/--
The Fourier coefficient of a common-ambient factor at `S` is the sum of the zoom-table
coefficients at the frequencies `T` that `dualFrequencyAction (C s)` maps to `S`.
-/
theorem CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4)
    (S : Fin d → V) :
    fourierCoeff B
        (fun y : HVertex (Fin d) V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s y) S =
      ∑ T : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T *
          (if dualFrequencyAction
              ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T = S
            then 1 else 0) := by
  unfold CommonAmbient.Factor.commonAmbientFactor
  exact fourierCoeff_tupleLinearMapAction_eq_sum_if B hB
    (((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)))
    (theorem213ZoomLevelTable F idx) S

section
open Grassmann.FullRowRankMap

/--
Relabel the ambient coordinate type of a full-row-rank map by an equivalence `e : ι ≃ τ`.

This is the change of coordinates that replaces `Fin (fourRowSpaceDim A)` by the Section 7 index
type `AmbientIndex`.
-/
def _root_.Grassmann.FullRowRankMap.codomainEquivAction {κ ι τ : Type*} (e : ι ≃ τ)
    (A : FullRowRankMap κ ι) : FullRowRankMap κ τ :=
  ⟨(LinearEquiv.funCongrLeft F2 F2 e.symm).toLinearMap.comp
      (A : (κ → F2) →ₗ[F2] (ι → F2)),
    (LinearEquiv.funCongrLeft F2 F2 e.symm).injective.comp A.2⟩

@[simp] theorem _root_.Grassmann.FullRowRankMap.coe_codomainEquivAction {κ ι τ : Type*} (e : ι ≃ τ)
    (A : FullRowRankMap κ ι) :
    (codomainEquivAction e A : (κ → F2) →ₗ[F2] (τ → F2)) =
      (LinearEquiv.funCongrLeft F2 F2 e.symm).toLinearMap.comp
        (A : (κ → F2) →ₗ[F2] (ι → F2)) :=
  rfl

/-- Relabelling the ambient coordinate type maps the row space by the induced
linear equivalence. -/
theorem _root_.Grassmann.FullRowRankMap.rowSpace_codomainEquivAction {κ ι τ : Type*} (e : ι ≃ τ)
    (A : FullRowRankMap κ ι) :
    (codomainEquivAction e A).rowSpace =
      A.rowSpace.map (LinearEquiv.funCongrLeft F2 F2 e.symm).toLinearMap := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(A : (κ → F2) →ₗ[F2] (ι → F2)) c, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩

/--
Tuple evaluation commutes with relabeling the full-row-rank map's ambient
coordinates and relabeling the ambient tuple by the same equivalence.
-/
theorem _root_.Grassmann.FullRowRankMap.tupleLinearMapAction_codomainEquivAction
    {κ ι τ : Type*} {V : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] [AddCommMonoid V] [Module F2 V]
    (e : ι ≃ τ) (A : FullRowRankMap κ ι) (x : HVertex ι V) :
    tupleLinearMapAction
        (codomainEquivAction e A : (κ → F2) →ₗ[F2] (τ → F2))
        ((Equiv.arrowCongr e (Equiv.refl V)) x) =
      tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x := by
  ext k
  unfold tupleLinearMapAction
  have haction :
      (Equiv.arrowCongr e (Equiv.refl V)) x =
        tupleLinearMapAction
          ((LinearEquiv.funCongrLeft F2 F2 e).toLinearMap :
            (τ → F2) →ₗ[F2] (ι → F2)) x := by
    ext t
    unfold tupleLinearMapAction
    have hcoeff :
        ((LinearEquiv.funCongrLeft F2 F2 e).toLinearMap
            (Pi.single t (1 : F2))) =
          Pi.single (e.symm t) (1 : F2) := by
      ext i
      by_cases h : e i = t
      · have hi : i = e.symm t := by
          rw [← h]
          simp
        simp [LinearEquiv.funCongrLeft, LinearMap.funLeft, hi]
      · have hi : i ≠ e.symm t := by
          intro hi
          apply h
          rw [hi]
          simp
        simp [LinearEquiv.funCongrLeft, LinearMap.funLeft, h, hi]
    rw [hcoeff]
    simp [frequencyCombination]
  rw [haction]
  rw [frequencyCombination_tupleLinearMapAction]
  rw [coe_codomainEquivAction]
  change
    (frequencyCombination x)
        ((LinearEquiv.funCongrLeft F2 F2 e).toLinearMap
          (((LinearEquiv.funCongrLeft F2 F2 e.symm).toLinearMap)
            ((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2))))) =
      (frequencyCombination x)
        ((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2)))
  have hcoeff :
      ((LinearEquiv.funCongrLeft F2 F2 e).toLinearMap
          (((LinearEquiv.funCongrLeft F2 F2 e.symm).toLinearMap)
            ((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2))))) =
        (A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2)) := by
    ext i
    simp [LinearEquiv.funCongrLeft, LinearMap.funLeft]
  rw [hcoeff]

/--
The dual-frequency action commutes with relabeling the ambient coordinates: after relabeling by
`e`, every ambient frequency is precomposed with `e.symm`. This is the frequency-side analogue of
`tupleLinearMapAction_codomainEquivAction`.
-/
theorem _root_.Grassmann.FullRowRankMap.dualFrequencyAction_codomainEquivAction
    {κ ι τ : Type*} {V : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] [AddCommMonoid V] [Module F2 V]
    (e : ι ≃ τ) (A : FullRowRankMap κ ι) (T : κ → V) :
    dualFrequencyAction
        ((codomainEquivAction e A : FullRowRankMap κ τ) :
          (κ → F2) →ₗ[F2] (τ → F2)) T =
      fun t : τ =>
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T (e.symm t) := by
  classical
  ext t
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  simp [FullRowRankMap.codomainEquivAction, LinearEquiv.funCongrLeft, LinearMap.funLeft]

/--
Transport the ambient coordinate space of a full-row-rank map along an arbitrary `F₂`-linear
change of basis `E`.

Unlike `codomainEquivAction`, which only relabels the ambient index type, `E` is an arbitrary
linear equivalence of the ambient function spaces. It is used to express the Section 5.5 ambient
space in the basis `form18Basis.repr`: the new rows are the old rows written in the form-(18)
basis. The case `E := LinearEquiv.funCongrLeft F2 F2 e.symm` recovers `codomainEquivAction e`.
-/
def _root_.Grassmann.FullRowRankMap.codomainLinEquivAction {κ ι τ : Type*}
    (E : (ι → F2) ≃ₗ[F2] (τ → F2)) (A : FullRowRankMap κ ι) :
    FullRowRankMap κ τ :=
  ⟨E.toLinearMap.comp (A : (κ → F2) →ₗ[F2] (ι → F2)),
    E.injective.comp A.2⟩

@[simp] theorem _root_.Grassmann.FullRowRankMap.coe_codomainLinEquivAction {κ ι τ : Type*}
    (E : (ι → F2) ≃ₗ[F2] (τ → F2)) (A : FullRowRankMap κ ι) :
    (codomainLinEquivAction E A : (κ → F2) →ₗ[F2] (τ → F2)) =
      E.toLinearMap.comp (A : (κ → F2) →ₗ[F2] (ι → F2)) :=
  rfl

/--
`codomainLinEquivAction` specializes to `codomainEquivAction` when the linear
change of basis is the relabeling `funCongrLeft F2 F2 e.symm`.
-/
theorem _root_.Grassmann.FullRowRankMap.codomainLinEquivAction_funCongrLeft {κ ι τ : Type*}
    (e : ι ≃ τ) (A : FullRowRankMap κ ι) :
    codomainLinEquivAction (LinearEquiv.funCongrLeft F2 F2 e.symm) A =
      codomainEquivAction e A :=
  rfl

/--
Tuple evaluation commutes with a linear change of basis on the ambient
coordinates: transporting the full-row-rank map by `E` and the ambient tuple by
`E` (via `tupleLinearMapAction E.toLinearMap`) leaves the tuple action
unchanged.

This is the linear-change analogue of
`tupleLinearMapAction_codomainEquivAction`.
-/
theorem _root_.Grassmann.FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction
    {κ ι τ : Type*} {V : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] [AddCommMonoid V] [Module F2 V]
    (E : (ι → F2) ≃ₗ[F2] (τ → F2)) (A : FullRowRankMap κ ι)
    (y : HVertex τ V) :
    tupleLinearMapAction
        (codomainLinEquivAction E A : (κ → F2) →ₗ[F2] (τ → F2)) y =
      tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2))
        (tupleLinearMapAction E.toLinearMap y) := by
  rw [coe_codomainLinEquivAction, tupleLinearMapAction_comp]

/--
`codomainLinEquivAction` along a composite change of basis is the composite of
the two transports.
-/
theorem _root_.Grassmann.FullRowRankMap.codomainLinEquivAction_trans {κ ι τ ρ : Type*}
    (E₁ : (ι → F2) ≃ₗ[F2] (τ → F2)) (E₂ : (τ → F2) ≃ₗ[F2] (ρ → F2))
    (A : FullRowRankMap κ ι) :
    codomainLinEquivAction (E₁.trans E₂) A =
      codomainLinEquivAction E₂ (codomainLinEquivAction E₁ A) := by
  apply Subtype.ext
  rfl

end

end Grassmann.Pseudorandom
