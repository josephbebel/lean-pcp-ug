import Grassmann.EKL.Derivative.Averaging
import Grassmann.EKL.Switching.Derivatives

/-!
# Coordinate covariance of the X-derivative

The `X`-derivative of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces
of linear maps* (EKL) is covariant under linear changes of coordinates `eW : R ≃ W`, `eV : U ≃ V`:
its squared `L²`-norm for `g ∘ E` at `X` equals that for `g` at the transported frequency
(`xDerivative_l2NormSq_coordinateInvariant`). The proof uses the induced bijections on frequencies,
inputs, quotients and kernels defined below.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K U V R W : Type*} [Field K] [Fintype K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Finite U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup R] [Module K R] [FiniteDimensional K R] [Finite R]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance transportFiniteHom : Finite (U →ₗ[K] R) :=
  Finite.of_injective (fun f : U →ₗ[K] R => (f : U → R)) DFunLike.coe_injective
local instance transportFintypeHom : Fintype (U →ₗ[K] R) := Fintype.ofFinite _
local instance transportFiniteFreq : Finite (R →ₗ[K] U) :=
  Finite.of_injective (fun f : R →ₗ[K] U => (f : R → U)) DFunLike.coe_injective
local instance transportFintypeFreq : Fintype (R →ₗ[K] U) := Fintype.ofFinite _
local instance transportFiniteTargetHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance transportFintypeTargetHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance transportFiniteTargetFreq : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance transportFintypeTargetFreq : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance transportFiniteQuot (P : Submodule K U) : Finite (U ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance transportFiniteQuotTarget (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance transportFiniteSubmoduleR (P : Submodule K R) : Finite P :=
  Finite.of_injective (fun x : P => (x : R)) (by
    intro x y h
    exact Subtype.ext h)
local instance transportFiniteSubmoduleW (P : Submodule K W) : Finite P :=
  Finite.of_injective (fun x : P => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance transportFiniteMapSource (P : Submodule K U) (Q : Submodule K R) :
    Finite ((U ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (U ⧸ P) →ₗ[K] Q => (f : (U ⧸ P) → Q))
    DFunLike.coe_injective
local instance transportFiniteMapTarget (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective

/-- The induced equivalence on frequencies, `Y ↦ eV ∘ Y ∘ eW⁻¹ : W →ₗ[K] V`. -/
def xCoordinateFrequencyEquiv (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V) :
    (R →ₗ[K] U) ≃ₗ[K] (W →ₗ[K] V) := eW.arrowCongr eV

/-- The induced equivalence on inputs, `A ↦ eW ∘ A ∘ eV⁻¹ : V →ₗ[K] W`. -/
def xCoordinateInputEquiv (eV : U ≃ₗ[K] V) (eW : R ≃ₗ[K] W) :
    (U →ₗ[K] R) ≃ₗ[K] (V →ₗ[K] W) := eV.arrowCongr eW

lemma xCoordinateFrequency_range
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V) (X : R →ₗ[K] U) :
    Submodule.map eV.toLinearMap (LinearMap.range X) =
      LinearMap.range (xCoordinateFrequencyEquiv eW eV X) := by
  ext z
  constructor
  · rintro ⟨y, ⟨r, hr⟩, rfl⟩
    refine ⟨eW r, ?_⟩
    simp [xCoordinateFrequencyEquiv, hr]
  · rintro ⟨r, rfl⟩
    refine ⟨X (eW.symm r), ⟨eW.symm r, rfl⟩, ?_⟩
    simp [xCoordinateFrequencyEquiv]

lemma xCoordinateFrequency_ker
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V) (Y : R →ₗ[K] U) :
    LinearMap.ker (xCoordinateFrequencyEquiv eW eV Y) =
      Submodule.map eW.toLinearMap (LinearMap.ker Y) := by
  ext z
  constructor
  · intro hz
    have hz0 : Y (eW.symm z) = 0 := by
      simpa [xCoordinateFrequencyEquiv] using hz
    change ∃ y, y ∈ LinearMap.ker Y ∧ eW y = z
    refine ⟨eW.symm z, hz0, by simp⟩
  · intro hz
    change ∃ y, y ∈ LinearMap.ker Y ∧ eW y = z at hz
    rcases hz with ⟨y, hy, heq⟩
    change (xCoordinateFrequencyEquiv eW eV Y) z = 0
    rw [← heq]
    simpa [xCoordinateFrequencyEquiv] using congrArg (fun u => eV u) hy

lemma xCoordinateFrequency_mapLE
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V)
    (X Y : R →ₗ[K] U) (h : MapLE X Y) :
    MapLE (xCoordinateFrequencyEquiv eW eV X)
      (xCoordinateFrequencyEquiv eW eV Y) := by
  have hXR := xCoordinateFrequency_range eW eV X
  have hYR := xCoordinateFrequency_range eW eV Y
  constructor
  · rw [← hXR, ← hYR]
    exact Submodule.map_mono h.1
  · intro w hw
    have hw' : (xCoordinateFrequencyEquiv eW eV Y) w ∈
        Submodule.map eV.toLinearMap (LinearMap.range X) := by
      rw [hXR]
      exact hw
    rcases hw' with ⟨z, hz, hzEq⟩
    rcases hz with ⟨r, hr⟩
    have hz' : z = Y (eW.symm w) := by
      apply eV.injective
      calc
        eV z = (xCoordinateFrequencyEquiv eW eV Y) w := hzEq
        _ = eV (Y (eW.symm w)) := by simp [xCoordinateFrequencyEquiv]
    have hag := h.2 (eW.symm w) (by
      rw [← hz']
      exact ⟨r, hr⟩)
    simp [xCoordinateFrequencyEquiv, hag]

lemma xCoordinate_trace
    (ψ : AddChar K ℂ) (eV : U ≃ₗ[K] V) (eW : R ≃ₗ[K] W)
    (Y : R →ₗ[K] U) (A : U →ₗ[K] R) :
    traceChar ψ (xCoordinateFrequencyEquiv eW eV Y)
        (xCoordinateInputEquiv eV eW A) = traceChar ψ Y A := by
  change ψ (LinearMap.trace K V
      ((xCoordinateFrequencyEquiv eW eV Y).comp
        (xCoordinateInputEquiv eV eW A))) =
    ψ (LinearMap.trace K U (Y.comp A))
  congr 1
  have he :
      (xCoordinateFrequencyEquiv eW eV Y).comp
          (xCoordinateInputEquiv eV eW A) =
        eV.toLinearMap.comp ((Y.comp A).comp eV.symm.toLinearMap) := by
    ext x
    simp [xCoordinateFrequencyEquiv, xCoordinateInputEquiv,
      LinearMap.comp_apply]
  rw [he]
  have h := LinearMap.trace_comp_comm' eV.toLinearMap
      ((Y.comp A).comp eV.symm.toLinearMap)
  have heq : ((Y.comp A).comp eV.symm.toLinearMap).comp eV.toLinearMap =
      Y.comp A := by
    ext x
    simp [LinearMap.comp_apply]
  exact h.symm.trans (congrArg (LinearMap.trace K U) heq)

/-- The equivalence `U ⧸ P ≃ V ⧸ Q` induced by `eV` when `eV` maps `P` onto `Q`. -/
def xCoordinateQuotientEquiv
    (eV : U ≃ₗ[K] V) (P : Submodule K U) (Q : Submodule K V)
    (hPQ : Submodule.map eV.toLinearMap P = Q) :
    (U ⧸ P) ≃ₗ[K] (V ⧸ Q) := Submodule.Quotient.equiv P Q eV hPQ

lemma xCoordinateQuotientEquiv_mk
    (eV : U ≃ₗ[K] V) (P : Submodule K U) (Q : Submodule K V)
    (hPQ : Submodule.map eV.toLinearMap P = Q) (u : U) :
    xCoordinateQuotientEquiv eV P Q hPQ (P.mkQ u) = Q.mkQ (eV u) := by
  unfold xCoordinateQuotientEquiv
  rw [Submodule.Quotient.equiv_apply]
  rfl

/-- The equivalence `ker X ≃ ker (eV ∘ X ∘ eW⁻¹)` induced by `eW`. -/
def xCoordinateKernelEquiv
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V) (X : R →ₗ[K] U)
    (hK : Submodule.map eW.toLinearMap (LinearMap.ker X) =
      LinearMap.ker (xCoordinateFrequencyEquiv eW eV X)) :
    (LinearMap.ker X) ≃ₗ[K]
      LinearMap.ker (xCoordinateFrequencyEquiv eW eV X) :=
  (eW.submoduleMap (LinearMap.ker X)).trans
    (LinearEquiv.ofEq _ _ hK)

lemma xCoordinate_restriction
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V) (X Y : R →ₗ[K] U)
    (hR : Submodule.map eV.toLinearMap (LinearMap.range X) =
      LinearMap.range (xCoordinateFrequencyEquiv eW eV X))
    (hK : Submodule.map eW.toLinearMap (LinearMap.ker X) =
      LinearMap.ker (xCoordinateFrequencyEquiv eW eV X)) :
    restrictionFrequency (xCoordinateFrequencyEquiv eW eV Y)
        (LinearMap.range (xCoordinateFrequencyEquiv eW eV X))
        (LinearMap.ker (xCoordinateFrequencyEquiv eW eV X)) =
      (xCoordinateKernelEquiv eW eV X hK).arrowCongr
        (xCoordinateQuotientEquiv eV (LinearMap.range X)
          (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) hR)
        (restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X)) := by
  ext z
  let eK := xCoordinateKernelEquiv eW eV X hK
  let eQ := xCoordinateQuotientEquiv eV (LinearMap.range X)
    (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) hR
  have hzK : (eK.symm z : R) = eW.symm (z : W) := by
    apply eW.injective
    have hz' := congrArg
      (fun t : LinearMap.ker (xCoordinateFrequencyEquiv eW eV X) => (t : W))
      (eK.apply_symm_apply z)
    simpa [eK, xCoordinateKernelEquiv] using hz'
  rw [LinearEquiv.arrowCongr_apply]
  change (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)).mkQ
      ((xCoordinateFrequencyEquiv eW eV Y) z) =
    eQ ((LinearMap.range X).mkQ (Y (eK.symm z)))
  rw [xCoordinateQuotientEquiv_mk]
  apply congrArg (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)).mkQ
  rw [hzK]
  simp [xCoordinateFrequencyEquiv]

lemma xCoordinateFrequency_mapLE_iff
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V)
    (X : R →ₗ[K] U) (Y : W →ₗ[K] V) :
    MapLE X ((xCoordinateFrequencyEquiv eW eV).symm Y) ↔
      MapLE (xCoordinateFrequencyEquiv eW eV X) Y := by
  constructor
  · intro h
    have h' := xCoordinateFrequency_mapLE eW eV X
      ((xCoordinateFrequencyEquiv eW eV).symm Y) h
    simpa using h'
  · intro h
    have h' := xCoordinateFrequency_mapLE eW.symm eV.symm
      (xCoordinateFrequencyEquiv eW eV X) Y h
    have hX : xCoordinateFrequencyEquiv eW.symm eV.symm
        (xCoordinateFrequencyEquiv eW eV X) = X := by
      ext z
      simp [xCoordinateFrequencyEquiv]
    have hY : xCoordinateFrequencyEquiv eW.symm eV.symm Y =
        (xCoordinateFrequencyEquiv eW eV).symm Y := by
      ext z
      simp [xCoordinateFrequencyEquiv]
    rw [hX, hY] at h'
    exact h'

lemma xCoordinate_trace_pullback
    (ψ : AddChar K ℂ) (eV : U ≃ₗ[K] V) (eW : R ≃ₗ[K] W)
    (Y : W →ₗ[K] V) (A : U →ₗ[K] R) :
    traceChar ψ Y (xCoordinateInputEquiv eV eW A) =
      traceChar ψ ((xCoordinateFrequencyEquiv eW eV).symm Y) A := by
  have h := xCoordinate_trace ψ eV eW
    ((xCoordinateFrequencyEquiv eW eV).symm Y) A
  simpa using h

lemma xCoordinate_restriction_trace
    (ψ : AddChar K ℂ) (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V)
    (X Y : R →ₗ[K] U)
    (hR : Submodule.map eV.toLinearMap (LinearMap.range X) =
      LinearMap.range (xCoordinateFrequencyEquiv eW eV X))
    (hK : Submodule.map eW.toLinearMap (LinearMap.ker X) =
      LinearMap.ker (xCoordinateFrequencyEquiv eW eV X))
    (B : ((U ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X))) :
    traceChar ψ (restrictionFrequency (xCoordinateFrequencyEquiv eW eV Y)
        (LinearMap.range (xCoordinateFrequencyEquiv eW eV X))
        (LinearMap.ker (xCoordinateFrequencyEquiv eW eV X)))
        ((xCoordinateQuotientEquiv eV (LinearMap.range X)
          (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) hR).arrowCongr
          (xCoordinateKernelEquiv eW eV X hK) B) =
      traceChar ψ (restrictionFrequency Y (LinearMap.range X)
        (LinearMap.ker X)) B := by
  have h := xCoordinate_trace ψ
    (xCoordinateQuotientEquiv eV (LinearMap.range X)
      (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) hR)
    (xCoordinateKernelEquiv eW eV X hK)
    (restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X)) B
  rw [xCoordinate_restriction eW eV X Y hR hK]
  exact h

lemma xDerivative_coordinate_trace
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V) (X : R →ₗ[K] U)
    (Y : W →ₗ[K] V) (B : ((U ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X))) :
    xDerivative ψ hψ X 0
        (fun A => traceChar ψ Y (xCoordinateInputEquiv eV eW A)) B =
      xDerivative ψ hψ (xCoordinateFrequencyEquiv eW eV X) 0
        (traceChar ψ Y)
        ((xCoordinateQuotientEquiv eV (LinearMap.range X)
          (LinearMap.range (xCoordinateFrequencyEquiv eW eV X))
          (xCoordinateFrequency_range eW eV X)).arrowCongr
          (xCoordinateKernelEquiv eW eV X
            (xCoordinateFrequency_ker eW eV X).symm) B) := by
  let Y₀ := (xCoordinateFrequencyEquiv eW eV).symm Y
  let hR := xCoordinateFrequency_range eW eV X
  let hK := (xCoordinateFrequency_ker eW eV X).symm
  let eQ := xCoordinateQuotientEquiv eV (LinearMap.range X)
    (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) hR
  let eK := xCoordinateKernelEquiv eW eV X hK
  have hpull : (fun A => traceChar ψ Y (xCoordinateInputEquiv eV eW A)) =
      traceChar ψ Y₀ := by
    funext A
    exact xCoordinate_trace_pullback ψ eV eW Y A
  rw [hpull, xDerivative_traceChar, xDerivative_traceChar]
  have hmap : MapLE X Y₀ ↔
      MapLE (xCoordinateFrequencyEquiv eW eV X) Y :=
    xCoordinateFrequency_mapLE_iff eW eV X Y
  by_cases h : MapLE X Y₀
  · have h' := hmap.mp h
    simp only [if_pos h, if_pos h']
    have htrace := xCoordinate_restriction_trace ψ eW eV X Y₀ hR hK B
    have htrace' : traceChar ψ (restrictionFrequency Y₀
        (LinearMap.range X) (LinearMap.ker X)) B =
        traceChar ψ (restrictionFrequency Y
          (LinearMap.range (xCoordinateFrequencyEquiv eW eV X))
          (LinearMap.ker (xCoordinateFrequencyEquiv eW eV X)))
          ((xCoordinateQuotientEquiv eV (LinearMap.range X)
            (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) hR).arrowCongr
            (xCoordinateKernelEquiv eW eV X hK) B) := by
      simpa [Y₀] using htrace.symm
    rw [htrace']
    simp [traceChar]
  · have h' : ¬ MapLE (xCoordinateFrequencyEquiv eW eV X) Y := by
      intro hh
      exact h (hmap.mpr hh)
    simp only [if_neg h, if_neg h']
    simp

lemma xCoordinate_l2NormSq_comp
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℂ) :
    l2NormSq (fun x => g (e x)) = l2NormSq g := by
  unfold l2NormSq
  change (∑ x, ‖g (e x)‖ ^ 2) / (Fintype.card α : ℝ) =
    (∑ x, ‖g x‖ ^ 2) / (Fintype.card β : ℝ)
  calc
    _ = (∑ x, ‖g x‖ ^ 2) / (Fintype.card α : ℝ) := by
      congr 1
      exact e.sum_comp (fun x => ‖g x‖ ^ 2)
    _ = _ := by rw [Fintype.card_congr e]

lemma xDerivative_add
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (X : R →ₗ[K] U) (T : U →ₗ[K] R)
    (f h : (U →ₗ[K] R) → ℂ) :
    xDerivative ψ hψ X T (f + h) =
      xDerivative ψ hψ X T f + xDerivative ψ hψ X T h := by
  funext B
  unfold xDerivative
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Y hY
  rw [show semanticCoeff ψ hψ (f + h) Y =
      semanticCoeff ψ hψ f Y + semanticCoeff ψ hψ h Y by
    simp [semanticCoeff]]
  ring

lemma xDerivative_smul
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (X : R →ₗ[K] U) (T : U →ₗ[K] R)
    (c : ℂ) (f : (U →ₗ[K] R) → ℂ) :
    xDerivative ψ hψ X T (c • f) = c • xDerivative ψ hψ X T f := by
  funext B
  unfold xDerivative
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Y hY
  rw [show semanticCoeff ψ hψ (c • f) Y =
      c * semanticCoeff ψ hψ f Y by
    simp [semanticCoeff]]
  ring

/-- Coordinate invariance of the `X`-derivative: the normalized squared norm of `D_X (g ∘ E)`
over maps `U → R` equals that of `D_{E_*X} g` over maps `V → W`, where `E` is the input
equivalence and `E_*X` the transported frequency (both at shift `0`).  The proof matches the
Fourier coefficients through the frequency, quotient, kernel and output-map bijections. -/
theorem xDerivative_l2NormSq_coordinateInvariant
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (eW : R ≃ₗ[K] W) (eV : U ≃ₗ[K] V) (X : R →ₗ[K] U)
    (g : (V →ₗ[K] W) → ℂ) :
    l2NormSq (fun B =>
      xDerivative ψ hψ X 0
        (fun A => g (xCoordinateInputEquiv eV eW A)) B) =
      l2NormSq (xDerivative ψ hψ (xCoordinateFrequencyEquiv eW eV X) 0 g) := by
  let hR := xCoordinateFrequency_range eW eV X
  let hK := (xCoordinateFrequency_ker eW eV X).symm
  let α := ((U ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X))
  let β := ((V ⧸ LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) →ₗ[K]
    (LinearMap.ker (xCoordinateFrequencyEquiv eW eV X)))
  let eQ := xCoordinateQuotientEquiv eV (LinearMap.range X)
    (LinearMap.range (xCoordinateFrequencyEquiv eW eV X)) hR
  let eK := xCoordinateKernelEquiv eW eV X hK
  let eOut : α ≃ₗ[K] β := eQ.arrowCongr eK
  let heOut : α ≃ β := eOut.toEquiv
  let L : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun h B => xDerivative ψ hψ X 0
        (fun A => h (xCoordinateInputEquiv eV eW A)) B
      map_add' := by
        intro f h
        funext B
        change xDerivative ψ hψ X 0
            (fun A => (f + h) (xCoordinateInputEquiv eV eW A)) B = _
        have hfh : (fun A => (f + h) (xCoordinateInputEquiv eV eW A)) =
            (fun A => f (xCoordinateInputEquiv eV eW A)) +
              (fun A => h (xCoordinateInputEquiv eV eW A)) := by
          funext A
          simp
        rw [hfh, xDerivative_add]
      map_smul' := by
        intro c f
        funext B
        change xDerivative ψ hψ X 0
            (fun A => (c • f) (xCoordinateInputEquiv eV eW A)) B = _
        have hcf : (fun A => (c • f) (xCoordinateInputEquiv eV eW A)) =
            c • (fun A => f (xCoordinateInputEquiv eV eW A)) := by
          funext A
          simp
        rw [hcf, xDerivative_smul]
        rfl }
  let Rop : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun h B => xDerivative ψ hψ
        (xCoordinateFrequencyEquiv eW eV X) 0 h (eOut B)
      map_add' := by
        intro f h
        funext B
        rw [xDerivative_add]
        simp
      map_smul' := by
        intro c f
        funext B
        rw [xDerivative_smul]
        rfl }
  have hop : L = Rop := by
    apply (traceCharBasis (K := K) (V := V) (W := W) ψ hψ).ext
    intro Y
    rw [traceCharBasis_apply]
    funext B
    exact xDerivative_coordinate_trace ψ hψ eW eV X Y B
  have hLR : L g = Rop g := LinearMap.congr_fun hop g
  rw [show (fun B => xDerivative ψ hψ X 0
      (fun A => g (xCoordinateInputEquiv eV eW A)) B) = L g by rfl]
  rw [hLR]
  rw [show Rop g = (fun B => xDerivative ψ hψ
      (xCoordinateFrequencyEquiv eW eV X) 0 g (heOut B)) by rfl]
  exact xCoordinate_l2NormSq_comp heOut
    (fun B => xDerivative ψ hψ (xCoordinateFrequencyEquiv eW eV X) 0 g B)

end Grassmann.EKL
