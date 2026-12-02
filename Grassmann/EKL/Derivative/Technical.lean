import Grassmann.EKL.Switching.FourthMoment
import Grassmann.EKL.CompositionBounds
import Grassmann.EKL.Derivative.XFibre
import Grassmann.EKL.Derivative.Transport
import Grassmann.EKL.Laplacian.PolynomialGlobalness
import Grassmann.EKL.Derivative.Cutoffs

/-!
# The technical induction step for the EKL Bonami lemma

The inductive estimate of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on
spaces of linear maps* (EKL) bounding the translation-averaged fourth moment of an `X`-derivative
after a hybrid derivative (`technical_xDerivative_induction_bound`), together with its ingredients:
the composition of two derivatives in canonical coordinates, the degree cutoff for hybrid
derivatives, the order count `≤ 2 d` for the switching fibres, and the pointwise switching estimate.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance technicalFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance technicalFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance technicalFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance technicalFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance technicalFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance technicalFiniteSubmodule (Q : Submodule K W) : Finite Q :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance technicalFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance technicalFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance technicalFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance technicalFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance technicalFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance technicalFintypeMap (P : Submodule K V) (Q : Submodule K W) :
  Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance technicalFiniteNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Finite (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
local instance technicalFintypeNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Fintype (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Fintype.ofFinite _
local instance technicalFintypeVIndex (V₁ V₂ : Submodule K V) :
    Fintype (switchingVIndex V₁ V₂) :=
  Fintype.ofInjective (fun i => i.1) Subtype.val_injective
local instance technicalFintypeWIndex (W₁ W₂ : Submodule K W) :
    Fintype (switchingWIndex W₁ W₂) :=
  Fintype.ofInjective (fun i => i.1) Subtype.val_injective

local instance technicalFiniteQuotGeneric {E : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    (P : Submodule K E) : Finite (E ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

local instance technicalFiniteMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
    Finite ((E ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (E ⧸ P) →ₗ[K] Q => (f : (E ⧸ P) → Q))
    DFunLike.coe_injective

local instance technicalFintypeMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
    Fintype ((E ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- In the canonical quotient and subspace coordinates, the `X`-derivative of two successive
hybrid derivatives has the same squared norm as the `X`-derivative of the single hybrid
derivative along `(R, S)` on the final quotient and subspace. -/
theorem xDerivative_composition_l2NormSq
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (P R : Submodule K V) (S Q : Submodule K W)
    (hPR : P ≤ R) (hSQ : S ≤ Q)
    (X : Q →ₗ[K] (V ⧸ P)) (T : V →ₗ[K] W)
    (A : (V ⧸ P) →ₗ[K] Q) (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq (xDerivative ψ hψ
      (restrictionFrequency X (R.map P.mkQ) (S.comap Q.subtype)) 0
      (hybridDerivative ψ hψ (R.map P.mkQ) (S.comap Q.subtype) A
        (hybridDerivative ψ hψ P Q T f))) =
    l2NormSq (xDerivative ψ hψ
      ((Submodule.factor hPR).comp (X.comp (Submodule.inclusion hSQ))) 0
      (hybridDerivative ψ hψ R S
        (compositionLiftTranslation P Q A + T) f)) := by
  classical
  let eV := compositionQuotientEquiv P R hPR
  let eW := compositionSubtypeEquiv S Q hSQ
  let Z := restrictionFrequency X (R.map P.mkQ) (S.comap Q.subtype)
  let Y := (Submodule.factor hPR).comp (X.comp (Submodule.inclusion hSQ))
  have hfreq : xCoordinateFrequencyEquiv eW eV Z = Y := by
    ext z
    change eV (Z (eW.symm z)) = Y z
    change (Submodule.quotientQuotientEquivQuotientAux P R hPR)
        (Submodule.Quotient.mk (X (eW.symm z : Q)) :
          (V ⧸ P) ⧸ R.map P.mkQ) =
      (Submodule.factor hPR) (X ((Submodule.inclusion hSQ) z))
    rw [Submodule.quotientQuotientEquivQuotientAux_mk]
    rfl
  let g₀ := hybridDerivative ψ hψ (R.map P.mkQ)
    (S.comap Q.subtype) A (hybridDerivative ψ hψ P Q T f)
  let g₁ := hybridDerivative ψ hψ R S
    (compositionLiftTranslation P Q A + T) f
  have hcomp := hybridDerivative_composition ψ hψ P R S Q
    hPR hSQ T A f
  have hfun : g₀ = fun B => g₁ ((eV.arrowCongr eW) B) := by
    funext B
    have hB := congrFun hcomp ((eV.arrowCongr eW) B)
    change g₀ B = g₁ ((eV.arrowCongr eW) B)
    dsimp [g₁]
    rw [← hB]
    change g₀ B = g₀
      ((eW.symm.toLinearMap.comp
        (((eV.arrowCongr eW) B).comp eV.toLinearMap)))
    congr 1
    ext z
    simp
  have hcov := xDerivative_l2NormSq_coordinateInvariant ψ hψ eW eV Z g₁
  rw [hfreq] at hcov
  have hinput : xCoordinateInputEquiv eV eW = eV.arrowCongr eW := rfl
  rw [hinput, hfun.symm] at hcov
  simpa [Z, Y] using hcov

theorem l2NormSq_cast_domain.{u} {A B : Type u} [Fintype A] [Fintype B]
    (h : A = B) (g : A → ℂ) :
    l2NormSq (cast (congrArg (fun T => T → ℂ) h) g) = l2NormSq g := by
  subst B
  congr 1
  exact Subsingleton.elim _ _

/-- The normalized squared `L²`-norm of a switching restriction triple term equals that of the
corresponding `X`-derivative of the hybrid derivative along `(V₂, W₂)`. -/
theorem restrictionTripleTerm_l2NormSq_eq_xDerivative_normal
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype})
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq (restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T f) =
      l2NormSq (xDerivative ψ hψ X.1 0
        (hybridDerivative ψ hψ V₂ W₂ T f)) := by
  let D := (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K]
    (LinearMap.ker X.1))
  let C := (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
    (W₁.comap W₂.subtype))
  let hdom : D = C := by
    dsimp [D, C]
    rw [X.property.1, X.property.2]
  let htypes : (D → ℂ) = (C → ℂ) :=
    congrArg (fun Z => Z → ℂ) hdom
  let g : D → ℂ := xDerivative ψ hψ X.1 0
    (hybridDerivative ψ hψ V₂ W₂ T f)
  let gc : C → ℂ := cast htypes g
  let e : ((V ⧸ V₁) →ₗ[K] W₁) ≃ₗ[K] C :=
    (compositionQuotientEquiv V₂ V₁ hV).symm.arrowCongr
      (compositionSubtypeEquiv W₁ W₂ hW).symm
  have hrt :
      (fun B => restrictionTripleTerm ψ hψ V₁ W₁
        V₂ W₂ hV hW X T f B) =
      (fun B => gc (e B)) := by
    funext B
    rfl
  have hcast : l2NormSq gc =
      l2NormSq g := by
    dsimp [gc]
    exact l2NormSq_cast_domain hdom g
  simp_rw [hrt]
  unfold l2NormSq
  change (∑ B : ((V ⧸ V₁) →ₗ[K] W₁),
      ‖gc (e.toEquiv B)‖ ^ 2) /
      (Fintype.card ((V ⧸ V₁) →ₗ[K] W₁) : ℝ) =
    l2NormSq g
  rw [Fintype.card_congr e.toEquiv]
  rw [e.toEquiv.sum_comp (fun c => ‖gc c‖ ^ 2)]
  exact hcast

/-- A hybrid derivative of a function of degree at most `d` vanishes when the derivative order
`dim V₁ + codim W₁` exceeds `d`.  This is the coefficient form of the degree cutoff used to
discard the switching fibres that do not contribute. -/
theorem hybridDerivative_cutoff_zero
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (T : V →ₗ[K] W) (g : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) →
        semanticCoeff ψ hψ g Y = 0)
    (hsize : d < Module.finrank K V₁ +
      (Module.finrank K W - Module.finrank K W₁)) :
    hybridDerivative ψ hψ V₁ W₁ T g = 0 := by
  funext A
  simp only [hybridDerivative, Pi.zero_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro Y hY
  have hret : derivativeRetained Y V₁ W₁ :=
    (Finset.mem_filter.mp hY).2
  have hlin := linearAlgebraic_rank Y V₁ W₁ hret.1 hret.2
  have hlt : d < Module.finrank K (LinearMap.range Y) := by
    omega
  simp [hdeg Y hlt]

/-- The quotient/subspace output order used by the switching argument is `2 * rank X + t`, so
under the size hypotheses it is at most `2 * d`.  This is the rank–nullity cancellation behind
the `2 * d` bound fed to the switching count. -/
theorem technical_switching_order_bound
    (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) (d r : ℕ)
    (P' : Submodule K ((V ⧸ P) ⧸ LinearMap.range X))
    (Q' : Submodule K (LinearMap.ker X))
    (hr : r = d - (Module.finrank K P +
      (Module.finrank K W - Module.finrank K Q) +
      Module.finrank K (LinearMap.range X)))
    (hsize : Module.finrank K P +
      (Module.finrank K W - Module.finrank K Q) +
      Module.finrank K (LinearMap.range X) ≤ d)
    (ht : Module.finrank K P' +
      (Module.finrank K (LinearMap.ker X) - Module.finrank K Q') ≤ r) :
    Module.finrank K (P'.comap (LinearMap.range X).mkQ) +
      (Module.finrank K Q -
        Module.finrank K (Q'.map (LinearMap.ker X).subtype)) ≤ 2 * d := by
  have horder := finrank_restriction_order_eq
    (LinearMap.range X) (LinearMap.ker X) P' Q'
  have hrank := LinearMap.finrank_range_add_finrank_ker X
  rw [horder]
  omega

/-- The pointwise switching estimate applied after the lower-degree induction hypothesis: EKL's
switching fourth-moment step, including the cutoff for the zero fibre. -/
theorem technical_switching_pointwise_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) →
        semanticCoeff ψ hψ f Y = 0)
    (hsize : Module.finrank K P +
      (Module.finrank K W - Module.finrank K Q) +
      Module.finrank K (LinearMap.range X) ≤ d)
    (P' : Submodule K ((V ⧸ P) ⧸ LinearMap.range X))
    (Q' : Submodule K (LinearMap.ker X))
    (S : ((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X))
    (T : V →ₗ[K] W) :
      (l2NormSq (hybridDerivative ψ hψ P' Q' S
        (xDerivative ψ hψ X 0
          (hybridDerivative ψ hψ P Q T f)))) ^ 2 ≤
      (Nat.card K : ℝ) ^ (6 * d * Module.finrank K (LinearMap.range X)) *
        ∑ V₃ : switchingVIndex (LinearMap.range X)
            (P'.comap (LinearMap.range X).mkQ),
          ∑ W₃ : switchingWIndex (LinearMap.ker X)
              (Q'.map (LinearMap.ker X).subtype),
            (l2NormSq (switchingRightTerm ψ hψ (LinearMap.range X)
              (LinearMap.ker X) (P'.comap (LinearMap.range X).mkQ)
              (Q'.map (LinearMap.ker X).subtype) X rfl rfl
              V₃ W₃
              (0 + compositionLiftTranslation (LinearMap.range X)
                (LinearMap.ker X) S)
              (hybridDerivative ψ hψ P Q T f))) ^ 2 := by
  let r := d - (Module.finrank K P +
    (Module.finrank K W - Module.finrank K Q) +
    Module.finrank K (LinearMap.range X))
  have hV : LinearMap.range X ≤ P'.comap (LinearMap.range X).mkQ := by
    intro z hz
    change (LinearMap.range X).mkQ z ∈ P'
    have hz0 : (LinearMap.range X).mkQ z = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range X)).2 hz
    rw [hz0]
    exact P'.zero_mem
  have hW : Q'.map (LinearMap.ker X).subtype ≤ LinearMap.ker X := by
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    exact y.property
  have hmap :
      (P'.comap (LinearMap.range X).mkQ).map (LinearMap.range X).mkQ = P' := by
    exact Submodule.map_comap_eq_self (by simp)
  have hcomap :
      (Q'.map (LinearMap.ker X).subtype).comap (LinearMap.ker X).subtype = Q' := by
    exact Submodule.comap_map_eq_self (by simp)
  have hzero : hybridDerivative ψ hψ P' Q' S
        (xDerivative ψ hψ X 0
        (hybridDerivative ψ hψ P Q T f)) = 0 ∨
      Module.finrank K P' +
        (Module.finrank K (LinearMap.ker X) - Module.finrank K Q') ≤ r := by
    by_cases hz : hybridDerivative ψ hψ P' Q' S
        (xDerivative ψ hψ X 0
          (hybridDerivative ψ hψ P Q T f)) = 0
    · exact Or.inl hz
    · right
      by_contra ht
      have hc := hybridDerivative_cutoff_zero ψ hψ P' Q' S
        (xDerivative ψ hψ X 0
          (hybridDerivative ψ hψ P Q T f)) r
        (by
          intro Y hY
          have hradd : r + (Module.finrank K P +
              (Module.finrank K W - Module.finrank K Q) +
              Module.finrank K (LinearMap.range X)) = d := by
            dsimp [r]
            exact Nat.sub_add_cancel hsize
          have hlt := Nat.add_lt_add_right hY
            (Module.finrank K P +
              (Module.finrank K W - Module.finrank K Q) +
              Module.finrank K (LinearMap.range X))
          rw [hradd] at hlt
          exact xDerivative_hybrid_degree_cutoff ψ hψ P Q X T f d hdeg Y
            (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlt))
        (by
          have ht' : r < Module.finrank K P' +
              (Module.finrank K (LinearMap.ker X) - Module.finrank K Q') :=
            Nat.lt_of_not_ge ht
          omega)
      exact hz hc
  rcases hzero with hz | ht
  · rw [hz]
    simp [l2NormSq]
    positivity
  · have hsz : Module.finrank K (P'.comap (LinearMap.range X).mkQ) +
        (Module.finrank K Q -
          Module.finrank K (Q'.map (LinearMap.ker X).subtype)) ≤ 2 * d := by
      apply technical_switching_order_bound P Q X d r P' Q' rfl hsize ht
    have hs := switching_fourth_moment_bound ψ hψ (LinearMap.range X)
      (LinearMap.ker X) (P'.comap (LinearMap.range X).mkQ)
      (Q'.map (LinearMap.ker X).subtype) X rfl rfl hV hW
      (Module.finrank K (LinearMap.range X)) d rfl hsz 0 S
      (hybridDerivative ψ hψ P Q T f)
    have hcast :
        cast (congrArg (fun Z => Z → ℂ)
          (by rw [show LinearMap.range X = LinearMap.range X from rfl,
            show LinearMap.ker X = LinearMap.ker X from rfl]))
          (xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ P Q T f)) =
          xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ P Q T f) := by
      rfl
    unfold switchingLeftTerm at hs
    rw [compositionTransportFunction_l2NormSq] at hs
    rw [hcast] at hs
    rw [hmap, hcomap] at hs
    exact hs

/-- The technical induction step of EKL.  The induction hypothesis `hIH` is the lower-degree
estimate at degree `d - (dim P + codim Q + rank X)`, with its full sum over the two subspaces and
the translation.  The conclusion bounds the translation-averaged fourth moment of the
`X`-derivative after the `(P, Q)` hybrid derivative by a sum over the pairs `(R, S)` with
`P ≤ R`, `S ≤ Q` that are incident to `X`, keeping only the canonical frequency attached to each
such pair.

The proof uses, in order, the induction hypothesis, the finite reindexing by
`mapIic`/`comapMkQRelIso`, the switching estimate with order bound `2 * d`, the coordinate
flattening `xDerivative_composition_l2NormSq`, and the reindexing of the translation by
`Equiv.addRight`.  All translation and subspace variables stay summed throughout. -/
theorem technical_xDerivative_induction_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) →
        semanticCoeff ψ hψ f Y = 0)
    (hpositive : 0 < Module.finrank K P +
      (Module.finrank K W - Module.finrank K Q) +
      Module.finrank K (LinearMap.range X))
    (hsize : Module.finrank K P +
      (Module.finrank K W - Module.finrank K Q) +
      Module.finrank K (LinearMap.range X) ≤ d)
    (hIH : ∀ (g : (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
        (LinearMap.ker X)) → ℂ),
      (∀ Y : (LinearMap.ker X) →ₗ[K]
          ((V ⧸ P) ⧸ LinearMap.range X),
        (d - (Module.finrank K P +
          (Module.finrank K W - Module.finrank K Q) +
          Module.finrank K (LinearMap.range X))) <
            Module.finrank K (LinearMap.range Y) →
          semanticCoeff ψ hψ g Y = 0) →
      l2NormSq (fun A => g A * g A) ≤
        (Nat.card K : ℝ) ^ (100 *
          (d - (Module.finrank K P +
            (Module.finrank K W - Module.finrank K Q) +
            Module.finrank K (LinearMap.range X))) ^ 2) *
          ∑ P' : Submodule K ((V ⧸ P) ⧸ LinearMap.range X),
            ∑ Q' : Submodule K (LinearMap.ker X),
              ∑ S : ((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                  (LinearMap.ker X),
                (l2NormSq (hybridDerivative ψ hψ P' Q' S g)) ^ 2 /
                  (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                    (LinearMap.ker X)) : ℝ))
    : (∑ T : V →ₗ[K] W,
        l2NormSq (fun A =>
          xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ P Q T f) A *
          xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ P Q T f) A)) /
          (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      (Nat.card K : ℝ) ^
          (100 * (d - (Module.finrank K P +
            (Module.finrank K W - Module.finrank K Q) +
            Module.finrank K (LinearMap.range X))) ^ 2 +
            6 * d * Module.finrank K (LinearMap.range X)) *
        ∑ R : {R : Submodule K V // P ≤ R},
          ∑ S : {S : Submodule K W // S ≤ Q},
            if R.1 ⊓ (LinearMap.range X).comap P.mkQ = P ∧
                S.1 ⊔ (LinearMap.ker X).map Q.subtype = Q then
              (∑ T : V →ₗ[K] W,
                (l2NormSq (xDerivative ψ hψ
                  ((Submodule.factor R.2).comp
                    (X.comp (Submodule.inclusion S.2))) 0
                  (hybridDerivative ψ hψ R.1 S.1 T f))) ^ 2) /
                (Fintype.card (V →ₗ[K] W) : ℝ)
            else 0 := by
  let r := d - (Module.finrank K P +
    (Module.finrank K W - Module.finrank K Q) +
    Module.finrank K (LinearMap.range X))
  have hpoint (T : V →ₗ[K] W) :
      l2NormSq (fun A =>
        xDerivative ψ hψ X 0
          (hybridDerivative ψ hψ P Q T f) A *
        xDerivative ψ hψ X 0
          (hybridDerivative ψ hψ P Q T f) A) ≤
      (Nat.card K : ℝ) ^ (100 * r ^ 2) *
        ∑ P' : Submodule K ((V ⧸ P) ⧸ LinearMap.range X),
          ∑ Q' : Submodule K (LinearMap.ker X),
            ∑ S : ((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                (LinearMap.ker X),
              (l2NormSq (hybridDerivative ψ hψ P' Q' S
                (xDerivative ψ hψ X 0
                  (hybridDerivative ψ hψ P Q T f)))) ^ 2 /
                (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                  (LinearMap.ker X)) : ℝ) := by
    let gT := xDerivative ψ hψ X 0
      (hybridDerivative ψ hψ P Q T f)
    have hcut : ∀ Y : (LinearMap.ker X) →ₗ[K]
        ((V ⧸ P) ⧸ LinearMap.range X),
        r < Module.finrank K (LinearMap.range Y) →
          semanticCoeff ψ hψ gT Y = 0 := by
      intro Y hY
      apply xDerivative_hybrid_degree_cutoff ψ hψ P Q X T f d hdeg Y
      dsimp [r] at hY ⊢
      omega
    have hi := hIH gT hcut
    simpa [gT, r] using hi
  have hhalf :
      (∑ T : V →ₗ[K] W,
        l2NormSq (fun A =>
          xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ P Q T f) A *
          xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ P Q T f) A)) /
          (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      (Nat.card K : ℝ) ^ (100 * r ^ 2) *
        ∑ P' : Submodule K ((V ⧸ P) ⧸ LinearMap.range X),
          ∑ Q' : Submodule K (LinearMap.ker X),
            ∑ S : ((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                (LinearMap.ker X),
              ((∑ T : V →ₗ[K] W,
                (l2NormSq (hybridDerivative ψ hψ P' Q' S
                  (xDerivative ψ hψ X 0
                    (hybridDerivative ψ hψ P Q T f)))) ^ 2) /
                (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                  (LinearMap.ker X)) : ℝ)) /
              (Fintype.card (V →ₗ[K] W) : ℝ) := by
    have hsum := Finset.sum_le_sum (fun T (_ : T ∈
        (Finset.univ : Finset (V →ₗ[K] W))) => hpoint T)
    calc
      _ ≤ (∑ T : V →ₗ[K] W,
          (Nat.card K : ℝ) ^ (100 * r ^ 2) *
            ∑ P' : Submodule K ((V ⧸ P) ⧸ LinearMap.range X),
              ∑ Q' : Submodule K (LinearMap.ker X),
                ∑ S : ((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                    (LinearMap.ker X),
                  (l2NormSq (hybridDerivative ψ hψ P' Q' S
                    (xDerivative ψ hψ X 0
                      (hybridDerivative ψ hψ P Q T f)))) ^ 2 /
                    (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                      (LinearMap.ker X)) : ℝ)) /
            (Fintype.card (V →ₗ[K] W) : ℝ) := by
        exact div_le_div_of_nonneg_right hsum (by positivity)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        simp_rw [Finset.sum_div]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro P' hP'
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Q' hQ'
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S hS
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring
  -- Apply the pointwise switching bound on the quotient/range and kernel subspaces.
  -- The following covariance identities flatten its right terms into canonical
  -- incident-pair derivatives before averaging out the translated anchor.
  let U := V ⧸ P
  let V₁ := LinearMap.range X
  let H := LinearMap.ker X
  have hlocal (P' : Submodule K (U ⧸ V₁))
      (Q' : Submodule K H)
      (S : (U ⧸ V₁) →ₗ[K] H) (T : V →ₗ[K] W) :
      (l2NormSq (hybridDerivative ψ hψ P' Q' S
        (xDerivative ψ hψ X 0
          (hybridDerivative ψ hψ P Q T f)))) ^ 2 ≤
      (Nat.card K : ℝ) ^ (6 * d * Module.finrank K V₁) *
        ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
          ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
            (l2NormSq (switchingRightTerm ψ hψ V₁ H
              (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
              V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
              (hybridDerivative ψ hψ P Q T f))) ^ 2 := by
    exact technical_switching_pointwise_bound ψ hψ P Q X f d hdeg hsize
      P' Q' S T

  have hright (P' : Submodule K (U ⧸ V₁))
      (Q' : Submodule K H)
      (S : (U ⧸ V₁) →ₗ[K] H) (T : V →ₗ[K] W)
      (V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ))
      (W₃ : switchingWIndex H (Q'.map H.subtype))
      (hPR : P ≤ V₃.val.comap P.mkQ)
      (hSQ : W₃.val.map Q.subtype ≤ Q) :
      l2NormSq (switchingRightTerm ψ hψ V₁ H
        (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
        V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
        (hybridDerivative ψ hψ P Q T f)) =
      l2NormSq (xDerivative ψ hψ
        ((Submodule.factor hPR).comp
          (X.comp (Submodule.inclusion hSQ))) 0
        (hybridDerivative ψ hψ (V₃.val.comap P.mkQ)
          (W₃.val.map Q.subtype)
            (compositionLiftTranslation P Q
            (0 + compositionLiftTranslation V₁ H S) + T) f)) := by
    let A := 0 + compositionLiftTranslation V₁ H S
    rw [switchingRightTerm, restrictionTripleTerm_l2NormSq_eq_xDerivative_normal]
    change l2NormSq (xDerivative ψ hψ
      (restrictionFrequency X V₃.1 W₃.1) 0
      (hybridDerivative ψ hψ V₃.1 W₃.1 A
        (hybridDerivative ψ hψ P Q T f))) = _
    have h := xDerivative_composition_l2NormSq ψ hψ P
      (V₃.1.comap P.mkQ) (W₃.1.map Q.subtype) Q
      hPR hSQ X T A f
    have hm : (V₃.1.comap P.mkQ).map P.mkQ = V₃.1 :=
      Submodule.map_comap_eq_self (by simp)
    have hc : (W₃.1.map Q.subtype).comap Q.subtype = W₃.1 :=
      Submodule.comap_map_eq_self (by simp)
    let N (R₀ : Submodule K U) (S₀ : Submodule K Q) : ℝ :=
      l2NormSq (xDerivative ψ hψ (restrictionFrequency X R₀ S₀) 0
        (hybridDerivative ψ hψ R₀ S₀ A
          (hybridDerivative ψ hψ P Q T f)))
    change N ((V₃.1.comap P.mkQ).map P.mkQ)
        ((W₃.1.map Q.subtype).comap Q.subtype) = _ at h
    rw [hm, hc] at h
    exact h

  have hagg (P' : Submodule K (U ⧸ V₁))
      (Q' : Submodule K H)
      (S : (U ⧸ V₁) →ₗ[K] H) :
      ((∑ T : V →ₗ[K] W,
        (l2NormSq (hybridDerivative ψ hψ P' Q' S
          (xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ P Q T f)))) ^ 2) /
          (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
            (LinearMap.ker X)) : ℝ)) /
        (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      (Nat.card K : ℝ) ^ (6 * d * Module.finrank K V₁) *
        ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
          ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
            (((∑ T : V →ₗ[K] W,
              (l2NormSq (switchingRightTerm ψ hψ V₁ H
                (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
                V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
                (hybridDerivative ψ hψ P Q T f))) ^ 2) /
              (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                (LinearMap.ker X)) : ℝ)) /
            (Fintype.card (V →ₗ[K] W) : ℝ)) := by
    have hsum := Finset.sum_le_sum (fun T (_ : T ∈
        (Finset.univ : Finset (V →ₗ[K] W))) => hlocal P' Q' S T)
    calc
      _ ≤ ((∑ T : V →ₗ[K] W,
          (Nat.card K : ℝ) ^ (6 * d * Module.finrank K V₁) *
            ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
              ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
                (l2NormSq (switchingRightTerm ψ hψ V₁ H
                  (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
                  V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
                  (hybridDerivative ψ hψ P Q T f))) ^ 2) /
          (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
            (LinearMap.ker X)) : ℝ)) /
        (Fintype.card (V →ₗ[K] W) : ℝ) := by
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hsum (by positivity)) (by positivity)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        simp_rw [Finset.sum_div]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro V₃ hV₃
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro W₃ hW₃
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring

  have hglobal :
      (Nat.card K : ℝ) ^ (100 * r ^ 2) *
        ∑ P' : Submodule K (U ⧸ V₁),
          ∑ Q' : Submodule K H,
            ∑ S : (U ⧸ V₁) →ₗ[K] H,
              ((∑ T : V →ₗ[K] W,
                (l2NormSq (hybridDerivative ψ hψ P' Q' S
                  (xDerivative ψ hψ X 0
                    (hybridDerivative ψ hψ P Q T f)))) ^ 2) /
                (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                  (LinearMap.ker X)) : ℝ)) /
              (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      (Nat.card K : ℝ) ^ (100 * r ^ 2) *
        ∑ P' : Submodule K (U ⧸ V₁),
          ∑ Q' : Submodule K H,
            ∑ S : (U ⧸ V₁) →ₗ[K] H,
              (Nat.card K : ℝ) ^ (6 * d * Module.finrank K V₁) *
                ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
                  ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
                    (((∑ T : V →ₗ[K] W,
                      (l2NormSq (switchingRightTerm ψ hψ V₁ H
                        (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
                        V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
                        (hybridDerivative ψ hψ P Q T f))) ^ 2) /
                      (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                        (LinearMap.ker X)) : ℝ)) /
                    (Fintype.card (V →ₗ[K] W) : ℝ)) := by
    have hs :
        ∑ P' : Submodule K (U ⧸ V₁),
          ∑ Q' : Submodule K H,
            ∑ S : (U ⧸ V₁) →ₗ[K] H,
              ((∑ T : V →ₗ[K] W,
                (l2NormSq (hybridDerivative ψ hψ P' Q' S
                  (xDerivative ψ hψ X 0
                    (hybridDerivative ψ hψ P Q T f)))) ^ 2) /
                (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                  (LinearMap.ker X)) : ℝ)) /
              (Fintype.card (V →ₗ[K] W) : ℝ) ≤
        ∑ P' : Submodule K (U ⧸ V₁),
          ∑ Q' : Submodule K H,
            ∑ S : (U ⧸ V₁) →ₗ[K] H,
              (Nat.card K : ℝ) ^ (6 * d * Module.finrank K V₁) *
                ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
                  ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
                    (((∑ T : V →ₗ[K] W,
                      (l2NormSq (switchingRightTerm ψ hψ V₁ H
                        (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
                        V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
                        (hybridDerivative ψ hψ P Q T f))) ^ 2) /
                      (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                        (LinearMap.ker X)) : ℝ)) /
                    (Fintype.card (V →ₗ[K] W) : ℝ)) := by
      exact Finset.sum_le_sum (fun P' (_ : P' ∈ (Finset.univ :
          Finset (Submodule K (U ⧸ V₁)))) =>
        Finset.sum_le_sum (fun Q' (_ : Q' ∈ (Finset.univ :
            Finset (Submodule K H))) =>
          Finset.sum_le_sum (fun S (_ : S ∈ (Finset.univ :
              Finset ((U ⧸ V₁) →ₗ[K] H))) => hagg P' Q' S)))
    exact mul_le_mul_of_nonneg_left hs (by positivity)

  have hfirst := hhalf.trans hglobal

  have hright_sum (P' : Submodule K (U ⧸ V₁))
      (Q' : Submodule K H) (S : (U ⧸ V₁) →ₗ[K] H)
      (V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ))
      (W₃ : switchingWIndex H (Q'.map H.subtype))
      (hPR : P ≤ V₃.1.comap P.mkQ)
      (hSQ : W₃.1.map Q.subtype ≤ Q) :
      (∑ T : V →ₗ[K] W,
        (l2NormSq (switchingRightTerm ψ hψ V₁ H
          (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
          V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
          (hybridDerivative ψ hψ P Q T f))) ^ 2) =
      ∑ T : V →ₗ[K] W,
        (l2NormSq (xDerivative ψ hψ
          ((Submodule.factor hPR).comp (X.comp (Submodule.inclusion hSQ))) 0
          (hybridDerivative ψ hψ (V₃.1.comap P.mkQ)
            (W₃.1.map Q.subtype)
            (compositionLiftTranslation P Q
              (0 + compositionLiftTranslation V₁ H S) + T) f))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro T hT
    exact congrArg (fun z : ℝ => z ^ 2)
      (hright P' Q' S T V₃ W₃ hPR hSQ)

  have hcanonical :
      (Nat.card K : ℝ) ^ (100 * r ^ 2) *
        ∑ P' : Submodule K (U ⧸ V₁),
          ∑ Q' : Submodule K H,
            ∑ S : (U ⧸ V₁) →ₗ[K] H,
              (Nat.card K : ℝ) ^ (6 * d * Module.finrank K V₁) *
                ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
                  ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
                    (((∑ T : V →ₗ[K] W,
                      (l2NormSq (switchingRightTerm ψ hψ V₁ H
                        (P'.comap V₁.mkQ) (Q'.map H.subtype) X rfl rfl
                        V₃ W₃ (0 + compositionLiftTranslation V₁ H S)
                        (hybridDerivative ψ hψ P Q T f))) ^ 2) /
                      (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                        (LinearMap.ker X)) : ℝ)) /
                    (Fintype.card (V →ₗ[K] W) : ℝ)) =
      (Nat.card K : ℝ) ^ (100 * r ^ 2) *
        ∑ P' : Submodule K (U ⧸ V₁),
          ∑ Q' : Submodule K H,
            ∑ S : (U ⧸ V₁) →ₗ[K] H,
              (Nat.card K : ℝ) ^ (6 * d * Module.finrank K V₁) *
                ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
                  ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
                    (((∑ T : V →ₗ[K] W,
                      (l2NormSq (xDerivative ψ hψ
                        ((Submodule.factor (show P ≤ V₃.1.comap P.mkQ from by
                          intro z hz
                          change P.mkQ z ∈ V₃.1
                          have hz0 : P.mkQ z = 0 :=
                            (Submodule.Quotient.mk_eq_zero P).2 hz
                          rw [hz0]
                          exact V₃.1.zero_mem)).comp
                          (X.comp (Submodule.inclusion (show
                            W₃.1.map Q.subtype ≤ Q from by
                              intro z hz
                              rcases hz with ⟨y, hy, rfl⟩
                              exact y.property)))) 0
                        (hybridDerivative ψ hψ (V₃.1.comap P.mkQ)
                          (W₃.1.map Q.subtype)
                          (compositionLiftTranslation P Q
                            (0 + compositionLiftTranslation V₁ H S) + T) f))) ^ 2) /
                      (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
                        (LinearMap.ker X)) : ℝ)) /
                    (Fintype.card (V →ₗ[K] W) : ℝ)) := by
    apply congrArg (fun z : ℝ => (Nat.card K : ℝ) ^ (100 * r ^ 2) * z)
    apply Finset.sum_congr rfl
    intro P' hP'
    apply Finset.sum_congr rfl
    intro Q' hQ'
    apply Finset.sum_congr rfl
    intro S hS
    apply congrArg (fun z : ℝ => (Nat.card K : ℝ) ^
      (6 * d * Module.finrank K V₁) * z)
    apply Finset.sum_congr rfl
    intro V₃ hV₃
    apply Finset.sum_congr rfl
    intro W₃ hW₃
    have hPR : P ≤ V₃.1.comap P.mkQ := by
      intro z hz
      change P.mkQ z ∈ V₃.1
      have hz0 : P.mkQ z = 0 :=
        (Submodule.Quotient.mk_eq_zero P).2 hz
      rw [hz0]
      exact V₃.1.zero_mem
    have hSQ : W₃.1.map Q.subtype ≤ Q := by
      intro z hz
      rcases hz with ⟨y, hy, rfl⟩
      exact y.property
    rw [hright_sum P' Q' S V₃ W₃ hPR hSQ]

  have hsecond := hfirst.trans_eq hcanonical

  have hcancel
      (a : ((U ⧸ V₁) →ₗ[K] H) → (V →ₗ[K] W))
      (F : (V →ₗ[K] W) → ℝ) :
      (∑ s : (U ⧸ V₁) →ₗ[K] H, ((∑ t : V →ₗ[K] W,
        F (a s + t)) /
        (Fintype.card ((U ⧸ V₁) →ₗ[K] H) : ℝ)) /
          (Fintype.card (V →ₗ[K] W) : ℝ)) =
        (∑ t : V →ₗ[K] W, F t) /
          (Fintype.card (V →ₗ[K] W) : ℝ) := by
    have hshift (s : (U ⧸ V₁) →ₗ[K] H) :
        (∑ t : V →ₗ[K] W, F (a s + t)) = ∑ t : V →ₗ[K] W, F t := by
      exact Equiv.sum_comp (Equiv.addLeft (a s)) F
    simp_rw [hshift]
    have hc : (Fintype.card ((U ⧸ V₁) →ₗ[K] H) : ℝ) ≠ 0 := by
      positivity
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

  have hcancelTerm (P' : Submodule K (U ⧸ V₁))
      (Q' : Submodule K H)
      (V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ))
      (W₃ : switchingWIndex H (Q'.map H.subtype))
      (hPR : P ≤ V₃.1.comap P.mkQ)
      (hSQ : W₃.1.map Q.subtype ≤ Q) :
      (∑ S : (U ⧸ V₁) →ₗ[K] H,
        ((∑ T : V →ₗ[K] W,
          (l2NormSq (xDerivative ψ hψ
            ((Submodule.factor hPR).comp
              (X.comp (Submodule.inclusion hSQ))) 0
            (hybridDerivative ψ hψ (V₃.1.comap P.mkQ)
              (W₃.1.map Q.subtype)
              (compositionLiftTranslation P Q
                (0 + compositionLiftTranslation V₁ H S) + T) f))) ^ 2) /
          (Fintype.card (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K]
            (LinearMap.ker X)) : ℝ)) /
        (Fintype.card (V →ₗ[K] W) : ℝ)) =
      (∑ T : V →ₗ[K] W,
        (l2NormSq (xDerivative ψ hψ
          ((Submodule.factor hPR).comp
            (X.comp (Submodule.inclusion hSQ))) 0
          (hybridDerivative ψ hψ (V₃.1.comap P.mkQ)
            (W₃.1.map Q.subtype) T f))) ^ 2) /
        (Fintype.card (V →ₗ[K] W) : ℝ) := by
    let a : ((U ⧸ V₁) →ₗ[K] H) → (V →ₗ[K] W) :=
      fun S => compositionLiftTranslation P Q
        (0 + compositionLiftTranslation V₁ H S)
    let F : (V →ₗ[K] W) → ℝ := fun T =>
      (l2NormSq (xDerivative ψ hψ
        ((Submodule.factor hPR).comp
          (X.comp (Submodule.inclusion hSQ))) 0
        (hybridDerivative ψ hψ (V₃.1.comap P.mkQ)
          (W₃.1.map Q.subtype) T f))) ^ 2
    simpa [a, F] using hcancel a F

  have hPR0 (P' : Submodule K (U ⧸ V₁))
      (V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ)) :
      P ≤ V₃.1.comap P.mkQ := by
    intro z hz
    change P.mkQ z ∈ V₃.val
    have hz0 : P.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero P).2 hz
    rw [hz0]
    exact V₃.val.zero_mem

  have hSQ0 (Q' : Submodule K H)
      (W₃ : switchingWIndex H (Q'.map H.subtype)) :
      W₃.1.map Q.subtype ≤ Q := by
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    exact y.property

  -- Apply the canonical right-term bound, then use `hcancelTerm` to remove the
  -- translated anchor via `Equiv.addLeft`. Inject the two complement families
  -- into the incident (R,S) sum and bound by the nonnegative target sum.
  apply hsecond.trans
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, P']
    enter [2, Q']
    rw [Finset.sum_comm]
    enter [2, V₃]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, P']
    enter [2, Q']
    enter [2, V₃]
    enter [2, W₃]
    rw [← Finset.mul_sum]
    rw [← Finset.mul_sum]
    rw [hcancelTerm P' Q' V₃ W₃ (hPR0 P' V₃) (hSQ0 Q' W₃)]

  let Source := Σ P' : Submodule K (U ⧸ V₁),
    Σ Q' : Submodule K H,
      Σ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
        switchingWIndex H (Q'.map H.subtype)
  let Target := Σ R : {R : Submodule K V // P ≤ R},
    {S : Submodule K W // S ≤ Q}
  let e : Source → Target := fun z =>
    ⟨⟨z.2.2.1.1.comap P.mkQ, hPR0 z.1 z.2.2.1⟩,
      ⟨z.2.2.2.1.map Q.subtype, hSQ0 z.2.1 z.2.2.2⟩⟩
  have he : Function.Injective e := by
    rintro ⟨P₁, ⟨Q₁, ⟨V₃₁, W₃₁⟩⟩⟩ ⟨P₂, ⟨Q₂, ⟨V₃₂, W₃₂⟩⟩⟩ h
    have hR : V₃₁.1.comap P.mkQ = V₃₂.1.comap P.mkQ :=
      congrArg (fun z : Target => z.1.1) h
    have hV : V₃₁.1 = V₃₂.1 := by
      calc
        V₃₁.1 = (V₃₁.1.comap P.mkQ).map P.mkQ :=
          (Submodule.map_comap_eq_self (by simp)).symm
        _ = (V₃₂.1.comap P.mkQ).map P.mkQ := by rw [hR]
        _ = V₃₂.1 := Submodule.map_comap_eq_self (by simp)
    have hP' : P₁.comap V₁.mkQ = P₂.comap V₁.mkQ := by
      rw [← V₃₁.2.2.1, ← V₃₂.2.2.1, hV]
    have hP : P₁ = P₂ :=
      (Submodule.comap_injective_of_surjective V₁.mkQ_surjective) hP'
    have hS : W₃₁.1.map Q.subtype = W₃₂.1.map Q.subtype :=
      congrArg (fun z : Target => z.2.1) h
    have hW : W₃₁.1 = W₃₂.1 := by
      calc
        W₃₁.1 = (W₃₁.1.map Q.subtype).comap Q.subtype :=
          (Submodule.comap_map_eq_self (by simp)).symm
        _ = (W₃₂.1.map Q.subtype).comap Q.subtype := by rw [hS]
        _ = W₃₂.1 := Submodule.comap_map_eq_self (by simp)
    have hQ' : Q₁.map H.subtype = Q₂.map H.subtype := by
      rw [← W₃₁.2.2.2, ← W₃₂.2.2.2, hW]
    have hQ : Q₁ = Q₂ :=
      (Submodule.map_injective_of_injective H.subtype_injective) hQ'
    subst P₂
    subst Q₂
    have hV' : V₃₁ = V₃₂ := Subtype.ext hV
    have hW' : W₃₁ = W₃₂ := Subtype.ext hW
    subst V₃₂
    subst W₃₂
    rfl
  have hsource (G : Source → ℝ) :
      (∑ P' : Submodule K (U ⧸ V₁),
        ∑ Q' : Submodule K H,
          ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
            ∑ W₃ : switchingWIndex H (Q'.map H.subtype),
              G ⟨P', ⟨Q', ⟨V₃, W₃⟩⟩⟩) = ∑ z : Source, G z := by
    symm
    rw [Fintype.sum_sigma]
    conv_lhs =>
      enter [2, P']
      rw [Fintype.sum_sigma]
    conv_lhs =>
      enter [2, P']
      enter [2, Q']
      rw [Fintype.sum_sigma]
  have htarget (G : Target → ℝ) :
      (∑ R : {R : Submodule K V // P ≤ R},
        ∑ S : {S : Submodule K W // S ≤ Q}, G ⟨R, S⟩) = ∑ z : Target, G z := by
    symm
    rw [Fintype.sum_sigma]
  let G : Source → ℝ := fun z =>
    (Nat.card K) ^ (100 * r ^ 2) *
      ((Nat.card K) ^ (6 * d * Module.finrank K V₁) *
        ((∑ T,
            (l2NormSq
                (xDerivative ψ hψ
                  ((Submodule.factor (hPR0 z.1 z.2.2.1)).comp
                    (X.comp (Submodule.inclusion (hSQ0 z.2.1 z.2.2.2)))) 0
                  (hybridDerivative ψ hψ
                    (z.2.2.1.1.comap P.mkQ)
                    (z.2.2.2.1.map Q.subtype) T f))) ^ 2) /
          (Fintype.card (V →ₗ[K] W) : ℝ)))
  let J : Target → ℝ := fun z =>
    (Nat.card K) ^
        (100 * (d -
          (Module.finrank K P +
            (Module.finrank K W - Module.finrank K Q) +
            Module.finrank K X.range)) ^ 2 +
          6 * d * Module.finrank K X.range) *
      if (z.1 : Submodule K V) ⊓ V₁.comap P.mkQ = P ∧
          (z.2 : Submodule K W) ⊔ H.map Q.subtype = Q then
        ((∑ T,
            (l2NormSq
                (xDerivative ψ hψ
                  ((Submodule.factor z.1.property).comp
                    (X.comp (Submodule.inclusion z.2.property))) 0
                  (hybridDerivative ψ hψ (z.1 : Submodule K V)
                    (z.2 : Submodule K W) T f))) ^ 2) /
          (Fintype.card (V →ₗ[K] W) : ℝ)
        )
      else 0
  have hL :
      (∑ P' : Submodule K (U ⧸ V₁),
        ∑ Q' : Submodule K H,
          ∑ V₃ : switchingVIndex V₁ (P'.comap V₁.mkQ),
            ∑ W₃ : switchingWIndex H (Q'.map H.subtype), G ⟨P', ⟨Q', ⟨V₃, W₃⟩⟩⟩) =
        ∑ z : Source, G z := hsource G
  have hR :
      (∑ R : {R : Submodule K V // P ≤ R},
        ∑ S : {S : Submodule K W // S ≤ Q}, J ⟨R, S⟩) = ∑ z : Target, J z := htarget J
  rw [hL, hR]
  apply Finset.sum_le_sum_of_injOn e he.injOn (by simp) ?_ ?_
  · intro z hz
    rcases z with ⟨P', Q', V₃, W₃⟩
    change {R : Submodule K U //
      R ≤ P'.comap V₁.mkQ ∧ R ⊔ V₁ = P'.comap V₁.mkQ ∧ R ⊓ V₁ = ⊥} at V₃
    change {R : Submodule K (↥Q) //
      Q'.map H.subtype ≤ R ∧ R ⊔ H = ⊤ ∧ R ⊓ H = Q'.map H.subtype} at W₃
    have hguardR :
        (V₃.1.comap P.mkQ) ⊓ V₁.comap P.mkQ = P := by
      rw [← Submodule.comap_inf, V₃.2.2.2]
      simp
    have hguardW :
        W₃.1.map Q.subtype ⊔ H.map Q.subtype = Q := by
      rw [← Submodule.map_sup, W₃.2.2.1]
      simp
    simp [G, J, e, hguardR, hguardW, r, V₁, pow_add, mul_assoc]
  · intro z hz hzi
    dsimp [J]
    split_ifs <;> positivity

end Grassmann.EKL
