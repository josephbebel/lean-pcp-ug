import Grassmann.EKL.Derivative.Calculus

/-!
# Composition of hybrid derivatives

The composition proposition for derivatives of Ellis–Kindler–Lifshitz, *An analogue of Bonami's
lemma for functions on spaces of linear maps* (EKL): for `V₂ ≤ V₁` and `W₁ ≤ W₂`, the derivative
along `(V₂, W₂)` followed by the derivative along `(V₁ / V₂, W₁)` (with `W₁` viewed as a subspace of
`W₂`) is the derivative along `(V₁, W₁)` at the combined shift, once the canonical quotient and
subspace identifications are made explicit (`hybridDerivative_composition`).
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] [Finite V] [Finite W]

open scoped Classical

local instance compositionFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance compositionFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance compositionFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance compositionFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance compositionFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

/-- For `V₂ ≤ V₁` and `W₁ ≤ W₂`, a frequency is retained by the derivative along `(V₁, W₁)` if
and only if it is retained by the derivative along `(V₂, W₂)` and its restriction is retained by
the second derivative along the images of `V₁` and `W₁`. -/
theorem derivativeRetained_composition_iff
    (X : W →ₗ[K] V) (V₂ V₁ : Submodule K V) (W₁ W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂) :
    derivativeRetained X V₁ W₁ ↔
      derivativeRetained X V₂ W₂ ∧
      derivativeRetained (restrictionFrequency X V₂ W₂)
          (V₁.map V₂.mkQ) (W₁.comap W₂.subtype) := by
  constructor
  · rintro ⟨hVr, hWr⟩
    have hV2r : V₂ ≤ LinearMap.range X := hV.trans hVr
    have hW2 : Submodule.comap X V₂ ≤ W₂ := fun w hw =>
      hW (hWr (show X w ∈ V₁ from hV (show X w ∈ V₂ from hw)))
    refine ⟨⟨hV2r, hW2⟩, ?_⟩
    constructor
    · intro q hq
      rcases Submodule.mem_map.mp hq with ⟨v, hv, hq⟩
      obtain ⟨w, hw⟩ := hVr hv
      have hw1 : w ∈ W₁ := hWr (by
        change X w ∈ V₁
        rw [hw]
        exact hv)
      refine ⟨⟨w, hW hw1⟩, ?_⟩
      change V₂.mkQ (X w) = q
      rw [hw, hq]
    · intro w hw
      rcases Submodule.mem_map.mp hw with ⟨v, hv, hwv⟩
      change V₂.mkQ v = V₂.mkQ (X (w : W)) at hwv
      obtain ⟨u, hu⟩ := hVr hv
      have hu1 : u ∈ W₁ := hWr (by
        change X u ∈ V₁
        rw [hu]
        exact hv)
      have hdiff : (w : W) - u ∈ Submodule.comap X V₂ := by
        change X ((w : W) - u) ∈ V₂
        rw [map_sub]
        apply (Submodule.Quotient.mk_eq_zero V₂).mp
        change V₂.mkQ (X (w : W) - X u) = 0
        change V₂.mkQ (X (w : W)) - V₂.mkQ (X u) = 0
        rw [← hwv, hu]
        simp
      have hdiff1 : (w : W) - u ∈ W₁ :=
        hWr (show X ((w : W) - u) ∈ V₁ from hV hdiff)
      have hw1 : (w : W) ∈ W₁ := by
        rw [show (w : W) = ((w : W) - u) + u by abel]
        exact W₁.add_mem hdiff1 hu1
      exact hw1
  · rintro ⟨⟨hV2, hW2⟩, ⟨hV1q, hW1q⟩⟩
    constructor
    · intro v hv
      have hq : V₂.mkQ v ∈ V₁.map V₂.mkQ :=
        Submodule.mem_map.mpr ⟨v, hv, rfl⟩
      obtain ⟨w, hw⟩ := hV1q hq
      change V₂.mkQ (X w) = V₂.mkQ v at hw
      have hdiff : X w - v ∈ V₂ := by
        apply (Submodule.Quotient.mk_eq_zero V₂).mp
        change V₂.mkQ (X w - v) = 0
        rw [map_sub, hw]
        simp
      obtain ⟨u, hu⟩ := hV2 hdiff
      have hwu : X (w - u) = v := by
        rw [map_sub, hu]
        exact sub_sub_cancel _ _
      exact ⟨w - u, hwu⟩
    · intro w hw
      have hq : V₂.mkQ (X w) ∈ V₁.map V₂.mkQ :=
        Submodule.mem_map.mpr ⟨X w, hw, rfl⟩
      obtain ⟨u, hu⟩ := hV1q hq
      change V₂.mkQ (X (u : W)) = V₂.mkQ (X w) at hu
      have hdiff : (w : W) - u ∈ Submodule.comap X V₂ := by
        change X ((w : W) - u) ∈ V₂
        apply (Submodule.Quotient.mk_eq_zero V₂).mp
        change V₂.mkQ (X ((w : W) - u)) = 0
        rw [map_sub]
        change V₂.mkQ (X (w : W)) - V₂.mkQ (X u) = 0
        rw [hu]
        simp
      have hdiff2 : (w : W) - u ∈ W₂ := hW2 hdiff
      have hwm : w ∈ W₂ := by
        rw [show (w : W) = ((w : W) - u) + u by abel]
        exact W₂.add_mem hdiff2 u.property
      have hq' : restrictionFrequency X V₂ W₂ ⟨w, hwm⟩ ∈ V₁.map V₂.mkQ := by
        change V₂.mkQ (X w) ∈ V₁.map V₂.mkQ
        exact hq
      exact hW1q hq'

/-- The canonical identification `(V ⧸ V₂) ⧸ (V₁ ⧸ V₂) ≃ V ⧸ V₁` for `V₂ ≤ V₁`, used to compare
two successive derivatives with the direct one. -/
def compositionQuotientEquiv
    (V₂ V₁ : Submodule K V) (hV : V₂ ≤ V₁) :
    ((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) ≃ₗ[K] (V ⧸ V₁) :=
  Submodule.quotientQuotientEquivQuotient V₂ V₁ hV

/-- The canonical identification of `W₁`, viewed as a subspace of `W₂`, with `W₁` itself, for
`W₁ ≤ W₂`. -/
def compositionSubtypeEquiv
    (W₁ W₂ : Submodule K W) (hW : W₁ ≤ W₂) :
    (W₁.comap W₂.subtype) ≃ₗ[K] W₁ :=
  Submodule.comapSubtypeEquivOfLe hW

theorem compositionTransport_apply_mk
    (V₂ V₁ : Submodule K V) (W₁ W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (C : ((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype))
    (x : V) :
    let eV := compositionQuotientEquiv V₂ V₁ hV
    let eW := compositionSubtypeEquiv W₁ W₂ hW
    (eW.toLinearMap.comp (C.comp eV.symm.toLinearMap)) (V₁.mkQ x) =
      eW (C (eV.symm (V₁.mkQ x))) := by
  simp [compositionQuotientEquiv, compositionSubtypeEquiv]

/-- The linear map `V → V ⧸ V₂ → W₂ → W` induced by `S : (V ⧸ V₂) →ₗ[K] W₂`; it is the shift
contributed by the second derivative. -/
def compositionLiftTranslation
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (S : (V ⧸ V₂) →ₗ[K] W₂) : V →ₗ[K] W :=
  W₂.subtype.comp (S.comp V₂.mkQ)

/-- Transport of a function on `((V ⧸ V₂) ⧸ (V₁ ⧸ V₂)) →ₗ[K] W₁` (with `W₁` viewed as a
subspace of `W₂`) to a function on `(V ⧸ V₁) →ₗ[K] W₁` along `compositionQuotientEquiv` and `compositionSubtypeEquiv`. -/
def compositionTransportFunction
    (V₂ V₁ : Submodule K V) (W₁ W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (C : (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) → ℂ) :
    ((V ⧸ V₁) →ₗ[K] W₁) → ℂ := fun B =>
  C ((compositionSubtypeEquiv W₁ W₂ hW).symm.toLinearMap.comp
    (B.comp (compositionQuotientEquiv V₂ V₁ hV).toLinearMap))

theorem compositionFrequency_transport
    (X : W →ₗ[K] V) (V₂ V₁ : Submodule K V) (W₁ W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂) :
    let eV := compositionQuotientEquiv V₂ V₁ hV
    let eW := compositionSubtypeEquiv W₁ W₂ hW
    eV.toLinearMap.comp
        ((restrictionFrequency (restrictionFrequency X V₂ W₂)
          (V₁.map V₂.mkQ) (W₁.comap W₂.subtype)).comp eW.symm.toLinearMap) =
      restrictionFrequency X V₁ W₁ := by
  let eV := compositionQuotientEquiv V₂ V₁ hV
  let eW := compositionSubtypeEquiv W₁ W₂ hW
  ext w
  simp [eW, restrictionFrequency]
  rfl

/-- EKL's composition of derivatives: the derivative along `(V₂, W₂)` at shift `T` followed by
the derivative along the images of `(V₁, W₁)` at shift `S` equals, after transport, the
derivative along `(V₁, W₁)` at shift `compositionLiftTranslation V₂ W₂ S + T`. -/
theorem hybridDerivative_composition
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₂ V₁ : Submodule K V) (W₁ W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (T : V →ₗ[K] W) (S : (V ⧸ V₂) →ₗ[K] W₂)
    (f : (V →ₗ[K] W) → ℂ) :
    compositionTransportFunction V₂ V₁ W₁ W₂ hV hW
      (hybridDerivative ψ hψ (V₁.map V₂.mkQ) (W₁.comap W₂.subtype) S
        (hybridDerivative ψ hψ V₂ W₂ T f)) =
      hybridDerivative ψ hψ V₁ W₁
        (compositionLiftTranslation V₂ W₂ S + T) f := by
  -- Expand both Fourier sums and transport
  -- each character through the canonical quotient/subtype equivalences.
  classical
  funext B
  have hcoeff (g : (V →ₗ[K] W) → ℂ)
      (Y : W₂ →ₗ[K] (V ⧸ V₂)) :
      semanticCoeff ψ hψ (hybridDerivative ψ hψ V₂ W₂ T g) Y =
        ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
          derivativeRetained X V₂ W₂),
          if restrictionFrequency X V₂ W₂ = Y then
            semanticCoeff ψ hψ g X * traceChar ψ X T else 0 := by
    let b := traceCharBasis (K := K) (V := V ⧸ V₂) (W := W₂) ψ hψ
    rw [show semanticCoeff ψ hψ (hybridDerivative ψ hψ V₂ W₂ T g) Y =
      b.repr (hybridDerivative ψ hψ V₂ W₂ T g) Y by rfl]
    rw [show hybridDerivative ψ hψ V₂ W₂ T g =
      ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V => derivativeRetained X V₂ W₂),
        (semanticCoeff ψ hψ g X * traceChar ψ X T) •
          b (restrictionFrequency X V₂ W₂) by
      funext A'
      simp [hybridDerivative, b, traceCharBasis_apply]]
    rw [map_sum]
    simp_rw [map_smul, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases he : restrictionFrequency X V₂ W₂ = Y
    · simp [he]
    · have he' : ¬ Y = restrictionFrequency X V₂ W₂ := fun h => he h.symm
      simp [he, he']
  change (∑ X ∈ Finset.univ.filter (fun X : W₂ →ₗ[K] (V ⧸ V₂) =>
      derivativeRetained X (V₁.map V₂.mkQ) (W₁.comap W₂.subtype)),
      semanticCoeff ψ hψ (hybridDerivative ψ hψ V₂ W₂ T f) X *
        traceChar ψ X S *
        traceChar ψ (restrictionFrequency X (V₁.map V₂.mkQ)
          (W₁.comap W₂.subtype))
          ((compositionSubtypeEquiv W₁ W₂ hW).symm ∘ₗ B ∘ₗ
            compositionQuotientEquiv V₂ V₁ hV)) = _
  simp_rw [hcoeff]
  simp only [hybridDerivative, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a
  by_cases ha : derivativeRetained a V₁ W₁
  · simp only [if_pos ha]
    intro _
    have hcomp := (derivativeRetained_composition_iff a V₂ V₁ W₁ W₂ hV hW).mp ha
    simp only [if_pos hcomp.1]
    rw [Finset.sum_eq_single (restrictionFrequency a V₂ W₂)]
    · simp only [ite_true]
      let eV := compositionQuotientEquiv V₂ V₁ hV
      let eW := compositionSubtypeEquiv W₁ W₂ hW
      let z := restrictionFrequency (restrictionFrequency a V₂ W₂)
        (V₁.map V₂.mkQ) (W₁.comap W₂.subtype)
      have hz := compositionFrequency_transport a V₂ V₁ W₁ W₂ hV hW
      change eV.toLinearMap.comp (z.comp eW.symm.toLinearMap) =
        restrictionFrequency a V₁ W₁ at hz
      have hchar : traceChar ψ z
          (eW.symm.toLinearMap.comp (B.comp eV.toLinearMap)) =
          traceChar ψ (restrictionFrequency a V₁ W₁) B := by
        change ψ (LinearMap.trace K _ _) = ψ (LinearMap.trace K _ _)
        congr 1
        rw [← hz]
        exact (by
          simpa only [LinearMap.comp_assoc] using
            (LinearMap.trace_comp_comm' eV.toLinearMap
              (z.comp (eW.symm.toLinearMap.comp B))))
      have hphase := traceChar_restriction ψ a V₂ W₂ S T
      change traceChar ψ a (compositionLiftTranslation V₂ W₂ S + T) =
        traceChar ψ a T * traceChar ψ (restrictionFrequency a V₂ W₂) S at hphase
      rw [hchar, hphase]
      ring
    · intro x hx hxa
      simp [Ne.symm hxa]
    · simp [hcomp.2]
  · simp only [if_neg ha]
    intro _
    by_cases hfirst : derivativeRetained a V₂ W₂
    · simp only [if_pos hfirst]
      apply Finset.sum_eq_zero
      intro x hx
      have hne : restrictionFrequency a V₂ W₂ ≠ x := by
        intro he
        apply ha
        exact (derivativeRetained_composition_iff a V₂ V₁ W₁ W₂ hV hW).mpr
          ⟨hfirst, he.symm ▸ (Finset.mem_filter.mp hx).2⟩
      simp [hne]
    · simp only [if_neg hfirst]

end Grassmann.EKL
