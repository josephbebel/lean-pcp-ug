import Grassmann.EKL.Laplacian.Decomposition
import Grassmann.EKL.Definitions

/-!
# Laplacians and their restrictions

The Laplacians `L_{V₁}`, `L_{W₁}` of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for
functions on spaces of linear maps* (EKL, §3), defined by their Fourier expansions, and Proposition
3.20 of EKL: the restriction of `L_{V₁} L_{W₁} f` to `(V₁, W₁) → T` is the sum, over `V₂ ≤ V₁`,
`W₂ ≥ W₁` and `X : W₂ → V ⧸ V₂` with range `V₁ ⧸ V₂` and kernel `W₁`, of `D_X D_{(V₂,W₂)→T} f`
(`taking_restrictions_of_laplacians`). The definitions keep the Fourier sums explicit so that the
proof can reindex them using the unique decomposition of EKL Lemma A.3
(`restrictionLaplacian_existsUnique`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance finiteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance fintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance finiteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance fintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance finiteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance fintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance fintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance finiteLinearMap (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B] [Finite A] [Finite B] : Finite (A →ₗ[K] B) :=
  Finite.of_injective (fun f : A →ₗ[K] B => (f : A → B)) DFunLike.coe_injective
local instance fintypeLinearMap (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B] [Finite A] [Finite B] : Fintype (A →ₗ[K] B) :=
  Fintype.ofFinite _

/-- The Laplacian `L_{V₁} f = ∑_{X : V₁ ≤ range X} f̂(X) u_X` (EKL §3). -/
def laplacianV (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (f : (V →ₗ[K] W) → ℂ) :
    (V →ₗ[K] W) → ℂ :=
  by
    classical
    exact fun A => ∑ X ∈ Finset.univ.filter
      (fun X : W →ₗ[K] V => V₁ ≤ LinearMap.range X),
        semanticCoeff ψ hψ f X * traceChar ψ X A

/-- The Laplacian `L_{W₁} f = ∑_{X : ker X ≤ W₁} f̂(X) u_X` (EKL §3). -/
def laplacianW (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (W₁ : Submodule K W) (f : (V →ₗ[K] W) → ℂ) :
    (V →ₗ[K] W) → ℂ :=
  by
    classical
    exact fun A => ∑ X ∈ Finset.univ.filter
      (fun X : W →ₗ[K] V => LinearMap.ker X ≤ W₁),
        semanticCoeff ψ hψ f X * traceChar ψ X A

/-- The hybrid Laplacian `∑_X f̂(X) u_X` over the frequencies with `V₁ ≤ range X` and
`X⁻¹(V₁) ≤ W₁` (`derivativeRetained`); its restriction to `(V₁, W₁) → T` is the hybrid
derivative `D_{(V₁,W₁)→T} f`. -/
def hybridLaplacian (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (f : (V →ₗ[K] W) → ℂ) : (V →ₗ[K] W) → ℂ :=
  by
    classical
    exact fun A => ∑ X ∈ Finset.univ.filter
      (fun X : W →ₗ[K] V => derivativeRetained X V₁ W₁),
        semanticCoeff ψ hψ f X * traceChar ψ X A

lemma restrictFunction_traceChar (ψ : AddChar K ℂ) (X : W →ₗ[K] V)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (T : V →ₗ[K] W) (A' : (V ⧸ V₁) →ₗ[K] W₁) :
    restrictFunction V₁ W₁ T (traceChar ψ X) A' =
      traceChar ψ X T * traceChar ψ (restrictionFrequency X V₁ W₁) A' := by
  exact traceChar_restriction ψ X V₁ W₁ A' T

/-- The Fourier coefficient at `X` of the sum of the Fourier terms of `f` over a predicate `p` is
`f̂(X)` if `p X` holds and `0` otherwise. -/
lemma semanticCoeff_filter
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (p : (W →ₗ[K] V) → Prop) [DecidablePred p] (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ
        (fun A => ∑ Y ∈ Finset.univ.filter p,
          semanticCoeff ψ hψ f Y * traceChar ψ Y A) X =
      if p X then semanticCoeff ψ hψ f X else 0 := by
  classical
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hsum :
      (fun A => ∑ Y ∈ Finset.univ.filter p,
        semanticCoeff ψ hψ f Y * traceChar ψ Y A) =
        ∑ Y ∈ Finset.univ.filter p,
          semanticCoeff ψ hψ f Y • b Y := by
    funext A
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [traceCharBasis_apply]
  rw [hsum]
  change (b.repr (∑ Y ∈ Finset.univ.filter p,
      semanticCoeff ψ hψ f Y • b Y)) X =
    if p X then b.repr f X else 0
  change (b.repr (∑ Y ∈ Finset.univ.filter p,
      (b.repr f Y) • b Y)) X = if p X then b.repr f X else 0
  rw [map_sum]
  simp_rw [map_smul]
  have hrepr (Y : W →ₗ[K] V) :
      (b.repr (b Y)) X = Finsupp.single Y 1 X := by
    rw [Module.Basis.repr_self]
  simp only [Finsupp.finsetSum_apply]
  by_cases h : p X
  · simp only [if_pos h]
    rw [Finset.sum_eq_single X]
    · simp only [Finsupp.smul_apply, hrepr, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro Y hY hYX
      simp [Finsupp.smul_apply, hrepr, Finsupp.single_apply, hYX]
    · simp [h]
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro Y hY
    have hYX : Y ≠ X := by
      intro he
      subst Y
      exact h (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and]
        using hY)
    simp [Finsupp.smul_apply, hrepr, Finsupp.single_apply, hYX]

lemma semanticCoeff_traceChar
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (Y X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (traceChar ψ Y) X = if Y = X then 1 else 0 := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  rw [show traceChar ψ Y = b Y by
    symm
    exact traceCharBasis_apply ψ hψ Y]
  change (b.repr (b Y)) X = if Y = X then 1 else 0
  rw [Module.Basis.repr_self]
  simp [Finsupp.single_apply, eq_comm]

lemma hybridDerivative_traceChar
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (V₁ : Submodule K V)
    (W₁ : Submodule K W) (T : V →ₗ[K] W) (Y : W →ₗ[K] V) :
    hybridDerivative ψ hψ V₁ W₁ T (traceChar ψ Y) =
      if derivativeRetained Y V₁ W₁ then
        fun A' => traceChar ψ Y T *
          traceChar ψ (restrictionFrequency Y V₁ W₁) A'
      else 0 := by
  classical
  funext A'
  simp only [hybridDerivative, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : derivativeRetained Y V₁ W₁
  · rw [Finset.sum_eq_single Y]
    · simp [semanticCoeff_traceChar, h]
    · intro X hX hXY
      simp [semanticCoeff_traceChar, hXY, Ne.symm hXY]
    · simp [h]
  · simp only [if_neg h, Pi.zero_apply]
    simp_rw [semanticCoeff_traceChar]
    apply Finset.sum_eq_zero
    intro X hX
    have hX' : derivativeRetained X V₁ W₁ := by simpa using hX
    have hYX : Y ≠ X := by
      intro he
      subst X
      exact h hX'
    simp [hYX]

lemma semanticCoeff_scaled_traceChar
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (c : ℂ)
    (Y X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (fun A => c * traceChar ψ Y A) X =
      if Y = X then c else 0 := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  rw [show traceChar ψ Y = b Y by
    symm
    exact traceCharBasis_apply ψ hψ Y]
  change (b.repr (c • b Y)) X = if Y = X then c else 0
  rw [map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, eq_comm]

lemma semanticCoeff_laplacianV
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (V₁ : Submodule K V)
    (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (laplacianV ψ hψ V₁ f) X =
      if V₁ ≤ LinearMap.range X then semanticCoeff ψ hψ f X else 0 := by
  exact semanticCoeff_filter ψ hψ f
    (fun X : W →ₗ[K] V => V₁ ≤ LinearMap.range X) X

lemma semanticCoeff_laplacianW
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (W₁ : Submodule K W)
    (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (laplacianW ψ hψ W₁ f) X =
      if LinearMap.ker X ≤ W₁ then semanticCoeff ψ hψ f X else 0 := by
  exact semanticCoeff_filter ψ hψ f
    (fun X : W →ₗ[K] V => LinearMap.ker X ≤ W₁) X

lemma semanticCoeff_doubleLaplacian
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (V₁ : Submodule K V)
    (W₁ : Submodule K W) (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) X =
      if V₁ ≤ LinearMap.range X ∧ LinearMap.ker X ≤ W₁ then
        semanticCoeff ψ hψ f X else 0 := by
  rw [semanticCoeff_laplacianV, semanticCoeff_laplacianW]
  by_cases hV : V₁ ≤ LinearMap.range X
  · by_cases hW : LinearMap.ker X ≤ W₁ <;> simp [hV, hW]
  · simp [hV]

lemma laplacianComposition_apply
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (V₁ : Submodule K V)
    (W₁ : Submodule K W) (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) :
    laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A =
      ∑ X ∈ Finset.univ.filter
        (fun X : W →ₗ[K] V => V₁ ≤ LinearMap.range X ∧
          LinearMap.ker X ≤ W₁),
        semanticCoeff ψ hψ f X * traceChar ψ X A := by
  classical
  simp only [laplacianV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases hV : V₁ ≤ LinearMap.range X
  · rw [semanticCoeff_laplacianW]
    by_cases hW : LinearMap.ker X ≤ W₁ <;> simp [hV, hW]
  · simp [hV]

/-- Proposition 3.20 of EKL for a single character `u_Y` with `V₁ ≤ range Y`: the restriction of
`u_Y` to `(V₁, W₁) → T` equals the transported `D_X D_{(V₂,W₂)→T} u_Y`, where `(W₂, V₂, X)` is a
`LaplacianDecomposition` of `Y`. Summing over the frequencies retained by `L_{V₁} L_{W₁}` and using
uniqueness of the decomposition gives `taking_restrictions_of_laplacians`. -/
theorem restriction_character_decomposition
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (Y : W →ₗ[K] V)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (d : LaplacianDecomposition Y V₁ W₁)
    (hV : V₁ ≤ LinearMap.range Y)
    (T : V →ₗ[K] W) :
    let C : (((V ⧸ d.V₂) ⧸ V₁.map d.V₂.mkQ) →ₗ[K]
        (Submodule.comap d.W₂.subtype W₁)) → ℂ := by
      rw [← d.hXrange, ← d.hXker]
      exact xDerivative ψ hψ d.X 0
        (hybridDerivative ψ hψ d.V₂ d.W₂ T (traceChar ψ Y))
    compositionTransportFunction d.V₂ V₁ W₁ d.W₂ d.hV d.hW
      C =
      restrictFunction V₁ W₁ T (traceChar ψ Y) := by
  classical
  let eV := compositionQuotientEquiv d.V₂ V₁ d.hV
  let eW := compositionSubtypeEquiv W₁ d.W₂ d.hW
  have hret : derivativeRetained Y d.V₂ d.W₂ :=
    ⟨d.hV.trans hV, d.hY⟩
  have hfreq :
      eV.toLinearMap.comp
          ((restrictionFrequency (restrictionFrequency Y d.V₂ d.W₂)
            (V₁.map d.V₂.mkQ) (W₁.comap d.W₂.subtype)).comp
            eW.symm.toLinearMap) =
        restrictionFrequency Y V₁ W₁ := by
    ext w
    simp [eV, eW, compositionQuotientEquiv, compositionSubtypeEquiv,
      restrictionFrequency]
    rfl
  have hcast (P : Submodule K (V ⧸ d.V₂)) (Q : Submodule K d.W₂)
      (hp : LinearMap.range d.X = P) (hq : LinearMap.ker d.X = Q)
      (g : ((V ⧸ d.V₂) →ₗ[K] d.W₂) → ℂ)
      (A : (V ⧸ d.V₂) ⧸ P →ₗ[K] Q) :
      (let C : (((V ⧸ d.V₂) ⧸ P) →ₗ[K] Q) → ℂ := by
        rw [← hp, ← hq]
        exact xDerivative ψ hψ d.X 0 g
       C A) =
        ∑ Z ∈ Finset.univ.filter (fun Z : d.W₂ →ₗ[K] (V ⧸ d.V₂) =>
          MapLE d.X Z),
          semanticCoeff ψ hψ g Z * traceChar ψ Z 0 *
            traceChar ψ (restrictionFrequency Z P Q) A := by
    subst P
    subst Q
    rfl
  funext B
  change _ = traceChar ψ Y (W₁.subtype.comp (B.comp V₁.mkQ) + T)
  change
    (let C : (((V ⧸ d.V₂) ⧸ V₁.map d.V₂.mkQ) →ₗ[K]
        (W₁.comap d.W₂.subtype)) → ℂ := by
      rw [← d.hXrange, ← d.hXker]
      exact xDerivative ψ hψ d.X 0
        (hybridDerivative ψ hψ d.V₂ d.W₂ T (traceChar ψ Y))
     C ((eW.symm.toLinearMap).comp (B.comp eV.toLinearMap))) = _
  rw [hcast (V₁.map d.V₂.mkQ) (W₁.comap d.W₂.subtype)
    d.hXrange d.hXker
    (hybridDerivative ψ hψ d.V₂ d.W₂ T (traceChar ψ Y))]
  have hcoeff (Z : d.W₂ →ₗ[K] (V ⧸ d.V₂)) :
      semanticCoeff ψ hψ
          (hybridDerivative ψ hψ d.V₂ d.W₂ T (traceChar ψ Y)) Z =
        if derivativeRetained Y d.V₂ d.W₂ then
          if restrictionFrequency Y d.V₂ d.W₂ = Z then
            traceChar ψ Y T else 0
        else 0 := by
    rw [hybridDerivative_traceChar]
    by_cases h : derivativeRetained Y d.V₂ d.W₂
    · simp only [if_pos h]
      by_cases hz : restrictionFrequency Y d.V₂ d.W₂ = Z
      · simp only [if_pos hz]
        simpa [hz] using semanticCoeff_scaled_traceChar (K := K) (V := V ⧸ d.V₂)
          (W := d.W₂) ψ hψ (traceChar ψ Y T)
          (restrictionFrequency Y d.V₂ d.W₂) Z
      · simp only [if_neg hz]
        simpa [hz] using semanticCoeff_scaled_traceChar (K := K) (V := V ⧸ d.V₂)
          (W := d.W₂) ψ hψ (traceChar ψ Y T)
          (restrictionFrequency Y d.V₂ d.W₂) Z
    · simp only [if_neg h]
      simp [semanticCoeff]
  have hmap : MapLE d.X (restrictionFrequency Y d.V₂ d.W₂) := by
    simpa [restrictionFrequency] using d.hMap
  rw [Finset.sum_eq_single (restrictionFrequency Y d.V₂ d.W₂)]
  · rw [hcoeff, if_pos hret, if_pos rfl]
    have hzero : traceChar ψ (restrictionFrequency Y d.V₂ d.W₂) 0 = 1 := by
      simp [traceChar]
    rw [hzero]
    simp only [mul_one]
    let z := restrictionFrequency (restrictionFrequency Y d.V₂ d.W₂)
      (V₁.map d.V₂.mkQ) (W₁.comap d.W₂.subtype)
    have hchar : traceChar ψ z
          (eW.symm.toLinearMap.comp (B.comp eV.toLinearMap)) =
        traceChar ψ (restrictionFrequency Y V₁ W₁) B := by
      change ψ (LinearMap.trace K _ _) = ψ (LinearMap.trace K _ _)
      congr 1
      rw [← hfreq]
      simpa only [LinearMap.comp_assoc] using
        (LinearMap.trace_comp_comm' eV.toLinearMap
          (z.comp (eW.symm.toLinearMap.comp B)))
    rw [hchar]
    rw [traceChar_restriction ψ Y V₁ W₁ B T]
  · intro Z hZ hZY
    rw [hcoeff, if_pos hret]
    have hne : restrictionFrequency Y d.V₂ d.W₂ ≠ Z := Ne.symm hZY
    rw [if_neg hne]
    simp only [zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap⟩)).elim

/-- The summand `D_X D_{(V₂,W₂)→T} f` of EKL Proposition 3.20, transported to a function on
`(V ⧸ V₁) →ₗ[K] W₁` by `compositionTransportFunction`. The index `X` carries the equations
`range X = V₁ ⧸ V₂` and `ker X = W₁`, which identify the domain of the `X`-derivative with that
of the transport. -/
def restrictionTripleTerm
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype})
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    ((V ⧸ V₁) →ₗ[K] W₁) → ℂ := by
  let C : (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
      (W₁.comap W₂.subtype)) → ℂ := by
    let htypes :
        ((((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) → ℂ) =
          ((((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) → ℂ) := by
      rw [X.property.1, X.property.2]
    exact cast htypes (xDerivative ψ hψ X.1 0
      (hybridDerivative ψ hψ V₂ W₂ T f))
  exact compositionTransportFunction V₂ V₁ W₁ W₂ hV hW C

lemma derivativeRetained_of_candidate
    (Y : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype})
    (hret : derivativeRetained Y V₂ W₂)
    (hMap : MapLE X.1 (restrictionFrequency Y V₂ W₂)) :
    V₁ ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ W₁ := by
  constructor
  · intro v hv
    have hq : V₂.mkQ v ∈ LinearMap.range (restrictionFrequency Y V₂ W₂) := by
      apply hMap.1
      rw [X.property.1]
      exact ⟨v, hv, rfl⟩
    rcases hq with ⟨u, hu⟩
    have huq : V₂.mkQ (Y (u : W)) = V₂.mkQ v := by
      change V₂.mkQ (Y (u : W)) = V₂.mkQ v at hu
      exact hu
    have hdiff : Y (u : W) - v ∈ V₂ := by
      apply (Submodule.Quotient.mk_eq_zero V₂).mp
      change V₂.mkQ (Y (u : W) - v) = 0
      rw [map_sub, huq, sub_self]
    obtain ⟨t, ht⟩ := hret.1 hdiff
    refine ⟨(u : W) - t, ?_⟩
    rw [map_sub, ht]
    abel
  · intro w hw
    have hw0 : Y w = 0 := LinearMap.mem_ker.mp hw
    have hwV₂ : Y w ∈ V₂ := by
      rw [hw0]
      exact V₂.zero_mem
    have hwW₂ : w ∈ W₂ := hret.2 hwV₂
    let u : W₂ := ⟨w, hwW₂⟩
    have hzero : restrictionFrequency Y V₂ W₂ u = 0 := by
      simp [restrictionFrequency, u, hw0]
    have hq0 : restrictionFrequency Y V₂ W₂ u ∈ LinearMap.range X.1 := by
      rw [hzero]
      exact (LinearMap.range X.1).zero_mem
    have huX : X.1 u = 0 := by
      have huEq := hMap.2 u hq0
      simpa [hzero] using huEq
    have huK : u ∈ LinearMap.ker X.1 := LinearMap.mem_ker.mpr huX
    rw [X.property.2] at huK
    exact huK

lemma restrictionTripleTerm_traceChar
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (Y : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype})
    (hret : derivativeRetained Y V₂ W₂)
    (hMap : MapLE X.1 (restrictionFrequency Y V₂ W₂))
    (T : V →ₗ[K] W) (B : (V ⧸ V₁) →ₗ[K] W₁) :
    restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T (traceChar ψ Y) B =
      traceChar ψ Y T * traceChar ψ (restrictionFrequency Y V₁ W₁) B := by
  have hraw := derivativeRetained_of_candidate Y V₁ W₁ V₂ W₂ X hret hMap
  let d : LaplacianDecomposition Y V₁ W₁ :=
    { W₂ := W₂
      V₂ := V₂
      hW := hW
      hV := hV
      X := X.1
      hXrange := X.property.1
      hXker := X.property.2
      hY := hret.2
      hMap := by simpa [restrictionFrequency] using hMap }
  have hc := restriction_character_decomposition ψ hψ Y V₁ W₁ d hraw.1 T
  have hcb := congrFun hc B
  rw [restrictFunction_traceChar] at hcb
  simpa [restrictionTripleTerm, d] using hcb

lemma restrictionTripleTerm_traceChar_zero
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (Y : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype})
    (T : V →ₗ[K] W) (B : (V ⧸ V₁) →ₗ[K] W₁)
    (hr : ¬ derivativeRetained Y V₂ W₂) :
    restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T (traceChar ψ Y) B = 0 := by
  let htypes :
      ((((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) → ℂ) =
        ((((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) → ℂ) := by
    rw [X.property.1, X.property.2]
  change compositionTransportFunction V₂ V₁ W₁ W₂ hV hW
      (cast htypes (xDerivative ψ hψ X.1 0
        (hybridDerivative ψ hψ V₂ W₂ T (traceChar ψ Y)))) B = 0
  have hzero : hybridDerivative ψ hψ V₂ W₂ T (traceChar ψ Y) = 0 := by
    rw [hybridDerivative_traceChar]
    simp [hr]
  rw [hzero]
  have hx : xDerivative ψ hψ X.1 0
      (0 : ((V ⧸ V₂ →ₗ[K] W₂) → ℂ)) = 0 := by
    funext A
    simp [xDerivative, semanticCoeff]
  have hc0 : cast htypes
      (0 : (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) → ℂ) = 0 := by
    have hdom : (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] LinearMap.ker X.1) =
        (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] W₁.comap W₂.subtype) := by
      rw [X.property.1, X.property.2]
    have castZero (D E : Type _) (h : D = E) :
        cast (congrArg (fun Z => Z → ℂ) h) (0 : D → ℂ) = (0 : E → ℂ) := by
      cases h
      rfl
    exact castZero _ _ hdom
  rw [hx, hc0]
  simp [compositionTransportFunction]

lemma restrictionTripleTerm_traceChar_mapLE_zero
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (Y : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype})
    (T : V →ₗ[K] W) (B : (V ⧸ V₁) →ₗ[K] W₁)
    (hret : derivativeRetained Y V₂ W₂)
    (hr : ¬ MapLE X.1 (restrictionFrequency Y V₂ W₂)) :
    restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T (traceChar ψ Y) B = 0 := by
  let htypes :
      ((((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) → ℂ) =
        ((((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) → ℂ) := by
    rw [X.property.1, X.property.2]
  change compositionTransportFunction V₂ V₁ W₁ W₂ hV hW
      (cast htypes (xDerivative ψ hψ X.1 0
        (hybridDerivative ψ hψ V₂ W₂ T (traceChar ψ Y)))) B = 0
  have hx : xDerivative ψ hψ X.1 0
      (hybridDerivative ψ hψ V₂ W₂ T (traceChar ψ Y)) = 0 := by
    rw [hybridDerivative_traceChar, if_pos hret]
    funext A
    simp only [xDerivative, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro Z hZ
    have hzmap : MapLE X.1 Z := (Finset.mem_filter.mp hZ).2
    have hne : restrictionFrequency Y V₂ W₂ ≠ Z := by
      intro he
      apply hr
      rw [he]
      exact hzmap
    rw [semanticCoeff_scaled_traceChar]
    simp [hne]
  rw [hx]
  have hc0 : cast htypes
      (0 : (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) → ℂ) = 0 := by
    have hdom : (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] LinearMap.ker X.1) =
        (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] W₁.comap W₂.subtype) := by
      rw [X.property.1, X.property.2]
    have castZero (D E : Type _) (h : D = E) :
        cast (congrArg (fun Z => Z → ℂ) h) (0 : D → ℂ) = (0 : E → ℂ) := by
      cases h
      rfl
    exact castZero _ _ hdom
  rw [hc0]
  simp [compositionTransportFunction]

/-- **EKL Proposition 3.20**: `(L_{V₁} L_{W₁} f)_{(V₁,W₁)→T}` is the sum over `V₂ ≤ V₁`, `W₂ ≥ W₁`
and `X : W₂ → V ⧸ V₂` with `range X = V₁ ⧸ V₂` and `ker X = W₁` of `D_X D_{(V₂,W₂)→T} f`. The
proof checks the identity on characters with `restriction_character_decomposition` and
`restrictionLaplacian_existsUnique`, and extends it by linearity. -/
theorem taking_restrictions_of_laplacians
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    restrictFunction V₁ W₁ T
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) =
      ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
        ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
          ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
            LinearMap.range X = V₁.map V₂.1.mkQ ∧
            LinearMap.ker X = W₁.comap W₂.1.subtype},
      restrictionTripleTerm ψ hψ V₁ W₁ V₂.1 W₂.1
              V₂.2 W₂.2
              X T f := by
  classical
  let lhsOp : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ]
      (((V ⧸ V₁) →ₗ[K] W₁) → ℂ) :=
    { toFun := fun g => restrictFunction V₁ W₁ T
          (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ g))
      map_add' := by
        intro g₁ g₂
        have hW : laplacianW ψ hψ W₁ (g₁ + g₂) =
            laplacianW ψ hψ W₁ g₁ + laplacianW ψ hψ W₁ g₂ := by
          funext X
          simp [laplacianW, semanticCoeff, Finset.sum_add_distrib, add_mul]
        have hV : laplacianV ψ hψ V₁
              (laplacianW ψ hψ W₁ g₁ + laplacianW ψ hψ W₁ g₂) =
            laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ g₁) +
              laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ g₂) := by
          funext X
          simp [laplacianV, semanticCoeff, Finset.sum_add_distrib, add_mul]
        funext B
        rw [hW, hV]
        rfl
      map_smul' := by
        intro c g
        have hW : laplacianW ψ hψ W₁ (c • g) =
            c • laplacianW ψ hψ W₁ g := by
          funext X
          simp [laplacianW, semanticCoeff, Finset.mul_sum, mul_assoc]
        have hV : laplacianV ψ hψ V₁
              (c • laplacianW ψ hψ W₁ g) =
            c • laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ g) := by
          funext X
          simp [laplacianV, semanticCoeff, Finset.mul_sum, mul_assoc]
        funext B
        rw [hW, hV]
        rfl }
  have hlhs : lhsOp f = restrictFunction V₁ W₁ T
      (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) := rfl
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hhybadd (V₂ : Submodule K V) (W₂ : Submodule K W)
      (g h : (V →ₗ[K] W) → ℂ) :
      hybridDerivative ψ hψ V₂ W₂ T (g + h) =
        hybridDerivative ψ hψ V₂ W₂ T g +
          hybridDerivative ψ hψ V₂ W₂ T h := by
    funext A
    simp [hybridDerivative, semanticCoeff, Finset.sum_add_distrib, add_mul]
  have hxadd (V₂ : Submodule K V) (W₂ : Submodule K W)
      (X : W₂ →ₗ[K] (V ⧸ V₂))
      (g h : ((V ⧸ V₂) →ₗ[K] W₂) → ℂ) :
      xDerivative ψ hψ X 0 (g + h) =
        xDerivative ψ hψ X 0 g + xDerivative ψ hψ X 0 h := by
    funext A
    simp [xDerivative, semanticCoeff, Finset.sum_add_distrib, add_mul]
  have htriple_add
      (V₂ : Submodule K V) (W₂ : Submodule K W)
      (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
      (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
        LinearMap.range X = V₁.map V₂.mkQ ∧
        LinearMap.ker X = W₁.comap W₂.subtype})
      (g h : (V →ₗ[K] W) → ℂ) :
      restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T (g + h) =
      restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T g +
          restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T h := by
    funext B
    unfold restrictionTripleTerm
    dsimp only [compositionTransportFunction]
    have hcastAdd (D E : Type _) (heq : D = E)
        (u v : D → ℂ) :
        cast (congrArg (fun Z => Z → ℂ) heq) (u + v) =
          cast (congrArg (fun Z => Z → ℂ) heq) u +
            cast (congrArg (fun Z => Z → ℂ) heq) v := by
      cases heq
      rfl
    rw [hhybadd V₂ W₂ g h, hxadd V₂ W₂ X.1]
    have hdom :
        (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) =
          (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) := by
      rw [X.property.1, X.property.2]
    have htypes :
        ((((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) → ℂ) =
          ((((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) → ℂ) := by
      exact congrArg (fun Z => Z → ℂ) hdom
    have hc := hcastAdd
      ((((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)))
      ((((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)))
      hdom
      (xDerivative ψ hψ X.1 0 (hybridDerivative ψ hψ V₂ W₂ T g))
      (xDerivative ψ hψ X.1 0 (hybridDerivative ψ hψ V₂ W₂ T h))
    exact congrFun hc _
  have hhybsmul (V₂ : Submodule K V) (W₂ : Submodule K W)
      (c : ℂ) (g : (V →ₗ[K] W) → ℂ) :
      hybridDerivative ψ hψ V₂ W₂ T (c • g) =
        c • hybridDerivative ψ hψ V₂ W₂ T g := by
    funext A
    simp [hybridDerivative, semanticCoeff, Finset.mul_sum, mul_assoc]
  have hxsmul (V₂ : Submodule K V) (W₂ : Submodule K W)
      (X : W₂ →ₗ[K] (V ⧸ V₂)) (c : ℂ)
      (g : ((V ⧸ V₂) →ₗ[K] W₂) → ℂ) :
      xDerivative ψ hψ X 0 (c • g) = c • xDerivative ψ hψ X 0 g := by
    funext A
    simp [xDerivative, semanticCoeff, Finset.mul_sum, mul_assoc]
  have htriple_smul
      (V₂ : Submodule K V) (W₂ : Submodule K W)
      (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
      (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
        LinearMap.range X = V₁.map V₂.mkQ ∧
        LinearMap.ker X = W₁.comap W₂.subtype})
      (c : ℂ) (g : (V →ₗ[K] W) → ℂ) :
      restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T (c • g) =
        c • restrictionTripleTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X T g := by
    funext B
    unfold restrictionTripleTerm
    dsimp only [compositionTransportFunction]
    have hcastSmul (D E : Type _) (heq : D = E)
        (c : ℂ) (u : D → ℂ) :
        cast (congrArg (fun Z => Z → ℂ) heq) (c • u) =
          c • cast (congrArg (fun Z => Z → ℂ) heq) u := by
      cases heq
      rfl
    rw [hhybsmul V₂ W₂ c g, hxsmul V₂ W₂ X.1 c]
    have hdom :
        (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) =
          (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) := by
      rw [X.property.1, X.property.2]
    have htypes :
        ((((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)) → ℂ) =
          ((((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)) → ℂ) :=
      congrArg (fun Z => Z → ℂ) hdom
    have hc := hcastSmul
      ((((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K] (LinearMap.ker X.1)))
      ((((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K] (W₁.comap W₂.subtype)))
      hdom c
      (xDerivative ψ hψ X.1 0 (hybridDerivative ψ hψ V₂ W₂ T g))
    exact congrFun hc _
  let rhsOp : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ]
      (((V ⧸ V₁) →ₗ[K] W₁) → ℂ) :=
    { toFun := fun g =>
        ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
          ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
            ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype},
            restrictionTripleTerm ψ hψ V₁ W₁ V₂.1 W₂.1
              V₂.2 W₂.2 X T g
      map_add' := by
        intro g h
        simp_rw [htriple_add]
        simp only [Finset.sum_add_distrib]
      map_smul' := by
        intro c g
        simp_rw [htriple_smul]
        simp only [Finset.smul_sum, RingHom.id_apply] }
  have hchar (Y : W →ₗ[K] V) :
      lhsOp (traceChar ψ Y) = rhsOp (traceChar ψ Y) := by
    let raw : Prop := V₁ ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ W₁
    have hleft : lhsOp (traceChar ψ Y) =
        if raw then
          fun B : (V ⧸ V₁) →ₗ[K] W₁ =>
            traceChar ψ Y T * traceChar ψ (restrictionFrequency Y V₁ W₁) B
        else 0 := by
      change restrictFunction V₁ W₁ T
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ (traceChar ψ Y))) = _
      have hcomp :
          laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ (traceChar ψ Y)) =
            fun A => ∑ Z ∈ Finset.univ.filter
              (fun Z : W →ₗ[K] V => V₁ ≤ LinearMap.range Z ∧
                LinearMap.ker Z ≤ W₁),
              semanticCoeff ψ hψ (traceChar ψ Y) Z * traceChar ψ Z A := by
        funext A
        exact laplacianComposition_apply ψ hψ V₁ W₁ (traceChar ψ Y) A
      rw [hcomp]
      by_cases hr : raw
      · simp only [if_pos hr]
        funext B
        simp only [restrictFunction]
        rw [Finset.sum_eq_single Y]
        · rw [semanticCoeff_traceChar]
          simp only [if_true, one_mul]
          exact traceChar_restriction ψ Y V₁ W₁ B T
        · intro Z hZ hZY
          simp [semanticCoeff_traceChar, Ne.symm hZY]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)).elim
      · simp only [if_neg hr]
        funext B
        simp only [restrictFunction]
        apply Finset.sum_eq_zero
        intro Z hZ
        rw [semanticCoeff_traceChar]
        have hZY : Y ≠ Z := by
          intro he
          subst Z
          exact hr (by simpa using hZ)
        simp [hZY]
    have hright : rhsOp (traceChar ψ Y) =
        if raw then
          fun B : (V ⧸ V₁) →ₗ[K] W₁ =>
            traceChar ψ Y T * traceChar ψ (restrictionFrequency Y V₁ W₁) B
        else 0 := by
      have hrhs_fun : rhsOp (traceChar ψ Y) =
          (∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
            ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
              ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
                LinearMap.range X = V₁.map V₂.1.mkQ ∧
                LinearMap.ker X = W₁.comap W₂.1.subtype},
                restrictionTripleTerm ψ hψ V₁ W₁ V₂.1 W₂.1
                  V₂.2 W₂.2 X T (traceChar ψ Y)) := by
        rfl
      rw [hrhs_fun]
      by_cases hr : raw
      · simp only [if_pos hr]
        obtain ⟨d, hd, huniq⟩ :=
          LaplacianDecomposition.restrictionLaplacian_existsUnique
            (Y := Y) (V₁ := V₁) (W₁ := W₁)
            hr.2 hr.1
        let Vi : {V₂ : Submodule K V // V₂ ≤ V₁} := ⟨d.V₂, d.hV⟩
        let Wi : {W₂ : Submodule K W // W₁ ≤ W₂} := ⟨d.W₂, d.hW⟩
        let Xi : {X : Wi.1 →ₗ[K] (V ⧸ Vi.1) //
            LinearMap.range X = V₁.map Vi.1.mkQ ∧
            LinearMap.ker X = W₁.comap Wi.1.subtype} :=
          ⟨d.X, d.hXrange, d.hXker⟩
        have hactive (V₂ : {V₂ : Submodule K V // V₂ ≤ V₁})
            (W₂ : {W₂ : Submodule K W // W₁ ≤ W₂})
            (X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype})
            (hret : derivativeRetained Y V₂.1 W₂.1)
            (hmap : MapLE X.1 (restrictionFrequency Y V₂.1 W₂.1)) :
            V₂ = Vi ∧ W₂ = Wi := by
          let d' : LaplacianDecomposition Y V₁ W₁ :=
            { W₂ := W₂.1
              V₂ := V₂.1
              hW := W₂.2
              hV := V₂.2
              X := X.1
              hXrange := X.property.1
              hXker := X.property.2
              hY := hret.2
              hMap := by simpa [restrictionFrequency] using hmap }
          have hpairs := LaplacianDecomposition.restrictionLaplacian_unique
            Y V₁ W₁ hr.1 d'
          have hdPairs := LaplacianDecomposition.restrictionLaplacian_unique
            Y V₁ W₁ hr.1 d
          have hW : d'.W₂ = d.W₂ := hpairs.1.trans hdPairs.1.symm
          have hV : d'.V₂ = d.V₂ := hpairs.2.trans hdPairs.2.symm
          exact ⟨Subtype.ext hV, Subtype.ext hW⟩
        have hzero (V₂ : {V₂ : Submodule K V // V₂ ≤ V₁})
            (W₂ : {W₂ : Submodule K W // W₁ ≤ W₂})
            (X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype})
            (hV₂ : V₂ ≠ Vi) :
            restrictionTripleTerm ψ hψ V₁ W₁ V₂.1 W₂.1
              V₂.2 W₂.2 X T (traceChar ψ Y) = 0 := by
          funext B
          by_cases hret : derivativeRetained Y V₂.1 W₂.1
          · by_cases hmap : MapLE X.1 (restrictionFrequency Y V₂.1 W₂.1)
            · exact (hV₂ (hactive V₂ W₂ X hret hmap).1).elim
            · exact restrictionTripleTerm_traceChar_mapLE_zero ψ hψ Y V₁ W₁
                V₂.1 W₂.1 V₂.2 W₂.2 X T B hret hmap
          · exact restrictionTripleTerm_traceChar_zero ψ hψ Y V₁ W₁
              V₂.1 W₂.1 V₂.2 W₂.2 X T B hret
        rw [Finset.sum_eq_single Vi]
        · rw [Finset.sum_eq_single Wi]
          · rw [Finset.sum_eq_single Xi]
            · have hdret : derivativeRetained Y d.V₂ d.W₂ :=
                ⟨d.hV.trans hr.1, d.hY⟩
              have hdmap : MapLE d.X (restrictionFrequency Y d.V₂ d.W₂) := by
                simpa [restrictionFrequency] using d.hMap
              funext B
              exact restrictionTripleTerm_traceChar ψ hψ Y V₁ W₁
                d.V₂ d.W₂ d.hV d.hW (show _ from Xi) hdret hdmap T B
            · intro Z hZ hZX
              by_cases hret : derivativeRetained Y Vi.1 Wi.1
              · by_cases hmap : MapLE Z.1 (restrictionFrequency Y Vi.1 Wi.1)
                · exact (hZX (by
                    have hz : Z = Xi := by
                      let d' : LaplacianDecomposition Y V₁ W₁ :=
                        { W₂ := Wi.1
                          V₂ := Vi.1
                          hW := Wi.2
                          hV := Vi.2
                          X := Z.1
                          hXrange := Z.property.1
                          hXker := Z.property.2
                          hY := hret.2
                          hMap := by simpa [restrictionFrequency] using hmap }
                      have heq : d' = d := huniq d' trivial
                      have heqX : HEq d'.X d.X := by
                        exact congr_arg_heq
                          (fun z : LaplacianDecomposition Y V₁ W₁ => z.X) heq
                      apply Subtype.ext
                      exact eq_of_heq heqX
                    exact hz)).elim
                · funext B
                  exact restrictionTripleTerm_traceChar_mapLE_zero ψ hψ Y V₁ W₁
                    Vi.1 Wi.1 Vi.2 Wi.2 Z T B hret hmap
              · funext B
                exact restrictionTripleTerm_traceChar_zero ψ hψ Y V₁ W₁
                  Vi.1 Wi.1 Vi.2 Wi.2 Z T B hret
            · intro hnot
              exact (hnot (Finset.mem_univ _)).elim
          · intro W₂ hW₂ hWXi
            apply Finset.sum_eq_zero
            intro X hX
            by_cases hret : derivativeRetained Y Vi.1 W₂.1
            · by_cases hmap : MapLE X.1 (restrictionFrequency Y Vi.1 W₂.1)
              · exact (hWXi (hactive Vi W₂ X hret hmap).2).elim
              · funext B
                exact restrictionTripleTerm_traceChar_mapLE_zero ψ hψ Y V₁ W₁
                  Vi.1 W₂.1 Vi.2 W₂.2 X T B hret hmap
            · funext B
              exact restrictionTripleTerm_traceChar_zero ψ hψ Y V₁ W₁
                Vi.1 W₂.1 Vi.2 W₂.2 X T B hret
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        · intro V₂ hV₂ hVVi
          apply Finset.sum_eq_zero
          intro W₂ hW₂
          apply Finset.sum_eq_zero
          intro X hX
          exact hzero V₂ W₂ X hVVi
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · simp only [if_neg hr]
        apply Finset.sum_eq_zero
        intro V₂ hV₂
        apply Finset.sum_eq_zero
        intro W₂ hW₂
        apply Finset.sum_eq_zero
        intro X hX
        by_cases hret : derivativeRetained Y V₂.1 W₂.1
        · by_cases hmap : MapLE X.1 (restrictionFrequency Y V₂.1 W₂.1)
          · exact (hr (derivativeRetained_of_candidate Y V₁ W₁
              V₂.1 W₂.1 X hret hmap)).elim
          · funext B
            exact restrictionTripleTerm_traceChar_mapLE_zero ψ hψ Y V₁ W₁
              V₂.1 W₂.1 V₂.2 W₂.2 X T B hret hmap
        · funext B
          exact restrictionTripleTerm_traceChar_zero ψ hψ Y V₁ W₁
            V₂.1 W₂.1 V₂.2 W₂.2 X T B hret
    rw [hleft, hright]
  have hop : lhsOp = rhsOp := by
    apply b.ext
    intro Y
    rw [show b Y = traceChar ψ Y by
      exact traceCharBasis_apply ψ hψ Y]
    exact hchar Y
  have hf := congrArg (fun L => L f) hop
  simpa [lhsOp, rhsOp] using hf

end Grassmann.EKL
