import Grassmann.EKL.Semantic.Fourier
import Grassmann.EKL.Derivative.Rank

/-!
# Fourier level projections and the hybrid derivative

The level projections of functions on `V →ₗ[K] W`, the hybrid derivative and the
`X`-derivative of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces of
linear maps* (EKL) §3, and how the derivatives shift levels.

A derivative keeps precisely the frequencies satisfying two incidence conditions and then
restricts their characters to an affine slice.  The derivative with respect to
`(V₁, W₁)` lowers the level by `dim V₁ + codim W₁` (`hybridDerivative_degree_shift`) and
kills every level below that (`hybridDerivative_low_degree`); the `X`-derivative lowers it by
`rank X` (`xDerivative_degree_shift`, `xDerivative_low_degree`).
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] [Finite V] [Finite W]

open scoped Classical

local instance derivativeFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective

local instance derivativeFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective

local instance derivativeFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _

local instance derivativeFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

local instance derivativeFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

/-- The level-`d` part of `f`: the sum of its Fourier terms `f̂(X) χ_X` over frequencies
`X : W →ₗ[K] V` of rank `d`. -/
def semanticLevel (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (d : ℕ)
    (f : (V →ₗ[K] W) → ℂ) : (V →ₗ[K] W) → ℂ :=
  fun A => ∑ X ∈ Finset.univ.filter
    (fun X : W →ₗ[K] V => Module.finrank K (LinearMap.range X) = d),
    semanticCoeff ψ hψ f X * traceChar ψ X A

/-- The incidence conditions under which the frequency `X` survives the derivative along
`(V₁, W₁)`: `V₁ ⊆ range X` and `X⁻¹(V₁) ⊆ W₁`. -/
def derivativeRetained (X : W →ₗ[K] V) (V₁ : Submodule K V)
    (W₁ : Submodule K W) : Prop :=
  V₁ ≤ LinearMap.range X ∧ Submodule.comap X V₁ ≤ W₁

/-- The hybrid derivative of `f` along `(V₁, W₁)` at the shift `T`: keep the Fourier terms whose
frequency satisfies `derivativeRetained`, weight each by its character at `T`, and restrict the
frequency to `W₁ →ₗ[K] (V ⧸ V₁)`.  It is a function on `(V ⧸ V₁) →ₗ[K] W₁`. -/
def hybridDerivative (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) : ((V ⧸ V₁) →ₗ[K] W₁) → ℂ :=
  fun A' => ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
    derivativeRetained X V₁ W₁),
    semanticCoeff ψ hψ f X * traceChar ψ X T *
      traceChar ψ (restrictionFrequency X V₁ W₁) A'

/-- The `X`-derivative of `f` at the shift `T`: keep the Fourier terms whose frequency `Y`
satisfies `MapLE X Y`, weight each by its character at `T`, and restrict the frequency to
`ker X →ₗ[K] (V ⧸ range X)`.  It is a function on `(V ⧸ range X) →ₗ[K] ker X`. -/
def xDerivative (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (X : W →ₗ[K] V) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) :
    ((V ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) → ℂ :=
  fun A' => ∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y),
    semanticCoeff ψ hψ f Y * traceChar ψ Y T *
      traceChar ψ (restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X)) A'

theorem semanticCoeff_semanticLevel
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (d : ℕ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (semanticLevel ψ hψ d f) X =
      if Module.finrank K (LinearMap.range X) = d then semanticCoeff ψ hψ f X else 0 := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hlevel : semanticLevel ψ hψ d f =
      ∑ Y ∈ Finset.univ.filter
        (fun Y : W →ₗ[K] V => Module.finrank K (LinearMap.range Y) = d),
        semanticCoeff ψ hψ f Y • b Y := by
    funext A
    simp only [semanticLevel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [traceCharBasis_apply]
  rw [hlevel]
  change (b.repr (∑ Y ∈ Finset.univ.filter
      (fun Y : W →ₗ[K] V => Module.finrank K (LinearMap.range Y) = d),
      semanticCoeff ψ hψ f Y • b Y)) X =
    if Module.finrank K (LinearMap.range X) = d then b.repr f X else 0
  change (b.repr (∑ Y ∈ Finset.univ.filter
      (fun Y : W →ₗ[K] V => Module.finrank K (LinearMap.range Y) = d),
      (b.repr f Y) • b Y)) X =
    if Module.finrank K (LinearMap.range X) = d then b.repr f X else 0
  rw [map_sum]
  simp_rw [map_smul]
  have hrepr (Y : W →ₗ[K] V) :
      (b.repr (b Y)) X = Finsupp.single Y 1 X := by
    rw [Module.Basis.repr_self]
  simp only [Finsupp.finsetSum_apply]
  by_cases h : Module.finrank K (LinearMap.range X) = d
  · simp only [if_pos h]
    rw [Finset.sum_eq_single X]
    · simp only [Finsupp.smul_apply, hrepr, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro Y hY hYX
      simp [Finsupp.smul_apply, hrepr, Finsupp.single_apply, hYX]
    · simp [h]
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro Y hY
    have hYX : Y ≠ X := by
      intro he
      subst Y
      exact h (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hY)
    simp [Finsupp.smul_apply, hrepr, Finsupp.single_apply, hYX]

theorem hybridDerivative_degree_shift
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (V₁ : Submodule K V) (W₁ : Submodule K W) (T : V →ₗ[K] W)
    (d : ℕ) :
    hybridDerivative ψ hψ V₁ W₁ T (semanticLevel ψ hψ (d +
      (Module.finrank K V₁ + (Module.finrank K W - Module.finrank K W₁))) f) =
      semanticLevel ψ hψ d
        (hybridDerivative ψ hψ V₁ W₁ T f) := by
  let b := traceCharBasis (K := K) (V := V ⧸ V₁) (W := W₁) ψ hψ
  have hcoeff (g : (V →ₗ[K] W) → ℂ) (Y : W₁ →ₗ[K] (V ⧸ V₁)) :
      semanticCoeff ψ hψ (hybridDerivative ψ hψ V₁ W₁ T g) Y =
        ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
          derivativeRetained X V₁ W₁),
          if restrictionFrequency X V₁ W₁ = Y then
      semanticCoeff ψ hψ g X * traceChar ψ X T else 0 := by
    rw [show semanticCoeff ψ hψ (hybridDerivative ψ hψ V₁ W₁ T g) Y =
      b.repr (hybridDerivative ψ hψ V₁ W₁ T g) Y by rfl]
    rw [show hybridDerivative ψ hψ V₁ W₁ T g =
      ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
        derivativeRetained X V₁ W₁),
        (semanticCoeff ψ hψ g X * traceChar ψ X T) •
          b (restrictionFrequency X V₁ W₁) by
      funext A'
      simp [hybridDerivative, b, traceCharBasis_apply]]
    change b.repr (∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
      derivativeRetained X V₁ W₁),
      (semanticCoeff ψ hψ g X * traceChar ψ X T) •
        b (restrictionFrequency X V₁ W₁)) Y = _
    rw [map_sum]
    simp_rw [map_smul, Module.Basis.repr_self]
    classical
    simp [Finsupp.single_apply]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases he : restrictionFrequency X V₁ W₁ = Y <;> simp [he, eq_comm (a := Y)]
  let i := Module.finrank K V₁ + (Module.finrank K W - Module.finrank K W₁)
  let b' := traceCharBasis (K := K) (V := V ⧸ V₁) (W := W₁) ψ hψ
  apply b'.repr.injective
  change b'.repr (hybridDerivative ψ hψ V₁ W₁ T
      (semanticLevel ψ hψ (d + i) f)) =
    b'.repr (semanticLevel ψ hψ d
      (hybridDerivative ψ hψ V₁ W₁ T f))
  apply Finsupp.ext
  intro Y
  change semanticCoeff ψ hψ
      (hybridDerivative ψ hψ V₁ W₁ T (semanticLevel ψ hψ (d + i) f)) Y =
    semanticCoeff ψ hψ (semanticLevel ψ hψ d
      (hybridDerivative ψ hψ V₁ W₁ T f)) Y
  rw [hcoeff, semanticCoeff_semanticLevel]
  rw [hcoeff f Y]
  by_cases hy : Module.finrank K (LinearMap.range Y) = d
  · simp only [if_pos hy]
    simp_rw [semanticCoeff_semanticLevel]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases he : restrictionFrequency X V₁ W₁ = Y
    · simp only [if_pos he]
      have hret : derivativeRetained X V₁ W₁ := (Finset.mem_filter.mp hX).2
      have hlin := linearAlgebraic_rank X V₁ W₁ hret.1 hret.2
      have hlin' : Module.finrank K (LinearMap.range
          (restrictionFrequency X V₁ W₁)) + i =
          Module.finrank K (LinearMap.range X) := by
        convert hlin using 1 <;>
          simp only [restrictionFrequency, i, Nat.add_assoc] <;> rfl
      rw [he, hy] at hlin'
      simp [hlin'.symm, he]
    · simp only [if_neg he]
  · simp only [if_neg hy]
    simp_rw [semanticCoeff_semanticLevel]
    apply Finset.sum_eq_zero
    intro X hX
    have hret : derivativeRetained X V₁ W₁ := (Finset.mem_filter.mp hX).2
    by_cases he : restrictionFrequency X V₁ W₁ = Y
    · have hxi : Module.finrank K (LinearMap.range X) ≠ d + i := by
        intro hx
        have hlin := linearAlgebraic_rank X V₁ W₁ hret.1 hret.2
        have hlin' : Module.finrank K (LinearMap.range
            (restrictionFrequency X V₁ W₁)) + i =
            Module.finrank K (LinearMap.range X) := by
          convert hlin using 1 <;>
            simp only [restrictionFrequency, i, Nat.add_assoc] <;> rfl
        have hri : Module.finrank K (LinearMap.range
            (restrictionFrequency X V₁ W₁)) = d := by omega
        rw [he] at hri
        exact hy hri
      simp [hxi, he]
    · simp [he]

theorem hybridDerivative_low_degree
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (V₁ : Submodule K V) (W₁ : Submodule K W) (T : V →ₗ[K] W)
    (d : ℕ) (hd : d < Module.finrank K V₁ +
      (Module.finrank K W - Module.finrank K W₁)) :
    hybridDerivative ψ hψ V₁ W₁ T (semanticLevel ψ hψ d f) = 0 := by
  funext A'
  simp only [hybridDerivative, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [semanticCoeff_semanticLevel]
  apply Finset.sum_eq_zero
  intro X hX
  have hret : derivativeRetained X V₁ W₁ := (Finset.mem_filter.mp hX).2
  have hne : Module.finrank K (LinearMap.range X) ≠ d := by
    intro hx
    have hlin := linearAlgebraic_rank X V₁ W₁ hret.1 hret.2
    omega
  simp [hne]

theorem xDerivative_degree_shift
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (X : W →ₗ[K] V) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ) :
    xDerivative ψ hψ X T (semanticLevel ψ hψ
      (d + Module.finrank K (LinearMap.range X)) f) =
      semanticLevel ψ hψ d (xDerivative ψ hψ X T f) := by
  let b := traceCharBasis (K := K) (V := V ⧸ LinearMap.range X)
    (W := LinearMap.ker X) ψ hψ
  have hcoeff (g : (V →ₗ[K] W) → ℂ)
      (Y : LinearMap.ker X →ₗ[K] (V ⧸ LinearMap.range X)) :
      semanticCoeff ψ hψ (xDerivative ψ hψ X T g) Y =
        ∑ Z ∈ Finset.univ.filter (fun Z : W →ₗ[K] V => MapLE X Z),
          if restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X) = Y then
            semanticCoeff ψ hψ g Z * traceChar ψ Z T else 0 := by
    rw [show semanticCoeff ψ hψ (xDerivative ψ hψ X T g) Y =
      b.repr (xDerivative ψ hψ X T g) Y by rfl]
    rw [show xDerivative ψ hψ X T g =
      ∑ Z ∈ Finset.univ.filter (fun Z : W →ₗ[K] V => MapLE X Z),
        (semanticCoeff ψ hψ g Z * traceChar ψ Z T) •
          b (restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X)) by
      funext A'
      simp [xDerivative, b, traceCharBasis_apply]]
    change b.repr (∑ Z ∈ Finset.univ.filter
      (fun Z : W →ₗ[K] V => MapLE X Z),
      (semanticCoeff ψ hψ g Z * traceChar ψ Z T) •
        b (restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X))) Y = _
    rw [map_sum]
    simp_rw [map_smul, Module.Basis.repr_self]
    classical
    simp [Finsupp.single_apply]
    apply Finset.sum_congr rfl
    intro Z hZ
    by_cases he : restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X) = Y <;>
      simp [he, eq_comm (a := Y)]
  let i := Module.finrank K (LinearMap.range X)
  let b' := traceCharBasis (K := K) (V := V ⧸ LinearMap.range X)
    (W := LinearMap.ker X) ψ hψ
  apply b'.repr.injective
  change b'.repr (xDerivative ψ hψ X T
      (semanticLevel ψ hψ (d + i) f)) =
    b'.repr (semanticLevel ψ hψ d (xDerivative ψ hψ X T f))
  apply Finsupp.ext
  intro Y
  change semanticCoeff ψ hψ
      (xDerivative ψ hψ X T (semanticLevel ψ hψ (d + i) f)) Y =
    semanticCoeff ψ hψ
      (semanticLevel ψ hψ d (xDerivative ψ hψ X T f)) Y
  rw [hcoeff, semanticCoeff_semanticLevel]
  rw [hcoeff f Y]
  by_cases hy : Module.finrank K (LinearMap.range Y) = d
  · simp only [if_pos hy]
    simp_rw [semanticCoeff_semanticLevel]
    apply Finset.sum_congr rfl
    intro Z hZ
    by_cases he : restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X) = Y
    · simp only [if_pos he]
      have hmap : MapLE X Z := (Finset.mem_filter.mp hZ).2
      have hlin := linearAlgebraic2_rank X Z hmap
      have hlin' : Module.finrank K (LinearMap.range
          (restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X))) + i =
          Module.finrank K (LinearMap.range Z) := by
        convert hlin using 1 <;>
          simp only [restrictionFrequency, i, Nat.add_assoc] <;> rfl
      rw [he, hy] at hlin'
      simp [hlin'.symm, he]
    · simp only [if_neg he]
  · simp only [if_neg hy]
    simp_rw [semanticCoeff_semanticLevel]
    apply Finset.sum_eq_zero
    intro Z hZ
    have hmap : MapLE X Z := (Finset.mem_filter.mp hZ).2
    by_cases he : restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X) = Y
    · have hzi : Module.finrank K (LinearMap.range Z) ≠ d + i := by
        intro hz
        have hlin := linearAlgebraic2_rank X Z hmap
        have hlin' : Module.finrank K (LinearMap.range
            (restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X))) + i =
            Module.finrank K (LinearMap.range Z) := by
          convert hlin using 1 <;>
            simp only [restrictionFrequency, i, Nat.add_assoc] <;> rfl
        have hri : Module.finrank K (LinearMap.range
            (restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X))) = d := by
          omega
        rw [he] at hri
        exact hy hri
      simp [hzi, he]
    · simp [he]

theorem xDerivative_low_degree
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (X : W →ₗ[K] V) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hd : d < Module.finrank K (LinearMap.range X)) :
    xDerivative ψ hψ X T (semanticLevel ψ hψ d f) = 0 := by
  funext A'
  simp only [xDerivative, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [semanticCoeff_semanticLevel]
  apply Finset.sum_eq_zero
  intro Y hY
  have hmap : MapLE X Y := (Finset.mem_filter.mp hY).2
  have hne : Module.finrank K (LinearMap.range Y) ≠ d := by
    intro hy
    have hlin := linearAlgebraic2_rank X Y hmap
    have hrank : Module.finrank K (LinearMap.range
        (restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X))) +
        Module.finrank K (LinearMap.range X) =
        Module.finrank K (LinearMap.range Y) := by
      convert hlin using 1 <;>
        simp only [restrictionFrequency] <;> rfl
    omega
  simp [hne]

end Grassmann.EKL
