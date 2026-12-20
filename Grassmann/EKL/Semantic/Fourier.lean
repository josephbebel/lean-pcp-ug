import Grassmann.EKL.Semantic.CharacterRestriction

/-!
# Fourier characters on spaces of linear maps

The characters `u_X(A) = ψ(tr(X A))` of `L(V, W)`, indexed by frequencies `X : W → V`, and the
Fourier coefficients `f̂(X)` of a function `f` on `L(V, W)`, as in Ellis–Kindler–Lifshitz, *An
analogue of Bonami's lemma for functions on spaces of linear maps* (EKL, §3). The file proves that
`X ↦ u_X` is a bijection onto the characters, that `f̂(X)` is the normalized inner product of `f`
with `u_X`, and Lemma 3.7 of EKL, the Fourier formula for restrictions
(`restriction_fourier_coeff`). It works with abstract linear maps; the matrix model of
`Grassmann.EKL.Basic` is related to it in `Grassmann.EKL.Semantic.MatrixBridge`.
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] [Finite V] [Finite W]

/-- The character `u_X(A) = ψ(tr(X ∘ A))` of `L(V, W)` indexed by the frequency `X : W → V`. -/
def traceChar (ψ : AddChar K ℂ) (X : W →ₗ[K] V) :
    AddChar (V →ₗ[K] W) ℂ :=
  ψ.compAddMonoidHom
    { toFun := fun A => (LinearMap.trace K V) (X.comp A)
      map_zero' := by simp
      map_add' := by
        intro A B
        simp [LinearMap.comp_add, (LinearMap.trace K V).map_add] }

omit [Fintype K] [FiniteDimensional K W] [Finite V] [Finite W] in
theorem traceChar_injective (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Function.Injective (traceChar ψ : (W →ₗ[K] V) → AddChar (V →ₗ[K] W) ℂ) := by
  intro X Y hXY
  by_contra hXY'
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp hψ
  have hdiff : X - Y ≠ 0 := sub_ne_zero.mpr hXY'
  obtain ⟨A, hA⟩ := trace_pairing_surjective (X - Y) hdiff t
  have hev := congrArg (fun χ : AddChar (V →ₗ[K] W) ℂ => χ A) hXY
  have hzero : ψ ((LinearMap.trace K V) ((X - Y).comp A)) = 1 := by
    rw [LinearMap.sub_comp, (LinearMap.trace K V).map_sub]
    rw [AddChar.map_sub_eq_div]
    rw [show ψ ((LinearMap.trace K V) (X.comp A)) =
      ψ ((LinearMap.trace K V) (Y.comp A)) by simpa [traceChar] using hev]
    have hval : ψ ((LinearMap.trace K V) (Y.comp A)) ≠ 0 := by
      intro hz
      exact (ψ.val_isUnit _).ne_zero hz
    exact div_self hval
  rw [hA] at hzero
  exact ht hzero

/-- For a nontrivial `ψ`, the bijection `X ↦ u_X` from frequencies to characters of `L(V, W)`. -/
def traceCharEquiv (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (W →ₗ[K] V) ≃ AddChar (V →ₗ[K] W) ℂ := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  letI : Finite (W →ₗ[K] V) :=
    Cardinal.mk_lt_aleph0_iff.mp (cardinal_lt_aleph0_of_finiteDimensional K _)
  letI : Finite (V →ₗ[K] W) :=
    Cardinal.mk_lt_aleph0_iff.mp (cardinal_lt_aleph0_of_finiteDimensional K _)
  letI := Fintype.ofFinite (W →ₗ[K] V)
  letI := Fintype.ofFinite (V →ₗ[K] W)
  apply Equiv.ofBijective (traceChar ψ)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · exact traceChar_injective ψ hψ
  · rw [AddChar.card_eq (α := V →ₗ[K] W)]
    rw [Module.card_eq_pow_finrank (K := K) (V := W →ₗ[K] V),
      Module.card_eq_pow_finrank (K := K) (V := V →ₗ[K] W)]
    rw [Module.finrank_linearMap K K W V, Module.finrank_linearMap K K V W]
    congr 1
    ring

/-- The basis `(u_X)_X` of the functions `L(V, W) → ℂ`. -/
def traceCharBasis (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    Module.Basis (W →ₗ[K] V) ℂ ((V →ₗ[K] W) → ℂ) := by
  letI : Finite (W →ₗ[K] V) :=
    Cardinal.mk_lt_aleph0_iff.mp (cardinal_lt_aleph0_of_finiteDimensional K _)
  letI : Finite (V →ₗ[K] W) :=
    Cardinal.mk_lt_aleph0_iff.mp (cardinal_lt_aleph0_of_finiteDimensional K _)
  exact (AddChar.complexBasis (V →ₗ[K] W)).reindex (traceCharEquiv ψ hψ).symm

lemma traceCharBasis_apply (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (X : W →ₗ[K] V) : traceCharBasis ψ hψ X = traceChar ψ X := by
  letI : Finite (V →ₗ[K] W) :=
    Cardinal.mk_lt_aleph0_iff.mp (cardinal_lt_aleph0_of_finiteDimensional K _)
  unfold traceCharBasis
  rw [Module.Basis.reindex_apply, AddChar.complexBasis_apply]
  rfl

/-- The frequency of the restricted character: `X` restricted to `W₁` and composed with
`V → V ⧸ V₁`, a map `W₁ → V ⧸ V₁`. -/
def restrictionFrequency (X : W →ₗ[K] V) (V₁ : Submodule K V)
    (W₁ : Submodule K W) : W₁ →ₗ[K] (V ⧸ V₁) :=
  (V₁.mkQ.comp X).comp W₁.subtype

lemma traceChar_restriction (ψ : AddChar K ℂ) (X : W →ₗ[K] V)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (A' : (V ⧸ V₁) →ₗ[K] W₁) (T : V →ₗ[K] W) :
    traceChar ψ X (W₁.subtype.comp (A'.comp V₁.mkQ) + T) =
      traceChar ψ X T * traceChar ψ (restrictionFrequency X V₁ W₁) A' := by
  simpa [traceChar, restrictionFrequency] using
    (addChar_restriction ψ X V₁ W₁ A' T)

/-- The Fourier coefficient `f̂(X)`: the coordinate of `f` at `u_X` in the basis
`traceCharBasis`. -/
def semanticCoeff (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) : ℂ :=
  (traceCharBasis ψ hψ).repr f X

local instance traceFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective

local instance traceFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _

/-- `f̂(X) = 𝔼_A f(A) · conj(u_X(A))`. -/
theorem semanticCoeff_eq_normalized_average
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ f X =
      (∑ A : V →ₗ[K] W, f A * star (traceChar ψ X A)) /
        (Fintype.card (V →ₗ[K] W) : ℂ) := by
  classical
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  let L : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => (∑ A : V →ₗ[K] W, g A * star (b X A)) /
          (Fintype.card (V →ₗ[K] W) : ℂ)
      map_add' := by
        intro g h
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
      map_smul' := by
        intro c g
        simp only [Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        simp only [RingHom.id_apply]
        ring }
  have horth (Y : W →ₗ[K] V) :
      L (b Y) = if Y = X then 1 else 0 := by
    change (∑ A : V →ₗ[K] W, (b Y) A * star ((b X) A)) /
      (Fintype.card (V →ₗ[K] W) : ℂ) = _
    have hh := AddChar.wInner_cWeight_eq_boole (traceChar ψ X) (traceChar ψ Y)
    rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card] at hh
    have hxy : traceChar ψ X = traceChar ψ Y ↔ Y = X := by
      rw [(traceChar_injective ψ hψ).eq_iff]
      exact eq_comm
    simp only [hxy] at hh
    simpa [b, traceCharBasis_apply, RCLike.inner_apply, mul_comm] using hh
  have hexp := congrArg L (b.sum_repr f)
  rw [map_sum] at hexp
  simp_rw [map_smul] at hexp
  simp_rw [horth] at hexp
  simp only [smul_eq_mul] at hexp
  simp at hexp
  simpa [L, b, semanticCoeff, traceCharBasis_apply, Finsupp.sum_apply,
    Finset.sum_mul, Finset.mul_sum] using hexp

local instance traceFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

open scoped Classical

/-- **EKL Lemma 3.7** (Fourier formula for restrictions): the coefficient of `f_{(V₁,W₁)→T}` at
`Y : W₁ → V ⧸ V₁` is `∑ f̂(X) u_X(T)` over the frequencies `X` whose restriction
(`restrictionFrequency`) is `Y`. -/
theorem restriction_fourier_coeff
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (T : V →ₗ[K] W) (Y : W₁ →ₗ[K] (V ⧸ V₁)) :
    (traceCharBasis ψ hψ).repr
        (fun A' : (V ⧸ V₁) →ₗ[K] W₁ =>
          f (W₁.subtype.comp (A'.comp V₁.mkQ) + T)) Y =
      ∑ X ∈ Finset.univ.filter
        (fun X : W →ₗ[K] V => restrictionFrequency X V₁ W₁ = Y),
      semanticCoeff ψ hψ f X * traceChar ψ X T := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  letI : Finite (W₁ →ₗ[K] (V ⧸ V₁)) :=
    Finite.of_injective (fun f : W₁ →ₗ[K] (V ⧸ V₁) => (f : W₁ → (V ⧸ V₁)))
      DFunLike.coe_injective
  let b' := traceCharBasis (K := K) (V := V ⧸ V₁) (W := W₁) ψ hψ
  let R : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ] ((V ⧸ V₁ →ₗ[K] W₁) → ℂ) :=
    { toFun := fun g A' => g (W₁.subtype.comp (A'.comp V₁.mkQ) + T)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hexp := congrArg R (b.sum_repr f)
  rw [map_sum] at hexp
  simp_rw [map_smul] at hexp
  have hterm (X : W →ₗ[K] V) :
      (b.repr f X) • R (b X) =
        (semanticCoeff ψ hψ f X * traceChar ψ X T) •
          b' (restrictionFrequency X V₁ W₁) := by
    funext A'
    simp [R, b, b', semanticCoeff, traceCharBasis_apply,
      traceChar_restriction, smul_eq_mul, mul_assoc]
  simp_rw [hterm] at hexp
  have hcoef := congrArg (fun g => b'.repr g Y) hexp
  simp only [map_sum, Module.Basis.repr_self, Finsupp.single_apply] at hcoef
  simp +contextual [R, b, b', semanticCoeff, Finsupp.sum_apply,
    Finset.sum_filter, Finsupp.single_apply, ite_mul, mul_ite] at hcoef ⊢
  simp only [eq_comm (a := Y)] at hcoef
  exact hcoef.symm

end Grassmann.EKL
