import Grassmann.EKL.Semantic.Fourier

/-!
# Fourier coefficients of products

On the space of linear maps `V →ₗ[K] W`, the product of trace characters is
`u_Y u_Z = u_{Y+Z}` (`traceChar_mul`), so the Fourier coefficients `semanticCoeff` of a pointwise
product are the convolution of the coefficients of the factors (`semanticCoeff_mul`).  This is the
convolution step in the proof of the degree-reduction lemma of Ellis–Kindler–Lifshitz, *An analogue
of Bonami's lemma for functions on spaces of linear maps* (EKL, §5).
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] [Finite V] [Finite W]

local instance finiteMap : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance fintypeMap : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance finiteFreq : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance fintypeFreq : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

omit [Fintype K] [FiniteDimensional K V] [FiniteDimensional K W] [Finite V] [Finite W] in
/-- The product of the trace characters `u_Y` and `u_Z` is `u_{Y+Z}`. -/
lemma traceChar_mul (ψ : AddChar K ℂ) (Y Z : W →ₗ[K] V) :
    (traceChar ψ Y : (V →ₗ[K] W) → ℂ) * traceChar ψ Z = traceChar ψ (Y + Z) := by
  funext A
  change ψ ((LinearMap.trace K V) (Y.comp A)) * ψ ((LinearMap.trace K V) (Z.comp A)) =
      ψ ((LinearMap.trace K V) ((Y + Z).comp A))
  rw [← ψ.map_add_eq_mul]
  congr 1
  simp [LinearMap.add_comp, (LinearMap.trace K V).map_add]

/-- The Fourier coefficient of a pointwise product is the convolution of the coefficients:
`(f g)^(X) = ∑_Y f̂(Y) ĝ(X - Y)`. -/
theorem semanticCoeff_mul
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f g : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (fun A => f A * g A) X =
      ∑ Y : W →ₗ[K] V, semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ g (X - Y) := by
  classical
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hprod (Y Z : W →ₗ[K] V) :
      (b Y : (V →ₗ[K] W) → ℂ) * b Z = b (Y + Z) := by
    change (traceCharBasis ψ hψ Y) * (traceCharBasis ψ hψ Z) = traceCharBasis ψ hψ (Y + Z)
    rw [traceCharBasis_apply, traceCharBasis_apply, traceCharBasis_apply]
    exact traceChar_mul ψ Y Z
  have hf : f = ∑ Y : W →ₗ[K] V, semanticCoeff ψ hψ f Y • b Y := by
    simpa [b, semanticCoeff] using (b.sum_repr f).symm
  have hg : g = ∑ Z : W →ₗ[K] V, semanticCoeff ψ hψ g Z • b Z := by
    simpa [b, semanticCoeff] using (b.sum_repr g).symm
  have hfA (A : V →ₗ[K] W) :
      f A = ∑ Y : W →ₗ[K] V, semanticCoeff ψ hψ f Y * b Y A := by
    calc
      f A = (∑ Y : W →ₗ[K] V, semanticCoeff ψ hψ f Y • b Y) A := congrFun hf A
      _ = _ := by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hgA (A : V →ₗ[K] W) :
      g A = ∑ Z : W →ₗ[K] V, semanticCoeff ψ hψ g Z * b Z A := by
    calc
      g A = (∑ Z : W →ₗ[K] V, semanticCoeff ψ hψ g Z • b Z) A := congrFun hg A
      _ = _ := by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfg :
      (fun A : V →ₗ[K] W => f A * g A) =
        ∑ Y : W →ₗ[K] V, ∑ Z : W →ₗ[K] V,
          (semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ g Z) • b (Y + Z) := by
    funext A
    rw [hfA A, hgA A]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Z hZ
    have hprodA : b Y A * b Z A = b (Y + Z) A := by
      have h := congrFun (hprod Y Z) A
      simpa only [Pi.mul_apply] using h
    calc
      semanticCoeff ψ hψ f Y * b Y A * (semanticCoeff ψ hψ g Z * b Z A) =
          semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ g Z * (b Y A * b Z A) := by ring
      _ = semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ g Z * b (Y + Z) A := by rw [hprodA]
      _ = (semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ g Z) • b (Y + Z) A := by rfl
  rw [hfg]
  change (b.repr (∑ Y : W →ₗ[K] V, ∑ Z : W →ₗ[K] V,
      (semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ g Z) • b (Y + Z))) X = _
  rw [map_sum]
  simp_rw [map_sum, map_smul]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hrepr (Y Z : W →ₗ[K] V) :
      (b.repr (b (Y + Z))) X = Finsupp.single (Y + Z) 1 X := by
    rw [Module.Basis.repr_self]
  apply Finset.sum_congr rfl
  intro Y hY
  rw [Finset.sum_eq_single (X - Y)]
  · rw [hrepr]
    simp only [Finsupp.single_apply]
    have hYZ : Y + (X - Y) = X := by abel
    simp [hYZ]
  · intro Z hZ hZX
    rw [hrepr]
    simp only [Finsupp.single_apply]
    have hsum : Y + Z ≠ X := by
      intro he
      apply hZX
      calc
        Z = (Y + Z) - Y := by abel
        _ = X - Y := by rw [he]
    simp [hsum, hsum.symm]
  · simp

end Grassmann.EKL
