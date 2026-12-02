import Grassmann.EKL.Semantic.Fourier

/-!
# The quotient averaging operator

The operator `𝔢_{V/P}` of §3 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions
on spaces of linear maps* (EKL) averages `f` over the shifts `A + B ∘ (V → V ⧸ P)` with
`B : V ⧸ P → W` uniform (`quotientAverage`). Its Fourier expansion keeps exactly the trace
characters whose frequency `X` has `range X ≤ P` (`quotientAverage_eq_sum_range_le`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance quotientFinite (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

local instance quotientMapFinite (P : Submodule K V) :
    Finite ((V ⧸ P) →ₗ[K] W) :=
  Finite.of_injective (fun B : (V ⧸ P) →ₗ[K] W => (B : (V ⧸ P) → W))
    DFunLike.coe_injective

local instance quotientMapFintype (P : Submodule K V) :
    Fintype ((V ⧸ P) →ₗ[K] W) := Fintype.ofFinite _

local instance fullMapFinite : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun X : W →ₗ[K] V => (X : W → V)) DFunLike.coe_injective

local instance fullMapFintype : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

/-- The quotient average `𝔢_{V/P} f (A)`: the mean of `f (A + B ∘ mkQ)` over all linear maps
`B : V ⧸ P → W`, where `mkQ : V → V ⧸ P` is the quotient map. -/
def quotientAverage (P : Submodule K V) (f : (V →ₗ[K] W) → ℂ)
    (A : V →ₗ[K] W) : ℂ :=
  (∑ B : (V ⧸ P) →ₗ[K] W, f (A + B.comp P.mkQ)) /
    (Fintype.card ((V ⧸ P) →ₗ[K] W) : ℂ)

/-- The average of the trace character `u_X` over the maps `B ∘ mkQ`, `B : V ⧸ P → W`, is `1` if
`range X ≤ P` and `0` otherwise. -/
lemma quotient_traceChar_sum
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (P : Submodule K V)
    (X : W →ₗ[K] V) :
    (∑ B : (V ⧸ P) →ₗ[K] W, traceChar ψ X (B.comp P.mkQ)) /
        (Fintype.card ((V ⧸ P) →ₗ[K] W) : ℂ) =
      if LinearMap.range X ≤ P then 1 else 0 := by
  let qfreq : W →ₗ[K] (V ⧸ P) := P.mkQ.comp X
  let φ : AddChar ((V ⧸ P) →ₗ[K] W) ℂ :=
    ψ.compAddMonoidHom
      { toFun := fun B => (LinearMap.trace K (V ⧸ P)) (qfreq.comp B)
        map_zero' := by simp
        map_add' := by
          intro B C
          simp [qfreq, LinearMap.comp_add, (LinearMap.trace K (V ⧸ P)).map_add] }
  have hval (B : (V ⧸ P) →ₗ[K] W) :
      traceChar ψ X (B.comp P.mkQ) = φ B := by
    change ψ ((LinearMap.trace K V) (X.comp (B.comp P.mkQ))) =
      ψ ((LinearMap.trace K (V ⧸ P)) (qfreq.comp B))
    congr 1
    have hc := LinearMap.trace_comp_comm' (R := K) P.mkQ (X.comp B)
    simpa [qfreq, LinearMap.comp_assoc] using hc
  rw [show (∑ B : (V ⧸ P) →ₗ[K] W, traceChar ψ X (B.comp P.mkQ)) =
      ∑ B : (V ⧸ P) →ₗ[K] W, φ B by
    apply Finset.sum_congr rfl
    intro B hB
    exact hval B]
  rw [AddChar.sum_eq_ite]
  classical
  by_cases hr : LinearMap.range X ≤ P
  · have hq : qfreq = 0 := by
      apply LinearMap.ext
      intro w
      apply (Submodule.Quotient.mk_eq_zero P).2
      exact hr ⟨w, rfl⟩
    have hφ : φ = 0 := by
      ext B
      simp [φ, qfreq, hq]
    simp [hφ, hr]
  · have hq : qfreq ≠ 0 := by
      intro hzero
      apply hr
      rw [LinearMap.range_le_iff_comap]
      apply (Submodule.eq_top_iff').2
      intro w
      apply (Submodule.Quotient.mk_eq_zero P).1
      have hw := congrArg (fun g : W →ₗ[K] (V ⧸ P) => g w) hzero
      simpa [qfreq] using hw
    have hφ : φ ≠ 0 := by
      intro hzero
      obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp hψ
      obtain ⟨B, hB⟩ := trace_pairing_surjective qfreq hq t
      apply ht
      have hv := congrArg (fun g : AddChar ((V ⧸ P) →ₗ[K] W) ℂ => g B) hzero
      simpa [φ, hB] using hv
    simp [hφ, hr]

/-- The Fourier expansion of the quotient average (EKL §3):
`𝔢_{V/P} f = ∑_{X : range X ≤ P} f̂(X) u_X`. -/
theorem quotientAverage_eq_sum_range_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (P : Submodule K V)
    (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) :
    quotientAverage P f A =
      ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V => LinearMap.range X ≤ P),
        semanticCoeff ψ hψ f X * traceChar ψ X A := by
  classical
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hf (M : V →ₗ[K] W) :
      f M = ∑ X : W →ₗ[K] V, semanticCoeff ψ hψ f X * traceChar ψ X M := by
    have h := congrFun (b.sum_repr f) M
    simpa [b, semanticCoeff, traceCharBasis_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have hchar (X : W →ₗ[K] V) (B : (V ⧸ P) →ₗ[K] W) :
      traceChar ψ X (A + B.comp P.mkQ) =
        traceChar ψ X A * traceChar ψ X (B.comp P.mkQ) := by
    simp [traceChar, AddChar.map_add_eq_mul]
  have havg (X : W →ₗ[K] V) :
      quotientAverage P (b X) A =
        (if LinearMap.range X ≤ P then 1 else 0) * traceChar ψ X A := by
    unfold quotientAverage
    rw [show (∑ B : (V ⧸ P) →ₗ[K] W,
        b X (A + B.comp P.mkQ)) =
        ∑ B : (V ⧸ P) →ₗ[K] W,
          traceChar ψ X A * traceChar ψ X (B.comp P.mkQ) by
      apply Finset.sum_congr rfl
      intro B hB
      rw [traceCharBasis_apply, hchar]]
    rw [← Finset.mul_sum, mul_div_assoc, quotient_traceChar_sum ψ hψ P X]
    rw [mul_comm]
  unfold quotientAverage
  rw [show (∑ B : (V ⧸ P) →ₗ[K] W, f (A + B.comp P.mkQ)) =
      ∑ B : (V ⧸ P) →ₗ[K] W,
        ∑ X : W →ₗ[K] V,
          semanticCoeff ψ hψ f X * traceChar ψ X (A + B.comp P.mkQ) by
    apply Finset.sum_congr rfl
    intro B hB
    rw [hf]]
  rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro X hX
  rw [show (∑ B : (V ⧸ P) →ₗ[K] W,
      semanticCoeff ψ hψ f X * traceChar ψ X (A + B.comp P.mkQ)) =
      semanticCoeff ψ hψ f X * traceChar ψ X A *
        (∑ B : (V ⧸ P) →ₗ[K] W, traceChar ψ X (B.comp P.mkQ)) by
    simp_rw [hchar]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]]
  rw [mul_div_assoc, quotient_traceChar_sum ψ hψ P X]
  simp only [mul_ite, mul_one, mul_zero]

end Grassmann.EKL
