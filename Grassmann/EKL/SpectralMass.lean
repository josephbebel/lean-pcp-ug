import Grassmann.EKL.Semantic.Parseval
import Grassmann.EKL.CompositionBounds

/-!
# Fourier mass retained by hybrid derivatives

Averaged over the shift `T`, the squared norm of the hybrid derivative `D_{V₁,W₁,T} f` equals the
Fourier mass of `f` on the frequencies `X` with `V₁ ≤ range X` and `X⁻¹(V₁) ≤ W₁`
(`hybridDerivative_l2NormSq_average_eq_retained_mass`).  Summing over all `(V₁, W₁)`, for `f` of
degree at most `d`, gives `∑_{V₁, W₁} 𝔼_T ‖D_{V₁,W₁,T} f‖₂² ≤ q^{3d²} ‖f‖₂²`
(`retained_mass_aggregate_bound`), since each frequency of rank at most `d` is retained by at most
`q^{3d²}` pairs.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical BigOperators

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance spectralFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance spectralFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance spectralFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance spectralFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance spectralFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance spectralFiniteRestricted (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance spectralFintypeRestricted (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _
local instance spectralFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance spectralFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _

/-- The hybrid Laplacian `L_{V₁,W₁} f` keeps the Fourier coefficient `f̂(X)` when `X` is retained
by `(V₁, W₁)` and has coefficient `0` at `X` otherwise. -/
lemma semanticCoeff_hybridLaplacian
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (V₁ : Submodule K V)
    (W₁ : Submodule K W) (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (hybridLaplacian ψ hψ V₁ W₁ f) X =
      if derivativeRetained X V₁ W₁ then semanticCoeff ψ hψ f X else 0 := by
  change semanticCoeff ψ hψ
      (fun A => ∑ Y ∈ Finset.univ.filter
        (fun Y : W →ₗ[K] V => derivativeRetained Y V₁ W₁),
        semanticCoeff ψ hψ f Y * traceChar ψ Y A) X = _
  exact semanticCoeff_filter ψ hψ f
    (fun X : W →ₗ[K] V => derivativeRetained X V₁ W₁) X

/-- `𝔼_T ‖D_{V₁,W₁,T} f‖₂² = ∑_{X retained by (V₁, W₁)} |f̂(X)|²`. -/
theorem hybridDerivative_l2NormSq_average_eq_retained_mass
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (f : (V →ₗ[K] W) → ℂ) :
    (∑ T : V →ₗ[K] W,
      l2NormSq (hybridDerivative ψ hψ V₁ W₁ T f)) /
        (Fintype.card (V →ₗ[K] W) : ℝ) =
      ∑ X : W →ₗ[K] V,
        if derivativeRetained X V₁ W₁ then
          ‖semanticCoeff ψ hψ f X‖ ^ 2 else 0 := by
  rw [hybridDerivative_l2NormSq_average ψ hψ V₁ W₁ f,
    semantic_parseval ψ hψ (hybridLaplacian ψ hψ V₁ W₁ f)]
  apply Finset.sum_congr rfl
  intro X hX
  rw [semanticCoeff_hybridLaplacian]
  by_cases h : derivativeRetained X V₁ W₁ <;> simp [h]

/-- For `f` of degree at most `d`,
`∑_{P ≤ V, Q ≤ W} 𝔼_T ‖D_{P,Q,T} f‖₂² ≤ q^{3d²} ‖f‖₂²`. -/
theorem retained_mass_aggregate_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ X : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range X) →
        semanticCoeff ψ hψ f X = 0) :
    ∑ P : Submodule K V, ∑ Q : Submodule K W,
      (∑ T : V →ₗ[K] W,
        l2NormSq (hybridDerivative ψ hψ P Q T f)) /
          (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      (Nat.card K : ℝ) ^ (3 * d ^ 2) * l2NormSq f := by
  classical
  have hsumQ (p : Submodule K W → Prop) [DecidablePred p] (c : ℝ) :
      (∑ x : Submodule K W, if p x then c else 0) =
        (Fintype.card {x : Submodule K W // p x} : ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    exact (Fintype.card_of_subtype (Finset.univ.filter p)
      (by intro x; simp)).symm
  have hsumP (p : Submodule K V → Prop) [DecidablePred p] (c : ℝ) :
      (∑ x : Submodule K V, if p x then c else 0) =
        (Fintype.card {x : Submodule K V // p x} : ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    exact (Fintype.card_of_subtype (Finset.univ.filter p)
      (by intro x; simp)).symm
  have hPcard (X : W →ₗ[K] V) :
      (Finset.univ.filter (fun P : Submodule K V =>
        P ≤ LinearMap.range X)).card ≤
        Nat.card K ^ (Module.finrank K (LinearMap.range X)) ^ 2 := by
    let e : Submodule K (LinearMap.range X) ≃o
        (Set.Iic (LinearMap.range X) : Type _) :=
      Submodule.mapIic (LinearMap.range X)
    have hc : Nat.card {P : Submodule K V // P ≤ LinearMap.range X} ≤
        Nat.card K ^ (Module.finrank K (LinearMap.range X)) ^ 2 := by
      calc
        Nat.card {P : Submodule K V // P ≤ LinearMap.range X} =
            Nat.card (Submodule K (LinearMap.range X)) :=
          (Nat.card_congr e.toEquiv).symm
        _ ≤ _ := submodule_card_le_endomorphism (K := K) _
    calc
      (Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X)).card =
          Nat.card {P : Submodule K V // P ≤ LinearMap.range X} := by
            symm
            exact Nat.subtype_card _ (by intro P; simp)
      _ ≤ _ := hc
  have hQcard (X : W →ₗ[K] V) :
      (Finset.univ.filter (fun Q : Submodule K W =>
        LinearMap.ker X ≤ Q)).card ≤
        Nat.card K ^ (Module.finrank K (W ⧸ LinearMap.ker X)) ^ 2 := by
    let e : Submodule K (W ⧸ LinearMap.ker X) ≃o
        (Set.Ici (LinearMap.ker X) : Type _) :=
      Submodule.comapMkQRelIso (LinearMap.ker X)
    have hc : Nat.card {Q : Submodule K W // LinearMap.ker X ≤ Q} ≤
        Nat.card K ^ (Module.finrank K (W ⧸ LinearMap.ker X)) ^ 2 := by
      calc
        Nat.card {Q : Submodule K W // LinearMap.ker X ≤ Q} =
            Nat.card (Submodule K (W ⧸ LinearMap.ker X)) :=
          (Nat.card_congr e.toEquiv).symm
        _ ≤ _ := submodule_card_le_endomorphism (K := K) _
    calc
      (Finset.univ.filter (fun Q : Submodule K W =>
          LinearMap.ker X ≤ Q)).card =
          Nat.card {Q : Submodule K W // LinearMap.ker X ≤ Q} := by
            symm
            exact Nat.subtype_card _ (by intro Q; simp)
      _ ≤ _ := hc
  have hpair (X : W →ₗ[K] V) :
      (∑ P : Submodule K V, ∑ Q : Submodule K W,
        if derivativeRetained X P Q then
          ‖semanticCoeff ψ hψ f X‖ ^ 2 else 0) ≤
      (Nat.card K : ℝ) ^
          (2 * (Module.finrank K (LinearMap.range X)) ^ 2) *
        ‖semanticCoeff ψ hψ f X‖ ^ 2 := by
    let c : ℝ := ‖semanticCoeff ψ hψ f X‖ ^ 2
    have hc : 0 ≤ c := by positivity
    have hker (P : Submodule K V) (Q : Submodule K W)
        (hret : derivativeRetained X P Q) : LinearMap.ker X ≤ Q := by
      intro w hw
      apply hret.2
      change X w ∈ P
      exact (LinearMap.mem_ker.mp hw) ▸ P.zero_mem
    have hinner (P : Submodule K V) :
        (∑ Q : Submodule K W,
          if derivativeRetained X P Q then c else 0) ≤
          (Fintype.card {Q : Submodule K W // LinearMap.ker X ≤ Q} : ℝ) * c := by
      calc
        (∑ Q : Submodule K W,
            if derivativeRetained X P Q then c else 0) ≤
            ∑ Q : Submodule K W, if LinearMap.ker X ≤ Q then c else 0 := by
          apply Finset.sum_le_sum
          intro Q hQ
          by_cases hret : derivativeRetained X P Q
          · have hker' := hker P Q hret
            simp [hret, hker']
          · rw [if_neg hret]
            split_ifs <;> positivity
        _ = _ := hsumQ
          (fun Q : Submodule K W => LinearMap.ker X ≤ Q) c
    calc
      (∑ P : Submodule K V, ∑ Q : Submodule K W,
          if derivativeRetained X P Q then c else 0) ≤
        ∑ P : Submodule K V, if P ≤ LinearMap.range X then
          (Fintype.card {Q : Submodule K W // LinearMap.ker X ≤ Q} : ℝ) * c
          else 0 := by
            apply Finset.sum_le_sum
            intro P hP
            by_cases hP' : P ≤ LinearMap.range X
            · rw [if_pos hP']
              exact hinner P
            · have hz : ∀ Q, ¬ derivativeRetained X P Q := by
                intro Q hret
                exact hP' hret.1
              simp_rw [show (∀ Q, ¬ derivativeRetained X P Q) from hz]
              simp [hP']
      _ = (Fintype.card {P : Submodule K V // P ≤ LinearMap.range X} : ℝ) *
          ((Fintype.card {Q : Submodule K W // LinearMap.ker X ≤ Q} : ℝ) * c) := by
            exact hsumP
              (fun P : Submodule K V => P ≤ LinearMap.range X)
              ((Fintype.card {Q : Submodule K W // LinearMap.ker X ≤ Q} : ℝ) * c)
      _ ≤ (Nat.card K : ℝ) ^
          (2 * (Module.finrank K (LinearMap.range X)) ^ 2) * c := by
        have hp := hPcard X
        have hq := hQcard X
        have hpNat : Nat.card {P : Submodule K V // P ≤ LinearMap.range X} ≤
            Nat.card K ^ (Module.finrank K (LinearMap.range X)) ^ 2 := by
          calc
            Nat.card {P : Submodule K V // P ≤ LinearMap.range X} =
                (Finset.univ.filter (fun P : Submodule K V =>
                  P ≤ LinearMap.range X)).card :=
              Nat.subtype_card _ (by intro P; simp)
            _ ≤ _ := hp
        have hqNat : Nat.card {Q : Submodule K W // LinearMap.ker X ≤ Q} ≤
            Nat.card K ^ (Module.finrank K (W ⧸ LinearMap.ker X)) ^ 2 := by
          calc
            Nat.card {Q : Submodule K W // LinearMap.ker X ≤ Q} =
                (Finset.univ.filter (fun Q : Submodule K W =>
                  LinearMap.ker X ≤ Q)).card :=
              Nat.subtype_card _ (by intro Q; simp)
            _ ≤ _ := hq
        have hp' : (Fintype.card {P : Submodule K V // P ≤ LinearMap.range X} : ℝ) ≤
            (Nat.card K : ℝ) ^ (Module.finrank K (LinearMap.range X)) ^ 2 := by
          rw [← Nat.card_eq_fintype_card]
          exact_mod_cast hpNat
        have hq' : (Fintype.card {Q : Submodule K W // LinearMap.ker X ≤ Q} : ℝ) ≤
            (Nat.card K : ℝ) ^ (Module.finrank K (W ⧸ LinearMap.ker X)) ^ 2 := by
          rw [← Nat.card_eq_fintype_card]
          exact_mod_cast hqNat
        have hqrank : Module.finrank K (W ⧸ LinearMap.ker X) =
            Module.finrank K (LinearMap.range X) := by
          exact (LinearMap.quotKerEquivRange X).finrank_eq
        rw [hqrank] at hq'
        calc
          (Fintype.card {P : Submodule K V // P ≤ LinearMap.range X} : ℝ) *
              ((Fintype.card {Q : Submodule K W // LinearMap.ker X ≤ Q} : ℝ) * c) ≤
            ((Nat.card K : ℝ) ^ (Module.finrank K (LinearMap.range X)) ^ 2) *
              ((Fintype.card {Q : Submodule K W // LinearMap.ker X ≤ Q} : ℝ) * c) :=
            mul_le_mul_of_nonneg_right hp' (by positivity)
          _ ≤ ((Nat.card K : ℝ) ^ (Module.finrank K (LinearMap.range X)) ^ 2) *
              ((Nat.card K : ℝ) ^ (Module.finrank K (LinearMap.range X)) ^ 2 * c) := by
            gcongr
          _ = (Nat.card K : ℝ) ^
              (2 * (Module.finrank K (LinearMap.range X)) ^ 2) * c := by
            rw [← mul_assoc, ← pow_add]
            ring
  simp_rw [hybridDerivative_l2NormSq_average_eq_retained_mass]
  have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
  have hX (X : W →ₗ[K] V) :
      (∑ P : Submodule K V, ∑ Q : Submodule K W,
        if derivativeRetained X P Q then
          ‖semanticCoeff ψ hψ f X‖ ^ 2 else 0) ≤
        (Nat.card K : ℝ) ^ (3 * d ^ 2) *
          ‖semanticCoeff ψ hψ f X‖ ^ 2 := by
    by_cases hrd : d < Module.finrank K (LinearMap.range X)
    · have hz := hdeg X hrd
      simp [hz]
    · have hrle : Module.finrank K (LinearMap.range X) ≤ d :=
        Nat.le_of_not_gt hrd
      have hexp : 2 * (Module.finrank K (LinearMap.range X)) ^ 2 ≤
          3 * d ^ 2 := by
        nlinarith [Nat.mul_self_le_mul_self hrle]
      calc
        _ ≤ (Nat.card K : ℝ) ^
            (2 * (Module.finrank K (LinearMap.range X)) ^ 2) *
              ‖semanticCoeff ψ hψ f X‖ ^ 2 := by
          simpa using hpair X
        _ ≤ (Nat.card K : ℝ) ^ (3 * d ^ 2) *
              ‖semanticCoeff ψ hψ f X‖ ^ 2 := by
          gcongr
  calc
    (∑ P : Submodule K V, ∑ Q : Submodule K W,
        ∑ X : W →ₗ[K] V,
          if derivativeRetained X P Q then
            ‖semanticCoeff ψ hψ f X‖ ^ 2 else 0) =
      ∑ X : W →ₗ[K] V, ∑ P : Submodule K V, ∑ Q : Submodule K W,
          if derivativeRetained X P Q then
            ‖semanticCoeff ψ hψ f X‖ ^ 2 else 0 := by
      calc
        _ = ∑ P : Submodule K V, ∑ X : W →ₗ[K] V,
            ∑ Q : Submodule K W,
              if derivativeRetained X P Q then
                ‖semanticCoeff ψ hψ f X‖ ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro P hP
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ ≤ ∑ X : W →ₗ[K] V,
        (Nat.card K : ℝ) ^ (3 * d ^ 2) *
          ‖semanticCoeff ψ hψ f X‖ ^ 2 := by
      exact Finset.sum_le_sum (fun X _ => hX X)
    _ = (Nat.card K : ℝ) ^ (3 * d ^ 2) * l2NormSq f := by
      rw [← Finset.mul_sum, ← semantic_parseval ψ hψ f]

end Grassmann.EKL
