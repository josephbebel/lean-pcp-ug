import Grassmann.EKL.LevelOne

/-!
# The level-one inequality in cubic form

This file sharpens the degree-one estimates of `Grassmann.EKL.LevelOne` and proves, for Boolean
`(1, ε)`-restriction global `f`, `(‖f^{=1}‖₂²)³ ≤ q³⁵ ε (‖f‖₂²)³` (`levelOne_cubic_inequality`).

The ingredients:
* for `dim P + codim Q = 1`, the hybrid derivative `D_{P,Q,T} f^{=1}` is the constant
  `f̂_{(P,Q)→T}(0) - f̂(0)`, a difference of two averages
  (`hybridDerivative_level_one_eq_order_one`), so globalness bounds its squared norm by `4ε`
  (`hybridDerivative_level_one_norm_le`);
* a rank-one frequency `X` is retained by at most three pairs `(P, Q)`, namely `(⊥, ⊤)`,
  `(range X, ⊤)` and `(⊥, ker X)` (`derivativeRetained_rank_one_cases`), which bounds the total
  derivative mass (`retained_mass_aggregate_degree_one_le`, `levelOne_semantic_derivative_sum_le`);
* for `f` of degree at most one and `X ≠ 0`, the `X`-derivative at shift `0` is the constant
  `f̂(X)` (`xDerivative_degree_one_eq_coeff_of_ne_zero`), so `∑_{X ≠ 0} (‖D_{X,0} f‖₂²)²` is at
  most `(‖f‖₂²)²` with no rank weight
  (`xDerivative_degree_one_positive_sum_le`).

Together these give the degree-one conditional hypercontractive inequality with constant `q²⁴`
(`after_restricting_degree_one_unweighted_le`) and `‖(f^{=1})²‖₂² ≤ q³⁵ ε ‖f^{=1}‖₂²`
(`levelOne_semantic_fourth_moment_sharp_le`); Hölder's inequality for Boolean `f` keeps the
factor `‖f^{=1}‖₂²` and yields the cubic form.
-/

noncomputable section
namespace Grassmann.EKL
open scoped Classical BigOperators
variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

omit [Fintype K] [Finite V] [Finite W] in
/-- For `(P, Q)` of order `dim P + codim Q = 1`, the restricted frequency of `X` is zero exactly
when `X = 0`, or `X` has rank one and is retained by `(P, Q)`. -/
theorem restrictionFrequency_zero_order_one (P : Submodule K V) (Q : Submodule K W)
    (hs : Module.finrank K P+(Module.finrank K W-Module.finrank K Q)=1)
    (X : W →ₗ[K] V) :
    restrictionFrequency X P Q=0 ↔
      X=0 ∨ (Module.finrank K (LinearMap.range X)=1 ∧ derivativeRetained X P Q) := by
  constructor
  · intro hz
    by_cases hx : X=0
    · exact Or.inl hx
    right
    have hrpos : 0 < Module.finrank K (LinearMap.range X) := by
      apply Nat.pos_of_ne_zero
      intro h
      exact hx (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
    have hres : ∀ w ∈ Q, X w ∈ P := by
      intro w hw
      have h := congrArg (fun L : Q →ₗ[K] (V ⧸ P) => L ⟨w,hw⟩) hz
      simpa [restrictionFrequency] using h
    by_cases hp : P=⊥
    · have hpdim : Module.finrank K P=0 := by rw [hp]; simp
      have hc : Module.finrank K W-Module.finrank K Q=1 := by omega
      have hqker : Q ≤ LinearMap.ker X := by
        intro w hw
        have h := hres w hw
        simpa [hp] using h
      have hqd := Submodule.finrank_mono hqker
      have hdim := LinearMap.finrank_range_add_finrank_ker X
      have hrank : Module.finrank K (LinearMap.range X)=1 := by omega
      have heq : Q=LinearMap.ker X := by
        apply Submodule.eq_of_le_of_finrank_eq hqker
        omega
      refine ⟨hrank, ?_⟩
      rw [hp]
      exact ⟨bot_le, by simp [heq]⟩
    · have hpdim : Module.finrank K P=1 := by
        have hp0 : Module.finrank K P≠0 := fun h => hp (Submodule.finrank_eq_zero.mp h)
        omega
      have hq : Q=⊤ := Submodule.eq_top_of_finrank_eq (by
        have hle := Submodule.finrank_le Q
        omega)
      have hrange : LinearMap.range X ≤ P := by
        rintro v ⟨w,rfl⟩
        exact hres w (by simp [hq])
      have hrd := Submodule.finrank_mono hrange
      have hrank : Module.finrank K (LinearMap.range X)=1 := by omega
      have heq : LinearMap.range X=P :=
        Submodule.eq_of_le_of_finrank_eq hrange (by omega)
      exact ⟨hrank, by rw [derivativeRetained, heq, hq]; exact ⟨le_rfl, le_top⟩⟩
  · rintro (rfl | ⟨hX,hret⟩)
    · simp [restrictionFrequency]
    · have hr := linearAlgebraic_rank X P Q hret.1 hret.2
      change Module.finrank K (LinearMap.range (restrictionFrequency X P Q))+
        Module.finrank K P+(Module.finrank K W-Module.finrank K Q)=
          Module.finrank K (LinearMap.range X) at hr
      have hd : Module.finrank K (LinearMap.range (restrictionFrequency X P Q))=0 := by omega
      exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hd)

local instance sharpOneFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance sharpOneFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance sharpOneFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance sharpOneFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance sharpOneFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance sharpOneFiniteSubmodule (Q : Submodule K W) : Finite Q :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance sharpOneFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance sharpOneFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance sharpOneFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance sharpOneFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance sharpOneFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance sharpOneFintypeMap (P : Submodule K V) (Q : Submodule K W) :
  Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance sharpOneFiniteNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Finite (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
local instance sharpOneFintypeNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Fintype (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Fintype.ofFinite _
local instance sharpOneFiniteQuotGeneric {E : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    (P : Submodule K E) : Finite (E ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

local instance sharpOneFiniteMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
    Finite ((E ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (E ⧸ P) →ₗ[K] Q => (f : (E ⧸ P) → Q))
    DFunLike.coe_injective

local instance sharpOneFintypeMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
  Fintype ((E ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- For `(P, Q)` of order one, the hybrid derivative of `f^{=1}` at `T` is the constant
`f̂_{(P,Q)→T}(0) - f̂(0)`: the mean of `f` on the restriction minus its global mean. -/
theorem hybridDerivative_level_one_eq_order_one
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (hs : Module.finrank K P+(Module.finrank K W-Module.finrank K Q)=1) :
    hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f) =
      fun _ => semanticCoeff ψ hψ (restrictFunction P Q T f) 0 -
        semanticCoeff ψ hψ f 0 := by
  classical
  have hnot0 : ¬ derivativeRetained (0 : W →ₗ[K] V) P Q := by
    intro h
    have hP : P=⊥ := by
      apply le_antisymm _ bot_le
      rintro v hv
      obtain ⟨w,hw⟩ := h.1 hv
      simpa using hw.symm
    have hQ : Q=⊤ := by
      apply top_unique
      intro w hw
      apply h.2
      change (0 : V) ∈ P
      exact P.zero_mem
    subst P
    subst Q
    simp at hs
  have hc := restriction_fourier_coeff ψ hψ f P Q T 0
  change semanticCoeff ψ hψ (restrictFunction P Q T f) 0 = _ at hc
  funext A
  rw [eq_sub_iff_add_eq, hc]
  simp only [hybridDerivative, semanticCoeff_semanticLevel, Finset.sum_filter]
  have hterm (X : W →ₗ[K] V) :
      (if restrictionFrequency X P Q=0 then semanticCoeff ψ hψ f X*traceChar ψ X T else 0) =
      (if derivativeRetained X P Q then
        (if Module.finrank K (LinearMap.range X)=1 then semanticCoeff ψ hψ f X else 0)*
          traceChar ψ X T*traceChar ψ (restrictionFrequency X P Q) A else 0)+
        (if X=0 then semanticCoeff ψ hψ f 0 else 0) := by
    by_cases hx : X=0
    · subst X
      simp [restrictionFrequency, hnot0, traceChar]
    · by_cases hr : Module.finrank K (LinearMap.range X)=1
      · by_cases hret : derivativeRetained X P Q
        · have hz := (restrictionFrequency_zero_order_one P Q hs X).2 (Or.inr ⟨hr,hret⟩)
          simp [hx,hr,hret,hz,traceChar]
        · have hz : restrictionFrequency X P Q≠0 := by
            intro h
            rcases (restrictionFrequency_zero_order_one P Q hs X).1 h with h0 | ⟨_,hh⟩
            · exact hx h0
            · exact hret hh
          simp [hx,hret,hz]
      · have hz : restrictionFrequency X P Q≠0 := by
          intro h
          rcases (restrictionFrequency_zero_order_one P Q hs X).1 h with h0 | ⟨hh,_⟩
          · exact hx h0
          · exact hr hh
        simp [hx,hr,hz]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

/-- Each Fourier coefficient satisfies `|f̂(X)|² ≤ ‖f‖₂²`. -/
theorem semanticCoeff_norm_sq_le_l2NormSq
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    ‖semanticCoeff ψ hψ f X‖^2 ≤ l2NormSq f := by
  rw [semantic_parseval ψ hψ f]
  exact Finset.single_le_sum (fun Y _ => sq_nonneg ‖semanticCoeff ψ hψ f Y‖) (Finset.mem_univ X)

/-- For `(1, ε)`-restriction global `f` and `(P, Q)` of order one,
`‖D_{P,Q,T} f^{=1}‖₂² ≤ 4ε`. -/
theorem hybridDerivative_level_one_norm_le
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ) (ε : ℝ)
    (hg : IsRestrictionGlobalSem 1 ε f)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (hs : Module.finrank K P+(Module.finrank K W-Module.finrank K Q)=1) :
    l2NormSq (hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f)) ≤ 4*ε := by
  classical
  let a := semanticCoeff ψ hψ (restrictFunction P Q T f) 0
  let b := semanticCoeff ψ hψ f 0
  have ha : ‖a‖^2 ≤ ε :=
    (semanticCoeff_norm_sq_le_l2NormSq ψ hψ (restrictFunction P Q T f) 0).trans
      (hg P Q T (by omega))
  have hfb : l2NormSq f ≤ ε := by
    have h := hg ⊥ ⊤ 0 (by simp)
    simpa only [restrictFunction_bot_top_l2NormSq_eq] using h
  have hb : ‖b‖^2 ≤ ε := (semanticCoeff_norm_sq_le_l2NormSq ψ hψ f 0).trans hfb
  rw [hybridDerivative_level_one_eq_order_one ψ hψ f P Q T hs]
  have hcard : (Fintype.card ((V ⧸ P) →ₗ[K] Q) : ℝ)≠0 := by positivity
  change l2NormSq (fun _ : (V ⧸ P) →ₗ[K] Q => a-b) ≤ 4*ε
  simp only [l2NormSq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [mul_div_cancel_left₀ _ hcard]
  have ht := pow_le_pow_left₀ (norm_nonneg (a-b)) (norm_sub_le a b) 2
  nlinarith only [ht, ha, hb, sq_nonneg (‖a‖-‖b‖)]

omit [Fintype K] [Finite V] [Finite W] in
/-- The pairs `(P, Q)` that retain a rank-one frequency `X` are `(⊥, ⊤)`, `(range X, ⊤)` and
`(⊥, ker X)`. -/
theorem derivativeRetained_rank_one_cases (X : W →ₗ[K] V)
    (hX : Module.finrank K (LinearMap.range X)=1)
    (P : Submodule K V) (Q : Submodule K W) (h : derivativeRetained X P Q) :
    (P=⊥ ∧ Q=⊤) ∨ (P=LinearMap.range X ∧ Q=⊤) ∨
      (P=⊥ ∧ Q=LinearMap.ker X) := by
  by_cases hP : P=⊥
  · have hk : LinearMap.ker X ≤ Q := by
      intro w hw
      apply h.2
      change X w ∈ P
      rw [LinearMap.mem_ker.mp hw]
      exact P.zero_mem
    by_cases hQ : Q=⊤
    · exact Or.inl ⟨hP,hQ⟩
    right
    right
    refine ⟨hP, ?_⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq hk
    have hd := LinearMap.finrank_range_add_finrank_ker X
    have hkdim := Submodule.finrank_mono hk
    have hqdim := Submodule.finrank_le Q
    have hne : Module.finrank K Q≠Module.finrank K W :=
      fun he => hQ (Submodule.eq_top_of_finrank_eq he)
    omega
  · have hpdim := Submodule.finrank_mono h.1
    have hpos : Module.finrank K P≠0 := fun he => hP (Submodule.finrank_eq_zero.mp he)
    have hPr : P=LinearMap.range X :=
      Submodule.eq_of_le_of_finrank_eq h.1 (by omega)
    right
    left
    refine ⟨hPr, ?_⟩
    apply top_unique
    intro w hw
    apply h.2
    change X w ∈ P
    rw [hPr]
    exact ⟨w,rfl⟩

/-- `∑_{P, Q} 𝔼_T ‖D_{P,Q,T} f^{=1}‖₂² ≤ 3 ‖f^{=1}‖₂²`. -/
theorem retained_mass_aggregate_degree_one_le
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ) :
    ∑ P : Submodule K V, ∑ Q : Submodule K W,
      (∑ T : V →ₗ[K] W,
        l2NormSq (hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f))) /
          (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      3*l2NormSq (semanticLevel ψ hψ 1 f) := by
  classical
  let g := semanticLevel ψ hψ 1 f
  let c (X : W →ₗ[K] V) : ℝ := ‖semanticCoeff ψ hψ g X‖^2
  have hc (X : W →ₗ[K] V) : 0 ≤ c X := sq_nonneg _
  have hpair (X : W →ₗ[K] V) :
      (∑ P : Submodule K V, ∑ Q : Submodule K W,
        if derivativeRetained X P Q then c X else 0) ≤ 3*c X := by
    by_cases hr : Module.finrank K (LinearMap.range X)=1
    · have hterm (P : Submodule K V) (Q : Submodule K W) :
          (if derivativeRetained X P Q then c X else 0) ≤
            (if P=⊥ ∧ Q=⊤ then c X else 0)+
            (if P=LinearMap.range X ∧ Q=⊤ then c X else 0)+
            (if P=⊥ ∧ Q=LinearMap.ker X then c X else 0) := by
        by_cases hret : derivativeRetained X P Q
        · rw [ite_eq_left hret]
          rcases derivativeRetained_rank_one_cases X hr P Q hret with h | h | h
          · simp only [ite_eq_left h]
            split_ifs <;> nlinarith only [hc X]
          · simp only [ite_eq_left h]
            split_ifs <;> nlinarith only [hc X]
          · simp only [ite_eq_left h]
            split_ifs <;> nlinarith only [hc X]
        · rw [ite_eq_right hret]
          positivity
      calc
        _ ≤ ∑ P : Submodule K V, ∑ Q : Submodule K W,
            ((if P=⊥ ∧ Q=⊤ then c X else 0)+
            (if P=LinearMap.range X ∧ Q=⊤ then c X else 0)+
            (if P=⊥ ∧ Q=LinearMap.ker X then c X else 0)) :=
          Finset.sum_le_sum (fun P _ => Finset.sum_le_sum (fun Q _ => hterm P Q))
        _ = _ := by simp [Finset.sum_add_distrib, ite_and]; ring
    · have hz : c X=0 := by
        simp [c,g,semanticCoeff_semanticLevel,hr]
      simp [hz]
  simp_rw [hybridDerivative_l2NormSq_average_eq_retained_mass]
  change (∑ P : Submodule K V, ∑ Q : Submodule K W,
    ∑ X : W →ₗ[K] V, if derivativeRetained X P Q then c X else 0) ≤ 3*l2NormSq g
  calc
    _ = ∑ P : Submodule K V, ∑ X : W →ₗ[K] V, ∑ Q : Submodule K W,
        if derivativeRetained X P Q then c X else 0 := by
      apply Finset.sum_congr rfl
      intro P hP
      exact Finset.sum_comm
    _ = ∑ X : W →ₗ[K] V, ∑ P : Submodule K V, ∑ Q : Submodule K W,
        if derivativeRetained X P Q then c X else 0 := Finset.sum_comm
    _ ≤ ∑ X : W →ₗ[K] V, 3*c X := Finset.sum_le_sum (fun X _ => hpair X)
    _ = 3*l2NormSq g := by rw [← Finset.mul_sum, semantic_parseval]

/-- For `(1, ε)`-restriction global `f`,
`∑_{P, Q} 𝔼_T (‖D_{P,Q,T} f^{=1}‖₂²)² ≤ 12 ε ‖f^{=1}‖₂²`. -/
theorem levelOne_semantic_derivative_sum_le
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ)
    (ε : ℝ) (hglobal : IsRestrictionGlobalSem 1 ε f) :
    ∑ P : Submodule K V, ∑ Q : Submodule K W,
      (∑ T : V →ₗ[K] W,
        (l2NormSq (hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ 1 f)))^2) /
          (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      12*ε*l2NormSq (semanticLevel ψ hψ 1 f) := by
  classical
  let g := semanticLevel ψ hψ 1 f
  have hε : 0 ≤ ε := by
    have h := hglobal ⊥ ⊤ 0 (by simp)
    exact (by unfold l2NormSq; positivity : 0 ≤ l2NormSq (restrictFunction ⊥ ⊤ 0 f)).trans h
  have hb (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W) :
      (l2NormSq (hybridDerivative ψ hψ P Q T g))^2 ≤
        (4*ε)*l2NormSq (hybridDerivative ψ hψ P Q T g) := by
    by_cases hs : Module.finrank K P+(Module.finrank K W-Module.finrank K Q) ≤ 1
    · have hbound : l2NormSq (hybridDerivative ψ hψ P Q T g) ≤ 4*ε := by
        by_cases hzero : Module.finrank K P+(Module.finrank K W-Module.finrank K Q)=0
        · have hPdim : Module.finrank K P=0 := by omega
          have hP : P=⊥ := Submodule.finrank_eq_zero.mp hPdim
          have hQ : Q=⊤ := Submodule.eq_top_of_finrank_eq (by
            have hle := Submodule.finrank_le Q
            omega)
          have hh := influences_measure_globalness_order_zero ψ hψ 1 f hglobal T
          rw [hP,hQ]
          exact hh.trans (by linarith)
        · exact hybridDerivative_level_one_norm_le ψ hψ f ε hglobal P Q T (by omega)
      have hn : 0 ≤ l2NormSq (hybridDerivative ψ hψ P Q T g) := by
        unfold l2NormSq
        positivity
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hbound hn
    · have hz := hybridDerivative_low_degree ψ hψ f P Q T 1 (by omega)
      simp [g,hz,l2NormSq]
  calc
    _ ≤ ∑ P : Submodule K V, ∑ Q : Submodule K W,
        (∑ T : V →ₗ[K] W, (4*ε)*l2NormSq (hybridDerivative ψ hψ P Q T g)) /
          (Fintype.card (V →ₗ[K] W) : ℝ) := by
      apply Finset.sum_le_sum
      intro P hP
      apply Finset.sum_le_sum
      intro Q hQ
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun T _ => hb P Q T)) (by positivity)
    _ = (4*ε)*(∑ P : Submodule K V, ∑ Q : Submodule K W,
        (∑ T : V →ₗ[K] W, l2NormSq (hybridDerivative ψ hψ P Q T g)) /
          (Fintype.card (V →ₗ[K] W) : ℝ)) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ (4*ε)*(3*l2NormSq g) :=
      mul_le_mul_of_nonneg_left (retained_mass_aggregate_degree_one_le ψ hψ f) (by positivity)
    _ = _ := by ring

/-- For `f` of degree at most one and `X ≠ 0`, the `X`-derivative of `f` at shift `0` is the
constant `f̂(X)`. -/
theorem xDerivative_degree_one_eq_coeff_of_ne_zero
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ)
    (hdeg : ∀ Y : W →ₗ[K] V, 1 < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ f Y=0) (X : W →ₗ[K] V) (hX : X≠0) :
    xDerivative ψ hψ X 0 f=fun _ => semanticCoeff ψ hψ f X := by
  classical
  have hrpos : 0 < Module.finrank K (LinearMap.range X) := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hX (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have hself : MapLE X X := ⟨le_rfl, fun _ _ => rfl⟩
  have hres : restrictionFrequency X (LinearMap.range X) (LinearMap.ker X)=0 := by
    ext w
    simp [restrictionFrequency, LinearMap.mem_ker.mp w.2]
  funext A
  unfold xDerivative
  rw [Finset.sum_eq_single X]
  · simp [hself,hres,traceChar]
  · intro Y hY hYX
    have hmap : MapLE X Y := (Finset.mem_filter.mp hY).2
    have hr := (mapLE_iff_rank_add X Y).1 hmap
    have hbig : 1 < Module.finrank K (LinearMap.range Y) := by
      by_contra hh
      have hz : Module.finrank K (LinearMap.range (Y-X))=0 := by omega
      have he := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
      exact hYX (sub_eq_zero.mp he)
    rw [hdeg Y hbig]
    simp
  · simp [hself]

/-- For `f` of degree at most one, the `0`-derivative at shift `0` has squared norm at most
`‖f‖₂²`. -/
theorem xDerivative_zero_l2NormSq_le_degree_one
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ)
    (hdeg : ∀ Y : W →ₗ[K] V, 1 < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ f Y=0) :
    l2NormSq (xDerivative ψ hψ (0 : W →ₗ[K] V) 0 f) ≤ l2NormSq f := by
  have h := xDerivative_l2NormSq_le ψ hψ (0 : W →ₗ[K] V) 0 f 1 hdeg
  have hmap (Y : W →ₗ[K] V) : MapLE (0 : W →ₗ[K] V) Y := by
    refine ⟨?_, ?_⟩
    · simp
    · intro w hw
      obtain ⟨v,hv⟩ := hw
      simpa using hv
  have hr : Module.finrank K (LinearMap.range (0 : W →ₗ[K] V))=0 := by
    rw [LinearMap.range_zero]
    exact finrank_bot K V
  simpa [hmap, hr, semantic_parseval ψ hψ f] using h

/-- For `f` of degree at most one, `∑_{X ≠ 0} (‖D_{X,0} f‖₂²)² ≤ (‖f‖₂²)²`. -/
theorem xDerivative_degree_one_positive_sum_le
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ)
    (hdeg : ∀ Y : W →ₗ[K] V, 1 < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ f Y=0) :
    (∑ X : W →ₗ[K] V, if X=0 then 0 else (l2NormSq (xDerivative ψ hψ X 0 f))^2) ≤
      (l2NormSq f)^2 := by
  classical
  calc
    _ ≤ ∑ X : W →ₗ[K] V, (‖semanticCoeff ψ hψ f X‖^2)^2 := by
      apply Finset.sum_le_sum
      intro X hX
      by_cases hx : X=0
      · simp [hx]
      · rw [ite_eq_right hx, xDerivative_degree_one_eq_coeff_of_ne_zero ψ hψ f hdeg X hx]
        have hcard : (Fintype.card ((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) : ℝ)≠0 := by
          positivity
        simp only [l2NormSq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [mul_div_cancel_left₀ _ hcard]
    _ ≤ (∑ X : W →ₗ[K] V, ‖semanticCoeff ψ hψ f X‖^2)^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun X _ => sq_nonneg _)
    _ = (l2NormSq f)^2 := by rw [semantic_parseval]

/-- The conditional hypercontractive inequality for `f` of degree at most one, with constant
`q²⁴`: `(1/162) ‖f²‖₂² ≤ q⁶ (‖f‖₂²)² + q²⁴ ∑_{P, Q} 𝔼_T (‖D_{P,Q,T} f‖₂²)²`. -/
theorem after_restricting_degree_one_unweighted_le
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ)
    (hdeg : ∀ Y : W →ₗ[K] V, 1 < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ f Y=0) :
    (1/162 : ℝ)*l2NormSq (fun A => f A*f A) ≤
      (Nat.card K : ℝ)^6*(l2NormSq f)^2+
      (Nat.card K : ℝ)^24*
        (∑ P : Submodule K V, ∑ Q : Submodule K W,
          (∑ T : V →ₗ[K] W, (l2NormSq (hybridDerivative ψ hψ P Q T f))^2)/
            (Fintype.card (V →ₗ[K] W) : ℝ)) := by
  classical
  let q : ℝ := Nat.card K
  let N : ℝ := Fintype.card (V →ₗ[K] W)
  let size (P : Submodule K V) (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P)) :=
    Module.finrank K P+(Module.finrank K W-Module.finrank K Q)+
      Module.finrank K (LinearMap.range X)
  let D (P : Submodule K V) (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P))
      (T : V →ₗ[K] W) :=
    xDerivative ψ hψ X 0 (hybridDerivative ψ hψ P Q T f)
  have hpoint (P : Submodule K V) (Q : Submodule K W)
      (X : Q →ₗ[K] (V ⧸ P)) (T : V →ₗ[K] W) :
      (if 0<size P Q X then q^(24*size P Q X)*
        l2NormSq (fun A => D P Q X T A*D P Q X T A) else 0) =
      q^24*(if 0<size P Q X then (l2NormSq (D P Q X T))^2 else 0) := by
    by_cases hs : 0<size P Q X
    · rw [ite_eq_left hs,ite_eq_left hs]
      by_cases hsmall : size P Q X ≤ 1
      · have heq : size P Q X=1 := by omega
        have hzero : ∀ Z, 0<Module.finrank K (LinearMap.range Z) →
            semanticCoeff ψ hψ (D P Q X T) Z=0 := by
          intro Z hZ
          exact xDerivative_hybrid_degree_cutoff ψ hψ P Q X T f 1 hdeg Z (by
            dsimp [size] at heq
            omega)
        rw [l2NormSq_mul_self_of_degree_zero ψ hψ (D P Q X T) hzero,heq]
      · have hz : D P Q X T=0 :=
          xDerivative_hybrid_low_degree ψ hψ P Q X T f 1 hdeg (by
            dsimp [size] at hsmall
            omega)
        simp [hz,l2NormSq]
    · simp [hs]
  have hXsum (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W) :
      (∑ X : Q →ₗ[K] (V ⧸ P), if 0<size P Q X then (l2NormSq (D P Q X T))^2 else 0) ≤
        (l2NormSq (hybridDerivative ψ hψ P Q T f))^2 := by
    have hhdeg : ∀ Y : Q →ₗ[K] (V ⧸ P), 1<Module.finrank K (LinearMap.range Y) →
        semanticCoeff ψ hψ (hybridDerivative ψ hψ P Q T f) Y=0 :=
      fun Y hY => semanticCoeff_hybridDerivative_degree_le ψ hψ f 1 hdeg P Q T Y hY
    by_cases ho : Module.finrank K P+(Module.finrank K W-Module.finrank K Q)=0
    · have he (X : Q →ₗ[K] (V ⧸ P)) :
          (if 0<size P Q X then (l2NormSq (D P Q X T))^2 else 0) =
          (if X=0 then 0 else (l2NormSq (D P Q X T))^2) := by
        by_cases hx : X=0
        · have hz : size P Q X=0 := by
            dsimp [size]
            rw [ho,hx,LinearMap.range_zero,finrank_bot]
          rw [hz,ite_eq_left hx]
          simp
        · have hp : 0<Module.finrank K (LinearMap.range X) := by
            apply Nat.pos_of_ne_zero
            intro h
            exact hx (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
          have hs : 0<size P Q X := by dsimp [size]; omega
          simp [hx,hs]
      simp_rw [he]
      exact xDerivative_degree_one_positive_sum_le ψ hψ (hybridDerivative ψ hψ P Q T f) hhdeg
    · have hzero (X : Q →ₗ[K] (V ⧸ P)) (hx : X≠0) : D P Q X T=0 := by
        have hp : 0<Module.finrank K (LinearMap.range X) := by
          apply Nat.pos_of_ne_zero
          intro h
          exact hx (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
        exact xDerivative_hybrid_low_degree ψ hψ P Q X T f 1 hdeg (by omega)
      rw [Finset.sum_eq_single 0]
      · have hs : 0<size P Q (0 : Q →ₗ[K] (V ⧸ P)) := by dsimp [size]; omega
        rw [ite_eq_left hs]
        exact pow_le_pow_left₀ (by unfold l2NormSq; positivity)
          (xDerivative_zero_l2NormSq_le_degree_one ψ hψ (hybridDerivative ψ hψ P Q T f) hhdeg) 2
      · intro X hX hx
        simp [hzero X hx,l2NormSq]
      · simp
  have hpair (P : Submodule K V) (Q : Submodule K W) :
      (∑ X : Q →ₗ[K] (V ⧸ P),
        if 0<size P Q X then q^(24*size P Q X)*
          ((∑ T : V →ₗ[K] W, l2NormSq (fun A => D P Q X T A*D P Q X T A))/N) else 0) ≤
      q^24*((∑ T : V →ₗ[K] W,
        (l2NormSq (hybridDerivative ψ hψ P Q T f))^2)/N) := by
    calc
      _ = (∑ X : Q →ₗ[K] (V ⧸ P), ∑ T : V →ₗ[K] W,
          if 0<size P Q X then q^(24*size P Q X)*
            l2NormSq (fun A => D P Q X T A*D P Q X T A) else 0)/N := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro X hX
        by_cases hs : 0<size P Q X
        · simp only [ite_eq_left hs]
          rw [← Finset.mul_sum]
          ring
        · simp [hs]
      _ = q^24*((∑ T : V →ₗ[K] W, ∑ X : Q →ₗ[K] (V ⧸ P),
          if 0<size P Q X then (l2NormSq (D P Q X T))^2 else 0)/N) := by
        simp_rw [hpoint]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun T _ => hXsum P Q T)) (by positivity))
        (by positivity)
  have hmain := after_restricting_fourth_moment_bound ψ hψ f 1 hdeg
  simp only [one_pow,mul_one,Submodule.finrank_quotient] at hmain
  refine hmain.trans (add_le_add le_rfl ?_)
  change (∑ P : Submodule K V, ∑ Q : Submodule K W, _) ≤ _
  calc
    _ ≤ ∑ P : Submodule K V, ∑ Q : Submodule K W,
        q^24*((∑ T : V →ₗ[K] W,
          (l2NormSq (hybridDerivative ψ hψ P Q T f))^2)/N) :=
      Finset.sum_le_sum (fun P _ => Finset.sum_le_sum (fun Q _ => hpair P Q))
    _ = _ := by simp only [Finset.mul_sum,q,N]

/-- For `(1, ε)`-restriction global `f`, `‖(f^{=1})²‖₂² ≤ q³⁵ ε ‖f^{=1}‖₂²`. -/
theorem levelOne_semantic_fourth_moment_sharp_le
    (ψ : AddChar K ℂ) (hψ : ψ≠1) (f : (V →ₗ[K] W) → ℂ)
    (ε : ℝ) (hglobal : IsRestrictionGlobalSem 1 ε f) :
    l2NormSq (fun A => semanticLevel ψ hψ 1 f A*semanticLevel ψ hψ 1 f A) ≤
      (Nat.card K : ℝ)^35*ε*l2NormSq (semanticLevel ψ hψ 1 f) := by
  classical
  let q : ℝ := Nat.card K
  let g := semanticLevel ψ hψ 1 f
  let H : ℝ := ∑ P : Submodule K V, ∑ Q : Submodule K W,
    (∑ T : V →ₗ[K] W, (l2NormSq (hybridDerivative ψ hψ P Q T g))^2)/
      (Fintype.card (V →ₗ[K] W) : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card K))
  have hqone : 1 ≤ q := by linarith
  have hdeg : ∀ Y : W →ₗ[K] V, 1<Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ g Y=0 := by
    intro Y hY
    simp [g,semanticCoeff_semanticLevel,Nat.ne_of_gt hY]
  have hpre : (1/162 : ℝ)*l2NormSq (fun A => g A*g A) ≤ q^6*(l2NormSq g)^2+q^24*H :=
    after_restricting_degree_one_unweighted_le ψ hψ g hdeg
  have hH : H ≤ 12*ε*l2NormSq g := levelOne_semantic_derivative_sum_le ψ hψ f ε hglobal
  have hnorm : l2NormSq g ≤ ε := by
    have hh := hglobal ⊥ ⊤ 0 (by simp)
    rw [restrictFunction_bot_top_l2NormSq_eq] at hh
    exact (semanticLevel_l2NormSq_le ψ hψ 1 f).trans hh
  have hn : 0 ≤ l2NormSq g := by unfold l2NormSq; positivity
  have hε : 0 ≤ ε := hn.trans hnorm
  have hsquare : (l2NormSq g)^2 ≤ ε*l2NormSq g := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hnorm hn
  have hraw : l2NormSq (fun A => g A*g A) ≤
      (162*q^6+1944*q^24)*ε*l2NormSq g := by
    calc
      _ ≤ 162*(q^6*(l2NormSq g)^2+q^24*H) := by linarith only [hpre]
      _ ≤ 162*(q^6*(ε*l2NormSq g)+q^24*(12*ε*l2NormSq g)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hsquare (by positivity))
            (mul_le_mul_of_nonneg_left hH (by positivity))) (by norm_num)
      _ = _ := by ring
  have hpow18 : (2 : ℝ) ≤ q^18 :=
    (show (2 : ℝ) ≤ (2 : ℝ)^18 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hq2 18)
  have hpow11 : (2025 : ℝ) ≤ q^11 :=
    (show (2025 : ℝ) ≤ (2 : ℝ)^11 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hq2 11)
  have hsmall : 2*q^6 ≤ q^24 := by
    calc
      _ ≤ q^18*q^6 := mul_le_mul_of_nonneg_right hpow18 (by positivity)
      _ = _ := by rw [← pow_add]
  have hfac : 162*q^6+1944*q^24 ≤ q^35 := by
    calc
      _ ≤ 2025*q^24 := by nlinarith only [hsmall]
      _ ≤ q^11*q^24 := mul_le_mul_of_nonneg_right hpow11 (by positivity)
      _ = _ := by rw [← pow_add]
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac hε) hn)

/-- The level-one inequality in cubic form: if `f : Bil K n m → {0, 1}` is `(1, ε)`-restriction
global and `ψ` is a nontrivial additive character of `K`, then
`(‖f^{=1}‖₂²)³ ≤ q³⁵ ε (‖f‖₂²)³`, where `q = |K|`. -/
theorem levelOne_cubic_inequality :
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : AddChar K ℂ), ψ ≠ 1 →
      ∀ (n m : ℕ) (ε : ℝ) (f : Bil K n m → ℝ), (∀ X, f X = 0 ∨ f X = 1) →
        IsRestrictionGlobal 1 ε f →
        (mom 2 (levelPart ψ 1 fun X => (f X : ℂ)))^3 ≤
          (Fintype.card K : ℝ)^35*ε*(mom 2 (fun X => (f X : ℂ)))^3 := by
  intro K _ _ _ ψ hψ n m ε f hf hglobal
  have : Finite ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) :=
    Finite.of_surjective (⊥ : Submodule K (Fin m → K)).mkQ
      (⊥ : Submodule K (Fin m → K)).mkQ_surjective
  letI : Fintype ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) := Fintype.ofFinite _
  have : Finite (((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →ₗ[K]
      (⊤ : Submodule K (Fin n → K))) :=
    Finite.of_injective
      (fun L => (L : ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →
        (⊤ : Submodule K (Fin n → K)))) DFunLike.coe_injective
  letI : Fintype (((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →ₗ[K]
      (⊤ : Submodule K (Fin n → K))) := Fintype.ofFinite _
  let F : Bil K n m → ℂ := fun X => (f X : ℂ)
  let G : ((Fin m → K) →ₗ[K] (Fin n → K)) → ℂ :=
    fun L => F (LinearMap.toMatrix' L)
  have hglobalSem := matrix_isRestrictionGlobal_to_semantic (K := K) hglobal
  have hsem := levelOne_semantic_fourth_moment_sharp_le ψ hψ G ε hglobalSem
  let H : Bil K n m → ℂ := levelPart ψ 1 F
  have hleftfun :
      (fun A => semanticLevel ψ hψ 1 G A * semanticLevel ψ hψ 1 G A) =
        (fun L => H (LinearMap.toMatrix' L) * H (LinearMap.toMatrix' L)) := by
    funext L
    have hm := matrix_semanticLevel_eq_levelPart ψ hψ 1 F (LinearMap.toMatrix' L)
    simpa [G, H, F] using congrArg (fun z : ℂ => z * z) hm
  have hrightfun :
      semanticLevel ψ hψ 1 G=fun L => H (LinearMap.toMatrix' L) := by
    funext L
    have hm := matrix_semanticLevel_eq_levelPart ψ hψ 1 F (LinearMap.toMatrix' L)
    simpa [G,H,F] using hm
  have hsem' : mom 4 H ≤ (Nat.card K : ℝ)^35*ε*mom 2 H := by
    rw [← matrix_l4NormSq_eq_mom4 H, ← hleftfun,
      ← matrix_l2NormSq_eq_mom2 H, ← hrightfun]
    exact hsem
  have hholder := levelD_boolean_projection_holder ψ hψ 1 f hf
  have hμ : 0 ≤ mom 2 F := by unfold mom avgOn; positivity
  have hbase : (mom 2 H)^4 ≤ (Nat.card K : ℝ)^35*ε*mom 2 H*(mom 2 F)^3 :=
    hholder.trans (mul_le_mul_of_nonneg_right hsem' (by positivity))
  have hx : 0 ≤ mom 2 H := by unfold mom avgOn; positivity
  by_cases hzero : mom 2 H=0
  · have hε : 0 ≤ ε := by
      have h := hglobalSem ⊥ ⊤ 0 (by simp)
      exact (show 0 ≤ l2NormSq (restrictFunction ⊥ ⊤ 0 G) by
        unfold l2NormSq; positivity).trans h
    change (mom 2 H)^3 ≤ (Fintype.card K : ℝ)^35*ε*(mom 2 F)^3
    rw [hzero]
    simp only [zero_pow (by norm_num : (3 : ℕ)≠0)]
    positivity
  · have hxpos : 0 < mom 2 H := lt_of_le_of_ne hx (Ne.symm hzero)
    have hm : (mom 2 H)^3*mom 2 H ≤
        ((Nat.card K : ℝ)^35*ε*(mom 2 F)^3)*mom 2 H := by
      convert hbase using 1 <;> ring
    have hc := (mul_le_mul_iff_left₀ hxpos).mp hm
    simpa [H,F,Nat.card_eq_fintype_card] using hc

end Grassmann.EKL
