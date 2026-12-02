import Grassmann.EKL.Switching.Roles

/-!
# Switching the roles of the derivatives

This file proves the proposition of Ellis–Kindler–Lifshitz (EKL), *An analogue of Bonami's lemma for
functions on spaces of linear maps*, §3, on switching the roles between the derivatives: for
`V₁ ≤ V₂`, `W₂ ≤ W₁` and `X : W →ₗ[K] V` with image `V₁` and kernel `W₁`,
`D_{V₂/V₁, W₂, T} ∘ D_{X, S} = ∑_{V₃, W₃} D_{X(W₃, V/V₃)} ∘ D_{V₃, W₃, S + T}`, where `V₃` runs over
complements of `V₁` in `V₂` and `W₃` over subspaces containing `W₂` with `W₃ ⊔ W₁ = ⊤` and
`W₃ ⊓ W₁ = W₂`.

The finite sums use the quotient and subtype transports explicitly, so every summand has the
same domain `(V ⧸ V₂) →ₗ[K] W₂`. The identity is proved first for characters
(`switching_character_aggregate`, `switching_character_aggregate_translated`) and then for every
function by linearity (`switching_derivative_translated`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance switchingFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

/-- The `X`-derivative of a character `χ_Y`: it vanishes unless `MapLE X Y`, and is then
`χ_Y(T)` times the character of the restricted frequency of `Y`. -/
lemma xDerivative_traceChar
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (X Y : W →ₗ[K] V) (T : V →ₗ[K] W) :
    xDerivative ψ hψ X T (traceChar ψ Y) =
      if MapLE X Y then
        fun A => traceChar ψ Y T *
          traceChar ψ (restrictionFrequency Y
            (LinearMap.range X) (LinearMap.ker X)) A
      else 0 := by
  classical
  letI : Fintype (W →ₗ[K] V) := derivativeFintypeDual
  funext A
  by_cases h : MapLE X Y
  · simp only [xDerivative, if_pos h, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, semanticCoeff_traceChar]
    rw [Finset.sum_eq_single Y]
    · simp [h]
    · intro Z hZ hZY
      rw [if_neg hZY.symm]
      simp
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
  · simp only [xDerivative, if_neg h, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, semanticCoeff_traceChar]
    apply Finset.sum_eq_zero
    intro Z hZ
    have hZY : Y ≠ Z := by
      intro he
      apply h
      simpa [he] using (Finset.mem_filter.mp hZ).2
    simp [hZY]

lemma switching_map_quotient_eq
    (V₁ V₂ V₃ : Submodule K V)
    (hVsum : V₃ ⊔ V₁ = V₂) :
    V₂.map V₃.mkQ = V₁.map V₃.mkQ := by
  apply le_antisymm
  · rw [← hVsum, Submodule.map_sup]
    have hzero : V₃.map V₃.mkQ = ⊥ := by
      apply le_antisymm
      · rintro q ⟨v, hv, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero V₃).2 hv
      · exact bot_le
    rw [hzero, bot_sup_eq]
  · rw [← hVsum]
    exact Submodule.map_mono le_sup_right

/-- The index set `𝓕₁` of the switching proposition: subspaces `V₃ ≤ V₂` with
`V₃ ⊕ V₁ = V₂`. The complement equations are part of the index type, so the finite sum has the
same quantifiers as the paper. -/
def switchingVIndex (V₁ V₂ : Submodule K V) :=
  {V₃ : Submodule K V //
    V₃ ≤ V₂ ∧ V₃ ⊔ V₁ = V₂ ∧ V₃ ⊓ V₁ = ⊥}

/-- The index set `𝓕₂` of the switching proposition: subspaces `W₃ ≥ W₂` with
`W₃ ⊔ W₁ = ⊤` and `W₃ ⊓ W₁ = W₂`, i.e. `(W₃/W₂) ⊕ (W₁/W₂) = W/W₂`. -/
def switchingWIndex (W₁ W₂ : Submodule K W) :=
  {W₃ : Submodule K W //
    W₂ ≤ W₃ ∧ W₃ ⊔ W₁ = ⊤ ∧ W₃ ⊓ W₁ = W₂}

local instance switchingFintypeSubmoduleV : Fintype (Submodule K V) :=
  Fintype.ofFinite _
local instance switchingFintypeSubmoduleW : Fintype (Submodule K W) :=
  Fintype.ofFinite _
local instance switchingFintypeVIndex (V₁ V₂ : Submodule K V) :
    Fintype (switchingVIndex V₁ V₂) :=
  Fintype.ofInjective (fun i => i.1) Subtype.val_injective
local instance switchingFintypeWIndex (W₁ W₂ : Submodule K W) :
    Fintype (switchingWIndex W₁ W₂) :=
  Fintype.ofInjective (fun i => i.1) Subtype.val_injective

lemma switching_raw_conditions_of_restriction_retained
    (Y : W →ₗ[K] V) (V₁ V₂ : Submodule K V)
    (W₁ W₂ : Submodule K W) (hR :
      derivativeRetained (restrictionFrequency Y V₁ W₁)
        (V₂.map V₁.mkQ) (W₂.comap W₁.subtype)) :
    V₂ ≤ Submodule.map Y W₁ ⊔ V₁ ∧
      W₁ ⊓ Submodule.comap Y V₂ ≤ W₂ := by
  constructor
  · intro v hv
    rcases hR.1 (show V₁.mkQ v ∈ V₂.map V₁.mkQ by
      exact ⟨v, hv, rfl⟩) with ⟨a, ha⟩
    have ha' : V₁.mkQ (Y (a : W)) = V₁.mkQ v := by
      change V₁.mkQ (Y (a : W)) = V₁.mkQ v at ha
      exact ha
    have hvsub : Y (a : W) - v ∈ V₁ := (Submodule.Quotient.eq V₁).mp ha'
    have hvsub' : v - Y (a : W) ∈ V₁ := by
      simpa [sub_eq_add_neg, add_comm] using V₁.neg_mem hvsub
    refine Submodule.mem_sup.mpr ⟨Y (a : W),
      Submodule.mem_map.mpr ⟨a, a.property, rfl⟩, v - Y (a : W), hvsub', ?_⟩
    abel
  · intro w hw
    have hwmap : (restrictionFrequency Y V₁ W₁) ⟨w, hw.1⟩ ∈
        V₂.map V₁.mkQ := by
      change V₁.mkQ (Y w) ∈ V₂.map V₁.mkQ
      exact ⟨Y w, hw.2, rfl⟩
    have hw' := hR.2 hwmap
    exact hw'

lemma switching_restriction_retained_of_raw
    (Y : W →ₗ[K] V) (V₁ V₂ : Submodule K V)
    (W₁ W₂ : Submodule K W)
    (hV : V₁ ≤ V₂)
    (hcover : V₂ ≤ Submodule.map Y W₁ ⊔ V₁)
    (hpre : W₁ ⊓ Submodule.comap Y V₂ ≤ W₂) :
    derivativeRetained (restrictionFrequency Y V₁ W₁)
      (V₂.map V₁.mkQ) (W₂.comap W₁.subtype) := by
  constructor
  · intro q hq
    rcases hq with ⟨v, hv, rfl⟩
    rcases Submodule.mem_sup.mp (hcover hv) with
      ⟨y, hy, v₁, hv₁, hyv⟩
    rcases Submodule.mem_map.mp hy with ⟨w, hw, hYw⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    change V₁.mkQ (Y (w : W)) = V₁.mkQ v
    apply (Submodule.Quotient.eq V₁).2
    have hsub : y - v = -v₁ := by
      rw [← hyv]
      abel
    rw [hYw, hsub]
    exact V₁.neg_mem hv₁
  · intro w hw
    change (w : W) ∈ W₂
    apply hpre
    constructor
    · exact w.property
    · change Y (w : W) ∈ V₂
      have hw' : restrictionFrequency Y V₁ W₁ w ∈ V₂.map V₁.mkQ := hw
      change V₁.mkQ (Y (w : W)) ∈ V₂.map V₁.mkQ at hw'
      rcases Submodule.mem_map.mp hw' with ⟨v, hv, hqv⟩
      have hdiff : Y (w : W) - v ∈ V₁ := by
        apply (Submodule.Quotient.mk_eq_zero V₁).1
        change V₁.mkQ (Y (w : W) - v) = 0
        change V₁.mkQ (Y (w : W)) - V₁.mkQ v = 0
        rw [hqv]
        simp
      have hdecomp : Y (w : W) = (Y (w : W) - v) + v := by abel
      rw [hdecomp]
      exact V₂.add_mem (hV hdiff) hv

/-- The left side of the switching proposition, `D_{V₂/V₁, W₂, T} (D_{X, S} f)`, transported to a
function on `(V ⧸ V₂) →ₗ[K] W₂`. The hypotheses `hV₁`, `hW₁` identify the domain of the
`X`-derivative with `(V ⧸ V₁) →ₗ[K] W₁`. -/
def switchingLeftTerm
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁)
    (f : (V →ₗ[K] W) → ℂ) :
    ((V ⧸ V₂) →ₗ[K] W₂) → ℂ := by
  let htypes :
      ((((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) → ℂ) =
        (((V ⧸ V₁) →ₗ[K] W₁) → ℂ)) := by
    rw [hV₁, hW₁]
  exact compositionTransportFunction V₁ V₂ W₂ W₁ hV hW
    (hybridDerivative ψ hψ (V₂.map V₁.mkQ)
      (W₂.comap W₁.subtype) T
      (cast htypes (xDerivative ψ hψ X S f)))

/-- The map `X(W₃, V/V₃) : W₃ →ₗ[K] (V ⧸ V₃)` induced by `X`, together with the facts that its
image is `V₂ / V₃` and its kernel is `W₂` (as a subspace of `W₃`). -/
def switchingRestrictedMap
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂)
    (W₃ : switchingWIndex W₁ W₂) :
    {Z : W₃.1 →ₗ[K] (V ⧸ V₃.1) //
      LinearMap.range Z = V₂.map V₃.1.mkQ ∧
      LinearMap.ker Z = W₂.comap W₃.1.subtype} := by
  let Z := restrictionFrequency X V₃.1 W₃.1
  have hRK := switching_restricted_range_kernel X V₁ V₃.1 W₁ W₂ W₃.1
    hV₁ hW₁ V₃.2.2.2 W₃.2.2.1 W₃.2.2.2
  have hmap : V₂.map V₃.1.mkQ = V₁.map V₃.1.mkQ :=
    switching_map_quotient_eq V₁ V₂ V₃.1 V₃.2.2.1
  refine ⟨Z, ?_, hRK.2⟩
  rw [hRK.1, hmap]

/-- The `(V₃, W₃)` summand of the switching proposition,
`D_{X(W₃, V/V₃)} (D_{V₃, W₃, R} f)`, as a function on `(V ⧸ V₂) →ₗ[K] W₂`. -/
def switchingRightTerm
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂)
    (W₃ : switchingWIndex W₁ W₂)
    (R : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    ((V ⧸ V₂) →ₗ[K] W₂) → ℂ := by
  exact restrictionTripleTerm ψ hψ V₂ W₂ V₃.1 W₃.1
    V₃.2.1 W₃.2.1
    (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃) R f

lemma switchingRightTerm_traceChar
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂)
    (W₃ : switchingWIndex W₁ W₂)
    (R : V →ₗ[K] W)
    (Y : W →ₗ[K] V)
    (hret : derivativeRetained Y V₃.1 W₃.1)
    (hMap : MapLE (restrictionFrequency X V₃.1 W₃.1)
      (restrictionFrequency Y V₃.1 W₃.1))
    (B : (V ⧸ V₂) →ₗ[K] W₂) :
    switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R
      (traceChar ψ Y) B =
      (traceChar ψ Y) R *
        (traceChar ψ (restrictionFrequency Y V₂ W₂)) B := by
  unfold switchingRightTerm
  exact restrictionTripleTerm_traceChar ψ hψ Y V₂ W₂ V₃.1 W₃.1
    V₃.2.1 W₃.2.1
    (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃)
    hret hMap R B

lemma switchingRightTerm_traceChar_zero_retained
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂)
    (W₃ : switchingWIndex W₁ W₂)
    (R : V →ₗ[K] W)
    (Y : W →ₗ[K] V)
    (hret : derivativeRetained Y V₃.1 W₃.1)
    (hMap : ¬ MapLE (restrictionFrequency X V₃.1 W₃.1)
      (restrictionFrequency Y V₃.1 W₃.1)) :
    switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R
      (traceChar ψ Y) = 0 := by
  unfold switchingRightTerm
  funext B
  exact restrictionTripleTerm_traceChar_mapLE_zero ψ hψ Y V₂ W₂ V₃.1 W₃.1
    V₃.2.1 W₃.2.1
    (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃) R B hret hMap

lemma switchingRightTerm_traceChar_zero_unretained
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂)
    (W₃ : switchingWIndex W₁ W₂)
    (R : V →ₗ[K] W)
    (Y : W →ₗ[K] V)
    (hret : ¬ derivativeRetained Y V₃.1 W₃.1) :
    switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R
      (traceChar ψ Y) = 0 := by
  unfold switchingRightTerm
  funext B
  exact restrictionTripleTerm_traceChar_zero ψ hψ Y V₂ W₂ V₃.1 W₃.1
    V₃.2.1 W₃.2.1
    (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃) R B hret

lemma switchingRightTerm_traceChar_scaled
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂)
    (W₃ : switchingWIndex W₁ W₂)
    (R : V →ₗ[K] W)
    (Y : W →ₗ[K] V) :
    switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R
        (traceChar ψ Y) =
      fun B => traceChar ψ Y R *
        switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ 0
          (traceChar ψ Y) B := by
  classical
  funext B
  by_cases hret : derivativeRetained Y V₃.1 W₃.1
  · by_cases hmap : MapLE (restrictionFrequency X V₃.1 W₃.1)
        (restrictionFrequency Y V₃.1 W₃.1)
    · rw [switchingRightTerm_traceChar ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁
          V₃ W₃ R Y hret hmap B]
      rw [switchingRightTerm_traceChar ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁
          V₃ W₃ 0 Y hret hmap B]
      simp [traceChar]
    · rw [switchingRightTerm_traceChar_zero_retained ψ hψ V₁ W₁ V₂ W₂
          X hV₁ hW₁ V₃ W₃ R Y hret hmap]
      rw [switchingRightTerm_traceChar_zero_retained ψ hψ V₁ W₁ V₂ W₂
          X hV₁ hW₁ V₃ W₃ 0 Y hret hmap]
      simp
  · rw [switchingRightTerm_traceChar_zero_unretained ψ hψ V₁ W₁ V₂ W₂
        X hV₁ hW₁ V₃ W₃ R Y hret]
    rw [switchingRightTerm_traceChar_zero_unretained ψ hψ V₁ W₁ V₂ W₂
        X hV₁ hW₁ V₃ W₃ 0 Y hret]
    simp

lemma switchingLeftTerm_traceChar_of_map_retained
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (Y : W →ₗ[K] V)
    (hXY : MapLE X Y)
    (hR : derivativeRetained (restrictionFrequency Y V₁ W₁)
      (V₂.map V₁.mkQ) (W₂.comap W₁.subtype)) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ 0 0
      (traceChar ψ Y) =
      traceChar ψ (restrictionFrequency Y V₂ W₂) := by
  classical
  let htypes :
      ((((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) → ℂ) =
        (((V ⧸ V₁) →ₗ[K] W₁) → ℂ)) := by
    rw [hV₁, hW₁]
  have hcast' :
      cast htypes
          (fun A => (traceChar ψ (restrictionFrequency Y
            (LinearMap.range X) (LinearMap.ker X))) A) =
        (traceChar ψ (restrictionFrequency Y V₁ W₁)) := by
    subst V₁
    subst W₁
    rfl
  change compositionTransportFunction V₁ V₂ W₂ W₁ hV hW
    (hybridDerivative ψ hψ (V₂.map V₁.mkQ)
      (W₂.comap W₁.subtype) 0
      (cast htypes (xDerivative ψ hψ X 0 (traceChar ψ Y)))) =
    traceChar ψ (restrictionFrequency Y V₂ W₂)
  rw [xDerivative_traceChar ψ hψ X Y 0]
  simp only [hXY, if_true, map_zero, mul_one, one_mul]
  have hphase : traceChar ψ Y 0 = 1 := by simp [traceChar]
  rw [hphase]
  have hmul :
      (fun A => (1 : ℂ) *
          (traceChar ψ (restrictionFrequency Y
            (LinearMap.range X) (LinearMap.ker X))) A) =
        (fun A => (traceChar ψ (restrictionFrequency Y
          (LinearMap.range X) (LinearMap.ker X))) A) := by
    funext A
    simp
  rw [hmul, hcast']
  rw [hybridDerivative_traceChar]
  simp only [hR, if_true, map_zero, mul_one]
  have hphaseR :
      traceChar ψ (restrictionFrequency Y V₁ W₁) 0 = 1 := by
    simp [traceChar]
  rw [hphaseR]
  have hmulR :
      (fun A' => (1 : ℂ) *
          (traceChar ψ
            (restrictionFrequency (restrictionFrequency Y V₁ W₁)
              (V₂.map V₁.mkQ) (W₂.comap W₁.subtype))) A') =
        (fun A' =>
          (traceChar ψ
            (restrictionFrequency (restrictionFrequency Y V₁ W₁)
              (V₂.map V₁.mkQ) (W₂.comap W₁.subtype))) A') := by
    funext A'
    simp
  rw [hmulR]
  funext B
  dsimp [compositionTransportFunction]
  let eV := compositionQuotientEquiv V₁ V₂ hV
  let eW := compositionSubtypeEquiv W₂ W₁ hW
  let z := restrictionFrequency (restrictionFrequency Y V₁ W₁)
    (V₂.map V₁.mkQ) (W₂.comap W₁.subtype)
  have hz := compositionFrequency_transport Y V₁ V₂ W₂ W₁ hV hW
  change traceChar ψ z
      (eW.symm.toLinearMap.comp (B.comp eV.toLinearMap)) =
    traceChar ψ (restrictionFrequency Y V₂ W₂) B
  change ψ (LinearMap.trace K _ _) = ψ (LinearMap.trace K _ _)
  congr 1
  rw [← hz]
  exact (by
    simpa only [LinearMap.comp_assoc] using
        (LinearMap.trace_comp_comm' eV.toLinearMap
        (z.comp (eW.symm.toLinearMap.comp B))))

lemma switchingLeftTerm_traceChar_of_map_retained_translated
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (Y : W →ₗ[K] V)
    (hXY : MapLE X Y)
    (hR : derivativeRetained (restrictionFrequency Y V₁ W₁)
      (V₂.map V₁.mkQ) (W₂.comap W₁.subtype))
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T
        (traceChar ψ Y) =
      fun B => traceChar ψ Y (S + compositionLiftTranslation V₁ W₁ T) *
        traceChar ψ (restrictionFrequency Y V₂ W₂) B := by
  classical
  let htypes :
      ((((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) → ℂ) =
        (((V ⧸ V₁) →ₗ[K] W₁) → ℂ)) := by
    rw [hV₁, hW₁]
  change compositionTransportFunction V₁ V₂ W₂ W₁ hV hW
    (hybridDerivative ψ hψ (V₂.map V₁.mkQ)
      (W₂.comap W₁.subtype) T
      (cast htypes (xDerivative ψ hψ X S (traceChar ψ Y)))) = _
  rw [xDerivative_traceChar ψ hψ X Y S]
  simp only [hXY, if_true]
  have hcast :
      cast htypes
          (fun A => traceChar ψ Y S *
            traceChar ψ (restrictionFrequency Y
              (LinearMap.range X) (LinearMap.ker X)) A) =
        (fun A => traceChar ψ Y S *
          traceChar ψ (restrictionFrequency Y V₁ W₁) A) := by
    subst V₁
    subst W₁
    rfl
  rw [hcast]
  have hhyb :
      hybridDerivative ψ hψ (V₂.map V₁.mkQ)
        (W₂.comap W₁.subtype) T
        (fun A => traceChar ψ Y S *
          traceChar ψ (restrictionFrequency Y V₁ W₁) A) =
        (fun A' => traceChar ψ Y S *
          traceChar ψ (restrictionFrequency Y V₁ W₁) T *
          traceChar ψ
            (restrictionFrequency (restrictionFrequency Y V₁ W₁)
              (V₂.map V₁.mkQ) (W₂.comap W₁.subtype)) A') := by
    funext A'
    simp only [hybridDerivative, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (restrictionFrequency Y V₁ W₁)]
    · simp [semanticCoeff_scaled_traceChar, hR]
    · intro Z hZ hne
      have hne' : restrictionFrequency Y V₁ W₁ ≠ Z := Ne.symm hne
      simp [semanticCoeff_scaled_traceChar, hne']
    · simp [hR]
  rw [hhyb]
  funext B
  dsimp [compositionTransportFunction]
  let eV := compositionQuotientEquiv V₁ V₂ hV
  let eW := compositionSubtypeEquiv W₂ W₁ hW
  let z := restrictionFrequency (restrictionFrequency Y V₁ W₁)
    (V₂.map V₁.mkQ) (W₂.comap W₁.subtype)
  have hz := compositionFrequency_transport Y V₁ V₂ W₂ W₁ hV hW
  have hchar : traceChar ψ z
      (eW.symm.toLinearMap.comp (B.comp eV.toLinearMap)) =
      traceChar ψ (restrictionFrequency Y V₂ W₂) B := by
    change ψ (LinearMap.trace K _ _) = ψ (LinearMap.trace K _ _)
    congr 1
    rw [← hz]
    exact (by
      simpa only [LinearMap.comp_assoc] using
        (LinearMap.trace_comp_comm' eV.toLinearMap
          (z.comp (eW.symm.toLinearMap.comp B))))
  change traceChar ψ Y S *
      traceChar ψ (restrictionFrequency Y V₁ W₁) T *
      traceChar ψ z (eW.symm.toLinearMap.comp (B.comp eV.toLinearMap)) = _
  rw [hchar]
  have hphase := traceChar_restriction ψ Y V₁ W₁ T S
  change traceChar ψ Y (compositionLiftTranslation V₁ W₁ T + S) =
    traceChar ψ Y S * traceChar ψ (restrictionFrequency Y V₁ W₁) T at hphase
  rw [← hphase]
  congr 1
  simp [add_comm]

lemma switchingLeftTerm_traceChar_scaled
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (Y : W →ₗ[K] V)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T
        (traceChar ψ Y) =
      fun B => traceChar ψ Y (S + compositionLiftTranslation V₁ W₁ T) *
        switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ 0 0
          (traceChar ψ Y) B := by
  classical
  by_cases hXY : MapLE X Y
  · by_cases hR : derivativeRetained (restrictionFrequency Y V₁ W₁)
        (V₂.map V₁.mkQ) (W₂.comap W₁.subtype)
    · rw [switchingLeftTerm_traceChar_of_map_retained_translated ψ hψ
          V₁ W₁ V₂ W₂ X hV₁ hW₁ hV hW Y hXY hR S T]
      rw [switchingLeftTerm_traceChar_of_map_retained ψ hψ
          V₁ W₁ V₂ W₂ X hV₁ hW₁ hV hW Y hXY hR]
    · have hzero : ∀ (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁),
          switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T
            (traceChar ψ Y) = 0 := by
        intro S T
        let htypes :
            ((((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) → ℂ) =
              (((V ⧸ V₁) →ₗ[K] W₁) → ℂ)) := by
          rw [hV₁, hW₁]
        change compositionTransportFunction V₁ V₂ W₂ W₁ hV hW
          (hybridDerivative ψ hψ (V₂.map V₁.mkQ)
            (W₂.comap W₁.subtype) T
            (cast htypes (xDerivative ψ hψ X S (traceChar ψ Y)))) = 0
        rw [xDerivative_traceChar ψ hψ X Y S]
        simp only [hXY, if_true]
        have hcast :
            cast htypes
                (fun A => traceChar ψ Y S *
                  traceChar ψ (restrictionFrequency Y
                    (LinearMap.range X) (LinearMap.ker X)) A) =
              (fun A => traceChar ψ Y S *
                traceChar ψ (restrictionFrequency Y V₁ W₁) A) := by
          subst V₁
          subst W₁
          rfl
        rw [hcast]
        funext B
        unfold hybridDerivative
        simp_rw [semanticCoeff_scaled_traceChar]
        apply Finset.sum_eq_zero
        intro Z hZ
        have hZ' : derivativeRetained Z
            (V₂.map V₁.mkQ) (W₂.comap W₁.subtype) := by
          simpa using hZ
        have hne : restrictionFrequency Y V₁ W₁ ≠ Z := by
          intro heq
          apply hR
          simpa [heq] using hZ'
        simp [hne]
      rw [hzero S T, hzero 0 0]
      funext B
      simp
  · have hzero : ∀ (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁),
        switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T
          (traceChar ψ Y) = 0 := by
      intro S T
      let htypes :
          ((((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) → ℂ) =
            (((V ⧸ V₁) →ₗ[K] W₁) → ℂ)) := by
        rw [hV₁, hW₁]
      change compositionTransportFunction V₁ V₂ W₂ W₁ hV hW
        (hybridDerivative ψ hψ (V₂.map V₁.mkQ)
          (W₂.comap W₁.subtype) T
          (cast htypes (xDerivative ψ hψ X S (traceChar ψ Y)))) = 0
      rw [xDerivative_traceChar ψ hψ X Y S]
      simp [hXY]
      have hcast0 :
          cast htypes (0 : (((V ⧸ LinearMap.range X) →ₗ[K]
            LinearMap.ker X) → ℂ)) = 0 := by
        subst V₁
        subst W₁
        rfl
      rw [hcast0]
      funext B
      simp [compositionTransportFunction, hybridDerivative]
      simp [semanticCoeff]
    rw [hzero S T, hzero 0 0]
    funext B
    simp

/-- The switching proposition for a character `traceChar ψ Y` with zero shifts:
`D_{V₂/V₁, W₂} (D_X χ_Y) = ∑_{V₃, W₃} D_{X(W₃, V/V₃)} (D_{V₃, W₃} χ_Y)`. The proof is the paper's
character calculation: the left side is nonzero exactly under the incidence conditions on `Y`,
and `Y` then determines a unique pair `(V₃, W₃)` whose right summand is nonzero. -/
theorem switching_character_aggregate
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (Y : W →ₗ[K] V) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ 0 0
        (traceChar ψ Y) =
      ∑ V₃ : switchingVIndex V₁ V₂,
        ∑ W₃ : switchingWIndex W₁ W₂,
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ 0
            (traceChar ψ Y) := by
  classical
  let V₃ : Submodule K V := LinearMap.range (Y - X) ⊓ V₂
  let W₃ : Submodule K W := W₂ ⊔ LinearMap.ker (Y - X)
  by_cases hXY : MapLE X Y
  · by_cases hR : derivativeRetained (restrictionFrequency Y V₁ W₁)
        (V₂.map V₁.mkQ) (W₂.comap W₁.subtype)
    · have hraw := switching_raw_conditions_of_restriction_retained
          Y V₁ V₂ W₁ W₂ hR
      have hcan := switching_canonical_restriction X Y V₁ V₂ W₁ W₂
        hV₁ hW₁ hV hW hXY hraw.1 hraw.2
      have hcan' : V₃ ⊔ V₁ = V₂ ∧ V₃ ⊓ V₁ = ⊥ ∧
          W₃ ⊔ W₁ = ⊤ ∧ W₃ ⊓ W₁ = W₂ ∧
          MapLE (restrictionFrequency X V₃ W₃)
            (restrictionFrequency Y V₃ W₃) ∧
          V₃ ≤ LinearMap.range Y ∧ Submodule.comap Y V₃ ≤ W₃ := by
        simpa [V₃, W₃] using hcan
      rcases hcan' with ⟨hVsum, hVdis, hWsum, hWinter, hRmap,
        hV3Y, hYpre⟩
      let iV : switchingVIndex V₁ V₂ :=
        ⟨V₃, ⟨inf_le_right, hVsum, hVdis⟩⟩
      let iW : switchingWIndex W₁ W₂ :=
        ⟨W₃, ⟨le_sup_left, hWsum, hWinter⟩⟩
      have hzeroV (jV : switchingVIndex V₁ V₂)
          (jW : switchingWIndex W₁ W₂) (hj : jV ≠ iV) :
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW 0
            (traceChar ψ Y) = 0 := by
        by_cases hjret : derivativeRetained Y jV.1 jW.1
        · by_cases hjmap : MapLE (restrictionFrequency X jV.1 jW.1)
              (restrictionFrequency Y jV.1 jW.1)
          · have hu := switching_unique_submodules X Y V₁ V₂ jV.1
                W₁ W₂ jW.1 hV₁ hW₁ jV.2.2.1 jV.2.2.2
                jW.2.2.1 jW.2.2.2 hjret.1 hjret.2 hjmap
            have hv_eq : jV.1 = V₃ := by simpa [V₃] using hu.1
            exact (hj (Subtype.ext hv_eq)).elim
          · exact switchingRightTerm_traceChar_zero_retained ψ hψ V₁ W₁
              V₂ W₂ X hV₁ hW₁ jV jW 0 Y hjret hjmap
        · exact switchingRightTerm_traceChar_zero_unretained ψ hψ V₁ W₁
            V₂ W₂ X hV₁ hW₁ jV jW 0 Y hjret
      have hzeroW (jW : switchingWIndex W₁ W₂) (hj : jW ≠ iW) :
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ iV jW 0
            (traceChar ψ Y) = 0 := by
        by_cases hjret : derivativeRetained Y iV.1 jW.1
        · by_cases hjmap : MapLE (restrictionFrequency X iV.1 jW.1)
              (restrictionFrequency Y iV.1 jW.1)
          · have hu := switching_unique_submodules X Y V₁ V₂ iV.1
                W₁ W₂ jW.1 hV₁ hW₁ iV.2.2.1 iV.2.2.2
                jW.2.2.1 jW.2.2.2 hjret.1 hjret.2 hjmap
            have hw_eq : jW.1 = W₃ := by simpa [W₃] using hu.2.1
            exact (hj (Subtype.ext hw_eq)).elim
          · exact switchingRightTerm_traceChar_zero_retained ψ hψ V₁ W₁
              V₂ W₂ X hV₁ hW₁ iV jW 0 Y hjret hjmap
        · exact switchingRightTerm_traceChar_zero_unretained ψ hψ V₁ W₁
            V₂ W₂ X hV₁ hW₁ iV jW 0 Y hjret
      have hleft := switchingLeftTerm_traceChar_of_map_retained ψ hψ
        V₁ W₁ V₂ W₂ X hV₁ hW₁ hV hW Y hXY hR
      have hright :
          (∑ jV : switchingVIndex V₁ V₂,
            ∑ jW : switchingWIndex W₁ W₂,
              switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW 0
                (traceChar ψ Y)) =
            switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ iV iW 0
              (traceChar ψ Y) := by
        rw [Finset.sum_eq_single iV]
        · rw [Finset.sum_eq_single iW]
          · intro jW hjW hjne
            exact hzeroW jW hjne
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        · intro jV hjV hjne
          apply Finset.sum_eq_zero
          intro jW hjW
          exact hzeroV jV jW hjne
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      funext B
      rw [hleft]
      calc
        traceChar ψ (restrictionFrequency Y V₂ W₂) B =
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ iV iW 0
              (traceChar ψ Y) B := by
          symm
          simpa using (switchingRightTerm_traceChar ψ hψ V₁ W₁ V₂ W₂
            X hV₁ hW₁ iV iW 0 Y ⟨hV3Y, hYpre⟩ hRmap B)
        _ = (∑ jV : switchingVIndex V₁ V₂,
            ∑ jW : switchingWIndex W₁ W₂,
              switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW 0
                (traceChar ψ Y)) B := (congrFun hright B).symm
    · have hleft :
          switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ 0 0
            (traceChar ψ Y) = 0 := by
        classical
        let htypes :
            ((((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) → ℂ) =
              (((V ⧸ V₁) →ₗ[K] W₁) → ℂ)) := by
          rw [hV₁, hW₁]
        unfold switchingLeftTerm
        rw [xDerivative_traceChar ψ hψ X Y 0]
        simp only [hXY, if_true]
        have hphase : traceChar ψ Y 0 = 1 := by simp [traceChar]
        rw [hphase]
        have hmul :
            (fun A => (1 : ℂ) *
                (traceChar ψ (restrictionFrequency Y
                  (LinearMap.range X) (LinearMap.ker X))) A) =
              (fun A => (traceChar ψ (restrictionFrequency Y
                (LinearMap.range X) (LinearMap.ker X))) A) := by
          funext A
          simp
        rw [hmul]
        have hcast' :
            cast htypes
                (fun A => (traceChar ψ (restrictionFrequency Y
                  (LinearMap.range X) (LinearMap.ker X))) A) =
              (traceChar ψ (restrictionFrequency Y V₁ W₁)) := by
          subst V₁
          subst W₁
          rfl
        rw [hcast', hybridDerivative_traceChar]
        simp [hR]
        rfl
      have hzero (jV : switchingVIndex V₁ V₂)
          (jW : switchingWIndex W₁ W₂) :
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW 0
            (traceChar ψ Y) = 0 := by
        funext B
        by_cases hjret : derivativeRetained Y jV.1 jW.1
        · by_cases hjmap : MapLE (restrictionFrequency X jV.1 jW.1)
              (restrictionFrequency Y jV.1 jW.1)
          · have hu := switching_unique_submodules X Y V₁ V₂ jV.1
                W₁ W₂ jW.1 hV₁ hW₁ jV.2.2.1 jV.2.2.2
                jW.2.2.1 jW.2.2.2 hjret.1 hjret.2 hjmap
            have hraw' := hu.2.2.2
            have hret' := switching_restriction_retained_of_raw Y V₁ V₂ W₁ W₂
              hV hraw'.1 hraw'.2
            exact (hR hret').elim
          · exact restrictionTripleTerm_traceChar_mapLE_zero ψ hψ Y V₂ W₂
              jV.1 jW.1 jV.2.1 jW.2.1
              (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW)
              0 B hjret hjmap
        · exact restrictionTripleTerm_traceChar_zero ψ hψ Y V₂ W₂
            jV.1 jW.1 jV.2.1 jW.2.1
            (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW)
            0 B hjret
      funext B
      rw [hleft]
      have hsumzero :
          (∑ jV : switchingVIndex V₁ V₂,
            ∑ jW : switchingWIndex W₁ W₂,
              switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW 0
                (traceChar ψ Y)) = 0 := by
        apply Finset.sum_eq_zero
        intro jV hjV
        apply Finset.sum_eq_zero
        intro jW hjW
        exact hzero jV jW
      rw [hsumzero]
  · have hleft :
        switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ 0 0
          (traceChar ψ Y) = 0 := by
      let htypes :
          ((((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) → ℂ) =
            (((V ⧸ V₁) →ₗ[K] W₁) → ℂ)) := by
        rw [hV₁, hW₁]
      change compositionTransportFunction V₁ V₂ W₂ W₁ hV hW
        (hybridDerivative ψ hψ (V₂.map V₁.mkQ)
          (W₂.comap W₁.subtype) 0
          (cast htypes (xDerivative ψ hψ X 0 (traceChar ψ Y)))) = 0
      rw [xDerivative_traceChar ψ hψ X Y 0]
      simp [hXY]
      have hcast0 :
          cast htypes (0 : (((V ⧸ LinearMap.range X) →ₗ[K]
            LinearMap.ker X) → ℂ)) = 0 := by
        subst V₁
        subst W₁
        rfl
      rw [hcast0]
      funext B
      simp [compositionTransportFunction, hybridDerivative]
      simp [semanticCoeff]
    have hzero (jV : switchingVIndex V₁ V₂)
        (jW : switchingWIndex W₁ W₂) :
        switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW 0
          (traceChar ψ Y) = 0 := by
      funext B
      by_cases hjret : derivativeRetained Y jV.1 jW.1
      · by_cases hjmap : MapLE (restrictionFrequency X jV.1 jW.1)
            (restrictionFrequency Y jV.1 jW.1)
        · have hu := switching_unique_submodules X Y V₁ V₂ jV.1
              W₁ W₂ jW.1 hV₁ hW₁ jV.2.2.1 jV.2.2.2
              jW.2.2.1 jW.2.2.2 hjret.1 hjret.2 hjmap
          exact (hXY hu.2.2.1).elim
        · exact restrictionTripleTerm_traceChar_mapLE_zero ψ hψ Y V₂ W₂
            jV.1 jW.1 jV.2.1 jW.2.1
            (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW)
            0 B hjret hjmap
      · exact restrictionTripleTerm_traceChar_zero ψ hψ Y V₂ W₂
          jV.1 jW.1 jV.2.1 jW.2.1
          (switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW)
          0 B hjret
    funext B
    rw [hleft]
    have hsumzero :
        (∑ jV : switchingVIndex V₁ V₂,
          ∑ jW : switchingWIndex W₁ W₂,
            switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ jV jW 0
              (traceChar ψ Y)) = 0 := by
      apply Finset.sum_eq_zero
      intro jV hjV
      apply Finset.sum_eq_zero
      intro jW hjW
      exact hzero jV jW
    rw [hsumzero]

/-- The switching proposition for a character with shifts `S` and `T`: the left side at `(S, T)`
equals the sum of the right summands at the combined shift `S + T(W, V)`. -/
theorem switching_character_aggregate_translated
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (Y : W →ₗ[K] V)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T
        (traceChar ψ Y) =
      ∑ V₃ : switchingVIndex V₁ V₂,
        ∑ W₃ : switchingWIndex W₁ W₂,
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃
            (S + compositionLiftTranslation V₁ W₁ T) (traceChar ψ Y) := by
  classical
  let R : V →ₗ[K] W := S + compositionLiftTranslation V₁ W₁ T
  have hleft := switchingLeftTerm_traceChar_scaled ψ hψ V₁ W₁ V₂ W₂
    X hV₁ hW₁ hV hW Y S T
  have hzero := switching_character_aggregate ψ hψ V₁ W₁ V₂ W₂
    X hV₁ hW₁ hV hW Y
  rw [hleft, hzero]
  have hright :
      (∑ V₃ : switchingVIndex V₁ V₂,
        ∑ W₃ : switchingWIndex W₁ W₂,
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R
            (traceChar ψ Y)) =
        ∑ V₃ : switchingVIndex V₁ V₂,
          ∑ W₃ : switchingWIndex W₁ W₂,
            fun B => traceChar ψ Y R *
              switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ 0
                (traceChar ψ Y) B := by
    apply Finset.sum_congr rfl
    intro V₃ hV₃
    apply Finset.sum_congr rfl
    intro W₃ hW₃
    exact switchingRightTerm_traceChar_scaled ψ hψ V₁ W₁ V₂ W₂
      X hV₁ hW₁ V₃ W₃ R Y
  rw [hright]
  funext B
  simp only [Finset.sum_apply]
  dsimp [R]
  simp_rw [Finset.mul_sum]

lemma switchingLeftTerm_add
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁)
    (g h : (V →ₗ[K] W) → ℂ) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T (g + h) =
      switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T g +
        switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T h := by
  unfold switchingLeftTerm
  dsimp only [compositionTransportFunction]
  have hhybadd : ∀ (u v : ((V ⧸ V₁) →ₗ[K] W₁) → ℂ),
      hybridDerivative ψ hψ (V₂.map V₁.mkQ) (W₂.comap W₁.subtype) T (u + v) =
        hybridDerivative ψ hψ (V₂.map V₁.mkQ) (W₂.comap W₁.subtype) T u +
          hybridDerivative ψ hψ (V₂.map V₁.mkQ) (W₂.comap W₁.subtype) T v := by
    intro u v
    funext A
    simp [hybridDerivative, semanticCoeff, Finset.sum_add_distrib, add_mul]
  have hxadd : ∀ (u v : (V →ₗ[K] W) → ℂ),
      xDerivative ψ hψ X S (u + v) =
        xDerivative ψ hψ X S u + xDerivative ψ hψ X S v := by
    intro u v
    funext A
    simp [xDerivative, semanticCoeff, Finset.sum_add_distrib, add_mul]
  rw [hxadd]
  have hdom :
      (((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) =
        ((V ⧸ V₁) →ₗ[K] W₁)) := by rw [hV₁, hW₁]
  have castAdd (D E : Type _) (heq : D = E) (u v : D → ℂ) :
      cast (congrArg (fun Z => Z → ℂ) heq) (u + v) =
        cast (congrArg (fun Z => Z → ℂ) heq) u +
          cast (congrArg (fun Z => Z → ℂ) heq) v := by
    cases heq
    rfl
  have hc := castAdd _ _ hdom (xDerivative ψ hψ X S g)
    (xDerivative ψ hψ X S h)
  rw [hc, hhybadd]
  rfl

lemma switchingLeftTerm_smul
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁)
    (c : ℂ) (g : (V →ₗ[K] W) → ℂ) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T (c • g) =
      c • switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T g := by
  unfold switchingLeftTerm
  dsimp only [compositionTransportFunction]
  have hhybsmul : ∀ (u : ((V ⧸ V₁) →ₗ[K] W₁) → ℂ),
      hybridDerivative ψ hψ (V₂.map V₁.mkQ) (W₂.comap W₁.subtype) T (c • u) =
        c • hybridDerivative ψ hψ (V₂.map V₁.mkQ) (W₂.comap W₁.subtype) T u := by
    intro u
    funext A
    simp [hybridDerivative, semanticCoeff, Finset.mul_sum, mul_assoc]
  have hxsmul : ∀ (u : (V →ₗ[K] W) → ℂ),
      xDerivative ψ hψ X S (c • u) = c • xDerivative ψ hψ X S u := by
    intro u
    funext A
    simp [xDerivative, semanticCoeff, Finset.mul_sum, mul_assoc]
  rw [hxsmul]
  have hdom :
      (((V ⧸ LinearMap.range X) →ₗ[K] LinearMap.ker X) =
        ((V ⧸ V₁) →ₗ[K] W₁)) := by rw [hV₁, hW₁]
  have castSmul (D E : Type _) (heq : D = E) (c : ℂ) (u : D → ℂ) :
      cast (congrArg (fun Z => Z → ℂ) heq) (c • u) =
        c • cast (congrArg (fun Z => Z → ℂ) heq) u := by
    cases heq
    rfl
  have hc := castSmul _ _ hdom c (xDerivative ψ hψ X S g)
  rw [hc, hhybsmul]
  rfl

lemma switchingRightTerm_add
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂) (W₃ : switchingWIndex W₁ W₂)
    (R : V →ₗ[K] W) (g h : (V →ₗ[K] W) → ℂ) :
    switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R (g + h) =
      switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R g +
        switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R h := by
  let Z := switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃
  have hhybadd : ∀ (u v : (V →ₗ[K] W) → ℂ),
      hybridDerivative ψ hψ V₃.1 W₃.1 R (u + v) =
        hybridDerivative ψ hψ V₃.1 W₃.1 R u +
          hybridDerivative ψ hψ V₃.1 W₃.1 R v := by
    intro u v
    funext A
    simp [hybridDerivative, semanticCoeff, Finset.sum_add_distrib, add_mul]
  have hxadd : ∀ (u v : ((V ⧸ V₃.1) →ₗ[K] W₃.1) → ℂ),
      xDerivative ψ hψ Z.1 0 (u + v) =
        xDerivative ψ hψ Z.1 0 u + xDerivative ψ hψ Z.1 0 v := by
    intro u v
    funext A
    simp [xDerivative, semanticCoeff, Finset.sum_add_distrib, add_mul]
  unfold switchingRightTerm
  change restrictionTripleTerm ψ hψ V₂ W₂ V₃.1 W₃.1 V₃.2.1 W₃.2.1 Z R (g + h) = _
  exact (by
    unfold restrictionTripleTerm
    dsimp only [compositionTransportFunction]
    rw [hhybadd, hxadd]
    have hdom :
        (((V ⧸ V₃.1) ⧸ LinearMap.range Z.1) →ₗ[K] LinearMap.ker Z.1) =
          (((V ⧸ V₃.1) ⧸ V₂.map V₃.1.mkQ) →ₗ[K] W₂.comap W₃.1.subtype) := by
      rw [Z.property.1, Z.property.2]
    have castAdd (D E : Type _) (heq : D = E) (u v : D → ℂ) :
        cast (congrArg (fun Q => Q → ℂ) heq) (u + v) =
          cast (congrArg (fun Q => Q → ℂ) heq) u +
            cast (congrArg (fun Q => Q → ℂ) heq) v := by
      cases heq
      rfl
    rw [castAdd _ _ hdom]
    rfl)

lemma switchingRightTerm_smul
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (V₃ : switchingVIndex V₁ V₂) (W₃ : switchingWIndex W₁ W₂)
    (R : V →ₗ[K] W) (c : ℂ) (g : (V →ₗ[K] W) → ℂ) :
    switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R (c • g) =
      c • switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R g := by
  let Z := switchingRestrictedMap V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃
  have hhybsmul : ∀ (u : (V →ₗ[K] W) → ℂ),
      hybridDerivative ψ hψ V₃.1 W₃.1 R (c • u) =
        c • hybridDerivative ψ hψ V₃.1 W₃.1 R u := by
    intro u
    funext A
    simp [hybridDerivative, semanticCoeff, Finset.mul_sum, mul_assoc]
  have hxsmul : ∀ (u : ((V ⧸ V₃.1) →ₗ[K] W₃.1) → ℂ),
      xDerivative ψ hψ Z.1 0 (c • u) = c • xDerivative ψ hψ Z.1 0 u := by
    intro u
    funext A
    simp [xDerivative, semanticCoeff, Finset.mul_sum, mul_assoc]
  unfold switchingRightTerm
  change restrictionTripleTerm ψ hψ V₂ W₂ V₃.1 W₃.1 V₃.2.1 W₃.2.1 Z R (c • g) = _
  exact (by
    unfold restrictionTripleTerm
    dsimp only [compositionTransportFunction]
    rw [hhybsmul, hxsmul]
    have hdom :
        (((V ⧸ V₃.1) ⧸ LinearMap.range Z.1) →ₗ[K] LinearMap.ker Z.1) =
          (((V ⧸ V₃.1) ⧸ V₂.map V₃.1.mkQ) →ₗ[K] W₂.comap W₃.1.subtype) := by
      rw [Z.property.1, Z.property.2]
    have castSmul (D E : Type _) (heq : D = E) (c : ℂ) (u : D → ℂ) :
        cast (congrArg (fun Q => Q → ℂ) heq) (c • u) =
          c • cast (congrArg (fun Q => Q → ℂ) heq) u := by
      cases heq
      rfl
    rw [castSmul _ _ hdom]
    rfl)

/-- The switching proposition of EKL §3, part 2: for every `f`,
`D_{V₂/V₁, W₂, T} (D_{X, S} f) = ∑_{V₃ ∈ 𝓕₁, W₃ ∈ 𝓕₂} D_{X(W₃, V/V₃)} (D_{V₃, W₃, S + T(W, V)} f)`.
It follows from the character case by linearity of both sides in `f`. -/
theorem switching_derivative_translated
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁)
    (f : (V →ₗ[K] W) → ℂ) :
    switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T f =
      ∑ V₃ : switchingVIndex V₁ V₂,
        ∑ W₃ : switchingWIndex W₁ W₂,
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃
            (S + compositionLiftTranslation V₁ W₁ T) f := by
  classical
  let R : V →ₗ[K] W := S + compositionLiftTranslation V₁ W₁ T
  let lhsOp : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ]
      (((V ⧸ V₂) →ₗ[K] W₂) → ℂ) :=
    { toFun := switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T
      map_add' := switchingLeftTerm_add ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ hV hW S T
      map_smul' := switchingLeftTerm_smul ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ hV hW S T }
  let rhsOp : ((V →ₗ[K] W) → ℂ) →ₗ[ℂ]
      (((V ⧸ V₂) →ₗ[K] W₂) → ℂ) :=
    { toFun := fun g =>
        ∑ V₃ : switchingVIndex V₁ V₂,
          ∑ W₃ : switchingWIndex W₁ W₂,
            switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃ R g
      map_add' := by
        intro g h
        simp_rw [switchingRightTerm_add]
        simp only [Finset.sum_add_distrib]
      map_smul' := by
        intro c g
        simp_rw [switchingRightTerm_smul]
        simp only [Finset.smul_sum, RingHom.id_apply] }
  have hchar (Y : W →ₗ[K] V) : lhsOp (traceChar ψ Y) = rhsOp (traceChar ψ Y) := by
    change switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T
        (traceChar ψ Y) =
      ∑ V₃ : switchingVIndex V₁ V₂,
        ∑ W₃ : switchingWIndex W₁ W₂,
          switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁ V₃ W₃
            (S + compositionLiftTranslation V₁ W₁ T) (traceChar ψ Y)
    exact switching_character_aggregate_translated ψ hψ V₁ W₁ V₂ W₂
      X hV₁ hW₁ hV hW Y S T
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hop : lhsOp = rhsOp := by
    apply b.ext
    intro Y
    rw [traceCharBasis_apply]
    exact hchar Y
  exact LinearMap.congr_fun hop f

end Grassmann.EKL
