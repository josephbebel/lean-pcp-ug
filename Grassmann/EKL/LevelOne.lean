import Grassmann.EKL.LevelDAssembly

noncomputable section

/-!
# The level-one inequality with sharper constants

The case `d = 1` of the level-`d` inequality of Ellis–Kindler–Lifshitz, *An analogue of Bonami's
lemma for functions on spaces of linear maps* (EKL, Corollary 68), with explicit constants: for
Boolean `(1, ε)`-restriction global `f`, `‖f^{=1}‖₂² ≤ q¹⁴ ε^{1/4} ‖f‖₂²` (`levelOne_inequality`),
compared with `q³⁰` from `levelD_inequality`. The improvement comes from a direct degree-one form of
the conditional hypercontractive inequality (`after_restricting_degree_one_le`), which gives
`‖(f^{=1})²‖₂² ≤ q⁵⁴ ε ‖f‖₂²` (`levelOne_semantic_fourth_moment_le`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance levelOneFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance levelOneFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance levelOneFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance levelOneFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance levelOneFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance levelOneFiniteSubmodule (Q : Submodule K W) : Finite Q :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance levelOneFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance levelOneFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance levelOneFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance levelOneFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance levelOneFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance levelOneFintypeMap (P : Submodule K V) (Q : Submodule K W) :
  Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance levelOneFiniteNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Finite (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
local instance levelOneFintypeNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Fintype (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Fintype.ofFinite _
local instance levelOneFiniteQuotGeneric {E : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    (P : Submodule K E) : Finite (E ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

local instance levelOneFiniteMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
    Finite ((E ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (E ⧸ P) →ₗ[K] Q => (f : (E ⧸ P) → Q))
    DFunLike.coe_injective

local instance levelOneFintypeMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
  Fintype ((E ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- If `f` has only its rank-zero Fourier coefficient (so `f` is constant), then
`‖f²‖₂² = (‖f‖₂²)²`. -/
theorem l2NormSq_mul_self_of_degree_zero
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (hdeg : ∀ Y : W →ₗ[K] V, 0 < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ f Y = 0) :
    l2NormSq (fun A => f A * f A) = (l2NormSq f)^2 := by
  classical
  have hconst : f = fun _ => semanticCoeff ψ hψ f 0 := by
    let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
    calc
      f = ∑ Y, (b.repr f) Y • b Y := (b.sum_repr f).symm
      _ = (b.repr f) 0 • b 0 := by
        apply Finset.sum_eq_single 0
        · intro Y hY hne
          have hpos : 0 < Module.finrank K (LinearMap.range Y) := by
            apply Nat.pos_of_ne_zero
            intro hz
            exact hne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
          change semanticCoeff ψ hψ f Y • b Y = 0
          rw [hdeg Y hpos, zero_smul]
        · simp
      _ = fun _ => semanticCoeff ψ hψ f 0 := by
        funext A
        simp [b, traceCharBasis_apply, traceChar, semanticCoeff]
  rw [hconst]
  have hc : (Fintype.card (V →ₗ[K] W) : ℝ) ≠ 0 := by positivity
  simp [l2NormSq, mul_pow, hc]
  ring

/-- If `f` has degree at most `d`, then every hybrid derivative `D_{P,Q,T} f` has degree at most
`d`: its Fourier coefficients vanish at frequencies of rank greater than `d`. -/
theorem semanticCoeff_hybridDerivative_degree_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V, d < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ f Y = 0)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (Y : Q →ₗ[K] (V ⧸ P)) (hY : d < Module.finrank K (LinearMap.range Y)) :
    semanticCoeff ψ hψ (hybridDerivative ψ hψ P Q T f) Y = 0 := by
  let n := Module.finrank K (LinearMap.range Y)
  let s := Module.finrank K P + (Module.finrank K W - Module.finrank K Q)
  have hlevel : semanticLevel ψ hψ (n+s) f = 0 := by
    funext A
    unfold semanticLevel
    apply Finset.sum_eq_zero
    intro Z hZ
    have hz := (Finset.mem_filter.mp hZ).2
    rw [hdeg Z]
    · simp
    · omega
  have hshift := hybridDerivative_degree_shift ψ hψ f P Q T n
  have hzero : semanticLevel ψ hψ n (hybridDerivative ψ hψ P Q T f) = 0 := by
    rw [← hshift]
    change hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ (n+s) f) = 0
    rw [hlevel]
    funext A
    simp [hybridDerivative, semanticCoeff]
  have hc := congrArg (fun g => semanticCoeff ψ hψ g Y) hzero
  rw [semanticCoeff_semanticLevel] at hc
  simpa [n, semanticCoeff] using hc

/-- The conditional hypercontractive inequality for `f` of degree at most one:
`(1/162) ‖f²‖₂² ≤ q⁶ (‖f‖₂²)² + 2 q³² ∑_{P, Q} 𝔼_T (‖D_{P,Q,T} f‖₂²)²`. -/
theorem after_restricting_degree_one_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (hdeg : ∀ Y : W →ₗ[K] V, 1 < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ f Y = 0) :
    (1/162 : ℝ)*l2NormSq (fun A => f A*f A) ≤
      (Nat.card K : ℝ)^6*(l2NormSq f)^2 +
      2*(Nat.card K : ℝ)^32*
        (∑ P : Submodule K V, ∑ Q : Submodule K W,
          (∑ T : V →ₗ[K] W, (l2NormSq (hybridDerivative ψ hψ P Q T f))^2) /
            (Fintype.card (V →ₗ[K] W) : ℝ)) := by
  classical
  let q : ℝ := Nat.card K
  let N : ℝ := Fintype.card (V →ₗ[K] W)
  let size (P : Submodule K V) (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P)) :=
    Module.finrank K P + (Module.finrank K W - Module.finrank K Q) +
      Module.finrank K (LinearMap.range X)
  let D (P : Submodule K V) (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P))
      (T : V →ₗ[K] W) :=
    xDerivative ψ hψ X 0 (hybridDerivative ψ hψ P Q T f)
  have hq2 : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card K))
  have hqpos : 0 < q := by linarith
  have hqone : 1 ≤ q := by linarith
  have hpoint (P : Submodule K V) (Q : Submodule K W)
      (X : Q →ₗ[K] (V ⧸ P)) (T : V →ₗ[K] W) :
      (if 0 < size P Q X then
        q^(24*size P Q X)*l2NormSq (fun A => D P Q X T A*D P Q X T A) else 0) ≤
      q^32*q^(-(8*Module.finrank K (LinearMap.range X) : ℤ))*
        (l2NormSq (D P Q X T))^2 := by
    by_cases hs : 0 < size P Q X
    · rw [if_pos hs]
      by_cases ht : size P Q X ≤ 1
      · have hsone : size P Q X = 1 := by omega
        have hzero : ∀ Z, 0 < Module.finrank K (LinearMap.range Z) →
            semanticCoeff ψ hψ (D P Q X T) Z = 0 := by
          intro Z hZ
          exact xDerivative_hybrid_degree_cutoff ψ hψ P Q X T f 1 hdeg Z (by
            dsimp [size] at hsone
            omega)
        have he := l2NormSq_mul_self_of_degree_zero ψ hψ (D P Q X T) hzero
        rw [he, hsone]
        have hk : Module.finrank K (LinearMap.range X) ≤ 1 := by
          dsimp [size] at ht
          omega
        have hw : q^24 ≤ q^32*q^(-(8*Module.finrank K (LinearMap.range X) : ℤ)) := by
          calc
            q^24 = q^32*q^(-(8 : ℤ)) := by
              rw [← zpow_natCast q 24, ← zpow_natCast q 32,
                ← zpow_add₀ (ne_of_gt hqpos)]
              norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (zpow_le_zpow_right₀ hqone (by
                have hk' : (Module.finrank K (LinearMap.range X) : ℤ) ≤ 1 := by exact_mod_cast hk
                omega)) (by positivity)
        exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      · have hz : D P Q X T = 0 := by
          exact xDerivative_hybrid_low_degree ψ hψ P Q X T f 1 hdeg (by
            dsimp [size] at ht
            omega)
        simp [hz, l2NormSq]
    · rw [if_neg hs]
      positivity
  have hpair (P : Submodule K V) (Q : Submodule K W) :
      (∑ X : Q →ₗ[K] (V ⧸ P),
        if 0 < size P Q X then
          q^(24*size P Q X)*
            ((∑ T : V →ₗ[K] W, l2NormSq (fun A => D P Q X T A*D P Q X T A))/N)
        else 0) ≤
      2*q^32*((∑ T : V →ₗ[K] W,
        (l2NormSq (hybridDerivative ψ hψ P Q T f))^2)/N) := by
    have hX (T : V →ₗ[K] W) :
        (∑ X : Q →ₗ[K] (V ⧸ P),
          q^(-(8*Module.finrank K (LinearMap.range X) : ℤ))*
            (l2NormSq (D P Q X T))^2) ≤
        2*(l2NormSq (hybridDerivative ψ hψ P Q T f))^2 := by
      simpa only [q, D, Nat.cast_one, mul_one, one_mul] using
        xDerivative_weighted_fourth_moment_le ψ hψ
          (hybridDerivative ψ hψ P Q T f) 1
          (fun Y hY => semanticCoeff_hybridDerivative_degree_le ψ hψ f 1 hdeg P Q T Y hY)
    calc
      _ ≤ ∑ X : Q →ₗ[K] (V ⧸ P),
          (∑ T : V →ₗ[K] W,
            q^32*q^(-(8*Module.finrank K (LinearMap.range X) : ℤ))*
              (l2NormSq (D P Q X T))^2)/N := by
        apply Finset.sum_le_sum
        intro X hXmem
        have he :
            (if 0 < size P Q X then
              q^(24*size P Q X)*
                ((∑ T : V →ₗ[K] W, l2NormSq (fun A => D P Q X T A*D P Q X T A))/N)
            else 0) =
            (∑ T : V →ₗ[K] W,
              if 0 < size P Q X then
                q^(24*size P Q X)*l2NormSq (fun A => D P Q X T A*D P Q X T A)
              else 0)/N := by
          by_cases hs : 0 < size P Q X
          · simp only [if_pos hs]
            rw [← Finset.mul_sum]
            ring
          · simp [hs]
        rw [he]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum (fun T _ => hpoint P Q X T)) (by positivity)
      _ = q^32*((∑ T : V →ₗ[K] W,
          ∑ X : Q →ₗ[K] (V ⧸ P),
            q^(-(8*Module.finrank K (LinearMap.range X) : ℤ))*
              (l2NormSq (D P Q X T))^2)/N) := by
        rw [← Finset.sum_div, Finset.sum_comm]
        simp only [mul_assoc, ← Finset.mul_sum, mul_div_assoc]
      _ ≤ q^32*((∑ T : V →ₗ[K] W,
          2*(l2NormSq (hybridDerivative ψ hψ P Q T f))^2)/N) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun T _ => hX T)) (by positivity))
          (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hr := after_restricting_fourth_moment_bound ψ hψ f 1 hdeg
  simp only [one_pow, mul_one, Submodule.finrank_quotient] at hr
  refine hr.trans (add_le_add le_rfl ?_)
  change (∑ P : Submodule K V, ∑ Q : Submodule K W, _) ≤ _
  calc
    _ ≤ ∑ P : Submodule K V, ∑ Q : Submodule K W,
        2*q^32*((∑ T : V →ₗ[K] W,
          (l2NormSq (hybridDerivative ψ hψ P Q T f))^2)/N) :=
      Finset.sum_le_sum (fun P _ => Finset.sum_le_sum (fun Q _ => hpair P Q))
    _ = _ := by simp only [Finset.mul_sum, q, N]

/-- For `(1, ε)`-restriction global `f`, the level-one part satisfies
`‖(f^{=1})²‖₂² ≤ q⁵⁴ ε ‖f‖₂²`. -/
theorem levelOne_semantic_fourth_moment_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (ε : ℝ) (hglobal : IsRestrictionGlobalSem 1 ε f) :
    l2NormSq (fun A => semanticLevel ψ hψ 1 f A * semanticLevel ψ hψ 1 f A) ≤
      (Nat.card K : ℝ)^54*ε*l2NormSq f := by
  classical
  let q : ℝ := Nat.card K
  let g := semanticLevel ψ hψ 1 f
  let H : ℝ := ∑ P : Submodule K V, ∑ Q : Submodule K W,
    (∑ T : V →ₗ[K] W, (l2NormSq (hybridDerivative ψ hψ P Q T g))^2) /
      (Fintype.card (V →ₗ[K] W) : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card K))
  have hqone : 1 ≤ q := by linarith
  have hdeg : ∀ Y : W →ₗ[K] V, 1 < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ g Y = 0 := by
    intro Y hY
    dsimp [g]
    rw [semanticCoeff_semanticLevel]
    simp [Nat.ne_of_gt hY]
  have hpre : (1/162 : ℝ)*l2NormSq (fun A => g A*g A) ≤
      q^6*(l2NormSq g)^2+2*q^32*H :=
    after_restricting_degree_one_le ψ hψ g hdeg
  have h13 : H ≤ q^13*ε*l2NormSq g := by
    simpa only [H, q, g, pow_one, mul_one, one_pow] using
      levelD_semantic_derivative_sum_le ψ hψ f 1 ε hglobal
  have hnorm : l2NormSq g ≤ l2NormSq f := semanticLevel_l2NormSq_le ψ hψ 1 f
  have hnormε : l2NormSq f ≤ ε := by
    have hh := hglobal ⊥ ⊤ 0 (by simp)
    simpa only [restrictFunction_bot_top_l2NormSq_eq] using hh
  have hn : 0 ≤ l2NormSq g := by unfold l2NormSq; positivity
  have hε : 0 ≤ ε := by
    exact (show 0 ≤ l2NormSq f by unfold l2NormSq; positivity).trans hnormε
  have hsquare : (l2NormSq g)^2 ≤ ε*l2NormSq g := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hnorm.trans hnormε) hn
  have hraw : l2NormSq (fun A => g A*g A) ≤
      (162*q^6+324*q^45)*ε*l2NormSq g := by
    calc
      _ ≤ 162*(q^6*(l2NormSq g)^2+2*q^32*H) := by linarith only [hpre]
      _ ≤ 162*(q^6*(ε*l2NormSq g)+2*q^32*(q^13*ε*l2NormSq g)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hsquare (by positivity))
            (mul_le_mul_of_nonneg_left h13 (by positivity))) (by norm_num)
      _ = _ := by
        have he : q^45 = q^32*q^13 := by rw [← pow_add]
        rw [he]
        ring
  have hpow9 : (486 : ℝ) ≤ q^9 :=
    (show (486 : ℝ) ≤ (2 : ℝ)^9 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hq2 9)
  have hfac : 162*q^6+324*q^45 ≤ q^54 := by
    have hp : q^6 ≤ q^45 := pow_le_pow_right₀ hqone (by norm_num)
    calc
      _ ≤ 486*q^45 := by nlinarith only [hp]
      _ ≤ q^9*q^45 := mul_le_mul_of_nonneg_right hpow9 (by positivity)
      _ = _ := by rw [← pow_add]
  calc
    _ ≤ (162*q^6+324*q^45)*ε*l2NormSq g := hraw
    _ ≤ q^54*ε*l2NormSq g :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfac hε) hn
    _ ≤ q^54*ε*l2NormSq f :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)

end Grassmann.EKL

namespace Grassmann.EKL

/-- The level-one inequality: if `f : Bil K n m → {0, 1}` is `(1, ε)`-restriction global and `ψ`
is a nontrivial additive character of `K`, then `‖f^{=1}‖₂² ≤ q¹⁴ ε^{1/4} ‖f‖₂²`, where
`q = |K|`. -/
theorem levelOne_inequality :
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : AddChar K ℂ), ψ ≠ 1 →
      ∀ (n m : ℕ) (ε : ℝ) (f : Bil K n m → ℝ), (∀ X, f X = 0 ∨ f X = 1) →
        IsRestrictionGlobal 1 ε f →
        mom 2 (levelPart ψ 1 fun X => (f X : ℂ)) ≤
          (Fintype.card K : ℝ)^14*ε^((1 : ℝ)/4)*
            mom 2 (fun X => (f X : ℂ)) := by
  intro K _ _ _ ψ hψ n m ε f hf hglobal
  letI : Finite ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) :=
    Finite.of_surjective (⊥ : Submodule K (Fin m → K)).mkQ
      (⊥ : Submodule K (Fin m → K)).mkQ_surjective
  letI : Fintype ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) := Fintype.ofFinite _
  letI : Finite (((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →ₗ[K]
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
  have hsem := levelOne_semantic_fourth_moment_le ψ hψ G ε hglobalSem
  let H : Bil K n m → ℂ := levelPart ψ 1 F
  have hleftfun :
      (fun A => semanticLevel ψ hψ 1 G A * semanticLevel ψ hψ 1 G A) =
        (fun L => H (LinearMap.toMatrix' L) * H (LinearMap.toMatrix' L)) := by
    funext L
    have hm := matrix_semanticLevel_eq_levelPart ψ hψ 1 F (LinearMap.toMatrix' L)
    simpa [G, H, F] using congrArg (fun z : ℂ => z * z) hm
  have hsem' : mom 4 H ≤
      (Nat.card K : ℝ) ^ (54) * ε * mom 2 F := by
    rw [← matrix_l4NormSq_eq_mom4 H, ← hleftfun,
      ← matrix_l2NormSq_eq_mom2 F]
    exact hsem
  have hholder := levelD_boolean_projection_holder ψ hψ 1 f hf
  have hμ : 0 ≤ mom 2 F := by unfold mom avgOn; positivity
  have hε : 0 ≤ ε := by
    have h := hglobalSem ⊥ ⊤ 0 (by simp)
    exact (show 0 ≤ l2NormSq (restrictFunction ⊥ ⊤ 0 G) by
      unfold l2NormSq
      positivity).trans h
  have hbase : (mom 2 H)^4 ≤
      (Nat.card K : ℝ) ^ (54) * ε * (mom 2 F)^4 := by
    calc
      (mom 2 H)^4 ≤ mom 4 H * (mom 2 F)^3 := hholder
      _ ≤ ((Nat.card K : ℝ) ^ (54) * ε * mom 2 F) *
          (mom 2 F)^3 := mul_le_mul_of_nonneg_right hsem' (by positivity)
      _ = (Nat.card K : ℝ) ^ (54) * ε * (mom 2 F)^4 := by ring
  have hscalar : mom 2 H ≤
      (Nat.card K : ℝ) ^ (14) * ε ^ ((1 : ℝ) / 4) * mom 2 F := by
    have hq : 1 ≤ (Nat.card K : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
        (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
    have h := (show 0 ≤ mom 2 H by unfold mom avgOn; positivity)
    have he : (ε ^ ((1 : ℝ) / 4)) ^ 4 = ε := by
      rw [one_div]
      exact Real.rpow_inv_natCast_pow hε (by norm_num : (4 : ℕ) ≠ 0)
    apply (pow_le_pow_iff_left₀ h (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
    calc
      (mom 2 H)^4 ≤ (Nat.card K : ℝ) ^ (54) * ε * (mom 2 F)^4 := hbase
      _ ≤ (Nat.card K : ℝ) ^ ((14) * 4) * ε * (mom 2 F)^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hε
        exact pow_le_pow_right₀ hq (by omega)
      _ = ((Nat.card K : ℝ) ^ (14) * ε ^ ((1 : ℝ) / 4) * mom 2 F)^4 := by
        rw [mul_pow, mul_pow, he, ← pow_mul]
  simpa [H, F] using hscalar

end Grassmann.EKL
