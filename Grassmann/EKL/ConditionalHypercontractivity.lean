import Grassmann.EKL.AfterRestricting
import Grassmann.EKL.Switching.Reindex
import Grassmann.EKL.Derivative.Technical

/-!
# Conditional hypercontractivity

This file proves `conditional_hypercontractivity`, the conditional hypercontractive estimate of
Ellis–Kindler–Lifshitz (EKL), *An analogue of Bonami's Lemma for functions on spaces of linear
maps, and 2-2 Games*: for `f` on `𝓛(V, W)` of degree at most `d`, the squared `L²` norm of `f²`
is at most `q^{100 d²}` times the sum, over pairs of subspaces `P ≤ V`, `Q ≤ W`, of the averaged
fourth powers of the `L²` norms of the hybrid derivatives `hybridDerivative ψ hψ P Q T f`. The
proof is by strong induction on `d`, using `after_restricting_fourth_moment_bound`. The estimate is
used in the level-`d` spectral estimate.
-/

noncomputable section

namespace Grassmann.EKL

open scoped BigOperators Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance conditionalFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance conditionalFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance conditionalFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance conditionalFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance conditionalFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance conditionalFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun Q : Submodule K W => (Q : Set W)) SetLike.coe_injective
local instance conditionalFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance conditionalFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance conditionalFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance conditionalFiniteSubmodule (Q : Submodule K W) : Finite Q :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance conditionalFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance conditionalFintypeMap (P : Submodule K V) (Q : Submodule K W) :
    Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance conditionalFiniteQuotGeneric {E : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    (P : Submodule K E) : Finite (E ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance conditionalFiniteNativeMap (P : Submodule K V)
    (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P)) :
    Finite (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Finite.of_injective (fun g => (g : _ → _)) DFunLike.coe_injective
local instance conditionalFintypeNativeMap (P : Submodule K V)
    (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P)) :
    Fintype (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Fintype.ofFinite _

/-- **EKL's conditional hypercontractive estimate.**  If every trace-character coefficient
`semanticCoeff ψ hψ f Y` with `rank Y > d` vanishes, then
`‖f²‖₂² ≤ q^{100 d²} · ∑_{P ≤ V} ∑_{Q ≤ W} E_T ‖hybridDerivative ψ hψ P Q T f‖₂⁴`, where
`q = |K|`. The ambient spaces `V`, `W` are arbitrary, so that the estimate applies to the quotient
and kernel spaces appearing in the induction. -/
theorem conditional_hypercontractivity
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) →
        semanticCoeff ψ hψ f Y = 0) :
    l2NormSq (fun A => f A * f A) ≤
      (Nat.card K : ℝ) ^ (100 * d ^ 2) *
        ∑ P : Submodule K V, ∑ Q : Submodule K W,
          (∑ T : V →ₗ[K] W,
            (l2NormSq (hybridDerivative ψ hψ P Q T f)) ^ 2) /
            (Fintype.card (V →ₗ[K] W) : ℝ) := by
  induction d using Nat.strong_induction_on generalizing V W with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d
      have hconst : f = fun _ => semanticCoeff ψ hψ f 0 := by
        classical
        let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
        calc
          f = ∑ Y, (b.repr f) Y • b Y := (b.sum_repr f).symm
          _ = (b.repr f) 0 • b 0 := by
            apply Finset.sum_eq_single 0
            · intro Y hY hne
              have hpos : 0 < Module.finrank K (LinearMap.range Y) := by
                apply Nat.pos_of_ne_zero
                intro hz
                exact hne (LinearMap.range_eq_bot.mp
                  (Submodule.finrank_eq_zero.mp hz))
              change semanticCoeff ψ hψ f Y • b Y = 0
              rw [hdeg Y hpos, zero_smul]
            · simp
          _ = fun _ => semanticCoeff ψ hψ f 0 := by
            funext A
            simp [b, traceCharBasis_apply, traceChar, semanticCoeff]
      have hbase : (l2NormSq f) ^ 2 ≤
          ∑ P : Submodule K V, ∑ Q : Submodule K W,
            (∑ T : V →ₗ[K] W,
              (l2NormSq (hybridDerivative ψ hψ P Q T f)) ^ 2) /
              (Fintype.card (V →ₗ[K] W) : ℝ) := by
        exact (by
          have hnonneg (P : Submodule K V) (Q : Submodule K W) :
              0 ≤ (∑ T : V →ₗ[K] W,
                (l2NormSq (hybridDerivative ψ hψ P Q T f)) ^ 2) /
                (Fintype.card (V →ₗ[K] W) : ℝ) := by positivity
          calc
            (l2NormSq f) ^ 2 =
                (∑ T : V →ₗ[K] W,
                  (l2NormSq (hybridDerivative ψ hψ (⊥ : Submodule K V)
                    (⊤ : Submodule K W) T f)) ^ 2) /
                  (Fintype.card (V →ₗ[K] W) : ℝ) := by
              simp only [hybridDerivative_order_zero_eq_restrict,
                restrictFunction_bot_top_l2NormSq_eq]
              simp
            _ ≤ ∑ Q : Submodule K W,
                (∑ T : V →ₗ[K] W,
                  (l2NormSq (hybridDerivative ψ hψ (⊥ : Submodule K V)
                    Q T f)) ^ 2) /
                  (Fintype.card (V →ₗ[K] W) : ℝ) :=
              Finset.single_le_sum (fun Q _ => hnonneg ⊥ Q) (by simp)
            _ ≤ _ := Finset.single_le_sum
              (fun P _ => Finset.sum_nonneg (fun Q _ => hnonneg P Q)) (by simp))
      rw [hconst] at hbase ⊢
      let c : ℂ := semanticCoeff ψ hψ f 0
      have hfour : l2NormSq (fun _ : (V →ₗ[K] W) => c * c) =
          (l2NormSq (fun _ : (V →ₗ[K] W) => c)) ^ 2 := by
        have hc : (Fintype.card (V →ₗ[K] W) : ℝ) ≠ 0 := by positivity
        simp [l2NormSq, mul_pow, hc]
        ring
      change l2NormSq (fun _ : (V →ₗ[K] W) => c * c) ≤ _
      rw [hfour]
      simpa using hbase
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hrestrict := after_restricting_fourth_moment_bound ψ hψ f d hdeg
      have haggregate :
          (∑ V₂ : Submodule K V, ∑ W₂ : Submodule K W,
            ∑ X : W₂ →ₗ[K] (V ⧸ V₂),
              if 0 < Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
                  Module.finrank K (LinearMap.range X) then
                (Nat.card K : ℝ) ^
                    (24 * d * (Module.finrank K V₂ +
                      Module.finrank K (W ⧸ W₂) +
                      Module.finrank K (LinearMap.range X))) *
                  ((∑ T : V →ₗ[K] W,
                    l2NormSq (fun A =>
                      xDerivative ψ hψ X 0
                        (hybridDerivative ψ hψ V₂ W₂ T f) A *
                      xDerivative ψ hψ X 0
                        (hybridDerivative ψ hψ V₂ W₂ T f) A)) /
                    (Fintype.card (V →ₗ[K] W) : ℝ))
              else 0) ≤
          ∑ V₂ : Submodule K V, ∑ W₂ : Submodule K W,
            ∑ X : W₂ →ₗ[K] (V ⧸ V₂),
              if 0 < Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
                    Module.finrank K (LinearMap.range X) ∧
                  Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
                    Module.finrank K (LinearMap.range X) ≤ d then
                (Nat.card K : ℝ) ^
                    (100 * (d - (Module.finrank K V₂ +
                      Module.finrank K (W ⧸ W₂) +
                      Module.finrank K (LinearMap.range X))) ^ 2 +
                      24 * d * (Module.finrank K V₂ +
                        Module.finrank K (W ⧸ W₂) +
                        Module.finrank K (LinearMap.range X)) +
                      6 * d * Module.finrank K (LinearMap.range X)) *
                  ∑ R : {R : Submodule K V // V₂ ≤ R},
                    ∑ S : {S : Submodule K W // S ≤ W₂},
                      if R.1 ⊓ (LinearMap.range X).comap V₂.mkQ = V₂ ∧
                          S.1 ⊔ (LinearMap.ker X).map W₂.subtype = W₂ then
                        nativeSwitchingMass ψ hψ f R.1 S.1
                          ((Submodule.factor R.2).comp
                            (X.comp (Submodule.inclusion S.2)))
                      else 0
              else 0 := by
        apply Finset.sum_le_sum
        intro P hP
        apply Finset.sum_le_sum
        intro Q hQ
        apply Finset.sum_le_sum
        intro X hX
        let s : ℕ := Module.finrank K P + Module.finrank K (W ⧸ Q) +
          Module.finrank K (LinearMap.range X)
        let inner : ℝ :=
          (∑ T : V →ₗ[K] W,
            l2NormSq (fun A =>
              xDerivative ψ hψ X 0
                (hybridDerivative ψ hψ P Q T f) A *
              xDerivative ψ hψ X 0
                (hybridDerivative ψ hψ P Q T f) A)) /
            (Fintype.card (V →ₗ[K] W) : ℝ)
        have hquot : Module.finrank K (W ⧸ Q) + Module.finrank K Q =
            Module.finrank K W := Submodule.finrank_quotient_add_finrank Q
        by_cases hs : 0 < s
        · by_cases hsd : s ≤ d
          · have hs' : 0 < Module.finrank K P +
                (Module.finrank K W - Module.finrank K Q) +
                  Module.finrank K (LinearMap.range X) := by
              simpa only [s, Submodule.finrank_quotient] using hs
            have hsd' : Module.finrank K P +
                (Module.finrank K W - Module.finrank K Q) +
                Module.finrank K (LinearMap.range X) ≤ d := by
              simpa only [s, Submodule.finrank_quotient] using hsd
            have hIH := technical_xDerivative_induction_bound
              (ψ := ψ) (hψ := hψ) (P := P) (Q := Q) (X := X)
              (f := f) (d := d) hdeg hs' hsd' (by
                intro g hcut
                have hi := ih (d - s) (by dsimp [s] at hs hsd; omega) g
                  (by
                    intro Y hY
                    apply hcut Y
                    simpa only [s, Submodule.finrank_quotient] using hY)
                simpa only [s, Submodule.finrank_quotient, Finset.sum_div] using hi)
            have hmul := mul_le_mul_of_nonneg_left hIH (by positivity :
              0 ≤ (Nat.card K : ℝ) ^ (24 * d * s))
            change (if 0 < s then
                (Nat.card K : ℝ) ^ (24 * d * s) * inner else 0) ≤ _
            rw [if_pos hs]
            have hguard :
                0 < Module.finrank K P + Module.finrank K (W ⧸ Q) +
                    Module.finrank K (LinearMap.range X) ∧
                  Module.finrank K P + Module.finrank K (W ⧸ Q) +
                    Module.finrank K (LinearMap.range X) ≤ d := by
              exact ⟨hs, hsd⟩
            rw [if_pos hguard]
            dsimp [inner, nativeSwitchingMass] at hmul ⊢
            calc
              _ ≤ (Nat.card K : ℝ) ^ (24 * d * s) *
                  ((Nat.card K : ℝ) ^
                    (100 * (d - (Module.finrank K P +
                      (Module.finrank K W - Module.finrank K Q) +
                      Module.finrank K (LinearMap.range X)) ) ^ 2 +
                      6 * d * Module.finrank K (LinearMap.range X)) *
                    ∑ R : {R : Submodule K V // P ≤ R},
                      ∑ S : {S : Submodule K W // S ≤ Q},
                        if R.1 ⊓ (LinearMap.range X).comap P.mkQ = P ∧
                            S.1 ⊔ (LinearMap.ker X).map Q.subtype = Q then
                          (∑ T : V →ₗ[K] W,
                            (l2NormSq (xDerivative ψ hψ
                              ((Submodule.factor R.2).comp
                                (X.comp (Submodule.inclusion S.2))) 0
                              (hybridDerivative ψ hψ R.1 S.1 T f))) ^ 2) /
                            (Fintype.card (V →ₗ[K] W) : ℝ)
                        else 0) := hmul
              _ = _ := by
                have hdim : Module.finrank K W - Module.finrank K Q =
                    Module.finrank K (W ⧸ Q) := by
                  omega
                simp only [s, hdim, pow_add]
                ring
          · have hzero : ∀ T : V →ₗ[K] W,
              xDerivative ψ hψ X 0
                  (hybridDerivative ψ hψ P Q T f) = 0 := by
              intro T
              exact xDerivative_hybrid_low_degree ψ hψ P Q X T f d hdeg (by
                have hlt : d < s := Nat.lt_of_not_ge hsd
                dsimp [s] at hlt ⊢
                omega)
            change (if 0 < s then
                (Nat.card K : ℝ) ^ (24 * d * s) * inner else 0) ≤ _
            rw [if_pos hs]
            dsimp [inner]
            have hguard : ¬ (0 < s ∧ s ≤ d) := by
              intro h
              exact hsd h.2
            have hguard' : ¬ (0 < Module.finrank K P +
                Module.finrank K (W ⧸ Q) + Module.finrank K (LinearMap.range X) ∧
                Module.finrank K P + Module.finrank K (W ⧸ Q) +
                  Module.finrank K (LinearMap.range X) ≤ d) := by
              simpa only [s] using hguard
            rw [if_neg hguard']
            simp [hzero, l2NormSq]
        · change (if 0 < s then
              (Nat.card K : ℝ) ^ (24 * d * s) * inner else 0) ≤ _
          rw [if_neg hs]
          by_cases ht :
              0 < Module.finrank K P + Module.finrank K (W ⧸ Q) +
                  Module.finrank K (LinearMap.range X) ∧
                Module.finrank K P + Module.finrank K (W ⧸ Q) +
                  Module.finrank K (LinearMap.range X) ≤ d
          · rw [if_pos ht]
            apply mul_nonneg
            · positivity
            · apply Finset.sum_nonneg
              intro R hR
              apply Finset.sum_nonneg
              intro S hS
              split
              · exact nativeSwitchingMass_nonneg ψ hψ f R.1 S.1 _
              · positivity
          · rw [if_neg ht]
      have hswitch := after_switching_native_aggregate_le ψ hψ f d hdeg
      have haggfinal :
          (∑ V₂ : Submodule K V, ∑ W₂ : Submodule K W,
            ∑ X : W₂ →ₗ[K] (V ⧸ V₂),
              if 0 < Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
                    Module.finrank K (LinearMap.range X) ∧
                  Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
                    Module.finrank K (LinearMap.range X) ≤ d then
                (Nat.card K : ℝ) ^
                    (100 * (d - (Module.finrank K V₂ +
                      Module.finrank K (W ⧸ W₂) +
                      Module.finrank K (LinearMap.range X))) ^ 2 +
                      24 * d * (Module.finrank K V₂ +
                        Module.finrank K (W ⧸ W₂) +
                        Module.finrank K (LinearMap.range X)) +
                      6 * d * Module.finrank K (LinearMap.range X)) *
                  ∑ R : {R : Submodule K V // V₂ ≤ R},
                    ∑ S : {S : Submodule K W // S ≤ W₂},
                      if R.1 ⊓ (LinearMap.range X).comap V₂.mkQ = V₂ ∧
                          S.1 ⊔ (LinearMap.ker X).map W₂.subtype = W₂ then
                        nativeSwitchingMass ψ hψ f R.1 S.1
                          ((Submodule.factor R.2).comp
                            (X.comp (Submodule.inclusion S.2)))
                      else 0
              else 0) ≤
          2 * (Nat.card K : ℝ) ^ (100 * d ^ 2) *
            (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
            ∑ R : Submodule K V, ∑ S : Submodule K W,
              (∑ T : V →ₗ[K] W,
                (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
                (Fintype.card (V →ₗ[K] W) : ℝ) := by
        exact hswitch
      have hmain : l2NormSq (fun A => f A * f A) ≤
          162 * (Nat.card K : ℝ) ^ (6 * d ^ 2) * (l2NormSq f) ^ 2 +
            324 * ((Nat.card K : ℝ) ^ (100 * d ^ 2) *
              (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
              ∑ R : Submodule K V, ∑ S : Submodule K W,
                (∑ T : V →ₗ[K] W,
                  (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
                  (Fintype.card (V →ₗ[K] W) : ℝ)) := by
        nlinarith [hrestrict, haggregate, haggfinal]
      have hbase : (l2NormSq f) ^ 2 ≤
          ∑ P : Submodule K V, ∑ Q : Submodule K W,
            (∑ T : V →ₗ[K] W,
              (l2NormSq (hybridDerivative ψ hψ P Q T f)) ^ 2) /
              (Fintype.card (V →ₗ[K] W) : ℝ) := by
        exact by
          have hnonneg (P : Submodule K V) (Q : Submodule K W) :
              0 ≤ (∑ T : V →ₗ[K] W,
                (l2NormSq (hybridDerivative ψ hψ P Q T f)) ^ 2) /
                (Fintype.card (V →ₗ[K] W) : ℝ) := by positivity
          calc
            (l2NormSq f) ^ 2 =
                (∑ T : V →ₗ[K] W,
                  (l2NormSq (hybridDerivative ψ hψ (⊥ : Submodule K V)
                    (⊤ : Submodule K W) T f)) ^ 2) /
                  (Fintype.card (V →ₗ[K] W) : ℝ) := by
              simp only [hybridDerivative_order_zero_eq_restrict,
                restrictFunction_bot_top_l2NormSq_eq]
              simp
            _ ≤ ∑ Q : Submodule K W,
                (∑ T : V →ₗ[K] W,
                  (l2NormSq (hybridDerivative ψ hψ (⊥ : Submodule K V)
                    Q T f)) ^ 2) /
                  (Fintype.card (V →ₗ[K] W) : ℝ) :=
              Finset.single_le_sum (fun Q _ => hnonneg ⊥ Q) (by simp)
            _ ≤ _ := Finset.single_le_sum
              (fun P _ => Finset.sum_nonneg (fun Q _ => hnonneg P Q)) (by simp)
      have hq : 2 ≤ (Nat.card K : ℝ) := by
        exact_mod_cast (show 2 ≤ Nat.card K by
          rw [Nat.card_eq_fintype_card]
          have hp : 0 < Fintype.card K := Fintype.card_pos
          by_contra hn
          have hl : Fintype.card K < 2 := Nat.lt_of_not_ge hn
          have he : Fintype.card K = 1 := by omega
          obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp he
          exact zero_ne_one (hx 0 |>.trans (hx 1).symm))
      have habs :
          162 * (Nat.card K : ℝ) ^ (6 * d ^ 2) +
              324 * ((Nat.card K : ℝ) ^ (100 * d ^ 2) *
                (Nat.card K : ℝ) ^ (-(28 * d : ℤ))) ≤
            (Nat.card K : ℝ) ^ (100 * d ^ 2) := by
        have hqpos : 0 < (Nat.card K : ℝ) := by positivity
        have hsmall (n a : ℕ) (ha : a ≤ n) :
            (Nat.card K : ℝ) ^ (-(n : ℤ)) ≤
              (2 : ℝ) ^ (-(a : ℤ)) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
          apply (inv_le_inv₀ (pow_pos hqpos _) (by positivity)).2
          exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha).trans
            (pow_le_pow_left₀ (by norm_num) hq n)
        have h94 := hsmall (94 * d ^ 2) 94
          (Nat.mul_le_mul_left 94 (Nat.one_le_pow 2 d hdpos))
        have h28 := hsmall (28 * d) 28
          (Nat.mul_le_mul_left 28
            (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hdpos)))
        have hfactor : (Nat.card K : ℝ) ^ (6 * d ^ 2) =
            (Nat.card K : ℝ) ^ (100 * d ^ 2) *
              (Nat.card K : ℝ) ^ (-((94 * d ^ 2 : ℕ) : ℤ)) := by
          rw [← zpow_natCast (Nat.card K : ℝ) (6 * d ^ 2),
            ← zpow_natCast (Nat.card K : ℝ) (100 * d ^ 2),
            ← zpow_add₀ (ne_of_gt hqpos)]
          congr 1
          push_cast
          ring
        rw [hfactor]
        have hnorm : (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) =
            (Nat.card K : ℝ) ^ (-((28 * d : ℕ) : ℤ)) := by congr 1
        rw [hnorm]
        have hn : 162 * (2 : ℝ) ^ (-(94 : ℤ)) +
            324 * (2 : ℝ) ^ (-(28 : ℤ)) ≤ 1 := by norm_num
        have hC : 0 ≤ (Nat.card K : ℝ) ^ (100 * d ^ 2) := by positivity
        have hbound : 162 * (Nat.card K : ℝ) ^
              (-((94 * d ^ 2 : ℕ) : ℤ)) +
              324 * (Nat.card K : ℝ) ^ (-((28 * d : ℕ) : ℤ)) ≤ 1 := by
          calc
            _ ≤ 162 * (2 : ℝ) ^ (-(94 : ℤ)) +
                324 * (2 : ℝ) ^ (-(28 : ℤ)) := by
              exact add_le_add (mul_le_mul_of_nonneg_left h94 (by norm_num))
                (mul_le_mul_of_nonneg_left h28 (by norm_num))
            _ ≤ 1 := hn
        have hfinal := mul_le_mul_of_nonneg_left hbound hC
        nlinarith only [hfinal]
      let H : ℝ := ∑ R : Submodule K V, ∑ S : Submodule K W,
        (∑ T : V →ₗ[K] W,
          (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
          (Fintype.card (V →ₗ[K] W) : ℝ)
      have hH : (l2NormSq f) ^ 2 ≤ H := by
        simpa [H] using hbase
      have hHnonneg : 0 ≤ H := by
        dsimp [H]
        positivity
      calc
        l2NormSq (fun A => f A * f A) ≤
            162 * (Nat.card K : ℝ) ^ (6 * d ^ 2) * (l2NormSq f) ^ 2 +
              324 * ((Nat.card K : ℝ) ^ (100 * d ^ 2) *
                (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) * H) := by
          simpa [H] using hmain
        _ ≤ 162 * (Nat.card K : ℝ) ^ (6 * d ^ 2) * H +
              324 * ((Nat.card K : ℝ) ^ (100 * d ^ 2) *
                (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) * H) := by
          gcongr
        _ ≤ (Nat.card K : ℝ) ^ (100 * d ^ 2) * H := by
          nlinarith [habs]
        _ = _ := by simp [H]

end Grassmann.EKL
