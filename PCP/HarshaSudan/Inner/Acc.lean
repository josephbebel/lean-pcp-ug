import PCP.HarshaSudan.Inner.Verifier

/-!
# Harsha–Sudan §4: the inner verifier's acceptance identity `ACC`

This file formalizes the algebraic acceptance identity of §4 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

Claim 13's proof rewrites the `{0,1}`-valued indicator of `V_inner`'s accept event as the sign
expression

> `ACC = (1/4)·(1 + w(u₁∧u₂)z₁ ∏ᵢyᵢ)·(1 + w(v₁∧v₂)z₂ ∏ᵢyᵢ)`,

so that the acceptance probability is `𝔼_ρ[ACC]`, the starting point for the
Fourier-analytic soundness bound. The sign convention is that of the module
`PCP.HarshaSudan.Inner.Verifier`: `false = +1`, `true = -1`.

## Main definitions

* `ySign`, `wSign`, `uSign`, `vSign`, `z₁Sign`, `z₂Sign` — the real `±1` sign values of the
  verifier's queried bits.

## Main results

* `indicator_pair_eq` — the `±1` algebra behind the ACC identity.
* `acceptsIndicator_eq` — **the ACC identity**.
* `acceptanceProb_eq_expect_acc` — `acceptanceProb O = 𝔼_ρ[ACC]`.
-/

namespace PCP.HarshaSudan
section
namespace Inner

open PCP.HarshaSudan Boolean.CubeFourier

noncomputable section

variable {p : ℕ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] {C : (Fin p → 𝒜) → Bool}

/-! ## Sign values of the queried bits -/

/-- `∏_{i=1}^p y_i` as a real sign product (§4). -/
def ySign (O : Oracles C) (ρ : InnerRand C) : ℝ := ∏ i : Fin p, signOf (yBit O ρ i)

/-- `w` as a real sign (§4). -/
def wSign (O : Oracles C) (ρ : InnerRand C) : ℝ := signOf (wBit O ρ)

/-- `u₁ ∧ u₂` as a real sign (§4). -/
def uSign (O : Oracles C) (ρ : InnerRand C) : ℝ := signOf (u₁Bit O ρ && u₂Bit O ρ)

/-- `v₁ ∧ v₂` as a real sign (§4). -/
def vSign (O : Oracles C) (ρ : InnerRand C) : ℝ := signOf (v₁Bit O ρ && v₂Bit O ρ)

/-- `z₁` as a real sign (§4). -/
def z₁Sign (O : Oracles C) (ρ : InnerRand C) : ℝ := signOf (z₁Bit O ρ)

/-- `z₂` as a real sign (§4). -/
def z₂Sign (O : Oracles C) (ρ : InnerRand C) : ℝ := signOf (z₂Bit O ρ)

omit [Fintype 𝒜] [DecidableEq 𝒜] in
theorem ySign_eq_signOf_yProduct (O : Oracles C) (ρ : InnerRand C) :
    ySign O ρ = signOf (yProduct O ρ) := (signOf_yProduct O ρ).symm

/-- `signOf` is injective on `Bool`. -/
private theorem signOf_inj {a b : Bool} (h : signOf a = signOf b) : a = b := by
  cases a <;> cases b <;> simp only [signOf_false, signOf_true] at h <;> first | rfl | norm_num at h

/-- `Bool.xor` equality transports to sign-product equality (the multiplicative reading of
`signOf_xor` together with injectivity of `signOf`). -/
private theorem xor_eq_iff_signOf_mul_eq (a b c d : Bool) :
    Bool.xor a b = Bool.xor c d ↔ signOf a * signOf b = signOf c * signOf d := by
  rw [← signOf_xor, ← signOf_xor]
  exact ⟨fun h => by rw [h], fun h => signOf_inj h⟩

/-! ## The pure `±1` algebra -/

/-- The `{±1}`-algebra behind the ACC identity: the indicator of a pair of sign equalities
`W·Y = U·Z₁` and `W·Y = V·Z₂` factors as `(1/4)(1+WUZ₁Y)(1+WVZ₂Y)`. -/
theorem indicator_pair_eq {W U Z₁ V Z₂ Y : ℝ}
    (hW : W = 1 ∨ W = -1) (hU : U = 1 ∨ U = -1) (hZ₁ : Z₁ = 1 ∨ Z₁ = -1)
    (hV : V = 1 ∨ V = -1) (hZ₂ : Z₂ = 1 ∨ Z₂ = -1) (hY : Y = 1 ∨ Y = -1) :
    (if W * Y = U * Z₁ ∧ W * Y = V * Z₂ then (1 : ℝ) else 0)
      = (1 / 4) * (1 + W * U * Z₁ * Y) * (1 + W * V * Z₂ * Y) := by
  classical
  rcases hW with hW | hW <;> rcases hU with hU | hU <;> rcases hZ₁ with hZ₁ | hZ₁ <;>
    rcases hV with hV | hV <;> rcases hZ₂ with hZ₂ | hZ₂ <;> rcases hY with hY | hY <;>
      subst hW <;> subst hU <;> subst hZ₁ <;> subst hV <;> subst hZ₂ <;> subst hY <;>
        norm_num

/-! ## The ACC identity -/

omit [Fintype 𝒜] [DecidableEq 𝒜] in
open scoped Classical in
/-- **The ACC identity** (§4): the `{0,1}`-valued indicator of `V_inner`'s accept
event equals `(1/4)(1 + w(u₁∧u₂)z₁∏yᵢ)(1 + w(v₁∧v₂)z₂∏yᵢ)`. -/
theorem acceptsIndicator_eq (O : Oracles C) (ρ : InnerRand C) :
    (if accepts O ρ then (1 : ℝ) else 0)
      = (1 / 4) * (1 + wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ)
              * (1 + wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ) := by
  classical
  have hiff : accepts O ρ ↔
      wSign O ρ * ySign O ρ = uSign O ρ * z₁Sign O ρ ∧
        wSign O ρ * ySign O ρ = vSign O ρ * z₂Sign O ρ := by
    unfold accepts wSign uSign vSign z₁Sign z₂Sign
    rw [ySign_eq_signOf_yProduct]
    exact and_congr (xor_eq_iff_signOf_mul_eq _ _ _ _) (xor_eq_iff_signOf_mul_eq _ _ _ _)
  rw [if_congr hiff rfl rfl]
  exact indicator_pair_eq (signOf_mem _) (signOf_mem _) (signOf_mem _) (signOf_mem _)
    (signOf_mem _) (ySign_eq_signOf_yProduct O ρ ▸ signOf_mem _)

/-- `E_ρ[ACC]` is the acceptance probability (§4). -/
theorem acceptanceProb_eq_expect_acc (O : Oracles C) :
    acceptanceProb O = Probability.avg (fun ρ : InnerRand C =>
      (1 / 4) * (1 + wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ)
            * (1 + wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ)) := by
  unfold acceptanceProb Probability.eventProb
  congr 1
  funext ρ
  exact acceptsIndicator_eq O ρ

end

end Inner
end
end PCP.HarshaSudan
