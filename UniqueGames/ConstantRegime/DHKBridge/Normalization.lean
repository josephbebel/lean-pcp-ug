import Mathlib.Tactic

/-!
# Normalized acceptance bound (bad-event renormalization)

This file formalizes the real-arithmetic core shared by the normalized coupled/common-index
decoder theorems:

* `UniqueGames/ConstantRegime/docs/notes/dhk_product_fractional_verdict.md` §3 (normalized coupled theorem) and §12,
* `UniqueGames/ConstantRegime/docs/notes/dhk_to_common_explanation_input_proof.md` §8 (normalized common-index decoder).

The statement is purely about real numbers: given a bad-event mass `f ≤ δ` and a good-event
acceptance bound `Acc ≤ f + (1-f)·Q` with `Q = τ₀ + (1-τ₀)·ρ ∈ [0,1]`, one obtains the clean
normalized bound `Acc ≤ τ + (1-τ)·ρ` with `τ = δ + (1-δ)·τ₀`.

We also formalize the doc1 §2 counterexample showing that the (false) endpoint-product statement
cannot hold, which is *why* the coupled/common-index route is the correct target.
-/

namespace UniqueGames.ConstantRegime

/-- The good-event acceptance factor `Q = τ₀ + (1-τ₀)·ρ` is at most `1` when `τ₀, ρ ∈ [0,1]`,
because `1 - Q = (1-τ₀)(1-ρ) ≥ 0`. -/
theorem normQ_le_one {τ₀ ρ : ℝ}
    (hτ₀1 : τ₀ ≤ 1) (hρ1 : ρ ≤ 1) :
    τ₀ + (1 - τ₀) * ρ ≤ 1 := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - τ₀) (by linarith : (0:ℝ) ≤ 1 - ρ)]

/-- The good-event acceptance factor `Q = τ₀ + (1-τ₀)·ρ` is nonnegative when `τ₀, ρ ≥ 0` and
`τ₀ ≤ 1`. -/
theorem normQ_nonneg {τ₀ ρ : ℝ}
    (hτ₀0 : 0 ≤ τ₀) (hτ₀1 : τ₀ ≤ 1) (hρ0 : 0 ≤ ρ) :
    0 ≤ τ₀ + (1 - τ₀) * ρ := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - τ₀) hρ0]

/-- Monotonicity in the bad-event mass: `f ↦ f + (1-f)·Q = Q + f·(1-Q)` is increasing for
`Q ≤ 1`, so `f ≤ δ` gives `f + (1-f)·Q ≤ δ + (1-δ)·Q`.  (doc1 §3, doc2 §8.) -/
theorem bad_mono {f δ Q : ℝ} (hf : f ≤ δ) (hQ1 : Q ≤ 1) :
    f + (1 - f) * Q ≤ δ + (1 - δ) * Q := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ δ - f) (by linarith : (0:ℝ) ≤ 1 - Q)]

/--
**Normalized acceptance bound.**  From a bad-event mass `f ≤ δ`, base soundness `τ₀ ∈ [0,1]`,
compatibility mass `ρ ∈ [0,1]`, and the good-event-conditioned bound
`Acc ≤ f + (1-f)·(τ₀ + (1-τ₀)·ρ)`, one gets

`Acc ≤ τ + (1-τ)·ρ`,   where `τ = δ + (1-δ)·τ₀`.

This is the common kernel of the normalized coupled decoder (doc1 §3, taking `ρ = λ_c(R_c)`)
and the normalized common-index decoder (doc2 §8, taking `ρ = ρ_c(Sat_c)`). -/
theorem acc_le_of_bad_and_good
    {Acc f δ τ₀ ρ : ℝ}
    (hf : f ≤ δ)
    (hτ₀1 : τ₀ ≤ 1) (hρ1 : ρ ≤ 1)
    (hAcc : Acc ≤ f + (1 - f) * (τ₀ + (1 - τ₀) * ρ)) :
    Acc ≤ (δ + (1 - δ) * τ₀) + (1 - (δ + (1 - δ) * τ₀)) * ρ := by
  have hQ1 := normQ_le_one hτ₀1 hρ1
  have hstep := bad_mono hf hQ1
  have hid : δ + (1 - δ) * (τ₀ + (1 - τ₀) * ρ)
      = (δ + (1 - δ) * τ₀) + (1 - (δ + (1 - δ) * τ₀)) * ρ := by ring
  linarith [hAcc, hstep, hid.le, hid.ge]

/-!
## Additive vs normalized

`acc_le_of_bad_and_good` produces the *normalized* bound `Acc ≤ τ + (1-τ)·ρ`, but only from a
good-event-*conditioned* hypothesis `Acc ≤ f + (1-f)·(τ₀ + (1-τ₀)·ρ)`.  When the DHK structure
only provides the raw 0/1 explained form — `Pr[Bad] ≤ δ` together with `Accept ∧ ¬Bad ⟹
Compatible` — the bound it yields is the weaker *additive* form `value ≤ mass + err`
(see `UniqueGames.ConstantRegime.accept_le_compatible_add_bad`).

The additive form is NOT, in general, upgradable to the normalized raw-mass form: with `δ = 0.1`
and `mass = 0.5`, the additive bound gives `0.6` while the normalized bound would assert `0.55`.
So `Acc ≤ δ + (1-δ)·mass` is strictly stronger and is *not* a consequence of DHK distributional
soundness alone.  The lemmas below are the additive interface the final constant-gap route should
consume.
-/

/-- The additive value/mass interface DHK naturally produces: `value ≤ mass + err`. -/
structure AdditiveMassBound (value : ℝ) where
  err : ℝ
  mass : ℝ
  value_le : value ≤ mass + err

/-- Scalar inversion of an additive value bound: high value forces high mass. -/
theorem one_sub_mass_le_of_value_le_mass_add_err
    {value mass err : ℝ} (h : value ≤ mass + err) :
    1 - mass ≤ 1 - value + err := by linarith

/-- Additive value bound rearranged: `mass ≥ value - err`. -/
theorem mass_ge_of_value_le_mass_add_err
    {value mass err : ℝ} (h : value ≤ mass + err) :
    value - err ≤ mass := by linarith

/-- High value forces high mass, packaged on the additive interface. -/
theorem AdditiveMassBound.one_sub_mass_le {value : ℝ} (b : AdditiveMassBound value) :
    1 - b.mass ≤ 1 - value + b.err :=
  one_sub_mass_le_of_value_le_mass_add_err b.value_le

/--
**No endpoint-product decoder (doc1 §2 counterexample).**  For the two-edge identity/swap
gadget, the identity- and swap-edge product compatibility masses

`I = p·q + (1-p)·(1-q)`,   `S = p·(1-q) + (1-p)·q`

satisfy `I + S = 1`.  If both local values were `1` and an endpoint-product decoder with
threshold `τ < 1` existed, both `1 ≤ τ + (1-τ)·I` and `1 ≤ τ + (1-τ)·S` would force `I = S = 1`,
contradicting `I + S = 1`.  Hence no such decoder follows from DHK distributional soundness.

This is the precise sense in which the endpoint-product statement is *not* a DHK consequence; the
provable replacement is the coupled/common-index decoder above. -/
theorem no_endpoint_product_decoder
    {τ p q : ℝ} (hτ : τ < 1)
    (hI : (1 : ℝ) ≤ τ + (1 - τ) * (p * q + (1 - p) * (1 - q)))
    (hS : (1 : ℝ) ≤ τ + (1 - τ) * (p * (1 - q) + (1 - p) * q)) :
    False := by
  have h1 : (0 : ℝ) < 1 - τ := by linarith
  have hIge : (1 : ℝ) ≤ p * q + (1 - p) * (1 - q) := by nlinarith [hI, h1]
  have hSge : (1 : ℝ) ≤ p * (1 - q) + (1 - p) * q := by nlinarith [hS, h1]
  nlinarith [hIge, hSge]

end UniqueGames.ConstantRegime
