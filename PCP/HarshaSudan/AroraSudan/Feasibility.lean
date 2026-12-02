import PCP.HarshaSudan.AroraSudan.Lemma5
import PCP.HarshaSudan.AroraSafra.CircuitVerifier
import PCP.HarshaSudan.Encoded.CompressionPrimeSearch
import Mathlib.NumberTheory.Bertrand

/-!
# The parameter schedule of Arora–Sudan §B.2 is satisfiable

`PCP.HarshaSudan.AroraSudan.composedAcceptanceProb_le_of_outerSoundness` (module
`PCP.HarshaSudan.AroraSudan.Lemma5`) is the soundness bound of §B.2 of Arora–Sudan, *Improved
low-degree testing and its applications*. It has a long list of hypotheses about the field `F`
and the parameters: `hrho1`, `hfield`, `hmean`, `hunion`, `hβ`, `hβb`, `hcurve`, `hinner`, plus
`Nonempty (NonForcedParam F (a₂+p))`, a witness `t₀`, and
`Function.Injective (forcedCoord F (a₂+p))`.

Natural-looking versions of such hypotheses can be contradictory: a curve-degree bound quantified
over all coordinate families (`not_forall_bind₁_totalDegree_le`), or a field-size condition
`hfield` quantified over all constants `c₀, c₁` (contradictory for `d ≥ 1`). This file exhibits
one field and one parameter schedule meeting all the conditions at once
(`exists_feasible_schedule`), and `composedAcceptanceProb_le_of_schedule` instantiates the §B.2
bound at that schedule, so that only the hypotheses about `V₁` and the provers remain.

## The schedule

Fix `p, a₂, d`, `m ≥ 1`, an outer soundness `ε ∈ (0,1]`, and the constants `c₀, c₁` of the
low-degree test (Theorem 17 of Arora–Sudan).
Put `ρ = ε^{1/(2p+2)} ∈ (0,1]`. Every condition then has the form "a fixed quantity is small
compared to `|F|`" (or, for the `2^{-t}` term of `hinner`, "small compared to `2^t`"), so:

* `fieldThreshold` is the sum of the nine explicit real lower bounds on `|F|`, one per condition;
  all summands are nonnegative, so `fieldThreshold ≤ |F|` implies each of them;
* `sideConditions_of_threshold_le` derives every condition from `fieldThreshold ≤ |F|`,
  `char F > a₂ + p` and `2^{-t} ≤ ρ²/2`;
* `exists_feasible_schedule` takes `F = ZMod q` for a Bertrand prime `q` above
  `⌈fieldThreshold⌉ + 1`, so that also `q ≤ 2 * (⌈fieldThreshold⌉ + 1)`, which the resource
  bounds of Arora–Sudan Lemma 31 use. Binary fields are excluded: `forcedCoord` is not injective in
  characteristic two when `a₂+p ≥ 3` (the nodes `1` and `3` coincide), so a prime
  field `ZMod q` with `q > a₂ + p` is used.

**The condition `hunion`.** It reads
`|{deg ≤ d polys}| · exp(−(ρ/4)|F|^m(log(ρ|F|/4) − 1)) < 1`, and the number of polynomials also
grows with `|F|`: it is at most `|F|^{(d+1)^m}` (`degreeLEPolynomialFinset_card_le_pow_box`).
Taking logarithms, the requirement is `(d+1)^m·log|F| < (ρ/4)|F|^m(log(ρ|F|/4) − 1)`; the exponent
`(d+1)^m` does not depend on `|F|`, while the right side has a factor `|F|^m ≥ |F|`, so the
inequality holds for large `|F|`. The computation is
`PCP.HarshaSudan.polynomialCarrier_mul_qaryTail_lt_one`, whose two premises are
`4e² ≤ (ρ/2)²|F|` and `(d+1)^m < (ρ/2)|F|^m/4`; the latter follows by raising the linear field
bound `9(d+1)/ρ ≤ |F|` to the power `m`. The assumption `m ≥ 1` is needed: at `m = 0` the
right side does not grow with `|F|`.

## Hypotheses that remain

`houter` (the soundness of `V₁`), `harith` (the arithmetization of `V₁`; for decision circuits it
is constructed by `exists_cubeCircuit_block_harith`), `hgdeg`/`hplanes` (answer-format constraints
on the prover family) and the prover family `π` itself remain hypotheses of
`composedAcceptanceProb_le_of_schedule`. They are inputs of the composition, not conditions on the
field or the parameters. Since `hgdeg` is a total-degree bound like the contradictory unrestricted
curve-degree hypothesis, `trivialProvers_hgdeg_hplanes` shows that `hgdeg` and `hplanes` are
satisfiable.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

/-! ## 0. Scalar arithmetic

One lemma per side condition, at the level of real numbers. `Q` is `|F|` throughout. -/

theorem mean_of_le {D ρ Q : ℝ} (hρ : 0 < ρ) (h : 8 * (D + 1) / ρ ≤ Q) :
    (4 : ℝ) * (D + 1) ≤ (ρ / 2) * Q := by
  rw [div_le_iff₀ hρ] at h
  have e : (ρ / 2) * Q = Q * ρ / 2 := by ring
  rw [e]
  linarith

theorem logScale_of_le {ρ Q : ℝ} (hρ : 0 < ρ) (h : 16 * Real.exp 2 / ρ ^ 2 ≤ Q) :
    4 * Real.exp 2 ≤ (ρ / 2) ^ 2 * Q := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ρ ^ 2)] at h
  have e : (ρ / 2) ^ 2 * Q = Q * ρ ^ 2 / 4 := by ring
  rw [e]
  linarith

theorem carrier_lt_of_le {B ρ Q : ℝ} {m : ℕ} (hρ : 0 < ρ) (hQ : 1 ≤ Q) (hm : 0 < m)
    (hB : 1 ≤ B) (h : 9 * B / ρ ≤ Q) :
    B < (ρ / 2) * Q ^ m / 4 := by
  rw [div_le_iff₀ hρ] at h
  have hpow : Q ≤ Q ^ m := le_self_pow₀ hQ (by omega)
  have hmul : ρ * Q ≤ ρ * Q ^ m := mul_le_mul_of_nonneg_left hpow hρ.le
  have e : (ρ / 2) * Q ^ m / 4 = ρ * Q ^ m / 8 := by ring
  rw [e]
  nlinarith

/-- If `1 ≤ B`, `0 < ρ ≤ 1`, `0 < m` and `9B/ρ ≤ Q`, then `B^m < (ρ/2)·Q^m/4`. This is the
second premise of the union bound over polynomials of degree at most `d`, with `B = d + 1`. -/
theorem carrier_pow_lt_of_linear_le {B ρ Q : ℝ} {m : ℕ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB : 1 ≤ B) (hm : 0 < m) (h : 9 * B / ρ ≤ Q) :
    B ^ m < (ρ / 2) * Q ^ m / 4 := by
  have hρpow : 0 < ρ ^ m := pow_pos hρ m
  have hρpow_le : ρ ^ m ≤ ρ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ]
    have hk : ρ ^ k ≤ 1 := pow_le_one₀ hρ.le hρ1
    nlinarith
  have h9pow : (9 : ℝ) ≤ 9 ^ m := le_self_pow₀ (by norm_num) (by omega)
  have hnum : 9 * B ^ m ≤ 9 ^ m * B ^ m :=
    mul_le_mul_of_nonneg_right h9pow (by positivity)
  have hdiv1 : 9 * B ^ m / ρ ≤ 9 ^ m * B ^ m / ρ :=
    div_le_div_of_nonneg_right hnum hρ.le
  have hdiv2 : 9 ^ m * B ^ m / ρ ≤ 9 ^ m * B ^ m / ρ ^ m :=
    div_le_div_of_nonneg_left (by positivity) hρpow hρpow_le
  have hbase : 0 ≤ 9 * B / ρ := by positivity
  have hpowBound : 9 * B ^ m / ρ ≤ Q ^ m := by
    calc
      9 * B ^ m / ρ ≤ 9 ^ m * B ^ m / ρ ^ m := hdiv1.trans hdiv2
      _ = (9 * B / ρ) ^ m := by rw [div_pow, mul_pow]
      _ ≤ Q ^ m := pow_le_pow_left₀ hbase h m
  have hscale : (9 : ℝ) ≤ 9 * B / ρ := by
    rw [le_div_iff₀ hρ]
    nlinarith
  have hQpow : 1 ≤ Q ^ m := by
    have hQ : 1 ≤ Q := by linarith
    exact one_le_pow₀ hQ
  have hBpow : 1 ≤ B ^ m := one_le_pow₀ hB
  simpa using
    carrier_lt_of_le hρ hQpow (show 0 < (1 : ℕ) by omega) hBpow hpowBound

theorem beta_of_le {D ρ Q : ℝ} (hQ : 0 < Q) (h : 16 * D / ρ ^ 2 ≤ Q) (hρ2 : (0 : ℝ) < ρ ^ 2) :
    4 * (D / Q) ≤ (ρ / 2) ^ 2 := by
  rw [div_le_iff₀ hρ2] at h
  rw [show (4 : ℝ) * (D / Q) = 4 * D / Q by ring, div_le_iff₀ hQ]
  have e : (ρ / 2) ^ 2 * Q = Q * ρ ^ 2 / 4 := by ring
  rw [e]
  linarith

theorem betab_of_le {D ρ Q : ℝ} (hQ : 0 < Q) (h : 4 * D / ρ ^ 4 ≤ Q) (hρ4 : (0 : ℝ) < ρ ^ 4) :
    4 * (D / Q) ≤ (ρ ^ 2) ^ 2 := by
  rw [div_le_iff₀ hρ4] at h
  rw [show (4 : ℝ) * (D / Q) = 4 * D / Q by ring, div_le_iff₀ hQ]
  have e : (ρ ^ 2) ^ 2 * Q = Q * ρ ^ 4 := by ring
  rw [e]
  linarith

theorem curve_of_le {X ρ NF : ℝ} (hNF : 0 < NF) (hρ2 : (0 : ℝ) < ρ ^ 2)
    (h : X / ρ ^ 2 ≤ NF) : X / NF ≤ ρ ^ 2 := by
  rw [div_le_iff₀ hρ2] at h
  rw [div_le_iff₀ hNF]
  linarith [h]

theorem innerField_of_le {X ρ Q : ℝ} (hQ : 0 < Q) (hρ2 : (0 : ℝ) < ρ ^ 2)
    (h : 2 * X / ρ ^ 2 ≤ Q) : X / Q ≤ ρ ^ 2 / 2 := by
  rw [div_le_iff₀ hρ2] at h
  rw [div_le_iff₀ hQ]
  linarith

/-! ## 1. The non-forced parameter set is large

`hcurve` divides by `|NonForcedParam F (a₂+p)|`, so it needs a lower bound on that cardinality;
`card_le_card_nonForcedParam` gives `|F| − k`. -/

/-- **`|F ∖ {1,…,k}| ≥ |F| − k`.** The forced nodes are the image of `forcedCoord F k`, of
cardinality at most `k`, and `NonForcedParam F k` is their complement. -/
theorem card_le_card_nonForcedParam (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    Fintype.card F - k ≤ Fintype.card (NonForcedParam F k) := by
  classical
  have hfilter :
      (Finset.univ.filter (fun t : F => ∀ i : Fin k, t ≠ forcedCoord F k i)).card
        = Fintype.card (NonForcedParam F k) := by
    rw [show Fintype.card (NonForcedParam F k)
        = Fintype.card {t : F // ∀ i : Fin k, t ≠ forcedCoord F k i} from rfl,
      Fintype.card_subtype]
  have hsub : (Finset.univ : Finset F) ⊆
      (Finset.univ.filter (fun t : F => ∀ i : Fin k, t ≠ forcedCoord F k i)) ∪
        Finset.image (forcedCoord F k) (Finset.univ : Finset (Fin k)) := by
    intro t _
    by_cases h : ∀ i : Fin k, t ≠ forcedCoord F k i
    · exact Finset.mem_union_left _ (by simpa using h)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
      (Finset.univ.filter (fun t : F => ∀ i : Fin k, t ≠ forcedCoord F k i))
      (Finset.image (forcedCoord F k) (Finset.univ : Finset (Fin k)))
  have h3 : (Finset.image (forcedCoord F k) (Finset.univ : Finset (Fin k))).card ≤ k := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := forcedCoord F k)
  rw [Finset.card_univ] at h1
  omega

/-! ## 2. The side conditions

The hypotheses of `composedAcceptanceProb_le_of_outerSoundness` that constrain the field or the
parameters, at decoding radius `ρ` and inner error numerator `E` with sampler slack `2^{-t}`.
`sideConditions_of_threshold_le` proves all of them for large fields. -/

/-- The field and parameter hypotheses of `composedAcceptanceProb_le_of_outerSoundness`, as one
proposition. `E` is the numerator of the Schwartz–Zippel error of `V₂` (in
`composedAcceptanceProb_le_of_schedule`, `PCP.HarshaSudan.AroraSafra.errorDegree h d k`) and `t`
the slack exponent of its tape sampler, so that `e₂ = E/|F| + 2^{-t}`. -/
structure SideConditions (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p a₂ m d c₀ c₁ E t : ℕ) (ρ : ℝ) : Prop where
  /-- `hrho1`: the decoding radius is at most `1`. -/
  rho_le_one : ρ ≤ 1
  /-- Positivity of the decoding radius. -/
  rho_pos : 0 < ρ
  /-- `|F| > a₂ + p`, so that some parameter of `F` avoids the forced nodes `1, …, a₂ + p`. -/
  card_gt : a₂ + p < Fintype.card F
  /-- `hforced`: the `k = a₂+p` forced curve nodes `1, …, k` are distinct. -/
  forced : Function.Injective (forcedCoord F (a₂ + p))
  /-- The instance `Nonempty (NonForcedParam F (a₂+p))`, and hence the witness `t₀`. -/
  nonempty : Nonempty (NonForcedParam F (a₂ + p))
  /-- `hfield`: Theorem 17's field-size condition for the given constants `c₀, c₁`. -/
  field : (c₀ : ℝ) * d * ((m : ℝ) / ρ) ^ c₁ ≤ (Fintype.card F : ℝ)
  /-- `hmean`: Theorem 17's mean-degree condition. -/
  mean : (4 : ℝ) * (d + 1) ≤ (ρ / 2) * (Fintype.card F : ℝ)
  /-- `hunion`: Theorem 17's union bound over the polynomials of degree at most `d`. -/
  union : ((PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card : ℝ) *
      Real.exp (-((ρ / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
        (Real.log ((ρ / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1
  /-- `hβ`: the plane-oracle agreement threshold. -/
  beta : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (ρ / 2) ^ 2
  /-- `hβb`: the block-oracle agreement threshold. -/
  betab : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (ρ ^ 2) ^ 2
  /-- `hcurve`: `kd/|F − {1,…,k}| ≤ ρ²`, the curve's Schwartz–Zippel term. -/
  curve : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤ ρ ^ 2
  /-- `hinner`: `V₂`'s error `e₂ = E/|F| + 2^{-t}` is below `ρ²`. -/
  inner : (E : ℝ) / (Fintype.card F : ℝ) + 1 / 2 ^ t ≤ ρ ^ 2

/-! ## 3. One explicit threshold on `|F|` -/

/-- **The explicit lower bound on `|F|`.**  One summand per side condition:

* `(a₂+p) + 1` — `card_gt`, and the `−(a₂+p)` slack `curve` needs;
* `c₀·d·(m/ρ)^{c₁}` — `field`;
* `8(d+1)/ρ` — `mean`;
* `16e²/ρ²` — `union`'s first premise `4e² ≤ (ρ/2)²|F|`;
* `9(d+1)/ρ` — `union`'s second premise `(d+1)^m < (ρ/2)|F|^m/4`, by raising the
  linear field bound to the power `m`;
* `16d/ρ²` — `beta`;
* `4d/ρ⁴` — `betab`;
* `d(a₂+p)/ρ²` — `curve`;
* `2E/ρ²` — `inner`'s field term. -/
def fieldThreshold (p a₂ m d c₀ c₁ E : ℕ) (ρ : ℝ) : ℝ :=
  (((a₂ + p : ℕ) : ℝ) + 1)
    + (c₀ : ℝ) * d * ((m : ℝ) / ρ) ^ c₁
    + 8 * ((d : ℝ) + 1) / ρ
    + 16 * Real.exp 2 / ρ ^ 2
    + 9 * ((d : ℝ) + 1) / ρ
    + 16 * (d : ℝ) / ρ ^ 2
    + 4 * (d : ℝ) / ρ ^ 4
    + (d : ℝ) * ((a₂ + p : ℕ) : ℝ) / ρ ^ 2
    + 2 * (E : ℝ) / ρ ^ 2

/-- For `0 < ρ ≤ 1`, `fieldThreshold ≤ (42 + 16e²)/ρ^(c₁+4) · (p + a₂ + m + d + c₀ + E + 2)^(c₁+2)`:
at a fixed decoding radius the threshold is polynomial in the parameters. This bound is used in
the resource bounds of Lemma 31. -/
theorem fieldThreshold_le_polynomial (p a₂ m d c₀ c₁ E : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    fieldThreshold p a₂ m d c₀ c₁ E ρ ≤
      (42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4) *
        ((p : ℝ) + a₂ + m + d + c₀ + E + 2) ^ (c₁ + 2) := by
  let X : ℝ := (p : ℝ) + a₂ + m + d + c₀ + E + 2
  let R : ℝ := (ρ ^ (c₁ + 4))⁻¹
  let P : ℝ := X ^ (c₁ + 2)
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have ha0 : (0 : ℝ) ≤ a₂ := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hc0 : (0 : ℝ) ≤ c₀ := by positivity
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have hX1 : 1 ≤ X := by
    dsimp [X]
    linarith
  have hpX : (p : ℝ) ≤ X := by
    dsimp [X]
    linarith
  have haX : (a₂ : ℝ) ≤ X := by
    dsimp [X]
    linarith
  have hmX : (m : ℝ) ≤ X := by
    dsimp [X]
    linarith
  have hdX : (d : ℝ) ≤ X := by
    dsimp [X]
    linarith
  have hcX : (c₀ : ℝ) ≤ X := by
    dsimp [X]
    linarith
  have hEX : (E : ℝ) ≤ X := by
    dsimp [X]
    linarith
  have hap1X : ((a₂ + p : ℕ) : ℝ) + 1 ≤ X := by
    push_cast
    dsimp [X]
    linarith
  have hd1X : (d : ℝ) + 1 ≤ X := by
    dsimp [X]
    linarith
  have hapX : ((a₂ + p : ℕ) : ℝ) ≤ X := by
    push_cast
    dsimp [X]
    linarith
  have hXP : X ≤ P := by
    dsimp [P]
    exact le_self_pow₀ hX1 (by omega)
  have hX2P : X ^ 2 ≤ P := by
    dsimp [P]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hP0 : 0 ≤ P := by
    dsimp [P]
    positivity
  have hdenom : ∀ k : ℕ, k ≤ c₁ + 4 → 1 / ρ ^ k ≤ R := by
    intro k hk
    dsimp [R]
    simpa [one_div] using
      one_div_le_one_div_of_le (pow_pos hρ (c₁ + 4))
        (pow_le_pow_of_le_one hρ.le hρ1 hk)
  have hmono (Y : ℝ) (_hY0 : 0 ≤ Y) (hYX : Y ≤ X) : Y ≤ P := hYX.trans hXP
  have hA : ((a₂ + p : ℕ) : ℝ) + 1 ≤ R * P := by
    have hR1 : 1 ≤ R := by
      dsimp [R]
      have hpw : ρ ^ (c₁ + 4) ≤ 1 := pow_le_one₀ hρ.le hρ1
      simpa [one_div] using (one_le_div (pow_pos hρ _)).2 hpw
    exact hap1X.trans (hXP.trans (le_mul_of_one_le_left hP0 hR1))
  have hBnum : (c₀ : ℝ) * d * (m : ℝ) ^ c₁ ≤ P := by
    calc
      (c₀ : ℝ) * d * (m : ℝ) ^ c₁ ≤ X * X * X ^ c₁ := by
        gcongr
      _ = X ^ (c₁ + 2) := by
        rw [show c₁ + 2 = 2 + c₁ by omega, pow_add]
        ring
      _ = P := by rfl
  have hB : (c₀ : ℝ) * d * ((m : ℝ) / ρ) ^ c₁ ≤ R * P := by
    rw [div_pow, div_eq_mul_inv]
    have hdnom := hdenom c₁ (by omega)
    rw [one_div] at hdnom
    calc
      (c₀ : ℝ) * d * ((m : ℝ) ^ c₁ * (ρ ^ c₁)⁻¹) =
          ((c₀ : ℝ) * d * (m : ℝ) ^ c₁) * (ρ ^ c₁)⁻¹ := by ring
      _ ≤ P * R := mul_le_mul hBnum hdnom (by positivity) hP0
      _ = R * P := by ring
  have hlin (Y coeff : ℝ) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hc : 0 ≤ coeff) :
      coeff * Y / ρ ≤ coeff * R * P := by
    rw [div_eq_mul_inv]
    have hdnom := hdenom 1 (by omega)
    rw [one_div, pow_one] at hdnom
    have hYP : Y ≤ P := hmono Y hY0 hYX
    calc
      coeff * Y * ρ⁻¹ ≤ coeff * P * R := by
        gcongr
      _ = coeff * R * P := by ring
  have hsq (Y coeff : ℝ) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hc : 0 ≤ coeff) :
      coeff * Y / ρ ^ 2 ≤ coeff * R * P := by
    rw [div_eq_mul_inv]
    have hdnom := hdenom 2 (by omega)
    rw [one_div] at hdnom
    have hYP : Y ≤ P := hmono Y hY0 hYX
    calc
      coeff * Y * (ρ ^ 2)⁻¹ ≤ coeff * P * R := by
        gcongr
      _ = coeff * R * P := by ring
  have hfour (Y coeff : ℝ) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hc : 0 ≤ coeff) :
      coeff * Y / ρ ^ 4 ≤ coeff * R * P := by
    rw [div_eq_mul_inv]
    have hdnom := hdenom 4 (by omega)
    rw [one_div] at hdnom
    have hYP : Y ≤ P := hmono Y hY0 hYX
    calc
      coeff * Y * (ρ ^ 4)⁻¹ ≤ coeff * P * R := by
        gcongr
      _ = coeff * R * P := by ring
  have hC := hlin ((d : ℝ) + 1) 8 (by positivity) hd1X (by norm_num)
  have hD : 16 * Real.exp 2 / ρ ^ 2 ≤ 16 * Real.exp 2 * R * P := by
    have := hsq 1 (16 * Real.exp 2) (by norm_num) hX1 (by positivity)
    simpa using this
  have hE := hlin ((d : ℝ) + 1) 9 (by positivity) hd1X (by norm_num)
  have hF := hsq (d : ℝ) 16 hd0 hdX (by norm_num)
  have hG := hfour (d : ℝ) 4 hd0 hdX (by norm_num)
  have hH : (d : ℝ) * ((a₂ + p : ℕ) : ℝ) / ρ ^ 2 ≤ R * P := by
    have hprod : (d : ℝ) * ((a₂ + p : ℕ) : ℝ) ≤ P := by
      calc
        (d : ℝ) * ((a₂ + p : ℕ) : ℝ) ≤ X * X :=
          mul_le_mul hdX hapX (by positivity) (by positivity)
        _ = X ^ 2 := by ring
        _ ≤ P := hX2P
    rw [div_eq_mul_inv]
    have hdnom := hdenom 2 (by omega)
    rw [one_div] at hdnom
    calc
      (d : ℝ) * ((a₂ + p : ℕ) : ℝ) * (ρ ^ 2)⁻¹ ≤ P * R :=
        mul_le_mul hprod hdnom (by positivity) hP0
      _ = R * P := by ring
  have hI := hsq (E : ℝ) 2 hE0 hEX (by norm_num)
  rw [div_eq_mul_inv]
  change fieldThreshold p a₂ m d c₀ c₁ E ρ ≤
    (42 + 16 * Real.exp 2) * R * P
  simp only [fieldThreshold]
  calc
    (((a₂ + p : ℕ) : ℝ) + 1)
          + (c₀ : ℝ) * d * ((m : ℝ) / ρ) ^ c₁
          + 8 * ((d : ℝ) + 1) / ρ
          + 16 * Real.exp 2 / ρ ^ 2
          + 9 * ((d : ℝ) + 1) / ρ
          + 16 * (d : ℝ) / ρ ^ 2
          + 4 * (d : ℝ) / ρ ^ 4
          + (d : ℝ) * ((a₂ + p : ℕ) : ℝ) / ρ ^ 2
          + 2 * (E : ℝ) / ρ ^ 2
        ≤ R * P + R * P + 8 * R * P + 16 * Real.exp 2 * R * P
          + 9 * R * P + 16 * R * P + 4 * R * P + R * P + 2 * R * P := by
            gcongr
    _ = (42 + 16 * Real.exp 2) * R * P := by ring

/-- `fieldThreshold_le_polynomial` for the natural-number ceiling `⌈fieldThreshold …⌉₊`, the form
used with Bertrand's postulate and the binary-logarithm estimates. -/
theorem ceil_fieldThreshold_le_polynomial (p a₂ m d c₀ c₁ E : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ ≤
      ⌈(42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4)⌉₊ *
        (p + a₂ + m + d + c₀ + E + 2) ^ (c₁ + 2) := by
  rw [Nat.ceil_le]
  calc
    fieldThreshold p a₂ m d c₀ c₁ E ρ ≤
        (42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4) *
          ((p : ℝ) + a₂ + m + d + c₀ + E + 2) ^ (c₁ + 2) :=
      fieldThreshold_le_polynomial p a₂ m d c₀ c₁ E hρ hρ1
    _ ≤ (⌈(42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4)⌉₊ : ℝ) *
          ((p : ℝ) + a₂ + m + d + c₀ + E + 2) ^ (c₁ + 2) := by
      exact mul_le_mul_of_nonneg_right
        (Nat.le_ceil ((42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4))) (by positivity)
    _ = (⌈(42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4)⌉₊ *
          (p + a₂ + m + d + c₀ + E + 2) ^ (c₁ + 2) : ℕ) := by
      push_cast
      ring

/-- Any `q ≤ 2(⌈fieldThreshold …⌉₊ + 1)`, in particular a Bertrand prime above the threshold, has
`⌈log₂ q⌉ ≤ 1 + ⌈log₂(⌈(42 + 16e²)/ρ^(c₁+4)⌉₊ + 1)⌉ + (c₁+2)⌈log₂(p + a₂ + m + d + c₀ + E + 3)⌉`. -/
theorem clog_bertrandPrime_le_polynomial (p a₂ m d c₀ c₁ E : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {q : ℕ}
    (hq : q ≤ 2 * (⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ + 1)) :
    Nat.clog 2 q ≤
      1 + Nat.clog 2 (⌈(42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4)⌉₊ + 1) +
        (c₁ + 2) * Nat.clog 2 (p + a₂ + m + d + c₀ + E + 3) := by
  let C := ⌈(42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4)⌉₊
  let X := p + a₂ + m + d + c₀ + E + 2
  let K := c₁ + 2
  have hceil : ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ ≤ C * X ^ K := by
    exact ceil_fieldThreshold_le_polynomial p a₂ m d c₀ c₁ E hρ hρ1
  have hpowmono : X ^ K ≤ (X + 1) ^ K :=
    Nat.pow_le_pow_left (Nat.le_succ X) K
  have hpwOne : 1 ≤ (X + 1) ^ K := Nat.one_le_pow K (X + 1) (by omega)
  have hthreshold :
      ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ + 1 ≤ (C + 1) * (X + 1) ^ K := by
    calc
      ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ + 1 ≤ C * X ^ K + 1 :=
        Nat.add_le_add_right hceil 1
      _ ≤ C * (X + 1) ^ K + (X + 1) ^ K := by
        exact Nat.add_le_add (Nat.mul_le_mul_left C hpowmono) hpwOne
      _ = (C + 1) * (X + 1) ^ K := by ring
  have hq' : q ≤ 2 * ((C + 1) * (X + 1) ^ K) :=
    hq.trans (Nat.mul_le_mul_left 2 hthreshold)
  calc
    Nat.clog 2 q ≤ Nat.clog 2 (2 * ((C + 1) * (X + 1) ^ K)) :=
      Nat.clog_mono_right 2 hq'
    _ ≤ Nat.clog 2 2 + Nat.clog 2 ((C + 1) * (X + 1) ^ K) :=
      clog_mul_le 2 _
    _ ≤ Nat.clog 2 2 +
        (Nat.clog 2 (C + 1) + Nat.clog 2 ((X + 1) ^ K)) := by
      exact Nat.add_le_add_left (clog_mul_le (C + 1) ((X + 1) ^ K)) _
    _ ≤ 1 + (Nat.clog 2 (C + 1) + K * Nat.clog 2 (X + 1)) := by
      norm_num
      exact clog_pow_le (X + 1) K
    _ = 1 + Nat.clog 2
          (⌈(42 + 16 * Real.exp 2) / ρ ^ (c₁ + 4)⌉₊ + 1) +
        (c₁ + 2) * Nat.clog 2 (p + a₂ + m + d + c₀ + E + 3) := by
      simp only [C, X, K]
      ring

/-- Each summand of `fieldThreshold` is nonnegative, so each is individually below the total. -/
theorem fieldThreshold_summands (p a₂ m d c₀ c₁ E : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (0 : ℝ) ≤ ((a₂ + p : ℕ) : ℝ) + 1 ∧
    (0 : ℝ) ≤ (c₀ : ℝ) * d * ((m : ℝ) / ρ) ^ c₁ ∧
    (0 : ℝ) ≤ 8 * ((d : ℝ) + 1) / ρ ∧
    (0 : ℝ) ≤ 16 * Real.exp 2 / ρ ^ 2 ∧
    (0 : ℝ) ≤ 9 * ((d : ℝ) + 1) / ρ ∧
    (0 : ℝ) ≤ 16 * (d : ℝ) / ρ ^ 2 ∧
    (0 : ℝ) ≤ 4 * (d : ℝ) / ρ ^ 4 ∧
    (0 : ℝ) ≤ (d : ℝ) * ((a₂ + p : ℕ) : ℝ) / ρ ^ 2 ∧
    (0 : ℝ) ≤ 2 * (E : ℝ) / ρ ^ 2 :=
  ⟨by positivity,
   by positivity,
   div_nonneg (by positivity) hρ.le,
   div_nonneg (by positivity) (by positivity),
   div_nonneg (by positivity) hρ.le,
   div_nonneg (by positivity) (by positivity),
   div_nonneg (by positivity) (by positivity),
   div_nonneg (by positivity) (by positivity),
   div_nonneg (by positivity) (by positivity)⟩

theorem le_fieldThreshold_of_card_gt (p a₂ m d c₀ c₁ E : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((a₂ + p : ℕ) : ℝ) + 1 ≤ fieldThreshold p a₂ m d c₀ c₁ E ρ := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩ := fieldThreshold_summands p a₂ m d c₀ c₁ E hρ
  simp only [fieldThreshold]
  linarith

/-- **Every side condition holds once `|F|` is above `fieldThreshold`.**

The two hypotheses that are not about `|F|`: `hchar`/`hqc` give `forced` (`forcedCoord` is injective
in characteristic `> a₂+p`), and `ht` is `2^{-t} ≤ ρ²/2`, the sampler half of `inner`. -/
theorem sideConditions_of_threshold_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {p a₂ m d c₀ c₁ E t : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 < m)
    (qc : ℕ) (hchar : CharP F qc) (hqc : a₂ + p < qc)
    (ht : (1 : ℝ) / 2 ^ t ≤ ρ ^ 2 / 2)
    (hq : fieldThreshold p a₂ m d c₀ c₁ E ρ ≤ (Fintype.card F : ℝ)) :
    SideConditions F p a₂ m d c₀ c₁ E t ρ := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := fieldThreshold_summands p a₂ m d c₀ c₁ E hρ
  have hq' := hq
  simp only [fieldThreshold] at hq'
  have bA : ((a₂ + p : ℕ) : ℝ) + 1 ≤ (Fintype.card F : ℝ) := by linarith
  have bB : (c₀ : ℝ) * d * ((m : ℝ) / ρ) ^ c₁ ≤ (Fintype.card F : ℝ) := by linarith
  have bC : 8 * ((d : ℝ) + 1) / ρ ≤ (Fintype.card F : ℝ) := by linarith
  have bD : 16 * Real.exp 2 / ρ ^ 2 ≤ (Fintype.card F : ℝ) := by linarith
  have bE : 9 * ((d : ℝ) + 1) / ρ ≤ (Fintype.card F : ℝ) := by linarith
  have bF : 16 * (d : ℝ) / ρ ^ 2 ≤ (Fintype.card F : ℝ) := by linarith
  have bG : 4 * (d : ℝ) / ρ ^ 4 ≤ (Fintype.card F : ℝ) := by linarith
  have bH : ((a₂ + p : ℕ) : ℝ) + 1 + (d : ℝ) * ((a₂ + p : ℕ) : ℝ) / ρ ^ 2 ≤
      (Fintype.card F : ℝ) := by linarith
  have bI : 2 * (E : ℝ) / ρ ^ 2 ≤ (Fintype.card F : ℝ) := by linarith
  clear hq hq' h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hρ2pos : (0 : ℝ) < ρ ^ 2 := by positivity
  have hρ4pos : (0 : ℝ) < ρ ^ 4 := by positivity
  have hρ2le : ρ ^ 2 ≤ 1 := by nlinarith
  -- `|F| ≥ 48`, which is where `1 < |F|` comes from
  have hexp : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have h48 : (48 : ℝ) ≤ 16 * Real.exp 2 / ρ ^ 2 := by
    rw [le_div_iff₀ hρ2pos]
    nlinarith
  have hQ48 : (48 : ℝ) ≤ (Fintype.card F : ℝ) := le_trans h48 bD
  have hQpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hQ1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by linarith
  have hQ1' : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hcardgt : a₂ + p < Fintype.card F := by
    have hlt : ((a₂ + p : ℕ) : ℝ) < (Fintype.card F : ℝ) := by linarith
    exact_mod_cast hlt
  refine
    { rho_le_one := hρ1
      rho_pos := hρ
      card_gt := hcardgt
      forced := forcedCoord_injective_of_charP F qc (a₂ + p) hqc
      nonempty := nonempty_nonForcedParam hcardgt
      field := bB
      mean := mean_of_le hρ bC
      union := ?_
      beta := beta_of_le hQpos bF hρ2pos
      betab := betab_of_le hQpos bG hρ4pos
      curve := ?_
      inner := ?_ }
  · -- `hunion`, through `polynomialCarrier_mul_qaryTail_lt_one`
    have hcard : ((PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card : ℝ) ≤
        (Fintype.card F : ℝ) ^ ((d + 1) ^ m) := by
      exact_mod_cast PCP.HarshaSudan.degreeLEPolynomialFinset_card_le_pow_box F m d
    have hBone : (1 : ℝ) ≤ (d : ℝ) + 1 := by norm_num
    exact PCP.HarshaSudan.polynomialCarrier_mul_qaryTail_lt_one
      (PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card ((d + 1) ^ m) m (ρ / 2)
      (Fintype.card F : ℝ) (by positivity) hQ1' hcard (logScale_of_le hρ bD)
      (by
        exact_mod_cast
          carrier_pow_lt_of_linear_le hρ hρ1 hBone hm bE)
  · -- `hcurve`
    have hNFnat := card_le_card_nonForcedParam F (a₂ + p)
    have hsub : ((Fintype.card F - (a₂ + p) : ℕ) : ℝ) =
        (Fintype.card F : ℝ) - ((a₂ + p : ℕ) : ℝ) := by
      have hle : a₂ + p ≤ Fintype.card F := hcardgt.le
      push_cast [Nat.cast_sub hle]
      ring
    have hNF : (Fintype.card F : ℝ) - ((a₂ + p : ℕ) : ℝ) ≤
        (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) := by
      have hc : ((Fintype.card F - (a₂ + p) : ℕ) : ℝ) ≤
          (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) := by exact_mod_cast hNFnat
      rwa [hsub] at hc
    have hkey : (d : ℝ) * ((a₂ + p : ℕ) : ℝ) / ρ ^ 2 ≤
        (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) := by linarith
    have hNFpos : (0 : ℝ) < (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) := by
      have := div_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
        (Nat.cast_nonneg (α := ℝ) (a₂ + p))) hρ2pos.le
      linarith
    have hcast : ((d * (a₂ + p) : ℕ) : ℝ) = (d : ℝ) * ((a₂ + p : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact curve_of_le hNFpos hρ2pos hkey
  · -- `hinner`
    have := innerField_of_le hQpos hρ2pos bI
    linarith

/-! ## 4. The schedule exists

A prime field above the threshold, and a sampler slack exponent below `ρ²/2`. -/

/-- The tape sampler's slack `2^{-t}` can be pushed below `ρ²/2`. -/
theorem exists_slack_exponent {ρ : ℝ} (hρ : 0 < ρ) : ∃ t : ℕ, (1 : ℝ) / 2 ^ t ≤ ρ ^ 2 / 2 := by
  obtain ⟨t, htlt⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ρ ^ 2 / 2)
    (by norm_num : ((1 : ℝ) / 2) < 1)
  refine ⟨t, ?_⟩
  have e : ((1 : ℝ) / 2) ^ t = 1 / 2 ^ t := by rw [div_pow, one_pow]
  rw [e] at htlt
  exact htlt.le

/-- For a fixed sampler exponent `t` with `2^{-t} ≤ ρ²/2`, there is a prime `q > a₂ + p` with
`q ≤ 2(⌈fieldThreshold …⌉₊ + 1)`, a logarithmic bound on `⌈log₂ q⌉`, and `SideConditions` for
`ZMod q`. This is the quantifier order Lemma 31 uses: `t` depends only on the decoding radius,
while the prime may depend on the circuit and cube dimensions chosen afterwards. -/
theorem exists_feasible_field_at_slack (p a₂ m d c₀ c₁ E t : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : (1 : ℝ) / 2 ^ t ≤
      (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2 / 2) :
    ∃ (q : ℕ) (hq : q.Prime),
      haveI := Fact.mk hq
      Fintype.card (ZMod q) = q ∧ a₂ + p < q ∧
        q ≤ 2 * (⌈fieldThreshold p a₂ m d c₀ c₁ E
          (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)))⌉₊ + 1) ∧
        Nat.clog 2 q ≤
          1 + Nat.clog 2
            (⌈(42 + 16 * Real.exp 2) /
              (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ (c₁ + 4)⌉₊ + 1) +
            (c₁ + 2) * Nat.clog 2 (p + a₂ + m + d + c₀ + E + 3) ∧
        SideConditions (ZMod q) p a₂ m d c₀ c₁ E t
          (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) := by
  set ρ : ℝ := ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hε _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have htρ : (1 : ℝ) / 2 ^ t ≤ ρ ^ 2 / 2 := by simpa only [hρdef] using ht
  let n := ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ + 1
  let q := (compressionPrimeProgram (List.replicate n true)).length
  have hqdef : q = compressionPrimeSearch n := by simp [q, compressionPrimeProgram]
  have hn : max 1 n = n := max_eq_right (by omega)
  obtain ⟨hqp, hqgt, hqupper, _⟩ := compressionPrimeSearch_spec n
  rw [← hqdef] at hqp
  rw [hn, ← hqdef] at hqgt hqupper
  refine ⟨q, hqp, ?_⟩
  have : Fact (Nat.Prime q) := Fact.mk hqp
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hthr : fieldThreshold p a₂ m d c₀ c₁ E ρ ≤ (Fintype.card (ZMod q) : ℝ) := by
    rw [hcard]
    refine le_trans (Nat.le_ceil _) ?_
    have hceil : ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ ≤ q := by omega
    exact_mod_cast hceil
  have hqc : a₂ + p < q := by
    have h1 : ((a₂ + p : ℕ) : ℝ) + 1 ≤ (Fintype.card (ZMod q) : ℝ) :=
      le_trans (le_fieldThreshold_of_card_gt p a₂ m d c₀ c₁ E hρ) hthr
    rw [hcard] at h1
    have h2 : ((a₂ + p : ℕ) : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast h2
  have hqclog := clog_bertrandPrime_le_polynomial p a₂ m d c₀ c₁ E hρ hρ1 hqupper
  exact ⟨hcard, hqc, by simpa only [hρdef] using hqupper,
    by simpa only [hρdef] using hqclog,
    sideConditions_of_threshold_le (ZMod q) hρ hρ1 hm q (ZMod.charP q) hqc htρ hthr⟩

/-- **The parameter schedule of §B.2 is satisfiable.**

For every `p, a₂, m ≥ 1, d`, every pair of constants `c₀, c₁` (in
`composedAcceptanceProb_le_of_schedule`, Theorem 17's, from
`Certificate.exists_planePointCertificate`), every inner error numerator `E`, and every outer
soundness `ε ∈ (0,1]`, there are a prime `q` and a slack exponent `t` such that the prime field
`ZMod q` satisfies all the field and parameter hypotheses of
`composedAcceptanceProb_le_of_outerSoundness` (`SideConditions`) at the paper's decoding radius
`ρ = ε^{1/(2p+2)}`. Moreover `a₂ + p < q ≤ 2(⌈fieldThreshold …⌉₊ + 1)`, and `⌈log₂ q⌉` has an
explicit logarithmic bound. -/
theorem exists_feasible_schedule (p a₂ m d c₀ c₁ E : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (q t : ℕ) (hq : q.Prime),
      haveI := Fact.mk hq
      Fintype.card (ZMod q) = q ∧ a₂ + p < q ∧
        q ≤ 2 * (⌈fieldThreshold p a₂ m d c₀ c₁ E
          (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)))⌉₊ + 1) ∧
        Nat.clog 2 q ≤
          1 + Nat.clog 2
            (⌈(42 + 16 * Real.exp 2) /
              (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ (c₁ + 4)⌉₊ + 1) +
            (c₁ + 2) * Nat.clog 2 (p + a₂ + m + d + c₀ + E + 3) ∧
        SideConditions (ZMod q) p a₂ m d c₀ c₁ E t (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) := by
  set ρ : ℝ := ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hε _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  obtain ⟨t, ht⟩ := exists_slack_exponent hρ
  let n := ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ + 1
  let q := (compressionPrimeProgram (List.replicate n true)).length
  have hqdef : q = compressionPrimeSearch n := by simp [q, compressionPrimeProgram]
  have hn : max 1 n = n := max_eq_right (by omega)
  obtain ⟨hqp, hqgt, hqupper, _⟩ := compressionPrimeSearch_spec n
  rw [← hqdef] at hqp
  rw [hn, ← hqdef] at hqgt hqupper
  refine ⟨q, t, hqp, ?_⟩
  have : Fact (Nat.Prime q) := Fact.mk hqp
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hthr : fieldThreshold p a₂ m d c₀ c₁ E ρ ≤ (Fintype.card (ZMod q) : ℝ) := by
    rw [hcard]
    refine le_trans (Nat.le_ceil _) ?_
    have : ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ ≤ q := by omega
    exact_mod_cast this
  have hqc : a₂ + p < q := by
    have h1 : ((a₂ + p : ℕ) : ℝ) + 1 ≤ (Fintype.card (ZMod q) : ℝ) :=
      le_trans (le_fieldThreshold_of_card_gt p a₂ m d c₀ c₁ E hρ) hthr
    rw [hcard] at h1
    have h2 : ((a₂ + p : ℕ) : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast h2
  have hqclog := clog_bertrandPrime_le_polynomial p a₂ m d c₀ c₁ E hρ hρ1 hqupper
  exact ⟨hcard, hqc, by simpa only [hρdef] using hqupper,
    by simpa only [hρdef] using hqclog,
    sideConditions_of_threshold_le (ZMod q) hρ hρ1 hm q (ZMod.charP q) hqc ht hthr⟩

/-! ## 5. The bound of §B.2 at the schedule

`composedAcceptanceProb_le_of_outerSoundness` applied with every field and parameter hypothesis
discharged. Theorem 17's constants come from `Certificate.exists_planePointCertificate`, the
field and the sampler slack from `exists_feasible_schedule`, and `V₂` from Arora–Safra's
`exists_circuitVerifier_spec_tape`, so `hV₂`, `he₂` and `hinner` are proved as well, at
`e₂ = errorDegree h d k / |F| + 2^{-t}`, with `t` the slack exponent of the schedule.

The remaining hypotheses are the inputs of the composition:

* `houter`: the soundness of `V₁`;
* `harith`: the arithmetization of `V₁` (step 1 of the composed verifier); for decision circuits
  it is constructed by `exists_cubeCircuit_block_harith`;
* `hgdeg`, `hplanes`: the answer-format constraints on the prover family;
* the prover family `π`, the block projection, the question and circuit maps. -/

/-- **The soundness bound of §B.2 at a feasible schedule.**

There are a prime `q`, a sampler slack exponent `t`, and Arora–Safra's verifier `V₂` over
`ZMod q` with randomness `r₂ ≤ ⌈log₂ |F|^N⌉ + t`, such that for every outer question map, block
projection, prover family and arithmetization link satisfying `houter`, `hgdeg`, `hplanes` and
`harith`, the composed acceptance probability is at most `(13 + 4·2^p)·ε^{1/(2p+2)}`. Every field
and parameter hypothesis of `composedAcceptanceProb_le_of_outerSoundness` is discharged by
`exists_feasible_schedule`. -/
theorem composedAcceptanceProb_le_of_schedule
    (p m d N hh kk : ℕ) (hd : 0 < d) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (q t : ℕ) (hq : q.Prime),
      haveI := Fact.mk hq
      Fintype.card (ZMod q) = q ∧
      ∃ (r₂ : ℕ) (V₂ : CircuitVerifier (ZMod q)
          (PCP.HarshaSudan.AroraSafra.ArithCircuit (ZMod q) m N hh kk) m (3 + 2) r₂),
        r₂ ≤ Nat.clog 2 (Fintype.card (ZMod q) ^ N) + t ∧
        ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (r : ℕ)
          (bp : PCP.HarshaSudan.AroraSafra.BlockProjection (ZMod q) m p)
          (question : RandTape r → Fin p → Q)
          (circuit : RandTape r → PCP.HarshaSudan.AroraSafra.ArithCircuit (ZMod q) m N hh kk)
          (A : Type) (outerAccept : RandTape r → (Fin p → A) → Bool)
          (π : ComposedProvers (ZMod q) Q m r (3 + 2) p)
          (decode : Fin p → MvPolynomial (Fin m) (ZMod q) → A),
          (∀ σ : Fin p → Q → A,
            Probability.eventProb (fun R : RandTape r =>
              outerAccept R (fun i => σ i (question R i)) = true) ≤ ε) →
          (∀ (R : RandTape r) (forced : Fin (3 + 2 + p) → (Fin m → ZMod q))
            (s : NonForcedParam (ZMod q) (3 + 2 + p)) (w : Fin m → ZMod q),
            (π.curves R (curveOf forced s.1 w)).totalDegree ≤ d * (3 + 2 + p)) →
          (∀ R : RandTape r, PCP.HarshaSudan.PlanesOracleDegreeLE (π.planes R) d) →
          (∀ (R : RandTape r) (j : MvPolynomial (Fin m) (ZMod q)),
            (∀ i, bp.pullback i j ∈
              blockHeavyList π d (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) i (question R i)) →
            V₂.Satisfies (circuit R) j →
            outerAccept R (fun i => decode i (bp.pullback i j)) = true) →
          composedAcceptanceProb V₂ bp question circuit π ≤
            (13 + 4 * 2 ^ p) * ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) := by
  classical
  obtain ⟨c₀, c₁, -, -, h11⟩ := Certificate.exists_planePointCertificate
  obtain ⟨q, t, hqp, hcardq, -, -, -, hsc⟩ :=
    exists_feasible_schedule p (3 + 2) m d c₀ c₁
      (PCP.HarshaSudan.AroraSafra.errorDegree hh d kk) hm ε hε hε1
  refine ⟨q, t, hqp, ?_⟩
  have : Fact (Nat.Prime q) := Fact.mk hqp
  obtain ⟨r₂, V₂, hr₂, hspec⟩ :=
    PCP.HarshaSudan.AroraSafra.exists_circuitVerifier_spec_tape (F := ZMod q) (m := m) (N := N)
      (h := hh) (k := kk) d t
  refine ⟨hcardq, r₂, V₂, hr₂, ?_⟩
  intro Q _ _ r bp question circuit A outerAccept π decode houter hgdeg hplanes harith
  have : Nonempty (NonForcedParam (ZMod q) (3 + 2 + p)) := hsc.nonempty
  exact composedAcceptanceProb_le_of_outerSoundness c₀ c₁ h11 V₂ hspec (by positivity)
    bp question circuit outerAccept ε hε houter π hsc.rho_le_one hd hsc.nonempty.some
    hsc.forced hgdeg hplanes hsc.field hsc.mean hsc.union hsc.beta hsc.betab decode harith
    hsc.curve hsc.inner

/-! ## 6. The prover hypotheses are satisfiable

`hgdeg` is a total-degree bound. The unrestricted form, which quantifies over all coordinate
families `c` and all degree-`d` polynomials `j` and asserts `(bind₁ c j).totalDegree ≤ D`, is
contradictory (`not_forall_bind₁_totalDegree_le`). `hgdeg` and `hplanes` instead constrain only
the answers of the prover family, a format restriction that the encoding enforces, and the zero
prover satisfies both. -/

/-- The prover family answering `0` everywhere. -/
def trivialProvers (F : Type) [Field F] (Q : Type) (m r a₂ p : ℕ) :
    ComposedProvers F Q m r a₂ p where
  block := fun _ _ _ => 0
  point := fun _ _ => 0
  planes := fun _ _ => 0
  curves := fun _ _ => 0

/-- **`hgdeg` and `hplanes` are jointly satisfiable**: the zero prover `trivialProvers` satisfies
both, for all parameters. -/
theorem trivialProvers_hgdeg_hplanes (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (Q : Type) (m r a₂ p d : ℕ) :
    (∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
        (s : NonForcedParam F (a₂ + p)) (w : Fin m → F),
        ((trivialProvers F Q m r a₂ p).curves R (curveOf forced s.1 w)).totalDegree
          ≤ d * (a₂ + p)) ∧
      ∀ R : RandTape r,
        PCP.HarshaSudan.PlanesOracleDegreeLE ((trivialProvers F Q m r a₂ p).planes R) d :=
  ⟨fun _ _ _ _ => by simp [trivialProvers], fun _ _ => by simp [trivialProvers]⟩

end

end AroraSudan
end
end PCP.HarshaSudan
