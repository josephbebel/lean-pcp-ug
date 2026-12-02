import Probability.Hellinger.TotalVariation
import Probability.FDist.Basic

/-!
# Tensorization of Hellinger affinity (Appendix C)

This module proves the analytic bound behind Proposition 4.8 (Appendix C.1) and Proposition 5.4
(Appendix C.2) of Fei, Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness*
(ECCC TR26-179).

The paper's argument (see the proof of Proposition 4.8, "Step 2: tensorization of Hellinger
affinity") is the following chain, for densities `D⁽ⁱ⁾` and a reference density `D₀` on each of
`k` coordinates:

(a) a **pointwise density-ratio bound** `|D⁽ⁱ⁾(X)/D₀(X) - 1| ≤ θ` (Equation (C.3)); we state this
    in the division-free form `|D⁽ⁱ⁾(X) - D₀(X)| ≤ θ · D₀(X)`, which is equivalent wherever
    `D₀(X) > 0` and additionally forces `D⁽ⁱ⁾(X) = 0` where `D₀(X) = 0`;
(b) hence the squared Hellinger distance per coordinate is `≤ θ²/2`, i.e. the Hellinger
    affinity is `≥ 1 - θ²/2`;
(c) hence, by tensorization, the affinity of the two product densities is the product of the
    per-coordinate affinities, so it is `≥ (1 - θ²/2)^k ≥ 1 - kθ²/2` (Bernoulli);
(d) hence, by Cauchy-Schwarz, the total variation distance is `≤ √2 · √(kθ²/2) = θ√k`.

## Use of `Probability.Hellinger`

Nothing here defines a new notion of Hellinger distance.  We build on
`Probability.Hellinger.TotalVariation`:

* `Probability.Hellinger.hellingerOverlap μ ν = ∑ a, √(μ a * ν a)` is the Hellinger
  (Bhattacharyya) *affinity*;
* `Probability.Hellinger.l1Distance μ ν = ∑ a, |μ a - ν a|`;
* `l1Distance_le_two_sqrt_two_mul_sqrt_one_sub_hellinger` is step (d).

The new ingredient proved here is step (c), `hellingerOverlap_piDensity`.  The last section
restates the bound for products of `Probability.FDist`s (`tv_fdistPi_le_theta_mul_sqrt_card`).

## Normalisation convention

`l1Distance` is twice the total variation distance.  The paper's Propositions 4.8 and 5.4
state their conclusions in terms of `TV = ½ ∑ |μ - ν|`, which is `l1Distance / 2`.  The main
lemma `l1Distance_piDensity_le_two_mul_theta_mul_sqrt_card` is therefore stated with the factor
`2` in front:

  `l1Distance (piDensity μ) (piDensity ν) ≤ 2 * θ * √(card ι)`,

which says exactly `TV ≤ θ√k`.  The corollary
`tv_piDensity_le_theta_mul_sqrt_card` states the same bound on `½ · l1Distance` in the TV
normalisation.
-/

open scoped BigOperators

noncomputable section

namespace Hardness.FourToOne

open Probability.Hellinger

/-! ## Elementary real-analysis facts -/

/-- Equation (C.3) of TR26-179, the passage from a density-ratio bound to a square-root bound:
`|√r - 1| ≤ |r - 1|` for every `r ≥ 0`.  (The point is that `|r - 1| = |√r - 1| · (√r + 1)` and
`√r + 1 ≥ 1`.) -/
theorem abs_sqrt_sub_one_le_abs_sub_one {r : ℝ} (hr : 0 ≤ r) :
    |Real.sqrt r - 1| ≤ |r - 1| := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ r = s ^ 2 :=
    ⟨Real.sqrt r, Real.sqrt_nonneg r, (Real.sq_sqrt hr).symm⟩
  rw [Real.sqrt_sq hs0]
  have hfac : |s ^ 2 - 1| = |s - 1| * (s + 1) := by
    rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ s + 1)]
  rw [hfac]
  nlinarith [abs_nonneg (s - 1)]

/-- Bernoulli's inequality in the form used in Appendix C: `1 - k x ≤ (1 - x)^k` whenever
`x ≤ 2`.  This is `one_add_mul_le_pow` with `a = -x`. -/
theorem one_sub_nsmul_le_one_sub_pow {x : ℝ} (hx : x ≤ 2) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  have h := one_add_mul_le_pow (a := -x) (by linarith) k
  have hl : 1 + (k : ℝ) * (-x) = 1 - (k : ℝ) * x := by ring
  have hr : (1 : ℝ) + -x = 1 - x := by ring
  rwa [hl, hr] at h

/-- The pointwise step (a) ⇒ (b) of Appendix C, division-free: if `|p - q| ≤ θ q` with
`p, q ≥ 0`, then `(√p - √q)² ≤ θ² q`.

This is the square-root form of Equation (C.3): dividing by `q` it reads
`(√(p/q) - 1)² ≤ (p/q - 1)² ≤ θ²`. -/
theorem sq_sqrt_sub_sqrt_le_of_abs_sub_le {p q θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : |p - q| ≤ θ * q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ θ ^ 2 * q := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ p = s ^ 2 :=
    ⟨Real.sqrt p, Real.sqrt_nonneg p, (Real.sq_sqrt hp).symm⟩
  obtain ⟨t, ht0, rfl⟩ : ∃ t, 0 ≤ t ∧ q = t ^ 2 :=
    ⟨Real.sqrt q, Real.sqrt_nonneg q, (Real.sq_sqrt hq).symm⟩
  rw [Real.sqrt_sq hs0, Real.sqrt_sq ht0]
  by_cases htz : t = 0
  · subst htz
    have hs : s ^ 2 ≤ 0 := by simpa using le_trans (le_abs_self _) h
    nlinarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
    have ht2pos : (0 : ℝ) < t ^ 2 := by positivity
    have h2 : (s ^ 2 - t ^ 2) ^ 2 ≤ θ ^ 2 * t ^ 2 * t ^ 2 := by
      nlinarith [sq_abs (s ^ 2 - t ^ 2), abs_nonneg (s ^ 2 - t ^ 2), h]
    have haux : 0 ≤ (s - t) ^ 2 * (s ^ 2 + 2 * s * t) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg hs0 ht0, sq_nonneg s])
    have h3 : (s - t) ^ 2 * t ^ 2 ≤ θ ^ 2 * t ^ 2 * t ^ 2 := by nlinarith [haux, h2]
    exact le_of_mul_le_mul_right h3 ht2pos

/-! ## Step (a) ⇒ (b): one coordinate -/

variable {A : Type*} [Fintype A]

/-- Step (a) ⇒ (b) of the Appendix C chain, for a single coordinate: a pointwise density-ratio
bound `|μ a - ν a| ≤ θ ν a` forces the Hellinger affinity to satisfy `H(μ,ν) ≥ 1 - θ²/2`
(equivalently, the squared Hellinger distance is at most `θ²/2`). -/
theorem one_sub_hellingerOverlap_le_of_abs_sub_le
    (μ ν : A → ℝ) (θ : ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a = 1) (hν_sum : ∑ a : A, ν a = 1)
    (hratio : ∀ a, |μ a - ν a| ≤ θ * ν a) :
    1 - hellingerOverlap μ ν ≤ θ ^ 2 / 2 := by
  have key := sum_sqrt_sub_sq_eq_two_sub_two_hellinger μ ν hμ hν hμ_sum hν_sum
  have hb : ∑ a : A, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 ≤ ∑ a : A, θ ^ 2 * ν a :=
    Finset.sum_le_sum fun a _ => sq_sqrt_sub_sqrt_le_of_abs_sub_le (hμ a) (hν a) (hratio a)
  rw [← Finset.mul_sum, hν_sum, mul_one, key] at hb
  linarith

/-! ## Product densities -/

/-- The product (Cartesian-product) density `∏ᵢ μᵢ` on `∀ i, A i`.  This is the `Mᴘ` and
`D₀^{⊗k}` of the proof of Proposition 4.8. -/
def piDensity {ι : Type*} [Fintype ι] {A : ι → Type*} (μ : ∀ i, A i → ℝ) :
    (∀ i, A i) → ℝ := fun x => ∏ i, μ i (x i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- A product of nonnegative densities is nonnegative. -/
theorem piDensity_nonneg (μ : ∀ i, A i → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (x : ∀ i, A i) :
    0 ≤ piDensity μ x :=
  Finset.prod_nonneg fun i _ => hμ i (x i)

/-- The total mass of a product density is the product of the total masses. -/
theorem sum_piDensity (μ : ∀ i, A i → ℝ) :
    ∑ x : (∀ i, A i), piDensity μ x = ∏ i, ∑ a : A i, μ i a :=
  (Fintype.prod_sum (fun i (a : A i) => μ i a)).symm

/-- A product of probability densities is a probability density. -/
theorem sum_piDensity_eq_one (μ : ∀ i, A i → ℝ) (hμ_sum : ∀ i, ∑ a : A i, μ i a = 1) :
    ∑ x : (∀ i, A i), piDensity μ x = 1 := by
  rw [sum_piDensity]
  simp [hμ_sum]

/-! ## Step (c): tensorization of the Hellinger affinity -/

/-- **Tensorization of Hellinger affinity**: Step 2 of the proof of Proposition 4.8 of
TR26-179, and the same step inside Proposition 5.4.

The Hellinger (Bhattacharyya) affinity of two product densities is the product of the
per-coordinate affinities:

`∑ₓ √(∏ᵢ μᵢ(xᵢ) · ∏ᵢ νᵢ(xᵢ)) = ∏ᵢ ∑ₐ √(μᵢ(a) νᵢ(a))`.

No normalisation is needed; only pointwise nonnegativity. -/
theorem hellingerOverlap_piDensity (μ ν : ∀ i, A i → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a) :
    hellingerOverlap (piDensity μ) (piDensity ν) = ∏ i, hellingerOverlap (μ i) (ν i) := by
  unfold hellingerOverlap piDensity
  rw [Fintype.prod_sum (fun i (a : A i) => Real.sqrt (μ i a * ν i a))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Real.sqrt_prod _ fun i _ => mul_nonneg (hμ i (x i)) (hν i (x i))

/-- The affinity of a product density against a product density, bounded below coordinatewise:
if every coordinate has affinity at least `c ≥ 0`, the product has affinity at least
`c ^ (card ι)`. -/
theorem pow_card_le_hellingerOverlap_piDensity (μ ν : ∀ i, A i → ℝ) (c : ℝ)
    (hc : 0 ≤ c)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hcoord : ∀ i, c ≤ hellingerOverlap (μ i) (ν i)) :
    c ^ Fintype.card ι ≤ hellingerOverlap (piDensity μ) (piDensity ν) := by
  rw [hellingerOverlap_piDensity μ ν hμ hν]
  have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (f := fun _ => c)
    (g := fun i => hellingerOverlap (μ i) (ν i)) (fun _ _ => hc) fun i _ => hcoord i
  simpa [Finset.prod_const, Finset.card_univ] using h

/-- **Steps (a) ⇒ (b) ⇒ (c)** of Appendix C: under the pointwise density-ratio bound, the
Hellinger deficit of the two product densities is at most `k θ² / 2`, where `k = card ι`.

This is the displayed inequality

  `∑_X √(Mᴘ(X) · D₀^{⊗k}(X)) ≥ (1 - θ²/2)^k ≥ 1 - k θ²/2`

of the proof of Proposition 4.8, rearranged. -/
theorem one_sub_hellingerOverlap_piDensity_le (μ ν : ∀ i, A i → ℝ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hμ_sum : ∀ i, ∑ a : A i, μ i a = 1) (hν_sum : ∀ i, ∑ a : A i, ν i a = 1)
    (hratio : ∀ i a, |μ i a - ν i a| ≤ θ * ν i a) :
    1 - hellingerOverlap (piDensity μ) (piDensity ν)
      ≤ (Fintype.card ι : ℝ) * (θ ^ 2 / 2) := by
  have hθsq : θ ^ 2 ≤ 1 := by nlinarith
  have hc0 : (0 : ℝ) ≤ 1 - θ ^ 2 / 2 := by linarith
  have hcoord : ∀ i, 1 - θ ^ 2 / 2 ≤ hellingerOverlap (μ i) (ν i) := by
    intro i
    have := one_sub_hellingerOverlap_le_of_abs_sub_le (μ i) (ν i) θ (hμ i) (hν i)
      (hμ_sum i) (hν_sum i) (hratio i)
    linarith
  have hprod := pow_card_le_hellingerOverlap_piDensity μ ν (1 - θ ^ 2 / 2) hc0 hμ hν hcoord
  have hbern := one_sub_nsmul_le_one_sub_pow (x := θ ^ 2 / 2) (by linarith) (Fintype.card ι)
  linarith

/-! ## Step (d): the end-to-end bound -/

/-- **The analytic bound behind Proposition 4.8 (Appendix C.1) and Proposition 5.4
(Appendix C.2) of TR26-179.**

Hypotheses: `μ i` and `ν i` are probability densities on the finite type `A i` for each
coordinate `i`, and each coordinate obeys the pointwise density-ratio bound of Equation (C.3) in
the division-free form `|μ i a - ν i a| ≤ θ · ν i a` (which, where `ν i a > 0`, is exactly
`|μ i a / ν i a - 1| ≤ θ`).

Conclusion: the two product densities satisfy `‖·‖₁ ≤ 2 θ √k` with `k = card ι`.

**Normalisation:** `l1Distance` is `∑ |μ - ν|`, i.e. *twice* the total variation distance.  So
this states the paper's `TV ≤ θ √k`; see `tv_piDensity_le_theta_mul_sqrt_card` for the same
bound written with the `½` factor.

In the paper's application (Proposition 4.8) `θ = 2^{2q₁+2q₂} β`, `ν` is the uniform density
`D₀` on `(𝔽₂^{q₂})³` in each coordinate, `μ i = D⁽ⁱ⁾`, and `k` is the number of triples; the
conclusion is `TV(Mᴘ, D₀^{⊗k}) ≤ 2^{2q₁+2q₂} β √k`. -/
theorem l1Distance_piDensity_le_two_mul_theta_mul_sqrt_card
    (μ ν : ∀ i, A i → ℝ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hμ_sum : ∀ i, ∑ a : A i, μ i a = 1) (hν_sum : ∀ i, ∑ a : A i, ν i a = 1)
    (hratio : ∀ i a, |μ i a - ν i a| ≤ θ * ν i a) :
    l1Distance (piDensity μ) (piDensity ν) ≤ 2 * θ * Real.sqrt (Fintype.card ι) := by
  have hdef := one_sub_hellingerOverlap_piDensity_le μ ν θ hθ0 hθ1 hμ hν hμ_sum hν_sum hratio
  have hcs := l1Distance_le_two_sqrt_two_mul_sqrt_one_sub_hellinger
    (piDensity μ) (piDensity ν)
    (piDensity_nonneg μ hμ) (piDensity_nonneg ν hν)
    (sum_piDensity_eq_one μ hμ_sum) (sum_piDensity_eq_one ν hν_sum)
  have hmono : Real.sqrt (2 * (1 - hellingerOverlap (piDensity μ) (piDensity ν)))
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * θ ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsplit : Real.sqrt ((Fintype.card ι : ℝ) * θ ^ 2)
      = Real.sqrt (Fintype.card ι) * θ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hθ0]
  rw [hsplit] at hmono
  nlinarith [Real.sqrt_nonneg ((Fintype.card ι : ℝ))]

/-- Total-variation form of `l1Distance_piDensity_le_two_mul_theta_mul_sqrt_card`: with
`TV = ½ ∑ |μ - ν|`, the product densities satisfy `TV ≤ θ √k`.  This is the last display of the
proof of Proposition 4.8. -/
theorem tv_piDensity_le_theta_mul_sqrt_card
    (μ ν : ∀ i, A i → ℝ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hμ_sum : ∀ i, ∑ a : A i, μ i a = 1) (hν_sum : ∀ i, ∑ a : A i, ν i a = 1)
    (hratio : ∀ i a, |μ i a - ν i a| ≤ θ * ν i a) :
    l1Distance (piDensity μ) (piDensity ν) / 2 ≤ θ * Real.sqrt (Fintype.card ι) := by
  have := l1Distance_piDensity_le_two_mul_theta_mul_sqrt_card μ ν θ hθ0 hθ1 hμ hν
    hμ_sum hν_sum hratio
  linarith

/-! ## `Fin k` specialisation

The paper indexes its coordinates by `[k]`; this is the same statement with `ι = Fin k`. -/

/-- `l1Distance_piDensity_le_two_mul_theta_mul_sqrt_card` over `k` coordinates indexed by
`Fin k`: the form in which Propositions 4.8 and 5.4 apply it. -/
theorem l1Distance_piDensity_fin_le {k : ℕ} {B : Fin k → Type*} [∀ i, Fintype (B i)]
    (μ ν : ∀ i, B i → ℝ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hμ_sum : ∀ i, ∑ a : B i, μ i a = 1) (hν_sum : ∀ i, ∑ a : B i, ν i a = 1)
    (hratio : ∀ i a, |μ i a - ν i a| ≤ θ * ν i a) :
    l1Distance (piDensity μ) (piDensity ν) ≤ 2 * θ * Real.sqrt k := by
  have := l1Distance_piDensity_le_two_mul_theta_mul_sqrt_card μ ν θ hθ0 hθ1 hμ hν
    hμ_sum hν_sum hratio
  simpa using this

/-! ## The `FDist` form

The games of TR26-179 are built over `Probability.FDist`, so the bound above is restated here in
that language.  `FDist.tv` is already the `½`-normalised total variation distance, so the
`FDist` bound has no factor of `2`. -/

open Probability in
/-- The `ι`-indexed independent product of finite distributions.  (`FDist.prod` is the binary
case and `FDist.iid` the non-dependent `Fin n`-fold case; this is the dependent `Pi` version the
product distributions `Mᴘ` and `D₀^{⊗k}` of Appendix C need.) -/
def fdistPi (μ : ∀ i, FDist (A i)) : FDist (∀ i, A i) where
  p := fun x => ∏ i, (μ i).p (x i)
  mass_one := by
    rw [← Fintype.prod_sum fun i (a : A i) => (μ i).p a]
    simp [fun i => (μ i).mass_one]

open Probability in
/-- The point masses of `fdistPi` are the `piDensity` of the point masses. -/
@[simp]
theorem coe_fdistPi_p (μ : ∀ i, FDist (A i)) (x : ∀ i, A i) :
    (((fdistPi μ).p x : NNReal) : ℝ) = piDensity (fun i a => (((μ i).p a : NNReal) : ℝ)) x := by
  simp [fdistPi, piDensity, NNReal.coe_prod]

open Probability in
/-- `FDist.tv` is half the `l1Distance` of the real-valued point-mass functions. -/
theorem tv_eq_l1Distance_div_two {B : Type*} [Fintype B] (μ ν : FDist B) :
    FDist.tv μ ν = l1Distance (fun a => ((μ.p a : NNReal) : ℝ)) (fun a => ((ν.p a : NNReal) : ℝ))
      / 2 := by
  simp [FDist.tv, l1Distance, div_eq_mul_inv, mul_comm]

open Probability in
/-- **The `FDist` form of the analytic bound** behind Proposition 4.8 (Appendix C.1) and
Proposition 5.4 (Appendix C.2) of TR26-179.

If every coordinate obeys the Equation (C.3) density-ratio bound
`|μᵢ(a) - νᵢ(a)| ≤ θ · νᵢ(a)`, then the independent products satisfy
`tv(∏ μᵢ, ∏ νᵢ) ≤ θ √k` with `k = card ι`.  `FDist.tv` already carries the `½`, so this is the
paper's bound. -/
theorem tv_fdistPi_le_theta_mul_sqrt_card (μ ν : ∀ i, FDist (A i)) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hratio : ∀ i a, |(((μ i).p a : NNReal) : ℝ) - (((ν i).p a : NNReal) : ℝ)|
      ≤ θ * (((ν i).p a : NNReal) : ℝ)) :
    FDist.tv (fdistPi μ) (fdistPi ν) ≤ θ * Real.sqrt (Fintype.card ι) := by
  have hmain := tv_piDensity_le_theta_mul_sqrt_card
    (fun i a => (((μ i).p a : NNReal) : ℝ)) (fun i a => (((ν i).p a : NNReal) : ℝ)) θ hθ0 hθ1
    (fun i a => (((μ i).p a).coe_nonneg)) (fun i a => (((ν i).p a).coe_nonneg))
    (fun i => by
      rw [← NNReal.coe_sum]
      exact_mod_cast congrArg (NNReal.toReal) (μ i).mass_one)
    (fun i => by
      rw [← NNReal.coe_sum]
      exact_mod_cast congrArg (NNReal.toReal) (ν i).mass_one)
    hratio
  have hfun : ∀ ρ : ∀ i, FDist (A i),
      (fun x => (((fdistPi ρ).p x : NNReal) : ℝ))
        = piDensity (fun i a => (((ρ i).p a : NNReal) : ℝ)) :=
    fun ρ => funext fun x => coe_fdistPi_p ρ x
  rw [tv_eq_l1Distance_div_two, hfun μ, hfun ν]
  exact hmain

end Hardness.FourToOne

end
