import Hardness.FourToOne.Prelim.HellingerTensorization

/-!
# Two mixture bounds for §6.5 and §6.6 of TR26-179

This module proves two probability estimates used in TR26-179, *On the Hardness of 4-to-1 Games
with Perfect Completeness*: a corrected form of Lemma 6.38 (§6.5), and a posterior bound that
replaces the redundancy counting of §6.6.  Both are stated over a general finite probability
space and are instantiated in the PCP construction.

## (B1) The corrected covering estimate (Lemma 6.38 of TR26-179)

Under a product reference law `P = ⊗_j P_j` on `∏_j A`, let `φ_j` be the likelihood ratio for
replacing block `j` by an arbitrary probability distribution, and let

  `f = (1/t) Σ_j φ_j`

be the likelihood ratio of the *random-critical-coordinate mixture*.  Let `B` be the tuple of
coordinatewise prefixes `B x = (b_j (x_j))_j` and `g = E_P[f | B]`.  Then

  `E_{μ_B} d_TV(μ(·|B), P(·|B)) = ½ E_P|f − g| ≤ ½ √((K−1)/t)`.

The first step is an equality (`sum_marginal_mul_condTV`), obtained by expanding conditional total
variation.  The second step is a variance computation: the centred block contributions
`φ_j − E[φ_j | b_j]` are independent with mean zero (`sum_piDensity_blockSum_sq`), and since
`0 ≤ φ_j ≤ K` with `E φ_j = 1` each has second moment at most `K − 1`
(`sum_mul_sub_condExp_sq_le`).

The constant `K` is the size of one block.  The per-block set is `𝒜_j = (𝔽₂^{E_j × E_j})^{2ℓ₁}`,
so `K = 2^{18k²ℓ₁}`, with no factor `t` in the exponent.  The manuscript's indices are
inconsistent here (`Hardness/FourToOne/ERRATA.md` E121): the prefix map `π_j` retains the first
`q₀` matrix vectors of block `j` only.  The formalisation therefore takes `K` to be the
cardinality of the single-block alphabet `A` (see `density_le_card_of_uniform`).

Proposition 6.9 of TR26-179 supplies the random-critical-coordinate structure even after fixing
Alice's packet, and `φ_j` here is the likelihood ratio for an *arbitrary* replacement law in block
`j`; so the critical component may have an arbitrary distribution, and its reverse-thinning
conditioning causes no extra difficulty.

## (B2) The posterior bound replacing the redundancy counting of §6.6

With a critical index `c` uniform on `[t]` and, conditional on `c = i`, an observation with density
`h_i ≤ K₀` relative to a reference probability `ν`, put `h = (1/t) Σ_i h_i`.  Then

  `P[h < a] ≤ a`  (`criticalMixture_lowDensity_le`), and
  `P[c = i | observation] ≤ K₀/(t·a)` on the complement  (`criticalPosterior_atom_le`).

Combining, for any family of "bad" index sections `S q` of size at most `m`,

  `P[c ∈ S(observation)] ≤ a + m·K₀/(t·a)`  (`criticalPosterior_section_le`),

and with `m = (3k+1)M`, `a = γ/4`, `t ≥ 16 m K₀/γ²` the excellent mass is at least `γ/2`
(`manyDistinctCritical_implies_massExcellent`).

The section bound can be sharpened: the same hypotheses give `P[c ∈ S(observation)] ≤ m·K₀/t`
directly, without the Markov/Bayes split (`criticalPosterior_section_le_of_card`).  This is at
least as strong for every `a ∈ (0,1]`, and with it the requirement on `t` becomes
`t ≥ 2 m K₀/γ`.

The only hypotheses are the density bound `h_i ≤ K₀` and the cardinality bound `(S q).card ≤ m`
on the section of the bad set over each fixed observation.  The posterior `P[c = i | observation]`
need not be uniform, and integer size classes may have empty support (as parity-infeasible
thinning sizes do), because the size classes enter only through `m`.  The manuscript's counting
argument in §6.6 implicitly assumes a uniform posterior.

## Total-variation convention

Every total variation distance in this file is the half-`L¹` one, matching
`Probability.FDist.tv` and not `Probability.Hellinger.l1Distance` (which is twice it; see the
module `Hardness.FourToOne.Prelim.HellingerTensorization`).  So `condTV` below carries an explicit
`1/2`, and the conclusions `≤ ½√((K−1)/t)` and `≤ a + m K₀/(t a)` are probabilities, not `L¹`
norms.
-/

open scoped BigOperators

noncomputable section

namespace Hardness.FourToOne

/-! ## Elementary expectation inequalities -/

section Expectation

variable {Ω : Type*} [Fintype Ω]

/-- Cauchy–Schwarz for a nonnegative weight: `(∑ P·F)² ≤ (∑ P)·(∑ P·F²)`. -/
theorem sq_sum_weight_mul_le (P F : Ω → ℝ) (hP : ∀ x, 0 ≤ P x) :
    (∑ x, P x * F x) ^ 2 ≤ (∑ x, P x) * ∑ x, P x * F x ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun x => Real.sqrt (P x)) (fun x => Real.sqrt (P x) * F x)
  have e1 : ∀ x : Ω, Real.sqrt (P x) * (Real.sqrt (P x) * F x) = P x * F x := by
    intro x; rw [← mul_assoc, Real.mul_self_sqrt (hP x)]
  have e2 : ∀ x : Ω, Real.sqrt (P x) ^ 2 = P x := fun x => Real.sq_sqrt (hP x)
  have e3 : ∀ x : Ω, (Real.sqrt (P x) * F x) ^ 2 = P x * F x ^ 2 := by
    intro x; rw [mul_pow, Real.sq_sqrt (hP x)]
  simp only [e1, e2, e3] at h
  exact h

/-- Jensen / Cauchy–Schwarz for a probability weight: `E|F| ≤ √(E F²)`. -/
theorem sum_weight_abs_le_sqrt (P F : Ω → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) :
    ∑ x, P x * |F x| ≤ Real.sqrt (∑ x, P x * F x ^ 2) := by
  have h := sq_sum_weight_mul_le P (fun x => |F x|) hP
  rw [hP1, one_mul] at h
  simp only [sq_abs] at h
  have hnn : 0 ≤ ∑ x, P x * |F x| :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (abs_nonneg _)
  calc ∑ x, P x * |F x| = Real.sqrt ((∑ x, P x * |F x|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (∑ x, P x * F x ^ 2) := Real.sqrt_le_sqrt h

end Expectation

/-! ## Conditional expectation along a finite coarsening -/

section CondExp

variable {Ω : Type*} [Fintype Ω] {𝔅 : Type*} [Fintype 𝔅] [DecidableEq 𝔅]

/-- The fibre `b⁻¹(β)` of a finite coarsening `b`. -/
def blockFiber (b : Ω → 𝔅) (β : 𝔅) : Finset Ω :=
  Finset.univ.filter fun x => b x = β

theorem mem_blockFiber {b : Ω → 𝔅} {β : 𝔅} {x : Ω} : x ∈ blockFiber b β ↔ b x = β := by
  simp [blockFiber]

/-- The conditional expectation `E_P[F | b = β]`, with the Lean convention `y / 0 = 0` making it
`0` on fibres of zero mass. -/
def condExp (P : Ω → ℝ) (b : Ω → 𝔅) (F : Ω → ℝ) (β : 𝔅) : ℝ :=
  (∑ x ∈ blockFiber b β, P x * F x) / ∑ x ∈ blockFiber b β, P x

/-- A fibre of zero mass carries no weight at all. -/
theorem sum_blockFiber_eq_zero {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) {b : Ω → 𝔅} {β : 𝔅}
    (h : ∑ x ∈ blockFiber b β, P x = 0) (F : Ω → ℝ) :
    ∑ x ∈ blockFiber b β, P x * F x = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hP y).1 h
  exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]

/-- The defining identity of `condExp`: the fibre mass times the conditional expectation is the
unnormalised fibre integral. -/
theorem sum_blockFiber_mul_condExp {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (b : Ω → 𝔅) (F : Ω → ℝ)
    (β : 𝔅) :
    (∑ x ∈ blockFiber b β, P x) * condExp P b F β = ∑ x ∈ blockFiber b β, P x * F x := by
  by_cases hm : (∑ x ∈ blockFiber b β, P x) = 0
  · rw [hm, zero_mul, sum_blockFiber_eq_zero hP hm]
  · rw [condExp, mul_div_cancel₀ _ hm]

/-- **Tower property.**  For any function `G` of the coarsening,
`E[E[F|b]·G(b)] = E[F·G(b)]`. -/
theorem sum_mul_condExp_mul {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (b : Ω → 𝔅) (F : Ω → ℝ)
    (G : 𝔅 → ℝ) :
    ∑ x, P x * (condExp P b F (b x) * G (b x)) = ∑ x, P x * (F x * G (b x)) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ b fun x => P x * (condExp P b F (b x) * G (b x)),
    ← Finset.sum_fiberwise Finset.univ b fun x => P x * (F x * G (b x))]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hL : ∀ x ∈ blockFiber b β, P x * (condExp P b F (b x) * G (b x))
      = P x * (condExp P b F β * G β) := by
    intro x hx; rw [mem_blockFiber.1 hx]
  have hR : ∀ x ∈ blockFiber b β, P x * (F x * G (b x)) = P x * F x * G β := by
    intro x hx; rw [mem_blockFiber.1 hx, mul_assoc]
  show ∑ x ∈ blockFiber b β, _ = ∑ x ∈ blockFiber b β, _
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, ← Finset.sum_mul]
  rw [← mul_assoc, ← Finset.sum_mul, sum_blockFiber_mul_condExp hP]

/-- The conditional expectation preserves the mean. -/
theorem sum_mul_condExp {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (b : Ω → 𝔅) (F : Ω → ℝ) :
    ∑ x, P x * condExp P b F (b x) = ∑ x, P x * F x := by
  have := sum_mul_condExp_mul hP b F (fun _ => 1)
  simpa using this

/-- `E[F · E[F|b]] = E[E[F|b]²]`. -/
theorem sum_mul_condExp_sq {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (b : Ω → 𝔅) (F : Ω → ℝ) :
    ∑ x, P x * condExp P b F (b x) ^ 2 = ∑ x, P x * (F x * condExp P b F (b x)) := by
  have := sum_mul_condExp_mul hP b F (condExp P b F)
  simpa [sq] using this

/-- **Conditional variance decomposition.**
`E[(F − E[F|b])²] = E[F²] − E[E[F|b]²]`. -/
theorem sum_mul_sub_condExp_sq {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (b : Ω → 𝔅) (F : Ω → ℝ) :
    ∑ x, P x * (F x - condExp P b F (b x)) ^ 2
      = (∑ x, P x * F x ^ 2) - ∑ x, P x * condExp P b F (b x) ^ 2 := by
  have hexp : ∀ x : Ω, P x * (F x - condExp P b F (b x)) ^ 2
      = P x * F x ^ 2 - 2 * (P x * (F x * condExp P b F (b x)))
        + P x * condExp P b F (b x) ^ 2 := by
    intro x; ring
  simp only [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_mul_condExp_sq hP b F]
  ring

/-- **The per-block second-moment bound of (B1).**  If `F` is a probability
density relative to `P` with `0 ≤ F ≤ K`, then the centred conditional residual has second moment
at most `K − 1`. -/
theorem sum_mul_sub_condExp_sq_le {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (b : Ω → 𝔅) (F : Ω → ℝ) (K : ℝ) (hF0 : ∀ x, 0 ≤ F x) (hFK : ∀ x, F x ≤ K)
    (hF1 : ∑ x, P x * F x = 1) :
    ∑ x, P x * (F x - condExp P b F (b x)) ^ 2 ≤ K - 1 := by
  have hsq : (∑ x, P x * F x ^ 2) ≤ K := by
    have : ∀ x ∈ (Finset.univ : Finset Ω), P x * F x ^ 2 ≤ K * (P x * F x) := by
      intro x _
      have : P x * F x ^ 2 = (P x * F x) * F x := by ring
      rw [this, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hFK x) (mul_nonneg (hP x) (hF0 x))
    calc (∑ x, P x * F x ^ 2) ≤ ∑ x, K * (P x * F x) := Finset.sum_le_sum this
      _ = K := by rw [← Finset.mul_sum, hF1, mul_one]
  have hone : (1 : ℝ) ≤ ∑ x, P x * condExp P b F (b x) ^ 2 := by
    have hcs := sq_sum_weight_mul_le P (fun x => condExp P b F (b x)) hP
    rw [hP1, one_mul, sum_mul_condExp hP b F, hF1] at hcs
    simpa using hcs
  rw [sum_mul_sub_condExp_sq hP]
  linarith

/-! ## Conditional total variation and the conditional-TV identity -/

/-- The conditional total-variation distance `d_TV(μ(·|b = β), P(·|b = β))`, where `μ` has density
`F` relative to `P`.  **Half-`L¹` convention** (`FDist.tv`, not `l1Distance`). -/
def condTV (P : Ω → ℝ) (b : Ω → 𝔅) (F : Ω → ℝ) (β : 𝔅) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ blockFiber b β,
    |P x * F x / (∑ y ∈ blockFiber b β, P y * F y) - P x / ∑ y ∈ blockFiber b β, P y|

/-- The fibrewise form of `sum_marginal_mul_condTV`: the `B`-marginal mass of a fibre times
the conditional total variation on it equals `½ ∫ |F − E[F|b]|` over that fibre. -/
theorem marginal_mul_condTV {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) {F : Ω → ℝ} (hF : ∀ x, 0 ≤ F x)
    (b : Ω → 𝔅) (β : 𝔅) :
    (∑ x ∈ blockFiber b β, P x * F x) * condTV P b F β
      = (1 / 2 : ℝ) * ∑ x ∈ blockFiber b β, P x * |F x - condExp P b F β| := by
  set m := ∑ x ∈ blockFiber b β, P x with hm_def
  set n := ∑ x ∈ blockFiber b β, P x * F x with hn_def
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hF x)
  by_cases hm : m = 0
  · -- the fibre is null
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hP y).1 hm
    have hn : n = 0 := sum_blockFiber_eq_zero hP hm F
    rw [hn, zero_mul]
    symm
    rw [mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]
  · by_cases hnz : n = 0
    · -- zero mixture mass on the fibre: every point of it has `P x * F x = 0`
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        fun y _ => mul_nonneg (hP y) (hF y)).1 hnz
      have hce : condExp P b F β = 0 := by
        rw [condExp, ← hn_def, hnz, zero_div]
      rw [hnz, zero_mul, hce]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [sub_zero, abs_of_nonneg (hF x)]
      exact hz x hx
    · have hnpos : 0 < n := lt_of_le_of_ne hn0 (Ne.symm hnz)
      have hce : condExp P b F β = n / m := by rw [condExp, ← hm_def, ← hn_def]
      have hterm : ∀ x ∈ blockFiber b β,
          n * |P x * F x / n - P x / m| = P x * |F x - n / m| := by
        intro x _
        have h1 : n * |P x * F x / n - P x / m| = |n * (P x * F x / n - P x / m)| := by
          rw [abs_mul, abs_of_pos hnpos]
        have key : n * (P x * F x / n - P x / m) = P x * (F x - n / m) := by
          field_simp
        rw [h1, key, abs_mul, abs_of_nonneg (hP x)]
      rw [condTV, ← hm_def, ← hn_def, hce]
      rw [← mul_assoc, mul_comm n (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl hterm)

/-- **The conditional-TV identity of (B1): an equality, not a bound.**
`E_{μ_B} d_TV(μ(·|B), P(·|B)) = ½ E_P|f − E_P[f|B]|`, obtained by directly expanding conditional
total variation.  `condTV` uses the half-`L¹` normalisation. -/
theorem sum_marginal_mul_condTV {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) {F : Ω → ℝ} (hF : ∀ x, 0 ≤ F x)
    (b : Ω → 𝔅) :
    ∑ β, (∑ x ∈ blockFiber b β, P x * F x) * condTV P b F β
      = (1 / 2 : ℝ) * ∑ x, P x * |F x - condExp P b F (b x)| := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ b fun x => P x * |F x - condExp P b F (b x)|,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [marginal_mul_condTV hP hF b β]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_blockFiber.1 hx]

/-- If `h` satisfies the defining identity of the conditional expectation on every fibre, then it
agrees with `E[F|b]` `P`-almost everywhere, so the two `L¹` errors coincide. -/
theorem sum_abs_sub_condExp_eq {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (b : Ω → 𝔅) (F : Ω → ℝ)
    (h : 𝔅 → ℝ)
    (hh : ∀ β, (∑ x ∈ blockFiber b β, P x) * h β = ∑ x ∈ blockFiber b β, P x * F x) :
    ∑ x, P x * |F x - condExp P b F (b x)| = ∑ x, P x * |F x - h (b x)| := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ b fun x => P x * |F x - condExp P b F (b x)|,
    ← Finset.sum_fiberwise Finset.univ b fun x => P x * |F x - h (b x)|]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hm : (∑ x ∈ blockFiber b β, P x) = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hP y).1 hm
    show ∑ x ∈ blockFiber b β, _ = ∑ x ∈ blockFiber b β, _
    rw [Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul],
      Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]]
  · have hce : condExp P b F β = h β := by
      rw [condExp, ← hh β, mul_comm, mul_div_assoc, div_self hm, mul_one]
    show ∑ x ∈ blockFiber b β, _ = ∑ x ∈ blockFiber b β, _
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mem_blockFiber.1 hx, hce]

end CondExp

/-! ## Product measures: marginalisation and the variance of a block average -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Fintype A]

/-- Marginalisation of a product weight against a function of one coordinate:
`∑_x (∏_i H_i(x_i))·G(x_j) = (∑_a H_j(a)G(a))·∏_{i ≠ j} ∑_a H_i(a)`. -/
theorem sum_prod_mul_single (H : ι → A → ℝ) (G : A → ℝ) (j : ι) :
    (∑ x : ι → A, (∏ i, H i (x i)) * G (x j))
      = (∑ a, H j a * G a) * ∏ i ∈ Finset.univ.erase j, ∑ a, H i a := by
  classical
  set H' : ι → A → ℝ := fun i a => H i a * (if i = j then G a else 1) with hH'
  have hpt : ∀ x : ι → A, (∏ i, H' i (x i)) = (∏ i, H i (x i)) * G (x j) := by
    intro x
    rw [hH']
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j fun i => G (x i)]
    simp
  have hsum : ∀ i : ι, (∑ a, H' i a) = if i = j then ∑ a, H j a * G a else ∑ a, H i a := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [hH']
    · simp [hH', hij]
  calc (∑ x : ι → A, (∏ i, H i (x i)) * G (x j))
      = ∑ x : ι → A, ∏ i, H' i (x i) := by
        refine Finset.sum_congr rfl fun x _ => (hpt x).symm
    _ = ∏ i, ∑ a, H' i a := (Fintype.prod_sum H').symm
    _ = (∑ a, H' j a) * ∏ i ∈ Finset.univ.erase j, ∑ a, H' i a :=
        (Finset.mul_prod_erase Finset.univ (fun i => ∑ a, H' i a) (Finset.mem_univ j)).symm
    _ = (∑ a, H j a * G a) * ∏ i ∈ Finset.univ.erase j, ∑ a, H i a := by
        rw [hsum j]
        simp only [if_pos rfl]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hsum i, if_neg (Finset.ne_of_mem_erase hi)]

/-- Marginalisation against a function of one coordinate, for a product *probability* density. -/
theorem sum_piDensity_mul_single (P : ι → A → ℝ) (hP : ∀ i, ∑ a, P i a = 1) (G : A → ℝ) (j : ι) :
    (∑ x : ι → A, piDensity P x * G (x j)) = ∑ a, P j a * G a := by
  have h := sum_prod_mul_single P G j
  simp only [piDensity]
  rw [h, Finset.prod_congr rfl fun i _ => hP i]
  simp

/-- **Independence:** under a product probability density, functions of distinct coordinates are
uncorrelated. -/
theorem sum_piDensity_mul_pair (P : ι → A → ℝ) (hP : ∀ i, ∑ a, P i a = 1)
    (G₁ G₂ : A → ℝ) {j k : ι} (hjk : j ≠ k) :
    (∑ x : ι → A, piDensity P x * (G₁ (x j) * G₂ (x k)))
      = (∑ a, P j a * G₁ a) * ∑ a, P k a * G₂ a := by
  classical
  set H' : ι → A → ℝ :=
    fun i a => P i a * (if i = j then G₁ a else 1) * (if i = k then G₂ a else 1) with hH'
  have hpt : ∀ x : ι → A, (∏ i, H' i (x i)) = piDensity P x * (G₁ (x j) * G₂ (x k)) := by
    intro x
    rw [hH']
    simp only [piDensity]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ j fun i => G₁ (x i),
      Finset.prod_ite_eq' Finset.univ k fun i => G₂ (x i)]
    simp [mul_assoc]
  have hsum : ∀ i : ι, i ≠ j → i ≠ k → (∑ a, H' i a) = 1 := by
    intro i hij hik
    simp [hH', hij, hik, hP i]
  have hj : (∑ a, H' j a) = ∑ a, P j a * G₁ a := by
    simp [hH', hjk, Ne.symm hjk]
  have hk : (∑ a, H' k a) = ∑ a, P k a * G₂ a := by
    simp [hH', hjk, Ne.symm hjk]
  calc (∑ x : ι → A, piDensity P x * (G₁ (x j) * G₂ (x k)))
      = ∑ x : ι → A, ∏ i, H' i (x i) := by
        refine Finset.sum_congr rfl fun x _ => (hpt x).symm
    _ = ∏ i, ∑ a, H' i a := (Fintype.prod_sum H').symm
    _ = ∏ i ∈ ({j, k} : Finset ι), ∑ a, H' i a := by
        refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hsum i hi.1 hi.2
    _ = (∑ a, P j a * G₁ a) * ∑ a, P k a * G₂ a := by
        rw [Finset.prod_pair hjk, hj, hk]

/-- **The variance of a sum of independent centred blocks.**  If each `Z i` has mean zero under
`P i`, then `E[(∑_i Z_i(x_i))²] = ∑_i E[Z_i²]`. -/
theorem sum_piDensity_blockSum_sq (P : ι → A → ℝ) (hP : ∀ i, ∑ a, P i a = 1)
    (Z : ι → A → ℝ) (hZ : ∀ i, ∑ a, P i a * Z i a = 0) :
    (∑ x : ι → A, piDensity P x * (∑ i, Z i (x i)) ^ 2) = ∑ i, ∑ a, P i a * Z i a ^ 2 := by
  classical
  have hexp : ∀ x : ι → A,
      piDensity P x * (∑ i, Z i (x i)) ^ 2
        = ∑ i, ∑ k, piDensity P x * (Z i (x i) * Z k (x k)) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · have := sum_piDensity_mul_single P hP (fun a => Z i a * Z i a) i
    simpa [sq, mul_assoc] using this
  · intro k _ hki
    rw [sum_piDensity_mul_pair P hP (Z i) (Z k) (Ne.symm hki), hZ i, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **The `L¹` bound for the average of independent centred blocks.**  If each block residual has
second moment at most `σ`, then the average of `t = card ι` of them has `L¹` norm at most
`√(σ/t)`. -/
theorem sum_piDensity_blockAvg_abs_le [Nonempty ι] (P : ι → A → ℝ) (hPnn : ∀ i a, 0 ≤ P i a)
    (hP : ∀ i, ∑ a, P i a = 1) (Z : ι → A → ℝ) (hZ : ∀ i, ∑ a, P i a * Z i a = 0)
    (σ : ℝ) (hvar : ∀ i, ∑ a, P i a * Z i a ^ 2 ≤ σ) :
    (∑ x : ι → A, piDensity P x * |(∑ i, Z i (x i)) / (Fintype.card ι : ℝ)|)
      ≤ Real.sqrt (σ / (Fintype.card ι : ℝ)) := by
  classical
  have htpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hd0 : ∀ x : ι → A, 0 ≤ piDensity P x := fun x => piDensity_nonneg P hPnn x
  have hd1 : (∑ x : ι → A, piDensity P x) = 1 := sum_piDensity_eq_one P hP
  have hmain := sum_weight_abs_le_sqrt (piDensity P)
    (fun x => (∑ i, Z i (x i)) / (Fintype.card ι : ℝ)) hd0 hd1
  refine hmain.trans (Real.sqrt_le_sqrt ?_)
  have hsq : ∀ x : ι → A,
      piDensity P x * ((∑ i, Z i (x i)) / (Fintype.card ι : ℝ)) ^ 2
        = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (piDensity P x * (∑ i, Z i (x i)) ^ 2) := by
    intro x
    field_simp
  rw [Finset.sum_congr rfl fun x _ => hsq x, ← Finset.mul_sum,
    sum_piDensity_blockSum_sq P hP Z hZ]
  have hb : (∑ i, ∑ a, P i a * Z i a ^ 2) ≤ (Fintype.card ι : ℝ) * σ := by
    calc (∑ i, ∑ a, P i a * Z i a ^ 2) ≤ ∑ _i : ι, σ := Finset.sum_le_sum fun i _ => hvar i
      _ = (Fintype.card ι : ℝ) * σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinv : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ := by positivity
  calc ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ a, P i a * Z i a ^ 2
      ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ((Fintype.card ι : ℝ) * σ) :=
        mul_le_mul_of_nonneg_left hb hinv
    _ = σ / (Fintype.card ι : ℝ) := by field_simp

end Product

/-! ## The corrected covering estimate (Lemma 6.38) -/

section Covering

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Fintype A]
variable {𝔅 : Type*} [Fintype 𝔅] [DecidableEq 𝔅]

/-- The coordinatewise prefix map `B x = (b_j(x_j))_j`. -/
def prefixMap (b : ι → A → 𝔅) : (ι → A) → (ι → 𝔅) := fun x i => b i (x i)

/-- Over a *uniform* single-block reference, any probability density is bounded by the block size.
This is why `K = |𝒜_j| = 2^{18k²ℓ₁}` is the size of one block, with no factor `t` in the
exponent. -/
theorem density_le_card_of_uniform [Nonempty A] (μ : A → ℝ) (hμ0 : ∀ a, 0 ≤ μ a)
    (hμ1 : ∑ a, μ a = 1) (a : A) :
    (Fintype.card A : ℝ) * μ a ≤ (Fintype.card A : ℝ) := by
  have hle : μ a ≤ 1 := by
    rw [← hμ1]
    exact Finset.single_le_sum (f := μ) (fun i _ => hμ0 i) (Finset.mem_univ a)
  have : (0 : ℝ) ≤ (Fintype.card A : ℝ) := by positivity
  nlinarith

/-- **The conditional-expectation factorisation for a product law with coordinatewise
coarsening.**  For the mixture numerator `∑_i φ_i(x_i)`, the conditional expectation given the
tuple of block prefixes is the tuple-wise sum of the per-block conditional expectations.  (Stated
in the cleared form `fibre mass × value = fibre integral`, which is exactly the hypothesis that
`sum_abs_sub_condExp_eq` needs.) -/
theorem prod_condExp_blockSum (P : ι → A → ℝ) (hPnn : ∀ i a, 0 ≤ P i a)
    (b : ι → A → 𝔅) (φ : ι → A → ℝ) (β : ι → 𝔅) :
    (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x) * (∑ i, condExp (P i) (b i) (φ i) (β i))
      = ∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * ∑ i, φ i (x i) := by
  classical
  -- the restricted product weight
  set H : ι → A → ℝ := fun i a => P i a * (if b i a = β i then 1 else 0) with hH
  have hHnn : ∀ i a, 0 ≤ H i a := by
    intro i a
    rw [hH]
    exact mul_nonneg (hPnn i a) (by split <;> norm_num)
  have hrestrict : ∀ G : (ι → A) → ℝ,
      (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * G x)
        = ∑ x : ι → A, (∏ i, H i (x i)) * G x := by
    intro G
    rw [blockFiber, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hprod : (∏ i, H i (x i))
        = (∏ i, P i (x i)) * ∏ i, (if b i (x i) = β i then (1 : ℝ) else 0) := by
      rw [hH, ← Finset.prod_mul_distrib]
    have hbool : (∏ i, (if b i (x i) = β i then (1 : ℝ) else 0))
        = if prefixMap b x = β then (1 : ℝ) else 0 := by
      by_cases hx : prefixMap b x = β
      · rw [if_pos hx]
        exact Finset.prod_eq_one fun i _ => if_pos (congrFun hx i)
      · rw [if_neg hx]
        have hex : ∃ i, ¬ b i (x i) = β i := by
          by_contra hcon
          push_neg at hcon
          exact hx (funext hcon)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hprod, hbool]
    by_cases hx : prefixMap b x = β <;> simp [hx, piDensity]
  -- the per-coordinate fibre masses
  set c : ι → ℝ := fun i => ∑ a, H i a with hc
  have hcnn : ∀ i, 0 ≤ c i := fun i => Finset.sum_nonneg fun a _ => hHnn i a
  have hmass : (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x) = ∏ i, c i := by
    have := hrestrict (fun _ => 1)
    simp only [mul_one] at this
    rw [this, ← Fintype.prod_sum H]
  have hnum : ∀ j : ι,
      (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * φ j (x j))
        = (∑ a, H j a * φ j a) * ∏ i ∈ Finset.univ.erase j, c i := by
    intro j
    rw [hrestrict (fun x => φ j (x j)), sum_prod_mul_single H (φ j) j]
  have hcexp : ∀ j : ι, c j * condExp (P j) (b j) (φ j) (β j) = ∑ a, H j a * φ j a := by
    intro j
    have hfib : (∑ a ∈ blockFiber (b j) (β j), P j a) = c j := by
      rw [hc, hH, blockFiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : b j a = β j <;> simp [ha]
    have hfib2 : (∑ a ∈ blockFiber (b j) (β j), P j a * φ j a) = ∑ a, H j a * φ j a := by
      rw [hH, blockFiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : b j a = β j <;> simp [ha]
    rw [← hfib, ← hfib2]
    exact sum_blockFiber_mul_condExp (fun a => hPnn j a) (b j) (φ j) (β j)
  rw [hmass, Finset.mul_sum]
  have hsplit : ∀ j : ι, (∏ i, c i) * condExp (P j) (b j) (φ j) (β j)
      = (∑ a, H j a * φ j a) * ∏ i ∈ Finset.univ.erase j, c i := by
    intro j
    have h1 : (∏ i, c i) = c j * ∏ i ∈ Finset.univ.erase j, c i :=
      (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j)).symm
    rw [h1, mul_assoc, mul_comm (∏ i ∈ Finset.univ.erase j, c i), ← mul_assoc, hcexp j]
  rw [Finset.sum_congr rfl fun j _ => hsplit j]
  have hswap : (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * ∑ j, φ j (x j))
      = ∑ j, ∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * φ j (x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  exact Finset.sum_congr rfl fun j _ => (hnum j).symm

/-- **Lemma 6.38 of TR26-179, corrected.**

Under the product reference law `P = ⊗_j P_j` on `∏_{j ∈ ι} A`, let `φ_j` be the likelihood ratio
for replacing block `j` by an arbitrary probability law, with `0 ≤ φ_j ≤ K` and `E_{P_j} φ_j = 1`.
Let `f = (1/t) Σ_j φ_j` be the likelihood ratio of the random-critical-coordinate mixture
(`t = card ι`), let `B` be the tuple of coordinatewise prefixes, and let `μ` be the mixture.  Then

  `E_{μ_B} d_TV(μ(·|B), P(·|B)) ≤ ½ √((K − 1)/t)`.

The constant `K` is the size of one block, `K = |𝒜_j| = 2^{18k²ℓ₁}`, not `2^{18k²tℓ₁}`: the
prefix map `b_j` retains only the first `q₀` matrix vectors of block `j`.  The manuscript's indices
are inconsistent at this point (`Hardness/FourToOne/ERRATA.md` E121).

Since `φ_j` is the likelihood ratio for an arbitrary replacement law, the critical component may
have an arbitrary distribution, and its reverse-thinning conditioning creates no extra difficulty;
Proposition 6.9 supplies the random-critical-coordinate structure even after Alice's packet is
fixed.  Applied to the sampler of the construction, this bound must be combined with the error of
the conditional comparison to a full-flag law.

`condTV` is the half-`L¹` total variation, matching `FDist.tv`. -/
theorem criticalMixture_conditionalTV_le [Nonempty ι] [Nonempty A]
    (P : ι → A → ℝ) (hPnn : ∀ i a, 0 ≤ P i a) (hP : ∀ i, ∑ a, P i a = 1)
    (b : ι → A → 𝔅) (φ : ι → A → ℝ) (K : ℝ)
    (hφ0 : ∀ i a, 0 ≤ φ i a) (hφK : ∀ i a, φ i a ≤ K) (hφ1 : ∀ i, ∑ a, P i a * φ i a = 1) :
    (∑ β, (∑ x ∈ blockFiber (prefixMap b) β,
        piDensity P x * ((∑ i, φ i (x i)) / (Fintype.card ι : ℝ))) *
      condTV (piDensity P) (prefixMap b) (fun x => (∑ i, φ i (x i)) / (Fintype.card ι : ℝ)) β)
      ≤ (1 / 2 : ℝ) * Real.sqrt ((K - 1) / (Fintype.card ι : ℝ)) := by
  classical
  set t : ℝ := (Fintype.card ι : ℝ) with ht_def
  have htpos : (0 : ℝ) < t := by rw [ht_def]; exact_mod_cast Fintype.card_pos
  set f : (ι → A) → ℝ := fun x => (∑ i, φ i (x i)) / t with hf_def
  have hd0 : ∀ x : ι → A, 0 ≤ piDensity P x := fun x => piDensity_nonneg P hPnn x
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    rw [hf_def]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hφ0 i (x i)) htpos.le
  -- the conditional-TV identity, an equality
  rw [sum_marginal_mul_condTV hd0 hf0 (prefixMap b)]
  -- replace `E[f|B]` by the explicit block average
  set ψ : ι → 𝔅 → ℝ := fun i => condExp (P i) (b i) (φ i) with hψ_def
  set h : (ι → 𝔅) → ℝ := fun β => (∑ i, ψ i (β i)) / t with hh_def
  have hcond : ∀ β : ι → 𝔅,
      (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x) * h β
        = ∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * f x := by
    intro β
    have hkey := prod_condExp_blockSum P hPnn b φ β
    have e1 : (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x) * h β
        = ((∑ x ∈ blockFiber (prefixMap b) β, piDensity P x) *
            ∑ i, condExp (P i) (b i) (φ i) (β i)) / t := by
      rw [hh_def]
      simp only [hψ_def]
      ring
    have e2 : (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * f x)
        = (∑ x ∈ blockFiber (prefixMap b) β, piDensity P x * ∑ i, φ i (x i)) / t := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by rw [hf_def, mul_div_assoc]
    rw [e1, e2, hkey]
  rw [sum_abs_sub_condExp_eq hd0 (prefixMap b) f h hcond]
  -- the centred block residuals
  set Z : ι → A → ℝ := fun i a => φ i a - ψ i (b i a) with hZ_def
  have hpt : ∀ x : ι → A, f x - h (prefixMap b x) = (∑ i, Z i (x i)) / t := by
    intro x
    show (∑ i, φ i (x i)) / t - (∑ i, ψ i (b i (x i))) / t = (∑ i, Z i (x i)) / t
    rw [← sub_div, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun x _ => by rw [hpt x]]
  have hmean : ∀ i, ∑ a, P i a * Z i a = 0 := by
    intro i
    rw [hZ_def]
    simp only
    have hsub : ∀ a : A, P i a * (φ i a - ψ i (b i a))
        = P i a * φ i a - P i a * ψ i (b i a) := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => hsub a, Finset.sum_sub_distrib, hψ_def]
    simp only
    rw [sum_mul_condExp (fun a => hPnn i a) (b i) (φ i), hφ1 i, sub_self]
  have hvar : ∀ i, ∑ a, P i a * Z i a ^ 2 ≤ K - 1 := by
    intro i
    exact sum_mul_sub_condExp_sq_le (fun a => hPnn i a) (hP i) (b i) (φ i) K
      (fun a => hφ0 i a) (fun a => hφK i a) (hφ1 i)
  have hfin := sum_piDensity_blockAvg_abs_le P hPnn hP Z hmean (K - 1) hvar
  rw [← ht_def] at hfin
  linarith [hfin]

end Covering

/-! ## The posterior bound replacing the §6.6 redundancy counting -/

section Posterior

variable {Q : Type*} [Fintype Q] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The low-density bound of (B2).**  If `h` is a probability density relative to `ν`,
then the `μ`-probability that the density is small is at most that threshold:
`P_μ[h < a] = ∫ h·1_{h<a} dν ≤ a`. -/
theorem criticalMixture_lowDensity_le (ν : Q → ℝ) (hν : ∀ q, 0 ≤ ν q) (hν1 : ∑ q, ν q = 1)
    (h : Q → ℝ) (a : ℝ) (ha : 0 < a) :
    (∑ q ∈ Finset.univ.filter fun q => h q < a, ν q * h q) ≤ a := by
  classical
  calc (∑ q ∈ Finset.univ.filter fun q => h q < a, ν q * h q)
      ≤ ∑ q ∈ Finset.univ.filter fun q => h q < a, ν q * a := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact mul_le_mul_of_nonneg_left
          (le_of_lt (Finset.mem_filter.1 hq).2) (hν q)
    _ = (∑ q ∈ Finset.univ.filter fun q => h q < a, ν q) * a := by rw [← Finset.sum_mul]
    _ ≤ (∑ q, ν q) * a := by
        refine mul_le_mul_of_nonneg_right ?_ ha.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun q _ _ => hν q
    _ = a := by rw [hν1, one_mul]

/-- **The Bayes posterior bound of (B2).**  With `c` uniform on `ι` and the observation having
conditional density `h_i ≤ K₀` relative to `ν`, the posterior atom at `i` is `h_i/(t·h)`; on the
event `h ≥ a` it is at most `K₀/(t·a)`.  The posterior need not be uniform. -/
theorem criticalPosterior_atom_le [Nonempty ι] (hd : ι → Q → ℝ) (K₀ : ℝ)
    (hd0 : ∀ i q, 0 ≤ hd i q) (hdK : ∀ i q, hd i q ≤ K₀)
    (q : Q) (i : ι) (a : ℝ) (ha : 0 < a)
    (hlow : a ≤ (∑ j, hd j q) / (Fintype.card ι : ℝ)) :
    (hd i q / (Fintype.card ι : ℝ)) / ((∑ j, hd j q) / (Fintype.card ι : ℝ))
      ≤ K₀ / ((Fintype.card ι : ℝ) * a) := by
  have htpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set t : ℝ := (Fintype.card ι : ℝ) with ht_def
  set M : ℝ := (∑ j, hd j q) / t with hM_def
  have hMpos : 0 < M := lt_of_lt_of_le ha hlow
  have hden : 0 < t * a := by positivity
  have hden2 : 0 < t * M := by positivity
  have e : (hd i q / t) / M = hd i q / (t * M) := div_div _ _ _
  rw [e, div_le_div_iff₀ hden2 hden]
  have h2 : t * a ≤ t * M := mul_le_mul_of_nonneg_left hlow htpos.le
  nlinarith [hd0 i q, hdK i q, hden.le, hden2.le, le_trans (hd0 i q) (hdK i q)]

/-- **The section bound of (B2).**  Let `c` be uniform on `ι` and, conditional on
`c = i`, let the observation have density `hd i ≤ K₀` relative to `ν`.  For any family of "bad"
index sections `S q` with `(S q).card ≤ m`,

  `P[c ∈ S(observation)] ≤ a + m·K₀/(t·a)`  for every `a > 0`.

The only inputs are the density bound and the cardinality of the section; the posterior need not
be uniform, and size classes enter only through `m`. -/
theorem criticalPosterior_section_le [Nonempty ι]
    (ν : Q → ℝ) (hν : ∀ q, 0 ≤ ν q) (hν1 : ∑ q, ν q = 1)
    (hd : ι → Q → ℝ) (hd0 : ∀ i q, 0 ≤ hd i q) (K₀ : ℝ) (hK₀0 : 0 ≤ K₀)
    (hdK : ∀ i q, hd i q ≤ K₀) (hd1 : ∀ i, ∑ q, ν q * hd i q = 1)
    (S : Q → Finset ι) (m : ℝ) (hm0 : 0 ≤ m) (hS : ∀ q, ((S q).card : ℝ) ≤ m)
    (a : ℝ) (ha : 0 < a) :
    (∑ q, ν q * ((∑ i ∈ S q, hd i q) / (Fintype.card ι : ℝ)))
      ≤ a + m * K₀ / ((Fintype.card ι : ℝ) * a) := by
  classical
  have htpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := (Fintype.card ι : ℝ) with ht_def
  set mix : Q → ℝ := fun q => (∑ i, hd i q) / t with hmix_def
  have hmix0 : ∀ q, 0 ≤ mix q := by
    intro q
    exact div_nonneg (Finset.sum_nonneg fun i _ => hd0 i q) htpos.le
  have hmix1 : (∑ q, ν q * mix q) = 1 := by
    have : ∀ q : Q, ν q * mix q = (∑ i, ν q * hd i q) / t := by
      intro q
      have hmq : mix q = (∑ i, hd i q) / t := rfl
      rw [hmq, ← mul_div_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun q _ => this q, ← Finset.sum_div, Finset.sum_comm,
      Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hd1 i]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ht_def,
      div_self (ne_of_gt htpos)]
  -- pointwise bounds on the section integrand
  have hsub : ∀ q, (∑ i ∈ S q, hd i q) ≤ ∑ i, hd i q := by
    intro q
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hd0 i q
  have hpt_low : ∀ q, ν q * ((∑ i ∈ S q, hd i q) / t) ≤ ν q * mix q := by
    intro q
    have hmq : mix q = (∑ i, hd i q) / t := rfl
    rw [hmq]
    have h := hsub q
    gcongr
    exact hν q
  have hpt_high : ∀ q, ν q * ((∑ i ∈ S q, hd i q) / t) ≤ ν q * (m * K₀ / t) := by
    intro q
    have hcard : (∑ i ∈ S q, hd i q) ≤ m * K₀ := by
      calc (∑ i ∈ S q, hd i q) ≤ ∑ _i ∈ S q, K₀ := Finset.sum_le_sum fun i _ => hdK i q
        _ = ((S q).card : ℝ) * K₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ m * K₀ := mul_le_mul_of_nonneg_right (hS q) hK₀0
    gcongr
    exact hν q
  -- split at the threshold
  have hsplit : (∑ q, ν q * ((∑ i ∈ S q, hd i q) / t))
      = (∑ q ∈ Finset.univ.filter fun q => mix q < a, ν q * ((∑ i ∈ S q, hd i q) / t))
        + ∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q * ((∑ i ∈ S q, hd i q) / t) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlowpart :
      (∑ q ∈ Finset.univ.filter fun q => mix q < a, ν q * ((∑ i ∈ S q, hd i q) / t)) ≤ a := by
    refine le_trans (Finset.sum_le_sum fun q _ => hpt_low q) ?_
    exact criticalMixture_lowDensity_le ν hν hν1 mix a ha
  have hmass : (∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q) ≤ 1 / a := by
    have h1 : ∀ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q ≤ ν q * mix q / a := by
      intro q hq
      have hq' : a ≤ mix q := not_lt.1 (Finset.mem_filter.1 hq).2
      rw [le_div_iff₀ ha]
      nlinarith [hν q]
    have h2 : (∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q * mix q)
        ≤ ∑ q, ν q * mix q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun q _ _ => mul_nonneg (hν q) (hmix0 q)
    calc (∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q)
        ≤ ∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q * mix q / a :=
          Finset.sum_le_sum h1
      _ = (∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q * mix q) / a := by
          rw [Finset.sum_div]
      _ ≤ (∑ q, ν q * mix q) / a := by gcongr
      _ = 1 / a := by rw [hmix1]
  have hhighpart :
      (∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q * ((∑ i ∈ S q, hd i q) / t))
        ≤ m * K₀ / (t * a) := by
    have hMK : (0 : ℝ) ≤ m * K₀ / t := by positivity
    calc (∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q * ((∑ i ∈ S q, hd i q) / t))
        ≤ ∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q * (m * K₀ / t) :=
          Finset.sum_le_sum fun q _ => hpt_high q
      _ = (∑ q ∈ Finset.univ.filter fun q => ¬ mix q < a, ν q) * (m * K₀ / t) := by
          rw [← Finset.sum_mul]
      _ ≤ (1 / a) * (m * K₀ / t) := mul_le_mul_of_nonneg_right hmass hMK
      _ = m * K₀ / (t * a) := by field_simp
  rw [hsplit]
  linarith [hlowpart, hhighpart]

/-- **A strengthening of `criticalPosterior_section_le`.**  The density bound and the
section-cardinality bound alone give

  `P[c ∈ S(observation)] ≤ m·K₀/t`,

with no threshold parameter `a`.  Since `m K₀ / t ≤ a + m K₀/(t a)` whenever `0 < a ≤ 1`, this is
at least as sharp as `criticalPosterior_section_le`, and with it the requirement
`t ≥ 16 m K₀/γ²` of `manyDistinctCritical_implies_massExcellent` could be relaxed to
`t ≥ 2 m K₀/γ`. -/
theorem criticalPosterior_section_le_of_card [Nonempty ι]
    (ν : Q → ℝ) (hν : ∀ q, 0 ≤ ν q) (hν1 : ∑ q, ν q = 1)
    (hd : ι → Q → ℝ) (K₀ : ℝ) (hK₀0 : 0 ≤ K₀) (hdK : ∀ i q, hd i q ≤ K₀)
    (S : Q → Finset ι) (m : ℝ) (hS : ∀ q, ((S q).card : ℝ) ≤ m) :
    (∑ q, ν q * ((∑ i ∈ S q, hd i q) / (Fintype.card ι : ℝ)))
      ≤ m * K₀ / (Fintype.card ι : ℝ) := by
  have htpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := (Fintype.card ι : ℝ) with ht_def
  have hpt : ∀ q, ν q * ((∑ i ∈ S q, hd i q) / t) ≤ ν q * (m * K₀ / t) := by
    intro q
    have hcard : (∑ i ∈ S q, hd i q) ≤ m * K₀ := by
      calc (∑ i ∈ S q, hd i q) ≤ ∑ _i ∈ S q, K₀ := Finset.sum_le_sum fun i _ => hdK i q
        _ = ((S q).card : ℝ) * K₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ m * K₀ := mul_le_mul_of_nonneg_right (hS q) hK₀0
    gcongr
    exact hν q
  calc (∑ q, ν q * ((∑ i ∈ S q, hd i q) / t))
      ≤ ∑ q, ν q * (m * K₀ / t) := Finset.sum_le_sum fun q _ => hpt q
    _ = (∑ q, ν q) * (m * K₀ / t) := by rw [← Finset.sum_mul]
    _ = m * K₀ / t := by rw [hν1, one_mul]

/-- **The excellent-mass bound of (B2).**  Let `G q` be the shadow-good critical indices over
observation `q`, with mass `∑_q ν q · (1/t) ∑_{i ∈ G q} hd i q ≥ γ`, and let `S q ⊆ G q` be the
shadow-good-but-nonexcellent ones, with `(S q).card ≤ m` (`m = (3k+1)M` in the application: at most
`3k+1` size classes, each contributing at most `M − 1 < M` distinct critical indices).  If

  `t ≥ 16 m K₀ / γ²`,

then the mass of `G q \ S q` is at least `γ/2`.  The proof applies `criticalPosterior_section_le`
with `a = γ/4`.  Exceptional events removed elsewhere must be subtracted separately. -/
theorem manyDistinctCritical_implies_massExcellent [Nonempty ι]
    (ν : Q → ℝ) (hν : ∀ q, 0 ≤ ν q) (hν1 : ∑ q, ν q = 1)
    (hd : ι → Q → ℝ) (hd0 : ∀ i q, 0 ≤ hd i q) (K₀ : ℝ) (hK₀0 : 0 ≤ K₀)
    (hdK : ∀ i q, hd i q ≤ K₀) (hd1 : ∀ i, ∑ q, ν q * hd i q = 1)
    (G S : Q → Finset ι) (hSG : ∀ q, S q ⊆ G q)
    (m : ℝ) (hm0 : 0 ≤ m) (hS : ∀ q, ((S q).card : ℝ) ≤ m)
    (γ : ℝ) (hγ : 0 < γ)
    (hgood : γ ≤ ∑ q, ν q * ((∑ i ∈ G q, hd i q) / (Fintype.card ι : ℝ)))
    (ht : 16 * m * K₀ / γ ^ 2 ≤ (Fintype.card ι : ℝ)) :
    γ / 2 ≤ ∑ q, ν q * ((∑ i ∈ G q \ S q, hd i q) / (Fintype.card ι : ℝ)) := by
  classical
  have htpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := (Fintype.card ι : ℝ) with ht_def
  have hsec := criticalPosterior_section_le ν hν hν1 hd hd0 K₀ hK₀0 hdK hd1 S m hm0 hS (γ / 4)
    (by linarith)
  have hdiff : ∀ q, (∑ i ∈ G q \ S q, hd i q) = (∑ i ∈ G q, hd i q) - ∑ i ∈ S q, hd i q := by
    intro q
    exact Finset.sum_sdiff_eq_sub (hSG q)
  have hsplit : (∑ q, ν q * ((∑ i ∈ G q \ S q, hd i q) / t))
      = (∑ q, ν q * ((∑ i ∈ G q, hd i q) / t)) - ∑ q, ν q * ((∑ i ∈ S q, hd i q) / t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hdiff q, sub_div, mul_sub]
  have hstep : 16 * m * K₀ ≤ t * γ ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht (le_of_lt (by positivity : (0:ℝ) < γ ^ 2))
    rw [div_mul_cancel₀] at this
    · linarith
    · positivity
  have hbound : m * K₀ / (t * (γ / 4)) ≤ γ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
    nlinarith [hstep, htpos.le, hγ.le]
  rw [hsplit]
  linarith [hgood, hsec, hbound]

end Posterior

end Hardness.FourToOne

end
