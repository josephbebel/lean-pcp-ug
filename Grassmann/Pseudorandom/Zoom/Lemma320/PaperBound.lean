import Grassmann.Pseudorandom.Zoom.Lemma320.DistinguishedCharacterSpan

/-!
# The bounds of Lemma 3.20 and the weighted Cauchy step

The bound `lemma320PaperBound` of TR18-006 Lemma 3.20 in the form used by its proof, the
coarse displayed bound `lemma320FinalBound`, their denominator exponents, and how they change
with the denominator. The second half proves the weighted Cauchy–Schwarz inequality for one
distinguished term plus a uniformly weighted finite sum, in scalar, beta-normalized and averaged
forms, as used in Lemma 3.20 after Lemma 3.8.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators

universe u


/-- The bound `2^(2 s r^2 + 4 r^2) ε / 2^denom` of TR18-006 Lemma 3.20 for a fixed prefix of
length `s` and rank `r`, with the denominator exponent `denom` left as a parameter. -/
def lemma320PaperBound (s r denom : ℕ) (eps : ℝ) : ℝ :=
  (((2 : ℝ) ^ (2 * s * r * r + 4 * r * r) * eps) / (2 : ℝ) ^ denom)

/-- The denominator exponent `(t + 2p + q)((s + t + p + q + 1) + n)` of the TR18-006 Lemma 3.20
bound for a fixed prefix of length `s + 1`. -/
def lemma320PaperDenom (s t p q n : ℕ) : ℕ :=
  (t + 2 * p + q) * (((s + (t + (p + q))) + 1) + n)

/-- The denominator exponent in TR18-006 Lemma 3.20 for a fixed prefix of length `s`. -/
def lemma320PrefixDenom (s t p q n : ℕ) : ℕ :=
  (t + 2 * p + q) * ((s + (t + (p + q))) + n)

/-- The coarse displayed bound `2^(6 r^3) ε / 2^denom` of TR18-006 Lemma 3.20, with the
denominator exponent left as a parameter. -/
def lemma320FinalBound (r denom : ℕ) (eps : ℝ) : ℝ :=
  (((2 : ℝ) ^ (6 * r * r * r) * eps) / (2 : ℝ) ^ denom)

/-- `lemma320PaperBound` is nonnegative for nonnegative `eps`. -/
theorem lemma320PaperBound_nonneg (s r denom : ℕ) {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ lemma320PaperBound s r denom eps := by
  dsimp [lemma320PaperBound]
  positivity

/-- The coarse displayed Lemma 3.20 bound is nonnegative for nonnegative `eps`. -/
theorem lemma320FinalBound_nonneg (r denom : ℕ) {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ lemma320FinalBound r denom eps := by
  dsimp [lemma320FinalBound]
  positivity

/--
Increasing the denominator exponent by `k` divides `lemma320PaperBound` by `2^k`.
-/
theorem lemma320PaperBound_add_denom (s r denom k : ℕ) (eps : ℝ) :
    lemma320PaperBound s r (denom + k) eps =
      lemma320PaperBound s r denom eps / (2 : ℝ) ^ k := by
  dsimp [lemma320PaperBound]
  rw [pow_add]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/--
Increasing the denominator exponent by `k` divides `lemma320FinalBound` by `2^k`.
-/
theorem lemma320FinalBound_add_denom (r denom k : ℕ) (eps : ℝ) :
    lemma320FinalBound r (denom + k) eps =
      lemma320FinalBound r denom eps / (2 : ℝ) ^ k := by
  dsimp [lemma320FinalBound]
  rw [pow_add]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/--
`lemma320PaperBound` is antitone in the denominator exponent: a bound with a larger denominator
is stronger. The positive-`s` induction of Lemma 3.20 uses this direction.
-/
theorem lemma320PaperBound_anti_denom (s r : ℕ) {denom₁ denom₂ : ℕ}
    (hdenom : denom₁ ≤ denom₂) {eps : ℝ} (heps : 0 ≤ eps) :
    lemma320PaperBound s r denom₂ eps ≤ lemma320PaperBound s r denom₁ eps := by
  let k : ℕ := denom₂ - denom₁
  have hdenom_eq : denom₂ = denom₁ + k := by
    dsimp [k]
    omega
  rw [hdenom_eq, lemma320PaperBound_add_denom]
  have hpow_one : 1 ≤ (2 : ℝ) ^ k :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hbound_nonneg : 0 ≤ lemma320PaperBound s r denom₁ eps :=
    lemma320PaperBound_nonneg s r denom₁ heps
  exact div_le_self hbound_nonneg hpow_one

/-- The coarse displayed Lemma 3.20 bound is antitone in the denominator exponent. -/
theorem lemma320FinalBound_anti_denom (r : ℕ) {denom₁ denom₂ : ℕ}
    (hdenom : denom₁ ≤ denom₂) {eps : ℝ} (heps : 0 ≤ eps) :
    lemma320FinalBound r denom₂ eps ≤ lemma320FinalBound r denom₁ eps := by
  let k : ℕ := denom₂ - denom₁
  have hdenom_eq : denom₂ = denom₁ + k := by
    dsimp [k]
    omega
  rw [hdenom_eq, lemma320FinalBound_add_denom]
  have hpow_one : 1 ≤ (2 : ℝ) ^ k :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hbound_nonneg : 0 ≤ lemma320FinalBound r denom₁ eps :=
    lemma320FinalBound_nonneg r denom₁ heps
  exact div_le_self hbound_nonneg hpow_one

/--
Exact loss from replacing an ambient denominator factor `ell + 1` by `ell` in
`lemma320PaperBound`.
-/
theorem lemma320PaperBound_denominator_succ_loss
    (s rank c ell : ℕ) (eps : ℝ) :
    lemma320PaperBound s rank (c * ell) eps =
      (2 : ℝ) ^ c * lemma320PaperBound s rank (c * (ell + 1)) eps := by
  have hdenom : c * (ell + 1) = c * ell + c := by
    ring
  rw [hdenom, lemma320PaperBound_add_denom]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/--
Exact loss from replacing an ambient denominator factor `ell + 1` by `ell` in
the coarse displayed Lemma 3.20 bound.
-/
theorem lemma320FinalBound_denominator_succ_loss
    (rank c ell : ℕ) (eps : ℝ) :
    lemma320FinalBound rank (c * ell) eps =
      (2 : ℝ) ^ c * lemma320FinalBound rank (c * (ell + 1)) eps := by
  have hdenom : c * (ell + 1) = c * ell + c := by
    ring
  rw [hdenom, lemma320FinalBound_add_denom]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/--
Exact denominator loss when a one-coordinate restriction is bounded using the restricted
ambient length `r + n` instead of the ambient length `(r + 1) + n`: the bound grows by the
factor `2^(t + 2p + q)`.

The strengthened positive-`s` induction step of Lemma 3.20 absorbs this loss into the next
constant.
-/
theorem lemma320PaperBound_consRestriction_denominator_loss
    (s r t p q n : ℕ) (eps : ℝ) :
    lemma320PaperBound s r ((t + 2 * p + q) * (r + n)) eps =
      (2 : ℝ) ^ (t + 2 * p + q) *
        lemma320PaperBound s r ((t + 2 * p + q) * ((r + 1) + n)) eps := by
  let c : ℕ := t + 2 * p + q
  have hdenom : c * ((r + 1) + n) = c * (r + n) + c := by
    dsimp [c]
    ring
  rw [hdenom, lemma320PaperBound_add_denom]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/--
Coarse displayed version of
`lemma320PaperBound_consRestriction_denominator_loss`.
-/
theorem lemma320FinalBound_consRestriction_denominator_loss
    (r t p q n : ℕ) (eps : ℝ) :
    lemma320FinalBound r ((t + 2 * p + q) * (r + n)) eps =
      (2 : ℝ) ^ (t + 2 * p + q) *
        lemma320FinalBound r ((t + 2 * p + q) * ((r + 1) + n)) eps := by
  let c : ℕ := t + 2 * p + q
  have hdenom : c * ((r + 1) + n) = c * (r + n) + c := by
    dsimp [c]
    ring
  rw [hdenom, lemma320FinalBound_add_denom]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- For `s ≤ r`, `lemma320PaperBound` implies the coarser displayed bound
`lemma320FinalBound`. -/
theorem lemma320PaperBound_le_final (s r denom : ℕ) (hsr : s ≤ r) {eps : ℝ}
    (heps : 0 ≤ eps) :
    lemma320PaperBound s r denom eps ≤ lemma320FinalBound r denom eps := by
  dsimp [lemma320PaperBound]
  change (((2 : ℝ) ^ (2 * s * r * r + 4 * r * r) * eps) / (2 : ℝ) ^ denom) ≤
    (((2 : ℝ) ^ (6 * r * r * r) * eps) / (2 : ℝ) ^ denom)
  have hconst := lemma320_constant_le_final s r hsr
  have hnum :
      (2 : ℝ) ^ (2 * s * r * r + 4 * r * r) * eps ≤
        (2 : ℝ) ^ (6 * r * r * r) * eps :=
    mul_le_mul_of_nonneg_right hconst heps
  exact div_le_div_of_nonneg_right hnum (by positivity)

/--
Weighted Cauchy-Schwarz for one distinguished term plus a uniformly weighted
finite sum.  This is the scalar inequality used in TR18-006 Lemma 3.20 after
Lemma 3.8, with `c = β_{r-1,r-1}^{-1}`.
-/
theorem sq_add_const_mul_sum_le_one_add_card_mul_const_sq {ι : Type*} [Fintype ι]
    (c x : ℝ) (y : ι → ℝ) :
    (x + c * ∑ i : ι, y i) ^ 2 ≤
      (1 + (Fintype.card ι : ℝ) * c ^ 2) * (x ^ 2 + ∑ i : ι, (y i) ^ 2) := by
  classical
  let weight : Option ι → ℝ
    | none => 1
    | some _ => c
  let value : Option ι → ℝ
    | none => x
    | some i => y i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option ι))
    weight value
  have hsum :
      (∑ o : Option ι, weight o * value o) = x + c * ∑ i : ι, y i := by
    rw [Fintype.sum_option]
    simp [weight, value, Finset.mul_sum]
  have hweight :
      (∑ o : Option ι, weight o ^ 2) = 1 + (Fintype.card ι : ℝ) * c ^ 2 := by
    rw [Fintype.sum_option]
    simp [weight, Finset.sum_const, nsmul_eq_mul]
  have hvalue :
      (∑ o : Option ι, value o ^ 2) = x ^ 2 + ∑ i : ι, (y i) ^ 2 := by
    rw [Fintype.sum_option]
  simpa [hsum, hweight, hvalue] using hcs

/-- Finset-indexed form of the weighted Cauchy step. -/
theorem sq_add_const_mul_finset_sum_le_one_add_card_mul_const_sq {ι : Type*}
    (s : Finset ι) (c x : ℝ) (y : ι → ℝ) :
    (x + c * s.sum y) ^ 2 ≤
      (1 + (s.card : ℝ) * c ^ 2) * (x ^ 2 + s.sum (fun i => (y i) ^ 2)) := by
  classical
  let y' : s → ℝ := fun i => y i.1
  have h := sq_add_const_mul_sum_le_one_add_card_mul_const_sq c x y'
  have hcard : (Fintype.card s : ℝ) = (s.card : ℝ) := by
    norm_num [Fintype.card_coe]
  have hsum : s.attach.sum (fun i : s => y' i) = s.sum y := by
    simpa [y'] using (Finset.sum_attach (s := s) (f := y))
  have hsumsq :
      s.attach.sum (fun i : s => (y' i) ^ 2) = s.sum (fun i => (y i) ^ 2) := by
    simpa [y'] using (Finset.sum_attach (s := s) (f := fun i => (y i) ^ 2))
  simpa [hcard, hsum, hsumsq] using h

/--
The Lemma 3.20 weighted Cauchy factor in the paper's beta notation.  The
cardinality of the avoiding matrix family is supplied separately, so this lemma
can be applied to whichever concrete finite type indexes that family.
-/
theorem sq_add_beta_inv_sum_le_one_add_beta_div_beta_sq_mul
    {ι : Type*} [Fintype ι] {r : ℕ}
    (hcard : (Fintype.card ι : ℝ) = ((beta (r - 1) r : ℕ) : ℝ))
    (x : ℝ) (y : ι → ℝ) :
    (x + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) * ∑ i : ι, y i) ^ 2 ≤
      (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (x ^ 2 + ∑ i : ι, (y i) ^ 2) := by
  have h :=
    sq_add_const_mul_sum_le_one_add_card_mul_const_sq
      (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) x y
  have hfactor :
      1 + (Fintype.card ι : ℝ) *
          (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) ^ 2 =
        1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
    rw [hcard]
    rw [inv_pow]
    rw [div_eq_mul_inv]
  rwa [hfactor] at h

/--
Variant of `sq_add_beta_inv_sum_le_one_add_beta_div_beta_sq_mul` using only an
upper bound on the number of summands.  This is the form needed for the
avoid-first subfamily in Lemma 3.20.
-/
theorem sq_add_beta_inv_sum_le_one_add_beta_div_beta_sq_mul_of_card_le
    {ι : Type*} [Fintype ι] {r : ℕ}
    (hcard : (Fintype.card ι : ℝ) ≤ ((beta (r - 1) r : ℕ) : ℝ))
    (x : ℝ) (y : ι → ℝ) :
    (x + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) * ∑ i : ι, y i) ^ 2 ≤
      (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (x ^ 2 + ∑ i : ι, (y i) ^ 2) := by
  let c : ℝ := (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹)
  have hbase := sq_add_const_mul_sum_le_one_add_card_mul_const_sq c x y
  have hfactor_le :
      1 + (Fintype.card ι : ℝ) * c ^ 2 ≤
        1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
    have hmul :
        (Fintype.card ι : ℝ) * c ^ 2 ≤
          ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg c)
    have hfactor_eq :
        ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 =
          ((beta (r - 1) r : ℕ) : ℝ) /
            (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
      dsimp [c]
      rw [inv_pow]
      rw [div_eq_mul_inv]
    nlinarith
  have hinner_nonneg : 0 ≤ x ^ 2 + ∑ i : ι, (y i) ^ 2 := by
    positivity
  calc
    (x + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) * ∑ i : ι, y i) ^ 2
        ≤ (1 + (Fintype.card ι : ℝ) * c ^ 2) *
            (x ^ 2 + ∑ i : ι, (y i) ^ 2) := by
          exact hbase
    _ ≤ (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (x ^ 2 + ∑ i : ι, (y i) ^ 2) := by
          exact mul_le_mul_of_nonneg_right hfactor_le hinner_nonneg

/--
Finset-indexed beta-normalized Cauchy step using only a cardinality upper bound
on the finite set of summands.
-/
theorem sq_add_beta_inv_finset_sum_le_one_add_beta_div_beta_sq_mul_of_card_le
    {ι : Type*} {r : ℕ} (s : Finset ι)
    (hcard : (s.card : ℝ) ≤ ((beta (r - 1) r : ℕ) : ℝ))
    (x : ℝ) (y : ι → ℝ) :
    (x + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) * s.sum y) ^ 2 ≤
      (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (x ^ 2 + s.sum (fun i => (y i) ^ 2)) := by
  let c : ℝ := (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹)
  have hbase := sq_add_const_mul_finset_sum_le_one_add_card_mul_const_sq s c x y
  have hfactor_le :
      1 + (s.card : ℝ) * c ^ 2 ≤
        1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
    have hmul :
        (s.card : ℝ) * c ^ 2 ≤ ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg c)
    have hfactor_eq :
        ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 =
          ((beta (r - 1) r : ℕ) : ℝ) /
            (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
      dsimp [c]
      rw [inv_pow]
      rw [div_eq_mul_inv]
    nlinarith
  have hinner_nonneg : 0 ≤ x ^ 2 + s.sum (fun i => (y i) ^ 2) := by
    positivity
  calc
    (x + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) * s.sum y) ^ 2
        ≤ (1 + (s.card : ℝ) * c ^ 2) *
            (x ^ 2 + s.sum (fun i => (y i) ^ 2)) := by
          exact hbase
    _ ≤ (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (x ^ 2 + s.sum (fun i => (y i) ^ 2)) := by
          exact mul_le_mul_of_nonneg_right hfactor_le hinner_nonneg

/--
Averaged finite-sum form of the weighted Cauchy step in TR18-006 Lemma 3.20:
apply the scalar bound pointwise, sum over Fourier tails, and average over the
remaining random prefix.
-/
theorem avg_sum_sq_add_const_mul_sum_le_one_add_card_mul_const_sq
    {α τ ι : Type*} [Fintype α] [Fintype τ] [Fintype ι]
    (c : ℝ) (x : α → τ → ℝ) (y : ι → α → τ → ℝ) :
    Probability.avg (fun a : α =>
        ∑ t : τ, (x a t + c * ∑ i : ι, y i a t) ^ 2) ≤
      (1 + (Fintype.card ι : ℝ) * c ^ 2) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
  classical
  let factor : ℝ := 1 + (Fintype.card ι : ℝ) * c ^ 2
  have hpoint : ∀ a : α,
      (∑ t : τ, (x a t + c * ∑ i : ι, y i a t) ^ 2) ≤
        ∑ t : τ, factor * ((x a t) ^ 2 + ∑ i : ι, (y i a t) ^ 2) := by
    intro a
    apply Finset.sum_le_sum
    intro t _
    exact sq_add_const_mul_sum_le_one_add_card_mul_const_sq c (x a t)
      (fun i => y i a t)
  have havg := Probability.avg_le_avg hpoint
  have hrewrite :
      Probability.avg (fun a : α =>
          ∑ t : τ, factor * ((x a t) ^ 2 + ∑ i : ι, (y i a t) ^ 2)) =
        factor *
          (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
            ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
    calc
      Probability.avg (fun a : α =>
          ∑ t : τ, factor * ((x a t) ^ 2 + ∑ i : ι, (y i a t) ^ 2))
          = factor * Probability.avg (fun a : α =>
              ∑ t : τ, ((x a t) ^ 2 + ∑ i : ι, (y i a t) ^ 2)) := by
            rw [← Probability.avg_mul_left]
            apply Probability.avg_eq_of_const
            intro a
            rw [Finset.mul_sum]
      _ = factor *
          (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
            ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
            congr 1
            calc
              Probability.avg (fun a : α =>
                  ∑ t : τ, ((x a t) ^ 2 + ∑ i : ι, (y i a t) ^ 2))
                  = Probability.avg (fun a : α =>
                      (∑ t : τ, (x a t) ^ 2) +
                        ∑ i : ι, ∑ t : τ, (y i a t) ^ 2) := by
                    apply Probability.avg_eq_of_const
                    intro a
                    rw [Finset.sum_add_distrib]
                    rw [Finset.sum_comm]
              _ = Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
                    Probability.avg (fun a : α => ∑ i : ι, ∑ t : τ, (y i a t) ^ 2) := by
                    rw [Probability.avg_add]
              _ = Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
                    ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2) := by
                    congr 1
                    rw [Probability.avg_sum_comm]
  calc
    Probability.avg (fun a : α =>
        ∑ t : τ, (x a t + c * ∑ i : ι, y i a t) ^ 2)
        ≤ Probability.avg (fun a : α =>
            ∑ t : τ, factor * ((x a t) ^ 2 + ∑ i : ι, (y i a t) ^ 2)) := havg
    _ = (1 + (Fintype.card ι : ℝ) * c ^ 2) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
          exact hrewrite

/--
The averaged Lemma 3.20 Cauchy step with the beta normalization already
substituted.
-/
theorem avg_sum_sq_add_beta_inv_sum_le_one_add_beta_div_beta_sq_mul
    {α τ ι : Type*} [Fintype α] [Fintype τ] [Fintype ι] {r : ℕ}
    (hcard : (Fintype.card ι : ℝ) = ((beta (r - 1) r : ℕ) : ℝ))
    (x : α → τ → ℝ) (y : ι → α → τ → ℝ) :
    Probability.avg (fun a : α =>
        ∑ t : τ,
          (x a t + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) *
            ∑ i : ι, y i a t) ^ 2) ≤
      (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
  have h :=
    avg_sum_sq_add_const_mul_sum_le_one_add_card_mul_const_sq
      (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) x y
  have hfactor :
      1 + (Fintype.card ι : ℝ) *
          (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) ^ 2 =
        1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
    rw [hcard]
    rw [inv_pow]
    rw [div_eq_mul_inv]
  rwa [hfactor] at h

/-- Averaged Finset-indexed form of the weighted Cauchy step. -/
theorem avg_sum_sq_add_const_mul_finset_sum_le_one_add_card_mul_const_sq
    {α τ ι : Type*} [Fintype α] [Fintype τ]
    (s : Finset ι) (c : ℝ) (x : α → τ → ℝ) (y : ι → α → τ → ℝ) :
    Probability.avg (fun a : α =>
        ∑ t : τ, (x a t + c * s.sum (fun i => y i a t)) ^ 2) ≤
      (1 + (s.card : ℝ) * c ^ 2) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          s.sum (fun i => Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2))) := by
  classical
  let y' : s → α → τ → ℝ := fun i a t => y i.1 a t
  have h := avg_sum_sq_add_const_mul_sum_le_one_add_card_mul_const_sq c x y'
  have hcard : (Fintype.card s : ℝ) = (s.card : ℝ) := by
    norm_num [Fintype.card_coe]
  have hsum (a : α) (t : τ) :
      s.attach.sum (fun i : s => y' i a t) = s.sum (fun i => y i a t) := by
    simpa [y'] using (Finset.sum_attach (s := s) (f := fun i => y i a t))
  have hsumsq :
      s.attach.sum (fun i : s => Probability.avg (fun a : α => ∑ t : τ, (y' i a t) ^ 2)) =
        s.sum (fun i => Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
    simpa [y'] using
      (Finset.sum_attach
        (s := s)
        (f := fun i => Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)))
  simpa [hcard, hsum, hsumsq] using h

/--
Averaged beta-normalized Cauchy step using only an upper bound on the number of
summands.  This matches the avoid-first part of the Lemma 3.20 induction.
-/
theorem avg_sum_sq_add_beta_inv_sum_le_one_add_beta_div_beta_sq_mul_of_card_le
    {α τ ι : Type*} [Fintype α] [Fintype τ] [Fintype ι] {r : ℕ}
    (hcard : (Fintype.card ι : ℝ) ≤ ((beta (r - 1) r : ℕ) : ℝ))
    (x : α → τ → ℝ) (y : ι → α → τ → ℝ) :
    Probability.avg (fun a : α =>
        ∑ t : τ,
          (x a t + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) *
            ∑ i : ι, y i a t) ^ 2) ≤
      (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
  let c : ℝ := (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹)
  have hbase := avg_sum_sq_add_const_mul_sum_le_one_add_card_mul_const_sq c x y
  have hfactor_le :
      1 + (Fintype.card ι : ℝ) * c ^ 2 ≤
        1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
    have hmul :
        (Fintype.card ι : ℝ) * c ^ 2 ≤
          ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg c)
    have hfactor_eq :
        ((beta (r - 1) r : ℕ) : ℝ) * c ^ 2 =
          ((beta (r - 1) r : ℕ) : ℝ) /
            (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2) := by
      dsimp [c]
      rw [inv_pow]
      rw [div_eq_mul_inv]
    nlinarith
  have havg_sum_sq_nonneg (f : α → τ → ℝ) :
      0 ≤ Probability.avg (fun a : α => ∑ t : τ, (f a t) ^ 2) := by
    unfold Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun a _ =>
        Finset.sum_nonneg (fun t _ => sq_nonneg (f a t)))
    · exact Nat.cast_nonneg _
  have hinner_nonneg :
      0 ≤ Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
        ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2) := by
    apply add_nonneg
    · exact havg_sum_sq_nonneg x
    · exact Finset.sum_nonneg (fun i _ => havg_sum_sq_nonneg (y i))
  calc
    Probability.avg (fun a : α =>
        ∑ t : τ,
          (x a t + (((beta (r - 1) (r - 1) : ℕ) : ℝ)⁻¹) *
            ∑ i : ι, y i a t) ^ 2)
        ≤ (1 + (Fintype.card ι : ℝ) * c ^ 2) *
            (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
              ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
          exact hbase
    _ ≤ (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (Probability.avg (fun a : α => ∑ t : τ, (x a t) ^ 2) +
          ∑ i : ι, Probability.avg (fun a : α => ∑ t : τ, (y i a t) ^ 2)) := by
          exact mul_le_mul_of_nonneg_right hfactor_le hinner_nonneg

end Grassmann.Pseudorandom
