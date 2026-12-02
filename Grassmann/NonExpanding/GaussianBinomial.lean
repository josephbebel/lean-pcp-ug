import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian binomial coefficients over `F₂`: Definition 2.10, Facts 2.11 and 2.12

Definition 2.10 of Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding Sets in
Grassmann Graphs* (§2.2) introduces

`[k i] = ((2^k - 2^0) ⋯ (2^k - 2^{i-1})) / ((2^i - 2^0) ⋯ (2^i - 2^{i-1}))`,

the number of `i`-dimensional subspaces of `F₂^k`.  Mathlib has no Gaussian binomial
coefficient, and `Grassmann.Affine.LinFlat.gaussianBinom` is defined as a cardinality, which is
the wrong shape for the eigenvalue arithmetic of Definition 2.13.  So we define `gauss2` here
by the Pascal recurrence of Fact 2.11, which makes the first of the paper's two identities
definitional, and derive everything else.

The eigenvalue computations use the ratio of Fact 2.12, in the equivalent form

`[ℓ-1 i] · (2^ℓ - 1) = [ℓ i] · (2^{ℓ-i} - 1)`

(`gauss2_pred_mul`), i.e. `[ℓ-1 i]/[ℓ i] = (2^{ℓ-i} - 1)/(2^ℓ - 1)`, which is the paper's
`2^{-i}(2^ℓ - 2^i)/(2^ℓ - 1)` after cancelling `2^i`.  The file also proves the incidence
recursion `gauss2_mul_pow_sub_one`, the bounds `[t p] ≤ 2^{t(t-p)}` and
`[t p] ≤ 2^{p(t-p)+p}`, and the index-`3` comparison `gauss2_three_ratio_le` used for
equation (4).

Natural subtraction truncates (`2 ^ (k - i)` when `i > k`), so every statement below is
either guarded by `i ≤ k` or stated in a subtraction-free additive form.
-/

noncomputable section

namespace Grassmann.NonExpanding

/-! ## Definition 2.10 -/

/-- The Gaussian binomial coefficient `[k i]` at `q = 2` (Definition 2.10 of the paper),
defined by the Pascal recurrence of Fact 2.11.  It is the number of `i`-dimensional subspaces
of `F₂^k` (`card_grVertex_eq_gauss2`). -/
def gauss2 : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, (_ + 1) => 0
  | (k + 1), (i + 1) => gauss2 k (i + 1) + 2 ^ (k - i) * gauss2 k i

@[simp] theorem gauss2_zero_right (k : ℕ) : gauss2 k 0 = 1 := by
  cases k <;> rfl

@[simp] theorem gauss2_zero_succ (i : ℕ) : gauss2 0 (i + 1) = 0 := rfl

/-- **Fact 2.11 of the paper, first identity**:
`[k i] = [k-1 i] + 2^{k-i} [k-1 i-1]`.  It holds by definition of `gauss2`. -/
theorem gauss2_succ_succ (k i : ℕ) :
    gauss2 (k + 1) (i + 1) = gauss2 k (i + 1) + 2 ^ (k - i) * gauss2 k i := rfl

/-- Above the diagonal the coefficient vanishes: a `k`-dimensional space has no
subspace of dimension `> k`. -/
theorem gauss2_eq_zero_of_lt : ∀ {k i : ℕ}, k < i → gauss2 k i = 0 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    match i with
    | 0 => omega
    | (_ + 1) => rfl
  | succ k ih =>
    intro i hi
    match i with
    | 0 => omega
    | (j + 1) =>
      rw [gauss2_succ_succ]
      rw [ih (by omega), ih (by omega)]
      ring

/-- `[k 1] = 2^k - 1`, in subtraction-free form. -/
theorem gauss2_one_add_one (k : ℕ) : gauss2 k 1 + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, gauss2_succ_succ]
    simp only [Nat.sub_zero, gauss2_zero_right, mul_one]
    rw [show gauss2 k (0 + 1) + 2 ^ k + 1 = (gauss2 k 1 + 1) + 2 ^ k from by ring, ih]
    ring

/-! ## The multiplicative recurrence

`[k i+1] (2^{i+1} - 1) = [k i] (2^{k-i} - 1)`, stated additively.  Everything else in this
file is a corollary of it.
-/

/-- The multiplicative Gaussian recurrence, in subtraction-free form:
`[k i+1] · 2^{i+1} + [k i] = [k i] · 2^{k-i} + [k i+1]`. -/
theorem gauss2_mul_recurrence : ∀ (k i : ℕ),
    gauss2 k (i + 1) * 2 ^ (i + 1) + gauss2 k i
      = gauss2 k i * 2 ^ (k - i) + gauss2 k (i + 1) := by
  intro k
  induction k with
  | zero =>
    intro i
    simp [gauss2_zero_succ]
  | succ k ih =>
    intro i
    match i with
    | 0 =>
      have h := gauss2_one_add_one (k + 1)
      simp only [zero_add, gauss2_zero_right, Nat.sub_zero, pow_one, one_mul]
      omega
    | (j + 1) =>
      rcases Nat.lt_or_ge k (j + 1) with hk | hk
      · -- `k ≤ j`: both `[k j+1]` and `[k j+2]` vanish and the identity is trivial.
        have hbz : gauss2 k (j + 1) = 0 := gauss2_eq_zero_of_lt (by omega)
        have haz : gauss2 k (j + 1 + 1) = 0 := gauss2_eq_zero_of_lt (by omega)
        rw [gauss2_succ_succ k (j + 1), gauss2_succ_succ k j, haz, hbz,
          show k - j = 0 from by omega, show k + 1 - (j + 1) = 0 from by omega]
        ring
      · -- `k ≥ j + 1`: write `k = j + 1 + d` so every exponent is subtraction-free.
        obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
        have h1 := ih (j + 1)
        have h2 := ih j
        rw [show j + 1 + d - (j + 1) = d from by omega] at h1
        rw [show j + 1 + d - j = d + 1 from by omega] at h2
        rw [gauss2_succ_succ (j + 1 + d) (j + 1), gauss2_succ_succ (j + 1 + d) j,
          show j + 1 + d - (j + 1) = d from by omega,
          show j + 1 + d - j = d + 1 from by omega,
          show j + 1 + d + 1 - (j + 1) = d + 1 from by omega]
        zify at h1 h2 ⊢
        linear_combination h1 + (2 : ℤ) ^ (d + 1) * h2

/-! ## Fact 2.11, second identity -/

/-- **Fact 2.11 of the paper, second identity**:
`[k i] = 2^i [k-1 i] + [k-1 i-1]`. -/
theorem gauss2_succ_succ' (k i : ℕ) :
    gauss2 (k + 1) (i + 1) = 2 ^ (i + 1) * gauss2 k (i + 1) + gauss2 k i := by
  have h := gauss2_mul_recurrence k i
  rw [gauss2_succ_succ]
  zify at h ⊢
  linear_combination -h

/-! ## Fact 2.12 -/

/-- **Fact 2.12 of the paper**, in exact subtraction-free form:
`[ℓ-1 i] · 2^ℓ + [ℓ i] = [ℓ-1 i] + [ℓ i] · 2^{ℓ-i}`, i.e.
`[ℓ-1 i] · (2^ℓ - 1) = [ℓ i] · (2^{ℓ-i} - 1)`. -/
theorem gauss2_pred_mul (k i : ℕ) :
    gauss2 k i * 2 ^ (k + 1) + gauss2 (k + 1) i
      = gauss2 k i + gauss2 (k + 1) i * 2 ^ (k + 1 - i) := by
  match i with
  | 0 =>
    simp only [gauss2_zero_right, Nat.sub_zero, one_mul]
    ring
  | (j + 1) =>
    rcases Nat.lt_or_ge k j with hk | hk
    · have hbz : gauss2 k (j + 1) = 0 := gauss2_eq_zero_of_lt (by omega)
      have hcz : gauss2 k j = 0 := gauss2_eq_zero_of_lt (by omega)
      rw [gauss2_succ_succ k j, hbz, hcz]
      simp
    · obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
      have h2 := gauss2_mul_recurrence (j + d) j
      rw [show j + d - j = d from by omega] at h2
      rw [gauss2_succ_succ (j + d) j, show j + d - j = d from by omega,
        show j + d + 1 - (j + 1) = d from by omega]
      zify at h2 ⊢
      linear_combination (2 : ℤ) ^ d * h2

/-! ## Positivity and the diagonal -/

/-- On and below the diagonal the coefficient is positive: `F₂^k` has `i`-dimensional
subspaces when `i ≤ k`. -/
theorem gauss2_pos : ∀ {k i : ℕ}, i ≤ k → 0 < gauss2 k i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    match i with
    | 0 => exact Nat.one_pos
    | (_ + 1) => omega
  | succ k ih =>
    intro i hi
    match i with
    | 0 => exact Nat.one_pos
    | (j + 1) =>
      rw [gauss2_succ_succ]
      have hj : 0 < gauss2 k j := ih (by omega)
      have : 0 < 2 ^ (k - j) * gauss2 k j := Nat.mul_pos (Nat.two_pow_pos _) hj
      omega

@[simp] theorem gauss2_self (k : ℕ) : gauss2 k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gauss2_succ_succ, gauss2_eq_zero_of_lt (Nat.lt_succ_self k), Nat.sub_self, ih]
    norm_num

/-- `[n+1 n] = 2^{n+1} - 1`: an `(n+1)`-space has as many hyperplanes as it has lines.

Subtraction-free.  Pascal at `(n+1, n)` gives `[n+2 n+1] = 1 + 2·[n+1 n]`, and `[1 0] = 1`. -/
theorem gauss2_pred (n : ℕ) : gauss2 (n + 1) n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [gauss2_succ_succ (n + 1) n, gauss2_self, show n + 1 - n = 1 from by omega, pow_succ]
    omega

/-! ## The incidence recursion

`[n ℓ](2^ℓ - 1) = (2^n - 1)[n-1 ℓ-1]`: the identity behind "a uniform `ℓ`-space contains a
fixed nonzero vector with probability `(2^ℓ-1)/(2^n-1)`".  It identifies `gauss2` with
`Grassmann.grCard`, and hence with the number of subspaces (`grCard_eq_gauss2` in
`Grassmann.NonExpanding.Counting`).
-/

/-- **The incidence recursion.**  `[k+1 i+1](2^{i+1} - 1) = (2^{k+1} - 1)[k i]`.

Both sides of Fact 2.11's `gauss2_mul_recurrence` at `k+1` and of Fact 2.12's
`gauss2_pred_mul` at `k` equal `[k+1 i](2^{k+1-i} - 1)`, so the two left-hand sides agree. -/
theorem gauss2_mul_pow_sub_one (k i : ℕ) :
    gauss2 (k + 1) (i + 1) * (2 ^ (i + 1) - 1) = (2 ^ (k + 1) - 1) * gauss2 k i := by
  have h1 := gauss2_mul_recurrence (k + 1) i
  have h2 := gauss2_pred_mul k i
  have hp1 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul, mul_comm (2 ^ (k + 1)) (gauss2 k i)]
  omega

/-! ## The crude bound `[t p] ≤ 2^{t(t-p)}`

Used in the proof of Proposition B.3 (Appendix B) and, through it, in Claim 2.18's
`|β_r| ≤ 2^{6ℓ²}`.
-/

/-- Two powers strictly below `2^n` still fit under it. -/
theorem two_pow_add_two_pow_le {a b n : ℕ} (ha : a < n) (hb : b < n) :
    2 ^ a + 2 ^ b ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (2 : ℕ) ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 : ℕ) ^ b ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsplit : (2 : ℕ) ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
  omega

/-- The crude estimate `[t p] ≤ 2^{t(t-p)}`, used in the proof of Proposition B.3.

Induction via Fact 2.11's second identity `[k+1 i+1] = 2^{i+1}[k i+1] + [k i]`: with
`k = i+1+e` both summands lie strictly below the target exponent `(k+1)(k-i)`, so their sum
stays under it.  The first identity does not work here: its second term alone already
reaches the bound. -/
theorem gauss2_le_two_pow : ∀ (t p : ℕ), gauss2 t p ≤ 2 ^ (t * (t - p)) := by
  intro t
  induction t with
  | zero =>
    intro p
    match p with
    | 0 => simp
    | (_ + 1) => simp
  | succ k ih =>
    intro p
    match p with
    | 0 => simpa using Nat.one_le_two_pow
    | (i + 1) =>
      rcases Nat.lt_or_ge i k with hik | hik
      · obtain ⟨e, rfl⟩ : ∃ e, k = i + 1 + e := ⟨k - i - 1, by omega⟩
        have h1 : gauss2 (i + 1 + e) (i + 1) ≤ 2 ^ ((i + 1 + e) * e) := by
          have h := ih (i + 1)
          rwa [show i + 1 + e - (i + 1) = e from by omega] at h
        have h2 : gauss2 (i + 1 + e) i ≤ 2 ^ ((i + 1 + e) * (e + 1)) := by
          have h := ih i
          rwa [show i + 1 + e - i = e + 1 from by omega] at h
        rw [gauss2_succ_succ', show i + 1 + e + 1 - (i + 1) = e + 1 from by omega]
        refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2) ?_
        rw [← pow_add]
        exact two_pow_add_two_pow_le (by nlinarith) (by nlinarith)
      · rcases Nat.eq_or_lt_of_le hik with heq | hlt
        · subst heq
          simp
        · rw [gauss2_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _

/-! ## The sharp bound `[t p] ≤ 2^{p(t-p)+p}`

The crude `gauss2_le_two_pow` cannot control *ratios* of Gaussian coefficients: its exponent
`t(t-p)` grows with the ambient `t`, so `[k-D, ℓ-D] / [k-j, ℓ-j]` is not bounded by it as
`k → ∞`.  Claim 2.18's `β` estimates need the true order of magnitude, `2^{p(t-p)}` up to a
factor `2^p`.

Together with `two_pow_le_gauss2` (in `Grassmann.NonExpanding.Counting`), which supplies the
matching lower bound `2^{p(t-p)} ≤ [t p]`, this determines `[t p]` up to a factor `2^p`.
-/

/-- **The sharp upper bound.**  `[t p] ≤ 2^{p(t-p)+p}`.

Induction on `p` through the ratio form `[t p+1](2^{p+1}-1) = [t p](2^{t-p}-1)`
(`gauss2_mul_recurrence`): since `2^p ≤ 2^{p+1}-1`, it gives `[t p+1]·2^p ≤ [t p]·2^{t-p}`,
and the exponents then match exactly. -/
theorem gauss2_le_two_pow_tight : ∀ (t p : ℕ), gauss2 t p ≤ 2 ^ (p * (t - p) + p) := by
  intro t p
  induction p with
  | zero => simp
  | succ i ih =>
    rcases Nat.lt_or_ge t (i + 1) with h | h
    · rw [gauss2_eq_zero_of_lt h]
      exact Nat.zero_le _
    · obtain ⟨e, rfl⟩ : ∃ e, t = i + 1 + e := ⟨t - i - 1, by omega⟩
      rw [show i + 1 + e - i = e + 1 from by omega] at ih
      -- `[t i+1] · 2^i ≤ [t i] · 2^{t-i}`.
      have hrec := gauss2_mul_recurrence (i + 1 + e) i
      rw [show i + 1 + e - i = e + 1 from by omega] at hrec
      have hpow : gauss2 (i + 1 + e) (i + 1) * 2 ^ (i + 1)
          = 2 * (gauss2 (i + 1 + e) (i + 1) * 2 ^ i) := by
        rw [pow_succ]; ring
      have hAP : gauss2 (i + 1 + e) (i + 1) ≤ gauss2 (i + 1 + e) (i + 1) * 2 ^ i :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)
      have hstep : gauss2 (i + 1 + e) (i + 1) * 2 ^ i
          ≤ gauss2 (i + 1 + e) i * 2 ^ (e + 1) := by omega
      -- Chain through the inductive hypothesis and cancel the `2^i`.
      have hchain : gauss2 (i + 1 + e) (i + 1) * 2 ^ i
          ≤ 2 ^ ((i + 1) * (i + 1 + e - (i + 1)) + (i + 1)) * 2 ^ i := by
        refine hstep.trans ?_
        refine le_trans (Nat.mul_le_mul_right _ ih) ?_
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by rw [show i + 1 + e - (i + 1) = e from by omega]; nlinarith)
      exact Nat.le_of_mul_le_mul_right hchain (Nat.two_pow_pos i)

/-! ## Fact 2.12, real form

The paper writes the ratio as `2^{-i}(2^ℓ - 2^i)/(2^ℓ - 1)`, then notes it is
`2^{-i} + O(2^{-ℓ})`.  Cancelling `2^i` in the numerator gives the equivalent, and for our
purposes more convenient, `(2^{ℓ-i} - 1)/(2^ℓ - 1)`.
-/

/-- `[n 1] = 2^n - 1` in `ℝ`. -/
theorem gauss2_one_real (n : ℕ) : (gauss2 n 1 : ℝ) = (2 : ℝ) ^ n - 1 := by
  have h := gauss2_one_add_one n
  have hc : ((gauss2 n 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast h
  linarith

/-- Fact 2.12 (`gauss2_pred_mul`) over `ℝ`: `[k i](2^{k+1} - 1) = [k+1 i](2^{k+1-i} - 1)`. -/
theorem gauss2_pred_mul_real (k i : ℕ) :
    (gauss2 k i : ℝ) * ((2 : ℝ) ^ (k + 1) - 1)
      = (gauss2 (k + 1) i : ℝ) * ((2 : ℝ) ^ (k + 1 - i) - 1) := by
  have h := gauss2_pred_mul k i
  have hcast : ((gauss2 k i * 2 ^ (k + 1) + gauss2 (k + 1) i : ℕ) : ℝ)
      = ((gauss2 k i + gauss2 (k + 1) i * 2 ^ (k + 1 - i) : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hcast
  linarith [hcast]

/-- **Fact 2.12 of the paper**, as a ratio: for `i ≤ ℓ`,
`[ℓ-1 i] / [ℓ i] = (2^{ℓ-i} - 1)/(2^ℓ - 1)`, equivalently `2^{-i}(2^ℓ - 2^i)/(2^ℓ - 1)`. -/
theorem gauss2_ratio (k i : ℕ) (hi : i ≤ k + 1) :
    (gauss2 k i : ℝ) / (gauss2 (k + 1) i : ℝ)
      = ((2 : ℝ) ^ (k + 1 - i) - 1) / ((2 : ℝ) ^ (k + 1) - 1) := by
  have hpos : (0 : ℝ) < (gauss2 (k + 1) i : ℝ) := by
    exact_mod_cast gauss2_pos hi
  have hden : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_one] at this
    linarith
  rw [div_eq_div_iff hpos.ne' hden.ne']
  linarith [gauss2_pred_mul_real k i]


/-- `gauss2_mul_pow_sub_one` over `ℝ`, with the `ℕ`-subtractions discharged. -/
theorem gauss2_mul_pow_sub_one_real (k i : ℕ) :
    (gauss2 (k + 1) (i + 1) : ℝ) * ((2 : ℝ) ^ (i + 1) - 1)
      = ((2 : ℝ) ^ (k + 1) - 1) * (gauss2 k i : ℝ) := by
  have h := gauss2_mul_pow_sub_one k i
  have h1 : (1 : ℕ) ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  have h2 : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hc : ((gauss2 (k + 1) (i + 1) * (2 ^ (i + 1) - 1) : ℕ) : ℝ)
      = (((2 ^ (k + 1) - 1) * gauss2 k i : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2] at hc
  push_cast at hc
  exact hc

/-- **The one-step containment ratio.**  `[a-1, b-1] / [a, b] = (2^b - 1)/(2^a - 1)`, hence
at most `2^{b+1-a}`, for `1 ≤ b ≤ a`.

This is the probability that a uniformly random `b`-space of an `a`-dimensional space contains
a fixed nonzero vector; it makes the exceptional families of Appendix A a
`2^{·-k}`-fraction. -/
theorem gauss2_ratio_pred_le {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (gauss2 (a - 1) (b - 1) : ℝ) / (gauss2 a b : ℝ)
      ≤ (2 : ℝ) ^ (b + 1) / (2 : ℝ) ^ a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hg : (0 : ℝ) < (gauss2 (a' + 1) (b' + 1) : ℝ) := by exact_mod_cast gauss2_pos hba
  have hA2 : (2 : ℝ) ≤ (2 : ℝ) ^ (a' + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (a' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hB2 : (2 : ℝ) ≤ (2 : ℝ) ^ (b' + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (b' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (0 : ℝ) < (2 : ℝ) ^ (a' + 1) - 1 := by linarith
  have hratio : (gauss2 a' b' : ℝ) / (gauss2 (a' + 1) (b' + 1) : ℝ)
      = ((2 : ℝ) ^ (b' + 1) - 1) / ((2 : ℝ) ^ (a' + 1) - 1) := by
    rw [div_eq_div_iff hg.ne' hden.ne']
    linarith [gauss2_mul_pow_sub_one_real a' b']
  rw [hratio, div_le_div_iff₀ hden (by positivity : (0:ℝ) < (2:ℝ) ^ (a' + 1))]
  have hpow : (2 : ℝ) ^ (b' + 1 + 1) = 2 * (2 : ℝ) ^ (b' + 1) := by ring
  rw [hpow]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (2:ℝ) ^ (b' + 1))
    (by linarith : (0:ℝ) ≤ (2:ℝ) ^ (a' + 1) - 2)]

/-! ## The index-`3` closed form and the `A₄` coefficient comparison

`equation4` compares `[ℓ 3]/[k 3]`, the coefficient of the `d = 3` fibre, with
`[ℓ 1]³/2^{3k}`, the coefficient in the paper's `A₄ = [ℓ 1]³ E_{x,y,z}[...]`.  The two agree to
leading order but not exactly, so the comparison needs the closed form at index `3`.
-/

/-- **The closed form at index `3`.**  `21 [n 3] = (2^n - 1)(2^{n-1} - 1)(2^{n-2} - 1)`,
by three applications of the incidence recursion `gauss2_mul_pow_sub_one_real`. -/
theorem gauss2_three_real (m : ℕ) :
    21 * (gauss2 (m + 3) 3 : ℝ)
      = ((2 : ℝ) ^ (m + 3) - 1) * ((2 : ℝ) ^ (m + 2) - 1) * ((2 : ℝ) ^ (m + 1) - 1) := by
  have h1 := gauss2_mul_pow_sub_one_real (m + 2) 2
  have h2 := gauss2_mul_pow_sub_one_real (m + 1) 1
  have h3 : (gauss2 (m + 1) 1 : ℝ) = (2 : ℝ) ^ (m + 1) - 1 := gauss2_one_real (m + 1)
  norm_num at h1 h2
  rw [h3] at h2
  linear_combination 3 * h1 + ((2 : ℝ) ^ (m + 3) - 1) * h2

/-- The real inequality behind `gauss2_three_ratio_le`, with `a = 2^ℓ` and `b = 2^k`. -/
theorem gauss2_three_aux {a b : ℝ} (ha : 8 ≤ a) (hb : 2 * a ≤ b) :
    (a - 2) * (a - 4) * b ^ 3 ≤ (a - 1) ^ 2 * ((b - 1) * (b - 2) * (b - 4)) := by
  have hb8 : (16 : ℝ) ≤ b := by linarith
  have key : 7 * (a - 1) ^ 2 ≤ (4 * a - 7) * b := by nlinarith [sq_nonneg (a - 8)]
  nlinarith [key, sq_nonneg (a - 1), sq_nonneg b,
    mul_pos (by linarith : (0:ℝ) < b) (by linarith : (0:ℝ) < b)]

/-- **The `A₄` coefficient comparison.**  For `3 ≤ ℓ < k`,
`[ℓ 3] · 2^{3k} ≤ [ℓ 1]³ · [k 3]`, i.e. the coefficient `[ℓ 3]/[k 3]` of the `d = 3` fibre is
at most the coefficient `[ℓ 1]³/2^{3k}` of the paper's `A₄`.

Since the third-order correlation is nonnegative (it is `∑_φ f̂(φ)⁴`), this is the direction
equation (4) needs. -/
theorem gauss2_three_ratio_le {ell k : ℕ} (hl : 3 ≤ ell) (hlk : ell + 1 ≤ k) :
    (gauss2 ell 3 : ℝ) * ((2 : ℝ) ^ k) ^ 3
      ≤ (gauss2 ell 1 : ℝ) ^ 3 * (gauss2 k 3 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ell = m + 3 := ⟨ell - 3, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have hA := gauss2_three_real m
  have hB := gauss2_three_real n
  have e1 : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
  have e2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
  have f1 : (2 : ℝ) ^ (n + 3) = 4 * (2 : ℝ) ^ (n + 1) := by ring
  have f2 : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
  set A : ℝ := (2 : ℝ) ^ (m + 1) with hAdef
  set B : ℝ := (2 : ℝ) ^ (n + 1) with hBdef
  rw [e1, e2] at hA
  rw [f1, f2] at hB
  have hone : (gauss2 (m + 3) 1 : ℝ) = 4 * A - 1 := by
    rw [gauss2_one_real, e1]
  have hA2 : (2 : ℝ) ≤ A := by
    rw [hAdef]
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hAB : 2 * A ≤ B := by
    rw [hAdef, hBdef]
    calc (2 : ℝ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 2) := by ring
      _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkey := gauss2_three_aux (a := 4 * A) (b := 4 * B) (by linarith) (by linarith)
  rw [hone, f1]
  have h21A : (gauss2 (m + 3) 3 : ℝ) = (4 * A - 1) * (2 * A - 1) * (A - 1) / 21 := by
    linarith [hA]
  have h21B : (gauss2 (n + 3) 3 : ℝ) = (4 * B - 1) * (2 * B - 1) * (B - 1) / 21 := by
    linarith [hB]
  rw [h21A, h21B]
  have hprod : (0 : ℝ)
      ≤ (4 * A - 1) * ((4 * A - 1) ^ 2 * ((4 * B - 1) * (4 * B - 2) * (4 * B - 4))
          - (4 * A - 2) * (4 * A - 4) * (4 * B) ^ 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hprod]


/-- **Monotonicity along the diagonal.**  `[a b] ≤ [a+1, b+1]` for `b ≤ a`, from the
incidence recursion `[a+1, b+1](2^{b+1} - 1) = (2^{a+1} - 1)[a b]`.

This is what makes `equation4`'s coefficient `[k-3, ℓ-3] - [k-4, ℓ-4]` nonnegative. -/
theorem gauss2_le_succ_succ {a b : ℕ} (hba : b ≤ a) :
    gauss2 a b ≤ gauss2 (a + 1) (b + 1) := by
  have h := gauss2_mul_pow_sub_one a b
  have hx : 0 < 2 ^ (b + 1) - 1 := by
    have : 2 ^ 1 ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hxy : 2 ^ (b + 1) - 1 ≤ 2 ^ (a + 1) - 1 := by
    have : 2 ^ (b + 1) ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_contra hcon
  push Not at hcon
  have h1 : gauss2 (a + 1) (b + 1) * (2 ^ (b + 1) - 1) < gauss2 a b * (2 ^ (b + 1) - 1) :=
    (Nat.mul_lt_mul_right hx).mpr hcon
  have h2 : gauss2 a b * (2 ^ (b + 1) - 1) ≤ gauss2 a b * (2 ^ (a + 1) - 1) :=
    Nat.mul_le_mul_left _ hxy
  rw [h, mul_comm ((2 : ℕ) ^ (a + 1) - 1) (gauss2 a b)] at h1
  omega



end Grassmann.NonExpanding
