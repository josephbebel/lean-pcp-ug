import Games.FeigeKilian.McKayWormald.Forward.FactorialLowerEndpoint

/-!
# McKay–Wormald: positivity of the forward lower bound

The signed factorial-moment correction in the lower bound for the forward `d`-switching count
(Lemma 4.4 of McKay–Wormald) is not nonnegative at every selected degree. This file bounds the
weighted `Q`-terms of Lemma 3.5 by geometric scales, so that the negative selector-error tail is
kept rather than discarded, and deduces that the forward lower bound
`mckayWormaldDSwitching_cleanLowerFactorialEndpoint` is eventually positive on the classes
`(0, δ, 0)` with `0 < δ ≤ N₂`. Dividing by it gives, in the last theorem of the file, the upper
bound for the ratio of the sizes of the adjacent classes `(0, δ, 0)` and `(0, δ - 1, 0)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- The Lemma 3.5 term `Q(r)`, weighted by `r (r - 1)`, is at most `(4δ/n)^r` when `d ≥ 4`. -/
lemma mckayWormaldLemma35Q_factorial_weight_le_four_delta_over_n
    {n d δ r : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d) :
    mckayWormaldLemma35Q n d δ r *
        ((r : ℝ) * ((r : ℝ) - 1)) ≤
      (4 * (δ : ℝ) / (n : ℝ)) ^ r := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d by omega)
  have hdR4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
    linarith
  have hM2 : (0 : ℝ) <
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    positivity
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hweightR : (r : ℝ) * ((r : ℝ) - 1) ≤ (r.factorial : ℝ) := by
    have hweightNat : (r * (r - 1) : ℕ) ≤ r.factorial := by
      by_cases hr : r < 2
      · have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
      · exact mckayWormald_factorial_weight_le r (by omega)
    rw [← mckayWormald_nat_factorial_moment_cast r]
    exact_mod_cast hweightNat
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (Nat.zero_le δ)
  have hdescδ :
      ((δ.descFactorial r : ℕ) : ℝ) ≤ (δ : ℝ) ^ r := by
    exact_mod_cast Nat.descFactorial_le_pow δ r
  have hdescd :
      ((d.descFactorial (2 * r) : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * r) := by
    exact_mod_cast Nat.descFactorial_le_pow d (2 * r)
  have hnum :
      (2 : ℝ) ^ r * ((δ.descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ r * (δ : ℝ) ^ r * (d : ℝ) ^ (2 * r) := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdescδ (by positivity))
      hdescd (by positivity) (by positivity)
  have hnumBase :
      (2 : ℝ) ^ r * ((δ.descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) ≤
        (4 * (δ : ℝ) / (n : ℝ)) ^ r *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r := by
    calc
      (2 : ℝ) ^ r * ((δ.descFactorial r : ℕ) : ℝ) *
            ((d.descFactorial (2 * r) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ r * (δ : ℝ) ^ r * (d : ℝ) ^ (2 * r) := hnum
      _ = ((2 * (δ : ℝ)) ^ r) * ((d : ℝ) ^ 2) ^ r := by
        rw [← mul_pow, ← pow_mul]
      _ = ((2 * (δ : ℝ)) * (d : ℝ) ^ 2) ^ r := by
        simp only [mul_pow]
      _ ≤ ((4 * (δ : ℝ) / (n : ℝ)) *
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) ^ r := by
        have hbase0 :
            (2 * (δ : ℝ) * (d : ℝ)) * (d : ℝ) ≤
              (2 * (δ : ℝ) * (d : ℝ)) * (2 * ((d : ℝ) - 1)) := by
          exact mul_le_mul_of_nonneg_left
            (by linarith [hdR4] :
              (d : ℝ) ≤ 2 * ((d : ℝ) - 1))
            (mul_nonneg (mul_nonneg (by norm_num) hδR) hdR.le)
        have hbase :
            (2 * (δ : ℝ) * (d : ℝ) ^ 2) ≤
              (4 * (δ : ℝ) / (n : ℝ)) *
                ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by
          calc
            2 * (δ : ℝ) * (d : ℝ) ^ 2 =
                (2 * (δ : ℝ) * (d : ℝ)) * (d : ℝ) := by ring
            _ ≤ (2 * (δ : ℝ) * (d : ℝ)) *
                (2 * ((d : ℝ) - 1)) := hbase0
            _ = (4 * (δ : ℝ) / (n : ℝ)) *
                ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by
              field_simp [ne_of_gt hnR]
              ring
        exact pow_le_pow_left₀ (by positivity) hbase r
      _ = (4 * (δ : ℝ) / (n : ℝ)) ^ r *
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r := by
        rw [mul_pow]
  rw [mckayWormaldLemma35Q]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hfac (pow_pos hM2 r))).2
  calc
    (2 : ℝ) ^ r * ((δ.descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) *
        ((r : ℝ) * ((r : ℝ) - 1)) ≤
      (2 : ℝ) ^ r * ((δ.descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) *
        (r.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hweightR (by positivity)
    _ ≤
      ((4 * (δ : ℝ) / (n : ℝ)) ^ r *
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r) *
          (r.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hnumBase hfac.le
    _ = (4 * (δ : ℝ) / (n : ℝ)) ^ r *
        ((r.factorial : ℝ) *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r) := by ring

  end

/-- The selector-error part of the weighted `Q(r)` term is at most `(8δ/n)^r` under the size
conditions `δ ≤ N₂`, `10240 (N₂ + d + 2) ≤ n` and base error below `1/2`. This pointwise bound
is summed after normalizing by the class size. -/
lemma mckayWormaldLemma35Q_error_weight_le_eight_delta_over_n
    {n d δ r : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hδ : δ ≤ mckayWormaldN2 n d)
    (hscale : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hsmall : mckayWormaldLemma35SelectorBaseError n d < (1 / 2 : ℝ)) :
    mckayWormaldLemma35Q n d δ r *
        (mckayWormaldLemma35SelectorError n d r) *
          ((r : ℝ) * ((r : ℝ) - 1)) ≤
      (8 * (δ : ℝ) / (n : ℝ)) ^ r := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (Nat.zero_le δ)
  have hqweight := mckayWormaldLemma35Q_factorial_weight_le_four_delta_over_n
    (n := n) (d := d) (δ := δ) (r := r) hn hd
  let ε : ℝ := mckayWormaldLemma35SelectorBaseError n d
  let ε' : ℝ := ε / (1 - ε)
  have hεhalf : ε < (1 / 2 : ℝ) := by
    simpa [ε] using hsmall
  have hε0 : 0 ≤ ε := by
    dsimp [ε, mckayWormaldLemma35SelectorBaseError]
    positivity
  have hden : 0 < 1 - ε := by linarith
  have hε'0 : 0 ≤ ε' := by
    dsimp [ε']
    exact div_nonneg hε0 hden.le
  have hε'lt : ε' < 1 := by
    dsimp [ε']
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hE0 : 0 ≤ mckayWormaldLemma35SelectorError n d r := by
    simpa [ε, ε', mckayWormaldLemma35SelectorError] using
      (mckayWormaldLemma35SelectorError_nonneg_of_base hε0 hεhalf r)
  have hEupper : mckayWormaldLemma35SelectorError n d r ≤ (1 + ε') ^ r := by
    have hbase0 : 0 ≤ 1 - ε' := by linarith
    have hpow0 : 0 ≤ (1 - ε') ^ r := pow_nonneg hbase0 _
    dsimp [ε, ε', mckayWormaldLemma35SelectorError]
    linarith
  let a : ℝ := 4 * (δ : ℝ) / (n : ℝ)
  let b : ℝ := 8 * (δ : ℝ) / (n : ℝ)
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (mul_nonneg (by norm_num) hδR) hnR.le
  have hb0 : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg (mul_nonneg (by norm_num) hδR) hnR.le
  have hδscale : 10240 * δ ≤ n := by
    omega
  have h16δ : 16 * δ ≤ n := by omega
  have hbhalf : b ≤ (1 / 2 : ℝ) := by
    dsimp [b]
    have h16δR : (16 : ℝ) * (δ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h16δ
    apply (div_le_iff₀ hnR).2
    nlinarith
  have hbase : a * (1 + ε') ≤ b := by
    dsimp [a, b]
    have hmul : 0 ≤ (4 : ℝ) * (δ : ℝ) / (n : ℝ) := ha0
    have hfactor : 1 + ε' ≤ (2 : ℝ) := by linarith
    have htwo :
        (4 * (δ : ℝ) / (n : ℝ)) * (1 + ε') ≤
          (4 * (δ : ℝ) / (n : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left hfactor hmul
    calc
      (4 * (δ : ℝ) / (n : ℝ)) * (1 + ε') ≤
          (4 * (δ : ℝ) / (n : ℝ)) * 2 := htwo
      _ = 8 * (δ : ℝ) / (n : ℝ) := by ring
  have hpow : (a * (1 + ε')) ^ r ≤ b ^ r := by
    exact pow_le_pow_left₀
      (mul_nonneg ha0 (by linarith [hε'0])) hbase r
  have hqE :
      mckayWormaldLemma35Q n d δ r *
          mckayWormaldLemma35SelectorError n d r *
            ((r : ℝ) * ((r : ℝ) - 1)) ≤ b ^ r := by
    have hqweight' :
        mckayWormaldLemma35Q n d δ r *
            ((r : ℝ) * ((r : ℝ) - 1)) ≤ a ^ r := by
      simpa [a] using hqweight
    have hmul := mul_le_mul hqweight' hEupper hE0 (pow_nonneg ha0 _)
    calc
      mckayWormaldLemma35Q n d δ r *
          mckayWormaldLemma35SelectorError n d r *
            ((r : ℝ) * ((r : ℝ) - 1)) =
        (mckayWormaldLemma35Q n d δ r *
          ((r : ℝ) * ((r : ℝ) - 1))) *
            mckayWormaldLemma35SelectorError n d r := by ring
      _ ≤ (a ^ r) * (1 + ε') ^ r := hmul
      _ = (a * (1 + ε')) ^ r := by rw [mul_pow]
      _ ≤ b ^ r := hpow
  simpa [b] using hqE

/-- The normalized signed factorial moment `L` of a nonempty class with `δ ≤ N₂` double links
satisfies `L ≥ -128 δ² / n`, when `d ≥ 4`, `10240 (N₂ + d + 2) ≤ n` and the base selector error
is below `1/2`. This is the error term in the factorial-moment lower bound. -/
theorem mckayWormaldConfigurationClass_lowerFactorialMoment_ge_errorBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hscale : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n)
    (hsmall : mckayWormaldLemma35SelectorBaseError n d < (1 / 2 : ℝ))
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i)) :
    let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n d i.2.1.1 r
    let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n d r
    let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
    let L : ℝ :=
      ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
          q r * (1 - E r) * (r * (r - 1) : ℝ)
    (-(128 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ)) ≤ L) := by
  dsimp only
  let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n d i.2.1.1 r
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n d r
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let a : ℝ := 4 * (i.2.1.1 : ℝ) / (n : ℝ)
  let b : ℝ := 8 * (i.2.1.1 : ℝ) / (n : ℝ)
  let S : ℝ := ((mckayWormaldN2 n d + d + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d : ℝ) + S) / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast hcard
  have hq0 : ∀ r : ℕ, 0 ≤ q r := by
    intro r
    dsimp [q, mckayWormaldLemma35Q]
    have hdn0 : (0 : ℝ) < d := by
      exact_mod_cast (show 0 < d by omega)
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hM2 : (0 : ℝ) < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
      positivity
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))
      (mul_nonneg (by positivity) (pow_nonneg hM2.le _))
  have hε0 : 0 ≤ mckayWormaldLemma35SelectorBaseError n d := by
    have hS0 : 0 ≤ S := by
      dsimp [S]
      exact_mod_cast (Nat.zero_le (mckayWormaldN2 n d + d + 2))
    have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast (Nat.zero_le d)
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (mul_nonneg (by norm_num) hS0) hnR.le
    have hB0 : 0 ≤ B := by
      dsimp [B]
      exact div_nonneg
        (mul_nonneg (by norm_num) (add_nonneg hd0 hS0)) hnR.le
    change 0 ≤ 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
      (mul_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
  have hεhalf : mckayWormaldLemma35SelectorBaseError n d < (1 / 2 : ℝ) := hsmall
  have hE0 : ∀ r : ℕ, 0 ≤ E r := by
    intro r
    dsimp [E]
    exact mckayWormaldLemma35SelectorError_nonneg_of_base hε0 hεhalf r
  have hmass0 : ∀ v : Fin n,
      0 ≤ ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C := by
    intro v
    exact div_nonneg (Nat.cast_nonneg _) hCpos.le
  have hmassle : ∀ v : Fin n,
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C ≤ 1 := by
    intro v
    have hsubset :
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card ≤
          Fintype.card (mckayWormaldConfigurationClass i) := by
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hsubsetR :
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card ≤ C := by
      dsimp [C]
      exact_mod_cast hsubset
    apply (div_le_iff₀ hCpos).2
    rw [one_mul]
    exact hsubsetR
  have hterm : ∀ (v : Fin n) (r : ℕ),
      r ∈ Finset.range (i.2.1.1 + 1) →
      -(if 2 ≤ r then b ^ r else 0) ≤
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
            q r * (1 - E r) * (r * (r - 1) : ℝ) := by
    intro v r hr
    have hrd : r ≤ i.2.1.1 := by
      have := Finset.mem_range.mp hr
      omega
    have hqEr :=
      mckayWormaldLemma35Q_error_weight_le_eight_delta_over_n
        (n := n) (d := d) (δ := i.2.1.1) (r := r) hn hd hi hscale hsmall
    have hqEr' : q r * E r * (r * (r - 1) : ℝ) ≤ b ^ r := by
      simpa [q, E, b] using hqEr
    by_cases hr2 : 2 ≤ r
    · have hw0 : 0 ≤ (r * (r - 1) : ℝ) := by
        have hrreal : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        have hrr : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
        exact mul_nonneg (by positivity) hrr
      have hmain0 : 0 ≤
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
            q r * (r * (r - 1) : ℝ) := by
        exact mul_nonneg (mul_nonneg (hmass0 v) (hq0 r)) hw0
      have herr0 : 0 ≤ q r * E r * (r * (r - 1) : ℝ) := by
        exact mul_nonneg (mul_nonneg (hq0 r) (hE0 r)) hw0
      have herrmass :
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              (q r * E r * (r * (r - 1) : ℝ)) ≤ b ^ r := by
        have hmul := mul_le_mul (hmassle v) hqEr' herr0 (by norm_num : (0 : ℝ) ≤ 1)
        calc
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
                (q r * E r * (r * (r - 1) : ℝ)) ≤ 1 * b ^ r := hmul
          _ = b ^ r := by ring
      have hidentity :
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              q r * (1 - E r) * (r * (r - 1) : ℝ) =
            (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              q r * (r * (r - 1) : ℝ)) -
              (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
                (q r * E r * (r * (r - 1) : ℝ))) := by ring
      rw [hidentity]
      have hnonneg :
          0 ≤ ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
            (q r * E r * (r * (r - 1) : ℝ)) :=
        mul_nonneg (hmass0 v) herr0
      rw [ite_eq_left hr2]
      linarith
    · have hrsmall : r < 2 := Nat.lt_of_not_ge hr2
      have hrle : r ≤ 1 := by
        exact Nat.le_of_lt_succ (by simpa using hrsmall)
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hif : ¬ (2 : ℕ) ≤ 0 := by omega
        rw [ite_eq_right hif]
        simp only [Nat.cast_zero, zero_mul, mul_zero, neg_zero]
        change (0 : ℝ) ≤ 0
        exact le_rfl
      · have hrone : r = 1 := Nat.le_antisymm hrle hrpos
        subst r
        have hif : ¬ (2 : ℕ) ≤ 1 := by omega
        rw [ite_eq_right hif]
        simp only [Nat.cast_one, sub_self, mul_zero, neg_zero]
        change (0 : ℝ) ≤ 0
        exact le_rfl
  have h16δ : 16 * i.2.1.1 ≤ n := by omega
  have hb0 : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg
      (mul_nonneg (by norm_num) (by exact_mod_cast (Nat.zero_le i.2.1.1)))
      hnR.le
  have hbhalf : b ≤ (1 / 2 : ℝ) := by
    dsimp [b]
    have h16δR : (16 : ℝ) * (i.2.1.1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h16δ
    apply (div_le_iff₀ hnR).2
    calc
      8 * (i.2.1.1 : ℝ) = (1 / 2 : ℝ) * (16 * (i.2.1.1 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left h16δR (by norm_num)
  have hsumv : ∀ v : Fin n,
      -(2 * b ^ 2) ≤
        ∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
            q r * (1 - E r) * (r * (r - 1) : ℝ) := by
    intro v
    have htail :=
      mckayWormald_finite_geometric_second_tail_le_two_mul_sq
        (a := b) hb0 hbhalf i.2.1.1
    have hsum := Finset.sum_le_sum (fun r hr => hterm v r hr)
    calc
      -(2 * b ^ 2) ≤
          -(∑ r ∈ Finset.range (i.2.1.1 + 1),
            if 2 ≤ r then b ^ r else 0) := by linarith
      _ = ∑ r ∈ Finset.range (i.2.1.1 + 1),
          -(if 2 ≤ r then b ^ r else 0) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ ∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
            q r * (1 - E r) * (r * (r - 1) : ℝ) := hsum
  have htotal :
      (∑ v : Fin n, -(2 * b ^ 2)) ≤
        ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
            q r * (1 - E r) * (r * (r - 1) : ℝ) := by
    apply Finset.sum_le_sum
    intro v hv
    exact hsumv v
  calc
    -(128 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ)) =
        ∑ v : Fin n, -(2 * b ^ 2) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [b]
      field_simp [ne_of_gt hnR]
      ring
    _ ≤ ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
          q r * (1 - E r) * (r * (r - 1) : ℝ) := htotal

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- For `d ≥ 4` with `n d` even and `d = o(√n)`, eventually every class `(0, δ, 0)` with
`0 < δ ≤ N₂` satisfies `L ≥ -128 δ² / n`. -/
theorem mckayWormaldSelectors_eventually_lowerFactorialMoment_ge_errorBound_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
        let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
        let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
        let L : ℝ :=
          ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              q r * (1 - E r) * (r * (r - 1) : ℝ)
        (-(128 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ)) ≤ L) := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hendpoint := mckayWormaldSelectors_error_endpoint_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      mckayWormaldLemma35SelectorBaseError n (d n) < (1 / 2 : ℝ) :=
    by
      simpa [mckayWormaldLemma35SelectorBaseError] using
        (tendsto_order.1 hendpoint).2 (1 / 2 : ℝ) (by norm_num)
  filter_upwards [hrect, hbudget, hsmall, hd, eventually_gt_atTop (0 : ℕ)] with
    n hrect hbudget hsmall hdn hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  dsimp only
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  exact mckayWormaldConfigurationClass_lowerFactorialMoment_ge_errorBound
    i hn hdn hi hbudget hsmall hclass

/-- The real-valued forward lower bound is positive once `L ≥ -128 δ² / n` and
`n ≥ 10240 (d + 2)`, `n ≥ 10240 δ`. -/
lemma mckayWormald_lowerFactorialEndpoint_pos_of_scale
    {n d δ L : ℝ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hδ : 0 < δ)
    (hscale : 10240 * (d + 2) ≤ n)
    (hδscale : 10240 * δ ≤ n)
    (hL : -(128 * δ ^ 2 / n) ≤ L) :
    0 < 4 * δ * (n * d - 4 * δ) ^ 2 -
        44 * δ * d * (n * d - 4 * δ) -
        4 * d * (n * d) * (4 * δ * d - 2 * (L + 2 * δ)) := by
  let M : ℝ := n * d
  have hd0 : 0 ≤ d := by linarith
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hAM : M - 4 * δ ≤ M := by linarith
  have hhalf : M / 2 ≤ M - 4 * δ := by
    have hnd : 16 * δ ≤ n * d := by
      nlinarith [hδscale, hd]
    linarith
  have hA0 : 0 ≤ M - 4 * δ := by linarith
  have hB0 : 0 ≤ M / 2 := by positivity
  have hsqprod :
      0 ≤ (M - 4 * δ - M / 2) * (M - 4 * δ + M / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : (M / 2) ^ 2 ≤ (M - 4 * δ) ^ 2 := by
    nlinarith [hsqprod]
  have hfirst :
      δ * M ^ 2 ≤ 4 * δ * (M - 4 * δ) ^ 2 := by
    calc
      δ * M ^ 2 = 4 * δ * (M / 2) ^ 2 := by ring
      _ ≤ 4 * δ * (M - 4 * δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  have hneg :
      -(44 * δ * d) * M ≤ -(44 * δ * d) * (M - 4 * δ) := by
    have h := neg_le_neg (mul_le_mul_of_nonneg_left hAM
      (by positivity : (0 : ℝ) ≤ 44 * δ * d))
    calc
      -(44 * δ * d) * M = -(44 * δ * d * M) := by ring
      _ ≤ -(44 * δ * d * (M - 4 * δ)) := h
      _ = -(44 * δ * d) * (M - 4 * δ) := by ring
  have hLmul :
      -(1024 * d * M * δ ^ 2 / n) ≤ 8 * d * M * L := by
    have hmul := mul_le_mul_of_nonneg_left hL
      (by positivity : 0 ≤ 8 * d * M)
    calc
      -(1024 * d * M * δ ^ 2 / n) =
          (8 * d * M) * (-(128 * δ ^ 2 / n)) := by ring
      _ ≤ (8 * d * M) * L := hmul
      _ = 8 * d * M * L := by ring
  have hDlower :
      δ * M ^ 2 - 44 * δ * d * M -
          16 * δ * d ^ 2 * M -
          1024 * d * M * δ ^ 2 / n ≤
        4 * δ * (M - 4 * δ) ^ 2 -
          44 * δ * d * (M - 4 * δ) -
          4 * d * M * (4 * δ * d - 2 * (L + 2 * δ)) := by
    have hpos : 0 ≤ 16 * δ * d * M := by positivity
    have hid :
        4 * δ * (M - 4 * δ) ^ 2 -
            44 * δ * d * (M - 4 * δ) -
            4 * d * M * (4 * δ * d - 2 * (L + 2 * δ)) =
          4 * δ * (M - 4 * δ) ^ 2 -
            44 * δ * d * (M - 4 * δ) -
            16 * δ * d ^ 2 * M + 16 * δ * d * M + 8 * d * M * L := by
      ring
    rw [hid]
    linarith
  have hnd : 10240 * d ≤ n := by nlinarith [hscale]
  have hMlarge : 10240 * d ^ 2 ≤ M := by
    dsimp [M]
    have hmul := mul_le_mul_of_nonneg_right hnd hd0
    nlinarith
  have hfrac : 1024 * d * δ / n ≤ d / 10 := by
    apply (div_le_iff₀ hn).2
    have hmul := mul_le_mul_of_nonneg_left hδscale
      (by positivity : (0 : ℝ) ≤ d / 10)
    nlinarith
  have hbracket :
      0 < M - 44 * d - 16 * d ^ 2 - 1024 * d * δ / n := by
    nlinarith [hMlarge, hfrac, sq_nonneg d]
  have hpositive :
      0 < δ * M *
        (M - 44 * d - 16 * d ^ 2 - 1024 * d * δ / n) :=
    mul_pos (mul_pos hδ hMpos) hbracket
  have hid :
      δ * M * (M - 44 * d - 16 * d ^ 2 - 1024 * d * δ / n) =
        δ * M ^ 2 - 44 * δ * d * M -
          16 * δ * d ^ 2 * M -
          1024 * d * M * δ ^ 2 / n := by
    field_simp [ne_of_gt hn]
  rw [hid] at hpositive
  exact lt_of_lt_of_le hpositive hDlower

/-- Under the hypotheses of
`mckayWormaldSelectors_eventually_lowerFactorialMoment_ge_errorBound_of_simpleRegularGraph`, the
natural-number form of the forward lower bound is eventually positive. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_lowerFactorialMoment_pos_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
        let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
        let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
        let L : ℝ :=
          ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              q r * (1 - E r) * (r * (r - 1) : ℝ)
        0 < 4 * (i.2.1.1 : ℝ) *
              (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
            11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
              (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
            4 * (d n : ℝ) * (n * d n : ℝ) *
              (4 * (i.2.1.1 : ℝ) * (d n : ℝ) -
                2 * (L + 2 * (i.2.1.1 : ℝ))) := by
  have herror :=
    mckayWormaldSelectors_eventually_lowerFactorialMoment_ge_errorBound_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [herror, hbudget, hd, eventually_gt_atTop (0 : ℕ)] with
    n herror hbudget hdn hn
  intro i hi hpos hiell hit
  dsimp only
  let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let L : ℝ :=
    ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
        q r * (1 - E r) * (r * (r - 1) : ℝ)
  have hL : -(128 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ)) ≤ L := by
    have h := herror i hi hpos hiell hit
    simpa only [q, E, C, L] using h
  have hscaleNat : 10240 * (d n + 2) ≤ n := by
    omega
  have hδscaleNat : 10240 * i.2.1.1 ≤ n := by
    omega
  have hscale :
      10240 * ((d n : ℝ) + 2) ≤ (n : ℝ) := by
    exact_mod_cast hscaleNat
  have hδscale :
      10240 * (i.2.1.1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hδscaleNat
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hδR : (0 : ℝ) < i.2.1.1 := by exact_mod_cast hpos
  have hclean :=
    mckayWormald_lowerFactorialEndpoint_pos_of_scale
      (n := (n : ℝ)) (d := (d n : ℝ)) (δ := (i.2.1.1 : ℝ)) (L := L)
      hnR hdR hδR hscale hδscale hL
  have hsubNat : 4 * i.2.1.1 ≤ n * d n := by
    have h4n : 4 * i.2.1.1 ≤ n := by omega
    have hnd : n ≤ n * d n := by
      exact Nat.le_mul_of_pos_right n (by omega)
    exact h4n.trans hnd
  have hsub :
      ((n * d n - 4 * i.2.1.1 : ℕ) : ℝ) =
        (n : ℝ) * (d n : ℝ) - 4 * (i.2.1.1 : ℝ) := by
    rw [Nat.cast_sub hsubNat]
    norm_num [Nat.cast_mul]
  have hsubSq :
      (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) =
        ((n : ℝ) * (d n : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 := by
    rw [Nat.cast_pow, hsub]
  rw [hsubSq, hsub]
  (convert hclean using 1; ring)

/-- The normalized factorial moment `L` of the class `i`: the sum over cells `v` and degrees `r`
of the relative size of the fiber where `v` has double-link degree `0`, times `Q(r)`,
`1 - E(r)` and `r (r - 1)`. -/
def mckayWormaldDSwitching_cleanFactorialMoment
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
    ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
      mckayWormaldLemma35Q n d i.2.1.1 r *
      (1 - mckayWormaldLemma35SelectorError n d r) *
      (r * (r - 1) : ℝ)

/-- The lower bound for the forward `d`-switching count of the class `i`, with the factorial
moment `mckayWormaldDSwitching_cleanFactorialMoment` inserted. -/
def mckayWormaldDSwitching_cleanLowerFactorialEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  4 * (i.2.1.1 : ℝ) *
        (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
    11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
        (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
    4 * (d : ℝ) * (n * d : ℝ) *
      (4 * (i.2.1.1 : ℝ) * (d : ℝ) -
        2 * (mckayWormaldDSwitching_cleanFactorialMoment i +
          2 * (i.2.1.1 : ℝ)))

/-- The signed upper bound for the reverse `d`-switching count (the `Y₄` bound), before
division by the forward lower bound. -/
def mckayWormaldDSwitching_cleanUpperY4Endpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) *
        (n * d * (d - 1))
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  (M₀ : ℝ) -
    (4 * (T : ℝ) - 4 * (B : ℝ) -
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
        ((d : ℝ) - 2) * ((d : ℝ) - 3) -
      4 * (R : ℝ) ^ 2)

/-- The correction term of `mckayWormaldDSwitching_cleanUpperY4Endpoint` over its leading term
`(n d (d - 1))²`, with the loop coordinate set to zero. -/
def mckayWormaldDSwitching_cleanUpperY4FixedDeltaCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  -4 * (4 * (((i.2.1.1 - 1 : ℕ) : ℝ)) * ((d : ℝ) - 2) *
      (((n * d : ℕ) : ℝ) * ((d : ℝ) - 1))) +
    4 * ((((n * d : ℕ) : ℝ) * ((d : ℝ) - 1)) *
      ((d : ℝ) * ((d : ℝ) - 1) + 8 * (d : ℝ) ^ 2 +
        8 * (((i.2.1.1 - 1 : ℕ) : ℝ)))) +
    1536 * (((i.2.1.1 - 1 : ℕ) : ℝ)) ^ 2 *
      ((d : ℝ) - 2) * ((d : ℝ) - 3) +
    4 * (4 * (((i.2.1.1 - 1 : ℕ) : ℝ)) * ((d : ℝ) - 2)) ^ 2

/-- The correction term of `mckayWormaldDSwitching_cleanLowerFactorialEndpoint` over its leading
term `4 δ (n d)²`. -/
def mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  4 * (i.2.1.1 : ℝ) *
      ((((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 -
        (((n * d : ℕ) : ℝ)) ^ 2) -
    44 * (i.2.1.1 : ℝ) * (d : ℝ) *
      (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) -
    4 * (d : ℝ) * ((n * d : ℕ) : ℝ) *
      (4 * (i.2.1.1 : ℝ) * (d : ℝ) -
        2 * (mckayWormaldDSwitching_cleanFactorialMoment i +
          2 * (i.2.1.1 : ℝ)))

/-- The `Y₄` bound is `(n d (d - 1))²` plus
`mckayWormaldDSwitching_cleanUpperY4FixedDeltaCorrection`. -/
theorem mckayWormaldDSwitching_cleanUpperY4Endpoint_eq_base_add_fixedDeltaCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hd : 4 ≤ d) (hdelta : 0 < i.2.1.1) (hloop : i.1.1 = 0) :
    mckayWormaldDSwitching_cleanUpperY4Endpoint i =
      (((n * d : ℕ) : ℝ) * ((d : ℝ) - 1)) ^ 2 +
        mckayWormaldDSwitching_cleanUpperY4FixedDeltaCorrection i := by
  have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hδm1 : ((i.2.1.1 - 1 : ℕ) : ℝ) = (i.2.1.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hndm1 :
      ((n * d * (d - 1) : ℕ) : ℝ) =
        ((n * d : ℕ) : ℝ) * ((d : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, hdm1]
  simp [mckayWormaldDSwitching_cleanUpperY4Endpoint,
    mckayWormaldDSwitching_cleanUpperY4FixedDeltaCorrection,
    hloop, hd2, hdm1, hδm1, hndm1, Nat.cast_mul]
  ring

/-- The forward lower bound is `4 δ (n d)²` plus
`mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection`. -/
theorem mckayWormaldDSwitching_cleanLowerFactorialEndpoint_eq_base_add_fixedDeltaCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hres : 4 * i.2.1.1 ≤ n * d) :
    mckayWormaldDSwitching_cleanLowerFactorialEndpoint i =
      4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2 +
        mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection i := by
  have hsub :
      ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) =
        ((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ) := by
    rw [Nat.cast_sub hres]
    push_cast
    rfl
  have hsq :
      (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) =
        (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 := by
    rw [Nat.cast_pow, hsub]
  simp [mckayWormaldDSwitching_cleanLowerFactorialEndpoint,
    mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection,
    hsq, hsub, Nat.cast_mul]
  ring

set_option maxHeartbeats 2400000 in
/-- The quotient of the `Y₄` bound by the forward lower bound, times `4δ / (d - 1)²`, equals
`(1 + U/(n d (d - 1))²) / (1 + L'/(4 δ (n d)²))`, where `U`, `L'` are the two signed
correction terms. -/
theorem mckayWormaldDSwitching_cleanEndpoint_ratio_normalized_fixedDelta
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hd : 4 ≤ d) (hdelta : 0 < i.2.1.1) (hloop : i.1.1 = 0)
    (hres : 4 * i.2.1.1 ≤ n * d)
    (hD : 0 < mckayWormaldDSwitching_cleanLowerFactorialEndpoint i) :
    (mckayWormaldDSwitching_cleanUpperY4Endpoint i /
        mckayWormaldDSwitching_cleanLowerFactorialEndpoint i) *
        (4 * (i.2.1.1 : ℝ)) / ((d : ℝ) - 1) ^ 2 =
      (1 + mckayWormaldDSwitching_cleanUpperY4FixedDeltaCorrection i /
          ((((n * d : ℕ) : ℝ) * ((d : ℝ) - 1)) ^ 2)) /
        (1 + mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection i /
          (4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2)) := by
  have hupper :=
    mckayWormaldDSwitching_cleanUpperY4Endpoint_eq_base_add_fixedDeltaCorrection
      i hd hdelta hloop
  have hlower :=
    mckayWormaldDSwitching_cleanLowerFactorialEndpoint_eq_base_add_fixedDeltaCorrection
      i hres
  have hd1n : 1 < d := by omega
  have hd1c : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd1n
  have hdeltaR : (0 : ℝ) < (i.2.1.1 : ℝ) := by exact_mod_cast hdelta
  have hresR : (4 : ℝ) * (i.2.1.1 : ℝ) ≤ ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hres
  have hNR : (0 : ℝ) < ((n * d : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hresR
  have hd1R : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hd1c
  have hbaseU :
      (((n * d : ℕ) : ℝ) * ((d : ℝ) - 1)) ^ 2 ≠ 0 := by
    positivity
  have hbaseD :
      0 < 4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2 := by
    positivity
  have hden :
      4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2 +
          mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection i ≠ 0 := by
    rw [← hlower]
    exact ne_of_gt hD
  have hnormden :
      1 + mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection i /
          (4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2) ≠ 0 := by
    have hrewrite :
        1 + mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection i /
            (4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2) =
          (4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2 +
            mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection i) /
            (4 * (i.2.1.1 : ℝ) * (((n * d : ℕ) : ℝ)) ^ 2) := by
      field_simp [ne_of_gt hbaseD]
    rw [hrewrite]
    exact ne_of_gt (div_pos (by rw [← hlower]; exact hD) hbaseD)
  rw [hupper, hlower]
  field_simp [hden, hnormden, hbaseU, ne_of_gt hbaseD, ne_of_gt hd1R,
    ne_of_gt hdeltaR, ne_of_gt hNR]

/-- Under the hypotheses of
`mckayWormaldSelectors_eventually_lowerFactorialMoment_ge_errorBound_of_simpleRegularGraph`,
eventually every class `(0, δ, 0)` with `0 < δ ≤ N₂` satisfies
`|class(0, δ, 0)| / |class(0, δ - 1, 0)| ≤ Y₄ bound / forward lower bound`. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_lowerFactorialEndpoint_sharpY4_signed
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i))
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (C : ℝ)) ≤
          mckayWormaldDSwitching_cleanUpperY4Endpoint i /
            mckayWormaldDSwitching_cleanLowerFactorialEndpoint i := by
  have hcross :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_mul_lowerFactorialEndpoint_le_sharpY4_signed
      d hd hpar hdegree
  have hpositive :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_lowerFactorialMoment_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hcross, hpositive] with n hcross hpositive
  intro i hi hpos hiell hit
  dsimp only
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
  have hcross' := hcross i hi hpos hiell hit
  dsimp only at hcross'
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) *
        mckayWormaldDSwitching_cleanLowerFactorialEndpoint i ≤
      mckayWormaldDSwitching_cleanUpperY4Endpoint i at hcross'
  have hD := hpositive i hi hpos hiell hit
  dsimp only at hD
  change 0 < mckayWormaldDSwitching_cleanLowerFactorialEndpoint i at hD
  apply (le_div_iff₀ hD).2
  exact hcross'
end
end
end Games.FeigeKilian
