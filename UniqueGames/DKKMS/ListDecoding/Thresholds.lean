import UniqueGames.DKKMS.ListDecoding.PrivateEvents
import UniqueGames.DKKMS.AgreementTest.QListThreshold

/-!
# The threshold recursion `τ_j = 10⁻⁹·τ_{j+1}¹²`

The list-decoding lemma of DKKMS (Section 3.4) needs the produced pair `(f, W)` to *occur*, i.e. its agreement
`δ³/300` must beat the threshold at `W`'s codimension.  With the constants used here,
`δ = τ_i⁴/(8·2^{4s})`, so `δ³/300 = τ_i¹²/(153600·2^{12s})`, and what has to be shown is

    τ_{i-s}  ≤  τ_i¹² / (153600·2^{12s}) .

At `s = 1` this is exactly the recursion, and it holds by the numeric margin
`153600·2¹² = 629145600 ≤ 10⁹`.  It is *not* enough to iterate the weak consequence
`τ_{i-s} ≤ 10⁻⁹·τ_i¹²`: that would need `153600·2^{12s} ≤ 10⁹`, which already fails at `s = 2`.
The extra room comes from the recursion compounding (after `s` steps the constant is
`10^{-9(12^s-1)/11}`, doubly exponentially small), and the induction below carries it by keeping
the full bound `τ_i¹²/(153600·2^{12s})` as the inductive hypothesis rather than a fixed constant.

The step is then easy: with `A = 153600·2^{12s} ≥ 1`, it reduces to `4096·A ≤ 10⁹·A¹²`, which
follows from `A ≤ A¹²` and `4096 ≤ 10⁹`.

The thresholds are assumed to lie in `(0,1]`, which is how the encapsulation lemma of
Section 3.5 (`qList_nonempty_and_small`) sets them (`τ_r = C` with `C < 1`, and the recursion only
decreases).  The file also proves the lower bound `τ_0 ≥ (10⁻⁹·τ_r)^{12^r}` and the decay
`τ_{i-s} ≤ τ_i / 4^s` used in the test-side lemma.
-/

noncomputable section

namespace UniqueGames.DKKMS

/-- `10^{-9}` as a real, in the form the recursion's right-hand side uses. -/
theorem zpow_neg_nine : (10 : ℝ) ^ (-9 : ℤ) = 1 / 10 ^ 9 := by
  rw [zpow_neg, one_div]
  norm_num

/-- The numeric margin at the first step: `153600·2¹² ≤ 10⁹`. -/
theorem margin_base : (153600 : ℝ) * 2 ^ (12 * 1) ≤ 10 ^ 9 := by norm_num

/-- The inductive step's arithmetic: `4096·A ≤ 10⁹·A¹²` for `A ≥ 1`. -/
theorem margin_step {A : ℝ} (hA : 1 ≤ A) : 4096 * A ≤ 10 ^ 9 * A ^ 12 := by
  have hApow : A ≤ A ^ 12 := le_self_pow₀ hA (by norm_num)
  nlinarith [hApow, hA]

/-- **The threshold at codimension `i - s` is beaten by `τ_i¹²/(153600·2^{12s})`.**

By induction on `s`, keeping the full bound rather than a constant: the recursion applied to the
inductive hypothesis produces `τ_i¹⁴⁴/A¹²`, and `A¹²` is what covers the extra `2¹²` of the next
step. -/
theorem tau_decay {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1) :
    ∀ s : ℕ, 1 ≤ s → ∀ i : ℕ, s ≤ i → i ≤ r →
      τv (i - s) ≤ τv i ^ 12 / (153600 * 2 ^ (12 * s)) := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ n ih =>
      intro _ i hsi hir
      have hτi0 : 0 < τv i := hpos i hir
      have hτi1 : τv i ≤ 1 := hle1 i hir
      rcases Nat.eq_zero_or_pos n with hn | hn
      · -- `s = 1`: the recursion itself, with the numeric margin
        subst hn
        have hidx : i - 1 + 1 = i := by omega
        have hstep := hrec (i - 1) (by omega)
        rw [hidx] at hstep
        rw [hstep, zpow_neg_nine]
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith [pow_nonneg (le_of_lt hτi0) 12, margin_base]
      · -- `s → s + 1`
        have hih := ih hn i (by omega) hir
        have hidx : i - (n + 1) + 1 = i - n := by omega
        have hstep := hrec (i - (n + 1)) (by omega)
        rw [hidx] at hstep
        set A : ℝ := 153600 * 2 ^ (12 * n) with hA
        have hA1 : (1 : ℝ) ≤ A := by
          have h2 : (1 : ℝ) ≤ 2 ^ (12 * n) := one_le_pow₀ (by norm_num)
          rw [hA]
          nlinarith [h2]
        have hτ0 : 0 < τv (i - n) := hpos _ (by omega)
        -- the inductive bound, raised to the twelfth power
        have h12 : τv (i - n) ^ 12 ≤ (τv i ^ 12 / A) ^ 12 :=
          pow_le_pow_left₀ (le_of_lt hτ0) hih 12
        have hshrink : τv i ^ 144 ≤ τv i ^ 12 :=
          pow_le_pow_of_le_one (le_of_lt hτi0) hτi1 (by norm_num)
        have hexp : (τv i ^ 12 / A) ^ 12 = τv i ^ 144 / A ^ 12 := by
          rw [div_pow, ← pow_mul]
        rw [hexp] at h12
        rw [hstep, zpow_neg_nine]
        have hApos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA1
        have hA12 : (0 : ℝ) < A ^ 12 := by positivity
        -- put the two sides over a common denominator
        have h12' : τv (i - n) ^ 12 * A ^ 12 ≤ τv i ^ 144 := (le_div_iff₀ hA12).1 h12
        have hnum : 1 / 10 ^ 9 * τv (i - n) ^ 12 ≤ τv i ^ 12 / (10 ^ 9 * A ^ 12) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [h12'.trans hshrink]
        refine le_trans hnum ?_
        have hden : (153600 : ℝ) * 2 ^ (12 * (n + 1)) = 4096 * A := by
          rw [hA]
          have : (12 : ℕ) * (n + 1) = 12 * n + 12 := by ring
          rw [this, pow_add]
          ring
        rw [hden]
        refine div_le_div_of_nonneg_left (pow_nonneg (le_of_lt hτi0) 12) (by positivity) ?_
        exact margin_step hA1

/-! ## Positivity and boundedness at every index

`tau_decay`, `tau_zero_le` and `tau_zero_ge` all assume the thresholds lie in `(0,1]`.  That is
not an extra assumption beyond `τ_r`: `UniqueGames.DKKMS.AgreementTest.QListThreshold` solves the
recursion as `tauSeq`, and `tau_pos` there gives positivity from `0 < τ_r`.  The `≤ 1` half is
the same argument against `tauSeq_le_one`, and is added here.

`τ_r ≤ 1` is needed at the top, and is *not* implied by `0 < τ_r`: at `τ_r = 10` the
recursion gives `τ_{r-1} = 1000`.  The encapsulation lemma supplies it (`τ_r = C` with `C < 1`).
-/

/-- **`τ_i ≤ 1` for every `i ≤ r`**, the companion of `tau_pos` from
`UniqueGames.DKKMS.AgreementTest.QListThreshold`. -/
theorem tau_le_one_of_le {τ : ℕ → ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : τ r = c) (hrec : ∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12)
    {i : ℕ} (hi : i ≤ r) : τ i ≤ 1 := by
  rw [tau_eq_tauSeq' hr hrec hi]
  exact tauSeq_le_one hc hc1 _

/-! ## `τ_0` is the smallest threshold, and how small it is

The fibre bound of `card_mList_le` is `O(1/τ_j)` at the codimension `j` in question, so a
*uniform* fibre bound needs a lower bound on `τ_j` for every `j ≤ r`.  Since the recursion only
decreases the thresholds, `τ_0` is the smallest, and iterating gives

    τ_0  ≥  (10⁻⁹·τ_r)^{12^r} ,

which is where the statement's exponent `e r = 12^r` comes from.  The `10^{-9·12^r}` is a
constant depending only on `r`, absorbed by choosing `ℓ₀` large.
-/

/-- Each step of the recursion decreases the threshold: `τ_j ≤ τ_{j+1}`. -/
theorem tau_step_le {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1)
    {j : ℕ} (hj : j < r) : τv j ≤ τv (j + 1) := by
  have h0 : 0 < τv (j + 1) := hpos _ (by omega)
  have h1 : τv (j + 1) ≤ 1 := hle1 _ (by omega)
  have hpow : τv (j + 1) ^ 12 ≤ τv (j + 1) := by
    calc τv (j + 1) ^ 12 ≤ τv (j + 1) ^ 1 :=
          pow_le_pow_of_le_one (le_of_lt h0) h1 (by norm_num)
      _ = τv (j + 1) := pow_one _
  rw [hrec j hj, zpow_neg_nine]
  have hK : (1 : ℝ) / 10 ^ 9 ≤ 1 := by norm_num
  nlinarith [pow_nonneg (le_of_lt h0) 12]

/-- **`τ_0` is the smallest threshold.** -/
theorem tau_zero_le {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1) :
    ∀ j, j ≤ r → τv 0 ≤ τv j := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ k ih =>
      intro hk
      exact le_trans (ih (by omega)) (tau_step_le hrec hpos hle1 (by omega))

/-! ## The exponent `12^r` -/

/-- The geometric sum `(12^k - 1)/11`, as the recursion `E_{k+1} = 12·E_k + 1` produces it. -/
def geoSum : ℕ → ℕ
  | 0 => 0
  | k + 1 => 12 * geoSum k + 1

theorem geoSum_succ_le (k : ℕ) : geoSum k + 1 ≤ 12 ^ k := by
  induction k with
  | zero => simp [geoSum]
  | succ n ih =>
      have h : (12 : ℕ) ^ (n + 1) = 12 * 12 ^ n := by ring
      simp only [geoSum, h]
      omega

theorem geoSum_le (k : ℕ) : geoSum k ≤ 12 ^ k := by
  have := geoSum_succ_le k
  omega

/-- **The iterated recursion, exactly.**  `τ_{r-k} = 10^{-9·E_k}·τ_r^{12^k}` as a lower bound. -/
theorem tau_lower {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) :
    ∀ k, k ≤ r → (1 / 10 ^ 9 : ℝ) ^ geoSum k * τv r ^ (12 ^ k) ≤ τv (r - k) := by
  intro k
  induction k with
  | zero => intro _; simp [geoSum]
  | succ n ih =>
      intro hk
      have hihn := ih (by omega)
      have hidx : r - (n + 1) + 1 = r - n := by omega
      have hstep := hrec (r - (n + 1)) (by omega)
      rw [hidx, zpow_neg_nine] at hstep
      have hτn : 0 < τv (r - n) := hpos _ (by omega)
      have hbase : (0 : ℝ) < 1 / 10 ^ 9 := by norm_num
      have hnn : (0 : ℝ) ≤ (1 / 10 ^ 9 : ℝ) ^ geoSum n * τv r ^ (12 ^ n) := by
        have := hpos r le_rfl
        positivity
      have h12 : ((1 / 10 ^ 9 : ℝ) ^ geoSum n * τv r ^ (12 ^ n)) ^ 12 ≤ τv (r - n) ^ 12 :=
        pow_le_pow_left₀ hnn hihn 12
      have hexp : ((1 / 10 ^ 9 : ℝ) ^ geoSum n * τv r ^ (12 ^ n)) ^ 12
          = (1 / 10 ^ 9 : ℝ) ^ (12 * geoSum n) * τv r ^ (12 ^ (n + 1)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (geoSum n) 12, ← pow_succ]
      rw [hexp] at h12
      rw [hstep]
      have hgeo : geoSum (n + 1) = 12 * geoSum n + 1 := rfl
      rw [hgeo, pow_succ, mul_comm ((1 / 10 ^ 9 : ℝ) ^ (12 * geoSum n)) (1 / 10 ^ 9 : ℝ)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h12 (le_of_lt hbase)

/-- **`τ_0 ≥ (10⁻⁹·τ_r)^{12^r}`**, the form the fibre bound needs.  This is where the statement's
`e r = 12^r` comes from. -/
theorem tau_zero_ge {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) :
    ((1 / 10 ^ 9 : ℝ) * τv r) ^ (12 ^ r) ≤ τv 0 := by
  have hmain := tau_lower hrec hpos r le_rfl
  rw [Nat.sub_self] at hmain
  refine le_trans ?_ hmain
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt (hpos r le_rfl)) _)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (geoSum_le r)

/-! ## The occurrence threshold matches exactly

The global-linearity step (`exists_global_of_sunflower`) produces agreement `δ³/300` with
`δ = τ_i⁴/(8·2^{4s})`, and `tau_decay` bounds `τ_{i-s}` by `τ_i¹²/(153600·2^{12s})`.  These are
the *same* number, since `(8³)·300 = 153600`, so the produced pair occurs with no slack to spare.
-/

theorem globlin_bound_eq (s : ℕ) (τ : ℝ) :
    (τ ^ 4 / (8 * 2 ^ (4 * s))) ^ 3 / 300 = τ ^ 12 / (153600 * 2 ^ (12 * s)) := by
  have hpow : ((2 : ℝ) ^ (4 * s)) ^ 3 = 2 ^ (12 * s) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [div_pow, div_div, mul_pow, hpow, ← pow_mul]
  norm_num
  ring

/-! ## The occurrence threshold at the sharp constants

With `δ = τ_i⁴/64` (`keyOne_bound_eq_sharp`), the global-linearity step produces
`δ³/300 = τ_i¹²/78643200`.  `tau_decay` gives `τ_{i-s} ≤ τ_i¹²/(153600·2^{12s})`, and
`153600·2¹² = 6.29·10⁸` already exceeds `7.86·10⁷` by a factor `8`, so the occurrence step closes
at every `s ≥ 1`, with room.
-/

theorem globlin_bound_eq_sharp (τ : ℝ) : (τ ^ 4 / 64) ^ 3 / 300 = τ ^ 12 / 78643200 := by
  rw [div_pow, ← pow_mul]
  norm_num
  rw [div_div]
  norm_num

/-- **The occurrence threshold, at the sharp constants.**  For `1 ≤ s ≤ i ≤ r`,
`τ_{i-s} ≤ τ_i¹²/78643200`. -/
theorem tau_decay_sharp {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1) :
    ∀ s, 1 ≤ s → ∀ i, s ≤ i → i ≤ r → τv (i - s) ≤ τv i ^ 12 / 78643200 := by
  intro s hs i hsi hir
  refine le_trans (tau_decay hrec hpos hle1 s hs i hsi hir) ?_
  have hpow : (4096 : ℝ) ≤ 2 ^ (12 * s) := by
    calc (4096 : ℝ) = 2 ^ (12 * 1) := by norm_num
      _ ≤ 2 ^ (12 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (78643200 : ℝ) ≤ 153600 * 2 ^ (12 * s) := by linarith
  have hnum : (0 : ℝ) ≤ τv i ^ 12 := by positivity
  refine div_le_div_of_nonneg_left hnum (by norm_num) hden

/-! ## The occurrence step at `δ = τ_i⁴/65`

`exists_petal_data_of_large_list_sharp` outputs `δ = 99τ_i⁴/6400`.  Rounding that down to
`τ_i⁴/65` (valid since `99·65 = 6435 > 6400`) keeps the arithmetic readable without costing
anything: the occurrence step then needs `82387500 ≤ 153600·2^{12s}`, which at `s = 1` is
`8.24·10⁷ ≤ 6.29·10⁸`, a factor `7.6` of margin.
-/

theorem delta_ge_of_sharp {τ : ℝ} (hτ : 0 ≤ τ) : τ ^ 4 / 65 ≤ 99 * τ ^ 4 / 6400 := by
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [pow_nonneg hτ 4]

/-- If `δ ≥ τ⁴/65`, then `δ³/300 ≥ τ¹²/82387500`. -/
theorem globlin_bound_ge {τ δ : ℝ} (_hτ : 0 ≤ τ) (h : τ ^ 4 / 65 ≤ δ) :
    τ ^ 12 / 82387500 ≤ δ ^ 3 / 300 := by
  have h1 : (τ ^ 4 / 65) ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have h2 : (τ ^ 4 / 65) ^ 3 = τ ^ 12 / 274625 := by
    rw [div_pow, ← pow_mul]
    norm_num
  rw [h2] at h1
  have h3 : τ ^ 12 / 82387500 = τ ^ 12 / 274625 / 300 := by
    rw [div_div]
    norm_num
  rw [h3]
  exact div_le_div_of_nonneg_right h1 (by norm_num)

/-- **The occurrence step at `δ = τ_i⁴/65`.**  For `1 ≤ s ≤ i ≤ r`,
`τ_{i-s} ≤ τ_i¹²/82387500`, which is the lower bound `globlin_bound_ge` gives for `δ³/300`. -/
theorem tau_decay_65 {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1) :
    ∀ s, 1 ≤ s → ∀ i, s ≤ i → i ≤ r → τv (i - s) ≤ τv i ^ 12 / 82387500 := by
  intro s hs i hsi hir
  refine le_trans (tau_decay hrec hpos hle1 s hs i hsi hir) ?_
  have hpow : (4096 : ℝ) ≤ 2 ^ (12 * s) := by
    calc (4096 : ℝ) = 2 ^ (12 * 1) := by norm_num
      _ ≤ 2 ^ (12 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (82387500 : ℝ) ≤ 153600 * 2 ^ (12 * s) := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden

/-! ## The per-step halving, iterated

The second half of the test-side lemma loses a factor `2^s` when the window grows by `s`
dimensions: the class's share grows by `2^{s(ℓ-q)}` but the window's share is bounded only by
`2^{s(ℓ-q+1)}`.

The threshold recursion absorbs exactly that.  `tauSeq_succ_lt_half` is the paper's
`τ_i / 2 > τ_{i-1}`, one step at a time; iterating it `s` times gives `τ_{i-s} ≤ τ_i / 2^s`.  This
is the one place the recursion is needed rather than merely convenient, and it is where `τ_r ≤ 1`
is used: `tauSeq_succ_lt_half` needs `tauSeq c k ≤ 1`, which `tauSeq_le_one` supplies only
under that hypothesis.
-/

theorem tauSeq_add_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    ∀ s : ℕ, tauSeq c (k + s) ≤ tauSeq c k / 2 ^ s := by
  intro s
  induction s with
  | zero => simp
  | succ n ih =>
      have h1 : tauSeq c (k + n + 1) < tauSeq c (k + n) / 2 :=
        tauSeq_succ_lt_half hc (tauSeq_le_one hc hc1 (k + n))
      have hpow : (0 : ℝ) < 2 ^ n := by positivity
      calc tauSeq c (k + (n + 1)) = tauSeq c (k + n + 1) := by rw [← add_assoc]
        _ ≤ tauSeq c (k + n) / 2 := le_of_lt h1
        _ ≤ (tauSeq c k / 2 ^ n) / 2 := by linarith
        _ = tauSeq c k / 2 ^ (n + 1) := by rw [div_div, ← pow_succ]

/-- **`τ_{i-s} ≤ τ_i / 2^s`.** -/
theorem tau_le_div_pow {τ : ℕ → ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : τ r = c) (hrec : ∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12)
    {i s : ℕ} (hs : s ≤ i) (hi : i ≤ r) :
    τ (i - s) ≤ τ i / 2 ^ s := by
  rw [tau_eq_tauSeq' hr hrec (le_trans (Nat.sub_le _ _) hi), tau_eq_tauSeq' hr hrec hi]
  have hidx : r - (i - s) = (r - i) + s := by omega
  rw [hidx]
  exact tauSeq_add_le hc hc1 (r - i) s

/-! ## Slack

`τ_{i-s} ≤ τ_i / 2^s` is **not enough** for the second half of the test-side lemma.  The
discarded classes cost `2^{r+1-ℓ}`, so what is needed is `τ_{i-s} ≤ (τ_i - 2^{r+1-ℓ}) / 2^s`, and
the bound above leaves no room at all.

The recursion has far more slack than `tauSeq_succ_lt_half` exposes: each step multiplies by
`10^{-9}` (after the twelfth power, which only helps), not by `1/2`.  Taking `1/4` per step gives
`τ_{i-s} ≤ τ_i / 4^s ≤ (τ_i / 2^s) / 2^s`, so for `s ≥ 1` there is a spare factor `2`, and the
discarded classes need only be kept below `τ_i / 2`.
-/

theorem tauSeq_succ_le_quarter {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : tauSeq c k ≤ 1) :
    tauSeq c (k + 1) ≤ tauSeq c k / 4 := by
  have hpos := tauSeq_pos hc k
  have hpow : tauSeq c k ^ 12 ≤ tauSeq c k := by
    calc tauSeq c k ^ 12 ≤ tauSeq c k ^ 1 := pow_le_pow_of_le_one hpos.le hk (by norm_num)
      _ = tauSeq c k := pow_one _
  have hcoef : (10 : ℝ) ^ (-9 : ℤ) = 1 / 10 ^ 9 := zpow_neg_nine
  rw [tauSeq_succ, hcoef]
  have hstep : 1 / (10 : ℝ) ^ 9 * tauSeq c k ^ 12 ≤ 1 / 10 ^ 9 * tauSeq c k :=
    mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hfinal : 1 / (10 : ℝ) ^ 9 * tauSeq c k ≤ tauSeq c k / 4 := by nlinarith [hpos]
  linarith

theorem tauSeq_add_le_quarter {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    ∀ s : ℕ, tauSeq c (k + s) ≤ tauSeq c k / 4 ^ s := by
  intro s
  induction s with
  | zero => simp
  | succ n ih =>
      have h1 : tauSeq c (k + n + 1) ≤ tauSeq c (k + n) / 4 :=
        tauSeq_succ_le_quarter hc (tauSeq_le_one hc hc1 (k + n))
      have hpow : (0 : ℝ) < 4 ^ n := by positivity
      calc tauSeq c (k + (n + 1)) = tauSeq c (k + n + 1) := by rw [← add_assoc]
        _ ≤ tauSeq c (k + n) / 4 := h1
        _ ≤ (tauSeq c k / 4 ^ n) / 4 := by linarith
        _ = tauSeq c k / 4 ^ (n + 1) := by rw [div_div, ← pow_succ]

/-- **`τ_{i-s} ≤ τ_i / 4^s`.**  The form the second half of the test-side lemma uses: the extra
`2^s` is the slack the discarded classes are charged against. -/
theorem tau_le_div_four_pow {τ : ℕ → ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : τ r = c) (hrec : ∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12)
    {i s : ℕ} (hs : s ≤ i) (hi : i ≤ r) :
    τ (i - s) ≤ τ i / 4 ^ s := by
  rw [tau_eq_tauSeq' hr hrec (le_trans (Nat.sub_le _ _) hi), tau_eq_tauSeq' hr hrec hi]
  have hidx : r - (i - s) = (r - i) + s := by omega
  rw [hidx]
  exact tauSeq_add_le_quarter hc hc1 (r - i) s

/-- **The usable form.**  If `δ ≤ τ_i - τ_i / 2^s`, then `τ_{i-s} ≤ (τ_i - δ) / 2^s`.  Since
`4^s = 2^s · 2^s`, half the budget covers the window-ratio loss and half is left over for the
discarded classes. -/
theorem tau_le_div_pow_of_le {τ : ℕ → ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : τ r = c) (hrec : ∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12)
    {i s : ℕ} (hs : s ≤ i) (hi : i ≤ r) {δ : ℝ} (hδτ : δ ≤ τ i - τ i / 2 ^ s) :
    τ (i - s) ≤ (τ i - δ) / 2 ^ s := by
  have h4 := tau_le_div_four_pow hc hc1 hr hrec hs hi
  have hsplit : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by
    rw [← mul_pow]; norm_num
  have hpow : (0 : ℝ) < 2 ^ s := by positivity
  rw [hsplit] at h4
  rw [le_div_iff₀ hpow]
  have hone : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hstep : τ (i - s) * 2 ^ s ≤ τ i / 2 ^ s := by
    rw [← le_div_iff₀ hpow] at *
    calc τ (i - s) ≤ τ i / (2 ^ s * 2 ^ s) := h4
      _ = τ i / 2 ^ s / 2 ^ s := by rw [div_div]
  linarith

end UniqueGames.DKKMS
