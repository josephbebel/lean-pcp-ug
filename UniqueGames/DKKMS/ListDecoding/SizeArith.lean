import UniqueGames.DKKMS.ListDecoding.Thresholds

/-!
# The numerical estimates of the DKKMS list size bound

`card_mList_le`, the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*,
says the list is at most `(r+1)·2^{8r²ℓ}/τ_r^{12^r}`.  The proof assumes it is larger and applies
the sunflower lemma, which needs

    (r+1)·(b·(M·2^r)^r)  <  |list| .

So the two thresholds have to be compared.  With `b ≤ 2/τ_0` (`fibre_le_of_tau_ge`),
`τ_0 ≥ (10⁻⁹τ_r)^{12^r}` (`tau_zero_ge`) and `M ≤ 2^{2rℓ} + 2`
(`exists_agrTOn_of_large_list`), the sunflower's threshold is at most

    (r+1) · 2·(10⁹)^{12^r} · 2^{2r²ℓ + r² + 2r} / τ_r^{12^r} ,

and the comparison reduces to the exponent inequality

    1 + 2r²ℓ + r² + 2r + 30·12^r  ≤  8r²ℓ ,

which holds as soon as `ℓ ≥ 1 + r² + 2r + 30·12^r`.  That is an `r`-dependent threshold, which
is what the `∃ ℓ₀` of `card_mList_le` (quantified after `∀ r`) allows (`size_threshold_le`).

The file also proves the other scalar estimates of the proof, none of which mentions the
Grassmannian: the largeness threshold for `r = 0` (`exists_ell0_zero_case`), the numeric
hypothesis of the claim `∃ i, f|_{W_i} = g_i` (`moreover_numeric_sharp`), the choice of the list
threshold `β` (`betaVal`, `exists_beta_vec`), and the largeness conditions for `r ≥ 1`
(`exists_ell0_largeness`, `smallW_of_large`).
-/

noncomputable section

namespace UniqueGames.DKKMS

/-! ## The exponent comparison -/

/-- The exponent inequality, with the products replaced by variables. -/
theorem size_exponent_linear {P A B r : ℕ} (h1 : 1 + A + 2 * r + 30 * B ≤ P) :
    1 + 2 * P + A + 2 * r + 30 * B ≤ 8 * P := by omega

/-- **`1 + 2r²ℓ + r² + 2r + 30·12^r ≤ 8r²ℓ`** once `ℓ` passes the `r`-dependent threshold. -/
theorem size_exponent {r ell : ℕ} (hr : 1 ≤ r)
    (hell : 1 + r ^ 2 + 2 * r + 30 * 12 ^ r ≤ ell) :
    1 + 2 * (r ^ 2 * ell) + r ^ 2 + 2 * r + 30 * 12 ^ r ≤ 8 * (r ^ 2 * ell) := by
  refine size_exponent_linear ?_
  have hA : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hle : ell ≤ r ^ 2 * ell := Nat.le_mul_of_pos_left ell (by omega)
  omega

/-! ## Three small bounds -/

/-- `2^k + 2 ≤ 2^{k+2}`. -/
theorem pow_add_two_le (k : ℕ) : (2 : ℝ) ^ k + 2 ≤ 2 ^ (k + 2) := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by
    rw [pow_add]
    ring
  rw [h2]
  linarith

/-- `(10⁹)^k ≤ 2^{30k}`, since `10⁹ < 2³⁰`. -/
theorem pow_ten_nine_le (k : ℕ) : ((10 : ℝ) ^ 9) ^ k ≤ 2 ^ (30 * k) := by
  have hbase : ((10 : ℝ) ^ 9) ≤ 2 ^ 30 := by norm_num
  calc ((10 : ℝ) ^ 9) ^ k ≤ ((2 : ℝ) ^ 30) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
    _ = 2 ^ (30 * k) := by rw [← pow_mul]

/-- **The fibre bound in terms of `τ_r`.**  Composing `fibre_le_of_tau_ge`'s `2/τ_0` with
`tau_zero_ge`. -/
theorem two_div_tau_zero_le {τr τ0 : ℝ} {k : ℕ} (hτr : 0 < τr) (hτ0 : 0 < τ0)
    (hge : (1 / 10 ^ 9 * τr) ^ k ≤ τ0) :
    2 / τ0 ≤ 2 * ((10 : ℝ) ^ 9) ^ k / τr ^ k := by
  have hpow : (1 / (10 : ℝ) ^ 9 * τr) ^ k = τr ^ k / ((10 : ℝ) ^ 9) ^ k := by
    rw [mul_pow, div_pow, one_pow]
    ring
  rw [hpow] at hge
  have hnum : (0 : ℝ) < τr ^ k := by positivity
  have hden : (0 : ℝ) < ((10 : ℝ) ^ 9) ^ k := by positivity
  rw [div_le_iff₀ hden] at hge
  rw [div_le_div_iff₀ hτ0 hnum]
  nlinarith [hge, hτ0, hden, hnum]

/-! ## The comparison itself -/

/-- **The sunflower's size threshold is below the bound of `card_mList_le`.**  For `r ≥ 1`,
`ℓ ≥ 1 + r² + 2r + 30·12^r`, a fibre bound `b ≤ 2/τ_0` with `τ_0 ≥ (10⁻⁹τ_r)^{12^r}`, and a petal
count `M ≤ 2^{2rℓ} + 2`, the quantity `(r+1)·(b·(M·2^r)^r)` is at most
`(r+1)·2^{8r²ℓ}/τ_r^{12^r}`. -/
theorem size_threshold_le {r ell b M : ℕ} {τr τ0 : ℝ}
    (hr : 1 ≤ r) (hτr : 0 < τr) (hτ0 : 0 < τ0)
    (hτ0ge : (1 / 10 ^ 9 * τr) ^ (12 ^ r) ≤ τ0)
    (hb : (b : ℝ) ≤ 2 / τ0) (hM : (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2)
    (hell : 1 + r ^ 2 + 2 * r + 30 * 12 ^ r ≤ ell) :
    ((r : ℝ) + 1) * ((b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r))
      ≤ ((r : ℝ) + 1) * 2 ^ (8 * r ^ 2 * ell) / τr ^ (12 ^ r) := by
  have hτrk : (0 : ℝ) < τr ^ (12 ^ r) := by positivity
  -- the sunflower's petals contribute `2^{2r²ℓ + r² + 2r}`
  have hMr : (((M : ℝ) * 2 ^ r) ^ r) ≤ 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) := by
    have h1 : (M : ℝ) * 2 ^ r ≤ 2 ^ (2 * r * ell + 2 + r) := by
      calc (M : ℝ) * 2 ^ r ≤ (2 ^ (2 * r * ell) + 2) * 2 ^ r :=
            mul_le_mul_of_nonneg_right hM (by positivity)
        _ ≤ 2 ^ (2 * r * ell + 2) * 2 ^ r :=
            mul_le_mul_of_nonneg_right (pow_add_two_le (2 * r * ell)) (by positivity)
        _ = 2 ^ (2 * r * ell + 2 + r) := by rw [← pow_add]
    calc ((M : ℝ) * 2 ^ r) ^ r ≤ ((2 : ℝ) ^ (2 * r * ell + 2 + r)) ^ r :=
          pow_le_pow_left₀ (by positivity) h1 r
      _ = 2 ^ ((2 * r * ell + 2 + r) * r) := by rw [← pow_mul]
      _ = 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) := by congr 1; ring
  -- the fibre bound in terms of `τ_r`
  have hb' : (b : ℝ) ≤ 2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) / τr ^ (12 ^ r) :=
    le_trans hb (two_div_tau_zero_le hτr hτ0 hτ0ge)
  -- the exponent comparison
  have hkey : 2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r)
      ≤ 2 ^ (8 * r ^ 2 * ell) := by
    calc 2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r)
        ≤ 2 * 2 ^ (30 * 12 ^ r) * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_ten_nine_le _) (by norm_num)) (by positivity)
      _ = 2 ^ (1 + 30 * 12 ^ r + (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r)) := by
          ring
      _ ≤ 2 ^ (8 * r ^ 2 * ell) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have h := size_exponent hr hell
          have hassoc : 8 * r ^ 2 * ell = 8 * (r ^ 2 * ell) := by ring
          omega
  have hstep : (b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r) ≤ 2 ^ (8 * r ^ 2 * ell) / τr ^ (12 ^ r) := by
    calc (b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r)
        ≤ (2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) / τr ^ (12 ^ r))
            * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) :=
          mul_le_mul hb' hMr (by positivity) (by positivity)
      _ = (2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r))
            / τr ^ (12 ^ r) := by ring
      _ ≤ 2 ^ (8 * r ^ 2 * ell) / τr ^ (12 ^ r) :=
          div_le_div_of_nonneg_right hkey (le_of_lt hτrk)
  calc ((r : ℝ) + 1) * ((b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r))
      ≤ ((r : ℝ) + 1) * (2 ^ (8 * r ^ 2 * ell) / τr ^ (12 ^ r)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = ((r : ℝ) + 1) * 2 ^ (8 * r ^ 2 * ell) / τr ^ (12 ^ r) := by ring

/-! ## The `r = 0` threshold

`card_mList_le_zero` needs the bound of `agreementListCard_le` to fall below `⌊1/τ_0⌋ + 1`.  Since
that bound tends to `1/τ_0`, which is strictly below `⌊1/τ_0⌋ + 1`, the condition holds once
`2^{-ℓ}` is small enough — with a threshold depending on `τ_0`, as the fractional gap does.
-/

/-- `2^{-ℓ}` eventually beats any positive `ε`. -/
theorem exists_pow_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ ell ≥ N, (2 : ℝ) ^ (-(ell : ℤ)) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun ell hell => ?_⟩
  have h1 : (1 : ℝ) / ε < 2 ^ ell := by
    refine lt_of_lt_of_le hN ?_
    calc (N : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N))
      _ ≤ 2 ^ ell := pow_le_pow_right₀ (by norm_num) hell
  have h2 : (2 : ℝ) ^ (-(ell : ℤ)) = 1 / 2 ^ ell := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [h2, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at h1
  linarith

/-- **The `r = 0` largeness threshold.**  For `ℓ` past it, both hypotheses of
`card_mList_le_zero` hold. -/
theorem exists_ell0_zero_case {τ0 : ℝ} (hτ : 0 < τ0) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, (2 : ℝ) ^ (-(ell : ℤ)) < τ0 ^ 2 ∧
      τ0 / (τ0 ^ 2 - (2 : ℝ) ^ (-(ell : ℤ))) < (⌊1 / τ0⌋₊ : ℝ) + 1 := by
  have hfl : 1 / τ0 < (⌊1 / τ0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hF : (0 : ℝ) < (⌊1 / τ0⌋₊ : ℝ) + 1 := by positivity
  -- `τ_0/(F+1) < τ_0²`, because `F + 1 > 1/τ_0`
  have hlt : τ0 / ((⌊1 / τ0⌋₊ : ℝ) + 1) < τ0 ^ 2 := by
    rw [div_lt_iff₀ hF]
    rw [div_lt_iff₀ hτ] at hfl
    nlinarith [hfl, hτ]
  obtain ⟨N, hN⟩ := exists_pow_neg_lt (ε := τ0 ^ 2 - τ0 / ((⌊1 / τ0⌋₊ : ℝ) + 1)) (by linarith)
  refine ⟨N, fun ell hell => ?_⟩
  have hsmall := hN ell hell
  have hpos : (0 : ℝ) < τ0 / ((⌊1 / τ0⌋₊ : ℝ) + 1) := by positivity
  refine ⟨by linarith, ?_⟩
  have hgap : τ0 / ((⌊1 / τ0⌋₊ : ℝ) + 1) < τ0 ^ 2 - (2 : ℝ) ^ (-(ell : ℤ)) := by linarith
  rw [div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ hF] at hgap
  nlinarith [hgap, hF]

/-! ## Why the hypothesis of the claim `∃ i, f|_{W_i} = g_i` is satisfiable

The proof of the claim (`exists_petal_eq_resLE`) needs `|list|·2^{-ℓ}` to fall below
`2^{s(2ℓ-b)}·(δ-η)/(2m)`.  The right side looks as though it depended on `ℓ` through
`2^{s(2ℓ-b)}`, but the petal count `m` is proportional to the same quantity, and the two cancel:
what is left is a constant multiple of `τ_i²`.

The crude petal bound `m ≤ 2^{2sℓ}` does not suffice here: `m` sits in a denominator, so only
the sharp `m ≤ τ_i²·2^{s(2ℓ-b)}/2^{2s+1}` gives a constant.  With the crude bound the right side
would decay like `2^{-2rℓ}` and the union bound would fail.
-/

/-- `2^X·δ/m ≥ τ²/4` when `m ≤ τ²·2^X/2^{2s+1}` and `δ ≥ τ⁴/(8·2^{2s})`; the `2^X` cancels.

The output `δ = τ⁴/(8·2^{4s})` of the first key inequality does not in general meet this
stronger hypothesis; `le_pow_mul_div_of_petal_count'` below is the version that applies to
it. -/
theorem le_pow_mul_div_of_petal_count {X s m : ℕ} {τ δ : ℝ} (hτ : 0 < τ) (hm0 : 0 < m)
    (hm : (m : ℝ) ≤ τ ^ 2 * 2 ^ X / 2 ^ (2 * s + 1))
    (hδ : τ ^ 4 / (8 * 2 ^ (2 * s)) ≤ δ) :
    τ ^ 2 / 4 ≤ 2 ^ X * (δ / m) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hXpos : (0 : ℝ) < 2 ^ X := by positivity
  have hspos : (0 : ℝ) < 2 ^ (2 * s) := by positivity
  have hδpos : (0 : ℝ) < δ := lt_of_lt_of_le (by positivity) hδ
  rw [le_div_iff₀ (by positivity)] at hm
  rw [mul_div_assoc', le_div_iff₀ hmR]
  -- `τ²/4 · m ≤ τ²/4 · τ²·2^X/2^{2s+1} ≤ 2^X·δ`
  have hstep : τ ^ 2 / 4 * (m : ℝ) ≤ τ ^ 2 / 4 * (τ ^ 2 * 2 ^ X / 2 ^ (2 * s + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith [hm]
  refine le_trans hstep ?_
  have hpow : (2 : ℝ) ^ (2 * s + 1) = 2 * 2 ^ (2 * s) := by
    rw [pow_succ]
    ring
  rw [hpow]
  have hgoal : τ ^ 2 / 4 * (τ ^ 2 * 2 ^ X / (2 * 2 ^ (2 * s)))
      = 2 ^ X * (τ ^ 4 / (8 * 2 ^ (2 * s))) := by
    field_simp
    ring
  rw [hgoal]
  exact mul_le_mul_of_nonneg_left hδ (le_of_lt hXpos)

/-- **The version for the first key inequality.**  Its output is `δ = τ⁴/(8·2^{4s})`, not
`τ⁴/(8·2^{2s})`, so the conditional density is `τ²/(4·2^{2s})`: still constant in `ℓ`, and
bounded below by `τ²/(4·2^{2r})` since `s ≤ r`, which is all the union bound needs. -/
theorem le_pow_mul_div_of_petal_count' {X s m : ℕ} {τ δ : ℝ} (hτ : 0 < τ) (hm0 : 0 < m)
    (hm : (m : ℝ) ≤ τ ^ 2 * 2 ^ X / 2 ^ (2 * s + 1))
    (hδ : τ ^ 4 / (8 * 2 ^ (4 * s)) ≤ δ) :
    τ ^ 2 / (4 * 2 ^ (2 * s)) ≤ 2 ^ X * (δ / m) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hXpos : (0 : ℝ) < 2 ^ X := by positivity
  rw [mul_div_assoc', le_div_iff₀ hmR]
  have hstep : τ ^ 2 / (4 * 2 ^ (2 * s)) * (m : ℝ)
      ≤ τ ^ 2 / (4 * 2 ^ (2 * s)) * (τ ^ 2 * 2 ^ X / 2 ^ (2 * s + 1)) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  refine le_trans hstep ?_
  have hpow : (2 : ℝ) ^ (2 * s + 1) = 2 * 2 ^ (2 * s) := by
    rw [pow_succ]; ring
  have hpow4 : (2 : ℝ) ^ (4 * s) = 2 ^ (2 * s) * 2 ^ (2 * s) := by
    rw [← pow_add]
    congr 1
    ring
  have hgoal : τ ^ 2 / (4 * 2 ^ (2 * s)) * (τ ^ 2 * 2 ^ X / 2 ^ (2 * s + 1))
      = 2 ^ X * (τ ^ 4 / (8 * 2 ^ (4 * s))) := by
    rw [hpow, hpow4]
    field_simp
    ring
  rw [hgoal]
  exact mul_le_mul_of_nonneg_left hδ (le_of_lt hXpos)

/-- **The conditional density at the sharp count.**  `petal_count_eq_sharp` gives
`m ≤ τ²·2^X/8` with an `s`-independent divisor, where the count of
`le_pow_mul_div_of_petal_count'` is `m ≤ τ²·2^X/2^{2s+1}`.  So the density is
`8δ/τ² ≥ 8τ²/65`, a constant in both `ℓ` and `s`, where that of
`le_pow_mul_div_of_petal_count'` decays like `2^{-2s}`. -/
theorem le_pow_mul_div_of_petal_count_sharp {X m : ℕ} {τ δ : ℝ} (hτ : 0 < τ) (hm0 : 0 < m)
    (hm : (m : ℝ) ≤ τ ^ 2 * 2 ^ X / 8)
    (hδ : τ ^ 4 / 65 ≤ δ) :
    8 * τ ^ 2 / 65 ≤ 2 ^ X * (δ / m) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ X := by positivity
  rw [mul_div_assoc', le_div_iff₀ hmR]
  have hstep : 8 * τ ^ 2 / 65 * (m : ℝ) ≤ 8 * τ ^ 2 / 65 * (τ ^ 2 * 2 ^ X / 8) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  refine le_trans hstep ?_
  have hgoal : 8 * τ ^ 2 / 65 * (τ ^ 2 * 2 ^ X / 8) = 2 ^ X * (τ ^ 4 / 65) := by
    field_simp
  rw [hgoal]
  exact mul_le_mul_of_nonneg_left hδ (le_of_lt hXpos)

/-! ## Choosing the list threshold `β`

The scalar estimates here choose `β` so that `10·β^{1/3} ≤ δ/2`, with
`δ = τ_i⁴/(8·2^{4s})`.  The inequalities `τ_i ≥ τ_0` and `s ≤ r` give the uniform lower
bound `δ ≥ τ_0⁴/(8·2^{4r})`, so an explicit cube suffices.  This uniform calculation is
separate from the indexed thresholds `betaOf`/`exists_beta_vec` used in `card_mList_le` and from
the sharp numeric bound below. -/
theorem cube_rpow_inv {x : ℝ} (hx : 0 ≤ x) : ((x ^ 3 : ℝ)) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

/-- **A uniform lower bound for the output of the first key inequality.**  For
`0 < τ_0 ≤ τ_i` and `s ≤ r`, `τ_0⁴/(8·2^{4r}) ≤ τ_i⁴/(8·2^{4s})`. -/
theorem delta_ge {τ0 τi : ℝ} {r s : ℕ} (h0 : 0 < τ0) (hτ : τ0 ≤ τi) (hs : s ≤ r) :
    τ0 ^ 4 / (8 * 2 ^ (4 * r)) ≤ τi ^ 4 / (8 * 2 ^ (4 * s)) := by
  have hnum : τ0 ^ 4 ≤ τi ^ 4 := pow_le_pow_left₀ (le_of_lt h0) hτ 4
  have hden : (8 : ℝ) * 2 ^ (4 * s) ≤ 8 * 2 ^ (4 * r) := by
    have : (2 : ℝ) ^ (4 * s) ≤ 2 ^ (4 * r) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 4 hs)
    linarith
  have hi4 : (0 : ℝ) ≤ τi ^ 4 := le_trans (by positivity) hnum
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul hnum hden (by positivity) hi4

/-- **The choice of `β`.**  With `β = (δ₀/20)³`, `10·β^{1/3}` is exactly `δ₀/2`. -/
theorem exists_beta {δ₀ : ℝ} (h : 0 < δ₀) :
    ∃ β : ℝ, 0 < β ∧ 10 * β ^ ((1 : ℝ) / 3) = δ₀ / 2 := by
  refine ⟨(δ₀ / 20) ^ 3, by positivity, ?_⟩
  rw [cube_rpow_inv (by positivity)]
  ring

/-! ## The numeric hypothesis of the claim `∃ i, f|_{W_i} = g_i`

The union bound's cost `(2/β)·2^{-ℓ}` tends to `0`, the conditional density is the constant
`τ_i²/(16·2^{2s})`, and `β` is chosen so that subtracting `10·β^{1/3}` costs at most half of `δ`.
-/

theorem moreover_numeric {ell X s m : ℕ} {τi δ δ₀ β L : ℝ}
    (hτ : 0 < τi) (hm0 : 0 < m) (_hβ : 0 < β)
    (hm : (m : ℝ) ≤ τi ^ 2 * 2 ^ X / 2 ^ (2 * s + 1))
    (hδ : τi ^ 4 / (8 * 2 ^ (4 * s)) ≤ δ)
    (hδ₀ : δ₀ ≤ δ) (hη : 10 * β ^ ((1 : ℝ) / 3) = δ₀ / 2)
    (hL : L ≤ 2 / β)
    (hsmall : 2 / β / 2 ^ ell < τi ^ 2 / (16 * 2 ^ (2 * s))) :
    L / 2 ^ ell < 2 ^ X * ((δ - 10 * β ^ ((1 : ℝ) / 3)) / 2 / m) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ X := by positivity
  have hdens := le_pow_mul_div_of_petal_count' (X := X) (s := s) hτ hm0 hm hδ
  have hLlt : L / 2 ^ ell ≤ 2 / β / 2 ^ ell :=
    div_le_div_of_nonneg_right hL (le_of_lt hpow)
  refine lt_of_le_of_lt hLlt (lt_of_lt_of_le hsmall ?_)
  rw [hη]
  -- subtracting `δ₀/2` costs at most half of `δ`
  have hhalf : δ / 2 ≤ δ - δ₀ / 2 := by linarith
  have hmono : 2 ^ X * (δ / 2 / 2 / (m : ℝ))
      ≤ 2 ^ X * ((δ - δ₀ / 2) / 2 / (m : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hXpos)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hmR)
    linarith
  refine le_trans ?_ hmono
  have hrw : (2 : ℝ) ^ X * (δ / 2 / 2 / (m : ℝ)) = 2 ^ X * (δ / (m : ℝ)) / 4 := by
    field_simp
    ring
  rw [hrw]
  have hdens' : τi ^ 2 ≤ 2 ^ X * (δ / (m : ℝ)) * (4 * 2 ^ (2 * s)) := by
    rw [div_le_iff₀ (by positivity)] at hdens
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [hdens']

/-- **The choice of `β` with a `9/10` split.**  With `β = (9δ₀/100)³`, `10·β^{1/3}` is exactly
`9δ₀/10`: the subtraction in the second key inequality takes `9δ₀/10`, leaving `δ₀/10`.  This `β`
is larger by a factor `(9/5)³` than the choice `(δ₀/20)³` of `exists_beta`, which permits the
larger list threshold needed for `τ_{i-s} ≤ β`, at the cost of a smaller surviving density;
`moreover_numeric_sharp` bounds the list error against that density. -/
theorem exists_beta_nine_tenths {δ₀ : ℝ} (h : 0 < δ₀) :
    ∃ β : ℝ, 0 < β ∧ 10 * β ^ ((1 : ℝ) / 3) = 9 * δ₀ / 10 := by
  refine ⟨(9 * δ₀ / 100) ^ 3, by positivity, ?_⟩
  rw [cube_rpow_inv (by positivity)]
  ring

/-- The numeric hypothesis of the claim `∃ i, f|_{W_i} = g_i` at the sharp constants.  With the
`δ/10` split and the `s`-independent density `8τ_i²/65`, the condition is
`|list|·2^{-ℓ} < 2τ_i²/325`: one largeness condition, with no `s` in it. -/
theorem moreover_numeric_sharp {ell X m : ℕ} {τi δ δ₀ β L : ℝ}
    (hτ : 0 < τi) (hm0 : 0 < m) (_hβ : 0 < β)
    (hm : (m : ℝ) ≤ τi ^ 2 * 2 ^ X / 8)
    (hδ : τi ^ 4 / 65 ≤ δ)
    (hδ₀ : δ₀ ≤ δ) (hη : 10 * β ^ ((1 : ℝ) / 3) = 9 * δ₀ / 10)
    (hL : L ≤ 2 / β)
    (hsmall : 2 / β / 2 ^ ell < 2 * τi ^ 2 / 325) :
    L / 2 ^ ell < 2 ^ X * ((δ - 10 * β ^ ((1 : ℝ) / 3)) / 2 / m) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ X := by positivity
  have hdens := le_pow_mul_div_of_petal_count_sharp (X := X) hτ hm0 hm hδ
  have hLlt : L / 2 ^ ell ≤ 2 / β / 2 ^ ell :=
    div_le_div_of_nonneg_right hL (le_of_lt hpow)
  refine lt_of_le_of_lt hLlt (lt_of_lt_of_le hsmall ?_)
  rw [hη]
  have hmono : 2 ^ X * (δ / 10 / 2 / (m : ℝ))
      ≤ 2 ^ X * ((δ - 9 * δ₀ / 10) / 2 / (m : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hXpos)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hmR)
    linarith
  refine le_trans ?_ hmono
  have hrw : (2 : ℝ) ^ X * (δ / 10 / 2 / (m : ℝ)) = 2 ^ X * (δ / (m : ℝ)) / 20 := by
    field_simp
    ring
  rw [hrw]
  have hdens' : 8 * τi ^ 2 ≤ 2 ^ X * (δ / (m : ℝ)) * 65 := by
    rw [div_le_iff₀ (by norm_num)] at hdens
    linarith
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith [hdens']

/-! ## `β` must be indexed by the codimension class

`β` faces two constraints: `10β^{1/3} ≤ 9δ/10` with `δ = 99τ_i⁴/6400`, and `τ_{i-s} ≤ β` so that
the list's members occur.  Both mention `τ_i`, so a single `β` built from the uniform `τ_0` is
far too small for the second: `τ_0` can be astronomically below `τ_{i-s}`.

So `β` is indexed by `i`, as the petal count and `ℓ₀` are, and the threshold `ℓ₀` of
`exists_uniform_ell0_moreover_vec` is a `Finset.sup` over `i ∈ [1,r]`.
-/

/-! ## The list threshold as a function

`exists_beta_vec` gives `β_i` existentially, but `card_mList_le` needs it as a *function*, to
apply `exists_uniform_ell0_moreover_vec` and to compare across `i`.  Since the witness is
explicit, it is defined directly as `betaVal`.
-/

/-- The list threshold attached to a threshold value `t`: `β = (9δ/100)³` with
`δ = 99t⁴/6400`, so that `10·β^{1/3} = 9δ/10`. -/
def betaVal (t : ℝ) : ℝ := (9 * (99 * t ^ 4 / 6400) / 100) ^ 3

/-- The list threshold `betaVal (τv i)` at codimension class `i`. -/
def betaOf (τv : ℕ → ℝ) (i : ℕ) : ℝ := betaVal (τv i)

theorem betaOf_eq (τv : ℕ → ℝ) (i : ℕ) : betaOf τv i = betaVal (τv i) := rfl

theorem betaVal_pos {t : ℝ} (h : 0 < t) : 0 < betaVal t := by
  rw [betaVal]; positivity

theorem betaOf_pos {τv : ℕ → ℝ} {i : ℕ} (h : 0 < τv i) : 0 < betaOf τv i := betaVal_pos h

theorem betaVal_eta {t : ℝ} (_h : 0 ≤ t) :
    10 * (betaVal t) ^ ((1 : ℝ) / 3) = 9 * (99 * t ^ 4 / 6400) / 10 := by
  rw [betaVal, cube_rpow_inv (by positivity)]
  ring

theorem betaOf_eta {τv : ℕ → ℝ} (i : ℕ) (h : 0 ≤ τv i) :
    10 * (betaOf τv i) ^ ((1 : ℝ) / 3) = 9 * (99 * τv i ^ 4 / 6400) / 10 := betaVal_eta h

/-- `β` is monotone in the threshold, so the `β` attached to a *lower bound* on the thresholds
bounds every `β_i` from below. -/
theorem betaVal_mono {t u : ℝ} (h0 : 0 ≤ t) (h : t ≤ u) : betaVal t ≤ betaVal u := by
  rw [betaVal, betaVal]
  have h4 : t ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ h0 h 4
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  linarith

/-- **The list's members occur.**  The tight half of `β`'s specification: under the threshold
recursion with `0 < τ_j ≤ 1`, `β_i` is at least every threshold `τ_{i-s}` with `1 ≤ s ≤ i ≤ r`,
so a member of `W`'s `β_i`-agreement list occurs. -/
theorem tau_le_betaOf {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1)
    {i : ℕ} (hir : i ≤ r) {s : ℕ} (hs : 1 ≤ s) (hsi : s ≤ i) :
    τv (i - s) ≤ betaOf τv i := by
  have hτi : 0 < τv i := hpos i hir
  rw [betaOf, betaVal]
  -- `β_i = (891 τ_i⁴/640000)³ ≥ τ_i¹²/3.8·10⁸`, and `tau_decay` gives `τ_i¹²/6.29·10⁸`
  have hlow : τv i ^ 12 / 380000000 ≤ (9 * (99 * τv i ^ 4 / 6400) / 100) ^ 3 := by
    have hcube : (9 * (99 * τv i ^ 4 / 6400) / 100) ^ 3
        = 707347971 * τv i ^ 12 / 262144000000000000 := by
      have h4 : (τv i ^ 4) ^ 3 = τv i ^ 12 := by rw [← pow_mul]
      field_simp
      nlinarith [h4]
    rw [hcube, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [pow_nonneg (le_of_lt hτi) 12]
  refine le_trans ?_ hlow
  refine le_trans (tau_decay hrec hpos hle1 s hs i hsi hir) ?_
  have hpow : (4096 : ℝ) ≤ 2 ^ (12 * s) := by
    calc (4096 : ℝ) = 2 ^ (12 * 1) := by norm_num
      _ ≤ 2 ^ (12 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (380000000 : ℝ) ≤ 153600 * 2 ^ (12 * s) := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden


/-- **The indexed list threshold.**  `β_i = (9δ_i/100)³` satisfies both constraints:
`10·β_i^{1/3} = 9δ_i/10` and `τ_{i-s} ≤ β_i`. -/
theorem exists_beta_vec {τv : ℕ → ℝ} {r : ℕ}
    (hrec : ∀ j < r, τv j = 10 ^ (-9 : ℤ) * τv (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τv j) (hle1 : ∀ j, j ≤ r → τv j ≤ 1) :
    ∀ i, 1 ≤ i → i ≤ r → ∃ β : ℝ, 0 < β ∧
      10 * β ^ ((1 : ℝ) / 3) = 9 * (99 * τv i ^ 4 / 6400) / 10 ∧
      ∀ s, 1 ≤ s → s ≤ i → τv (i - s) ≤ β := fun i _ hir =>
  ⟨betaOf τv i, betaOf_pos (hpos i hir), betaOf_eta i (le_of_lt (hpos i hir)),
    fun _s hs hsi => tau_le_betaOf hrec hpos hle1 hir hs hsi⟩

/-! ## The `ℓ`-largeness conditions for `r ≥ 1`

Three of the hypotheses of `false_of_large_list_sharp` are of the form "`ℓ` large", with
thresholds depending only on `τ_0`, `β_0` and `r`, all fixed before `ℓ` in the quantifier order
of `card_mList_le`.  They are discharged together here.
-/

/-- `2^k` eventually dominates any constant. -/
theorem exists_pow_ge (c : ℝ) : ∃ N : ℕ, ∀ k ≥ N, c ≤ 2 ^ k := by
  obtain ⟨N, hN⟩ := exists_nat_gt c
  refine ⟨N, fun k hk => ?_⟩
  calc c ≤ (N : ℝ) := le_of_lt hN
    _ ≤ 2 ^ N := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N))
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk

/-- **The three scalar largeness conditions, from one threshold.** -/
theorem exists_ell0_largeness {τ0 β0 : ℝ} (hτ0 : 0 < τ0) (hβ0 : 0 < β0) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀,
      800 ≤ τ0 ^ 2 * 2 ^ (2 * ell - ell / 10) ∧
      (2 : ℝ) ^ (-(ell : ℤ)) < β0 ^ 2 / 2 ∧
      2 / β0 / 2 ^ ell < 2 * τ0 ^ 2 / 325 := by
  obtain ⟨N₁, hN₁⟩ := exists_pow_ge (800 / τ0 ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_pow_neg_lt (ε := β0 ^ 2 / 2) (by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_pow_neg_lt (ε := β0 * τ0 ^ 2 / 325) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun ell hell => ⟨?_, hN₂ ell (by omega), ?_⟩⟩
  · have hk : (800 : ℝ) / τ0 ^ 2 ≤ 2 ^ (2 * ell - ell / 10) := by
      refine hN₁ _ ?_
      have : ell / 10 ≤ ell := Nat.div_le_self ell 10
      omega
    rw [div_le_iff₀ (by positivity)] at hk
    linarith
  · have h3 := hN₃ ell (by omega)
    have hpow : (2 : ℝ) ^ (-(ell : ℤ)) = 1 / 2 ^ ell := by
      rw [zpow_neg, zpow_natCast, one_div]
    rw [hpow] at h3
    rw [div_lt_iff₀ (by positivity)] at h3 ⊢
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [h3, hβ0, hτ0, pow_pos (by norm_num : (0 : ℝ) < 2) ell]

/-- **The condition for the sharp containment bound, for `ℓ` large.**  `card_zoom_le_sharp` needs
`2s·2^{ℓ+1}/2^{n-s+1} ≤ 1`; with `n ≥ 2ℓ` and `s ≤ r` it suffices that `2r·2^r ≤ 2^ℓ`. -/
theorem smallW_of_large {r ell n s : ℕ} (hs : s ≤ r) (hn : 2 * ell ≤ n) (hr : r ≤ 2 * ell)
    (hbig : 2 * (r : ℝ) * 2 ^ r ≤ 2 ^ ell) :
    2 * (s : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (n - s + 1)) ≤ 1 := by
  have hden : (2 : ℝ) ^ (2 * ell - r + 1) ≤ 2 ^ (n - s + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hnum : 2 * (s : ℝ) ≤ 2 * (r : ℝ) := by
    have : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs
    linarith
  have hpos : (0 : ℝ) < 2 ^ (2 * ell - r + 1) := by positivity
  have hstep : 2 * (s : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (n - s + 1))
      ≤ 2 * (r : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (2 * ell - r + 1)) := by
    refine mul_le_mul hnum ?_ (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hpos hden
  refine le_trans hstep ?_
  rw [mul_div_assoc', div_le_one (by positivity)]
  -- `2r·2^{ℓ+1} ≤ 2^{2ℓ-r+1}` is `2r·2^r ≤ 2^ℓ`
  have hsplit : (2 : ℝ) ^ (2 * ell - r + 1) * 2 ^ r = 2 ^ (ell + 1) * 2 ^ ell := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  nlinarith [hbig, hsplit, pow_pos (by norm_num : (0 : ℝ) < 2) (ell + 1),
    pow_pos (by norm_num : (0 : ℝ) < 2) r, hpos]

end UniqueGames.DKKMS
