import PCP.BGHSV04.General.Parameters.WindowChoices

/-!
# An explicit threshold for the AGHP seed space

The Alon–Goldreich–Håstad–Peralta (AGHP) sampler of Claim 8.5 needs its seed space to fit inside
`F^m`.  `exists_threshold_aghpSeedFits` (in `PCP.BGHSV04.Claim85.SamplerNumerics`) produces its
bit-length threshold from an `isLittleO`, so it carries **no explicit bound** and cannot be
compared with `blockHeight`.  This file gives an explicit counterpart, and checks it against the
parameters of the general-`m` Main Construct.

The sharp form is trivial once the seed ratio is written as a power of two:

`4·(x + 1)² < 2^N` as soon as `x + 1 ≤ 2^q` and `2q + 3 ≤ N` (`aghp_carrier_lt`).

Everything else is the bookkeeping that produces such a `q` for
`x = blockExpBsvwFieldBits m n e / blockExpBsvwBias m n e α u`, and checks `2q + 3 ≤ N` against
Theorem 3.1's size hypothesis **at the fourth power**.  Writing `L = log₂(1/(γδ))`, the surplus the
fourth power buys is `2L` in the case `m = 2`; the third power leaves the two sides exactly
balanced and fails for small `δ` (see section 5 of `PCP.BGHSV04.MainConstruct.Selection`).

The two terms of the doubly-constrained bias `λ = min(g, α/N)` are budgeted separately
(`seedBudget_branchA`, `seedBudget_branchB`); grouping them by `max` rather than by a sum is what
keeps the `log₂ N` deficit down to `2·log₂ N`, which the `2L` surplus covers.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. Two `Nat.clog` facts -/

/-- `8·⌈log₂ N⌉ ≤ N` past `N = 64`. -/
theorem eight_mul_clog_le_self {N : ℕ} (hN : 64 ≤ N) : 8 * Nat.clog 2 N ≤ N := by
  by_cases h : Nat.clog 2 N ≤ 6
  · omega
  · have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      have h1 := Nat.pow_pred_clog_lt_self 2 (x := N) (by omega)
      simpa [Nat.pred_eq_sub_one] using h1
    have h8 : 8 * Nat.clog 2 N ≤ 2 ^ (Nat.clog 2 N - 1) := by
      obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 N = j + 7 := ⟨Nat.clog 2 N - 7, by omega⟩
      rw [hj]
      have hjj : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      have hrw : (2 : ℕ) ^ (j + 7 - 1) = 64 * 2 ^ j := by
        rw [show j + 7 - 1 = j + 6 by omega, pow_add]; ring
      rw [hrw]; omega
    omega

/-- `1/r ≤ 2^{⌈log₂ ⌈1/r⌉⌉}`. -/
theorem one_div_le_two_pow_clog (r : ℝ) :
    1 / r ≤ (2 : ℝ) ^ Nat.clog 2 ⌈1 / r⌉₊ := by
  refine le_trans (Nat.le_ceil (1 / r)) ?_
  have h : (⌈1 / r⌉₊ : ℕ) ≤ 2 ^ Nat.clog 2 ⌈1 / r⌉₊ := Nat.le_pow_clog (by norm_num) _
  exact_mod_cast h

/-- Above `4`, the ceiling's binary logarithm is at least `3`. -/
theorem three_le_clog_ceil {x : ℝ} (hx : 4 < x) : 3 ≤ Nat.clog 2 ⌈x⌉₊ := by
  have h5 : 5 ≤ ⌈x⌉₊ := by
    have h4 : 4 < ⌈x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hx)
    omega
  have hmono : Nat.clog 2 5 ≤ Nat.clog 2 ⌈x⌉₊ := Nat.clog_mono_right _ h5
  have hfive : Nat.clog 2 5 = 3 := by norm_num
  omega

/-- `2^{⌈log₂ ⌈x⌉⌉ - 2} ≤ x` for `x > 4`: the ceiling loses at most one bit. -/
theorem two_pow_clog_sub_le_inv {x : ℝ} (hx : 4 < x) :
    (2 : ℝ) ^ (Nat.clog 2 ⌈x⌉₊ - 2) ≤ x := by
  set Lc : ℕ := Nat.clog 2 ⌈x⌉₊ with hLc
  by_cases h : Lc ≤ 2
  · have h0 : Lc - 2 = 0 := by omega
    rw [h0]
    norm_num
    linarith
  · have hceil : 1 < ⌈x⌉₊ := by
      have h4 : (4 : ℝ) ≤ (⌈x⌉₊ : ℝ) := le_trans (by norm_num) (le_trans hx.le (Nat.le_ceil x))
      exact_mod_cast lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) h4
    have hnat : 2 ^ (Lc - 1) < ⌈x⌉₊ := by
      have h1 := Nat.pow_pred_clog_lt_self 2 (x := ⌈x⌉₊) hceil
      simpa [hLc, Nat.pred_eq_sub_one] using h1
    have hR : (2 : ℝ) ^ (Lc - 1) < (⌈x⌉₊ : ℝ) := by exact_mod_cast hnat
    have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hsplit : (2 : ℝ) ^ (Lc - 1) = 2 * 2 ^ (Lc - 2) := by
      rw [show Lc - 1 = (Lc - 2) + 1 by omega, pow_succ]
      ring
    have hfin := hsplit ▸ hR
    linarith

/-! ### 2. The sharp explicit threshold -/

/-- **The explicit AGHP seed threshold, sharp form.**

`4·(x + 1)² < 2^N` as soon as the seed ratio `x` satisfies `x + 1 ≤ 2^q` and `2q + 3 ≤ N`.  This is
the explicit counterpart of `exists_threshold_aghpSeedFits`: the threshold is `2q + 3`, not an
opaque `N₀` extracted from an `isLittleO`. -/
theorem aghp_carrier_lt {x : ℝ} {q N : ℕ} (hx : 0 ≤ x)
    (hq : x + 1 ≤ (2 : ℝ) ^ q) (hN : 2 * q + 3 ≤ N) :
    4 * (x + 1) ^ 2 < (2 : ℝ) ^ N := by
  have h1 : (x + 1) ^ 2 ≤ ((2 : ℝ) ^ q) ^ 2 := pow_le_pow_left₀ (by linarith) hq 2
  have h2 : ((2 : ℝ) ^ q) ^ 2 = 2 ^ (2 * q) := by rw [← pow_mul]; ring_nf
  have h3 : (4 : ℝ) * 2 ^ (2 * q) = 2 ^ (2 * q + 2) := by rw [pow_add]; ring
  have h4 : (2 : ℝ) ^ (2 * q + 2) < 2 ^ N := pow_lt_pow_right₀ (by norm_num) (by omega)
  calc 4 * (x + 1) ^ 2 ≤ 4 * ((2 : ℝ) ^ q) ^ 2 := by linarith
    _ = 2 ^ (2 * q + 2) := by rw [h2, h3]
    _ < 2 ^ N := h4

/-- **Branch B**: Claim 8.1's half of the doubly-constrained bias, as a power of two. -/
theorem fieldBits_sq_div_alpha_le {N n1 aq : ℕ} {α : ℝ} (hα : 0 < α)
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ n1) (haq : 1 / α ≤ (2 : ℝ) ^ aq) :
    (N : ℝ) ^ 2 / α ≤ (2 : ℝ) ^ (2 * n1 + aq) := by
  have h1 : (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2
  have h2 : (N : ℝ) ^ 2 / α = (N : ℝ) ^ 2 * (1 / α) := by ring
  have h3 : (N : ℝ) ^ 2 * (1 / α) ≤ ((2 : ℝ) ^ n1) ^ 2 * (2 : ℝ) ^ aq :=
    mul_le_mul h1 haq (by positivity) (by positivity)
  have h4 : ((2 : ℝ) ^ n1) ^ 2 * (2 : ℝ) ^ aq = (2 : ℝ) ^ (2 * n1 + aq) := by
    rw [← pow_mul, ← pow_add]
    ring_nf
  rw [h2]
  linarith [h4 ▸ h3]

/-- **The explicit counterpart of `exists_threshold_aghpSeedFits`.**

`4·(N²/r + 1)² < 2^N` for every `N ≥ 64 + 4·⌈log₂⌈1/r⌉⌉`.  The general-`m` selection does *not*
use this form — squaring `N` costs `4·log₂ N` where the `min`-split of the doubly-constrained
bias costs only `2·log₂ N` — but it records the threshold explicitly. -/
theorem aghpSeedFits_of_explicit {r : ℝ} (hr : 0 < r) {N : ℕ}
    (hN : 64 + 4 * Nat.clog 2 ⌈1 / r⌉₊ ≤ N) :
    4 * (((N : ℝ) ^ 2 / r) + 1) ^ 2 < (2 : ℝ) ^ N := by
  set R : ℕ := Nat.clog 2 ⌈1 / r⌉₊ with hR
  set n1 : ℕ := Nat.clog 2 N with hn1
  have hrinv : 1 / r ≤ (2 : ℝ) ^ R := one_div_le_two_pow_clog r
  have hNle : (N : ℝ) ≤ (2 : ℝ) ^ n1 := by
    have h : N ≤ 2 ^ n1 := Nat.le_pow_clog (by norm_num) _
    exact_mod_cast h
  have hbound : (N : ℝ) ^ 2 / r + 1 ≤ (2 : ℝ) ^ (2 * n1 + R + 1) := by
    have hsq := fieldBits_sq_div_alpha_le (N := N) (n1 := n1) (aq := R) hr hNle hrinv
    have h5 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n1 + R) := one_le_pow₀ (by norm_num)
    have h6 : (2 : ℝ) ^ (2 * n1 + R + 1) = 2 * 2 ^ (2 * n1 + R) := by rw [pow_succ]; ring
    linarith
  refine aghp_carrier_lt (by positivity) hbound ?_
  have hclog : 8 * n1 ≤ N := eight_mul_clog_le_self (by omega)
  omega

/-! ### 3. The block height at the fourth power -/

/-- Theorem 3.1's size hypothesis at the fourth power, in the block-height idiom. -/
theorem pow_le_sizeBudget_of_fourth {c n m : ℕ} (hm : 0 < m) {δ γ : ℝ}
    (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4) :
    Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) ≤ (γ * δ) ^ 4 * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < (γ * δ) ^ 4 := by positivity
  have hchain : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 ≤
      ((2 ^ blockHeight m n : ℕ) : ℝ) := le_trans hsize (rpow_le_two_pow_blockHeight (n := n) hm)
  rw [div_le_iff₀ hq] at hchain
  linarith

/-- **`c·m + 4·log₂(1/(γδ)) ≤ blockHeight m n + 8`.**

The fourth-power size hypothesis keeps *four* factors of `1/(γδ)` inside the block height, where
`blockHeight_ge_of_hypothesis` keeps none.  The `+ 8` is the ceiling loss of
`two_pow_clog_sub_le_inv` and is paid for by the universal constant. -/
theorem blockHeight_ge_of_fourth {c n m : ℕ} (hm : 2 ≤ m) {δ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4) :
    c * m + 4 * Nat.clog 2 ⌈1 / (γ * δ)⌉₊ ≤ blockHeight m n + 8 := by
  set Lc : ℕ := Nat.clog 2 ⌈1 / (γ * δ)⌉₊ with hLcdef
  have hgd : (0 : ℝ) < γ * δ := by positivity
  have hgd4 : γ * δ < 1 / 4 := by nlinarith
  have hx : (4 : ℝ) < 1 / (γ * δ) := by
    rw [lt_div_iff₀ hgd]; nlinarith
  have hlow : (2 : ℝ) ^ (Lc - 2) ≤ 1 / (γ * δ) := two_pow_clog_sub_le_inv hx
  have hpow4 : ((2 : ℝ) ^ (Lc - 2)) ^ 4 ≤ (1 / (γ * δ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlow 4
  have hinv : (1 / (γ * δ)) ^ 4 = 1 / (γ * δ) ^ 4 := by
    rw [div_pow]; norm_num
  have hbudget := pow_le_sizeBudget_of_fourth (c := c) (n := n) (by omega) hγ0 hδ0 hsize
  have htwo := two_pow_le_rpow_mul (c := c) (m := m) hm
  have hstep : (2 : ℝ) ^ (c * m) * ((2 : ℝ) ^ (Lc - 2)) ^ 4 ≤
      ((2 ^ blockHeight m n : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ^ (c * m) ≤ (γ * δ) ^ 4 * ((2 ^ blockHeight m n : ℕ) : ℝ) :=
      le_trans htwo hbudget
    have h2 : ((2 : ℝ) ^ (Lc - 2)) ^ 4 ≤ 1 / (γ * δ) ^ 4 := by rw [← hinv]; exact hpow4
    calc (2 : ℝ) ^ (c * m) * ((2 : ℝ) ^ (Lc - 2)) ^ 4
        ≤ ((γ * δ) ^ 4 * ((2 ^ blockHeight m n : ℕ) : ℝ)) * (1 / (γ * δ) ^ 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((2 ^ blockHeight m n : ℕ) : ℝ) := by field_simp
  have hcombine : (2 : ℝ) ^ (c * m + 4 * (Lc - 2)) ≤ (2 : ℝ) ^ blockHeight m n := by
    have hL : (2 : ℝ) ^ (c * m + 4 * (Lc - 2)) =
        (2 : ℝ) ^ (c * m) * ((2 : ℝ) ^ (Lc - 2)) ^ 4 := by
      rw [pow_add, ← pow_mul]
      ring_nf
    have hcast : ((2 ^ blockHeight m n : ℕ) : ℝ) = (2 : ℝ) ^ blockHeight m n := by
      push_cast; ring
    rw [hL, ← hcast]
    exact hstep
  have hnat : c * m + 4 * (Lc - 2) ≤ blockHeight m n :=
    (pow_le_pow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).1 hcombine
  omega

/-! ### 4. The exponent budget of the two bias branches -/

/-- The Claim-8.5 sampling parameter's inverse cube, as a power of two. -/
theorem inv_cube_samplingParam_le {ε γ δ : ℝ} (hε0 : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 / generalWindowSamplingParam ε (γ / 2) δ ^ 3 ≤
      (2 : ℝ) ^ (3 + Nat.clog 2 (generalWindowSamplingScale ε) +
        3 * Nat.clog 2 ⌈1 / (γ * δ)⌉₊) := by
  set u : ℝ := generalWindowSamplingParam ε (γ / 2) δ with hudef
  set S : ℕ := generalWindowSamplingScale ε with hSdef
  set sc : ℕ := Nat.clog 2 S with hscdef
  set Lc : ℕ := Nat.clog 2 ⌈1 / (γ * δ)⌉₊ with hLcdef
  have hu0 : 0 < u := generalWindowSamplingParam_pos hε0 (by linarith) hδ0
  have hgd : (0 : ℝ) < γ * δ := by positivity
  have hscale := generalWindowSamplingParam_scale (ε := ε) hε0 (by linarith : (0 : ℝ) < γ / 2)
    (by linarith : γ / 2 < 1 / 2) hδ0 hδ1
  have h1 : (γ * δ) ^ 3 ≤ 8 * (S : ℝ) * u ^ 3 := by
    have hrw : (γ / 2 * δ) ^ 3 = (γ * δ) ^ 3 / 8 := by ring
    rw [hrw] at hscale
    linarith
  have h2 : 1 / u ^ 3 ≤ (8 * (S : ℝ)) / (γ * δ) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hgdle : 1 / (γ * δ) ≤ (2 : ℝ) ^ Lc := one_div_le_two_pow_clog _
  have h3 : 1 / (γ * δ) ^ 3 ≤ (2 : ℝ) ^ (3 * Lc) := by
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (γ * δ)) hgdle 3
    calc 1 / (γ * δ) ^ 3 = (1 / (γ * δ)) ^ 3 := by rw [div_pow]; norm_num
      _ ≤ ((2 : ℝ) ^ Lc) ^ 3 := hp
      _ = 2 ^ (3 * Lc) := by rw [← pow_mul]; ring_nf
  have hS : (S : ℝ) ≤ (2 : ℝ) ^ sc := by
    have h : S ≤ 2 ^ sc := Nat.le_pow_clog (by norm_num) _
    exact_mod_cast h
  have hfin : (8 * (S : ℝ)) / (γ * δ) ^ 3 ≤ (2 : ℝ) ^ (3 + sc + 3 * Lc) := by
    have hsplit : (8 * (S : ℝ)) / (γ * δ) ^ 3 = 8 * (S : ℝ) * (1 / (γ * δ) ^ 3) := by ring
    have hmul : 8 * (S : ℝ) * (1 / (γ * δ) ^ 3) ≤ 8 * (2 : ℝ) ^ sc * (2 : ℝ) ^ (3 * Lc) := by
      refine mul_le_mul ?_ h3 (by positivity) (by positivity)
      linarith
    have hpow : (8 : ℝ) * (2 : ℝ) ^ sc * (2 : ℝ) ^ (3 * Lc) = (2 : ℝ) ^ (3 + sc + 3 * Lc) := by
      rw [pow_add, pow_add]
      norm_num
    linarith [hsplit ▸ hmul, hpow]
  linarith

/-- **Branch A**: the Claim-8.5 half of the doubly-constrained bias, as a power of two. -/
theorem fieldBits_div_samplingBias_le {m n e n1 K : ℕ} {u : ℝ} (hu : 0 < u)
    (hN : ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) ≤ (2 : ℝ) ^ n1)
    (hinv : 1 / u ^ 3 ≤ (2 : ℝ) ^ K) :
    ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpSamplingBias m e u ≤
      (2 : ℝ) ^ (n1 + 34 + (e + 1) * m + K) := by
  have hQ : (2 * ((2 ^ e : ℕ) : ℝ)) ^ m = (2 : ℝ) ^ ((e + 1) * m) := by
    have hb : (2 * ((2 ^ e : ℕ) : ℝ)) = (2 : ℝ) ^ (e + 1) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hb, ← pow_mul]
  have hrw : ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) / blockExpSamplingBias m e u =
      ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) * (8868372480 * (2 : ℝ) ^ ((e + 1) * m)) *
        (1 / u ^ 3) := by
    unfold blockExpSamplingBias
    rw [hQ]
    field_simp
  have h1 : ((blockExpBsvwFieldBits m n e : ℕ) : ℝ) * (8868372480 * (2 : ℝ) ^ ((e + 1) * m)) ≤
      (2 : ℝ) ^ n1 * ((2 : ℝ) ^ 34 * (2 : ℝ) ^ ((e + 1) * m)) := by
    refine mul_le_mul hN ?_ (by positivity) (by positivity)
    have hc : (8868372480 : ℝ) ≤ 2 ^ 34 := by norm_num
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((e + 1) * m) := by positivity
    nlinarith
  have h2 := mul_le_mul h1 hinv (by positivity) (by positivity)
  have hpow : (2 : ℝ) ^ n1 * ((2 : ℝ) ^ 34 * (2 : ℝ) ^ ((e + 1) * m)) * (2 : ℝ) ^ K =
      (2 : ℝ) ^ (n1 + 34 + (e + 1) * m + K) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    ring_nf
  rw [hrw]
  linarith [hpow ▸ h2]

/-- Three powers of two are inside one, two exponents up. -/
theorem two_pow_add_two_pow_add_one_le (A B : ℕ) :
    (2 : ℝ) ^ A + (2 : ℝ) ^ B + 1 ≤ (2 : ℝ) ^ (max A B + 2) := by
  have h1 : (2 : ℝ) ^ A ≤ 2 ^ max A B := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h2 : (2 : ℝ) ^ B ≤ 2 ^ max A B := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have h3 : (1 : ℝ) ≤ 2 ^ max A B := one_le_pow₀ (by norm_num)
  have h4 : (2 : ℝ) ^ (max A B + 2) = 4 * 2 ^ max A B := by rw [pow_add]; ring
  linarith

/-! ### 5. The natural-number budget -/

/-- The `m`-uniform core of `seedBudget_branchA`. -/
theorem branchA_core {c m e lam sc : ℕ} (hm : 2 ≤ m) (he : e ≤ 14 + 2 * m + lam)
    (hc : 48 + lam + sc ≤ c) :
    5 * e * m + 32 * m + 8 * sc + 324 ≤ 3 * c * (m * m) := by
  have hmm : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h4 : 4 ≤ m * m := Nat.mul_le_mul hm hm
  have h1 : 5 * e * m ≤ 5 * (14 + 2 * m + lam) * m :=
    Nat.mul_le_mul_right m (Nat.mul_le_mul_left 5 he)
  have h2 : 5 * lam * m ≤ 3 * lam * (m * m) := by nlinarith
  have h3 : 102 * m ≤ 51 * (m * m) := by nlinarith
  have h5 : 8 * sc + 324 ≤ (2 * sc + 81) * (m * m) := by nlinarith
  have h6 : (142 + 3 * lam + 2 * sc) * (m * m) ≤ 3 * c * (m * m) := by nlinarith
  nlinarith

/-- **Branch A's budget.**  The `4·Lc` that the fourth-power size hypothesis puts into the block
height is multiplied by `m ≥ 2`, so it covers the `6·Lc` the Claim-8.5 bias costs with `2·Lc` to
spare; that surplus absorbs the `2·⌈log₂ N⌉` of the seed carrier. -/
theorem seedBudget_branchA {c m H e n1 Lc sc lam N : ℕ}
    (hm : 2 ≤ m) (hN : N = m * (H + e)) (h8 : 8 * n1 ≤ N)
    (hH : c * m + 4 * Lc ≤ H + 8)
    (he : e ≤ 14 + 2 * m + lam)
    (hc : 48 + lam + sc ≤ c) :
    2 * (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) + 7 ≤ N := by
  have hcore := branchA_core hm he hc
  have hmul : m * (c * m + 4 * Lc) ≤ m * (H + 8) := Nat.mul_le_mul_left m hH
  have hLc : 24 * Lc ≤ 12 * (m * Lc) := by nlinarith
  have hkey : 4 * (2 * ((e + 1) * m) + 6 * Lc + 2 * sc + 81) ≤ 3 * N := by
    have hNe : 3 * N = 3 * (m * H) + 3 * (m * e) := by subst hN; ring
    nlinarith
  omega

/-- **Branch B's budget.**  Claim 8.1's `α/N` branch costs `4·⌈log₂ N⌉ + 2·⌈log₂⌈1/α⌉⌉`, all of it
inside `N` once the universal constant exceeds `⌈log₂⌈1/α⌉⌉ + 4`. -/
theorem seedBudget_branchB {c N n1 aq : ℕ} (h8 : 8 * n1 ≤ N) (hcN : 4 * c ≤ N)
    (hc : aq + 4 ≤ c) :
    2 * (2 * n1 + aq) + 7 ≤ N := by omega

/-! ### 6. The seed carrier fits, at an explicit universal constant -/

/-- The `m`-uniform lower bound on Theorem 3.1's universal constant that
`blockExpBsvw_seedFits_of_constant` spends.  It mentions only `ε` and `α`, never the ambient
dimension — `c` is chosen before `m`. -/
def blockExpSeedConstant (ε α : ℝ) : ℕ :=
  52 + Nat.clog 2 ⌈1 / ε⌉₊ + Nat.clog 2 (generalWindowSamplingScale ε) + Nat.clog 2 ⌈1 / α⌉₊

/-- **The AGHP seed carrier fits inside `F^m`, explicitly.**

`4·(N/λ + 1)² < |F|^m` at the general-`m` Main Construct's own parameters, for every instance size
meeting Theorem 3.1's size hypothesis at the **fourth** power and every universal constant past
`blockExpSeedConstant ε α`.  This is the explicit counterpart of
`exists_threshold_blockExpBsvwSeedFits`. -/
theorem blockExpBsvw_seedFits_of_constant {c n d : ℕ} {ε α γ δ : ℝ}
    (hd : 1 ≤ d) (hε0 : 0 < ε) (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hc : blockExpSeedConstant ε α ≤ c)
    (hsize : Real.rpow (n : ℝ) (1 / ((d + 1 : ℕ) : ℝ)) ≥
      Real.rpow ((d + 1 : ℕ) : ℝ) ((c * (d + 1) : ℕ) : ℝ) / (γ * δ) ^ 4) :
    4 * (((blockExpBsvwFieldBits (d + 1) n (blockWindowFieldExponent (d + 1) ε) : ℕ) : ℝ) /
        blockExpBsvwBias (d + 1) n (blockWindowFieldExponent (d + 1) ε) α
          (generalWindowSamplingParam ε (γ / 2) δ) + 1) ^ 2 <
      ((Fintype.card (Fin (d + 1) →
        blockExpField (d + 1) n (blockWindowFieldExponent (d + 1) ε)) : ℕ) : ℝ) := by
  classical
  have hcst : 52 + Nat.clog 2 ⌈1 / ε⌉₊ + Nat.clog 2 (generalWindowSamplingScale ε) +
      Nat.clog 2 ⌈1 / α⌉₊ ≤ c := hc
  set m : ℕ := d + 1 with hmdef
  set e : ℕ := blockWindowFieldExponent m ε with hedef
  set H : ℕ := blockHeight m n with hHdef
  set N : ℕ := blockExpBsvwFieldBits m n e with hNdef
  set u : ℝ := generalWindowSamplingParam ε (γ / 2) δ with hudef
  set n1 : ℕ := Nat.clog 2 N with hn1def
  set Lc : ℕ := Nat.clog 2 ⌈1 / (γ * δ)⌉₊ with hLcdef
  set sc : ℕ := Nat.clog 2 (generalWindowSamplingScale ε) with hscdef
  set lam : ℕ := Nat.clog 2 ⌈1 / ε⌉₊ with hlamdef
  set aq : ℕ := Nat.clog 2 ⌈1 / α⌉₊ with haqdef
  have hm : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have he : 0 < e := blockWindowFieldExponent_pos _ _
  have hu0 : 0 < u := generalWindowSamplingParam_pos hε0 (by linarith) hδ0
  have hNm : N = m * (H + e) := rfl
  have hgd : (0 : ℝ) < γ * δ := by positivity
  have hx : (4 : ℝ) < 1 / (γ * δ) := by
    rw [lt_div_iff₀ hgd]; nlinarith
  have hLc3 : 3 ≤ Lc := three_le_clog_ceil hx
  have hH : c * m + 4 * Lc ≤ H + 8 := blockHeight_ge_of_fourth hm hγ0 hγ1 hδ0 hδ1 hsize
  have hcm : c * m ≤ H := by omega
  have h2H : 2 * H ≤ N := by
    calc 2 * H ≤ 2 * (H + e) := by omega
      _ ≤ m * (H + e) := Nat.mul_le_mul_right _ hm
      _ = N := hNm.symm
  have h2cm : 2 * c ≤ c * m := by nlinarith
  have hcN : 4 * c ≤ N := by omega
  have h8 : 8 * n1 ≤ N := eight_mul_clog_le_self (by omega)
  have hclogm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hexp : e ≤ 14 + 2 * m + lam := by
    rw [hedef, hlamdef]
    unfold blockWindowFieldExponent
    omega
  -- the two branches of the doubly-constrained bias
  have hNle : (N : ℝ) ≤ (2 : ℝ) ^ n1 := by
    have h : N ≤ 2 ^ n1 := Nat.le_pow_clog (by norm_num) _
    exact_mod_cast h
  have hAle : (N : ℝ) / blockExpSamplingBias m e u ≤
      (2 : ℝ) ^ (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) :=
    fieldBits_div_samplingBias_le hu0 hNle (inv_cube_samplingParam_le hε0 hγ0 hγ1 hδ0 hδ1)
  have hBle : (N : ℝ) ^ 2 / α ≤ (2 : ℝ) ^ (2 * n1 + aq) :=
    fieldBits_sq_div_alpha_le hα hNle (one_div_le_two_pow_clog α)
  have hsplit := blockExpBsvwFieldBits_div_bias_le (m := m) (n := n) (e := e) (α := α) (u := u)
    hm0 he hα hu0
  have hratio : (N : ℝ) / blockExpBsvwBias m n e α u + 1 ≤
      (2 : ℝ) ^ (max (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) (2 * n1 + aq) + 2) := by
    have hthree := two_pow_add_two_pow_add_one_le
      (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) (2 * n1 + aq)
    linarith
  have hbudget :
      2 * (max (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) (2 * n1 + aq) + 2) + 3 ≤ N := by
    have hA := seedBudget_branchA (c := c) (m := m) (H := H) (e := e) (n1 := n1) (Lc := Lc)
      (sc := sc) (lam := lam) (N := N) hm hNm h8 hH hexp (by omega)
    have hB := seedBudget_branchB (c := c) (N := N) (n1 := n1) (aq := aq) h8 hcN (by omega)
    omega
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) / blockExpBsvwBias m n e α u := by
    have := blockExpBsvwBias_pos (m := m) (n := n) (e := e) (α := α) (u := u) hm0 he hα hu0
    positivity
  rw [blockExpField_card_pi he]
  exact aghp_carrier_lt hnonneg hratio hbudget

end

end
end PCP.BGHSV04
