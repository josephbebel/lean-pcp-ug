import UniqueGames.KhotODonnell.Construction.Size

/-!
# Rationalising the parameter `ε`

The Khot–O'Donnell reduction is parameterised by a real `ε`, and the multiplicities the blow-up
needs are floors of quantities affine in `ε`.  For the `GapReducesPoly` form of the reduction the
construction must be a computable function of the instance, so a real parameter is fatal:
`⌊w p · 2^L⌋₊` with `p = 1/3 - 2ε/3` is not computable from the instance when `ε` is irrational.

This file runs the construction at a rational `q` near `ε` and absorbs the difference into the
slack terms the construction's guarantees already have.  `MaxCutGainStatement` quantifies over
all real `ε`, so this happens inside the reduction, not in the statement: the theorems below
produce an `H` that satisfies the construction's guarantees at the rational `q` and the required
guarantees at the original real `ε`.

## Direction analysis

Both sides of the gap, and the `koGamma` hypothesis, pull in the same direction: `q ≥ ε`.

* YES.  Running at `q` gives a cut of `1/2 + q/9 - δ/2`.  Since `q ≥ ε` and `δ/2 ≤ δ`, this is
  at least `1/2 + ε/9 - δ`.  No constraint on how close `q` is.
* NO.  Running at `q` caps every cut at `1/2 + koGoodThreshold q + δ/2`, and we need
  `1/2 + koGoodThreshold ε + δ`.  `koGoodThreshold` is increasing, so this costs
  `koGoodThreshold q - koGoodThreshold ε`, which `koGoodThreshold_sub_le` bounds by
  `koSoundnessConst * (q - ε)`.  Hence it suffices that `q - ε ≤ δ / (2 * koSoundnessConst)`.
* The `koGamma` hypothesis.  `WeightedBundledGame.No c` is `∀ c', value c' ≤ c`, hence
  monotone in `c`: `No c → No c'` whenever `c ≤ c'`.  The construction at `q` needs
  `Gm.No (koGamma q / 2)` and we are handed `Gm.No (koGamma ε / 2)`, so we need
  `koGamma ε ≤ koGamma q`.  And `koGamma` is increasing (`koGamma_mono`):
  `koGamma e = 4·C / (L² · ⌈L²/4⌉)` with `L = log(1/e)` decreasing in `e`.  So `q ≥ ε` works here
  too: the three requirements are consistent and a single `q` suffices.

So the explicit tolerance is `θ = δ / (2 * koSoundnessConst)`, and the only remaining
side-condition is `q ≤ 1/100`, which `exists_rat_eps_approx` handles by taking `q = 1/100` exactly
in the boundary case `ε = 1/100`.

The `log` estimates are elementary and explicit.  The main step is

```
q/L(q) - ε/L(ε) = (q-ε)/L(q) + ε·(L(ε) - L(q))/(L(q)·L(ε))
```

together with `L(ε) - L(q) = log(q/ε) ≤ q/ε - 1` and `L ≥ log 100 ≥ 4` on `(0, 1/100]`.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

/-! ## A crude lower bound on `log (1/ε)` -/

/-- `log 100 ≥ 4`, via `100 ≥ 2^6` and `log 2 > 0.693`. -/
lemma four_le_log_hundred : (4 : ℝ) ≤ Real.log 100 := by
  have h64 : Real.log 64 ≤ Real.log 100 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    push_cast; ring
  have h2 := Real.log_two_gt_d9
  rw [h] at h64
  linarith

/-- On the reduction's range `0 < ε ≤ 1/100`, `log (1/ε) ≥ 4`. -/
lemma four_le_log_inv {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100) :
    (4 : ℝ) ≤ Real.log (1 / e) := by
  have h100 : (100 : ℝ) ≤ 1 / e := by
    rw [le_div_iff₀ he]; linarith
  have := Real.log_le_log (show (0:ℝ) < 100 by norm_num) h100
  linarith [four_le_log_hundred]

/-- `log (1/·)` is antitone. -/
lemma log_inv_antitone {e q : ℝ} (he : 0 < e) (heq : e ≤ q) :
    Real.log (1 / q) ≤ Real.log (1 / e) := by
  have hq : 0 < q := lt_of_lt_of_le he heq
  have h : 1 / q ≤ 1 / e := one_div_le_one_div_of_le he heq
  exact Real.log_le_log (by positivity) h

/-- `log (1/ε)` is positive on the reduction's range. -/
lemma log_inv_pos {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100) : 0 < Real.log (1 / e) :=
  lt_of_lt_of_le (by norm_num) (four_le_log_inv he he')

/-! ## The explicit `koGoodThreshold` modulus -/

/-- The only transcendental input to the estimate: `ε·(log(1/ε) - log(1/q)) = ε·log(q/ε) ≤ q - ε`,
from `log x ≤ x - 1`. -/
lemma mul_log_inv_sub_le {e q : ℝ} (he : 0 < e) (heq : e ≤ q) :
    e * (Real.log (1 / e) - Real.log (1 / q)) ≤ q - e := by
  have hq : 0 < q := lt_of_lt_of_le he heq
  have hlog : Real.log (1 / e) - Real.log (1 / q) = Real.log (q / e) := by
    rw [Real.log_div hq.ne' he.ne', Real.log_div one_ne_zero he.ne',
      Real.log_div one_ne_zero hq.ne', Real.log_one]
    ring
  rw [hlog]
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < q / e by positivity)
  have hmul : e * Real.log (q / e) ≤ e * (q / e - 1) := by
    exact mul_le_mul_of_nonneg_left h he.le
  have hid : e * (q / e - 1) = q - e := by field_simp
  linarith

/-- `2a ≤ aL/2` for `L ≥ 4` and `a ≥ 0`. -/
lemma two_mul_le_half_mul {a L : ℝ} (ha : 0 ≤ a) (hL : 4 ≤ L) : 2 * a ≤ a * L / 2 := by
  nlinarith

/-- `4aLe ≤ a(Lq·Le)` for `Lq ≥ 4`, `Le ≥ 0`, `a ≥ 0`. -/
lemma four_mul_mul_le {a Le Lq : ℝ} (ha : 0 ≤ a) (hLe : 0 ≤ Le) (hLq : 4 ≤ Lq) :
    4 * a * Le ≤ a * (Lq * Le) := by
  nlinarith [mul_nonneg (mul_nonneg ha hLe) (by linarith : (0:ℝ) ≤ Lq - 4)]

/-- The core numeric step, with the two logarithms abstracted: if
`e·(Le - Lq) ≤ q - e` and both logs are at least `4`, then `q/Lq - e/Le ≤ (q-e)/2`. -/
lemma quot_diff_le {e q Le Lq : ℝ} (heq : e ≤ q) (h4q : 4 ≤ Lq) (h4e : 4 ≤ Le)
    (hlog : e * (Le - Lq) ≤ q - e) :
    q / Lq - e / Le ≤ (q - e) / 2 := by
  have hLq : 0 < Lq := by linarith
  have hLe : 0 < Le := by linarith
  have hqe : 0 ≤ q - e := by linarith
  have hsplit : 2 * (q * Le - e * Lq) = 2 * (q - e) * Le + 2 * (e * (Le - Lq)) := by ring
  have hA : 2 * (e * (Le - Lq)) ≤ 2 * (q - e) := by linarith
  have hB : 2 * (q - e) ≤ (q - e) * Le / 2 := two_mul_le_half_mul hqe h4e
  have hC : 4 * (q - e) * Le ≤ (q - e) * (Lq * Le) := four_mul_mul_le hqe hLe.le h4q
  have hD : 0 ≤ (q - e) * Le := mul_nonneg hqe hLe.le
  rw [div_sub_div _ _ hLq.ne' hLe.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The explicit modulus of continuity of `koGoodThreshold`.  On `(0, 1/100]`,
`koGoodThreshold q - koGoodThreshold ε ≤ koSoundnessConst · (q - ε)` for `ε ≤ q`.

This is what tells the caller how small `q - ε` must be: `δ/(2·koSoundnessConst)`. -/
lemma koGoodThreshold_sub_le {e q : ℝ} (he : 0 < e) (heq : e ≤ q) (hq' : q ≤ 1 / 100) :
    koGoodThreshold q - koGoodThreshold e ≤ koSoundnessConst * (q - e) := by
  have he' : e ≤ 1 / 100 := le_trans heq hq'
  have hq : 0 < q := lt_of_lt_of_le he heq
  have h4e := four_le_log_inv he he'
  have h4q := four_le_log_inv hq hq'
  have hlog := mul_log_inv_sub_le he heq
  have hquot := quot_diff_le heq h4q h4e hlog
  have hC := koSoundnessConst_pos
  have hscale : 2 * koSoundnessConst * (q / Real.log (1 / q) - e / Real.log (1 / e))
      ≤ 2 * koSoundnessConst * ((q - e) / 2) :=
    mul_le_mul_of_nonneg_left hquot (by positivity)
  unfold koGoodThreshold
  have e1 : 2 * koSoundnessConst * q / Real.log (1 / q)
      = 2 * koSoundnessConst * (q / Real.log (1 / q)) := by ring
  have e2 : 2 * koSoundnessConst * e / Real.log (1 / e)
      = 2 * koSoundnessConst * (e / Real.log (1 / e)) := by ring
  rw [e1, e2]
  nlinarith [hscale]

/-! ## `koGamma` is monotone -/

lemma koGoodThreshold_div_self {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100) :
    koGoodThreshold e / e = 2 * koSoundnessConst / Real.log (1 / e) := by
  have hL := log_inv_pos he he'
  unfold koGoodThreshold
  field_simp

lemma koInflThreshold_half (e : ℝ) : koInflThreshold e / 2 = 2 / Real.log (1 / e) := by
  unfold koInflThreshold; ring

lemma koListBound_eq {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100) :
    koListBound e = ⌈Real.log (1 / e) ^ 2 / 4⌉₊ := by
  have hL := log_inv_pos he he'
  unfold koListBound
  congr 1
  rw [koInflThreshold_half]
  field_simp
  norm_num

/-- `koListBound` is antitone: a larger `ε` gives a shorter decoding list. -/
lemma koListBound_anti {e q : ℝ} (he : 0 < e) (heq : e ≤ q) (hq' : q ≤ 1 / 100) :
    koListBound q ≤ koListBound e := by
  have he' : e ≤ 1 / 100 := le_trans heq hq'
  have hq : 0 < q := lt_of_lt_of_le he heq
  rw [koListBound_eq hq hq', koListBound_eq he he']
  refine Nat.ceil_le_ceil ?_
  have h1 := log_inv_antitone he heq
  have h4q := four_le_log_inv hq hq'
  nlinarith

lemma koGamma_eq {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100) :
    koGamma e = 2 * koSoundnessConst / Real.log (1 / e) * (2 / Real.log (1 / e))
      / (koListBound e : ℝ) := by
  unfold koGamma
  rw [koGoodThreshold_div_self he he', koInflThreshold_half]

/-- `koGamma` is monotone increasing on `(0, 1/100]`.  This is what makes the `No` hypothesis
transfer in the same direction the YES side wants. -/
lemma koGamma_mono {e q : ℝ} (he : 0 < e) (heq : e ≤ q) (hq' : q ≤ 1 / 100) :
    koGamma e ≤ koGamma q := by
  have he' : e ≤ 1 / 100 := le_trans heq hq'
  have hq : 0 < q := lt_of_lt_of_le he heq
  have hLe := log_inv_pos he he'
  have hLq := log_inv_pos hq hq'
  have hL := log_inv_antitone he heq
  have hB := koListBound_anti he heq hq'
  have hBq : 0 < koListBound q := by
    rw [koListBound_eq hq hq']
    exact Nat.ceil_pos.mpr (by positivity)
  have hBqR : (0 : ℝ) < (koListBound q : ℝ) := by exact_mod_cast hBq
  have hBR : ((koListBound q : ℝ)) ≤ (koListBound e : ℝ) := by exact_mod_cast hB
  have hC := koSoundnessConst_pos
  rw [koGamma_eq he he', koGamma_eq hq hq']
  gcongr

/-! ## A rational just above `ε` -/

/-- A rational parameter just above `ε`, still inside the reduction's range.

`q ≥ ε` is the direction both sides of the gap want (see the module docstring), and `q ≤ ε + θ`
is the tolerance.  The boundary case `ε = 1/100` is served by `q = 1/100` exactly. -/
theorem exists_rat_eps_approx {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ 1 / 100 ∧ eps ≤ (q : ℝ) ∧ (q : ℝ) ≤ eps + θ := by
  by_cases hlt : eps < min (eps + θ) (1 / 100)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hqpos : (0 : ℝ) < (q : ℝ) := lt_trans heps hq1
    refine ⟨q, by exact_mod_cast hqpos, ?_, hq1.le, ?_⟩
    · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_right _ _))
    · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
  · -- then `eps = 1/100`, and `q = 1/100` works
    have hmin : min (eps + θ) (1 / 100) ≤ eps := not_lt.mp hlt
    have h100 : eps = 1 / 100 := by
      rcases min_cases (eps + θ) (1 / 100) with ⟨hm, -⟩ | ⟨hm, -⟩
      · exfalso; rw [hm] at hmin; linarith
      · rw [hm] at hmin; linarith
    refine ⟨(1 : ℚ) / 100, by norm_num, by norm_num, ?_, ?_⟩
    · rw [h100]; norm_num
    · rw [h100]; push_cast; linarith

/-! ## The rationalised reduction -/

/-- `WeightedBundledGame.No` is monotone in its threshold: `No a → No b` for `a ≤ b`. -/
lemma weighted_no_mono {G : DKKMS.WeightedBundledGame} {a b : ℝ} (hab : a ≤ b) (h : G.No a) :
    G.No b := fun c => (h c).trans hab

/-- The tolerance the NO side forces: `θ = δ / (2 · koSoundnessConst)`. -/
lemma koGoodThreshold_transfer {e q δ : ℝ} (he : 0 < e) (heq : e ≤ q) (hq' : q ≤ 1 / 100)
    (hclose : q ≤ e + δ / (2 * koSoundnessConst)) :
    koGoodThreshold q + δ / 2 ≤ koGoodThreshold e + δ := by
  have hC := koSoundnessConst_pos
  have hbound := koGoodThreshold_sub_le he heq hq'
  have hqe : q - e ≤ δ / (2 * koSoundnessConst) := by linarith
  have hmul : koSoundnessConst * (q - e) ≤ koSoundnessConst * (δ / (2 * koSoundnessConst)) :=
    mul_le_mul_of_nonneg_left hqe hC.le
  have hid : koSoundnessConst * (δ / (2 * koSoundnessConst)) = δ / 2 := by
    field_simp
  rw [hid] at hmul
  linarith

/-- The reduction run at a rational parameter.

For `0 < ε ≤ 1/100` and `δ > 0` there are a rational `q ∈ [ε, 1/100]` and a zero-diagonal
Max-Cut-Gain instance `H` satisfying the construction's guarantees at `q` with slack `δ/2`
(a cut of value at least `1/2 + q/9 - δ/2` when `Gm` is a unique game with `Yes (1/2)`, all cuts
at most `1/2 + koGoodThreshold q + δ/2` when it is a unique game with `No (koGamma q / 2)`), and
the corresponding guarantees at the real `ε` with slack `δ`.

The proof takes `q - ε ≤ δ / (2 · koSoundnessConst)` and transfers the soundness bound with
`koGoodThreshold_sub_le`. -/
theorem exists_bundledNegProbOp_rat_diagFree {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    {δ : ℝ} (hδ : 0 < δ) (Gm : DKKMS.WeightedBundledGame) :
    ∃ (q : ℚ) (H : BundledNegProbOp),
      0 < q ∧ (q : ℝ) ≤ 1 / 100 ∧ eps ≤ (q : ℝ) ∧
      (∀ a, H.op.A a a = 0) ∧
      -- `H` is the construction run at the rational parameter `q`, with slack `δ/2`
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + (q : ℝ) / 9 - δ / 2 ≤ H.op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma (q : ℝ) / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold (q : ℝ) + δ / 2) ∧
      -- the guarantees at the original real parameter `eps`
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 9 - δ ≤ H.op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ) := by
  have hC := koSoundnessConst_pos
  have hθ : 0 < δ / (2 * koSoundnessConst) := by positivity
  obtain ⟨q, hqpos, hq100, hqge, hqle⟩ := exists_rat_eps_approx heps heps' hθ
  have hqR : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le heps hqge
  obtain ⟨H, hdiag, hyes, hno⟩ :=
    exists_bundledNegProbOp_weighted_diagFree_approx hqR hq100 (by positivity : (0:ℝ) < δ / 2) Gm
  refine ⟨q, H, hqpos, hq100, hqge, hdiag, hyes, hno, ?_, ?_⟩
  · intro h
    obtain ⟨t, ht⟩ := hyes h
    exact ⟨t, by linarith⟩
  · intro h t
    have hgam : koGamma eps / 2 ≤ koGamma (q : ℝ) / 2 := by
      have := koGamma_mono heps hqge hq100
      linarith
    have h' : Gm.IsUniqueGame ∧ Gm.No (koGamma (q : ℝ) / 2) :=
      ⟨h.1, weighted_no_mono hgam h.2⟩
    have := hno h' t
    have htrans := koGoodThreshold_transfer heps hqge hq100 hqle
    linarith

/-- `exists_bundledNegProbOp_rat_diagFree`, with the vertex count exposed.

Same statement, plus the size bound of `exists_bundledNegProbOp_weighted_diagFree_approx_size`.
The bound is the one for the run at `q` with slack `δ/2`, so `⌈1/δ⌉₊` becomes `⌈2/δ⌉₊`. -/
theorem exists_bundledNegProbOp_rat_diagFree_size {eps : ℝ} (heps : 0 < eps)
    (heps' : eps ≤ 1 / 100) {δ : ℝ} (hδ : 0 < δ) (Gm : DKKMS.WeightedBundledGame) :
    ∃ (q : ℚ) (H : BundledNegProbOp),
      0 < q ∧ (q : ℝ) ≤ 1 / 100 ∧ eps ≤ (q : ℝ) ∧
      (∀ a, H.op.A a a = 0) ∧
      H.n ≤ (Gm.nB + 1) * (2 + ⌈2 / δ⌉₊) * 2 ^ Gm.sA ∧
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + (q : ℝ) / 9 - δ / 2 ≤ H.op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma (q : ℝ) / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold (q : ℝ) + δ / 2) ∧
      ((Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 9 - δ ≤ H.op.cutFraction t) ∧
      ((Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ) := by
  have hC := koSoundnessConst_pos
  have hθ : 0 < δ / (2 * koSoundnessConst) := by positivity
  obtain ⟨q, hqpos, hq100, hqge, hqle⟩ := exists_rat_eps_approx heps heps' hθ
  have hqR : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le heps hqge
  obtain ⟨H, hdiag, hsize, hyes, hno⟩ :=
    exists_bundledNegProbOp_weighted_diagFree_approx_size hqR hq100
      (by positivity : (0:ℝ) < δ / 2) Gm
  have hsize' : H.n ≤ (Gm.nB + 1) * (2 + ⌈2 / δ⌉₊) * 2 ^ Gm.sA := by
    have : (1 : ℝ) / (δ / 2) = 2 / δ := by field_simp
    rwa [this] at hsize
  refine ⟨q, H, hqpos, hq100, hqge, hdiag, hsize', hyes, hno, ?_, ?_⟩
  · intro h
    obtain ⟨t, ht⟩ := hyes h
    exact ⟨t, by linarith⟩
  · intro h t
    have hgam : koGamma eps / 2 ≤ koGamma (q : ℝ) / 2 := by
      have := koGamma_mono heps hqge hq100
      linarith
    have h' : Gm.IsUniqueGame ∧ Gm.No (koGamma (q : ℝ) / 2) :=
      ⟨h.1, weighted_no_mono hgam h.2⟩
    have := hno h' t
    have htrans := koGoodThreshold_transfer heps hqge hq100 hqle
    linarith

end

end UniqueGames.KhotODonnell
