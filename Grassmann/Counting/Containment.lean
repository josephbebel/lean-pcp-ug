import Grassmann.Counting.GrCard
import Probability.Average.Basic

/-!
# `Pr[L ⊆ W] ≤ 2^{-c·ℓ}` for `W` of codimension `c`

The proof of the list-decoding lemma of Dinur–Khot–Kindler–Minzer–Safra (DKKMS, "Towards a proof
of the 2-to-1 Games Conjecture?", Section 3.4) uses this estimate twice without comment.

* In the inclusion–exclusion estimate over the sunflower petals: `Pr[R ⊆ W_i] = 2^{-s(2ℓ-b)}`
  where `R` is the random `(2ℓ-b)`-space and `W_i` has codimension `s` inside `W`. The upper
  bound controls the privatization error `∑_{j≠i} Pr[E_i ∩ E_j]`.
* In the final step: if `g_i` is *not* the restriction of `f_j`, then `g_i` and `f_j` agree
  on `L` only when `L ⊆ ker(g_i - f_j)`, a hyperplane, which happens for at most a `2^{-ℓ}`
  fraction of `L ⊆ W_i`.

Everything reduces to the `grCard` inequality

    2^ℓ · [n-1 choose ℓ]_2  ≤  [n choose ℓ]_2 ,

which this file derives from the incidence recursion `grCard_mul_pow_sub_one` of
`Grassmann.Counting.GrCard` by induction on `ℓ`. The induction step is
`2·(2^{n-1} - 1) ≤ 2^n - 1`, i.e. `2^n - 2 ≤ 2^n - 1`.

The file also proves the reverse bounds (`grCard_le_pow_mul_grCard_sub`, and the sharp
`grCard_le_sharp'` with loss `2`), their forms for subspaces and for zoom windows
`Zoom[Q, W]`, the transfer of densities between a petal and its ambient window, and the
hyperplane case `avg_ker_le`.

The truncated `ℕ` subtraction is harmless throughout: at `n = 0` both `grCard 0 ℓ` and
`grCard (0-1) ℓ = grCard 0 ℓ` vanish for `ℓ ≥ 1`, and the chain degenerates to `0 ≤ 0`.
-/

noncomputable section

namespace Grassmann

open Boolean Boolean

universe u

/-! ## The `grCard` inequality -/

/-- The arithmetic step: `2 · (2^{n-1} - 1) ≤ 2^n - 1`, valid for every `n` including `n = 0`,
where the left side is `0`. -/
theorem two_mul_pow_pred_sub_one_le (n : ℕ) : 2 * (2 ^ (n - 1) - 1) ≤ 2 ^ n - 1 := by
  rcases n with _ | m
  · simp
  · have h : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    simp only [Nat.add_sub_cancel]
    omega

/-- **Passing to a hyperplane costs a factor `2^ℓ`.**  `2^ℓ · [n-1 choose ℓ]_2 ≤ [n choose ℓ]_2`.

By induction on `ℓ`, using the incidence recursion at `(n, ℓ)` and at `(n-1, ℓ)`: after
multiplying both sides by `2^ℓ - 1` the claim becomes

    (2^{n-1} - 1) · (2^ℓ · [n-2 choose ℓ-1])  ≤  (2^n - 1) · [n-1 choose ℓ-1] ,

and the inductive hypothesis bounds the bracket by `2 · [n-1 choose ℓ-1]`. -/
theorem pow_mul_grCard_pred_le (ell : ℕ) :
    ∀ n : ℕ, 2 ^ ell * grCard (n - 1) ell ≤ grCard n ell := by
  induction ell with
  | zero => intro n; simp [grCard_zero]
  | succ e ih =>
      intro n
      set ell := e + 1 with hell
      have he1 : 1 ≤ ell := Nat.le_add_left 1 e
      -- the recursion at `(n, ℓ)` and at `(n-1, ℓ)`
      have hrec := grCard_mul_pow_sub_one n ell he1
      have hrec' := grCard_mul_pow_sub_one (n - 1) ell he1
      have hCpos : 0 < 2 ^ ell - 1 := by
        have : 2 ≤ 2 ^ ell := by
          calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) he1
        omega
      refine Nat.le_of_mul_le_mul_right ?_ hCpos
      -- expand both sides through the recursion
      have hlhs : 2 ^ ell * grCard (n - 1) ell * (2 ^ ell - 1)
          = (2 ^ (n - 1) - 1) * (2 ^ ell * grCard (n - 1 - 1) (ell - 1)) := by
        rw [mul_assoc, hrec']; ring
      -- the inductive hypothesis, applied at `n - 1`
      have hih : 2 ^ ell * grCard (n - 1 - 1) (ell - 1) ≤ 2 * grCard (n - 1) (ell - 1) := by
        have hstep : 2 ^ e * grCard (n - 1 - 1) e ≤ grCard (n - 1) e := ih (n - 1)
        have hexp : (2 : ℕ) ^ ell = 2 * 2 ^ e := by rw [hell, pow_succ]; ring
        have hpred : ell - 1 = e := by omega
        rw [hexp, hpred, mul_assoc]
        exact Nat.mul_le_mul_left 2 hstep
      calc 2 ^ ell * grCard (n - 1) ell * (2 ^ ell - 1)
          = (2 ^ (n - 1) - 1) * (2 ^ ell * grCard (n - 1 - 1) (ell - 1)) := hlhs
        _ ≤ (2 ^ (n - 1) - 1) * (2 * grCard (n - 1) (ell - 1)) := Nat.mul_le_mul_left _ hih
        _ = (2 * (2 ^ (n - 1) - 1)) * grCard (n - 1) (ell - 1) := by ring
        _ ≤ (2 ^ n - 1) * grCard (n - 1) (ell - 1) :=
            Nat.mul_le_mul_right _ (two_mul_pow_pred_sub_one_le n)
        _ = grCard n ell * (2 ^ ell - 1) := hrec.symm

/-- **Passing to codimension `c` costs `2^{cℓ}`.**  Iterating `pow_mul_grCard_pred_le`. -/
theorem pow_mul_grCard_sub_le (ell : ℕ) :
    ∀ c n : ℕ, 2 ^ (c * ell) * grCard (n - c) ell ≤ grCard n ell := by
  intro c
  induction c with
  | zero => intro n; simp
  | succ d ih =>
      intro n
      have hexp : (d + 1) * ell = ell + d * ell := by ring
      have hsub : n - (d + 1) = n - 1 - d := by omega
      calc 2 ^ ((d + 1) * ell) * grCard (n - (d + 1)) ell
          = 2 ^ ell * (2 ^ (d * ell) * grCard (n - 1 - d) ell) := by
            rw [hexp, hsub, pow_add, mul_assoc]
        _ ≤ 2 ^ ell * grCard (n - 1) ell := Nat.mul_le_mul_left _ (ih (n - 1))
        _ ≤ grCard n ell := pow_mul_grCard_pred_le ell n

/-! ## The reverse inequality

The inclusion–exclusion estimate of the list-decoding lemma cannot use `avg_below_le` alone.
Applying Jensen to `E_{L''}[q_i(L'')²]` at the top level gives `Pr[S_i] ≥ (Pr[L ⊆ W_i]·τ)²`,
which is smaller than the paper's `2^{-s(2ℓ-b)}τ²` by a factor `2^{sb}`. The estimate has to be
run *conditioned* on the flag's bottom `L'' ⊆ W_i`, and that needs `Pr[L ⊆ W_i]` bounded from
below as well.

Both bounds come from the *dual* incidence identity

    [n choose k]₂ · (2^{n-k} - 1)  =  (2^n - 1) · [n-1 choose k]₂ ,

which counts incident pairs `(L, H)` with `L ≤ H`, `dim L = k`, `H` a hyperplane: every `k`-space
lies in `2^{n-k} - 1` hyperplanes, every hyperplane contains `[n-1 choose k]₂` of them, and there
are `2^n - 1` hyperplanes. It is derived below from the primal recursion by induction on `k`.

It gives the ratio exactly, `[n-1 choose k]₂ / [n choose k]₂ = (2^{n-k} - 1)/(2^n - 1)`, hence
both `2^{-k}` above and `2^{-(k+1)}` below. Iterating to codimension `c` loses `2^c`; since `c`
is bounded by the constant `r` of the list-decoding lemma, that is absorbed into the statement's
`τ^{exp(r)}`.
-/

/-- **The dual incidence identity.**  Derived from `grCard_mul_pow_sub_one` by induction on `k`:
multiplying through by `2^k - 1` turns the claim at `(n, k)` into the claim at `(n-1, k-1)`. -/
theorem grCard_mul_pow_sub_one_dual (k : ℕ) :
    ∀ n : ℕ, grCard n k * (2 ^ (n - k) - 1) = (2 ^ n - 1) * grCard (n - 1) k := by
  induction k with
  | zero => intro n; simp [grCard_zero]
  | succ k ih =>
      intro n
      have hCpos : 0 < 2 ^ (k + 1) - 1 := by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine Nat.eq_of_mul_eq_mul_right hCpos ?_
      have h1 := grCard_mul_pow_sub_one n (k + 1) (by omega)
      have h2 := grCard_mul_pow_sub_one (n - 1) (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h1 h2
      have hih := ih (n - 1)
      have hidx : n - 1 - k = n - (k + 1) := by omega
      rw [hidx] at hih
      calc grCard n (k + 1) * (2 ^ (n - (k + 1)) - 1) * (2 ^ (k + 1) - 1)
          = grCard n (k + 1) * (2 ^ (k + 1) - 1) * (2 ^ (n - (k + 1)) - 1) := by ring
        _ = (2 ^ n - 1) * grCard (n - 1) k * (2 ^ (n - (k + 1)) - 1) := by rw [h1]
        _ = (2 ^ n - 1) * (grCard (n - 1) k * (2 ^ (n - (k + 1)) - 1)) := by ring
        _ = (2 ^ n - 1) * ((2 ^ (n - 1) - 1) * grCard (n - 1 - 1) k) := by rw [hih]
        _ = (2 ^ n - 1) * (grCard (n - 1) (k + 1) * (2 ^ (k + 1) - 1)) := by rw [h2]
        _ = (2 ^ n - 1) * grCard (n - 1) (k + 1) * (2 ^ (k + 1) - 1) := by ring

/-- The arithmetic behind the reverse step: `2^n - 1 ≤ 2^{k+1}·(2^{n-k} - 1)` for `k + 1 ≤ n`.
The right side is `2^{n+1} - 2^{k+1}`, and `2^{k+1} ≤ 2^n + 1`. -/
theorem pow_sub_one_le_pow_mul (n k : ℕ) (h : k + 1 ≤ n) :
    2 ^ n - 1 ≤ 2 ^ (k + 1) * (2 ^ (n - k) - 1) := by
  have hsplit : 2 ^ (k + 1) * 2 ^ (n - k) = 2 * 2 ^ n := by
    rw [← pow_add]
    have : k + 1 + (n - k) = n + 1 := by omega
    rw [this, pow_succ]
    ring
  have hexp : 2 ^ (k + 1) * (2 ^ (n - k) - 1)
      = 2 ^ (k + 1) * 2 ^ (n - k) - 2 ^ (k + 1) := by
    rw [Nat.mul_sub, mul_one]
  have hle : (2 : ℕ) ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  omega

/-- **Passing to a hyperplane costs at most `2^{k+1}`.**  The reverse of
`pow_mul_grCard_pred_le`, with the extra factor `2` that the exact ratio
`(2^{n-k} - 1)/(2^n - 1)` carries. -/
theorem grCard_le_pow_mul_grCard_pred {n k : ℕ} (h : k + 1 ≤ n) :
    grCard n k ≤ 2 ^ (k + 1) * grCard (n - 1) k := by
  have hd := grCard_mul_pow_sub_one_dual k n
  have hpos : 0 < 2 ^ (n - k) - 1 := by
    have : 2 ≤ 2 ^ (n - k) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [hd]
  calc (2 ^ n - 1) * grCard (n - 1) k
      ≤ (2 ^ (k + 1) * (2 ^ (n - k) - 1)) * grCard (n - 1) k :=
        Nat.mul_le_mul_right _ (pow_sub_one_le_pow_mul n k h)
    _ = 2 ^ (k + 1) * grCard (n - 1) k * (2 ^ (n - k) - 1) := by ring

/-- **Passing to codimension `c` costs at most `2^{c(k+1)}`.** -/
theorem grCard_le_pow_mul_grCard_sub (k : ℕ) :
    ∀ c n : ℕ, c + k ≤ n → grCard n k ≤ 2 ^ (c * (k + 1)) * grCard (n - c) k := by
  intro c
  induction c with
  | zero => intro n _; simp
  | succ d ih =>
      intro n hn
      have hsub : n - 1 - d = n - (d + 1) := by omega
      calc grCard n k
          ≤ 2 ^ (k + 1) * grCard (n - 1) k := grCard_le_pow_mul_grCard_pred (by omega)
        _ ≤ 2 ^ (k + 1) * (2 ^ (d * (k + 1)) * grCard (n - 1 - d) k) :=
            Nat.mul_le_mul_left _ (ih (n - 1) (by omega))
        _ = 2 ^ ((d + 1) * (k + 1)) * grCard (n - (d + 1)) k := by
            rw [hsub, ← mul_assoc, ← pow_add]
            congr 2
            ring

/-! ## Towards the exact ratio

`grCard_le_pow_mul_grCard_pred` costs `2^{k+1}` per hyperplane where the truth is
`2^k·(1 + O(2^{k-n}))`, and iterating that factor `2` loses a factor `2^c` in the constants of
the list-decoding lemma. The two ingredients of the sharp version are below.

The first is exact: multiplying the dual incidence identity by `2^k` turns `2^{n-k} - 1` into
`2^n - 2^k`, so the per-step ratio is `2^k·(2^n-1)/(2^n-2^k)`.
-/

/-- **The per-step ratio, exactly.**
`[n choose k]₂·(2^n - 2^k) = 2^k·(2^n - 1)·[n-1 choose k]₂`. -/
theorem grCard_mul_pow_sub_pow (n k : ℕ) (hk : k ≤ n) :
    grCard n k * (2 ^ n - 2 ^ k) = 2 ^ k * ((2 ^ n - 1) * grCard (n - 1) k) := by
  have hsplit : 2 ^ k * (2 ^ (n - k) - 1) = 2 ^ n - 2 ^ k := by
    rw [Nat.mul_sub, mul_one, ← pow_add]
    congr 2
    omega
  calc grCard n k * (2 ^ n - 2 ^ k)
      = grCard n k * (2 ^ (n - k) - 1) * 2 ^ k := by rw [← hsplit]; ring
    _ = (2 ^ n - 1) * grCard (n - 1) k * 2 ^ k := by rw [grCard_mul_pow_sub_one_dual k n]
    _ = 2 ^ k * ((2 ^ n - 1) * grCard (n - 1) k) := by ring

/-- **The iteration cost.**  `(1+x)^c ≤ 1 + 2cx` whenever `2cx ≤ 1`, so `c` steps each losing a
factor `1 + 2^{-ℓ}` cost at most `1 + 2c·2^{-ℓ} ≤ 2`.

By induction: the step needs `2cx² ≤ x`, i.e. exactly the hypothesis. -/
theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) :
    ∀ c : ℕ, 2 * c * x ≤ 1 → (1 + x) ^ c ≤ 1 + 2 * c * x := by
  intro c
  induction c with
  | zero => intro _; norm_num
  | succ n ih =>
      intro hcx
      have hn : 2 * (n : ℝ) * x ≤ 1 := by push_cast at hcx ⊢; nlinarith
      have hstep := ih hn
      have hnn : (0 : ℝ) ≤ 1 + x := by linarith
      calc (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := by rw [pow_succ]
        _ ≤ (1 + 2 * (n : ℝ) * x) * (1 + x) :=
            mul_le_mul_of_nonneg_right hstep hnn
        _ ≤ 1 + 2 * ((n + 1 : ℕ) : ℝ) * x := by push_cast; nlinarith [hn, hx]

/-- **The per-step bound, sharp.**  `[n choose k]₂ ≤ 2^k·(1 + 2^{k+1}/2^n)·[n-1 choose k]₂` —
the excess over `2^k` is `O(2^{k-n})`, not the factor `2` of
`grCard_le_pow_mul_grCard_pred`. -/
theorem grCard_step_le (n k : ℕ) (hk : k + 1 ≤ n) :
    (grCard n k : ℝ) ≤ 2 ^ k * (1 + 2 ^ (k + 1) / 2 ^ n) * grCard (n - 1) k := by
  have hkn : (2 : ℕ) ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hid := grCard_mul_pow_sub_pow n k (by omega)
  have hcast : (grCard n k : ℝ) * ((2 : ℝ) ^ n - 2 ^ k)
      = 2 ^ k * (((2 : ℝ) ^ n - 1) * grCard (n - 1) k) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hid
    push_cast [Nat.cast_sub hkn, Nat.cast_sub (Nat.one_le_two_pow (n := n))] at this
    linarith [this]
  -- the denominator is positive, and the ratio is at most `1 + 2^{k+1}/2^n`
  have hden : (0 : ℝ) < (2 : ℝ) ^ n - 2 ^ k := by
    have h1 : (2 : ℝ) ^ k < 2 ^ n := by
      refine pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnn : (0 : ℝ) ≤ (grCard (n - 1) k : ℝ) := by positivity
  have hkey : ((2 : ℝ) ^ n - 1) * 2 ^ n ≤ (1 + 2 ^ (k + 1) / 2 ^ n) * (2 ^ n - 2 ^ k) * 2 ^ n := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hexp : (2 : ℝ) ^ (2 * k + 1) ≤ 2 ^ (n + k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have e1 : (2 : ℝ) ^ (2 * k + 1) = 2 * (2 ^ k * 2 ^ k) := by
      rw [pow_succ, ← pow_add]
      ring_nf
    have e2 : (2 : ℝ) ^ (n + k) = 2 ^ n * 2 ^ k := by rw [pow_add]
    rw [e1, e2] at hexp
    have e3 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [e3]
    field_simp
    nlinarith [hexp, hpow, pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have hratio : ((2 : ℝ) ^ n - 1) ≤ (1 + 2 ^ (k + 1) / 2 ^ n) * (2 ^ n - 2 ^ k) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith [hkey, hpow]
  refine le_of_mul_le_mul_right ?_ hden
  calc (grCard n k : ℝ) * ((2 : ℝ) ^ n - 2 ^ k)
      = 2 ^ k * (((2 : ℝ) ^ n - 1) * grCard (n - 1) k) := hcast
    _ ≤ 2 ^ k * ((1 + 2 ^ (k + 1) / 2 ^ n) * ((2 : ℝ) ^ n - 2 ^ k) * grCard (n - 1) k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [hratio, hnn]
    _ = 2 ^ k * (1 + 2 ^ (k + 1) / 2 ^ n) * grCard (n - 1) k * ((2 : ℝ) ^ n - 2 ^ k) := by
        ring

/-- **The iteration.**  `c` applications of `grCard_step_le`, each losing at most `1 + x`. -/
theorem grCard_le_iter (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ c n : ℕ, k + c ≤ n → (∀ j, j < c → (2 : ℝ) ^ (k + 1) / 2 ^ (n - j) ≤ x) →
      (grCard n k : ℝ) ≤ 2 ^ (c * k) * (1 + x) ^ c * grCard (n - c) k := by
  intro c
  induction c with
  | zero => intro n _ _; simp
  | succ d ih =>
      intro n hn hb
      have hstep := grCard_step_le n k (by omega)
      have hfirst : (1 : ℝ) + 2 ^ (k + 1) / 2 ^ n ≤ 1 + x := by
        have h0 := hb 0 (by omega)
        rw [Nat.sub_zero] at h0
        linarith
      have hih := ih (n - 1) (by omega) (fun j hj => by
        have := hb (j + 1) (by omega)
        have hidx : n - 1 - j = n - (j + 1) := by omega
        rw [hidx]
        exact this)
      have hnn : (0 : ℝ) ≤ (grCard (n - 1) k : ℝ) := by positivity
      have hsub : n - 1 - d = n - (d + 1) := by omega
      rw [hsub] at hih
      calc (grCard n k : ℝ)
          ≤ 2 ^ k * (1 + 2 ^ (k + 1) / 2 ^ n) * grCard (n - 1) k := hstep
        _ ≤ 2 ^ k * (1 + x) * grCard (n - 1) k := by
            refine mul_le_mul_of_nonneg_right ?_ hnn
            exact mul_le_mul_of_nonneg_left hfirst (by positivity)
        _ ≤ 2 ^ k * (1 + x) * (2 ^ (d * k) * (1 + x) ^ d * grCard (n - (d + 1)) k) := by
            refine mul_le_mul_of_nonneg_left hih (by positivity)
        _ = 2 ^ ((d + 1) * k) * (1 + x) ^ (d + 1) * grCard (n - (d + 1)) k := by
            rw [show (d + 1) * k = k + d * k from by ring, pow_add, pow_succ]
            ring

/-- **The sharp codimension-`c` bound.**  `grCard_le_iter` with the largest per-step loss,
`x = 2^{k+1}/2^{n-c+1}`. -/
theorem grCard_le_sharp (n k c : ℕ) (hn : k + c ≤ n) :
    (grCard n k : ℝ)
      ≤ 2 ^ (c * k) * (1 + 2 ^ (k + 1) / 2 ^ (n - c + 1)) ^ c * grCard (n - c) k := by
  refine grCard_le_iter k (by positivity) c n hn fun j hj => ?_
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **The sharp codimension-`c` bound, with the loss collapsed to `2`.**  If
`2c · 2^{k+1}/2^{n-c+1} ≤ 1` then `[n choose k]₂ ≤ 2 · 2^{ck} · [n-c choose k]₂`. The hypothesis
holds when `n ≥ 2ℓ + r`, `k ≤ ℓ`, `c ≤ r` and `ℓ` is large. -/
theorem grCard_le_sharp' (n k c : ℕ) (hn : k + c ≤ n)
    (hsmall : 2 * (c : ℝ) * ((2 : ℝ) ^ (k + 1) / 2 ^ (n - c + 1)) ≤ 1) :
    (grCard n k : ℝ) ≤ 2 * 2 ^ (c * k) * grCard (n - c) k := by
  refine le_trans (grCard_le_sharp n k c hn) ?_
  have hx : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) / 2 ^ (n - c + 1) := by positivity
  have hp := one_add_pow_le hx c hsmall
  have h2 : (1 + (2 : ℝ) ^ (k + 1) / 2 ^ (n - c + 1)) ^ c ≤ 2 := by linarith
  have hnn : (0 : ℝ) ≤ (grCard (n - c) k : ℝ) := by positivity
  calc 2 ^ (c * k) * (1 + (2 : ℝ) ^ (k + 1) / 2 ^ (n - c + 1)) ^ c * grCard (n - c) k
      ≤ 2 ^ (c * k) * 2 * grCard (n - c) k := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * 2 ^ (c * k) * grCard (n - c) k := by ring

/-! ## The subspace form -/

section Below

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

omit [Finite V] in
/-- The `ℓ`-spaces of `V` sitting inside `W` number `[dim W choose ℓ]_2`. -/
theorem card_below_eq_grCard (W : Submodule F2 V) (ell : ℕ) :
    Nat.card {L : GrVertex ell V // (L : Submodule F2 V) ≤ W}
      = grCard (Module.finrank F2 W) ell := by
  rw [Nat.card_congr (grVertexBelowEquiv W ell).symm]
  exact card_grVertex_eq_grCard rfl

omit [Finite V] in
/-- **`2^{cℓ} · #{L ⊆ W} ≤ #Gr(V,ℓ)`** when `W` has codimension `c`.

This is the cleared-denominator form; `density_below_le` is the probability statement. -/
theorem pow_mul_card_below_le {W : Submodule F2 V} {c n : ℕ}
    (hn : Module.finrank F2 V = n) (hW : Module.finrank F2 W + c = n) :
    2 ^ (c * ell) * Nat.card {L : GrVertex ell V // (L : Submodule F2 V) ≤ W}
      ≤ Nat.card (GrVertex ell V) := by
  rw [card_below_eq_grCard, card_grVertex_eq_grCard hn]
  have hfr : Module.finrank F2 W = n - c := by omega
  rw [hfr]
  exact pow_mul_grCard_sub_le ell c n

/-! ## The probability form -/

open Boolean
open Classical in
/-- **`Pr_{L ∈ Gr(V,ℓ)}[L ⊆ W] ≤ 2^{-cℓ}`** for `W` of codimension `c`.

Stated as a uniform average of the indicator. Degenerate cases are covered: for `ℓ > dim V` the
Grassmannian is empty and `Probability.avg` is `0`. -/
theorem avg_below_le {W : Submodule F2 V} {c n : ℕ}
    (hn : Module.finrank F2 V = n) (hW : Module.finrank F2 W + c = n) :
    Probability.avg (fun L : GrVertex ell V => if (L : Submodule F2 V) ≤ W then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ (c * ell) := by
  classical
  have hcount := pow_mul_card_below_le (ell := ell) hn hW
  rw [Nat.card_eq_fintype_card (α := {L : GrVertex ell V // (L : Submodule F2 V) ≤ W}),
    Fintype.card_subtype, Nat.card_eq_fintype_card] at hcount
  have hsum : (∑ L : GrVertex ell V, if (L : Submodule F2 V) ≤ W then (1 : ℝ) else 0)
      = ((Finset.univ.filter fun L : GrVertex ell V => (L : Submodule F2 V) ≤ W).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [Probability.avg, hsum]
  rcases Nat.eq_zero_or_pos (Fintype.card (GrVertex ell V)) with h0 | hpos
  · rw [h0]
    simp
  · rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by positivity)]
    have := (Nat.cast_le (α := ℝ)).2 hcount
    push_cast at this
    linarith

end Below

/-! ## The relative form: containment inside a zoom window

The list-decoding lemma needs the estimate *inside* `Zoom[L'', W]`, not inside `Gr(V,ℓ)`:
conditioned on the flag's bottom `L''`, the top `L` is uniform in the window, and the event is
`L ⊆ W_i`. Passing to the quotient `W/L''` would turn this back into `avg_below_le`; here the
`grCard` inequality is applied directly through `card_zoom_eq_grCard`.
-/

section ZoomBelow

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell q c : ℕ}

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- Inside a zoom window with top `W`, the `ℓ`-spaces contained in `U ≤ W` are exactly the
smaller window `Zoom[Q,U]`. -/
theorem filter_zoom_below (Q U W : Submodule F2 V) (hUW : U ≤ W) (ell : ℕ) :
    ((zoom ell Q W).filter fun L : GrVertex ell V => (L : Submodule F2 V) ≤ U)
      = zoom ell Q U := by
  classical
  ext L
  simp only [Finset.mem_filter, mem_zoom]
  constructor
  · rintro ⟨⟨hQL, -⟩, hLU⟩
    exact ⟨hQL, hLU⟩
  · rintro ⟨hQL, hLU⟩
    exact ⟨⟨hQL, le_trans hLU hUW⟩, hLU⟩

/-- **`2^{c(ℓ-q)} · |Zoom[Q,U]| ≤ |Zoom[Q,W]|`** when `U` has codimension `c` in `W`.

The window correspondence turns both sides into `grCard` at the *same* pair of arguments shifted
by `q`, and `pow_mul_grCard_sub_le` applies verbatim. -/
theorem pow_mul_card_zoom_below_le {Q U W : Submodule F2 V} (hQU : Q ≤ U) (hUW : U ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W) :
    2 ^ (c * (ell - q)) * (zoom ell Q U).card ≤ (zoom ell Q W).card := by
  have hqU : q ≤ Module.finrank F2 U := by
    have := Submodule.finrank_mono hQU
    omega
  rw [card_zoom_eq_grCard hQU hQ hq, card_zoom_eq_grCard (le_trans hQU hUW) hQ hq]
  have hshift : Module.finrank F2 U - q = (Module.finrank F2 W - q) - c := by omega
  rw [hshift]
  exact pow_mul_grCard_sub_le (ell - q) c (Module.finrank F2 W - q)

open Boolean
open Classical in
/-- **`Pr_{L ∈ Zoom[Q,W]}[L ⊆ U] ≤ 2^{-c(ℓ-q)}`** for `U` of codimension `c` in `W`.

At `Q = ⊥`, `q = 0` this is `avg_below_le` relativized to `W`.  The empty window is covered:
`Probability.avgOn ∅ = 0`. -/
theorem avgOn_zoom_below_le {Q U W : Submodule F2 V} (hQU : Q ≤ U) (hUW : U ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W) :
    Probability.avgOn (zoom ell Q W) (fun L => if (L : Submodule F2 V) ≤ U then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ (c * (ell - q)) := by
  classical
  have hcount := pow_mul_card_zoom_below_le hQU hUW hQ hq hU
  unfold Probability.avgOn
  by_cases hcard : (zoom ell Q W).card = 0
  · rw [dite_eq_left hcard]
    positivity
  · rw [dite_eq_right hcard, Finset.sum_boole, filter_zoom_below Q U W hUW ell]
    have hpos : (0 : ℝ) < ((zoom ell Q W).card : ℝ) := by
      have : 0 < (zoom ell Q W).card := Nat.pos_of_ne_zero hcard
      exact_mod_cast this
    rw [div_le_div_iff₀ hpos (by positivity)]
    have := (Nat.cast_le (α := ℝ)).2 hcount
    push_cast at this
    linarith

/-- **`|Zoom[Q,W]| ≤ 2^{c(ℓ-q+1)} · |Zoom[Q,U]|`**, the reverse of
`pow_mul_card_zoom_below_le`.  Needs `ℓ ≤ dim U`, without which the smaller window is empty and
no reverse bound can hold. -/
theorem card_zoom_le_pow_mul_card_zoom_below {Q U W : Submodule F2 V} (hQU : Q ≤ U) (hUW : U ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U) :
    (zoom ell Q W).card ≤ 2 ^ (c * (ell - q + 1)) * (zoom ell Q U).card := by
  have hqU : q ≤ Module.finrank F2 U := by
    have := Submodule.finrank_mono hQU
    omega
  rw [card_zoom_eq_grCard hQU hQ hq, card_zoom_eq_grCard (le_trans hQU hUW) hQ hq]
  have hshift : Module.finrank F2 U - q = (Module.finrank F2 W - q) - c := by omega
  rw [hshift]
  exact grCard_le_pow_mul_grCard_sub (ell - q) c (Module.finrank F2 W - q) (by omega)

open Boolean
open Classical in
/-- **`Pr_{L ∈ Zoom[Q,W]}[L ⊆ U] ≥ 2^{-c(ℓ-q+1)}`**, assuming `ℓ ≤ dim U`.

This lets the inclusion–exclusion estimate of the list-decoding lemma be run conditioned on the
flag's bottom: Jensen applied at the top level loses a factor `2^{sb}`, giving a bound
exponentially small in `ℓ` rather than constant. The extra `+1` in the exponent is the `2^c`
slack of the exact ratio `(2^{n-k} - 1)/(2^n - 1)`; since `c ≤ r` it is a constant. -/
theorem le_avgOn_zoom_below {Q U W : Submodule F2 V} (hQU : Q ≤ U) (hUW : U ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U) :
    1 / 2 ^ (c * (ell - q + 1))
      ≤ Probability.avgOn (zoom ell Q W)
          (fun L : GrVertex ell V => if (L : Submodule F2 V) ≤ U then (1 : ℝ) else 0) := by
  classical
  have hcount := card_zoom_le_pow_mul_card_zoom_below hQU hUW hQ hq hU hdim
  have hne : (zoom ell Q W).Nonempty :=
    zoom_nonempty (le_trans hQU hUW) (by rw [hQ]; exact hq) (by omega)
  have hcard : (zoom ell Q W).card ≠ 0 := Finset.card_ne_zero.2 hne
  unfold Probability.avgOn
  rw [dite_eq_right hcard, Finset.sum_boole, filter_zoom_below Q U W hUW ell]
  have hpos : (0 : ℝ) < ((zoom ell Q W).card : ℝ) := by
    have : 0 < (zoom ell Q W).card := Nat.pos_of_ne_zero hcard
    exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) hpos]
  have := (Nat.cast_le (α := ℝ)).2 hcount
  push_cast at this
  linarith

open Boolean
open Classical in
/-- **Transferring an agreement from a petal to its ambient window.**  A property `p` that forces
`L ⊆ U` and holds for a `τ` fraction of `Gr(U,ℓ)` holds for at least a `τ·2^{-c(ℓ+1)}` fraction
of `Gr(W,ℓ)`, where `c` is the codimension of `U` in `W`.

This is the paper's step from "`(g_i, W_i)` occurs in `F` with density `τ`", a statement about
`Gr(W_i,ℓ)`, to the density over `Gr(W,ℓ)` that the inclusion–exclusion estimate takes as input.
The `+1` is the slack of the exact ratio and costs `2^{-c} ≥ 2^{-r}`. -/
theorem le_avgOn_zoom_of_avgOn_below {c : ℕ} {U W : Submodule F2 V} (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U)
    (p : GrVertex ell V → Prop)
    (hp : ∀ L : GrVertex ell V, p L → (L : Submodule F2 V) ≤ U)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
      (fun L : GrVertex ell V => if p L then (1 : ℝ) else 0)) :
    τ / 2 ^ (c * (ell + 1))
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L : GrVertex ell V => if p L then (1 : ℝ) else 0) := by
  classical
  have hsub : zoom ell (⊥ : Submodule F2 V) U ⊆ zoom ell (⊥ : Submodule F2 V) W := by
    intro L hL
    exact mem_zoom.2 ⟨bot_le, le_trans (mem_zoom.1 hL).2 hUW⟩
  have hApos : 0 < (zoom ell (⊥ : Submodule F2 V) U).card :=
    Finset.card_pos.2 (zoom_nonempty bot_le (by simp) hdim)
  have hBpos : 0 < (zoom ell (⊥ : Submodule F2 V) W).card :=
    Finset.card_pos.2 (zoom_nonempty bot_le (by simp) (by omega))
  -- the indicator vanishes off the petal, so the two sums agree
  have hS : ∑ L ∈ zoom ell (⊥ : Submodule F2 V) W, (if p L then (1 : ℝ) else 0)
      = ∑ L ∈ zoom ell (⊥ : Submodule F2 V) U, (if p L then (1 : ℝ) else 0) :=
    (Finset.sum_subset hsub fun L _ hLU =>
      ite_eq_right fun hpL => hLU (mem_zoom.2 ⟨bot_le, hp L hpL⟩)).symm
  have hcount := card_zoom_le_pow_mul_card_zoom_below (ell := ell) (q := 0) (c := c)
    (Q := (⊥ : Submodule F2 V)) bot_le hUW (by simp) (Nat.zero_le _) hU hdim
  rw [Nat.sub_zero] at hcount
  have hAR : (0 : ℝ) < ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ) := by exact_mod_cast hApos
  have hBR : (0 : ℝ) < ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by exact_mod_cast hBpos
  have hBA : ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ)
      ≤ 2 ^ (c * (ell + 1)) * ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ) := by
    exact_mod_cast hcount
  -- unfold both averages
  unfold Probability.avgOn at hτ ⊢
  rw [dite_eq_right (by omega : (zoom ell (⊥ : Submodule F2 V) U).card ≠ 0)] at hτ
  rw [dite_eq_right (by omega : (zoom ell (⊥ : Submodule F2 V) W).card ≠ 0), hS]
  set S := ∑ L ∈ zoom ell (⊥ : Submodule F2 V) U, (if p L then (1 : ℝ) else 0) with hSdef
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun L _ => by positivity
  have hτA : τ * ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ) ≤ S := by
    rw [le_div_iff₀ hAR] at hτ
    linarith
  have hpow : (0 : ℝ) < 2 ^ (c * (ell + 1)) := by positivity
  rw [div_le_div_iff₀ hpow hBR]
  calc τ * ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ)
      ≤ τ * (2 ^ (c * (ell + 1)) * ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hBA hτ0
    _ = 2 ^ (c * (ell + 1)) * (τ * ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ)) := by ring
    _ ≤ 2 ^ (c * (ell + 1)) * S := mul_le_mul_of_nonneg_left hτA (le_of_lt hpow)
    _ = S * 2 ^ (c * (ell + 1)) := by ring

open Boolean
open Classical in
/-- **The reverse transfer: from the window back to the petal.**  A property `p` forcing
`L ⊆ U` that holds on an `x` fraction of `Gr(W,ℓ)` holds on at least a `2^{cℓ}·x` fraction of
`Gr(U,ℓ)`.

This is the converse direction to `le_avgOn_zoom_of_avgOn_below`. In the list-decoding lemma it
turns a mass bound stated over the whole zoom-out into the density over a single petal. -/
theorem le_avgOn_below_of_avgOn {c : ℕ} {U W : Submodule F2 V} (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U)
    (p : GrVertex ell V → Prop)
    (hp : ∀ L : GrVertex ell V, p L → (L : Submodule F2 V) ≤ U)
    {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
      (fun L : GrVertex ell V => if p L then (1 : ℝ) else 0)) :
    2 ^ (c * ell) * x
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
          (fun L : GrVertex ell V => if p L then (1 : ℝ) else 0) := by
  classical
  have hsub : zoom ell (⊥ : Submodule F2 V) U ⊆ zoom ell (⊥ : Submodule F2 V) W := by
    intro L hL
    exact mem_zoom.2 ⟨bot_le, le_trans (mem_zoom.1 hL).2 hUW⟩
  have hApos : 0 < (zoom ell (⊥ : Submodule F2 V) U).card :=
    Finset.card_pos.2 (zoom_nonempty bot_le (by simp) hdim)
  have hBpos : 0 < (zoom ell (⊥ : Submodule F2 V) W).card :=
    Finset.card_pos.2 (zoom_nonempty bot_le (by simp) (by omega))
  have hS : ∑ L ∈ zoom ell (⊥ : Submodule F2 V) W, (if p L then (1 : ℝ) else 0)
      = ∑ L ∈ zoom ell (⊥ : Submodule F2 V) U, (if p L then (1 : ℝ) else 0) :=
    (Finset.sum_subset hsub fun L _ hLU =>
      ite_eq_right fun hpL => hLU (mem_zoom.2 ⟨bot_le, hp L hpL⟩)).symm
  have hcount := pow_mul_card_zoom_below_le (ell := ell) (q := 0) (c := c)
    (Q := (⊥ : Submodule F2 V)) bot_le hUW (by simp) (Nat.zero_le _) hU
  rw [Nat.sub_zero] at hcount
  have hAR : (0 : ℝ) < ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ) := by exact_mod_cast hApos
  have hBR : (0 : ℝ) < ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by exact_mod_cast hBpos
  have hAB : 2 ^ (c * ell) * ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ)
      ≤ ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by exact_mod_cast hcount
  unfold Probability.avgOn at hx ⊢
  rw [dite_eq_right (by omega : (zoom ell (⊥ : Submodule F2 V) W).card ≠ 0), le_div_iff₀ hBR, hS] at hx
  rw [dite_eq_right (by omega : (zoom ell (⊥ : Submodule F2 V) U).card ≠ 0), le_div_iff₀ hAR]
  nlinarith [hx, hAB, hx0]

/-- **The sharp reverse bound in a zoom window.**  `|Zoom[Q,W]| ≤ 2·2^{c(ℓ-q)}·|Zoom[Q,U]|`,
improving the factor `2^{c(ℓ-q+1)}` of `card_zoom_le_pow_mul_card_zoom_below` to an absolute
constant `2`. -/
theorem card_zoom_le_sharp {Q U W : Submodule F2 V} (hQU : Q ≤ U) (hUW : U ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U)
    (hsmall : 2 * (c : ℝ)
      * ((2 : ℝ) ^ (ell - q + 1) / 2 ^ (Module.finrank F2 W - q - c + 1)) ≤ 1) :
    ((zoom ell Q W).card : ℝ) ≤ 2 * 2 ^ (c * (ell - q)) * (zoom ell Q U).card := by
  have hqU : q ≤ Module.finrank F2 U := by
    have := Submodule.finrank_mono hQU
    omega
  rw [card_zoom_eq_grCard hQU hQ hq, card_zoom_eq_grCard (le_trans hQU hUW) hQ hq]
  have hshift : Module.finrank F2 U - q = (Module.finrank F2 W - q) - c := by omega
  rw [hshift]
  exact grCard_le_sharp' (Module.finrank F2 W - q) (ell - q) c (by omega) hsmall

open Boolean
open Classical in
/-- **The sharp petal-to-window transfer.**  `ρ ≥ τ/(2·2^{cℓ})` in place of `τ/2^{c(ℓ+1)}`: the
loss is the absolute constant `2`, independent of the codimension. -/
theorem le_avgOn_zoom_of_avgOn_below_sharp {c : ℕ} {U W : Submodule F2 V} (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U)
    (hsmall : 2 * (c : ℝ)
      * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - c + 1)) ≤ 1)
    (p : GrVertex ell V → Prop)
    (hp : ∀ L : GrVertex ell V, p L → (L : Submodule F2 V) ≤ U)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
      (fun L : GrVertex ell V => if p L then (1 : ℝ) else 0)) :
    τ / (2 * 2 ^ (c * ell))
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L : GrVertex ell V => if p L then (1 : ℝ) else 0) := by
  classical
  have hsub : zoom ell (⊥ : Submodule F2 V) U ⊆ zoom ell (⊥ : Submodule F2 V) W := by
    intro L hL
    exact mem_zoom.2 ⟨bot_le, le_trans (mem_zoom.1 hL).2 hUW⟩
  have hApos : 0 < (zoom ell (⊥ : Submodule F2 V) U).card :=
    Finset.card_pos.2 (zoom_nonempty bot_le (by simp) hdim)
  have hBpos : 0 < (zoom ell (⊥ : Submodule F2 V) W).card :=
    Finset.card_pos.2 (zoom_nonempty bot_le (by simp) (by omega))
  have hS : ∑ L ∈ zoom ell (⊥ : Submodule F2 V) W, (if p L then (1 : ℝ) else 0)
      = ∑ L ∈ zoom ell (⊥ : Submodule F2 V) U, (if p L then (1 : ℝ) else 0) :=
    (Finset.sum_subset hsub fun L _ hLU =>
      ite_eq_right fun hpL => hLU (mem_zoom.2 ⟨bot_le, hp L hpL⟩)).symm
  have hAR : (0 : ℝ) < ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ) := by exact_mod_cast hApos
  have hBR : (0 : ℝ) < ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ) := by exact_mod_cast hBpos
  have hcards := card_zoom_le_sharp (ell := ell) (q := 0) (c := c)
    (Q := (⊥ : Submodule F2 V)) bot_le hUW (by simp) (Nat.zero_le _) hU hdim (by
      simpa using hsmall)
  unfold Probability.avgOn at hτ ⊢
  rw [dite_eq_right (by omega : (zoom ell (⊥ : Submodule F2 V) U).card ≠ 0), le_div_iff₀ hAR] at hτ
  rw [dite_eq_right (by omega : (zoom ell (⊥ : Submodule F2 V) W).card ≠ 0), hS,
    div_le_div_iff₀ (by positivity) hBR]
  calc τ * ((zoom ell (⊥ : Submodule F2 V) W).card : ℝ)
      ≤ τ * (2 * 2 ^ (c * ell) * ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcards hτ0
    _ = 2 * 2 ^ (c * ell) * (τ * ((zoom ell (⊥ : Submodule F2 V) U).card : ℝ)) := by ring
    _ ≤ 2 * 2 ^ (c * ell)
        * (∑ L ∈ zoom ell (⊥ : Submodule F2 V) U, (if p L then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
    _ = (∑ L ∈ zoom ell (⊥ : Submodule F2 V) U, (if p L then (1 : ℝ) else 0))
        * (2 * 2 ^ (c * ell)) := by ring

end ZoomBelow

/-! ## The hyperplane case: two distinct linear functions rarely agree -/

section Hyperplane

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

omit [Finite V] in
/-- A nonzero functional has a hyperplane kernel: `dim (ker u) + 1 = dim V`. -/
theorem _root_.Grassmann.Counting.finrank_ker_add_one {u : V →ₗ[F2] F2} (hu : u ≠ 0) :
    Module.finrank F2 (LinearMap.ker u) + 1 = Module.finrank F2 V := by
  have hne : LinearMap.range u ≠ ⊥ := by
    simpa [LinearMap.range_eq_bot] using hu
  have hle : Module.finrank F2 (LinearMap.range u) ≤ Module.finrank F2 F2 :=
    Submodule.finrank_le _
  have hnz : Module.finrank F2 (LinearMap.range u) ≠ 0 := fun h =>
    hne (Submodule.finrank_eq_zero.1 h)
  have hrk := LinearMap.finrank_range_add_finrank_ker u
  simp only [Module.finrank_self] at hle
  omega

open Boolean
open Classical in
/-- **`Pr_{L ∈ Gr(V,ℓ)}[u|_L = 0] ≤ 2^{-ℓ}`** for `u ≠ 0`.

This is the last step of the DKKMS list-decoding lemma: if `g_i ≠ f_j|_{W_i}` then their
difference is a nonzero functional, so they agree on at most a `2^{-ℓ}` fraction of the
`ℓ`-spaces, and a union bound over the `k` candidates `f_j` beats the `τ²/8` agreement already
established. -/
theorem avg_ker_le {u : V →ₗ[F2] F2} (hu : u ≠ 0) :
    Probability.avg (fun L : GrVertex ell V =>
        if (L : Submodule F2 V) ≤ LinearMap.ker u then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ ell := by
  have h := avg_below_le (ell := ell) (W := LinearMap.ker u) (c := 1)
    (n := Module.finrank F2 V) rfl (Grassmann.Counting.finrank_ker_add_one hu)
  rwa [one_mul] at h

end Hyperplane

end Grassmann
