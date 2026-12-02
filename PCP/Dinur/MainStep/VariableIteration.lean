import Mathlib

/-!
# Variable-parameter gap-amplification iteration

The quasi-linear iteration for Dinur's gap amplification, as abstract recurrences.

`PCP.Dinur.Theorem_1_2_explicit` / `amplifySchedule` (`PCP.Dinur.GapReduction`) iterate
with fixed parameters: every round applies the same per-round blowup constant `C` and the
same doubling amplification, for `k = Θ(log |G|)` rounds.  That gives a size blowup
`C ^ k = C ^ Θ(log n)`, which is `poly(n)` and cannot reach the quasi-linear
`n · 2^{O(log log n)}` size bound of the short-PCP construction.

Here we prove the **variable-parameter** analogue as abstract `ℝ`/`ℕ` recurrences: the
per-round blowups `C i`, amplifications `a i`, sizes `s i` and gaps `g i` are all allowed to
vary with the round index `i`.  The graph-level main step only has to provide, for each `i`,
the two inequalities

* `s (i+1) ≤ C i · s i`  (per-round size blowup), and
* `min (a i · g i) γ ≤ g (i+1)`  (Dinur's `min(a·gap, γ)` recurrence shape, `γ` the target
  constant gap ceiling),

and this file turns them into:

* a product size bound `iterated_size_le : s k ≤ (∏_{i<k} C i) · s 0`, and its `B`-uniform
  corollary `iterated_size_le_of_rounds_le : s k ≤ B ^ m · s 0` for `k ≤ m` when every
  `C i ≤ B`;
* a product gap bound `iterated_gap_ge : min ((∏_{i<k} a i) · g 0) γ ≤ g k`, and its `2^k`
  corollary `iterated_gap_ge_two_pow`;
* a round count `rounds_to_constant : k = O(log n)` sufficient to reach the constant gap
  ceiling `γ` from a `1/n` start gap (using `Nat.log` only, no real logarithms); and
* the assembled `variable_iteration_master`: from a `1/polylog n` start gap, `∃ k = O(log log n)`
  rounds reach `γ ≤ g k` with size blowup `B ^ {O(log log n)} · s 0 = 2^{O(log log n)} · s 0`.

Everything here is recurrence arithmetic; there is no graph content.
-/

namespace PCP.Dinur
section
namespace VariableIteration

noncomputable section

/-! ## Size side: the product blowup bound -/

/-- **Iterated size bound.** If each round blows the size up by at most the factor `C i`
(`s (i+1) ≤ C i · s i`) and every factor is nonnegative, then after `k` rounds the size is at
most `(∏_{i<k} C i) · s 0`. -/
theorem iterated_size_le {s C : ℕ → ℝ}
    (hs : ∀ i, s (i + 1) ≤ C i * s i) (hC : ∀ i, 0 ≤ C i) :
    ∀ k, s k ≤ (∏ i ∈ Finset.range k, C i) * s 0
  | 0 => by simp
  | k + 1 => by
      have ih := iterated_size_le hs hC k
      rw [Finset.prod_range_succ]
      calc s (k + 1) ≤ C k * s k := hs k
        _ ≤ C k * ((∏ i ∈ Finset.range k, C i) * s 0) :=
            mul_le_mul_of_nonneg_left ih (hC k)
        _ = (∏ i ∈ Finset.range k, C i) * C k * s 0 := by ring

/-- The product of per-round blowups, each `≤ B`, is at most `B ^ k`. -/
theorem prod_C_le_pow {C : ℕ → ℝ} {B : ℝ}
    (hC : ∀ i, 0 ≤ C i) (hCB : ∀ i, C i ≤ B) (k : ℕ) :
    (∏ i ∈ Finset.range k, C i) ≤ B ^ k := by
  calc (∏ i ∈ Finset.range k, C i)
      ≤ ∏ _i ∈ Finset.range k, B :=
        Finset.prod_le_prod₀ (fun i _ => hC i) (fun i _ => hCB i)
    _ = B ^ k := by rw [Finset.prod_const, Finset.card_range]

/-- **`B`-uniform iterated size bound.** If every per-round blowup is `≤ B` with `1 ≤ B`, the
start size is nonnegative, and the number of rounds `k` is at most `m`, then
`s k ≤ B ^ m · s 0`. With `m = O(log log n)` this is the bound `s k ≤ B ^ {O(log log n)} · s 0`. -/
theorem iterated_size_le_of_rounds_le {s C : ℕ → ℝ} {B : ℝ}
    (hs : ∀ i, s (i + 1) ≤ C i * s i) (hC : ∀ i, 0 ≤ C i) (hCB : ∀ i, C i ≤ B)
    (hB : 1 ≤ B) (hs0 : 0 ≤ s 0) {k m : ℕ} (hkm : k ≤ m) :
    s k ≤ B ^ m * s 0 := by
  have h1 : s k ≤ (∏ i ∈ Finset.range k, C i) * s 0 := iterated_size_le hs hC k
  have h2 : (∏ i ∈ Finset.range k, C i) ≤ B ^ k := prod_C_le_pow hC hCB k
  have h3 : B ^ k ≤ B ^ m := pow_le_pow_right₀ hB hkm
  calc s k ≤ (∏ i ∈ Finset.range k, C i) * s 0 := h1
    _ ≤ B ^ k * s 0 := mul_le_mul_of_nonneg_right h2 hs0
    _ ≤ B ^ m * s 0 := mul_le_mul_of_nonneg_right h3 hs0

/-! ## Gap side: the product amplification bound -/

/-- **Per-round `min`-amplification step.** The fixed doubling step `amplify_doubling_step` with
a variable factor `t ≥ 1`: if `min x γ ≤ y` and `min (t · y) γ ≤ z`, then
`min (t · x) γ ≤ z`, provided `0 ≤ γ` and `1 ≤ t`. -/
theorem gap_amp_step {γ t x y z : ℝ}
    (hγ : 0 ≤ γ) (ht : 1 ≤ t) (hIH : min x γ ≤ y) (hstep : min (t * y) γ ≤ z) :
    min (t * x) γ ≤ z := by
  refine le_trans ?_ hstep
  have ht0 : (0 : ℝ) ≤ t := le_trans zero_le_one ht
  apply le_min
  · -- `min (t·x) γ ≤ t·y`
    have hmono : min (t * x) (t * γ) ≤ t * y := by
      rw [← mul_min_of_nonneg _ _ ht0]
      exact mul_le_mul_of_nonneg_left hIH ht0
    refine le_trans ?_ hmono
    apply le_min
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (le_mul_of_one_le_left hγ ht)
  · exact min_le_right _ _

/-- **Iterated gap bound.** With the per-round recurrence `min (a i · g i) γ ≤ g (i+1)` and every
amplification `1 ≤ a i`, after `k` rounds `min ((∏_{i<k} a i) · g 0) γ ≤ g k`.  This is the
general product form; the `2^k` corollary is `iterated_gap_ge_two_pow`. -/
theorem iterated_gap_ge {g a : ℕ → ℝ} {γ : ℝ}
    (hgrow : ∀ i, min (a i * g i) γ ≤ g (i + 1)) (ha : ∀ i, 1 ≤ a i) (hγ : 0 ≤ γ) :
    ∀ k, min ((∏ i ∈ Finset.range k, a i) * g 0) γ ≤ g k
  | 0 => by
      simp only [Finset.prod_range_zero, one_mul]
      exact min_le_left _ _
  | k + 1 => by
      have ih := iterated_gap_ge hgrow ha hγ k
      rw [Finset.prod_range_succ]
      have hcomm : (∏ i ∈ Finset.range k, a i) * a k * g 0
          = a k * ((∏ i ∈ Finset.range k, a i) * g 0) := by ring
      rw [hcomm]
      exact gap_amp_step hγ (ha k) ih (hgrow k)

/-- **`2^k` gap corollary.** When every amplification is `≥ 2` and the start gap is nonnegative,
after `k` rounds `min (2^k · g 0) γ ≤ g k`. -/
theorem iterated_gap_ge_two_pow {g a : ℕ → ℝ} {γ : ℝ}
    (hgrow : ∀ i, min (a i * g i) γ ≤ g (i + 1)) (ha : ∀ i, 2 ≤ a i)
    (hγ : 0 ≤ γ) (hg0 : 0 ≤ g 0) (k : ℕ) :
    min ((2 : ℝ) ^ k * g 0) γ ≤ g k := by
  have ha1 : ∀ i, 1 ≤ a i := fun i => le_trans one_le_two (ha i)
  have hge := iterated_gap_ge hgrow ha1 hγ k
  have hprod : (2 : ℝ) ^ k ≤ ∏ i ∈ Finset.range k, a i := by
    calc (2 : ℝ) ^ k = ∏ _i ∈ Finset.range k, (2 : ℝ) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, a i :=
            Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => ha i)
  have hmul : (2 : ℝ) ^ k * g 0 ≤ (∏ i ∈ Finset.range k, a i) * g 0 :=
    mul_le_mul_of_nonneg_right hprod hg0
  exact le_trans (min_le_min hmul (le_refl γ)) hge

/-! ## Rounds to reach the constant gap ceiling -/

/-- **Round count to the constant gap ceiling.** From a `1/n` start gap and amplification at
least `2` per round, `k = Nat.log 2 n + 1` rounds reach the ceiling:
`γ ≤ g (Nat.log 2 n + 1)`. Since `n < 2^k` (`Nat.lt_pow_succ_log_self`),
`2^k · g 0 ≥ 2^k / n > 1 ≥ γ`, so the `min` equals `γ`. Only `Nat.log` is used. -/
theorem rounds_to_constant {g a : ℕ → ℝ} {γ : ℝ}
    (hgrow : ∀ i, min (a i * g i) γ ≤ g (i + 1)) (ha : ∀ i, 2 ≤ a i)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hg0 : 0 ≤ g 0)
    (n : ℕ) (hn : 0 < n) (hgstart : 1 / (n : ℝ) ≤ g 0) :
    γ ≤ g (Nat.log 2 n + 1) := by
  set k := Nat.log 2 n + 1 with hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) n
  have hltR : (n : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hlt
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hstep1 : (2 : ℝ) ^ k * (1 / (n : ℝ)) ≤ (2 : ℝ) ^ k * g 0 :=
    mul_le_mul_of_nonneg_left hgstart hpow0
  have hstep2 : (1 : ℝ) < (2 : ℝ) ^ k * (1 / (n : ℝ)) := by
    rw [mul_one_div, lt_div_iff₀ hnpos, one_mul]
    exact hltR
  have hγle : γ ≤ (2 : ℝ) ^ k * g 0 := le_trans hγ1 (le_trans hstep2.le hstep1)
  have hmin := iterated_gap_ge_two_pow hgrow ha hγ0 hg0 k
  rwa [min_eq_right hγle] at hmin

/-! ## Log-log arithmetic -/

/-- **Log-of-power bound.** `Nat.log b (M^p) ≤ p · (Nat.log b M + 1)`.
The `+1` is needed: `Nat.log b (M^p) ≤ p · Nat.log b M` fails in general (e.g.
`b=2, M=3, p=2`: `Nat.log 2 9 = 3 > 2 = 2·Nat.log 2 3`). Proof: `M ≤ b^{L+1}` where
`L = Nat.log b M` (`Nat.lt_pow_succ_log_self`), so `M^p ≤ b^{(L+1)·p}`, and `Nat.log` is
monotone with `Nat.log b (b^e) = e`. -/
theorem nat_log_pow_le (b M p : ℕ) (hb : 1 < b) :
    Nat.log b (M ^ p) ≤ p * (Nat.log b M + 1) := by
  have hM : M ≤ b ^ (Nat.log b M + 1) := Nat.le_of_lt (Nat.lt_pow_succ_log_self hb M)
  have h1 : M ^ p ≤ (b ^ (Nat.log b M + 1)) ^ p := Nat.pow_le_pow_left hM p
  have h2 : (b ^ (Nat.log b M + 1)) ^ p = b ^ ((Nat.log b M + 1) * p) := by
    rw [← pow_mul]
  calc Nat.log b (M ^ p)
      ≤ Nat.log b (b ^ ((Nat.log b M + 1) * p)) := by
        rw [← h2]; exact Nat.log_mono_right h1
    _ = (Nat.log b M + 1) * p := Nat.log_pow hb _
    _ = p * (Nat.log b M + 1) := Nat.mul_comm _ _

/-! ## The assembled master theorem -/

/-- **Variable-parameter iteration master theorem.**

The `n · 2^{O(log log n)}` iteration bound.  Given, for every round `i`, a size blowup
`s (i+1) ≤ C i · s i` (with `0 ≤ C i ≤ B`, `1 ≤ B`) and a gap recurrence
`min (a i · g i) γ ≤ g (i+1)` (with `2 ≤ a i`), a target constant gap `γ ∈ (0,1]`, and a
`1/polylog n = 1/(log₂ n + 2)^p` start gap, there is a round count

  `k ≤ p · (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1 = O(log log n)`

reaching the ceiling `γ ≤ g k` with size blowup

  `s k ≤ B ^ {p · (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1} · s 0 = B ^ {O(log log n)} · s 0`,

which is `2^{O(log log n)} · s 0` since `B` is a constant.  Compare the
`C^{Θ(log n)} = poly` blowup of the fixed-parameter `Theorem_1_2_explicit`.

The exponent bound is `p · (log₂ log₂ n + 1) + 1`, not `p · log₂ log₂ n + 2`:
the latter would require `Nat.log 2 (M^p) ≤ p · Nat.log 2 M + 1`, which is false in general (see
`nat_log_pow_le`). -/
theorem variable_iteration_master {s g C a : ℕ → ℝ} {γ B : ℝ} {n p : ℕ}
    (hs : ∀ i, s (i + 1) ≤ C i * s i)
    (hgrow : ∀ i, min (a i * g i) γ ≤ g (i + 1))
    (ha : ∀ i, 2 ≤ a i)
    (hC : ∀ i, 0 ≤ C i) (hCB : ∀ i, C i ≤ B) (hB : 1 ≤ B)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs0 : 0 ≤ s 0)
    (hgstart : 1 / ((Nat.log 2 n : ℝ) + 2) ^ p ≤ g 0) :
    ∃ k, k ≤ p * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1 ∧
      γ ≤ g k ∧
      s k ≤ B ^ (p * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) * s 0 := by
  set L := Nat.log 2 (Nat.log 2 n + 2) with hL
  set m := p * (L + 1) + 1 with hm
  set N := (Nat.log 2 n + 2) ^ p with hN
  have hg0 : 0 ≤ g 0 := le_trans (by positivity) hgstart
  have hNcast : (N : ℝ) = ((Nat.log 2 n : ℝ) + 2) ^ p := by
    rw [hN]; push_cast; ring
  have hNpos : 0 < N := by rw [hN]; positivity
  have hgstartN : 1 / (N : ℝ) ≤ g 0 := by rw [hNcast]; exact hgstart
  have hgap : γ ≤ g (Nat.log 2 N + 1) :=
    rounds_to_constant hgrow ha hγ0.le hγ1 hg0 N hNpos hgstartN
  have hlog : Nat.log 2 N ≤ p * (L + 1) := by
    rw [hN, hL]
    exact nat_log_pow_le 2 (Nat.log 2 n + 2) p (by norm_num)
  have hround : Nat.log 2 N + 1 ≤ m := by rw [hm]; exact Nat.add_le_add_right hlog 1
  refine ⟨Nat.log 2 N + 1, hround, hgap, ?_⟩
  exact iterated_size_le_of_rounds_le hs hC hCB hB hs0 hround

end

end VariableIteration
end
end PCP.Dinur
