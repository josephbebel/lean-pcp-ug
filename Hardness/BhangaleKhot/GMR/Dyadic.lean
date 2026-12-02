import Hardness.BhangaleKhot.GMR.MaxAcyclic

/-!
# GMR08 Lemma 5.2 / Corollary 5.4: the dyadic multiscale DAG and the shift distribution

References are to Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard* (GMR08).
This file builds the gadget used in `Hardness.BhangaleKhot.GMR.Gadget` to prove
`Hardness.BhangaleKhot.Poly.Apps.MAS.GMRGadgetExistsQ` (hence
`Hardness.BhangaleKhot.MaxAcyclic.GMRGadgetExists`): for every `η > 0` and `t > 0`, for every large
enough `m`, there is a weighted DAG `H` on `[m]` with rational weights, a distribution `𝒟` on
orderings `[m] → [m]` with uniform marginals orienting every edge forwards with probability
`≥ 1 - η`, and `Val_t(H) ≤ ½ + η`. The two main results here are `valT_dyadic_le` (the value
bound) and `shift_forward` (the forward probability under the shift distribution).

## The construction (a dyadic variant of Charikar–Makarychev–Makarychev)

GMR08 (Lemma 5.3) take the sine-kernel DAG of Charikar–Makarychev–Makarychev (CMM07), whose cut
norm is `O(1/log n)` of its mass, and combine it with CMM's Theorem 3.1.  We use instead a
**dyadic multiscale DAG** whose small cut norm has an elementary proof (Haar/Bessel), and only
need the crude consequence that a `t`-ordering gains at most `t²` cut norms.

Let `n = 2^K`.  At every level `k < K` and every dyadic block `[2j·2^k, (2j+2)·2^k)` put an edge
of weight `2^{-k}` from every vertex of the left half to every vertex of the right half
(`rawR`).  Every level carries mass `2^{K-1}`, so the total is `W = K 2^K / 2`.  For `x, y` with
values in `[0,1]` and block sums `S_k` (`bsum`), with Haar differences
`d_k(j) = S_k(2j) - S_k(2j+1)`:

* `Φ(x,y) - Φ(y,x) = Σ_k Σ_j (S_k^x(2j) S_k^y(2j+1) - S_k^y(2j) S_k^x(2j+1)) / 2^k`, and each term
  is at most `|d^x_k(j)| + |d^y_k(j)|` (`term_bound`);
* Bessel: `Σ_{k,j} d_k(j)² / 2^{k+1} ≤ Σ_a x_a² ≤ 2^K` (telescoping, `bessel`);
* hence (AM–GM with a free parameter `λ`) `Σ_{k,j} |d_k(j)| ≤ λ 2^K/2 + K 2^K/(2λ)`.

A `t`-ordering's advantage `fwd - bwd` is a sum over the `≤ t²` ordered pairs of classes of such
antisymmetric forms, so `Val_t(H) - ½ ≤ t² (λ/K + 1/λ)`, which is `≤ η` for `λ = 4t²/η` and
`K ≥ 16 t⁴/η²`.

`H` lives on the first `2^K` vertices of `[m]`, `m ≥ 2^K/η`, the rest isolated.  `𝒟` is the
uniform distribution on the `m` cyclic shifts `u ↦ u + s` (as in GMR08 Corollary 5.4): marginals
are uniform, and an edge `a → b` (`a < b < 2^K`) is reversed only for the `b - a < 2^K ≤ η m`
shifts that wrap `b` but not `a`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.GMR

open Finset

/-! ## Dyadic block sums -/

section Dyadic

variable {m : ℕ}

/-- The dyadic block sum `S_k(i) = Σ_{a / 2^k = i} x_a`. -/
def bsum (x : Fin m → ℝ) (k i : ℕ) : ℝ :=
  ∑ a : Fin m, if (a : ℕ) / 2 ^ k = i then x a else 0

/-- The Haar difference `d_k(j) = S_k(2j) - S_k(2j+1)`. -/
def hdif (x : Fin m → ℝ) (k j : ℕ) : ℝ := bsum x k (2 * j) - bsum x k (2 * j + 1)

theorem bsum_succ (x : Fin m → ℝ) (k i : ℕ) :
    bsum x (k + 1) i = bsum x k (2 * i) + bsum x k (2 * i + 1) := by
  unfold bsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (a : ℕ) / 2 ^ (k + 1) = (a : ℕ) / 2 ^ k / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h]
  generalize (a : ℕ) / 2 ^ k = q
  by_cases h1 : q = 2 * i
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; ring
  · by_cases h2 : q = 2 * i + 1
    · rw [if_pos (by omega), if_neg h1, if_pos h2]; ring
    · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring

/-- At most `2^k` points of `Fin m` lie in a dyadic block of level `k`. -/
theorem card_block_le (k i : ℕ) :
    (univ.filter fun a : Fin m => (a : ℕ) / 2 ^ k = i).card ≤ 2 ^ k := by
  have h := Finset.card_le_card_of_injOn (fun a : Fin m => (a : ℕ) % 2 ^ k)
    (s := univ.filter fun a : Fin m => (a : ℕ) / 2 ^ k = i) (t := range (2 ^ k))
    (fun a _ => by simpa using Nat.mod_lt _ (Nat.two_pow_pos k)) (by
      intro a ha b hb hab
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      apply Fin.ext
      rw [← Nat.div_add_mod (a : ℕ) (2 ^ k), ← Nat.div_add_mod (b : ℕ) (2 ^ k), ha, hb]
      simp only at hab
      rw [hab])
  simpa using h

/-- A dyadic block of level `k` lying inside `[0, m)` has exactly `2^k` points. -/
theorem card_block_eq {k i : ℕ} (hi : (i + 1) * 2 ^ k ≤ m) :
    (univ.filter fun a : Fin m => (a : ℕ) / 2 ^ k = i).card = 2 ^ k := by
  refine le_antisymm (card_block_le k i) ?_
  have hpos : 0 < 2 ^ k := by positivity
  have h := Finset.card_le_card_of_injOn
    (fun r : ℕ => (⟨(i * 2 ^ k + r) % m, Nat.mod_lt _ (by nlinarith)⟩ : Fin m))
    (s := range (2 ^ k)) (t := univ.filter fun a : Fin m => (a : ℕ) / 2 ^ k = i)
    (by
      intro r hr
      simp only [coe_range, Set.mem_Iio] at hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      have hlt : i * 2 ^ k + r < m := by nlinarith
      rw [Nat.mod_eq_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hr, Nat.zero_add])
    (by
      intro r hr s hs hrs
      simp only [coe_range, Set.mem_Iio] at hr hs
      have h1 : i * 2 ^ k + r < m := by nlinarith
      have h2 : i * 2 ^ k + s < m := by nlinarith
      have := congrArg Fin.val hrs
      simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
      omega)
  simpa using h

theorem bsum_nonneg {x : Fin m → ℝ} (hx0 : ∀ a, 0 ≤ x a) (k i : ℕ) : 0 ≤ bsum x k i :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hx0]

theorem bsum_le {x : Fin m → ℝ} (hx1 : ∀ a, x a ≤ 1) (k i : ℕ) : bsum x k i ≤ 2 ^ k := by
  unfold bsum
  calc (∑ a : Fin m, if (a : ℕ) / 2 ^ k = i then x a else 0)
      ≤ ∑ a : Fin m, if (a : ℕ) / 2 ^ k = i then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> simp [hx1]
    _ = ((univ.filter fun a : Fin m => (a : ℕ) / 2 ^ k = i).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ 2 ^ k := by exact_mod_cast card_block_le k i

theorem bsum_one {k i : ℕ} (hi : (i + 1) * 2 ^ k ≤ m) :
    bsum (fun _ : Fin m => (1 : ℝ)) k i = 2 ^ k := by
  unfold bsum
  rw [Finset.sum_boole, card_block_eq hi]
  push_cast; rfl

/-- `Σ_{i < 2N} f i = Σ_{j < N} (f (2j) + f (2j+1))`. -/
theorem sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2 * N), f i = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- The level energy `E_k = Σ_{i < 2^{K-k}} S_k(i)² / 2^k`. -/
def lev (x : Fin m → ℝ) (K k : ℕ) : ℝ :=
  ∑ i ∈ range (2 ^ (K - k)), bsum x k i ^ 2 / 2 ^ k

theorem lev_step (x : Fin m → ℝ) {K k : ℕ} (hk : k < K) :
    lev x K k = lev x K (k + 1) +
      ∑ j ∈ range (2 ^ (K - (k + 1))), hdif x k j ^ 2 / 2 ^ (k + 1) := by
  unfold lev hdif
  have hK : 2 ^ (K - k) = 2 * 2 ^ (K - (k + 1)) := by
    rw [show K - k = K - (k + 1) + 1 by omega, pow_succ, mul_comm]
  rw [hK, sum_range_two_mul (fun i => bsum x k i ^ 2 / 2 ^ k), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bsum_succ, pow_succ]
  field_simp
  ring

/-- **Bessel's inequality for the dyadic Haar system.** -/
theorem bessel {x : Fin m → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) (K : ℕ) :
    ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))), hdif x k j ^ 2 / 2 ^ (k + 1)
      ≤ 2 ^ K := by
  have htel : ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))), hdif x k j ^ 2 / 2 ^ (k + 1)
      = ∑ k ∈ range K, (lev x K k - lev x K (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [lev_step x (Finset.mem_range.1 hk)]; ring
  rw [htel, Finset.sum_range_sub']
  have h0 : lev x K 0 ≤ 2 ^ K := by
    unfold lev
    calc ∑ i ∈ range (2 ^ (K - 0)), bsum x 0 i ^ 2 / 2 ^ 0
        ≤ ∑ i ∈ range (2 ^ (K - 0)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := bsum_le hx1 0 i
          have h2 := bsum_nonneg hx0 0 i
          simp only [pow_zero, div_one] at h1 ⊢
          nlinarith
      _ = 2 ^ K := by simp
  have hK : 0 ≤ lev x K K :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- AM–GM: `|d| ≤ λ d² / (2c) + c / (2λ)`. -/
theorem abs_le_amgm (d : ℝ) {c l : ℝ} (hc : 0 < c) (hl : 0 < l) :
    |d| ≤ l * d ^ 2 / (2 * c) + c / (2 * l) := by
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity), ← sq_abs d]
  nlinarith [sq_nonneg (l * |d| - c), abs_nonneg d]

/-- **The Haar `ℓ¹` bound**: `Σ_{k,j} |d_k(j)| ≤ λ 2^K / 2 + K 2^K / (2λ)`. -/
theorem sum_abs_hdif_le {x : Fin m → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) (K : ℕ)
    {l : ℝ} (hl : 0 < l) :
    ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))), |hdif x k j|
      ≤ l * 2 ^ K / 2 + K * 2 ^ K / (2 * l) := by
  calc ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))), |hdif x k j|
      ≤ ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))),
          (l * hdif x k j ^ 2 / (2 * 2 ^ (k + 1)) + 2 ^ (k + 1) / (2 * l)) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
          abs_le_amgm _ (by positivity) hl
    _ = l / 2 * (∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))),
          hdif x k j ^ 2 / 2 ^ (k + 1)) + ∑ k ∈ range K, (2 : ℝ) ^ K / (2 * l) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, card_range,
          nsmul_eq_mul]
        have hpow : (2 : ℝ) ^ (K - (k + 1)) * 2 ^ (k + 1) = 2 ^ K := by
          rw [← pow_add]; congr 1; omega
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
        · push_cast
          rw [← hpow]
          field_simp
    _ ≤ l / 2 * 2 ^ K + ∑ k ∈ range K, (2 : ℝ) ^ K / (2 * l) := by
        gcongr
        exact bessel hx0 hx1 K
    _ = l * 2 ^ K / 2 + K * 2 ^ K / (2 * l) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
        ring

/-- `|l r' - l' r| / c ≤ |l - r| + |l' - r'|` for `l, r, l', r' ∈ [0, c]`. -/
theorem term_bound {l r l' r' c : ℝ} (hc : 0 < c) (hl : 0 ≤ l) (hl1 : l ≤ c) (hr : 0 ≤ r)
    (hr1 : r ≤ c) (hl' : 0 ≤ l') (hl1' : l' ≤ c) (hr' : 0 ≤ r') (hr1' : r' ≤ c) :
    |l * r' - l' * r| / c ≤ |l - r| + |l' - r'| := by
  rw [div_le_iff₀ hc]
  have e : l * r' - l' * r = ((l - r) * (l' + r') - (l + r) * (l' - r')) / 2 := by ring
  rw [e, abs_div, abs_two]
  have h1 : |(l - r) * (l' + r') - (l + r) * (l' - r')|
      ≤ |l - r| * (l' + r') + (l + r) * |l' - r'| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ l' + r'),
      abs_of_nonneg (by linarith : 0 ≤ l + r)]
  have h2 : |l - r| * (l' + r') ≤ |l - r| * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : (l + r) * |l' - r'| ≤ (2 * c) * |l' - r'| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

end Dyadic

/-! ## The dyadic multiscale DAG -/

section Kernel

/-- The raw dyadic kernel: weight `2^{-k}` from the left half to the right half of every dyadic
block `[2j·2^k, (2j+2)·2^k)` of level `k < K`. -/
def rawR (K a b : ℕ) : ℝ :=
  ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))),
    if a / 2 ^ k = 2 * j ∧ b / 2 ^ k = 2 * j + 1 then 1 / 2 ^ k else 0

/-- The raw dyadic kernel, in `ℚ`. -/
def rawQ (K a b : ℕ) : ℚ :=
  ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))),
    if a / 2 ^ k = 2 * j ∧ b / 2 ^ k = 2 * j + 1 then 1 / 2 ^ k else 0

theorem rawQ_cast (K a b : ℕ) : ((rawQ K a b : ℚ) : ℝ) = rawR K a b := by
  unfold rawQ rawR
  push_cast
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem rawR_nonneg (K a b : ℕ) : 0 ≤ rawR K a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem rawQ_nonneg (K a b : ℕ) : 0 ≤ rawQ K a b := by
  have := rawR_nonneg K a b
  rw [← rawQ_cast] at this
  exact_mod_cast this

/-- A positive kernel entry goes forwards and stays below `2^K`. -/
theorem lt_of_rawR_pos {K a b : ℕ} (h : 0 < rawR K a b) : a < b ∧ b < 2 ^ K := by
  by_contra hne
  apply lt_irrefl (0 : ℝ)
  convert h using 1
  symm
  unfold rawR
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
  rw [if_neg]
  rintro ⟨ha, hb⟩
  apply hne
  have hk1 := Finset.mem_range.1 hk
  have hj1 := Finset.mem_range.1 hj
  refine ⟨?_, ?_⟩
  · by_contra hba
    have : b / 2 ^ k ≤ a / 2 ^ k := Nat.div_le_div_right (by omega)
    omega
  · have hlt : b / 2 ^ k < 2 ^ (K - k) := by
      rw [show K - k = K - (k + 1) + 1 by omega, pow_succ]; omega
    have := (Nat.div_lt_iff_lt_mul (by positivity)).1 hlt
    rwa [← pow_add, show K - k + k = K by omega] at this

variable {m : ℕ}

/-- The bilinear form `Φ(x, y) = Σ_{a,b} raw(a,b) x_a y_b`. -/
def bform (K : ℕ) (x y : Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, rawR K a b * x a * y b

/-- Reorder a four-fold sum. -/
theorem sum_comm4 {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (v : γ → Finset δ) (G : α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ k ∈ u, ∑ j ∈ v k, G a b k j
      = ∑ k ∈ u, ∑ j ∈ v k, ∑ a ∈ s, ∑ b ∈ t, G a b k j := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ k ∈ u, ∑ j ∈ v k, G a b k j
      = ∑ a ∈ s, ∑ k ∈ u, ∑ b ∈ t, ∑ j ∈ v k, G a b k j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ s, ∑ k ∈ u, ∑ j ∈ v k, ∑ b ∈ t, G a b k j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k ∈ u, ∑ a ∈ s, ∑ j ∈ v k, ∑ b ∈ t, G a b k j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- `Φ` in terms of the block sums. -/
theorem bform_eq (K : ℕ) (x y : Fin m → ℝ) :
    bform K x y = ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))),
      bsum x k (2 * j) * bsum y k (2 * j + 1) / 2 ^ k := by
  unfold bform rawR bsum
  simp only [Finset.sum_mul]
  rw [sum_comm4]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : (a : ℕ) / 2 ^ k = 2 * j <;> by_cases h2 : (b : ℕ) / 2 ^ k = 2 * j + 1 <;>
    simp [h1, h2] <;> ring

/-- **The cut-norm bound**: for `x, y ∈ [0,1]^m`, `|Φ(x,y) - Φ(y,x)| ≤ λ 2^K + K 2^K / λ`. -/
theorem abs_bform_sub_le {x y : Fin m → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1)
    (hy0 : ∀ a, 0 ≤ y a) (hy1 : ∀ a, y a ≤ 1) (K : ℕ) {l : ℝ} (hl : 0 < l) :
    |bform K x y - bform K y x| ≤ l * 2 ^ K + K * 2 ^ K / l := by
  rw [bform_eq, bform_eq, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ range K, (∑ j ∈ range (2 ^ (K - (k + 1))),
          bsum x k (2 * j) * bsum y k (2 * j + 1) / 2 ^ k -
        ∑ j ∈ range (2 ^ (K - (k + 1))), bsum y k (2 * j) * bsum x k (2 * j + 1) / 2 ^ k)|
      ≤ ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))), (|hdif x k j| + |hdif y k j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
        unfold hdif
        exact term_bound (by positivity) (bsum_nonneg hx0 _ _) (bsum_le hx1 _ _)
          (bsum_nonneg hx0 _ _) (bsum_le hx1 _ _) (bsum_nonneg hy0 _ _) (bsum_le hy1 _ _)
          (bsum_nonneg hy0 _ _) (bsum_le hy1 _ _)
    _ = (∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))), |hdif x k j|) +
        ∑ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))), |hdif y k j| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
    _ ≤ (l * 2 ^ K / 2 + K * 2 ^ K / (2 * l)) + (l * 2 ^ K / 2 + K * 2 ^ K / (2 * l)) :=
        add_le_add (sum_abs_hdif_le hx0 hx1 K hl) (sum_abs_hdif_le hy0 hy1 K hl)
    _ = l * 2 ^ K + K * 2 ^ K / l := by field_simp; ring

/-- **The total mass** `Φ(1,1) = K 2^K / 2` (for `2^K ≤ m`). -/
theorem bform_one {K : ℕ} (hK : 2 ^ K ≤ m) :
    bform K (fun _ : Fin m => (1 : ℝ)) (fun _ => 1) = K * 2 ^ K / 2 := by
  rw [bform_eq]
  have hlev : ∀ k ∈ range K, ∑ j ∈ range (2 ^ (K - (k + 1))),
      bsum (fun _ : Fin m => (1 : ℝ)) k (2 * j) * bsum (fun _ : Fin m => (1 : ℝ)) k (2 * j + 1)
        / 2 ^ k = 2 ^ K / 2 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hpow : (2 : ℕ) ^ (K - (k + 1)) * 2 ^ (k + 1) = 2 ^ K := by
      rw [← pow_add]; congr 1; omega
    have hj : ∀ j ∈ range (2 ^ (K - (k + 1))),
        bsum (fun _ : Fin m => (1 : ℝ)) k (2 * j) * bsum (fun _ : Fin m => (1 : ℝ)) k (2 * j + 1)
          / 2 ^ k = 2 ^ k := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hb : (2 * j + 1 + 1) * 2 ^ k ≤ m := by
        refine le_trans ?_ hK
        rw [← hpow, pow_succ]
        nlinarith [pow_pos (show 0 < 2 by norm_num) k]
      rw [bsum_one (le_trans (by nlinarith [pow_pos (show 0 < 2 by norm_num) k]) hb),
        bsum_one hb]
      field_simp
    rw [Finset.sum_congr rfl hj, Finset.sum_const, card_range, nsmul_eq_mul]
    have : ((2 ^ (K - (k + 1)) : ℕ) : ℝ) * 2 ^ (k + 1) = 2 ^ K := by exact_mod_cast hpow
    rw [pow_succ] at this
    push_cast at this ⊢
    linarith
  rw [Finset.sum_congr rfl hlev, Finset.sum_const, card_range, nsmul_eq_mul]
  ring

end Kernel

/-! ## Value of `t`-orderings -/

section Value

open BhangaleKhot.MaxAcyclic

variable {V Ed : Type*} [Fintype Ed]

/-- `Pr[O b < O a]`: the backward mass of an ordering. -/
def bwdMass (H : WDigraph V Ed) {α : Type*} [LinearOrder α] (O : V → α) : ℝ :=
  ∑ e, H.weight e * if O (H.tgt e) < O (H.src e) then 1 else 0

/-- `Val_t(O) = ½ + ½ (fwd - bwd)`. -/
theorem valOrd_eq (H : WDigraph V Ed) {t : ℕ} (O : V → Fin t) :
    H.valOrd O = 1 / 2 + (H.fwdMass O - bwdMass H O) / 2 := by
  have htot : H.fwdMass O + H.tieMass O + bwdMass H O = 1 := by
    rw [← H.weight_total]
    unfold WDigraph.fwdMass WDigraph.tieMass bwdMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases lt_trichotomy (O (H.src e)) (O (H.tgt e)) with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  unfold WDigraph.valOrd
  linarith

end Value

section Graph

open BhangaleKhot.MaxAcyclic

variable {m : ℕ}

/-- **The dyadic DAG on `Fin m`**, normalized by its total mass `K 2^K / 2`. -/
def dyadicGraph (K : ℕ) (hK : 2 ^ K ≤ m) (hK1 : 0 < K) : WDigraph (Fin m) (Fin m × Fin m) where
  weight p := rawR K p.1 p.2 / (K * 2 ^ K / 2)
  src := Prod.fst
  tgt := Prod.snd
  weight_nonneg p := div_nonneg (rawR_nonneg _ _ _) (by positivity)
  weight_total := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    have h := bform_one (m := m) hK
    unfold bform at h
    simp only [mul_one] at h
    rw [h, div_self]
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    positivity

/-- **`Val_t` of the dyadic DAG**: every `t`-ordering has value `≤ ½ + t² (λ/K + 1/λ)`. -/
theorem valOrd_dyadic_le (K : ℕ) (hK : 2 ^ K ≤ m) (hK1 : 0 < K) {t : ℕ} (O : Fin m → Fin t)
    {l : ℝ} (hl : 0 < l) :
    (dyadicGraph K hK hK1).valOrd O ≤ 1 / 2 + (t : ℝ) ^ 2 * (l / K + 1 / l) := by
  classical
  set W : ℝ := K * 2 ^ K / 2 with hW
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hWpos : 0 < W := by positivity
  let ind : Fin t → Fin m → ℝ := fun α a => if O a = α then 1 else 0
  have hind0 : ∀ α a, 0 ≤ ind α a := fun α a => by simp only [ind]; split_ifs <;> norm_num
  have hind1 : ∀ α a, ind α a ≤ 1 := fun α a => by simp only [ind]; split_ifs <;> norm_num
  -- the advantage as a sum of antisymmetric forms
  have key : (dyadicGraph K hK hK1).fwdMass O - bwdMass (dyadicGraph K hK hK1) O
      = (∑ α : Fin t, ∑ β : Fin t, (if α < β then (1 : ℝ) else 0) *
          (bform K (ind α) (ind β) - bform K (ind β) (ind α))) / W := by
    have hpt : ∀ a b : Fin m, rawR K a b / W * (if O a < O b then 1 else 0) -
        rawR K a b / W * (if O b < O a then 1 else 0)
        = (∑ α : Fin t, ∑ β : Fin t, (if α < β then (1 : ℝ) else 0) *
            (rawR K a b * ind α a * ind β b - rawR K a b * ind β a * ind α b)) / W := by
      intro a b
      rw [ite_lt_eq_sum (O a) (O b), ite_lt_eq_sum (O b) (O a), ← mul_sub, div_mul_eq_mul_div,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [ind]
      ring
    have h1 : (dyadicGraph K hK hK1).fwdMass O - bwdMass (dyadicGraph K hK hK1) O
        = ∑ a : Fin m, ∑ b : Fin m, (rawR K a b / W * (if O a < O b then 1 else 0) -
          rawR K a b / W * (if O b < O a then 1 else 0)) := by
      unfold WDigraph.fwdMass bwdMass dyadicGraph
      rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    rw [h1]
    simp only [hpt, ← Finset.sum_div]
    congr 1
    rw [sum_comm4]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    unfold bform
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hbound : ∀ α β : Fin t, |(if α < β then (1 : ℝ) else 0) *
      (bform K (ind α) (ind β) - bform K (ind β) (ind α))| ≤ l * 2 ^ K + K * 2 ^ K / l := by
    intro α β
    rw [abs_mul]
    have h := abs_bform_sub_le (hind0 α) (hind1 α) (hind0 β) (hind1 β) K hl
    have h1 : |(if α < β then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    calc _ ≤ 1 * |bform K (ind α) (ind β) - bform K (ind β) (ind α)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h
  have hsum : (∑ α : Fin t, ∑ β : Fin t, (if α < β then (1 : ℝ) else 0) *
      (bform K (ind α) (ind β) - bform K (ind β) (ind α)))
        ≤ (t : ℝ) ^ 2 * (l * 2 ^ K + K * 2 ^ K / l) := by
    calc _ ≤ ∑ α : Fin t, ∑ β : Fin t, (l * 2 ^ K + K * 2 ^ K / l) :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
            (le_abs_self _).trans (hbound α β)
      _ = _ := by simp [Finset.sum_const, card_univ, Fintype.card_fin, sq]; ring
  rw [valOrd_eq, key]
  have : (t : ℝ) ^ 2 * (l * 2 ^ K + K * 2 ^ K / l) / W = 2 * ((t : ℝ) ^ 2 * (l / K + 1 / l)) := by
    rw [hW]; field_simp
  have h2 := div_le_div_of_nonneg_right hsum hWpos.le
  rw [this] at h2
  linarith

/-- **`Val_t(H) ≤ ½ + η`** for every `WDigraph` with the weights, sources and targets of the
dyadic DAG, provided `t² (λ/K + 1/λ) ≤ η`. -/
theorem valT_dyadic_le (K : ℕ) (hK : 2 ^ K ≤ m) (hK1 : 0 < K) {t : ℕ} (ht : 0 < t) {l η : ℝ}
    (hl : 0 < l) (hval : (t : ℝ) ^ 2 * (l / K + 1 / l) ≤ η) (H : WDigraph (Fin m) (Fin m × Fin m))
    (hw : H.weight = fun p => rawR K p.1 p.2 / (K * 2 ^ K / 2)) (hs : H.src = Prod.fst)
    (htg : H.tgt = Prod.snd) : H.valT t ≤ 1 / 2 + η := by
  haveI : Nonempty (Fin m → Fin t) := ⟨fun _ => ⟨0, ht⟩⟩
  refine ciSup_le fun O => ?_
  have h := valOrd_dyadic_le (m := m) K hK hK1 O hl
  have heq : H.valOrd O = (dyadicGraph K hK hK1).valOrd O := by
    unfold WDigraph.valOrd WDigraph.fwdMass WDigraph.tieMass
    rw [hw, hs, htg]
    rfl
  rw [heq]
  linarith

end Graph

/-! ## The shift distribution -/

section Shift

variable {m : ℕ}

/-- The cyclic shift `u ↦ u + s`. -/
def shift [NeZero m] (s : Fin m) : Fin m → Fin m := fun u => u + s

/-- The shift distribution: uniform over the `m` cyclic shifts. -/
def shiftW [NeZero m] (O : Fin m → Fin m) : ℚ :=
  1 / m * ∑ s : Fin m, if O = shift s then 1 else 0

theorem shiftW_nonneg [NeZero m] (O : Fin m → Fin m) : 0 ≤ shiftW O :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- Expectation under the shift distribution. -/
theorem sum_shiftW_mul [NeZero m] {R : Type*} [Field R] [CharZero R]
    (f : (Fin m → Fin m) → R) :
    ∑ O, (shiftW O : R) * f O = 1 / m * ∑ s : Fin m, f (shift s) := by
  have h : ∀ O, (shiftW O : R) * f O = 1 / m * ∑ s : Fin m, (if O = shift s then f O else 0) := by
    intro O
    unfold shiftW
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq']
  simp

theorem shiftW_total [NeZero m] : ∑ O : Fin m → Fin m, shiftW O = 1 := by
  have h := sum_shiftW_mul (R := ℚ) (m := m) (fun _ => 1)
  simp only [Rat.cast_id, mul_one, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h]
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  field_simp

theorem shiftW_uniform [NeZero m] (u i : Fin m) :
    ∑ O : Fin m → Fin m, shiftW O * (if O u = i then 1 else 0) = 1 / m := by
  have h := sum_shiftW_mul (R := ℚ) (m := m) (fun O => if O u = i then (1 : ℚ) else 0)
  simp only [Rat.cast_id] at h
  rw [h]
  have : ∑ s : Fin m, (if shift s u = i then (1 : ℚ) else 0) = 1 := by
    have he : ∀ s : Fin m, (shift s u = i) ↔ s = i - u := by
      intro s
      simp only [shift]
      constructor
      · intro h; rw [← h]; abel
      · intro h; rw [h]; abel
    simp only [he, Finset.sum_ite_eq', mem_univ, if_true]
  rw [this, mul_one]

/-- An edge `a → b` with `a < b` is oriented forwards by every shift except those wrapping `b`
but not `a`. -/
theorem shift_lt_of [NeZero m] {a b s : Fin m} (hab : a < b)
    (h : ¬ (m ≤ (b : ℕ) + s ∧ (a : ℕ) + s < m)) : shift s a < shift s b := by
  simp only [shift, Fin.lt_def, Fin.val_add]
  rw [Fin.lt_def] at hab
  have hb := b.2
  have hs := s.2
  by_cases hbs : (b : ℕ) + s < m
  · rw [Nat.mod_eq_of_lt hbs, Nat.mod_eq_of_lt (by omega)]; omega
  · have has : m ≤ (a : ℕ) + s := by omega
    rw [Nat.mod_eq_sub_mod (show m ≤ (b : ℕ) + s by omega), Nat.mod_eq_sub_mod has,
      Nat.mod_eq_of_lt (show (b : ℕ) + s - m < m by omega),
      Nat.mod_eq_of_lt (show (a : ℕ) + s - m < m by omega)]
    omega

theorem card_wrap_le (a b : Fin m) (hab : a < b) :
    (univ.filter fun s : Fin m => m ≤ (b : ℕ) + s ∧ (a : ℕ) + s < m).card ≤ b - a := by
  have h := Finset.card_le_card_of_injOn (fun s : Fin m => (s : ℕ))
    (s := univ.filter fun s : Fin m => m ≤ (b : ℕ) + s ∧ (a : ℕ) + s < m)
    (t := Finset.Ico (m - b) (m - a))
    (fun s hs => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs
      simp only [coe_Ico, Set.mem_Ico]
      omega)
    (fun s _ s' _ h => Fin.ext h)
  simp only [Nat.card_Ico] at h
  have := b.2
  omega

/-- **Forward probability under the shift distribution**: `≥ 1 - (b - a)/m`. -/
theorem shift_forward [NeZero m] {a b : Fin m} (hab : a < b) :
    1 - ((b : ℝ) - a) / m ≤ ∑ O, (shiftW O : ℝ) * (if O a < O b then 1 else 0) := by
  classical
  rw [sum_shiftW_mul (R := ℝ)]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hle : ∑ s : Fin m, (1 - (if m ≤ (b : ℕ) + s ∧ (a : ℕ) + s < m then (1 : ℝ) else 0))
      ≤ ∑ s : Fin m, (if shift s a < shift s b then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : m ≤ (b : ℕ) + s ∧ (a : ℕ) + s < m
    · simp only [h, and_self, if_true, sub_self]; split_ifs <;> norm_num
    · rw [if_neg h, if_pos (shift_lt_of hab h)]; norm_num
  rw [Finset.sum_sub_distrib, Finset.sum_boole] at hle
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  have hc := card_wrap_le a b hab
  have hc' : ((univ.filter fun s : Fin m => m ≤ (b : ℕ) + s ∧ (a : ℕ) + s < m).card : ℝ)
      ≤ (b : ℝ) - a := by
    have h1 : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by
      rw [Nat.cast_sub (le_of_lt (Fin.lt_def.1 hab))]
    rw [← h1]; exact_mod_cast hc
  calc 1 - ((b : ℝ) - a) / m = 1 / m * (m - ((b : ℝ) - a)) := by field_simp
    _ ≤ 1 / m * ∑ s : Fin m, (if shift s a < shift s b then (1 : ℝ) else 0) := by
        gcongr
        linarith
end Shift

end Hardness.BhangaleKhot.GMR
