import UniqueGames.RichGames.Analytic

/-!
# How often is a pull-back imbalanced? (§4.4, Lemma 4.12)

Reference: M. Braverman, S. Khot and D. Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141,
Lemma 4.12.

Lemma 4.12 needs the probability that a pull-back `π⁻¹(x)` fails to be `K`-roughly balanced,
and asserts it is `2^{-Ω(K)}`.  A Chernoff bound is not needed: because `K` is allowed to
depend on the alphabet size `m` (it does anyway: `K = K(m, δ, ζ)`), Chebyshev's inequality is
enough.

The multiplicities of a pull-back are exactly twice the multiplicities of the point it is pulled
back from (`symbolCount_pullback`), so the whole question is about a uniform point of `[m]^n`:
how often is some symbol multiplicity far from `n/m`?  The answer is computed here exactly:

`∑_{x ∈ [m]^n} (#\{i : x_i = s\} - n/m)² = m^n · n (m-1) / m²`   (`sum_sq_symbolCount_sub`),

the variance of a `Binomial(n, 1/m)` times `m^n`, and Chebyshev then gives, uniformly in `n` and
in `π`,

`Pr_x[π⁻¹(x) is not K-roughly balanced] ≤ 4 (m-1) / (K log m)`   (`card_not_isRoughlyBalanced_le`).

The only inputs are two counting facts about the cube `[m]^n`: for one and for two coordinates,
the number of points with prescribed values there is `m^n / m` resp. `m^n / m²`.  They are proved
by overwriting the prescribed coordinates, which is a bijection between the slices.
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators

noncomputable section

variable {m : ℕ} [NeZero m]

/-! ## Counting points of `[m]^N` with prescribed coordinates -/

/-- Overwriting coordinate `i` is a bijection between the slices `{x_i = a}` and `{x_i = b}`. -/
theorem card_filter_coord_eq {N : ℕ} (i : Fin N) (a b : ZMod m) :
    (univ.filter fun x : LongCodePoint m N => x i = a).card
      = (univ.filter fun x : LongCodePoint m N => x i = b).card := by
  classical
  refine Finset.card_bij' (fun x _ => Function.update x i b) (fun x _ => Function.update x i a)
    ?_ ?_ ?_ ?_
  · intro x _
    simp
  · intro x _
    simp
  · intro x hx
    rw [Finset.mem_filter] at hx
    funext j
    by_cases hj : j = i
    · subst hj; simp [hx.2]
    · simp [hj]
  · intro x hx
    rw [Finset.mem_filter] at hx
    funext j
    by_cases hj : j = i
    · subst hj; simp [hx.2]
    · simp [hj]

/-- **One prescribed coordinate.**  `#{x ∈ [m]^N : x_i = a} · m = m^N`. -/
theorem card_filter_coord_mul {N : ℕ} (i : Fin N) (a : ZMod m) :
    (univ.filter fun x : LongCodePoint m N => x i = a).card * m = m ^ N := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun x : LongCodePoint m N => x i) (s := (univ : Finset (LongCodePoint m N)))
    (t := (univ : Finset (ZMod m))) (fun x _ => mem_univ _)
  have hcard : (univ : Finset (LongCodePoint m N)).card = m ^ N := by
    rw [Finset.card_univ, card_longCodePoint]
  have hterm : ∀ b ∈ (univ : Finset (ZMod m)),
      ((univ : Finset (LongCodePoint m N)).filter fun x => x i = b).card
        = (univ.filter fun x : LongCodePoint m N => x i = a).card := fun b _ =>
    card_filter_coord_eq i b a
  rw [hcard, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, mul_comm] at hfib
  exact hfib.symm

/-- Overwriting two distinct coordinates `i ≠ j` is a bijection between the slices
`{x_i = a, x_j = b}` and `{x_i = a', x_j = b'}`. -/
theorem card_filter_coord_pair_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b a' b' : ZMod m) :
    (univ.filter fun x : LongCodePoint m N => x i = a ∧ x j = b).card
      = (univ.filter fun x : LongCodePoint m N => x i = a' ∧ x j = b').card := by
  classical
  refine Finset.card_bij'
    (fun x _ => Function.update (Function.update x i a') j b')
    (fun x _ => Function.update (Function.update x i a) j b) ?_ ?_ ?_ ?_
  · intro x _
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [Function.update_of_ne hij, Function.update_self]
    · rw [Function.update_self]
  · intro x _
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [Function.update_of_ne hij, Function.update_self]
    · rw [Function.update_self]
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, hxi, hxj⟩ := hx
    funext k
    by_cases hk : k = j
    · subst hk; simp [hxj]
    · by_cases hk' : k = i
      · subst hk'; simp [hk, hxi]
      · simp [hk, hk']
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, hxi, hxj⟩ := hx
    funext k
    by_cases hk : k = j
    · subst hk; simp [hxj]
    · by_cases hk' : k = i
      · subst hk'; simp [hk, hxi]
      · simp [hk, hk']

/-- **Two prescribed coordinates.**  `#{x : x_i = a, x_j = b} · m² = m^N` for `i ≠ j`. -/
theorem card_filter_coord_pair_mul {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : ZMod m) :
    (univ.filter fun x : LongCodePoint m N => x i = a ∧ x j = b).card * (m * m) = m ^ N := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun x : LongCodePoint m N => (x i, x j)) (s := (univ : Finset (LongCodePoint m N)))
    (t := (univ : Finset (ZMod m × ZMod m))) (fun x _ => mem_univ _)
  have hcard : (univ : Finset (LongCodePoint m N)).card = m ^ N := by
    rw [Finset.card_univ, card_longCodePoint]
  have hterm : ∀ p ∈ (univ : Finset (ZMod m × ZMod m)),
      ((univ : Finset (LongCodePoint m N)).filter fun x => (x i, x j) = p).card
        = (univ.filter fun x : LongCodePoint m N => x i = a ∧ x j = b).card := by
    intro p _
    have hset : ((univ : Finset (LongCodePoint m N)).filter fun x => (x i, x j) = p)
        = univ.filter fun x : LongCodePoint m N => x i = p.1 ∧ x j = p.2 := by
      ext x
      simp [Prod.ext_iff]
    rw [hset]
    exact card_filter_coord_pair_eq hij p.1 p.2 a b
  rw [hcard, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, smul_eq_mul, mul_comm] at hfib
  exact hfib.symm

/-! ## The first two moments of a symbol multiplicity -/

/-- `∑_x #{i : x_i = s} · m = N · m^N`: the mean multiplicity is `N/m`. -/
theorem sum_symbolCount_mul {N : ℕ} (s : ZMod m) :
    (∑ x : LongCodePoint m N, symbolCount x s) * m = N * m ^ N := by
  classical
  have hswap : ∑ x : LongCodePoint m N, symbolCount x s
      = ∑ i : Fin N, (univ.filter fun x : LongCodePoint m N => x i = s).card := by
    have : ∀ x : LongCodePoint m N, symbolCount x s
        = ∑ i : Fin N, if x i = s then 1 else 0 := fun x => symbolCount_eq_sum x s
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
  rw [hswap, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => card_filter_coord_mul (m := m) (N := N) i s,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `∑_x (#{i : x_i = s})² · m² = N · m^{N+1} + N(N-1) · m^N`: the second moment. -/
theorem sum_sq_symbolCount_mul {N : ℕ} (s : ZMod m) :
    (∑ x : LongCodePoint m N, symbolCount x s ^ 2) * (m * m)
      = N * (m * m ^ N) + N * (N - 1) * m ^ N := by
  classical
  have hsq : ∀ x : LongCodePoint m N, symbolCount x s ^ 2
      = ∑ i : Fin N, ∑ j : Fin N, (if x i = s then 1 else 0) * (if x j = s then 1 else 0) := by
    intro x
    rw [sq, symbolCount_eq_sum x s, Finset.sum_mul_sum]
  have hswap : ∑ x : LongCodePoint m N, symbolCount x s ^ 2
      = ∑ i : Fin N, ∑ j : Fin N,
          (univ.filter fun x : LongCodePoint m N => x i = s ∧ x j = s).card := by
    rw [Finset.sum_congr rfl fun x _ => hsq x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x i = s <;> by_cases h2 : x j = s <;> simp [h1, h2]
  rw [hswap, Finset.sum_mul]
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, (univ.filter fun x : LongCodePoint m N => x i = s ∧ x j = s).card)
          * (m * m)
        = m * m ^ N + (N - 1) * m ^ N := by
    intro i
    rw [Finset.sum_mul]
    have hsplit : ∑ j : Fin N,
        (univ.filter fun x : LongCodePoint m N => x i = s ∧ x j = s).card * (m * m)
        = (univ.filter fun x : LongCodePoint m N => x i = s ∧ x i = s).card * (m * m)
          + ∑ j ∈ univ.erase i,
              (univ.filter fun x : LongCodePoint m N => x i = s ∧ x j = s).card * (m * m) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hsplit]
    have hdiag : (univ.filter fun x : LongCodePoint m N => x i = s ∧ x i = s).card * (m * m)
        = m * m ^ N := by
      have hset : (univ.filter fun x : LongCodePoint m N => x i = s ∧ x i = s)
          = univ.filter fun x : LongCodePoint m N => x i = s := by
        ext x; simp
      rw [hset, ← mul_assoc, card_filter_coord_mul (m := m) (N := N) i s, mul_comm]
    have hoff : ∀ j ∈ univ.erase i,
        (univ.filter fun x : LongCodePoint m N => x i = s ∧ x j = s).card * (m * m) = m ^ N := by
      intro j hj
      exact card_filter_coord_pair_mul (Ne.symm (Finset.ne_of_mem_erase hj)) s s
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-! ## The variance -/

/-- **The exact variance of a symbol multiplicity.**  `∑_x (#{i : x_i = s} - N/m)²` equals
`m^N · N (m-1) / m²`, the `Binomial(N, 1/m)` variance times the number of points. -/
theorem sum_sq_symbolCount_sub {N : ℕ} (s : ZMod m) :
    (∑ x : LongCodePoint m N, ((symbolCount x s : ℝ) - (N : ℝ) / m) ^ 2)
      = (m : ℝ) ^ N * ((N : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * m)) := by
  classical
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have h1 : ((∑ x : LongCodePoint m N, (symbolCount x s : ℝ))) * (m : ℝ)
      = (N : ℝ) * (m : ℝ) ^ N := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (sum_symbolCount_mul (m := m) (N := N) s)
    push_cast at h
    exact h
  have h2 : ((∑ x : LongCodePoint m N, (symbolCount x s : ℝ) ^ 2)) * ((m : ℝ) * m)
      = (N : ℝ) * ((m : ℝ) * (m : ℝ) ^ N) + (N : ℝ) * ((N : ℝ) - 1) * (m : ℝ) ^ N := by
    have hcast := congrArg (fun k : ℕ => (k : ℝ)) (sum_sq_symbolCount_mul (m := m) (N := N) s)
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [symbolCount]
    · have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have h1' : 1 ≤ N := hN
        push_cast [Nat.cast_sub h1']
        ring
      push_cast [hN1] at hcast
      exact hcast
  have hpt : ∀ x : LongCodePoint m N, ((symbolCount x s : ℝ) - (N : ℝ) / m) ^ 2
      = (symbolCount x s : ℝ) ^ 2 - 2 * ((N : ℝ) / m) * (symbolCount x s : ℝ)
          + ((N : ℝ) / m) ^ 2 := fun x => by ring
  have hexpand : ∑ x : LongCodePoint m N, ((symbolCount x s : ℝ) - (N : ℝ) / m) ^ 2
      = (∑ x : LongCodePoint m N, (symbolCount x s : ℝ) ^ 2)
        - 2 * ((N : ℝ) / m) * (∑ x : LongCodePoint m N, (symbolCount x s : ℝ))
        + ((m : ℝ) ^ N) * ((N : ℝ) / m) ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_longCodePoint, nsmul_eq_mul]
    push_cast
    ring
  have hA : (∑ x : LongCodePoint m N, (symbolCount x s : ℝ)) = (N : ℝ) * (m : ℝ) ^ N / m := by
    field_simp
    linarith [h1]
  have hB : (∑ x : LongCodePoint m N, (symbolCount x s : ℝ) ^ 2)
      = ((N : ℝ) * ((m : ℝ) * (m : ℝ) ^ N) + (N : ℝ) * ((N : ℝ) - 1) * (m : ℝ) ^ N)
          / ((m : ℝ) * m) := by
    field_simp
    linarith [h2]
  rw [hexpand, hA, hB]
  field_simp
  ring

/-! ## Chebyshev -/

/-- **Chebyshev for symbol multiplicities.**  At most `m^N · N (m-1) / (m² t²)` of the points of
`[m]^N` have the multiplicity of `s` further than `t` from `N/m`. -/
theorem card_symbolCount_far_le {N : ℕ} (s : ZMod m) {t : ℝ} (ht : 0 < t) :
    (((univ.filter fun x : LongCodePoint m N =>
        t < |(symbolCount x s : ℝ) - (N : ℝ) / m|).card : ℝ)) * t ^ 2
      ≤ (m : ℝ) ^ N * ((N : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * m)) := by
  classical
  rw [← sum_sq_symbolCount_sub (m := m) (N := N) s]
  set S : Finset (LongCodePoint m N) :=
    univ.filter fun x : LongCodePoint m N => t < |(symbolCount x s : ℝ) - (N : ℝ) / m| with hS
  have hsub : ∑ x ∈ S, t ^ 2
      ≤ ∑ x ∈ S, ((symbolCount x s : ℝ) - (N : ℝ) / m) ^ 2 := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' : t < |(symbolCount x s : ℝ) - (N : ℝ) / m| := (Finset.mem_filter.1 hx).2
    have := sq_abs ((symbolCount x s : ℝ) - (N : ℝ) / m)
    nlinarith [abs_nonneg ((symbolCount x s : ℝ) - (N : ℝ) / m)]
  have hrest : ∑ x ∈ S, ((symbolCount x s : ℝ) - (N : ℝ) / m) ^ 2
      ≤ ∑ x : LongCodePoint m N, ((symbolCount x s : ℝ) - (N : ℝ) / m) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun x _ _ => sq_nonneg _)
  rw [Finset.sum_const, nsmul_eq_mul] at hsub
  linarith

/-- Chebyshev at the threshold of `K`-rough balance (Lemma 4.2), `t = √(K log m · n/m)/2`: at most
`4 (m-1) / (m K log m) · m^n` points of `[m]^n` have the multiplicity of `s` further than `t` from
`n/m`. -/
theorem card_symbolCount_far_le_half (m : ℕ) [NeZero m] (hm : 2 ≤ m) {K : ℝ} (hK : 0 < K)
    {n : ℕ} (hn : 0 < n) (s : ZMod m) :
    ((univ.filter fun x : LongCodePoint m n =>
        Real.sqrt (K * Real.log m * ((n : ℝ) / m)) / 2
          < |(symbolCount x s : ℝ) - (n : ℝ) / m|).card : ℝ)
      ≤ 4 * ((m : ℝ) - 1) / ((m : ℝ) * (K * Real.log m)) * (m : ℝ) ^ n := by
  classical
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog : 0 < Real.log m := Real.log_pos hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have harg : 0 < K * Real.log m * ((n : ℝ) / m) := by positivity
  set T : ℝ := Real.sqrt (K * Real.log m * ((n : ℝ) / m)) with hTdef
  have hT0 : 0 < T := Real.sqrt_pos.2 harg
  have hTsq : T ^ 2 = K * Real.log m * ((n : ℝ) / m) := Real.sq_sqrt harg.le
  have hkey := card_symbolCount_far_le (m := m) (N := n) s (t := T / 2) (by positivity)
  have hquarter : (T / 2) ^ 2 = K * Real.log m * ((n : ℝ) / m) / 4 := by
    rw [div_pow, hTsq]; norm_num
  rw [hquarter] at hkey
  set c : ℝ := ((univ.filter fun x : LongCodePoint m n =>
      T / 2 < |(symbolCount x s : ℝ) - (n : ℝ) / m|).card : ℝ) with hc
  have hcnn : 0 ≤ c := by positivity
  have hpos : (0 : ℝ) < K * Real.log m * ((n : ℝ) / m) / 4 := by positivity
  rw [← le_div_iff₀ hpos] at hkey
  refine hkey.trans ?_
  rw [div_le_iff₀ hpos]
  field_simp
  ring_nf
  nlinarith [hn0, hm0, hlog, hK, pow_pos hm0 n]

/-- **The imbalance probability, uniformly in `n` and in `π`** (Lemma 4.12's
`2^{-Ω(K)}`, here `4(m-1)/(K log m)` by Chebyshev).  For `m ≥ 2` and `K > 0`, at most a
`4(m-1)/(K log m)` fraction of the points `x ∈ [m]^n` have a pull-back `π⁻¹(x)` that is not
`K`-roughly balanced.

Because `K` may depend on `m` (it does anyway, `K = K(m, δ, ζ)`), a Chernoff bound is not
needed. -/
theorem card_not_isRoughlyBalanced_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) {K : ℝ} (hK : 0 < K)
    (n : ℕ) (π : TwoToOne (Fin (2 * n)) (Fin n))
    [DecidablePred fun x : LongCodePoint m n => ¬ IsRoughlyBalanced m n K (pullback π.1 x)] :
    ((univ.filter fun x : LongCodePoint m n =>
        ¬ IsRoughlyBalanced m n K (pullback π.1 x)).card : ℝ)
      ≤ 4 * ((m : ℝ) - 1) / (K * Real.log m) * (m : ℝ) ^ n := by
  classical
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog : 0 < Real.log m := Real.log_pos hm1
  have hRHS : 0 ≤ 4 * ((m : ℝ) - 1) / (K * Real.log m) * (m : ℝ) ^ n := by
    have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : (univ.filter fun x : LongCodePoint m 0 =>
        ¬ IsRoughlyBalanced m 0 K (pullback π.1 x)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hbad := (Finset.mem_filter.1 hx).2
      refine hbad ?_
      intro s
      have hz : symbolCount (pullback π.1 x) s = 0 := by
        simp [symbolCount]
      rw [isRoughlyBalanced_iff] at *
      simp
    rw [hempty]
    simpa using hRHS
  · set T : ℝ := Real.sqrt (K * Real.log m * ((n : ℝ) / m)) with hTdef
    have hsub : (univ.filter fun x : LongCodePoint m n =>
          ¬ IsRoughlyBalanced m n K (pullback π.1 x))
        ⊆ univ.biUnion fun s : ZMod m =>
            univ.filter fun x : LongCodePoint m n =>
              T / 2 < |(symbolCount x s : ℝ) - (n : ℝ) / m| := by
      intro x hx
      have hbad := (Finset.mem_filter.1 hx).2
      rw [isRoughlyBalanced_iff] at hbad
      rw [not_forall] at hbad
      obtain ⟨s, hs⟩ := hbad
      rw [Finset.mem_biUnion]
      refine ⟨s, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [symbolCount_pullback π x s] at hs
      have hrw : ((2 * symbolCount x s : ℕ) : ℝ) - 2 * (n : ℝ) / m
          = 2 * ((symbolCount x s : ℝ) - (n : ℝ) / m) := by push_cast; ring
      rw [hrw, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hs
      linarith [hs]
    have hcard : ((univ.filter fun x : LongCodePoint m n =>
          ¬ IsRoughlyBalanced m n K (pullback π.1 x)).card : ℝ)
        ≤ ∑ _s : ZMod m, 4 * ((m : ℝ) - 1) / ((m : ℝ) * (K * Real.log m)) * (m : ℝ) ^ n := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_biUnion_le (s := (univ : Finset (ZMod m)))
        (t := fun s : ZMod m => univ.filter fun x : LongCodePoint m n =>
          T / 2 < |(symbolCount x s : ℝ) - (n : ℝ) / m|)
      have h3 : ((univ.filter fun x : LongCodePoint m n =>
            ¬ IsRoughlyBalanced m n K (pullback π.1 x)).card : ℝ)
          ≤ ∑ s : ZMod m, ((univ.filter fun x : LongCodePoint m n =>
              T / 2 < |(symbolCount x s : ℝ) - (n : ℝ) / m|).card : ℝ) := by
        have := h1.trans h2
        exact_mod_cast this
      refine h3.trans (Finset.sum_le_sum fun s _ => ?_)
      exact card_symbolCount_far_le_half m hm hK hn s
    refine hcard.trans ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hK0 : K * Real.log m ≠ 0 := by positivity
    field_simp
    exact le_rfl

end

end UniqueGames.RichGames
