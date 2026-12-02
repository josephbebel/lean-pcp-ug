import UniqueGames.RichGames.Analytic

/-!
# Completeness of the long-code reduction (§5.1)

Reference: M. Braverman, S. Khot and D. Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141, §5.1.

§5.1 reads:

> Indeed, define for any `u ∈ L`, the long-code assignment `F_u(x) = x_{σ(u)}`.  Since the edges
> `(u,v)`, `(w,v)` are distributed uniformly, with probability at least `1 - 2η`, both edges are
> satisfied by the labeling, i.e. `π_{(u,v)}(σ(u)) = ρ(v) = π_{(w,v)}(σ(w))`.  Whenever this
> happens, the test accepts with probability at least `1 - 3ε` since the failure to accept can be
> attributed to one of three events: strings `a` and `b` differing on the co-ordinate `ρ(v)`,
> strings `x` and `A` differing on the co-ordinate `σ(u)`, or strings `y` and `B` differing on the
> co-ordinate `σ(w)`.

The second sentence is the analytic content and it is what is proved here, in
`dictator_test_completeness`: conditioned on both edges being satisfied, the test

`F_u(x) = F_w(y)`, i.e. `x_{σ(u)} = y_{σ(w)}`

accepts with probability at least `1 - 3ε`, the probability being over `b ∼_{1-ε} a`,
`x ∼_{1-ε} A = π_{(u,v)}⁻¹(a)` and `y ∼_{1-ε} B = π_{(w,v)}⁻¹(b)`, which is exactly the sampling
of §5.  The `(1-ε)`-correlated distribution is `UniqueGames.longCodeKernel`.

The first sentence, that both edges are satisfied with probability `1 - 2η`, is a statement
about the game rather than about long codes. It is proved for the test of §5 as
`UniqueGames.RichGames.edgePairLaw_prob_both`, and the two halves are combined in
`UniqueGames.RichGames.ugTest_completeness` (module `UniqueGames.RichGames.LongCodeReduction`).
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators

noncomputable section

/-! ## One noise step on one coordinate -/

/-- Under the noise kernel with parameter `ρ` started at `x`, the probability that coordinate `i`
of `y` differs from `a` is `1 - K_ρ(x_i, a)`, with `K_ρ = longCodeCoordKernel ρ`. -/
theorem sum_longCodeKernel_mul_coord_ne {q R : ℕ} [NeZero q] (ρ : ℝ) (x : LongCodePoint q R)
    (i : Fin R) (a : ZMod q) :
    (∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y * (if y i = a then 0 else 1 : ℝ))
      = 1 - longCodeCoordKernel (q := q) ρ (x i) a := by
  classical
  have hsplit : ∀ y : LongCodePoint q R,
      longCodeKernel (q := q) (R := R) ρ x y * (if y i = a then 0 else 1 : ℝ)
        = longCodeKernel (q := q) (R := R) ρ x y
          - longCodeKernel (q := q) (R := R) ρ x y * (if y i = a then 1 else 0 : ℝ) := by
    intro y
    by_cases h : y i = a <;> simp [h]
  rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_sub_distrib,
    sum_longCodeKernel_eq_one, sum_longCodeKernel_mul_singleFiber]

/-- **§5.1's basic estimate**: a `(1-ε)`-noise step preserves a prescribed coordinate except with
probability `ε - ε/q ≤ ε`. -/
theorem sum_longCodeKernel_mul_coord_ne_le {q R : ℕ} [NeZero q] {ε : ℝ} (hε : 0 ≤ ε)
    (x : LongCodePoint q R) (i : Fin R) :
    (∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) (1 - ε) x y * (if y i = x i then 0 else 1 : ℝ)) ≤ ε := by
  classical
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [sum_longCodeKernel_mul_coord_ne]
  have hker : longCodeCoordKernel (q := q) (1 - ε) (x i) (x i) = (1 - ε) + ε / q := by
    rw [longCodeCoordKernel]
    simp
  rw [hker]
  have : 0 ≤ ε / (q : ℝ) := by positivity
  linarith

/-! ## The three noise events of the test -/

/-- The acceptance probability of the test of §5 on the dictator long codes
`F_u(x) = x_{σ(u)}`, `F_w(y) = y_{σ(w)}`, conditioned on the choice of `a` and of the two edges.

`b` is `(1-ε)`-correlated with `a`; `x` with `A = π_u⁻¹(a)`; `y` with `B = π_w⁻¹(b)`. -/
def dictatorAccept {m n : ℕ} [NeZero m] (ε : ℝ) (πu πw : TwoToOne (Fin (2 * n)) (Fin n))
    (su sw : Fin (2 * n)) (a : LongCodePoint m n) : ℝ :=
  ∑ b : LongCodePoint m n, ∑ x : LongCodePoint m (2 * n), ∑ y : LongCodePoint m (2 * n),
    longCodeKernel (q := m) (1 - ε) a b
      * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
      * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
      * (if x su = y sw then 1 else 0 : ℝ)

/-- The expectation of `F b x y` over the same three noise steps as `dictatorAccept`:
`b ∼_{1-ε} a`, `x ∼_{1-ε} π_u⁻¹(a)`, `y ∼_{1-ε} π_w⁻¹(b)`. -/
def dictatorAvg {m n : ℕ} [NeZero m] (ε : ℝ) (πu πw : TwoToOne (Fin (2 * n)) (Fin n))
    (a : LongCodePoint m n)
    (F : LongCodePoint m n → LongCodePoint m (2 * n) → LongCodePoint m (2 * n) → ℝ) : ℝ :=
  ∑ b : LongCodePoint m n, ∑ x : LongCodePoint m (2 * n), ∑ y : LongCodePoint m (2 * n),
    longCodeKernel (q := m) (1 - ε) a b
      * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
      * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y * F b x y

theorem dictatorAccept_eq_avg {m n : ℕ} [NeZero m] (ε : ℝ)
    (πu πw : TwoToOne (Fin (2 * n)) (Fin n)) (su sw : Fin (2 * n)) (a : LongCodePoint m n) :
    dictatorAccept ε πu πw su sw a
      = dictatorAvg ε πu πw a fun _ x y => (if x su = y sw then 1 else 0 : ℝ) := rfl

theorem dictatorAvg_add {m n : ℕ} [NeZero m] (ε : ℝ) (πu πw : TwoToOne (Fin (2 * n)) (Fin n))
    (a : LongCodePoint m n)
    (F G : LongCodePoint m n → LongCodePoint m (2 * n) → LongCodePoint m (2 * n) → ℝ) :
    dictatorAvg ε πu πw a (fun b x y => F b x y + G b x y)
      = dictatorAvg ε πu πw a F + dictatorAvg ε πu πw a G := by
  unfold dictatorAvg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem dictatorAvg_mono {m n : ℕ} [NeZero m] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (πu πw : TwoToOne (Fin (2 * n)) (Fin n)) (a : LongCodePoint m n)
    {F G : LongCodePoint m n → LongCodePoint m (2 * n) → LongCodePoint m (2 * n) → ℝ}
    (h : ∀ b x y, F b x y ≤ G b x y) :
    dictatorAvg ε πu πw a F ≤ dictatorAvg ε πu πw a G := by
  have hunit : (1 - ε) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  unfold dictatorAvg
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left (h b x y) ?_
  have k1 := longCodeKernel_nonneg_of_unitInterval (q := m) (R := n) hunit a b
  have k2 := longCodeKernel_nonneg_of_unitInterval (q := m) (R := 2 * n) hunit
    (pullback πu.1 a) x
  have k3 := longCodeKernel_nonneg_of_unitInterval (q := m) (R := 2 * n) hunit
    (pullback πw.1 b) y
  positivity

/-- The total mass is `1`: the three noise steps are probability distributions. -/
theorem dictatorAvg_one {m n : ℕ} [NeZero m] (ε : ℝ) (πu πw : TwoToOne (Fin (2 * n)) (Fin n))
    (a : LongCodePoint m n) :
    dictatorAvg ε πu πw a (fun _ _ _ => (1 : ℝ)) = 1 := by
  unfold dictatorAvg
  have hy : ∀ (b : LongCodePoint m n) (x : LongCodePoint m (2 * n)),
      (∑ y : LongCodePoint m (2 * n),
        longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y * 1)
        = longCodeKernel (q := m) (1 - ε) a b
            * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x := by
    intro b x
    rw [Finset.sum_congr rfl fun y _ => (by ring :
      longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y * 1
        = (longCodeKernel (q := m) (1 - ε) a b
            * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x)
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y),
      ← Finset.mul_sum, sum_longCodeKernel_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => hy b x]
  have hx : ∀ b : LongCodePoint m n,
      (∑ x : LongCodePoint m (2 * n),
        longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x)
        = longCodeKernel (q := m) (1 - ε) a b := by
    intro b
    rw [← Finset.mul_sum, sum_longCodeKernel_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun b _ => hx b, sum_longCodeKernel_eq_one]

/-- **The first bad event**: `x` and `A = π_u⁻¹(a)` differ on the coordinate `σ(u)`. -/
theorem dictatorAvg_badX {m n : ℕ} [NeZero m] {ε : ℝ} (hε : 0 ≤ ε)
    (πu πw : TwoToOne (Fin (2 * n)) (Fin n)) (su : Fin (2 * n)) (a : LongCodePoint m n) :
    dictatorAvg ε πu πw a
        (fun _ x _ => (if x su = pullback πu.1 a su then 0 else 1 : ℝ)) ≤ ε := by
  classical
  unfold dictatorAvg
  have hy : ∀ (b : LongCodePoint m n) (x : LongCodePoint m (2 * n)),
      (∑ y : LongCodePoint m (2 * n),
        longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
          * (if x su = pullback πu.1 a su then 0 else 1 : ℝ))
        = longCodeKernel (q := m) (1 - ε) a b
            * (longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
              * (if x su = pullback πu.1 a su then 0 else 1 : ℝ)) := by
    intro b x
    rw [Finset.sum_congr rfl fun y _ => (by ring :
      longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
          * (if x su = pullback πu.1 a su then 0 else 1 : ℝ)
        = (longCodeKernel (q := m) (1 - ε) a b
            * (longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
              * (if x su = pullback πu.1 a su then 0 else 1 : ℝ)))
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y),
      ← Finset.mul_sum, sum_longCodeKernel_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => hy b x]
  have hx : ∀ b : LongCodePoint m n,
      (∑ x : LongCodePoint m (2 * n),
        longCodeKernel (q := m) (1 - ε) a b
          * (longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
            * (if x su = pullback πu.1 a su then 0 else 1 : ℝ)))
        = longCodeKernel (q := m) (1 - ε) a b
          * (∑ x : LongCodePoint m (2 * n),
              longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
                * (if x su = pullback πu.1 a su then 0 else 1 : ℝ)) := by
    intro b
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun b _ => hx b, ← Finset.sum_mul, sum_longCodeKernel_eq_one, one_mul]
  exact sum_longCodeKernel_mul_coord_ne_le hε (pullback πu.1 a) su

/-- **The second bad event**: `y` and `B = π_w⁻¹(b)` differ on the coordinate `σ(w)`. -/
theorem dictatorAvg_badY {m n : ℕ} [NeZero m] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (πu πw : TwoToOne (Fin (2 * n)) (Fin n)) (sw : Fin (2 * n)) (a : LongCodePoint m n) :
    dictatorAvg ε πu πw a
        (fun b _ y => (if y sw = pullback πw.1 b sw then 0 else 1 : ℝ)) ≤ ε := by
  classical
  have hunit : (1 - ε) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  unfold dictatorAvg
  have hy : ∀ (b : LongCodePoint m n) (x : LongCodePoint m (2 * n)),
      (∑ y : LongCodePoint m (2 * n),
        longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
          * (if y sw = pullback πw.1 b sw then 0 else 1 : ℝ))
        = (longCodeKernel (q := m) (1 - ε) a b
            * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x)
          * ∑ y : LongCodePoint m (2 * n),
              longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
                * (if y sw = pullback πw.1 b sw then 0 else 1 : ℝ) := by
    intro b x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => hy b x]
  have hx : ∀ b : LongCodePoint m n,
      (∑ x : LongCodePoint m (2 * n),
        (longCodeKernel (q := m) (1 - ε) a b
            * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x)
          * ∑ y : LongCodePoint m (2 * n),
              longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
                * (if y sw = pullback πw.1 b sw then 0 else 1 : ℝ))
        = longCodeKernel (q := m) (1 - ε) a b
          * ∑ y : LongCodePoint m (2 * n),
              longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
                * (if y sw = pullback πw.1 b sw then 0 else 1 : ℝ) := by
    intro b
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_longCodeKernel_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun b _ => hx b]
  calc (∑ b : LongCodePoint m n, longCodeKernel (q := m) (1 - ε) a b
          * ∑ y : LongCodePoint m (2 * n),
              longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
                * (if y sw = pullback πw.1 b sw then 0 else 1 : ℝ))
      ≤ ∑ b : LongCodePoint m n, longCodeKernel (q := m) (1 - ε) a b * ε := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left
          (sum_longCodeKernel_mul_coord_ne_le hε (pullback πw.1 b) sw)
          (longCodeKernel_nonneg_of_unitInterval (q := m) (R := n) hunit a b)
    _ = ε := by rw [← Finset.sum_mul, sum_longCodeKernel_eq_one, one_mul]

/-- **The third bad event**: `a` and `b` differ on the coordinate `ρ(v)`. -/
theorem dictatorAvg_badAB {m n : ℕ} [NeZero m] {ε : ℝ} (hε : 0 ≤ ε)
    (πu πw : TwoToOne (Fin (2 * n)) (Fin n)) (rv : Fin n) (a : LongCodePoint m n) :
    dictatorAvg ε πu πw a (fun b _ _ => (if b rv = a rv then 0 else 1 : ℝ)) ≤ ε := by
  classical
  unfold dictatorAvg
  have hy : ∀ (b : LongCodePoint m n) (x : LongCodePoint m (2 * n)),
      (∑ y : LongCodePoint m (2 * n),
        longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
          * (if b rv = a rv then 0 else 1 : ℝ))
        = (longCodeKernel (q := m) (1 - ε) a b * (if b rv = a rv then 0 else 1 : ℝ))
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x := by
    intro b x
    rw [Finset.sum_congr rfl fun y _ => (by ring :
      longCodeKernel (q := m) (1 - ε) a b
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y
          * (if b rv = a rv then 0 else 1 : ℝ)
        = ((longCodeKernel (q := m) (1 - ε) a b * (if b rv = a rv then 0 else 1 : ℝ))
            * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x)
          * longCodeKernel (q := m) (1 - ε) (pullback πw.1 b) y),
      ← Finset.mul_sum, sum_longCodeKernel_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => hy b x]
  have hx : ∀ b : LongCodePoint m n,
      (∑ x : LongCodePoint m (2 * n),
        (longCodeKernel (q := m) (1 - ε) a b * (if b rv = a rv then 0 else 1 : ℝ))
          * longCodeKernel (q := m) (1 - ε) (pullback πu.1 a) x)
        = longCodeKernel (q := m) (1 - ε) a b * (if b rv = a rv then 0 else 1 : ℝ) := by
    intro b
    rw [← Finset.mul_sum, sum_longCodeKernel_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun b _ => hx b]
  exact sum_longCodeKernel_mul_coord_ne_le hε a rv

/-! ## §5.1 -/

/-- **§5.1 of TR19-141, the analytic half.**

If both edges are satisfied, `π_u(σ(u)) = ρ(v) = π_w(σ(w))`, then the dictator long codes
`F_u(x) = x_{σ(u)}`, `F_w(y) = y_{σ(w)}` pass the §5 test with probability at least `1 - 3ε`
(for `0 ≤ ε ≤ 1`).

The three bad events are `dictatorAvg_badX`, `dictatorAvg_badY` and `dictatorAvg_badAB`, exactly
the three the paper lists; the union bound is the pointwise inequality
`1_{x_{σ(u)} = y_{σ(w)}} ≥ 1 - 1_{bad₁} - 1_{bad₂} - 1_{bad₃}`, which holds because
`A_{σ(u)} = a_{ρ(v)}` and `B_{σ(w)} = b_{ρ(v)}` (`pullback_apply`). -/
theorem dictator_test_completeness {m n : ℕ} [NeZero m] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (πu πw : TwoToOne (Fin (2 * n)) (Fin n)) {su sw : Fin (2 * n)} {rv : Fin n}
    (hu : πu.1 su = rv) (hw : πw.1 sw = rv) (a : LongCodePoint m n) :
    1 - 3 * ε ≤ dictatorAccept ε πu πw su sw a := by
  classical
  set F : LongCodePoint m n → LongCodePoint m (2 * n) → LongCodePoint m (2 * n) → ℝ :=
    fun _ x y => (if x su = y sw then 1 else 0 : ℝ) with hF
  set G : LongCodePoint m n → LongCodePoint m (2 * n) → LongCodePoint m (2 * n) → ℝ :=
    fun b x y => 1 + (-(if x su = pullback πu.1 a su then 0 else 1 : ℝ)
      + (-(if y sw = pullback πw.1 b sw then 0 else 1 : ℝ)
        + -(if b rv = a rv then 0 else 1 : ℝ))) with hG
  have hpt : ∀ b x y, G b x y ≤ F b x y := by
    intro b x y
    have hF0 : (0 : ℝ) ≤ F b x y := by rw [hF]; dsimp only; split <;> norm_num
    by_cases h1 : x su = pullback πu.1 a su
    · by_cases h2 : y sw = pullback πw.1 b sw
      · by_cases h3 : b rv = a rv
        · have hA : pullback πu.1 a su = a rv := by rw [pullback_apply, hu]
          have hB : pullback πw.1 b sw = b rv := by rw [pullback_apply, hw]
          have hxy : x su = y sw := by rw [h1, hA, ← h3, ← hB, ← h2]
          have hFv : F b x y = 1 := by rw [hF]; simp only [hxy, ite_eq_left]
          have hGv : G b x y = 1 := by
            rw [hG]; simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; ring
          rw [hFv, hGv]
        · have hGv : G b x y = 0 := by
            rw [hG]; simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]; ring
          rw [hGv]; exact hF0
      · have hGv : G b x y ≤ 0 := by
          rw [hG]; simp only [ite_eq_left h1, ite_eq_right h2]
          split <;> norm_num
        linarith
    · have hGv : G b x y ≤ 0 := by
        rw [hG]; simp only [ite_eq_right h1]
        split <;> split <;> norm_num
      linarith
  have hmono := dictatorAvg_mono hε hε1 πu πw a hpt
  have hGval : dictatorAvg ε πu πw a G = 1 - 3 * ε
      + ((ε - dictatorAvg ε πu πw a fun _ x _ =>
            (if x su = pullback πu.1 a su then 0 else 1 : ℝ))
        + ((ε - dictatorAvg ε πu πw a fun b _ y =>
            (if y sw = pullback πw.1 b sw then 0 else 1 : ℝ))
          + (ε - dictatorAvg ε πu πw a fun b _ _ => (if b rv = a rv then 0 else 1 : ℝ)))) := by
    rw [hG]
    rw [dictatorAvg_add, dictatorAvg_add, dictatorAvg_add, dictatorAvg_one]
    have hneg : ∀ H : LongCodePoint m n → LongCodePoint m (2 * n) → LongCodePoint m (2 * n) → ℝ,
        dictatorAvg ε πu πw a (fun b x y => -H b x y) = -dictatorAvg ε πu πw a H := by
      intro H
      unfold dictatorAvg
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hneg, hneg, hneg]
    ring
  have hb1 := dictatorAvg_badX hε πu πw su a
  have hb2 := dictatorAvg_badY hε hε1 πu πw sw a
  have hb3 := dictatorAvg_badAB hε πu πw rv a
  rw [dictatorAccept_eq_avg]
  rw [hGval] at hmono
  linarith

end

end UniqueGames.RichGames
