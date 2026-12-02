import PCP.Dinur.Spectral.RandomWalkDecay

/-!
# Lazy (self-loop) random-walk decay from the spectral gap (Dinur §6)

This module proves the spectral decay estimate used in the amplification step of §6 of
I. Dinur, *The PCP theorem by gap amplification*, for the **lazy** (self-loop) walk operator.
Where `PCP.Dinur.Spectral.RandomWalkDecay` works with the loopless normalized adjacency
`M = (1/d)·A` (`normalizedAdj`), this file works with the convex combination

  `M_lazy = stay·I + move·M`,  `stay, move ≥ 0`,  `stay + move = 1`.

The statements are parametric in `stay` and `move`; the self-looped walk of
`PCP.Dinur.SelfLoop.MomentBridge` uses `M_lazy = lazyNormalizedAdj baseGraph (2d)
lazyStayProb lazyMoveProb`.

The main result is the decay bound on the orthogonal complement of `𝟙`:

  `‖M_lazy^k x⊥‖ ≤ (stay + move·λ/d)^k · ‖x⊥‖`

for `x⊥` perpendicular to the all-ones (top) eigenvector, when every other eigenvalue of
the adjacency matrix is at most `λ` in absolute value. The lazy operator has the same
eigenbasis as the adjacency matrix and scales the `i`-th eigencoordinate by
`stay + move·μ_i/d`; on `𝟙^⊥` each such scalar is at most `stay + move·λ/d` in absolute
value, which is `< 1` when `λ < d` and `move > 0`. The proofs follow the loopless lemmas of
`PCP.Dinur.Spectral.RandomWalkDecay` with this scalar in place of `μ_i/d`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## The lazy transition operator `M_lazy = stay·I + move·M` -/

/-- The **lazy (self-loop) transition operator** `M_lazy = stay·I + move·M`,
a combination of the identity and the loopless normalized adjacency
`M = normalizedAdj G d`.  With `stay + move = 1` and `stay, move ≥ 0` this is the
normalized lazy random-walk operator. -/
noncomputable def lazyNormalizedAdj (G : ConstraintGraph V S) (d : ℕ) (stay move : ℝ) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
  stay • LinearMap.id + move • normalizedAdj G d

/-- `M_lazy x = stay • x + move • (M x)`. -/
theorem lazyNormalizedAdj_apply (G : ConstraintGraph V S) (d : ℕ) (stay move : ℝ)
    (x : EuclideanSpace ℝ V) :
    lazyNormalizedAdj G d stay move x =
      stay • x + move • (normalizedAdj G d x) := rfl

/-! ## Eigenstructure of `M_lazy` -/

/-- Each adjacency eigenvector `b i` is an eigenvector of `M_lazy` with eigenvalue
`stay + move · (eigenvalues i / d)`. -/
theorem lazyNormalizedAdj_eigen (G : ConstraintGraph V S) (d : ℕ) (stay move : ℝ)
    (i : V) :
    lazyNormalizedAdj G d stay move (G.isHermitian_adjCountMatrix.eigenvectorBasis i) =
      (stay + move * (G.eigenvalues i / d)) •
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) := by
  rw [lazyNormalizedAdj_apply, normalizedAdj_eigen, smul_smul, add_smul, mul_smul]

/-- For a `d`-regular graph (`d > 0`) with `stay + move = 1`, the all-ones vector
is fixed by `M_lazy`: `M_lazy 𝟙 = 𝟙`. -/
theorem lazyNormalizedAdj_allOnes (G : ConstraintGraph V S) (d : ℕ) (stay move : ℝ)
    (hd0 : 0 < d) (hd : G.IsRegularWithLoops d) (hsum : stay + move = 1) :
    lazyNormalizedAdj G d stay move (indicatorVec (Finset.univ : Finset V)) =
      indicatorVec (Finset.univ : Finset V) := by
  rw [lazyNormalizedAdj_apply, normalizedAdj_allOnes G d hd0 hd, ← add_smul,
    hsum, one_smul]

/-- The `k`-th iterate of `M_lazy` sends `b i` to
`(stay + move·eigenvalues i/d)^k • b i`. -/
theorem lazyNormalizedAdj_pow_eigen (G : ConstraintGraph V S) (d : ℕ) (stay move : ℝ)
    (i : V) (k : ℕ) :
    (lazyNormalizedAdj G d stay move ^ k) (G.isHermitian_adjCountMatrix.eigenvectorBasis i) =
      (stay + move * (G.eigenvalues i / d)) ^ k •
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, lazyNormalizedAdj_eigen, map_smul, ih,
        smul_smul, pow_succ]
      congr 1
      ring

/-- The `k`-th iterate of `M_lazy` in eigen-coordinates:
`M_lazy^k x = ∑ (stay + move·eigenvalues i/d)^k · eigenCoord x i • b i`. -/
theorem lazyNormalizedAdj_pow_eq_eigenSum (G : ConstraintGraph V S) (d : ℕ)
    (stay move : ℝ) (x : EuclideanSpace ℝ V) (k : ℕ) :
    (lazyNormalizedAdj G d stay move ^ k) x =
      ∑ i, ((stay + move * (G.eigenvalues i / d)) ^ k * G.eigenCoord x i) •
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) := by
  conv_lhs => rw [eigen_repr G x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, lazyNormalizedAdj_pow_eigen, smul_smul, mul_comm]

/-- The squared norm of the lazy iterate in eigen-coordinates:
`‖M_lazy^k x‖² = ∑ ((stay + move·eigenvalues i/d)^k · eigenCoord x i)²`. -/
theorem norm_sq_lazyNormalizedAdj_pow (G : ConstraintGraph V S) (d : ℕ)
    (stay move : ℝ) (x : EuclideanSpace ℝ V) (k : ℕ) :
    ‖(lazyNormalizedAdj G d stay move ^ k) x‖ ^ 2 =
      ∑ i, ((stay + move * (G.eigenvalues i / d)) ^ k * G.eigenCoord x i) ^ 2 := by
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis
  rw [lazyNormalizedAdj_pow_eq_eigenSum G d stay move x k]
  have hcoord : ∀ j : V,
      G.eigenCoord (∑ i, ((stay + move * (G.eigenvalues i / d)) ^ k * G.eigenCoord x i) •
        (b i : EuclideanSpace ℝ V)) j =
      (stay + move * (G.eigenvalues j / d)) ^ k * G.eigenCoord x j := by
    intro j
    simp only [eigenCoord]
    rw [inner_sum]
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_right]
      have : ⟪(b j : EuclideanSpace ℝ V), b j⟫ = (1 : ℝ) := by
        have h := b.orthonormal.1 j
        rw [real_inner_self_eq_norm_sq, h]; norm_num
      rw [this, mul_one]
    · intro i _ hij
      rw [inner_smul_right]
      have : ⟪(b j : EuclideanSpace ℝ V), b i⟫ = (0 : ℝ) := by
        have := b.orthonormal.2 (Ne.symm hij)
        simpa using this
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpar := norm_sq_eq_sum_eigenCoord_sq G
    (∑ i, ((stay + move * (G.eigenvalues i / d)) ^ k * G.eigenCoord x i) •
      (b i : EuclideanSpace ℝ V))
  rw [hpar]
  apply Finset.sum_congr rfl
  intro j _
  rw [hcoord j]

/-! ## The per-eigencoordinate scalar bound -/

/-- If `|μ| ≤ lam` and `stay, move ≥ 0`, then the eigencoordinate scalar
`stay + move·(μ/d)` of `M_lazy` has absolute value at most `stay + move·(lam/d)`. This is
the one estimate the lazy argument adds to the loopless one. -/
theorem abs_lazy_scalar_le (d : ℕ) (stay move lam mu : ℝ)
    (hstay : 0 ≤ stay) (hmove : 0 ≤ move) (hlam0 : 0 ≤ lam)
    (hmu : |mu| ≤ lam) :
    |stay + move * (mu / d)| ≤ stay + move * (lam / d) := by
  have hdpos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have habsmu : |mu / d| ≤ lam / d := by
    rw [abs_div, abs_of_nonneg hdpos]
    gcongr
  have hbound : stay + move * (mu / d) ≤ stay + move * (lam / d) := by
    have h1 : mu / d ≤ lam / d := le_trans (le_abs_self _) habsmu
    nlinarith [mul_le_mul_of_nonneg_left h1 hmove]
  have hbound' : -(stay + move * (lam / d)) ≤ stay + move * (mu / d) := by
    have h2 : -(lam / d) ≤ mu / d := by
      have := neg_le_of_abs_le habsmu
      linarith
    have hslam : (0:ℝ) ≤ stay + move * (lam / d) := by
      have : (0:ℝ) ≤ lam / d := div_nonneg hlam0 hdpos
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hmove]
  rw [abs_le]
  exact ⟨hbound', hbound⟩

/-! ## The lazy spectral decay bound -/

/-- **Lazy spectral decay.**  If `x` is perpendicular
to the all-ones (top) eigenvector, i.e. has zero `i₀`-coordinate, and every other
eigenvalue is at most `lam` in absolute value, with `0 ≤ lam ≤ d` and `stay, move ≥ 0`, then the
`k`-th lazy iterate decays:

  `‖M_lazy^k x‖ ≤ (stay + move·lam/d)^k · ‖x‖`.

This is the analogue of `normalizedAdj_pow_perp_norm_le` for the lazy operator. -/
theorem lazyNormalizedAdj_pow_perp_norm_le (G : ConstraintGraph V S) (d : ℕ)
    (stay move lam : ℝ) (hstay : 0 ≤ stay) (hmove : 0 ≤ move)
    (hlam0 : 0 ≤ lam) (_hlamd : lam ≤ d)
    (i₀ : V)
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (x : EuclideanSpace ℝ V) (hperp : G.eigenCoord x i₀ = 0) (k : ℕ) :
    ‖(lazyNormalizedAdj G d stay move ^ k) x‖ ≤
      (stay + move * (lam / d)) ^ k * ‖x‖ := by
  have hdpos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbase_nn : (0 : ℝ) ≤ stay + move * (lam / d) := by
    have : (0:ℝ) ≤ lam / d := div_nonneg hlam0 hdpos
    nlinarith
  -- Compare squared norms; both sides are nonnegative.
  have hrhs_nn : (0 : ℝ) ≤ (stay + move * (lam / d)) ^ k * ‖x‖ := by
    apply mul_nonneg (pow_nonneg hbase_nn k) (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg ((lazyNormalizedAdj G d stay move ^ k) x)),
      ← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_lazyNormalizedAdj_pow G d stay move x k, mul_pow,
      norm_sq_eq_sum_eigenCoord_sq G, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = i₀
  · subst hi
    rw [hperp]
    simp
  · -- |stay + move·μ_i/d| ≤ stay + move·lam/d.
    have hmu : |stay + move * (G.eigenvalues i / d)| ≤ stay + move * (lam / d) :=
      abs_lazy_scalar_le d stay move lam (G.eigenvalues i) hstay hmove hlam0 (hgap i hi)
    have hsq : (stay + move * (G.eigenvalues i / d)) ^ 2 ≤ (stay + move * (lam / d)) ^ 2 := by
      calc (stay + move * (G.eigenvalues i / d)) ^ 2
            = |stay + move * (G.eigenvalues i / d)| ^ 2 := (sq_abs _).symm
        _ ≤ (stay + move * (lam / d)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmu 2
    have hpow : (stay + move * (G.eigenvalues i / d)) ^ (2 * k) ≤
        (stay + move * (lam / d)) ^ (2 * k) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq k
    have hsplit : ((stay + move * (G.eigenvalues i / d)) ^ k * G.eigenCoord x i) ^ 2 =
        (stay + move * (G.eigenvalues i / d)) ^ (2 * k) * (G.eigenCoord x i) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    have hrhs : ((stay + move * (lam / d)) ^ k) ^ 2 = (stay + move * (lam / d)) ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2]
    rw [hsplit, hrhs]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- When `lam < d`, `0 < move` and `stay + move = 1`, the lazy decay base
`stay + move·lam/d` is `< 1`; this gives the geometric decay in the lazy second-moment
bound.  (If `move = 0` the operator is the identity and the base is `stay = 1`.) -/
theorem lazy_decay_base_lt_one (d : ℕ) (stay move lam : ℝ)
    (hmove : 0 < move) (hd0 : 0 < d) (hsum : stay + move = 1)
    (hlam : lam < d) :
    stay + move * (lam / d) < 1 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hlt : lam / d < 1 := (div_lt_one hdpos).mpr hlam
  have h1 : move * (lam / d) < move * 1 := mul_lt_mul_of_pos_left hlt hmove
  nlinarith

/-! ## The lazy quadratic-form decay and Prop 2.5 envelope -/

/-- **Lazy quadratic-form decay on the perpendicular component.**  Cauchy–Schwarz
combined with `lazyNormalizedAdj_pow_perp_norm_le`: for `‖y‖ ≤ 1` and `x⊥` with no top
eigen-component,

  `⟨y, M_lazy^k x⊥⟩ ≤ (stay + move·lam/d)^k · ‖x⊥‖`. -/
theorem inner_lazyNormalizedAdj_pow_perp_le (G : ConstraintGraph V S) (d : ℕ)
    (stay move lam : ℝ) (hstay : 0 ≤ stay) (hmove : 0 ≤ move)
    (hlam0 : 0 ≤ lam) (hlamd : lam ≤ d)
    (i₀ : V)
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (y xperp : EuclideanSpace ℝ V) (hy : ‖y‖ ≤ 1)
    (hperp : G.eigenCoord xperp i₀ = 0) (k : ℕ) :
    ⟪y, (lazyNormalizedAdj G d stay move ^ k) xperp⟫ ≤
      (stay + move * (lam / d)) ^ k * ‖xperp‖ := by
  have hcs : ⟪y, (lazyNormalizedAdj G d stay move ^ k) xperp⟫ ≤
      ‖y‖ * ‖(lazyNormalizedAdj G d stay move ^ k) xperp‖ :=
    real_inner_le_norm _ _
  have hdecay := lazyNormalizedAdj_pow_perp_norm_le G d stay move lam hstay hmove
    hlam0 hlamd i₀ hgap xperp hperp k
  calc ⟪y, (lazyNormalizedAdj G d stay move ^ k) xperp⟫
      ≤ ‖y‖ * ‖(lazyNormalizedAdj G d stay move ^ k) xperp‖ := hcs
    _ ≤ 1 * ((stay + move * (lam / d)) ^ k * ‖xperp‖) := by
        apply mul_le_mul hy hdecay (norm_nonneg _) (by norm_num)
    _ = (stay + move * (lam / d)) ^ k * ‖xperp‖ := by ring

/-- **Lazy analogue of Proposition 2.5.**  The analogue of `randomWalkDecay_prob_le` for the
lazy operator: for a start vector `x = stat • 𝟙 + xperp` with `xperp` perpendicular to the
top eigenvector, `‖y‖ ≤ 1`, `‖xperp‖ ≤ 1`, and the stationary value
`⟪y, M_lazy^i (stat • 𝟙)⟫ = Fcard/Ecard` given as the hypothesis `hstat`,

  `⟪y, M_lazy^i x⟫ ≤ Fcard/Ecard + (stay + move·lam/d)^i`. -/
theorem randomWalkDecay_prob_le_lazy (G : ConstraintGraph V S) (d : ℕ)
    (stay move lam : ℝ) (hstay : 0 ≤ stay) (hmove : 0 ≤ move)
    (hlam0 : 0 ≤ lam) (hlamd : lam ≤ d)
    (i₀ : V) (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (Fcard Ecard : ℕ) (i : ℕ)
    (stat : ℝ) (xperp y : EuclideanSpace ℝ V)
    (hy : ‖y‖ ≤ 1) (hxperp : ‖xperp‖ ≤ 1) (hperp : G.eigenCoord xperp i₀ = 0)
    (hstat : ⟪y, (lazyNormalizedAdj G d stay move ^ i)
        (stat • indicatorVec (Finset.univ : Finset V))⟫ = (Fcard : ℝ) / (Ecard : ℝ)) :
    ⟪y, (lazyNormalizedAdj G d stay move ^ i)
        (stat • indicatorVec (Finset.univ : Finset V) + xperp)⟫ ≤
      (Fcard : ℝ) / (Ecard : ℝ) + (stay + move * (lam / d)) ^ i := by
  rw [map_add, inner_add_right, hstat]
  have hperp_bound := inner_lazyNormalizedAdj_pow_perp_le G d stay move lam hstay hmove
    hlam0 hlamd i₀ hgap y xperp hy hperp i
  have hbase_nn : (0 : ℝ) ≤ stay + move * (lam / d) := by
    have : (0:ℝ) ≤ lam / d := div_nonneg hlam0 (Nat.cast_nonneg d)
    nlinarith
  have hpow_nn : (0 : ℝ) ≤ (stay + move * (lam / d)) ^ i := pow_nonneg hbase_nn i
  have : ⟪y, (lazyNormalizedAdj G d stay move ^ i) xperp⟫ ≤
      (stay + move * (lam / d)) ^ i := by
    calc ⟪y, (lazyNormalizedAdj G d stay move ^ i) xperp⟫
        ≤ (stay + move * (lam / d)) ^ i * ‖xperp‖ := hperp_bound
      _ ≤ (stay + move * (lam / d)) ^ i * 1 := by
          apply mul_le_mul_of_nonneg_left hxperp hpow_nn
      _ = (stay + move * (lam / d)) ^ i := mul_one _
  linarith

end ConstraintGraph
end
end PCP.Dinur
