import PCP.Dinur.Spectral.RandomWalkDecay
import PCP.Dinur.Amplification.WalkSpectralBridge
import PCP.Dinur.Amplification.BaseGraphBridge
import PCP.Dinur.Amplification.KDistribution
import PCP.Dinur.Amplification.FirstMomentFactorization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Spectral form of the cross terms in Dinur's Proposition 6.5

This module bounds the cross terms `E[ZᵢZⱼ]` of the second-moment computation in Dinur's
gap-amplification argument (Proposition 6.5 of Dinur, *The PCP theorem by gap amplification*)
by rewriting them as a quadratic form of the random-walk operator of the `d`-regular base graph
and applying the spectral decay bound of `PCP.Dinur.Spectral.RandomWalkDecay`. The final result is
`crossTerm_le_assembled`: for middle indices `1 ≤ i < j`,
`E[ZᵢZⱼ] ≤ ρ · (ρ + (λ/(2d))^{j-i-1})`, where `ρ` is the rejecting fraction of the base graph and
`λ` bounds its non-trivial eigenvalues.

## Main definitions and results

The vectors are built from a per-vertex weight `g : V → ℝ` with all-ones average
`stat = (∑ w, g w)/|V|`.

* `genVec g`, `meanVec g`, `perpVec g`: the vector with coordinates `g`, its constant part
  `stat • 𝟙`, and the mean-zero part `genVec g - meanVec g`, with
  `genVec_eq_meanVec_add_perpVec` and the norm identities `norm_sq_genVec_eq_add` (Pythagoras)
  and `inner_perpVec_allOnes_eq_zero` (`perpVec g ⟂ 𝟙`).
* `eigenCoord_perpVec_eq_zero`: if the top eigenvector `b i₀` is a multiple of `𝟙`, the
  `i₀`-eigencoordinate of `perpVec g` vanishes.
* `norm_sq_genVec_le_of`: `‖genVec g‖² ≤ B` when `0 ≤ g ≤ B` and `∑ g ≤ 1`.
* `inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec`: the quadratic form
  `⟪𝟙_T, M^k (genVec g)⟫` of the walk operator `M` is a rescaled walk-count sum.
* `fWeight`, `leftWeight`: the number of rejecting darts leaving, respectively arriving at, a
  vertex.
* `expectZiZj_eq_pow_inner`: `E[ZᵢZⱼ]` equals a power of `d` over `|walkSpace t|` times
  `⟪genVec leftWeight, M^{j-i-1} (genVec fWeight)⟫`.
* `stationary_value`, `perp_cap`: the constant part of that form is `ρ²d²|V|`, and the
  mean-zero part is at most `‖genVec leftWeight‖ · (λ/2d)^k · ‖perpVec fWeight‖`.
* `crossTerm_le_assembled`: the cross-term bound.

The last section restates the weight lemmas for an arbitrary assignment `σ` (`fWeightOn`,
`leftWeightOn`, with `unsatFracOn σ` in place of `ρ`).
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The generic vector and its mean / perpendicular decomposition -/

/-- The all-ones average of a weight `g : V → ℝ`: `stat = (∑ w, g w)/|V|`. -/
noncomputable def statOf (g : V → ℝ) : ℝ :=
  (∑ w : V, g w) / (Fintype.card V : ℝ)

/-- The vector with coordinates `g` in `EuclideanSpace ℝ V`. -/
noncomputable def genVec (g : V → ℝ) : EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm g

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem genVec_apply (g : V → ℝ) (i : V) : genVec g i = g i := rfl

/-- The stationary (all-ones) component `stat • 𝟙` of the generic vector. -/
noncomputable def meanVec (g : V → ℝ) : EuclideanSpace ℝ V :=
  statOf g • indicatorVec (Finset.univ : Finset V)

@[simp]
theorem meanVec_apply (g : V → ℝ) (i : V) : meanVec g i = statOf g := by
  simp [meanVec, indicatorVec_apply]

/-- The mean-zero perpendicular part `genVec g − stat • 𝟙`. -/
noncomputable def perpVec (g : V → ℝ) : EuclideanSpace ℝ V :=
  genVec g - meanVec g

@[simp]
theorem perpVec_apply (g : V → ℝ) (i : V) : perpVec g i = g i - statOf g := by
  simp [perpVec]

/-- The decomposition `genVec g = stat • 𝟙 + perpVec g`. -/
theorem genVec_eq_meanVec_add_perpVec (g : V → ℝ) :
    genVec g = meanVec g + perpVec g := by
  rw [perpVec]; abel

/-! ## Explicit norm-squared formulas -/

/-- The real inner product on `EuclideanSpace ℝ V` of two vectors is the
coordinate sum `∑ i, x i · y i`. -/
theorem inner_eq_sum_coord {V : Type*} [Fintype V] (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫ = ∑ i : V, x i * y i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `‖x‖² = ∑ i, (x i)²` for `x : EuclideanSpace ℝ V`. -/
theorem norm_sq_eq_sum_coord_sq {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ i : V, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_coord]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Singleton-indicator readout and the left-mark linearity collapse

In the cross-term bound `crossTerm_le_assembled` (Dinur Prop 6.5), the singleton quadratic
forms `⟪𝟙_{m'}, M^k v⟫`, one for each suffix start `m'` and weighted by the
prefix-and-first-edge `F`-weight `c m'`, sum to the single quadratic form
`⟪genVec c, M^k v⟫`. This is linearity of the inner product in its left argument. -/

omit [DecidableEq V] in
/-- The singleton-indicator readout: `⟪𝟙_{m'}, w⟫ = w m'` (the inner product
against the indicator of a single vertex reads off that coordinate). -/
theorem inner_indicatorVec_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (m' : V) (w : EuclideanSpace ℝ V) :
    ⟪indicatorVec ({m'} : Finset V), w⟫ = w m' := by
  rw [inner_eq_sum_coord]
  rw [Finset.sum_eq_single m']
  · rw [indicatorVec_apply, ite_eq_left (Finset.mem_singleton_self m'), one_mul]
  · intro b _ hb
    rw [indicatorVec_apply, ite_eq_right (by simpa using hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ m') h

omit [DecidableEq V] in
/-- **Left-mark linearity collapse.**  Summing the singleton quadratic forms
`⟪𝟙_{m'}, w⟫` weighted by `c m'` over all vertices `m'` equals the single quadratic
form `⟪genVec c, w⟫` against the assembled left mark `genVec c`:

  `∑_{m'} c m' · ⟪𝟙_{m'}, w⟫ = ⟪genVec c, w⟫`.

Linearity of the inner product (`⟪𝟙_{m'}, w⟫ = w m'`, then
`∑ c m' · w m' = ⟪genVec c, w⟫`). In Dinur's Prop 6.5 it combines the spectral forms for the
individual suffix starts into one quadratic form, to which `randomWalkDecay_prob_le` applies. -/
theorem sum_smul_inner_indicatorVec_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → ℝ) (w : EuclideanSpace ℝ V) :
    (∑ m' : V, c m' * ⟪indicatorVec ({m'} : Finset V), w⟫) = ⟪genVec c, w⟫ := by
  rw [inner_eq_sum_coord]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [inner_indicatorVec_singleton, genVec_apply]

omit [DecidableEq V] in
/-- `‖genVec g‖² = ∑ w, (g w)²`. -/
theorem norm_sq_genVec (g : V → ℝ) :
    ‖genVec g‖ ^ 2 = ∑ w : V, (g w) ^ 2 := by
  rw [norm_sq_eq_sum_coord_sq]
  exact Finset.sum_congr rfl fun w _ => by rw [genVec_apply]

/-- `‖meanVec g‖² = |V| · stat²`. -/
theorem norm_sq_meanVec (g : V → ℝ) :
    ‖meanVec g‖ ^ 2 = (Fintype.card V : ℝ) * (statOf g) ^ 2 := by
  rw [norm_sq_eq_sum_coord_sq]
  rw [Finset.sum_congr rfl fun w (_ : w ∈ Finset.univ) => by rw [meanVec_apply]]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## The mean-zero / orthogonal-to-all-ones fact -/

/-- `⟪perpVec g, 𝟙⟫ = 0`: the perpendicular part is mean-zero, i.e. orthogonal to
the all-ones vector.  This is the geometric content of the `hperp` hypothesis of
`randomWalkDecay_prob_le` (the `i₀`-coordinate of `xperp` vanishes, once `i₀` is
identified with the all-ones direction). -/
theorem inner_perpVec_allOnes_eq_zero (g : V → ℝ) :
    ⟪perpVec g, indicatorVec (Finset.univ : Finset V)⟫ = 0 := by
  rw [inner_eq_sum_coord]
  have hterm : ∀ w : V,
      (perpVec g) w * (indicatorVec (Finset.univ : Finset V)) w = g w - statOf g := by
    intro w
    rw [perpVec_apply, indicatorVec_apply, ite_eq_left (Finset.mem_univ w), mul_one]
  rw [Finset.sum_congr rfl fun w _ => hterm w]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- `∑ g w − |V| · ((∑ g w)/|V|) = 0`.
  unfold statOf
  by_cases hV : (Fintype.card V : ℝ) = 0
  · rw [hV]
    have : (Finset.univ : Finset V) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_univ]
      exact_mod_cast hV
    rw [this]; simp
  · rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hV, mul_one, sub_self]

/-! ## The hypothesis `hperp`: `eigenCoord xperp i₀ = 0` from the all-ones eigenvector -/

/-- If the top eigenvector `b i₀` of `G` is a scalar
multiple `c • 𝟙` of the all-ones vector (the Perron direction for a `d`-regular
graph), then the `i₀`-eigen-coordinate of `perpVec g` vanishes:
`eigenCoord (perpVec g) i₀ = 0`.  This is the `hperp` hypothesis of
`randomWalkDecay_prob_le`, reduced to the mean-zero fact
`inner_perpVec_allOnes_eq_zero`. -/
theorem eigenCoord_perpVec_eq_zero {S : Type*} (G : ConstraintGraph V S)
    (g : V → ℝ) (i₀ : V) (c : ℝ)
    (hb : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      c • indicatorVec (Finset.univ : Finset V)) :
    G.eigenCoord (perpVec g) i₀ = 0 := by
  unfold eigenCoord
  rw [hb, inner_smul_left, real_inner_comm, inner_perpVec_allOnes_eq_zero g]
  simp

/-! ## Pythagoras: the perpendicular norm is at most the full norm -/

/-- The squared norm of `genVec` splits as `‖meanVec‖² + ‖perpVec‖²` (Pythagoras:
the mean component and the mean-zero component are orthogonal). -/
theorem norm_sq_genVec_eq_add (g : V → ℝ) :
    ‖genVec g‖ ^ 2 = ‖meanVec g‖ ^ 2 + ‖perpVec g‖ ^ 2 := by
  -- `‖meanVec + perpVec‖² = ‖meanVec‖² + 2⟪meanVec, perpVec⟫ + ‖perpVec‖²`, with
  -- the cross term zero by `inner_perpVec_allOnes_eq_zero` (meanVec = stat•𝟙).
  rw [genVec_eq_meanVec_add_perpVec g]
  rw [← real_inner_self_eq_norm_sq, inner_add_add_self]
  have hcross : ⟪perpVec g, meanVec g⟫ = 0 := by
    rw [meanVec, inner_smul_right, inner_perpVec_allOnes_eq_zero g, mul_zero]
  have hcross' : ⟪meanVec g, perpVec g⟫ = 0 := by
    rw [real_inner_comm]; exact hcross
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [hcross, hcross']

/-- **Pythagoras bound.**  `‖perpVec g‖² ≤ ‖genVec g‖²` (the mean-zero component is
no longer than the whole vector). -/
theorem norm_sq_perpVec_le_norm_sq_genVec (g : V → ℝ) :
    ‖perpVec g‖ ^ 2 ≤ ‖genVec g‖ ^ 2 := by
  rw [norm_sq_genVec_eq_add g]
  have h1 : (0 : ℝ) ≤ ‖meanVec g‖ ^ 2 := sq_nonneg _
  linarith

/-! ## The two norm bounds `‖xperp‖ ≤ 1` and `‖y‖ ≤ 1` -/

/-- If `‖genVec g‖² ≤ 1` then `‖perpVec g‖ ≤ 1` (Dinur's `‖xperp‖ ≤ 1`, the `hxperp`
hypothesis of `randomWalkDecay_prob_le`). -/
theorem norm_perpVec_le_one_of_norm_sq_genVec_le (g : V → ℝ)
    (h : ‖genVec g‖ ^ 2 ≤ 1) : ‖perpVec g‖ ≤ 1 := by
  have hsq : ‖perpVec g‖ ^ 2 ≤ 1 :=
    le_trans (norm_sq_perpVec_le_norm_sq_genVec g) h
  nlinarith [norm_nonneg (perpVec g), hsq]

omit [DecidableEq V] in
/-- If `c² · ‖genVec g‖² ≤ 1` then `‖c • genVec g‖ ≤ 1` (Dinur's `‖y‖ ≤ 1` for the scaled
mark `y = c • genVec g`, the `hy` hypothesis of `randomWalkDecay_prob_le`). -/
theorem norm_smul_genVec_le_one_of (g : V → ℝ) (c : ℝ)
    (h : c ^ 2 * ‖genVec g‖ ^ 2 ≤ 1) : ‖c • genVec g‖ ≤ 1 := by
  have hsq : ‖c • genVec g‖ ^ 2 ≤ 1 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact h
  nlinarith [norm_nonneg (c • genVec g), hsq]

/-! ## The `K`-distribution norm bound `‖genVec g‖² ≤ d/(2|F|)`

The application weight is `g w = (#F-darts arriving at `w`) / (2|F|)`, the
`F`-endpoint distribution.  Its two structural facts are: each coordinate is
bounded by `B = d/(2|F|)` (a vertex has at most `d` incident `F`-darts), and the
coordinates sum to `≤ 1` (the `2|F|` `F`-darts, normalized by `2|F|`).  We prove the
norm bound `‖genVec g‖² ≤ B` from exactly these two facts, via the elementary
sum-of-squares inequality `∑ (g w)² ≤ B · ∑ g w` for `0 ≤ g w ≤ B`. -/

omit [DecidableEq V] in
/-- **Sum-of-squares bound.**  If `0 ≤ g w ≤ B` for every `w`, then
`∑ w, (g w)² ≤ B · ∑ w, g w` (each term `(g w)² ≤ B · g w`).  This is the
elementary core of the `K`-distribution norm bound. -/
theorem sum_sq_le_bound_mul_sum (g : V → ℝ) (B : ℝ)
    (hg : ∀ w, 0 ≤ g w) (hgB : ∀ w, g w ≤ B) :
    ∑ w : V, (g w) ^ 2 ≤ B * ∑ w : V, g w := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  nlinarith [hg w, hgB w]

omit [DecidableEq V] in
/-- **The `K`-distribution norm bound.**  If the weight `g` is
coordinate-bounded `0 ≤ g w ≤ B` and (sub-)probability-normalized `∑ g w ≤ 1`,
then `‖genVec g‖² ≤ B`.  In the Prop 6.5 application `g w = (#F-darts at `w`)/(2|F|)`,
`B = d/(2|F|)` (max `F`-degree `d` over `2|F|`) and `∑ g w = 2|F|/(2|F|) = 1`, so
this gives the bound `‖x‖² ≤ d/(2|F|)` used with `randomWalkDecay_prob_le`. -/
theorem norm_sq_genVec_le_of (g : V → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ w, 0 ≤ g w) (hgB : ∀ w, g w ≤ B) (hsum : ∑ w : V, g w ≤ 1) :
    ‖genVec g‖ ^ 2 ≤ B := by
  rw [norm_sq_genVec]
  have h1 : ∑ w : V, (g w) ^ 2 ≤ B * ∑ w : V, g w :=
    sum_sq_le_bound_mul_sum g B hg hgB
  have h2 : B * ∑ w : V, g w ≤ B * 1 := mul_le_mul_of_nonneg_left hsum hB
  rw [mul_one] at h2
  linarith [h1, h2]

/-- From the coordinate bound `0 ≤ g w ≤ B`, the normalization `∑ g w ≤ 1` and `B ≤ 1`
(i.e. `d ≤ 2|F|`), the mean-zero part of the start vector satisfies `‖perpVec g‖ ≤ 1`, the
`hxperp` hypothesis of `randomWalkDecay_prob_le`. -/
theorem norm_perpVec_le_one_of_bounds (g : V → ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hg : ∀ w, 0 ≤ g w) (hgB : ∀ w, g w ≤ B)
    (hsum : ∑ w : V, g w ≤ 1) : ‖perpVec g‖ ≤ 1 :=
  norm_perpVec_le_one_of_norm_sq_genVec_le g
    (le_trans (norm_sq_genVec_le_of g B hB0 hg hgB hsum) hB1)

end ConstraintGraph

/-! ## The spectral readout of the base-graph walk operator on `genVec`

The combinatorial conditional `F`-hit sum of Dinur's Prop 6.5 is a `T`-restricted
walk-count weighted sum `∑_{w∈T} ∑_m #(len-k walks w→m)·g m`.  We identify it with
the spectral quadratic form `⟪𝟙_T, (normalizedAdj baseGraph (2d))^k (genVec g)⟫` of
the `d`-regular walk operator, rescaled by `(1/d)^k`.  This identity is what allows the
spectral decay bound `randomWalkDecay_prob_le` to be applied to the walk counts. -/

namespace PoweringData

open ConstraintGraph
open scoped BigOperators RealInnerProductSpace
open Matrix

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- **Spectral readout on `genVec`.**  For the
`d`-regular walk operator `normalizedAdj baseGraph (2d)` (`d > 0`), the quadratic
form against an indicator `𝟙_T` of its `k`-th iterate applied to `genVec g` is the
`(1/d)^k`-rescaled `T`-restricted walk-count weighted sum:

  `⟪𝟙_T, (normalizedAdj baseGraph (2d))^k (genVec g)⟫
     = (1/d)^k · ∑_{w∈T} ∑_m #(len-k walks w→m) · g m`.

Proven by `normalizedAdj_baseGraph_two_mul` (the operator is `(1/d)·toEuclideanLin
adjMatrix`), `toEuclideanLin_pow_apply` + `inner_indicatorVec_toEuclideanLin` (the
spectral readout), and `adjMatrix_pow_mulVec_apply` (the walk count). -/
theorem inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec
    (P : PoweringData V S) (hd : 0 < P.d) (k : ℕ) (T : Finset V) (g : V → ℝ) :
    ⟪indicatorVec T, ((normalizedAdj P.baseGraph (2 * P.d)) ^ k) (genVec g)⟫ =
      ((P.d : ℝ)⁻¹) ^ k *
        ∑ w ∈ T, ∑ m : V,
          ((P.toGraph.finsetWalkLength k w m).card : ℝ) * g m := by
  rw [normalizedAdj_baseGraph_two_mul P hd]
  -- `((1/d) • toEuclideanLin A)^k (genVec g) = (1/d)^k • toEuclideanLin (A^k) (genVec g)`.
  rw [smul_pow, LinearMap.smul_apply, toEuclideanLin_pow_apply, inner_smul_right,
    inner_indicatorVec_toEuclideanLin]
  congr 1
  -- `∑_{w∈T} (A^k *ᵥ equiv (genVec g)) w = ∑_{w∈T} ∑_m #(WL k w m)·g m`.
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show (WithLp.equiv 2 (V → ℝ)) (genVec g) = g from rfl,
    adjMatrix_pow_mulVec_apply]

omit [Fintype S] [DecidableEq S] in
/-- The same readout, with the start vector written in the
`randomWalkDecay_prob_le` shape `stat • 𝟙 + xperp` (here `genVec g = meanVec g +
perpVec g`): this is the inner product `⟪𝟙_T, M^k (stat•𝟙 + perpVec g)⟫` that
`randomWalkDecay_prob_le` bounds. -/
theorem inner_indicatorVec_normalizedAdj_baseGraph_pow_split
    (P : PoweringData V S) (hd : 0 < P.d) (k : ℕ) (T : Finset V) (g : V → ℝ) :
    ⟪indicatorVec T, ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
        (meanVec g + perpVec g)⟫ =
      ((P.d : ℝ)⁻¹) ^ k *
        ∑ w ∈ T, ∑ m : V,
          ((P.toGraph.finsetWalkLength k w m).card : ℝ) * g m := by
  rw [← genVec_eq_meanVec_add_perpVec g]
  exact inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec P hd k T g

/-! ## Factoring the `tailStat` sum at the edge position

The conditional `F`-hit sum of Dinur's Prop 6.5 is the sum over all endpoints `w`
and all length-`K` suffix walks `r' : m' → w` of `tailStat ⟨m', w, r'⟩ =
ZiKernel (r'.getVert (j-i-1)) (r'.getVert (j-i))`, i.e. the `F`-indicator of the
edge at position `k = j-i-1`.  We factor that double sum at the edge position,
producing a prefix-count · single-edge · suffix-count weighted sum over edges, which the
spectral readout above then turns into a quadratic form. -/

/-- **Edge-position factorization of the `tailStat` sum.**  For `i < j`
with the edge position `k := j - i - 1` valid in a length-`K` suffix (`j - i ≤ K`),
the conditional `F`-hit sum factors at the edge position:

  `∑_w ∑_{r' ∈ WL K m' w} tailStat ⟨m', w, r'⟩
     = ∑_a ∑_b #(WL k m' a) · (#(WL 1 a b) · ((∑_w #(WL (K-k-1) b w)) · ZiKernel a b))`.

Proven by `sum_walk_edge_pos_factor_real` (the single-walk edge-position split)
summed over the endpoint `w`, with the `w`-sum moved inside onto the suffix count. -/
theorem sum_tailStat_eq_edge_factor [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i < j)
    (K : ℕ) (hk : j - i ≤ K) (m' : V) :
    (∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength K m' w,
        P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) =
      ∑ a : V, ∑ b : V,
        ((P.toGraph.finsetWalkLength (j - i - 1) m' a).card : ℝ) *
          (((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            ((∑ w : V,
                ((P.toGraph.finsetWalkLength (K - (j - i - 1) - 1) b w).card : ℝ)) *
              (P.ZiKernel t sigmaTilde a b : ℝ))) := by
  classical
  -- Edge position `k = j-i-1`; `tailStat ⟨m',w,r'⟩ = ZiKernel (r'.getVert k) (r'.getVert (k+1))`.
  have hpos : (j - i - 1) + 1 ≤ K := by omega
  have hstep : ∀ w : V,
      (∑ r' ∈ P.toGraph.finsetWalkLength K m' w,
          P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) =
        ∑ a : V, ∑ b : V,
          ((P.toGraph.finsetWalkLength (j - i - 1) m' a).card : ℝ) *
            (((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
              (((P.toGraph.finsetWalkLength (K - (j - i - 1) - 1) b w).card : ℝ) *
                (P.ZiKernel t sigmaTilde a b : ℝ))) := by
    intro w
    -- `tailStat ⟨m',w,r'⟩ = (fun a b => ZiKernel a b) (r'.getVert (j-i-1)) (r'.getVert (j-i-1+1))`.
    have hcongr : ∀ r' ∈ P.toGraph.finsetWalkLength K m' w,
        P.tailStat t sigmaTilde i j ⟨m', w, r'⟩ =
          (fun a b => (P.ZiKernel t sigmaTilde a b : ℝ))
            (r'.getVert (j - i - 1)) (r'.getVert ((j - i - 1) + 1)) := by
      intro r' _
      unfold tailStat
      have hjj : (j - i - 1) + 1 = j - i := by omega
      rw [hjj]
    rw [Finset.sum_congr rfl hcongr]
    exact sum_walk_edge_pos_factor_real P.toGraph K (j - i - 1) hpos m' w
      (fun a b => (P.ZiKernel t sigmaTilde a b : ℝ))
  rw [Finset.sum_congr rfl fun w _ => hstep w]
  -- Swap the outer `w`-sum inside to collapse onto the suffix count `∑_w #(WL … b w)`.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]

/-- **Suffix-count collapse.**  Specializing
`sum_tailStat_eq_edge_factor` to a `d`-regular graph, the endpoint `w`-sum of the
suffix count is the row-sum `∑_w #(WL (K-k-1) b w) = d^{K-k-1}`
(`sum_card_finsetWalkLength_eq_pow`), constant in `b`.  So the conditional `F`-hit
sum is `d^{K-k-1}` times the edge-position walk-count · `ZiKernel` sum
(`k := j-i-1`):

  `∑_w ∑_{r'∈WL K m' w} tailStat ⟨m',w,r'⟩
     = d^{K-k-1} · ∑_a ∑_b #(WL k m' a)·#(WL 1 a b)·ZiKernel a b`.

The inner double sum is the `T = {m'}` case of the spectral readout
`inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec` with `g := fWeight`, see
`edge_factor_eq_pow_inner`. -/
theorem sum_tailStat_eq_pow_edge_factor [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i < j)
    (K : ℕ) (hk : j - i ≤ K) (m' : V) :
    (∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength K m' w,
        P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) =
      (P.d ^ (K - (j - i - 1) - 1) : ℝ) * ∑ a : V, ∑ b : V,
        ((P.toGraph.finsetWalkLength (j - i - 1) m' a).card : ℝ) *
          (((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            (P.ZiKernel t sigmaTilde a b : ℝ)) := by
  rw [sum_tailStat_eq_edge_factor P t sigmaTilde i j hij K hk m']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsuf : (∑ w : V,
      ((P.toGraph.finsetWalkLength (K - (j - i - 1) - 1) b w).card : ℝ)) =
      (P.d ^ (K - (j - i - 1) - 1) : ℝ) := by
    rw [← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow]
    push_cast; ring
  rw [hsuf]; ring

/-- The **post-edge `F`-incidence weight** `fWeight a = ∑_b #(WL 1 a b)·ZiKernel a b`:
the number of `F`-darts leaving `a` (the length-`1` walks `a → b` whose step is in
`F`).  Placed at the edge position, it turns the edge-factored conditional `F`-hit sum
into a quadratic form in `genVec fWeight` (`edge_factor_eq_pow_inner`). -/
noncomputable def fWeight [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (a : V) : ℝ :=
  ∑ b : V, ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
    (P.ZiKernel t sigmaTilde a b : ℝ)

/-- **The `σ`-generic post-edge `F`-incidence weight.**
Same shape as `fWeight`, parameterized by an explicit assignment `σ` via
`ZiKernelOn` rather than the hard-coded `popularOpinion` decoder. -/
noncomputable def fWeightOn (P : PoweringData V S) (σ : Assignment V S) (a : V) :
    ℝ :=
  ∑ b : V, ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
    (P.ZiKernelOn σ a b : ℝ)

/-- `fWeight` is `fWeightOn` at the decoder `popularOpinion`. -/
theorem fWeight_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.fWeight t sigmaTilde = P.fWeightOn (P.popularOpinion t sigmaTilde) := by
  funext a
  unfold fWeight fWeightOn
  simp_rw [P.ZiKernel_eq_on]

/-- **Edge-factored sum as a spectral quadratic form.**  For the
`d`-regular base graph (`d > 0`), the edge-position walk-count·`ZiKernel` sum at
start `m'` is the `(d^k)`-rescaled spectral quadratic form of the `k`-th iterate of
the `d`-regular walk operator `normalizedAdj baseGraph (2d)` against the
singleton indicator `𝟙_{m'}` and the `F`-incidence weight `genVec (fWeight)`:

  `∑_a ∑_b #(WL k m' a)·#(WL 1 a b)·ZiKernel a b
     = d^k · ⟪𝟙_{m'}, (normalizedAdj baseGraph (2d))^k (genVec (fWeight))⟫`.

Proven by the spectral readout `inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec`
at `T = {m'}` and the cancellation `d^k·(1/d)^k = 1`. -/
theorem edge_factor_eq_pow_inner [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m' : V) :
    (∑ a : V, ∑ b : V,
        ((P.toGraph.finsetWalkLength k m' a).card : ℝ) *
          (((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            (P.ZiKernel t sigmaTilde a b : ℝ))) =
      (P.d : ℝ) ^ k * ⟪(indicatorVec ({m'} : Finset V)),
        ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
          (genVec (P.fWeight t sigmaTilde))⟫ := by
  rw [inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec P hd k]
  rw [Finset.sum_singleton, ← mul_assoc]
  have hdne : (P.d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_comm ((P.d : ℝ) ^ k) ((P.d : ℝ)⁻¹ ^ k), ← mul_pow,
    inv_mul_cancel₀ hdne, one_pow, one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fWeight, Finset.mul_sum]

/-- **Per-start `tailStat` collapse.**  Chaining
`sum_tailStat_eq_pow_edge_factor` (the `d^{K-k-1}` suffix collapse) with
`edge_factor_eq_pow_inner` (the `d^k`-rescaled singleton quadratic form), the
conditional `F`-hit suffix sum from a fixed start `m'` is the `d^{K-1}`-rescaled
singleton spectral quadratic form (`k := j-i-1`, `K ≥ 1` the suffix length):

  `∑_w ∑_{r'∈WL K m' w} tailStat ⟨m',w,r'⟩
     = d^{K-1} · ⟪𝟙_{m'}, (normalizedAdj baseGraph (2d))^{j-i-1} (genVec fWeight)⟫`.

The two power factors combine as `d^{K-k-1}·d^k = d^{K-1}` (valid since
`k = j-i-1 ≤ K-1`, i.e. `j-i ≤ K`). -/
theorem sum_tailStat_eq_pow_inner [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i < j)
    (K : ℕ) (hk : j - i ≤ K) (hK : 1 ≤ K) (m' : V) :
    (∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength K m' w,
        P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) =
      (P.d : ℝ) ^ (K - 1) * ⟪(indicatorVec ({m'} : Finset V)),
        ((normalizedAdj P.baseGraph (2 * P.d)) ^ (j - i - 1))
          (genVec (P.fWeight t sigmaTilde))⟫ := by
  rw [sum_tailStat_eq_pow_edge_factor P t sigmaTilde i j hij K hk m']
  rw [edge_factor_eq_pow_inner P hd t sigmaTilde (j - i - 1) m']
  rw [← mul_assoc, ← pow_add]
  congr 2
  omega

/-- The **arriving `F`-dart weight** `leftWeight m' = ∑_m #(WL 1 m m')·ZiKernel m m'`:
the number of `F`-darts ending at `m'` (the length-`1` walks `m → m'` whose step is
in `F`).  The vector `genVec leftWeight` is the left argument of the quadratic form in
`numerator_eq_pow_inner`; it is the orientation-reversed analogue of `fWeight`. -/
noncomputable def leftWeight [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (m' : V) : ℝ :=
  ∑ m : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
    (P.ZiKernel t sigmaTilde m m' : ℝ)

/-- **The `σ`-generic arriving `F`-dart weight.**
Same shape as `leftWeight`, parameterized by an explicit assignment `σ` via
`ZiKernelOn` rather than the hard-coded `popularOpinion` decoder. -/
noncomputable def leftWeightOn (P : PoweringData V S) (σ : Assignment V S) (m' : V) :
    ℝ :=
  ∑ m : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
    (P.ZiKernelOn σ m m' : ℝ)

/-- `leftWeight` is `leftWeightOn` at the decoder `popularOpinion`. -/
theorem leftWeight_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.leftWeight t sigmaTilde = P.leftWeightOn (P.popularOpinion t sigmaTilde) := by
  funext m'
  unfold leftWeight leftWeightOn
  simp_rw [P.ZiKernel_eq_on]

/-- **The numerator as one quadratic form.**  The numerator of
`expectZiZj_eq_rho_tailStat` (the prefix-and-first-edge-weighted sum of the
length-`K` tail statistic, `K := t-(i-1)-1`) equals a single
`d`-power-scaled quadratic form of the `(j-i-1)`-th iterate of the `d`-regular
walk operator `normalizedAdj baseGraph (2d)` against the arriving-`F`-dart left mark
`genVec leftWeight` and the leaving-`F`-dart start vector `genVec fWeight`:

  `∑_u ∑_m ∑_{q∈WL(i-1) u m} ∑_{m'} ∑_{p∈WL 1 m m'} ∑_w ∑_{r'∈WL K m' w}
      (ZiKernel m m')·tailStat ⟨m',w,r'⟩
   = d^{(i-1)+(K-1)} · ⟪genVec leftWeight, M^{j-i-1} (genVec fWeight)⟫`.

The prefix `q`-sum collapses via `sum_card_finsetWalkLength_eq_pow_col`
(`∑_u #(WL(i-1) u m) = d^{i-1}`); the first-edge `p`-sum produces `#(WL 1 m m')`,
folded into `leftWeight m'`; the tail sum collapses per `m'` via
`sum_tailStat_eq_pow_inner`; and the per-`m'` singleton forms assemble via
`sum_smul_inner_indicatorVec_singleton`. -/
theorem numerator_eq_pow_inner [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (_hi : 1 ≤ i) (hij : i < j) (hk : j - i ≤ t - (i - 1) - 1)
    (hK : 1 ≤ t - (i - 1) - 1) :
    (∑ u : V, ∑ m : V, ∑ _q ∈ P.toGraph.finsetWalkLength (i - 1) u m,
        ∑ m' : V, ∑ _p ∈ P.toGraph.finsetWalkLength 1 m m',
          ∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength (t - (i - 1) - 1) m' w,
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
              P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) =
      (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
        ⟪genVec (P.leftWeight t sigmaTilde),
          ((normalizedAdj P.baseGraph (2 * P.d)) ^ (j - i - 1))
            (genVec (P.fWeight t sigmaTilde))⟫ := by
  classical
  set K := t - (i - 1) - 1 with hKdef
  set Mv := ((normalizedAdj P.baseGraph (2 * P.d)) ^ (j - i - 1))
      (genVec (P.fWeight t sigmaTilde)) with hMv
  -- Collapse the innermost `(w, r')` tail sum per `m'` to `d^{K-1}·⟪𝟙_{m'}, Mv⟫`,
  -- and pull the constant `ZiKernel m m'` out of the (p,m')-block.
  have hinner : ∀ u m : V, ∀ q ∈ P.toGraph.finsetWalkLength (i - 1) u m,
      (∑ m' : V, ∑ p ∈ P.toGraph.finsetWalkLength 1 m m',
          ∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength K m' w,
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
              P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) =
        (P.d : ℝ) ^ (K - 1) *
          ∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            ((P.ZiKernel t sigmaTilde m m' : ℝ) *
              ⟪indicatorVec ({m'} : Finset V), Mv⟫) := by
    intro u m q _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    -- pull `ZiKernel m m'` out of the w,r' tail sum.
    have hpull : ∀ p ∈ P.toGraph.finsetWalkLength 1 m m',
        (∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength K m' w,
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
              P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) =
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
            (∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength K m' w,
              P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) := by
      intro p _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hpull]
    -- the summand no longer depends on p; the p-sum is `#(WL 1 m m')` copies.
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [sum_tailStat_eq_pow_inner P hd t sigmaTilde i j hij K hk hK m']
    rw [← hMv]
    ring
  -- The `q`-prefix sum is constant in `q` (`#(WL(i-1) u m)` copies); collapse over `u`.
  rw [Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl (fun q hq => hinner u m q hq)]
  have hqconst : ∀ u m : V,
      (∑ _q ∈ P.toGraph.finsetWalkLength (i - 1) u m,
          (P.d : ℝ) ^ (K - 1) * ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.ZiKernel t sigmaTilde m m' : ℝ) *
                ⟪indicatorVec ({m'} : Finset V), Mv⟫)) =
        ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
          ((P.d : ℝ) ^ (K - 1) * ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.ZiKernel t sigmaTilde m m' : ℝ) *
                ⟪indicatorVec ({m'} : Finset V), Mv⟫)) := by
    intro u m
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl (fun m _ => hqconst u m)]
  -- Swap ∑_u ∑_m → ∑_m ∑_u and collapse ∑_u #(WL(i-1) u m) = d^{i-1}.
  rw [Finset.sum_comm]
  have hcol : ∀ m : V,
      (∑ u : V, ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
          ((P.d : ℝ) ^ (K - 1) * ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.ZiKernel t sigmaTilde m m' : ℝ) *
                ⟪indicatorVec ({m'} : Finset V), Mv⟫))) =
        (P.d : ℝ) ^ (i - 1) *
          ((P.d : ℝ) ^ (K - 1) * ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.ZiKernel t sigmaTilde m m' : ℝ) *
                ⟪indicatorVec ({m'} : Finset V), Mv⟫)) := by
    intro m
    rw [← Finset.sum_mul]
    rw [← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow_col]
    push_cast; ring
  rw [Finset.sum_congr rfl fun m _ => hcol m]
  -- Swap `∑_m ∑_{m'}` to assemble `leftWeight`, then apply the linearity collapse.
  rw [← Finset.mul_sum]
  rw [show (∑ m : V, (P.d : ℝ) ^ (K - 1) * ∑ m' : V,
        ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          ((P.ZiKernel t sigmaTilde m m' : ℝ) *
            ⟪indicatorVec ({m'} : Finset V), Mv⟫)) =
      (P.d : ℝ) ^ (K - 1) * ∑ m' : V,
        (P.leftWeight t sigmaTilde m') * ⟪indicatorVec ({m'} : Finset V), Mv⟫ from ?_]
  · rw [sum_smul_inner_indicatorVec_singleton]
    rw [← mul_assoc, ← pow_add]
  · rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [leftWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

/-- **`E[ZᵢZⱼ]` as one quadratic form.**  Combining the Markov
factorization `expectZiZj_eq_rho_tailStat` (the numerator over `|walkSpace t|`)
with `numerator_eq_pow_inner`, the per-pair second moment is
the `d`-power-rescaled spectral quadratic form of the `d`-regular
walk operator `M = normalizedAdj baseGraph (2d)`:

  `E[ZᵢZⱼ] = d^{(i-1)+(K-1)}/|walkSpace t| ·
       ⟪genVec leftWeight, M^{j-i-1} (genVec fWeight)⟫`,

with `K := t-(i-1)-1`, `leftWeight`/`fWeight` the arriving/leaving `F`-dart weights,
under the index side conditions `1 ≤ i < j`, `j - i ≤ K` and `1 ≤ K`. -/
theorem expectZiZj_eq_pow_inner [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hk : j - i ≤ t - (i - 1) - 1) (hK : 1 ≤ t - (i - 1) - 1) :
    P.expectZiZj t sigmaTilde i j =
      (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
        ⟪genVec (P.leftWeight t sigmaTilde),
          ((normalizedAdj P.baseGraph (2 * P.d)) ^ (j - i - 1))
            (genVec (P.fWeight t sigmaTilde))⟫ /
        ((P.walkSpace t).card : ℝ) := by
  rw [P.expectZiZj_eq_rho_tailStat t sigmaTilde i j hi hij hit hbb]
  rw [P.numerator_eq_pow_inner hd t sigmaTilde i j hi hij hk hK]

/-! ## The `F`-mass of the weights

The two weights `fWeight` (leaving `F`-darts) and `leftWeight` (arriving
`F`-darts) both sum, over all vertices, to the total `F`-dart count
`∑_{darts} ZiKernel = ρ·(d·|V|)` (`ziKernel_dart_sum_eq_rho`).  This fixes
their all-ones averages `statOf fWeight = statOf leftWeight = ρ·d`, the constant in the
stationary main term. -/

/-- The total leaving-`F`-dart mass: `∑_a fWeight a = ∑_{darts} ZiKernel`.  Directly
`sum_wl1_eq_dart_sum` applied to `fWeight`'s defining `#(WL 1)`-weighted sum. -/
theorem sum_fWeight_eq_dart_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ a : V, P.fWeight t sigmaTilde a) =
      ∑ d : P.toGraph.Dart, (P.ZiKernel t sigmaTilde d.fst d.snd : ℝ) := by
  rw [show (∑ a : V, P.fWeight t sigmaTilde a) =
      ∑ a : V, ∑ b : V, ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
        (P.ZiKernel t sigmaTilde a b : ℝ) from rfl]
  exact P.sum_wl1_eq_dart_sum (fun a b => (P.ZiKernel t sigmaTilde a b : ℝ))

/-- The total arriving-`F`-dart mass: `∑_{m'} leftWeight m' = ∑_{darts} ZiKernel`.
The `leftWeight` sum is the swapped-order `#(WL 1)`-weighted double sum, so swap and
apply `sum_wl1_eq_dart_sum`. -/
theorem sum_leftWeight_eq_dart_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ m' : V, P.leftWeight t sigmaTilde m') =
      ∑ d : P.toGraph.Dart, (P.ZiKernel t sigmaTilde d.fst d.snd : ℝ) := by
  rw [show (∑ m' : V, P.leftWeight t sigmaTilde m') =
      ∑ m' : V, ∑ m : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
        (P.ZiKernel t sigmaTilde m m' : ℝ) from rfl]
  rw [Finset.sum_comm]
  exact P.sum_wl1_eq_dart_sum (fun m m' => (P.ZiKernel t sigmaTilde m m' : ℝ))

/-- **The `F`-mass of `fWeight`.**  The weight `fWeight` sums to the
rejecting-fraction-scaled dart count `ρ·(d·|V|)` (`ziKernel_dart_sum_eq_rho`), so
`statOf fWeight = ρ·d`, the stationary main-term constant of Dinur's Prop 6.5. -/
theorem sum_fWeight_eq_rho [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V] :
    (∑ a : V, P.fWeight t sigmaTilde a) =
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        ((P.d * Fintype.card V : ℕ) : ℝ) := by
  rw [sum_fWeight_eq_dart_sum, P.ziKernel_dart_sum_eq_rho t sigmaTilde hd]

/-- The weight `leftWeight` sums to `ρ·(d·|V|)`, so `statOf leftWeight = ρ·d`. -/
theorem sum_leftWeight_eq_rho [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V] :
    (∑ m' : V, P.leftWeight t sigmaTilde m') =
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        ((P.d * Fintype.card V : ℕ) : ℝ) := by
  rw [sum_leftWeight_eq_dart_sum, P.ziKernel_dart_sum_eq_rho t sigmaTilde hd]

/-! ## Coordinate bounds and nonnegativity of the weights

The weights are nonnegative and bounded by `d` coordinatewise (a vertex
has at most `d` incident `F`-darts): `0 ≤ fWeight a ≤ d` and `0 ≤ leftWeight m' ≤ d`.
Together with the `F`-mass `∑ = ρd|V|` these give the norm bounds `‖genVec‖² ≤ ρd²|V|`
used in the cross-term bound `crossTerm_le_assembled`. -/

/-- `0 ≤ fWeight a`: a sum of products of nonnegative walk-counts and `{0,1}` `F`
indicators. -/
theorem fWeight_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (a : V) :
    0 ≤ P.fWeight t sigmaTilde a := by
  rw [fWeight]
  apply Finset.sum_nonneg
  intro b _
  positivity

/-- `0 ≤ leftWeight m'`: same nonnegativity for the arriving-`F`-dart weight. -/
theorem leftWeight_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (m' : V) :
    0 ≤ P.leftWeight t sigmaTilde m' := by
  rw [leftWeight]
  apply Finset.sum_nonneg
  intro m _
  positivity

/-- `fWeight a ≤ d`: each step `b` contributes `#(WL 1 a b)·ZiKernel a b ≤ [Adj a b]`
(both `≤ 1`), so the `b`-sum is at most the degree `∑_b [Adj a b] = d`. -/
theorem fWeight_le_d [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (a : V) :
    P.fWeight t sigmaTilde a ≤ (P.d : ℝ) := by
  classical
  rw [fWeight]
  have hterm : ∀ b : V, ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
      (P.ZiKernel t sigmaTilde a b : ℝ) ≤
        (if P.toGraph.Adj a b then (1 : ℝ) else 0) := by
    intro b
    rw [card_finsetWalkLength_one_real]
    by_cases hadj : P.toGraph.Adj a b
    · rw [ite_eq_left hadj, one_mul]
      have : P.ZiKernel t sigmaTilde a b < 2 := P.ziKernel_lt_two t sigmaTilde a b
      have h1 : (P.ZiKernel t sigmaTilde a b : ℝ) ≤ 1 := by
        rw [ZiKernel]; dsimp only; split <;> norm_num
      exact h1
    · rw [ite_eq_right hadj, zero_mul]
  refine le_trans (Finset.sum_le_sum fun b _ => hterm b) ?_
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun b => P.toGraph.Adj a b) =
      P.toGraph.neighborFinset a := by
    ext b; simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, P.regular.degree_eq a]

/-- `leftWeight m' ≤ d`: symmetric coordinate bound for the arriving-`F`-dart
weight, `∑_m #(WL 1 m m')·ZiKernel m m' ≤ ∑_m [Adj m m'] = d` (incoming degree). -/
theorem leftWeight_le_d [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (m' : V) :
    P.leftWeight t sigmaTilde m' ≤ (P.d : ℝ) := by
  classical
  rw [leftWeight]
  have hterm : ∀ m : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernel t sigmaTilde m m' : ℝ) ≤
        (if P.toGraph.Adj m m' then (1 : ℝ) else 0) := by
    intro m
    rw [card_finsetWalkLength_one_real]
    by_cases hadj : P.toGraph.Adj m m'
    · rw [ite_eq_left hadj, one_mul]
      have h1 : (P.ZiKernel t sigmaTilde m m' : ℝ) ≤ 1 := by
        rw [ZiKernel]; dsimp only; split <;> norm_num
      exact h1
    · rw [ite_eq_right hadj, zero_mul]
  refine le_trans (Finset.sum_le_sum fun m _ => hterm m) ?_
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun m => P.toGraph.Adj m m') =
      P.toGraph.neighborFinset m' := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, P.regular.degree_eq m']

/-! ## Norm bounds `‖genVec ·‖² ≤ ρ·d²·|V|` for the weights

Combining the coordinate bound `· ≤ d` with the `F`-mass `∑ · = ρd|V|`, the
sum-of-squares inequality `∑ g² ≤ d·∑ g` gives `‖genVec leftWeight‖²,
‖genVec fWeight‖² ≤ ρ·d²·|V|`.  By Pythagoras the perpendicular part inherits the
bound: `‖perpVec fWeight‖² ≤ ρ·d²·|V|`.  Divided by the prefactor `|V|·d²` of
`expectZiZj_eq_pow_inner`, these give the factor `ρ` in the cross-term bound. -/

/-- `‖genVec fWeight‖² ≤ ρ·d²·|V|`. -/
theorem norm_sq_genVec_fWeight_le [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V] :
    ‖genVec (P.fWeight t sigmaTilde)‖ ^ 2 ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [norm_sq_genVec]
  have hsq : ∑ a : V, (P.fWeight t sigmaTilde a) ^ 2 ≤
      (P.d : ℝ) * ∑ a : V, P.fWeight t sigmaTilde a :=
    sum_sq_le_bound_mul_sum (P.fWeight t sigmaTilde) (P.d : ℝ)
      (P.fWeight_nonneg t sigmaTilde) (P.fWeight_le_d t sigmaTilde)
  rw [P.sum_fWeight_eq_rho t sigmaTilde hd] at hsq
  refine le_trans hsq ?_
  push_cast
  ring_nf
  rfl

/-- `‖genVec leftWeight‖² ≤ ρ·d²·|V|`. -/
theorem norm_sq_genVec_leftWeight_le [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V] :
    ‖genVec (P.leftWeight t sigmaTilde)‖ ^ 2 ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [norm_sq_genVec]
  have hsq : ∑ m' : V, (P.leftWeight t sigmaTilde m') ^ 2 ≤
      (P.d : ℝ) * ∑ m' : V, P.leftWeight t sigmaTilde m' :=
    sum_sq_le_bound_mul_sum (P.leftWeight t sigmaTilde) (P.d : ℝ)
      (P.leftWeight_nonneg t sigmaTilde) (P.leftWeight_le_d t sigmaTilde)
  rw [P.sum_leftWeight_eq_rho t sigmaTilde hd] at hsq
  refine le_trans hsq ?_
  push_cast
  ring_nf
  rfl

/-- `‖perpVec fWeight‖² ≤ ρ·d²·|V|` (Pythagoras inherits the start-vector bound). -/
theorem norm_sq_perpVec_fWeight_le [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V] :
    ‖perpVec (P.fWeight t sigmaTilde)‖ ^ 2 ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) :=
  le_trans (norm_sq_perpVec_le_norm_sq_genVec (P.fWeight t sigmaTilde))
    (P.norm_sq_genVec_fWeight_le t sigmaTilde hd)

/-! ## The stationary value and the Cauchy–Schwarz bound on the perpendicular part

We split the quadratic form `Q = ⟪genVec leftWeight, M^k (genVec fWeight)⟫`
at `genVec fWeight = statOf fWeight • 𝟙 + perpVec fWeight`:

* the **stationary value** `⟪genVec leftWeight, M^k (statOf fWeight • 𝟙)⟫
   = statOf fWeight · ∑ leftWeight = ρ²·d²·|V|` (`M^k` fixes `𝟙`, and both masses
   are `ρd|V|`); divided by the prefactor `|V|·d²` this is `ρ²`;
* the **perpendicular part** `⟪genVec leftWeight, M^k (perpVec fWeight)⟫
   ≤ ‖genVec leftWeight‖·(λ/2d)^k·‖perpVec fWeight‖ ≤ ρ·d²·|V|·(λ/2d)^k`
  (Cauchy–Schwarz, spectral decay and the two norm bounds); divided by `|V|·d²`,
  `ρ·(λ/2d)^k`.  The decay uses the hypotheses that the top eigenvector is a multiple of `𝟙`
  (`hb`) and that the other eigenvalues are at most `λ` in absolute value (`hgap`). -/

/-- `⟪genVec c, 𝟙⟫ = ∑ c` (the all-ones quadratic form reads off the total mass). -/
theorem inner_genVec_allOnes (c : V → ℝ) :
    ⟪genVec c, indicatorVec (Finset.univ : Finset V)⟫ = ∑ w : V, c w := by
  rw [inner_eq_sum_coord]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [genVec_apply, indicatorVec_apply, ite_eq_left (Finset.mem_univ w), mul_one]

/-- **Stationary value.**  The stationary component of the
quadratic form is `ρ²·d²·|V|`:

  `⟪genVec leftWeight, M^k (statOf fWeight • 𝟙)⟫ = ρ²·d²·|V|`.

`M^k` fixes `statOf fWeight • 𝟙`; the resulting `statOf fWeight ·
∑ leftWeight` evaluates to `(ρd)·(ρd|V|) = ρ²d²|V|` via `sum_leftWeight_eq_rho` and
`statOf fWeight = ρd`. -/
theorem stationary_value [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V]
    (k : ℕ) :
    ⟪genVec (P.leftWeight t sigmaTilde),
        ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
          (statOf (P.fWeight t sigmaTilde) •
            indicatorVec (Finset.univ : Finset V))⟫ =
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph ^ 2 *
        ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [inner_indicatorVec_normalizedAdj_pow_smul_allOnes_general P.baseGraph (2 * P.d)
    (by omega) P.isRegularWithLoops_baseGraph_two_mul k _ _]
  rw [inner_genVec_allOnes, P.sum_leftWeight_eq_rho t sigmaTilde hd]
  -- statOf fWeight = (∑ fWeight)/|V| = ρd|V|/|V| = ρd.
  have hVne : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [statOf, P.sum_fWeight_eq_rho t sigmaTilde hd]
  push_cast
  field_simp

/-- **Cauchy–Schwarz bound on the perpendicular part.**  If the top eigenvector `b i₀` is
`cc • 𝟙` (`hb`) and every other eigenvalue has absolute value at most `λ ≤ 2d` (`hgap`), then

  `⟪genVec leftWeight, M^k (perpVec fWeight)⟫
     ≤ ‖genVec leftWeight‖ · (λ/2d)^k · ‖perpVec fWeight‖`.

Cauchy–Schwarz (`real_inner_le_norm`) bounds the inner product by the norm product,
and `normalizedAdj_pow_perp_norm_le` decays the iterate of the perpendicular part by
`(λ/2d)^k`, using `eigenCoord_perpVec_eq_zero` for the vanishing top coordinate.
The degree parameter is `2d` (the `d`-regular walk operator). -/
theorem perp_cap [Nonempty S] (P : PoweringData V S)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam2d : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) :
    ⟪genVec (P.leftWeight t sigmaTilde),
        ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
          (perpVec (P.fWeight t sigmaTilde))⟫ ≤
      ‖genVec (P.leftWeight t sigmaTilde)‖ *
        (lam / (2 * P.d)) ^ k * ‖perpVec (P.fWeight t sigmaTilde)‖ := by
  have hcs : ⟪genVec (P.leftWeight t sigmaTilde),
      ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
        (perpVec (P.fWeight t sigmaTilde))⟫ ≤
      ‖genVec (P.leftWeight t sigmaTilde)‖ *
        ‖((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
          (perpVec (P.fWeight t sigmaTilde))‖ :=
    real_inner_le_norm _ _
  have hperp : P.baseGraph.eigenCoord (perpVec (P.fWeight t sigmaTilde)) i₀ = 0 :=
    eigenCoord_perpVec_eq_zero P.baseGraph (P.fWeight t sigmaTilde) i₀ cc hb
  have hcast : lam ≤ ((2 * P.d : ℕ) : ℝ) := by push_cast; exact hlam2d
  have hdecay := normalizedAdj_pow_perp_norm_le P.baseGraph (2 * P.d) lam hlam0 hcast
    i₀ hgap (perpVec (P.fWeight t sigmaTilde)) hperp k
  -- ‖M^k xperp‖ ≤ (lam/2d)^k·‖xperp‖, so the norm product is bounded.
  refine le_trans hcs ?_
  have hnn : (0 : ℝ) ≤ ‖genVec (P.leftWeight t sigmaTilde)‖ := norm_nonneg _
  have hstep : ‖genVec (P.leftWeight t sigmaTilde)‖ *
      ‖((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
        (perpVec (P.fWeight t sigmaTilde))‖ ≤
      ‖genVec (P.leftWeight t sigmaTilde)‖ *
        ((lam / ((2 * P.d : ℕ) : ℝ)) ^ k * ‖perpVec (P.fWeight t sigmaTilde)‖) :=
    mul_le_mul_of_nonneg_left hdecay hnn
  refine le_trans hstep ?_
  have hcast2 : ((2 * P.d : ℕ) : ℝ) = 2 * P.d := by push_cast; ring
  rw [hcast2, ← mul_assoc]

omit [DecidableEq V] in
/-- Elementary: `a·b ≤ B` when `0 ≤ a`, `0 ≤ b`, `a² ≤ B`, `b² ≤ B`, `0 ≤ B`.  Used
to cap the norm product `‖genVec leftWeight‖·‖perpVec fWeight‖ ≤ ρd²|V|`. -/
theorem mul_le_of_sq_le {a b B : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hB : 0 ≤ B)
    (haB : a ^ 2 ≤ B) (hbB : b ^ 2 ≤ B) : a * b ≤ B := by
  nlinarith [mul_nonneg _ha _hb, sq_nonneg (a - b), sq_nonneg (a + b)]

/-- **The cross-term bound.**  For middle indices `1 ≤ i < j`
(with the index side conditions `hit`, `hbb`, `hk`, `hK` of `expectZiZj_eq_pow_inner`), if the
top eigenvector of the base graph is a multiple of `𝟙` (`hb`) and every other eigenvalue has
absolute value at most `λ`, where `0 ≤ λ ≤ d`, then

  `E[ZᵢZⱼ] ≤ ρ · (ρ + (λ/(2d))^{j-i-1})`.

Proof: `expectZiZj_eq_pow_inner` writes
`E[ZᵢZⱼ] = d^{(i-1)+(K-1)}/(|V|·d^t) · Q` with `Q = ⟪genVec leftWeight, M^{j-i-1}
(genVec fWeight)⟫`; the prefactor is `1/(|V|·d²)` (since `(i-1)+(K-1)+2 = t`). Split
`Q` over `genVec fWeight = statOf fWeight•𝟙 + perpVec`: the stationary value `ρ²d²|V|`
(`stationary_value`) gives `ρ²`, and the perpendicular part, bounded by `perp_cap` and
`mul_le_of_sq_le` on the two norm bounds `ρd²|V|`, gives `ρ·(λ/2d)^{j-i-1}`. -/
theorem crossTerm_le_assembled [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    [Nonempty V] (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hk : j - i ≤ t - (i - 1) - 1) (hK : 1 ≤ t - (i - 1) - 1) :
    P.expectZiZj t sigmaTilde i j ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        (P.rejectingEdgeFrac t sigmaTilde P.baseGraph +
          (lam / (2 * P.d)) ^ (j - i - 1)) := by
  classical
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  set k := j - i - 1 with hkdef
  set Bnorm := ρ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) with hBnorm
  -- Rewrite E[ZiZj] via the collapse.
  rw [P.expectZiZj_eq_pow_inner hd t sigmaTilde i j hi hij hit hbb hk hK]
  -- Split the quadratic form at genVec fWeight = statOf fWeight • 𝟙 + perpVec fWeight.
  rw [genVec_eq_meanVec_add_perpVec (P.fWeight t sigmaTilde)]
  rw [map_add, inner_add_right]
  -- meanVec fWeight = statOf fWeight • 𝟙; identify the stationary value.
  rw [show meanVec (P.fWeight t sigmaTilde) =
      statOf (P.fWeight t sigmaTilde) • indicatorVec (Finset.univ : Finset V) from rfl]
  rw [P.stationary_value t sigmaTilde hd k]
  set pre := (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) with hpre
  set wcard := ((P.walkSpace t).card : ℝ) with hwcard
  set perpInner := ⟪genVec (P.leftWeight t sigmaTilde),
      ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
        (perpVec (P.fWeight t sigmaTilde))⟫ with hperpInner
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, rejectingEdgeFrac]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- wcard = |V|·d^t.
  have hwc : wcard = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t := by
    rw [hwcard, P.walkSpace_card_eq_pow]; push_cast; ring
  have hwcpos : 0 < wcard := by rw [hwc]; positivity
  -- pre·d² = d^t (since (i-1)+(K-1)+2 = t).
  have hpre2 : pre * (P.d : ℝ) ^ 2 = (P.d : ℝ) ^ t := by
    rw [hpre, ← pow_add]
    congr 1
    omega
  -- perpInner ≤ Bnorm·(lam/2d)^k.
  have hperp_le : perpInner ≤ Bnorm * (lam / (2 * P.d)) ^ k := by
    have hcap := P.perp_cap lam hlam0 (by linarith) i₀ cc hb hgap t
      sigmaTilde k
    rw [← hperpInner] at hcap
    refine le_trans hcap ?_
    -- ‖genVec leftWeight‖·(lam/2d)^k·‖perpVec fWeight‖ ≤ Bnorm·(lam/2d)^k.
    have hpownn : (0 : ℝ) ≤ (lam / (2 * P.d)) ^ k :=
      pow_nonneg (div_nonneg hlam0 (by positivity)) k
    have hnormprod : ‖genVec (P.leftWeight t sigmaTilde)‖ *
        ‖perpVec (P.fWeight t sigmaTilde)‖ ≤ Bnorm := by
      refine mul_le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_
      · rw [hBnorm]; positivity
      · rw [hBnorm]; exact P.norm_sq_genVec_leftWeight_le t sigmaTilde hd
      · rw [hBnorm]; exact P.norm_sq_perpVec_fWeight_le t sigmaTilde hd
    calc ‖genVec (P.leftWeight t sigmaTilde)‖ * (lam / (2 * P.d)) ^ k *
          ‖perpVec (P.fWeight t sigmaTilde)‖
        = (‖genVec (P.leftWeight t sigmaTilde)‖ *
            ‖perpVec (P.fWeight t sigmaTilde)‖) * (lam / (2 * P.d)) ^ k := by ring
      _ ≤ Bnorm * (lam / (2 * P.d)) ^ k :=
          mul_le_mul_of_nonneg_right hnormprod hpownn
  -- Numerator bound: pre·(ρ²d²|V| + perpInner) ≤ pre·(ρ²d²|V| + Bnorm·(lam/2d)^k).
  rw [div_le_iff₀ hwcpos]
  have hprenn : 0 ≤ pre := by rw [hpre]; positivity
  have hnum : pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) + perpInner) ≤
      pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) +
        Bnorm * (lam / (2 * P.d)) ^ k) := by
    apply mul_le_mul_of_nonneg_left _ hprenn
    linarith [hperp_le]
  refine le_trans hnum ?_
  -- `pre·(ρ²d²|V| + ρd²|V|·(λ/2d)^k) = ρ(ρ+(λ/2d)^k)·(pre·d²·|V|)`
  --   `= ρ(ρ+(λ/2d)^k)·(d^t·|V|)`.
  rw [hBnorm, hwc]
  have hfactor : pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) +
        ρ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) * (lam / (2 * P.d)) ^ k) =
      (ρ * (ρ + (lam / (2 * P.d)) ^ k)) *
        ((pre * (P.d : ℝ) ^ 2) * (Fintype.card V : ℝ)) := by ring
  rw [hfactor, hpre2]
  apply le_of_eq
  ring

/-! ## The weight lemmas for an arbitrary assignment `σ`

These are versions of `sum_fWeight_eq_rho`, `sum_leftWeight_eq_rho`, and the nonnegativity,
coordinate and norm bounds above for an arbitrary assignment `σ` in place of the
`popularOpinion` decoder, with `fWeight t sigmaTilde` → `fWeightOn σ`,
`leftWeight t sigmaTilde` → `leftWeightOn σ`, and
`rejectingEdgeFrac t sigmaTilde P.baseGraph` → `P.baseGraph.unsatFracOn σ`.

`PCP.Dinur.SelfLoop.FirstMoment` (which proves `ziKernel_dart_sum_eq_unsatFracOn`) imports
this file, so the `σ`-generic dart-sum identity is proved here under names ending in `_kv`, so
that the two do not clash where both are imported.  The proofs follow the chain
`indicator_unsat_eq_ziKernel`, `card_unsatEdges_baseGraph_eq`,
`rejectingEdgeFrac_baseGraph_eq` of `PCP.Dinur.Amplification.BaseGraphBridge` at
`ZiKernelOn σ`. -/

omit [Fintype S] in
/-- **`σ`-generic per-dart indicator identity.**  The analogue of
`BaseGraphBridge.indicator_unsat_eq_ziKernel` at an arbitrary decoder `σ`. -/
theorem indicator_unsat_eq_ziKernelOn_kv (P : PoweringData V S) (σ : Assignment V S)
    (d : P.toGraph.Dart) :
    (if ¬ SatisfiesEdge σ
        ({ fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd } : ConstraintEdge V S)
      then (1 : ℕ) else 0) =
      P.ZiKernelOn σ d.fst d.snd := by
  rw [ZiKernelOn]
  refine if_congr ?_ rfl rfl
  rw [satisfiesEdge_baseGraph_iff]
  constructor
  · intro hrej; exact ⟨d.adj, hrej⟩
  · intro h; exact h.2

omit [Fintype S] in
/-- **`σ`-generic `F`-count ↔ `ZiKernelOn` sum.** -/
theorem card_unsatEdges_baseGraph_eqOn_kv (P : PoweringData V S) (σ : Assignment V S) :
    Multiset.card (P.baseGraph.unsatEdges σ) =
      ∑ d : P.toGraph.Dart, P.ZiKernelOn σ d.fst d.snd := by
  classical
  rw [ConstraintGraph.unsatEdges, baseGraph, ← Multiset.countP_eq_card_filter,
    Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact P.indicator_unsat_eq_ziKernelOn_kv σ d

omit [Fintype S] in
/-- **`σ`-generic rejecting fraction as the single-step `ZiKernelOn` average.** -/
theorem unsatFracOn_baseGraph_eqOn_kv (P : PoweringData V S) (σ : Assignment V S) :
    P.baseGraph.unsatFracOn σ =
      (∑ d : P.toGraph.Dart, (P.ZiKernelOn σ d.fst d.snd : ℝ)) /
        ((P.d * Fintype.card V : ℕ) : ℝ) := by
  unfold ConstraintGraph.unsatFracOn ConstraintGraph.unsatCount
  rw [card_unsatEdges_baseGraph_eqOn_kv, numEdges_baseGraph_eq_card_mul, Nat.cast_sum]

omit [Fintype S] in
/-- **`σ`-generic edge factor `= unsatFracOn σ · (d·|V|)`.** -/
theorem ziKernelOn_dart_sum_eq_unsatFracOn_kv (P : PoweringData V S)
    (σ : Assignment V S) (hd : 0 < P.d) [Nonempty V] :
    (∑ d : P.toGraph.Dart, (P.ZiKernelOn σ d.fst d.snd : ℝ)) =
      P.baseGraph.unsatFracOn σ * ((P.d * Fintype.card V : ℕ) : ℝ) := by
  rw [P.unsatFracOn_baseGraph_eqOn_kv σ]
  have hpos : ((P.d * Fintype.card V : ℕ) : ℝ) ≠ 0 := by
    have : 0 < P.d * Fintype.card V := Nat.mul_pos hd Fintype.card_pos
    exact_mod_cast this.ne'
  field_simp

omit [Fintype S] in
/-- The total leaving-`F`-dart mass at `σ`: `∑_a fWeightOn σ a = ∑_{darts} ZiKernelOn σ`. -/
theorem sum_fWeightOn_eq_dart_sum (P : PoweringData V S) (σ : Assignment V S) :
    (∑ a : V, P.fWeightOn σ a) =
      ∑ d : P.toGraph.Dart, (P.ZiKernelOn σ d.fst d.snd : ℝ) := by
  rw [show (∑ a : V, P.fWeightOn σ a) =
      ∑ a : V, ∑ b : V, ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
        (P.ZiKernelOn σ a b : ℝ) from rfl]
  exact P.sum_wl1_eq_dart_sum (fun a b => (P.ZiKernelOn σ a b : ℝ))

omit [Fintype S] in
/-- The total arriving-`F`-dart mass at `σ`:
`∑_{m'} leftWeightOn σ m' = ∑_{darts} ZiKernelOn σ`. -/
theorem sum_leftWeightOn_eq_dart_sum (P : PoweringData V S) (σ : Assignment V S) :
    (∑ m' : V, P.leftWeightOn σ m') =
      ∑ d : P.toGraph.Dart, (P.ZiKernelOn σ d.fst d.snd : ℝ) := by
  rw [show (∑ m' : V, P.leftWeightOn σ m') =
      ∑ m' : V, ∑ m : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
        (P.ZiKernelOn σ m m' : ℝ) from rfl]
  rw [Finset.sum_comm]
  exact P.sum_wl1_eq_dart_sum (fun m m' => (P.ZiKernelOn σ m m' : ℝ))

omit [Fintype S] in
/-- `∑_a fWeightOn σ a = unsatFracOn σ · (d·|V|)`; the analogue of `sum_fWeight_eq_rho`. -/
theorem sum_fWeightOn_eq (P : PoweringData V S) (σ : Assignment V S) (hd : 0 < P.d)
    [Nonempty V] :
    (∑ a : V, P.fWeightOn σ a) =
      P.baseGraph.unsatFracOn σ * ((P.d * Fintype.card V : ℕ) : ℝ) := by
  rw [sum_fWeightOn_eq_dart_sum, P.ziKernelOn_dart_sum_eq_unsatFracOn_kv σ hd]

omit [Fintype S] in
/-- `∑_{m'} leftWeightOn σ m' = unsatFracOn σ · (d·|V|)`; the analogue of
`sum_leftWeight_eq_rho`. -/
theorem sum_leftWeightOn_eq (P : PoweringData V S) (σ : Assignment V S) (hd : 0 < P.d)
    [Nonempty V] :
    (∑ m' : V, P.leftWeightOn σ m') =
      P.baseGraph.unsatFracOn σ * ((P.d * Fintype.card V : ℕ) : ℝ) := by
  rw [sum_leftWeightOn_eq_dart_sum, P.ziKernelOn_dart_sum_eq_unsatFracOn_kv σ hd]

omit [Fintype S] in
/-- `0 ≤ fWeightOn σ a`. -/
theorem fWeightOn_nonneg (P : PoweringData V S) (σ : Assignment V S) (a : V) :
    0 ≤ P.fWeightOn σ a := by
  rw [fWeightOn]
  apply Finset.sum_nonneg
  intro b _
  positivity

omit [Fintype S] in
/-- `0 ≤ leftWeightOn σ m'`. -/
theorem leftWeightOn_nonneg (P : PoweringData V S) (σ : Assignment V S) (m' : V) :
    0 ≤ P.leftWeightOn σ m' := by
  rw [leftWeightOn]
  apply Finset.sum_nonneg
  intro m _
  positivity

omit [Fintype S] in
/-- `fWeightOn σ a ≤ d`; the analogue of `fWeight_le_d`. -/
theorem fWeightOn_le_d (P : PoweringData V S) (σ : Assignment V S) (a : V) :
    P.fWeightOn σ a ≤ (P.d : ℝ) := by
  classical
  rw [fWeightOn]
  have hterm : ∀ b : V, ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
      (P.ZiKernelOn σ a b : ℝ) ≤
        (if P.toGraph.Adj a b then (1 : ℝ) else 0) := by
    intro b
    rw [card_finsetWalkLength_one_real]
    by_cases hadj : P.toGraph.Adj a b
    · rw [ite_eq_left hadj, one_mul]
      have h1 : (P.ZiKernelOn σ a b : ℝ) ≤ 1 := by
        rw [ZiKernelOn]; split <;> norm_num
      exact h1
    · rw [ite_eq_right hadj, zero_mul]
  refine le_trans (Finset.sum_le_sum fun b _ => hterm b) ?_
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun b => P.toGraph.Adj a b) =
      P.toGraph.neighborFinset a := by
    ext b; simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, P.regular.degree_eq a]

omit [Fintype S] in
/-- `leftWeightOn σ m' ≤ d`; the analogue of `leftWeight_le_d`. -/
theorem leftWeightOn_le_d (P : PoweringData V S) (σ : Assignment V S) (m' : V) :
    P.leftWeightOn σ m' ≤ (P.d : ℝ) := by
  classical
  rw [leftWeightOn]
  have hterm : ∀ m : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernelOn σ m m' : ℝ) ≤
        (if P.toGraph.Adj m m' then (1 : ℝ) else 0) := by
    intro m
    rw [card_finsetWalkLength_one_real]
    by_cases hadj : P.toGraph.Adj m m'
    · rw [ite_eq_left hadj, one_mul]
      have h1 : (P.ZiKernelOn σ m m' : ℝ) ≤ 1 := by
        rw [ZiKernelOn]; split <;> norm_num
      exact h1
    · rw [ite_eq_right hadj, zero_mul]
  refine le_trans (Finset.sum_le_sum fun m _ => hterm m) ?_
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun m => P.toGraph.Adj m m') =
      P.toGraph.neighborFinset m' := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, P.regular.degree_eq m']

omit [Fintype S] in
/-- `‖genVec (fWeightOn σ)‖² ≤ unsatFracOn σ · d²·|V|`; the analogue of
`norm_sq_genVec_fWeight_le`. -/
theorem norm_sq_genVec_fWeightOn_le (P : PoweringData V S) (σ : Assignment V S)
    (hd : 0 < P.d) [Nonempty V] :
    ‖genVec (P.fWeightOn σ)‖ ^ 2 ≤
      P.baseGraph.unsatFracOn σ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [norm_sq_genVec]
  have hsq : ∑ a : V, (P.fWeightOn σ a) ^ 2 ≤
      (P.d : ℝ) * ∑ a : V, P.fWeightOn σ a :=
    sum_sq_le_bound_mul_sum (P.fWeightOn σ) (P.d : ℝ)
      (P.fWeightOn_nonneg σ) (P.fWeightOn_le_d σ)
  rw [P.sum_fWeightOn_eq σ hd] at hsq
  refine le_trans hsq ?_
  push_cast
  ring_nf
  rfl

omit [Fintype S] in
/-- `‖genVec (leftWeightOn σ)‖² ≤ unsatFracOn σ · d²·|V|`; the analogue of
`norm_sq_genVec_leftWeight_le`. -/
theorem norm_sq_genVec_leftWeightOn_le (P : PoweringData V S) (σ : Assignment V S)
    (hd : 0 < P.d) [Nonempty V] :
    ‖genVec (P.leftWeightOn σ)‖ ^ 2 ≤
      P.baseGraph.unsatFracOn σ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [norm_sq_genVec]
  have hsq : ∑ m' : V, (P.leftWeightOn σ m') ^ 2 ≤
      (P.d : ℝ) * ∑ m' : V, P.leftWeightOn σ m' :=
    sum_sq_le_bound_mul_sum (P.leftWeightOn σ) (P.d : ℝ)
      (P.leftWeightOn_nonneg σ) (P.leftWeightOn_le_d σ)
  rw [P.sum_leftWeightOn_eq σ hd] at hsq
  refine le_trans hsq ?_
  push_cast
  ring_nf
  rfl

omit [Fintype S] in
/-- `‖perpVec (fWeightOn σ)‖² ≤ unsatFracOn σ · d²·|V|`; the analogue of
`norm_sq_perpVec_fWeight_le` (Pythagoras). -/
theorem norm_sq_perpVec_fWeightOn_le (P : PoweringData V S) (σ : Assignment V S)
    (hd : 0 < P.d) [Nonempty V] :
    ‖perpVec (P.fWeightOn σ)‖ ^ 2 ≤
      P.baseGraph.unsatFracOn σ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) :=
  le_trans (norm_sq_perpVec_le_norm_sq_genVec (P.fWeightOn σ))
    (P.norm_sq_genVec_fWeightOn_le σ hd)

end PoweringData

end
end PCP.Dinur
