import PCP.Dinur.Powering.WalkFactorization
import PCP.Dinur.Amplification.MomentBounds
import PCP.Dinur.Amplification.SuffixFactorization
import PCP.Dinur.Spectral.RandomWalkDecay
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Walk counts and spectral inner products (Dinur §6.2 / Prop 6.5)

This module proves the matrix identities that connect the combinatorial walk-count
factorization of the cross terms in Proposition 6.5 of Dinur, *The PCP theorem by gap
amplification* (`PCP.Dinur.Amplification.SuffixFactorization`) to the spectral decay bound
`randomWalkDecay_prob_le` of `PCP.Dinur.Spectral.RandomWalkDecay` (Prop 2.5 of the paper).

Walk counts live on the loopless `SimpleGraph` `P.toGraph`, whereas the spectral operator
`normalizedAdj` acts via the `ConstraintGraph`'s `adjCountMatrix`.

* **Matrix powers.**  `toEuclideanLin_pow_apply`: the linear
  map `(toEuclideanLin A)^k` is `toEuclideanLin (A^k)`, so
  applying the `k`-th iterate is `mulVec` by `A^k`.  Combined with
  `adjPow_apply_eq_card_walks` (in `WalkFactorization`) this turns a length-`k`
  walk count into a matrix-power entry.

* **Inner product with an indicator.**  `inner_indicatorVec_toEuclideanLin`:
  `⟪𝟙_T, (toEuclideanLin A) v⟫ = ∑_{w ∈ T} (A *ᵥ v) w`, and iterated,
  `inner_indicatorVec_toEuclideanLin_pow`: `⟪𝟙_T, (toEuclideanLin A^k) v⟫ =
  ∑_{w ∈ T} (A^k *ᵥ v) w`.

* **Normalization.**  `normalizedAdj_pow_apply_eq`: the normalized
  operator's `k`-th iterate is `(1/d)^k • toEuclideanLin (A^k)`, so
  `⟪𝟙_T, normalizedAdjᵏ v⟫ = (1/d)^k · ∑_{w∈T} (Aᵏ *ᵥ v) w`
  (`inner_indicatorVec_normalizedAdj_pow`).

* **Walk counts.**  `adjMatrix_pow_mulVec_apply` and `inner_indicatorVec_adjMatrix_pow_walks`
  express these sums for the simple-graph adjacency matrix as walk-count weighted sums.

* **The `ρ · tailStat` form of `E[ZᵢZⱼ]`.**  `expectZiZj_eq_rho_tailStat` combines the suffix
  factorization and the first-edge split of `SuffixFactorization` into one sum.

These facts are used by `KVector.crossTerm_le_assembled` and
`CrossTermClosure.crossTerm_le_closed`, which prove the cross-term bound under
explicit spectral and index conditions.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## Matrix-power semantics of `toEuclideanLin` -/

/-- `(toEuclideanLin A)^k` applied to `v` equals `toEuclideanLin (A^k)` applied to
`v`: the linear-map power corresponds to the matrix power.  Proven by induction on
`k`, unfolding `toEuclideanLin` as the `mulVec` map and using associativity of
matrix multiplication (`Matrix.mulVec_mulVec`). -/
theorem toEuclideanLin_pow_apply (A : Matrix V V ℝ) (k : ℕ)
    (v : EuclideanSpace ℝ V) :
    ((Matrix.toEuclideanLin A) ^ k) v = Matrix.toEuclideanLin (A ^ k) v := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      show WithLp.toLp 2
          (A *ᵥ (WithLp.equiv 2 (V → ℝ)) (WithLp.toLp 2 (A ^ k *ᵥ (WithLp.equiv 2 (V → ℝ)) v)))
        = WithLp.toLp 2 (A ^ (k + 1) *ᵥ (WithLp.equiv 2 (V → ℝ)) v)
      rw [show (WithLp.equiv 2 (V → ℝ)) (WithLp.toLp 2 (A ^ k *ᵥ (WithLp.equiv 2 (V → ℝ)) v))
            = A ^ k *ᵥ (WithLp.equiv 2 (V → ℝ)) v from rfl,
        Matrix.mulVec_mulVec, pow_succ']

/-! ## Inner product against an indicator vector -/

/-- `⟪𝟙_T, w⟫ = ∑_{i ∈ T} w i` for any `w : EuclideanSpace ℝ V`: the inner product
against the indicator of `T` reads off the `T`-restricted coordinate sum. -/
theorem inner_indicatorVec_left (T : Finset V) (w : EuclideanSpace ℝ V) :
    ⟪indicatorVec T, w⟫ = ∑ i ∈ T, w i := by
  classical
  rw [PiLp.inner_apply]
  simp only [indicatorVec_apply, RCLike.inner_apply, conj_trivial]
  simp [Finset.sum_ite_mem, Finset.univ_inter, mul_comm]

/-- `⟪𝟙_T, (toEuclideanLin A) v⟫ = ∑_{w ∈ T} (A *ᵥ v) w` — the single-step
inner-product readout: the inner product of the indicator of `T` against the
matrix image of `v` is the sum over `T` of the matrix-vector product. -/
theorem inner_indicatorVec_toEuclideanLin (A : Matrix V V ℝ) (T : Finset V)
    (v : EuclideanSpace ℝ V) :
    ⟪indicatorVec T, (Matrix.toEuclideanLin A) v⟫ =
      ∑ w ∈ T, (A *ᵥ (WithLp.equiv 2 (V → ℝ)) v) w := by
  rw [inner_indicatorVec_left]
  rfl

/-- `⟪𝟙_T, (toEuclideanLin A^k) v⟫ = ∑_{w ∈ T} (A^k *ᵥ v) w` — the iterated
inner-product readout.  Combines `toEuclideanLin_pow_apply` (powers correspond)
with `inner_indicatorVec_toEuclideanLin` (single-step readout). -/
theorem inner_indicatorVec_toEuclideanLin_pow (A : Matrix V V ℝ) (k : ℕ)
    (T : Finset V) (v : EuclideanSpace ℝ V) :
    ⟪indicatorVec T, ((Matrix.toEuclideanLin A) ^ k) v⟫ =
      ∑ w ∈ T, (A ^ k *ᵥ (WithLp.equiv 2 (V → ℝ)) v) w := by
  rw [toEuclideanLin_pow_apply, inner_indicatorVec_toEuclideanLin]

/-! ## Rescaling by the normalization of `normalizedAdj` -/

/-- `(normalizedAdj G d)^k v = (1/d)^k • toEuclideanLin (A^k) v`: the normalized
operator's `k`-th iterate pulls the scalar `1/d` through the matrix power. -/
theorem normalizedAdj_pow_apply_eq (G : ConstraintGraph V S) (d : ℕ) (k : ℕ)
    (v : EuclideanSpace ℝ V) :
    ((normalizedAdj G d) ^ k) v =
      ((d : ℝ)⁻¹) ^ k • Matrix.toEuclideanLin (G.adjCountMatrix ^ k) v := by
  unfold normalizedAdj
  rw [smul_pow, LinearMap.smul_apply, toEuclideanLin_pow_apply]

/-- `⟪𝟙_T, (normalizedAdj G d)^k v⟫ = (1/d)^k · ∑_{w ∈ T} (A^k *ᵥ v) w`: the
quadratic form of the spectral iterate against
an indicator equals the rescaled `T`-restricted matrix-power coordinate sum.  This
is the form in which the left-hand inner product of `randomWalkDecay_prob_le` is compared
with the combinatorial walk-count sum. -/
theorem inner_indicatorVec_normalizedAdj_pow (G : ConstraintGraph V S) (d : ℕ)
    (k : ℕ) (T : Finset V) (v : EuclideanSpace ℝ V) :
    ⟪indicatorVec T, ((normalizedAdj G d) ^ k) v⟫ =
      ((d : ℝ)⁻¹) ^ k * ∑ w ∈ T, (G.adjCountMatrix ^ k *ᵥ (WithLp.equiv 2 (V → ℝ)) v) w := by
  rw [normalizedAdj_pow_apply_eq, inner_smul_right,
    inner_indicatorVec_toEuclideanLin]

/-! ## The walk-count matrix-vector product (`SimpleGraph.adjMatrix`)

These lemmas express the matrix-vector product `(adjMatrix^k *ᵥ v) w` of the
simple-graph adjacency matrix (whose powers count walks, `adjPow_apply_eq_card_walks`)
as an explicit walk-count weighted sum. -/

omit [DecidableEq V] in
/-- The matrix-vector product entry `(M *ᵥ v) w = ∑_m M w m · v m`. -/
theorem mulVec_apply_eq_sum (M : Matrix V V ℝ) (v : V → ℝ) (w : V) :
    (M *ᵥ v) w = ∑ m : V, M w m * v m := rfl

/-- **Walk-count readout (single matrix power).**  For the simple-graph adjacency
matrix `A = G.adjMatrix ℝ`, the matrix-vector product entry at `w` is the
walk-count weighted sum `∑_m #(length-k walks w→m) · v m`.  This is
`adjPow_apply_eq_card_walks` summed over the inner index. -/
theorem adjMatrix_pow_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V → ℝ) (w : V) :
    ((G.adjMatrix ℝ) ^ k *ᵥ v) w =
      ∑ m : V, ((G.finsetWalkLength k w m).card : ℝ) * v m := by
  rw [mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PCP.Dinur.PoweringData.adjPow_apply_eq_card_walks G ℝ k w m]

/-- **Walk-count readout summed over a target set.**  Summing `adjMatrix_pow_mulVec_apply` over a
target set `T` gives `∑_{w ∈ T} ∑_m #(length-k walks w→m) · v m` — the
`T`-restricted walk-count weighted sum, the combinatorial expression of the
quadratic form `⟪𝟙_T, A^k v⟫` for the simple-graph adjacency. -/
theorem sum_adjMatrix_pow_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V → ℝ) (T : Finset V) :
    (∑ w ∈ T, ((G.adjMatrix ℝ) ^ k *ᵥ v) w) =
      ∑ w ∈ T, ∑ m : V, ((G.finsetWalkLength k w m).card : ℝ) * v m := by
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [adjMatrix_pow_mulVec_apply]

/-- **The simple-graph inner-product walk readout.**  Combining
`inner_indicatorVec_toEuclideanLin_pow` (the spectral readout) with
`adjMatrix_pow_mulVec_apply` (the walk count), the quadratic form of the
simple-graph adjacency power against `𝟙_T` is the `T`-restricted walk-count
weighted sum:

  `⟪𝟙_T, (toEuclideanLin (G.adjMatrix ℝ))^k v⟫
     = ∑_{w ∈ T} ∑_m #(length-k walks w→m) · (v m)`. -/
theorem inner_indicatorVec_adjMatrix_pow_walks (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (T : Finset V) (v : EuclideanSpace ℝ V) :
    ⟪indicatorVec T, ((Matrix.toEuclideanLin (G.adjMatrix ℝ)) ^ k) v⟫ =
      ∑ w ∈ T, ∑ m : V,
        ((G.finsetWalkLength k w m).card : ℝ) * (WithLp.equiv 2 (V → ℝ)) v m := by
  rw [inner_indicatorVec_toEuclideanLin_pow]
  exact sum_adjMatrix_pow_mulVec G k _ T

end ConstraintGraph

/-! ## The `ρ · tailStat` factorization of `E[ZᵢZⱼ]`

Chaining `expectZiZj_eq_suffixAvg` (the Markov suffix
factorization) with `crossSuffix_sum_firstStep` (the first-edge split)
gives `E[ZᵢZⱼ]` as a single prefix-and-first-edge-weighted sum of the length-`(b-1)`
statistic `tailStat`: the `ρ · condProb` numerator of Dinur's Prop 6.5. -/

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- **Combined cross-term factorization.**  For middle indices
`1 ≤ i < j`, the split `t = (i-1) + (t-(i-1))`, and `b := t - (i-1)` with
`1 + (b-1) = b`, the per-pair second moment is the prefix-count and
first-edge-`F`-weighted sum of the length-`(b-1)` tail statistic:

  `E[ZᵢZⱼ] = (∑_u ∑_m ∑_{q∈WL(i-1) u→m} ∑_{m'} ∑_{p∈WL 1 m→m'}
       ∑_w ∑_{r'∈WL(b-1) m'→w} (ZiKernel m m') · tailStat ⟨m',w,r'⟩) / |walkSpace t|`.

The first-edge factor `ZiKernel m m'` is the `ρ`-weight; the inner length-`(b-1)`
`tailStat` sum is the conditional `F`-hit count bounded spectrally in `KVector`.
Proven by `expectZiZj_eq_suffixAvg` then `crossSuffix_sum_firstStep`. -/
theorem expectZiZj_eq_rho_tailStat [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hit : i - 1 + (t - (i - 1)) = t)
    (hb : 1 + (t - (i - 1) - 1) = t - (i - 1)) :
    P.expectZiZj t sigmaTilde i j =
      (∑ u : V, ∑ m : V, ∑ _q ∈ P.toGraph.finsetWalkLength (i - 1) u m,
        ∑ m' : V, ∑ _p ∈ P.toGraph.finsetWalkLength 1 m m',
          ∑ w : V, ∑ r' ∈ P.toGraph.finsetWalkLength (t - (i - 1) - 1) m' w,
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
              P.tailStat t sigmaTilde i j ⟨m', w, r'⟩) /
        ((P.walkSpace t).card : ℝ) := by
  rw [P.expectZiZj_eq_suffixAvg t sigmaTilde i j hi (le_of_lt hij) hit]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun _q _ => ?_
  -- Apply the first-step split to `∑_{r∈WL b m→w} crossSuffixStat ⟨m,w,r⟩`
  -- for each `w`, then move the `m'`-sum past the outer `w`-sum.
  rw [Finset.sum_congr rfl fun w _ =>
    P.crossSuffix_sum_firstStep t sigmaTilde i j hij (t - (i - 1)) hb m w]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_comm (s := P.toGraph.finsetWalkLength 1 m m')
    (t := (Finset.univ : Finset V))]

end PoweringData

end
end PCP.Dinur
