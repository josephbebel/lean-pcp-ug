import PCP.Dinur.SelfLoop.WalkMeasure
import PCP.Dinur.SelfLoop.CrossTerm

/-!
# The collapse `lazy_expectZiZj_eq_pow_inner` and the lazy Prop 6.5 bound

This module proves that the self-looped second moment `lazy_expectZiZj`
(from `PCP.Dinur.SelfLoop.WalkMeasure`) collapses to the lazy spectral quadratic form

  `E_lazy[ZᵢZⱼ] = d^{(i-1)+(K-1)}/|walkSpace t| ·
       ⟪genVec leftWeight, M_lazy^{j-i-1} (genVec fWeight)⟫`,  `M_lazy = lazyNormalizedAdj`,

and hence, via `lazy_crossTerm_quadform_le`, obeys Dinur's Proposition 6.5 bound on the
self-looped walk:

  `E_lazy[ZᵢZⱼ] ≤ ρ·(ρ + (stay + move·λ/(2d))^{j-i-1})`.

`lazy_expectZiZj` is defined as the binomial mixture
`∑_{kg} binomPMF (j-i-1) p kg · ⟪𝟙_{m'}, M_loopless^{kg} (genVec fWeight)⟫` over the number
of non-loop moves in the gap (Dinur Eq (9)–(10)). Its collapse to `M_lazy^{j-i-1}` is the
operator binomial theorem `∑_k binomPMF n p k · M_loopless^k = (stay·I + move·M_loopless)^n`
with `stay = 1−p`, `move = p` (`lazy_binom_gap_collapse`). The lazy second moment differs
from the loopless one. The last section repeats the results for an arbitrary assignment `σ`.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators RealInnerProductSpace
open Matrix Finset

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The operator binomial theorem -/

omit [Fintype S] [DecidableEq S] in
/-- **Operator binomial theorem for the lazy operator** (Dinur Eq (9)–(10), summed).
The binomial mixture of loopless operator powers collapses to the lazy operator power:

  `∑_{k ≤ n} binomPMF n p k · M_loopless^k x
     = (lazyNormalizedAdj baseGraph (2d) (1−p) p)^n x`.

This is `(stay·I + move·M)^n = ∑_k C(n,k) stay^{n−k} move^k M^k` with
`stay = 1−p`, `move = p`, since `binomPMF n p k = C(n,k) p^k (1−p)^{n−k}` and
`I`, `M` commute. The collapse of the lazy second moment to `M_lazy^{j−i−1}` rests on
this identity. -/
theorem lazy_binom_gap_collapse (P : PoweringData V S) (p : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ V) :
    (∑ k ∈ Finset.range (n + 1),
        Binomial.binomPMF n p k •
          (((normalizedAdj P.baseGraph (2 * P.d)) ^ k) x)) =
      ((lazyNormalizedAdj P.baseGraph (2 * P.d) (1 - p) p) ^ n) x := by
  classical
  set M := normalizedAdj P.baseGraph (2 * P.d) with hM
  -- The lazy operator is `(p•M) + ((1-p)•1)` in the endomorphism ring; expand via the
  -- binomial theorem for the commuting pair.
  have hlazy : (lazyNormalizedAdj P.baseGraph (2 * P.d) (1 - p) p) =
      (p • M) + (1 - p) • (1 : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
    rw [lazyNormalizedAdj]; rw [add_comm]; rfl
  rw [hlazy]
  have hcomm : Commute (p • M)
      ((1 - p) • (1 : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V)) :=
    ((Commute.one_right M).smul_right (1 - p)).smul_left p
  rw [hcomm.add_pow]
  -- Apply the resulting sum-of-endomorphisms to `x` and identify each term.
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  -- The `k`-th term: `(p•M)^k * ((1-p)•1)^(n-k) * choose n k`, applied to `x`.
  have hpow1 : ((1 - p) • (1 : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V)) ^ (n - k) =
      (1 - p) ^ (n - k) • (1 : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
    rw [smul_pow, one_pow]
  have hpowM : (p • M) ^ k = p ^ k • (M ^ k) := by rw [smul_pow]
  rw [hpowM, hpow1]
  simp only [smul_mul_assoc, mul_smul_comm, LinearMap.smul_apply]
  rw [Binomial.binomPMF]
  rw [mul_one, Module.End.mul_apply, smul_smul]
  rw [Module.End.natCast_apply, map_nsmul]
  module

/-! ## `lazyGapInner` collapses to a single lazy quadratic form -/

/-- **The lazy gap inner statistic collapses to the lazy operator power.**  The
binomial mixture of loopless gap quadratic forms collapses, via the operator binomial
theorem `lazy_binom_gap_collapse`, to a single lazy quadratic form:

  `lazyGapInner m' = ⟪𝟙_{m'}, M_lazy^{j-i-1} (genVec fWeight)⟫`,

`M_lazy = lazyNormalizedAdj baseGraph (2d) lazyStayProb lazyMoveProb`.  Since
`lazyStayProb = 1/d = 1 − lazyMoveProb`, this is `lazy_binom_gap_collapse` at
`p := lazyMoveProb`, `n := j-i-1` (`range (j-i) = range ((j-i-1)+1)` when `i < j`),
pulled through `inner_smul_right` and `inner_sum`. -/
theorem lazyGapInner_eq_inner_pow [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i < j)
    (m' : V) :
    P.lazyGapInner t sigmaTilde i j m' =
      ⟪indicatorVec ({m'} : Finset V),
        ((lazyNormalizedAdj P.baseGraph (2 * P.d) P.lazyStayProb P.lazyMoveProb)
            ^ (j - i - 1))
          (genVec (P.fWeight t sigmaTilde))⟫ := by
  unfold lazyGapInner
  -- `lazyStayProb = 1 - lazyMoveProb`.
  have hstay : P.lazyStayProb = 1 - P.lazyMoveProb := by
    unfold lazyStayProb lazyMoveProb; ring
  rw [hstay]
  -- Pull each `binomPMF` inside the inner product and sum.
  have hrange : j - i = (j - i - 1) + 1 := by omega
  rw [show (∑ kg ∈ Finset.range (j - i),
      Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
        ⟪indicatorVec ({m'} : Finset V),
          ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
            (genVec (P.fWeight t sigmaTilde))⟫) =
      ⟪indicatorVec ({m'} : Finset V),
        ∑ kg ∈ Finset.range ((j - i - 1) + 1),
          Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg •
            (((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
              (genVec (P.fWeight t sigmaTilde)))⟫ from ?_]
  · rw [P.lazy_binom_gap_collapse P.lazyMoveProb (j - i - 1)
      (genVec (P.fWeight t sigmaTilde))]
  · rw [inner_sum, ← hrange]
    refine Finset.sum_congr rfl fun kg _ => ?_
    rw [inner_smul_right]

/-! ## The collapse `lazy_expectZiZj_eq_pow_inner` -/

/-- **`E_lazy[ZᵢZⱼ]` as one lazy quadratic form.** The self-looped second moment
collapses to the lazy spectral quadratic form (the lazy analogue of
`expectZiZj_eq_pow_inner`):

  `E_lazy[ZᵢZⱼ] = d^{(i-1)+(K-1)}/|walkSpace t| ·
       ⟪genVec leftWeight, M_lazy^{j-i-1} (genVec fWeight)⟫`,

`M_lazy = lazyNormalizedAdj baseGraph (2d) lazyStayProb lazyMoveProb`,
`K := t-(i-1)-1`. The proof collapses each `lazyGapInner` to a lazy quadratic form
(`lazyGapInner_eq_inner_pow`, the operator binomial theorem) and assembles the left
mark via `sum_smul_inner_indicatorVec_singleton`. The right side is the left side of
`lazy_crossTerm_quadform_le`, which gives the Prop 6.5 bound
(`lazy_expectZiZj_le_prop65`). -/
theorem lazy_expectZiZj_eq_pow_inner [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i < j) :
    P.lazy_expectZiZj t sigmaTilde i j =
      (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
        ⟪genVec (P.leftWeight t sigmaTilde),
          ((lazyNormalizedAdj P.baseGraph (2 * P.d) P.lazyStayProb P.lazyMoveProb)
              ^ (j - i - 1))
            (genVec (P.fWeight t sigmaTilde))⟫ /
        ((P.walkSpace t).card : ℝ) := by
  unfold lazy_expectZiZj
  congr 1
  congr 1
  -- ∑_{m'} leftWeight m' · lazyGapInner m' = ⟪genVec leftWeight, M_lazy^{j-i-1} (genVec fWeight)⟫.
  rw [show (∑ m' : V, P.leftWeight t sigmaTilde m' * P.lazyGapInner t sigmaTilde i j m') =
      ∑ m' : V, P.leftWeight t sigmaTilde m' *
        ⟪indicatorVec ({m'} : Finset V),
          ((lazyNormalizedAdj P.baseGraph (2 * P.d) P.lazyStayProb P.lazyMoveProb)
              ^ (j - i - 1))
            (genVec (P.fWeight t sigmaTilde))⟫ from ?_]
  · rw [sum_smul_inner_indicatorVec_singleton]
  · refine Finset.sum_congr rfl fun m' _ => ?_
    rw [P.lazyGapInner_eq_inner_pow t sigmaTilde i j hij m']

/-! ## The Prop 6.5 bound on `lazy_expectZiZj` -/

/-- **Proposition 6.5 of Dinur for the lazy second moment.** For `i < j` (with the index
arithmetic `hit`, `hbb`, `hK`), if every non-trivial eigenvalue of the base graph has absolute
value at most `λ`, `0 ≤ λ ≤ 2d`, then

  `E_lazy[ZᵢZⱼ] ≤ ρ·(ρ + (stay + move·λ/(2d))^{j-i-1})`,

`stay = lazyStayProb`, `move = lazyMoveProb`. The decay base `stay + move·λ/(2d)` plays the
role of Prop 6.5's `|λ|^{j-i-1}`. The proof combines the collapse
`lazy_expectZiZj_eq_pow_inner` with the lazy spectral cross-term bound
`lazy_crossTerm_quadform_le`. -/
theorem lazy_expectZiZj_le_prop65 [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (i j : ℕ) (hij : i < j) (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hK : 1 ≤ t - (i - 1) - 1) :
    P.lazy_expectZiZj t sigmaTilde i j ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        (P.rejectingEdgeFrac t sigmaTilde P.baseGraph +
          (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) ^ (j - i - 1)) := by
  rw [P.lazy_expectZiZj_eq_pow_inner t sigmaTilde i j hij]
  exact P.lazy_crossTerm_quadform_le hd t sigmaTilde
    P.lazyStayProb P.lazyMoveProb lam
    (P.lazyStayProb_nonneg hd) (P.lazyMoveProb_nonneg hd) (P.lazy_stay_add_move)
    hlam0 hlamd i₀ cc hb hgap i j hit hbb hK

/-! ## The `σ`-generic collapse and Prop 6.5 bound

`σ`-generic versions of `lazyGapInner_eq_inner_pow` / `lazy_expectZiZj_eq_pow_inner` /
`lazy_expectZiZj_le_prop65`, with `lazyGapInner t sigmaTilde` → `lazyGapInnerOn σ`,
`fWeight t sigmaTilde` → `fWeightOn σ`, `leftWeight t sigmaTilde` → `leftWeightOn σ`,
`lazy_expectZiZj t sigmaTilde` → `lazy_expectZiZjOn t σ`, and
`rejectingEdgeFrac t sigmaTilde P.baseGraph` → `P.baseGraph.unsatFracOn σ`. The
operator-binomial lemmas (`lazy_binom_gap_collapse`, `sum_smul_inner_indicatorVec_singleton`)
are stated for arbitrary vectors and apply unchanged. -/

omit [Fintype S] in
/-- **`σ`-generic lazy gap collapse.** The analogue of `lazyGapInner_eq_inner_pow`. -/
theorem lazyGapInnerOn_eq_inner_pow [Nonempty S] (P : PoweringData V S)
    (σ : Assignment V S) (i j : ℕ) (hij : i < j) (m' : V) :
    P.lazyGapInnerOn σ i j m' =
      ⟪indicatorVec ({m'} : Finset V),
        ((lazyNormalizedAdj P.baseGraph (2 * P.d) P.lazyStayProb P.lazyMoveProb)
            ^ (j - i - 1))
          (genVec (P.fWeightOn σ))⟫ := by
  unfold lazyGapInnerOn
  have hstay : P.lazyStayProb = 1 - P.lazyMoveProb := by
    unfold lazyStayProb lazyMoveProb; ring
  rw [hstay]
  have hrange : j - i = (j - i - 1) + 1 := by omega
  rw [show (∑ kg ∈ Finset.range (j - i),
      Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
        ⟪indicatorVec ({m'} : Finset V),
          ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
            (genVec (P.fWeightOn σ))⟫) =
      ⟪indicatorVec ({m'} : Finset V),
        ∑ kg ∈ Finset.range ((j - i - 1) + 1),
          Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg •
            (((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
              (genVec (P.fWeightOn σ)))⟫ from ?_]
  · rw [P.lazy_binom_gap_collapse P.lazyMoveProb (j - i - 1)
      (genVec (P.fWeightOn σ))]
  · rw [inner_sum, ← hrange]
    refine Finset.sum_congr rfl fun kg _ => ?_
    rw [inner_smul_right]

omit [Fintype S] in
/-- **`σ`-generic `E_lazy[ZᵢZⱼ]` as one lazy quadratic form.** The analogue of
`lazy_expectZiZj_eq_pow_inner`. -/
theorem lazy_expectZiZjOn_eq_pow_inner [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (σ : Assignment V S) (i j : ℕ) (hij : i < j) :
    P.lazy_expectZiZjOn t σ i j =
      (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
        ⟪genVec (P.leftWeightOn σ),
          ((lazyNormalizedAdj P.baseGraph (2 * P.d) P.lazyStayProb P.lazyMoveProb)
              ^ (j - i - 1))
            (genVec (P.fWeightOn σ))⟫ /
        ((P.walkSpace t).card : ℝ) := by
  unfold lazy_expectZiZjOn
  congr 1
  congr 1
  rw [show (∑ m' : V, P.leftWeightOn σ m' * P.lazyGapInnerOn σ i j m') =
      ∑ m' : V, P.leftWeightOn σ m' *
        ⟪indicatorVec ({m'} : Finset V),
          ((lazyNormalizedAdj P.baseGraph (2 * P.d) P.lazyStayProb P.lazyMoveProb)
              ^ (j - i - 1))
            (genVec (P.fWeightOn σ))⟫ from ?_]
  · rw [sum_smul_inner_indicatorVec_singleton]
  · refine Finset.sum_congr rfl fun m' _ => ?_
    rw [P.lazyGapInnerOn_eq_inner_pow σ i j hij m']

omit [Fintype S] in
/-- **`σ`-generic Proposition 6.5 on `lazy_expectZiZjOn`.** The analogue of
`lazy_expectZiZj_le_prop65` at an arbitrary decoder `σ`, with `P.baseGraph.unsatFracOn σ` in
place of `rejectingEdgeFrac`. -/
theorem lazy_expectZiZjOn_le_prop65 [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (σ : Assignment V S)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (i j : ℕ) (hij : i < j) (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hK : 1 ≤ t - (i - 1) - 1) :
    P.lazy_expectZiZjOn t σ i j ≤
      P.baseGraph.unsatFracOn σ *
        (P.baseGraph.unsatFracOn σ +
          (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) ^ (j - i - 1)) := by
  rw [P.lazy_expectZiZjOn_eq_pow_inner t σ i j hij]
  exact P.lazy_crossTerm_quadform_leOn hd σ
    P.lazyStayProb P.lazyMoveProb lam
    (P.lazyStayProb_nonneg hd) (P.lazyMoveProb_nonneg hd) (P.lazy_stay_add_move)
    hlam0 hlamd i₀ cc hb hgap i j t hit hbb hK

end PoweringData

end
end PCP.Dinur
