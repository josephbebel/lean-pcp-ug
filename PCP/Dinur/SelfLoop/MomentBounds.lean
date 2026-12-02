import PCP.Dinur.SelfLoop.MomentBridge
import PCP.Dinur.SelfLoop.FirstMoment
import PCP.Dinur.Amplification.MomentBounds
import PCP.Dinur.Amplification.CrossTermClosure

/-!
# The lazy second moment `E_lazy[N²] ≤ c₂√t·ρ` (Lemma 6.3)

This module proves the second moment bound of Dinur's §6.2 (Lemma 6.3, Eq (11) and
Prop 6.5) for the self-looped ("lazy") walk. It sums the self-looped per-pair bound
`lazy_expectZiZj_le_prop65` (Prop 6.5 for the binomial mixture `lazy_expectZiZj`, in
`PCP.Dinur.SelfLoop.MomentBridge`) over the off-diagonal middle window, adds the diagonal
Eq-(11) term, and applies the geometric-tail bound `offdiag_sum_le_of` (the version of
`offdiag_sum_le` for an arbitrary per-pair family) with the lazy decay base
`r = stay + move·λ/(2d)`. The same chain is then repeated for an arbitrary assignment `σ` in
place of the popular-opinion decoder, together with a `w²`-weighted version used in the
dense case.

## The Eq-(11) decomposition

`E_lazy[Z²] = ∑_{i,j∈I} E_lazy[ZᵢZⱼ] = (∑_i E_lazy[Zᵢ]) + ∑_{i≠j} E_lazy[ZᵢZⱼ]`.

* **Diagonal** `E_lazy[Zᵢ]` is the self-looped first moment of the bare `Zᵢ` indicator
  (no opinion-match factors). Since `Zᵢ` reads only the `i`-th *edge*'s `F`-membership
  and carries no alphabet-reading kernel, its self-loop per-vertex marginals are the
  full lazy walk counts `d^{i-1}`/`d^{t-i}` (`sum_selfLoopReadCount_eq_pow`), so the
  diagonal collapses to `ρ` exactly as the loopless `expectZi_eq_rho`. The bare `Zᵢ`
  first moment is the dart-uniform `F`-fraction under either walk measure; no Eq-(9)
  reading mixture enters.

* **Off-diagonal** `E_lazy[ZᵢZⱼ]` for `i ≠ j` is bounded by Prop 6.5
  (`lazy_expectZiZj_le_prop65`) for `i < j`; for `i > j` the mixture
  `lazy_expectZiZj i j` is `0` (its gap range is `range (j-i) = range 0 = ∅`), so it is
  trivially `≤ ρ·(ρ + r^{|j-i|-1})`.

The domination `N ≤ Z` is applied at the level of the mixtures: `lazy_expectNcountSq` is
defined as the lazy `Z`-pair sum (see its docstring).

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The generalized geometric-tail off-diagonal envelope -/

omit [Fintype S] [DecidableEq S] in
/-- **Off-diagonal geometric-tail envelope for an arbitrary family.** The version of
`offdiag_sum_le` for any real per-pair family `f : ℕ → ℕ → ℝ`: if the off-diagonal entries
obey the Prop-6.5 bound `f i j ≤ ρ·(ρ + r^{|j-i|-1})` with `0 ≤ r < 1`, the off-diagonal sum
is bounded by `|I|²ρ² + |I|·ρ·(2/(1-r))`. The proof is that of `offdiag_sum_le`
(reindexing and `erase_geom_tail_le`); stating it over `f` makes it apply to both the
loopless `expectZiZj` and the lazy `lazy_expectZiZj`. -/
theorem offdiag_sum_le_of [Nonempty S] (_P : PoweringData V S) (t : ℕ)
    (f : ℕ → ℕ → ℝ) (rho r : ℝ)
    (hrho : 0 ≤ rho) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcross : ∀ i ∈ middleWindow t, ∀ j ∈ (middleWindow t).erase i,
      f i j ≤ rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) :
    (∑ i ∈ middleWindow t,
        ∑ j ∈ (middleWindow t).erase i, f i j) ≤
      ((middleWindow t).card : ℝ) ^ 2 * rho ^ 2 +
        ((middleWindow t).card : ℝ) * rho * (2 / (1 - r)) := by
  classical
  set I := middleWindow t with hI
  have hstep1 : (∑ i ∈ I, ∑ j ∈ I.erase i, f i j) ≤
      ∑ i ∈ I, ∑ j ∈ I.erase i,
        rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hcross i hi j hj
  refine le_trans hstep1 ?_
  have hden : 0 < 1 - r := by linarith
  have hrow : ∀ i ∈ I,
      (∑ j ∈ I.erase i, rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) ≤
        (I.card : ℝ) * rho ^ 2 + rho * (2 / (1 - r)) := by
    intro i hi
    have hsplit : (∑ j ∈ I.erase i, rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) =
        (∑ j ∈ I.erase i, rho * rho) +
        rho * (∑ j ∈ I.erase i, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsplit]
    have hpart1 : (∑ j ∈ I.erase i, rho * rho) ≤ (I.card : ℝ) * rho ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((I.erase i).card : ℝ) ≤ (I.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset i I)
      have hsq : rho * rho = rho ^ 2 := by ring
      rw [hsq]
      apply mul_le_mul_of_nonneg_right hcard (by positivity)
    have hpart2 : rho * (∑ j ∈ I.erase i, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) ≤
        rho * (2 / (1 - r)) := by
      apply mul_le_mul_of_nonneg_left _ hrho
      rw [hI]
      exact erase_geom_tail_le hr0 hr1 t i
    linarith [hpart1, hpart2]
  refine le_trans (Finset.sum_le_sum hrow) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hexpand : (I.card : ℝ) * ((I.card : ℝ) * rho ^ 2 + rho * (2 / (1 - r))) =
      (I.card : ℝ) ^ 2 * rho ^ 2 + (I.card : ℝ) * rho * (2 / (1 - r)) := by ring
  rw [hexpand]

/-! ## The lazy diagonal `E_lazy[Zᵢ] = ρ` -/

/-- **The lazy diagonal term `E_lazy[Zᵢ]`** (Dinur Eq (11), first term).
The bare `Zᵢ` indicator reads only the `i`-th edge's `F`-membership; it carries no
alphabet-reading kernel. It is defined as a self-looped edge-weighted mixture in the
same style as `lazy_expectNi` (the `i`-th edge `(m,m')` weighted by `ZiKernel m m'`, with
the prefix/suffix lazy walk counts `d^{i-1}`/`d^{t-i}`; these are the self-loop
per-vertex marginals of `Zᵢ`, since with no opinion kernel the marginal is the full
lazy walk count `∑_a selfLoopReadCount = d^k`, `sum_selfLoopReadCount_eq_pow`):

  `E_lazy[Zᵢ] = (∑_m ∑_{m'} #WL1(m,m')·ZiKernel m m'·d^{i-1}·d^{t-i}) / |walkSpace t|`.

This is a self-looped quantity, not a definitional alias of the loopless `expectZi`. It
equals `ρ` (`lazy_expectZi_eq_rho`) because the bare-`Zᵢ` self-loop marginals are the full
lazy walk counts. -/
noncomputable def lazy_expectZi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) : ℝ :=
  (∑ m : V, ∑ m' : V,
    (P.d : ℝ) ^ (i - 1) *
      ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernel t sigmaTilde m m' : ℝ) *
      (P.d : ℝ) ^ (t - i)) /
    ((P.walkSpace t).card : ℝ)

/-- **The lazy diagonal value `E_lazy[Zᵢ] = ρ`** (Dinur Eq (11)). The self-looped diagonal
collapses to the rejecting-edge fraction, exactly as the loopless `expectZi_eq_rho`: the
bare-`Zᵢ` self-loop marginals are the full lazy walk counts `d^{i-1}`/`d^{t-i}`, so the
diagonal carries no Eq-(9) mixture and reduces to the dart-uniform `F`-fraction. The proof
identifies the numerator with the loopless `expectZi_eq_edgeWeighted` numerator (the
loopless prefix/suffix marginals are also the full walk counts for the bare `Zᵢ`). -/
theorem lazy_expectZi_eq_rho [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V]
    (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t)
    (hit : i - 1 + (t - (i - 1)) = t) (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hti : t - (i - 1) - 1 = t - i) :
    P.lazy_expectZi t sigmaTilde i = P.rejectingEdgeFrac t sigmaTilde P.baseGraph := by
  -- The numerator equals the loopless `expectZi_eq_edgeWeighted` numerator term-by-term,
  -- so `lazy_expectZi = expectZi = ρ`.
  rw [show P.lazy_expectZi t sigmaTilde i = P.expectZi t sigmaTilde i from ?_]
  · exact P.expectZi_eq_rho t sigmaTilde hd i hi hle hit hbb hti
  · rw [P.expectZi_eq_edgeWeighted t sigmaTilde i hi hit hbb hti]
    rfl

/-- **The diagonal sum of the lazy Lemma 6.3.** `∑_{i∈I} E_lazy[Zᵢ] = |I|·ρ`, the lazy
analogue of `sum_expectZi_eq`. Each summand is `ρ` by `lazy_expectZi_eq_rho`. -/
theorem lazy_sum_expectZi_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V]
    (hreg : ∀ i ∈ middleWindow t,
      1 ≤ i ∧ i ≤ t ∧
      i - 1 + (t - (i - 1)) = t ∧
      1 + (t - (i - 1) - 1) = t - (i - 1) ∧
      t - (i - 1) - 1 = t - i) :
    ∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i =
      ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph := by
  rw [Finset.sum_congr rfl fun i hi => by
    obtain ⟨h1, hle, hit, hbb, hti⟩ := hreg i hi
    exact P.lazy_expectZi_eq_rho t sigmaTilde hd i h1 hle hit hbb hti]
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The lazy second moment `E_lazy[Z²] = ∑_{i,j∈I} E_lazy[ZᵢZⱼ]` -/

/-- **Eq-(11) diagonal/off-diagonal split of `E_lazy[Z²]`** (Dinur Eq (11)), the lazy
analogue of `expectZcountSq_eq_diag_add_offdiag`:

  `E_lazy[Z²] = (∑_i E_lazy[Zᵢ]) + ∑_{i∈I} ∑_{j∈I.erase i} E_lazy[ZᵢZⱼ]`.

As in Dinur, the diagonal of Eq (11) is `E_lazy[Zᵢ] = E_lazy[Zᵢ²]` (the `{0,1}`-square),
which is `ρ` (`lazy_expectZi_eq_rho`). It is not the `i = j` slice of the off-diagonal
mixture `lazy_expectZiZj`, whose gap range `range (i-i) = ∅` makes that slice `0`. So the
diagonal is `lazy_expectZi` and the off-diagonal is `lazy_expectZiZj` over the punctured
window. This is the decomposition used by `lazy_lemma_6_3_closed`. -/
noncomputable def lazy_expectZcountSq_diag [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  (∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i) +
    ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      P.lazy_expectZiZj t sigmaTilde i j

/-! ## The lazy per-pair cross-term bound for both orderings -/

/-- **Prop 6.5 on `lazy_expectZiZj` for either ordering `i ≠ j`.** The lazy analogue of
`crossTerm_le_closed`, following the asymmetry of the mixture `lazy_expectZiZj`:

* for `i < j`, `lazy_expectZiZj_le_prop65` gives `≤ ρ·(ρ + (stay+move·λ/2d)^{j-i-1})`;
* for `i > j`, `lazy_expectZiZj i j` is `0` (its gap range is `range (j-i) = ∅`), so it is
  trivially `≤ ρ·(ρ + r^{|j-i|-1})` (`ρ ≥ 0`, the term nonneg).

The exponent `|j-i|-1` is symmetric; the regime hypotheses (`hit`/`hbb`/`hK`) are at the
*smaller* index, and are used only when `i < j`. -/
theorem lazy_crossTerm_le_closed [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hrho : 0 ≤ P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (i j : ℕ) (hij : i ≠ j)
    (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hK : 1 ≤ t - (i - 1) - 1) :
    P.lazy_expectZiZj t sigmaTilde i j ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        (P.rejectingEdgeFrac t sigmaTilde P.baseGraph +
          (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))
            ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  set r := P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) with hr
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · -- i < j: direct from prop65; the exponent |j-i|-1 = j-i-1.
    have hexp : Int.natAbs ((j : ℤ) - (i : ℤ)) - 1 = j - i - 1 := by
      have : ((j : ℤ) - (i : ℤ)).natAbs = j - i := by omega
      rw [this]
    rw [hexp]
    exact P.lazy_expectZiZj_le_prop65 hd t sigmaTilde lam hlam0 hlamd i₀ cc hb hgap
      i j hlt hit hbb hK
  · -- i > j: the mixture is 0 (gap range range (j-i) = range 0 = ∅).
    have hzero : P.lazy_expectZiZj t sigmaTilde i j = 0 := by
      unfold lazy_expectZiZj
      have hempty : j - i = 0 := by omega
      have hgapzero : ∀ m' : V, P.lazyGapInner t sigmaTilde i j m' = 0 := by
        intro m'
        unfold lazyGapInner
        rw [hempty, Finset.range_zero, Finset.sum_empty]
      rw [Finset.sum_congr rfl fun m' _ => by rw [hgapzero m', mul_zero]]
      simp
    rw [hzero]
    have hrnn : 0 ≤ r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1) := by
      rw [hr]
      apply pow_nonneg
      exact add_nonneg (P.lazyStayProb_nonneg hd)
        (mul_nonneg (P.lazyMoveProb_nonneg hd)
          (div_nonneg hlam0 (by positivity)))
    have : 0 ≤ ρ * (ρ + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
      apply mul_nonneg hrho
      exact add_nonneg hrho hrnn
    linarith

/-- **`lazy_expectZiZj i j` vanishes for `i > j`.** The gap range `Finset.range (j - i)` is
empty for `i > j` (natural-number subtraction), so `lazyGapInner i j m' = 0` for every `m'`,
whence `lazy_expectZiZj i j = 0`. Used in `offdiag_minmax_eq_two_offdiag`. -/
theorem lazy_expectZiZj_eq_zero_of_gt [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hgt : j < i) :
    P.lazy_expectZiZj t sigmaTilde i j = 0 := by
  unfold lazy_expectZiZj
  have hempty : j - i = 0 := by omega
  have hgapzero : ∀ m' : V, P.lazyGapInner t sigmaTilde i j m' = 0 := by
    intro m'
    unfold lazyGapInner
    rw [hempty, Finset.range_zero, Finset.sum_empty]
  rw [Finset.sum_congr rfl fun m' _ => by rw [hgapzero m', mul_zero]]
  simp

/-! ## The lazy second moment `E_lazy[N²]` (N≤Z at the mixture level) -/

/-- **The lazy second moment `E_lazy[N²]`** (left side of Dinur's Lemma 6.3).

This is defined through the domination `N ≤ Z` (Dinur, proof of Lemma 6.3): it is the lazy
`Z`-pair sum in its diagonal + off-diagonal Eq-(11) form `lazy_expectZcountSq_diag`, which is
the quantity Dinur's proof bounds (`E[N²] ≤ E[Z²]`, then bound `E[Z²]`). It is not a lazy
walk average of `Ncount²`, and it is not asserted to equal the loopless `expectNcountSq`. -/
noncomputable def lazy_expectNcountSq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  P.lazy_expectZcountSq_diag t sigmaTilde

/-! ## Lemma 6.3 on the lazy walk -/

/-- **Dinur Lemma 6.3 (second moment) on the lazy walk.** The self-looped analogue of
`lemma_6_3_closed`: if every non-trivial eigenvalue of the base graph has absolute value at
most `λ ≤ 2d` and the lazy decay base `r = stay + move·λ/(2d)` satisfies `0 ≤ r < 1`, then

  `E_lazy[N²] ≤ c₂·√t·ρ`,

with the cross terms bounded by the self-looped Prop 6.5 `lazy_expectZiZj_le_prop65` (via
`lazy_crossTerm_le_closed`) and the geometric-tail sum by `offdiag_sum_le_of` with decay
base `r`.

The index arithmetic for each pair is the hypothesis `hreg`, at the smaller index. The
diagonal identity `hdiag_lazy` (proved by `lazy_sum_expectZi_eq`) and the numeric inequality
`henv` (the envelope `|I|ρ + |I|²ρ² + |I|ρ·2/(1-r)` is at most `c₂√t·ρ`) are hypotheses, as
in the loopless `lemma_6_3_closed`. -/
theorem lazy_lemma_6_3_closed [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d) (c2 : ℝ)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hrho : 0 ≤ P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (hr0 : 0 ≤ P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))
    (hr1 : P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) < 1)
    (hreg : ∀ i ∈ middleWindow t, ∀ j ∈ (middleWindow t).erase i,
      (i - 1 + (t - (i - 1)) = t) ∧
      (1 + (t - (i - 1) - 1) = t - (i - 1)) ∧
      (1 ≤ t - (i - 1) - 1))
    (hdiag_lazy : ∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i =
      ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (henv :
      ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph +
        (((middleWindow t).card : ℝ) ^ 2 *
            P.rejectingEdgeFrac t sigmaTilde P.baseGraph ^ 2 +
          ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
            (2 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))))))
        ≤ c2 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph) :
    P.lazy_expectNcountSq t sigmaTilde ≤
      c2 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph := by
  unfold lazy_expectNcountSq lazy_expectZcountSq_diag
  rw [hdiag_lazy]
  refine le_trans ?_ henv
  gcongr
  refine P.offdiag_sum_le_of t (P.lazy_expectZiZj t sigmaTilde)
    (P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) hrho hr0 hr1 ?_
  intro i hi j hj
  obtain ⟨h1, h2, h3⟩ := hreg i hi j hj
  exact P.lazy_crossTerm_le_closed hd t sigmaTilde lam hlam0 hlamd i₀ cc hb hgap hrho
    i j (Finset.ne_of_mem_erase hj).symm h1 h2 h3

/-! ## The `σ`-generic lazy second-moment objects -/

/-- **The `σ`-generic lazy diagonal term `E_lazy,On[Zᵢ]`.**
Same shape as `lazy_expectZi`, with the kernel `ZiKernel t sigmaTilde` replaced by the
`σ`-generic `ZiKernelOn σ`. The `d`-power/`walkSpace` normalization does not depend on the
decoder. -/
noncomputable def lazy_expectZiOn (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (i : ℕ) : ℝ :=
  (∑ m : V, ∑ m' : V,
    (P.d : ℝ) ^ (i - 1) *
      ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernelOn σ m m' : ℝ) *
      (P.d : ℝ) ^ (t - i)) /
    ((P.walkSpace t).card : ℝ)

/-- `lazy_expectZi` is `lazy_expectZiOn` at the decoder `popularOpinion`. Only `ZiKernel`
depends on the decoder, so this is `rfl`. -/
theorem lazy_expectZi_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    P.lazy_expectZi t sigmaTilde i =
      P.lazy_expectZiOn t (P.popularOpinion t sigmaTilde) i := rfl

/-- **The `σ`-generic lazy second moment `E_lazy,On[Z²]`** (the analogue of
`lazy_expectZcountSq`), summing `lazy_expectZiZjOn σ` over the full window square. -/
noncomputable def lazy_expectZcountSqOn (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) : ℝ :=
  ∑ i ∈ middleWindow t, ∑ j ∈ middleWindow t,
    P.lazy_expectZiZjOn t σ i j

/-- **The `σ`-generic Eq-(11) diagonal/off-diagonal split of `E_lazy,On[Z²]`** (the analogue
of `lazy_expectZcountSq_diag`): the diagonal `lazy_expectZiOn` plus the off-diagonal
`lazy_expectZiZjOn` over the punctured window. -/
noncomputable def lazy_expectZcountSq_diagOn (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) : ℝ :=
  (∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i) +
    ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      P.lazy_expectZiZjOn t σ i j

/-- `lazy_expectZcountSq_diag` is `lazy_expectZcountSq_diagOn` at the decoder
`popularOpinion`. -/
theorem lazy_expectZcountSq_diag_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.lazy_expectZcountSq_diag t sigmaTilde =
      P.lazy_expectZcountSq_diagOn t (P.popularOpinion t sigmaTilde) := by
  rfl

/-- **The `σ`-generic lazy second moment `E_lazy,On[N²]`** (the analogue of
`lazy_expectNcountSq`): the `N ≤ Z` upper-bounding quantity, defined as the `Z`-pair split
`lazy_expectZcountSq_diagOn`. -/
noncomputable def lazy_expectNcountSqOn (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) : ℝ :=
  P.lazy_expectZcountSq_diagOn t σ

/-- `lazy_expectNcountSq` is `lazy_expectNcountSqOn` at the decoder `popularOpinion`. -/
theorem lazy_expectNcountSq_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.lazy_expectNcountSq t sigmaTilde =
      P.lazy_expectNcountSqOn t (P.popularOpinion t sigmaTilde) := by
  unfold lazy_expectNcountSq lazy_expectNcountSqOn
  exact P.lazy_expectZcountSq_diag_eq_on t sigmaTilde

/-! ## The `σ`-generic lazy second-moment chain

`σ`-generic versions of `lazy_expectZi_eq_rho` / `lazy_sum_expectZi_eq` /
`lazy_crossTerm_le_closed` / `lazy_lemma_6_3_closed`, with the objects
`ZiKernel`/`lazy_expectZi`/`lazy_expectZiZj`/`rejectingEdgeFrac t sigmaTilde`
replaced by `ZiKernelOn σ`/`lazy_expectZiOn t σ`/`lazy_expectZiZjOn t σ`/
`P.baseGraph.unsatFracOn σ`. The diagonal collapses directly through the `σ`-generic
dart-sum identity `ziKernelOn_dart_sum_eq_unsatFracOn_kv`; the off-diagonal uses the
`σ`-generic Prop 6.5 bound `lazy_expectZiZjOn_le_prop65`; and the geometric-tail collapse
`offdiag_sum_le_of` already applies to any family. -/

omit [Fintype S] in
/-- **`σ`-generic lazy diagonal value `E_lazy,On[Zᵢ] = unsatFracOn σ`.** The analogue of
`lazy_expectZi_eq_rho`, proved directly: the numerator factors as
`d^{i-1}·d^{t-i}·∑_{darts} ZiKernelOn σ = d^{i-1}·d^{t-i}·unsatFracOn σ·(d·|V|)`, which
over `|walkSpace t| = |V|·d^t` collapses to `unsatFracOn σ` (using `(i-1)+(t-i)+1 = t`). -/
theorem lazy_expectZiOn_eq_unsatFracOn (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (hd : 0 < P.d) [Nonempty V]
    (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t) :
    P.lazy_expectZiOn t σ i = P.baseGraph.unsatFracOn σ := by
  unfold lazy_expectZiOn
  have hwc : ((P.walkSpace t).card : ℝ) = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t := by
    rw [P.walkSpace_card_eq_pow]; push_cast; ring
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hN : (∑ m : V, ∑ m' : V,
        (P.d : ℝ) ^ (i - 1) * ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernelOn σ m m' : ℝ) * (P.d : ℝ) ^ (t - i)) =
      (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (∑ dd : P.toGraph.Dart, (P.ZiKernelOn σ dd.fst dd.snd : ℝ)) := by
    rw [← P.sum_wl1_eq_dart_sum (fun m m' => (P.ZiKernelOn σ m m' : ℝ))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    ring
  rw [hN, P.ziKernelOn_dart_sum_eq_unsatFracOn_kv σ hd, hwc, Nat.cast_mul]
  rw [div_eq_iff (by positivity)]
  have hexp : (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ) = (P.d : ℝ) ^ t := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  linear_combination (P.baseGraph.unsatFracOn σ * (Fintype.card V : ℝ)) * hexp

omit [Fintype S] in
/-- **`σ`-generic lazy diagonal sum `∑_{i∈I} E_lazy,On[Zᵢ] = |I|·unsatFracOn σ`.** The
analogue of `lazy_sum_expectZi_eq`. Each summand is `unsatFracOn σ` by
`lazy_expectZiOn_eq_unsatFracOn`. -/
theorem lazy_sum_expectZiOn_eq (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (hd : 0 < P.d) [Nonempty V]
    (hreg : ∀ i ∈ middleWindow t, 1 ≤ i ∧ i ≤ t) :
    ∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i =
      ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ := by
  rw [Finset.sum_congr rfl fun i hi => by
    obtain ⟨h1, hle⟩ := hreg i hi
    exact P.lazy_expectZiOn_eq_unsatFracOn t σ hd i h1 hle]
  rw [Finset.sum_const, nsmul_eq_mul]

omit [Fintype S] in
/-- **`σ`-generic Prop 6.5 on `lazy_expectZiZjOn` for either ordering `i ≠ j`.** The
analogue of `lazy_crossTerm_le_closed`. -/
theorem lazy_crossTerm_le_closedOn [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (σ : Assignment V S)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hrho : 0 ≤ P.baseGraph.unsatFracOn σ)
    (i j : ℕ) (hij : i ≠ j)
    (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hK : 1 ≤ t - (i - 1) - 1) :
    P.lazy_expectZiZjOn t σ i j ≤
      P.baseGraph.unsatFracOn σ *
        (P.baseGraph.unsatFracOn σ +
          (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))
            ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  set r := P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) with hr
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hexp : Int.natAbs ((j : ℤ) - (i : ℤ)) - 1 = j - i - 1 := by
      have : ((j : ℤ) - (i : ℤ)).natAbs = j - i := by omega
      rw [this]
    rw [hexp]
    exact P.lazy_expectZiZjOn_le_prop65 hd t σ lam hlam0 hlamd i₀ cc hb hgap
      i j hlt hit hbb hK
  · have hzero : P.lazy_expectZiZjOn t σ i j = 0 := by
      unfold lazy_expectZiZjOn
      have hempty : j - i = 0 := by omega
      have hgapzero : ∀ m' : V, P.lazyGapInnerOn σ i j m' = 0 := by
        intro m'
        unfold lazyGapInnerOn
        rw [hempty, Finset.range_zero, Finset.sum_empty]
      rw [Finset.sum_congr rfl fun m' _ => by rw [hgapzero m', mul_zero]]
      simp
    rw [hzero]
    have hrnn : 0 ≤ r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1) := by
      rw [hr]
      apply pow_nonneg
      exact add_nonneg (P.lazyStayProb_nonneg hd)
        (mul_nonneg (P.lazyMoveProb_nonneg hd)
          (div_nonneg hlam0 (by positivity)))
    have : 0 ≤ ρ * (ρ + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
      apply mul_nonneg hrho
      exact add_nonneg hrho hrnn
    linarith

omit [Fintype S] in
/-- **Dinur Lemma 6.3 (second moment) on the lazy walk, `σ`-generic.**
The analogue of `lazy_lemma_6_3_closed` at an arbitrary decoder `σ`, with
`P.baseGraph.unsatFracOn σ` in place of `rejectingEdgeFrac`:

  `E_lazy,On[N²] ≤ c₂·√t·unsatFracOn σ`,

with the off-diagonal bounded by the `σ`-generic Prop 6.5 `lazy_expectZiZjOn_le_prop65`
(via `lazy_crossTerm_le_closedOn`), the diagonal identity supplied by the hypothesis `hdiag`
(proved by `lazy_sum_expectZiOn_eq`), and the geometric-tail sum by `offdiag_sum_le_of` with the
lazy decay base `r = stay + move·λ/(2d)`, assumed to satisfy `0 ≤ r < 1`. The numeric
envelope inequality is the hypothesis `henv`. -/
theorem lazy_lemma_6_3_closedOn [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (σ : Assignment V S)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d) (c2 : ℝ)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hrho : 0 ≤ P.baseGraph.unsatFracOn σ)
    (hr0 : 0 ≤ P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))
    (hr1 : P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) < 1)
    (hreg : ∀ i ∈ middleWindow t, ∀ j ∈ (middleWindow t).erase i,
      (i - 1 + (t - (i - 1)) = t) ∧
      (1 + (t - (i - 1) - 1) = t - (i - 1)) ∧
      (1 ≤ t - (i - 1) - 1))
    (hdiag : ∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i =
      ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ)
    (henv :
      ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ +
        (((middleWindow t).card : ℝ) ^ 2 *
            P.baseGraph.unsatFracOn σ ^ 2 +
          ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ *
            (2 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))))))
        ≤ c2 * Real.sqrt t * P.baseGraph.unsatFracOn σ) :
    P.lazy_expectNcountSqOn t σ ≤
      c2 * Real.sqrt t * P.baseGraph.unsatFracOn σ := by
  unfold lazy_expectNcountSqOn lazy_expectZcountSq_diagOn
  rw [hdiag]
  refine le_trans ?_ henv
  gcongr
  refine P.offdiag_sum_le_of t (P.lazy_expectZiZjOn t σ)
    (P.baseGraph.unsatFracOn σ)
    (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) hrho hr0 hr1 ?_
  intro i hi j hj
  obtain ⟨h1, h2, h3⟩ := hreg i hi j hj
  exact P.lazy_crossTerm_le_closedOn hd t σ lam hlam0 hlamd i₀ cc hb hgap hrho
    i j (Finset.ne_of_mem_erase hj).symm h1 h2 h3

/-! ## The raw second-moment envelope and its weighted (`F`-truncation) scaling -/

omit [Fintype S] in
/-- **The `σ`-generic second-moment envelope before the numeric closing step.** The
diagonal + geometric-tail upper bound

  `E_lazy,On[N²] ≤ |I|·ρ + (|I|²·ρ² + |I|·ρ·(2/(1-r)))`,

with `ρ = unsatFracOn σ` and `r = stay + move·λ/(2d)`, without the numeric hypothesis
`henv` of `lazy_lemma_6_3_closedOn`. Stating it separately lets the dense (`F`-truncation)
case close the numeric step at a different effective density (`ρ_w = w·ρ`). -/
theorem lazy_expectNcountSqOn_le_envelope [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (σ : Assignment V S)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hrho : 0 ≤ P.baseGraph.unsatFracOn σ)
    (hr0 : 0 ≤ P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))
    (hr1 : P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) < 1)
    (hreg : ∀ i ∈ middleWindow t, ∀ j ∈ (middleWindow t).erase i,
      (i - 1 + (t - (i - 1)) = t) ∧
      (1 + (t - (i - 1) - 1) = t - (i - 1)) ∧
      (1 ≤ t - (i - 1) - 1))
    (hdiag : ∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i =
      ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ) :
    P.lazy_expectNcountSqOn t σ ≤
      ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ +
        (((middleWindow t).card : ℝ) ^ 2 * P.baseGraph.unsatFracOn σ ^ 2 +
          ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ *
            (2 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))))) := by
  unfold lazy_expectNcountSqOn lazy_expectZcountSq_diagOn
  rw [hdiag]
  gcongr
  refine P.offdiag_sum_le_of t (P.lazy_expectZiZjOn t σ)
    (P.baseGraph.unsatFracOn σ)
    (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) hrho hr0 hr1 ?_
  intro i hi j hj
  obtain ⟨h1, h2, h3⟩ := hreg i hi j hj
  exact P.lazy_crossTerm_le_closedOn hd t σ lam hlam0 hlamd i₀ cc hb hgap hrho
    i j (Finset.ne_of_mem_erase hj).symm h1 h2 h3

omit [Fintype S] in
/-- **Weighted (`F`-truncation) second moment, `σ`-generic** (used in the dense case).
For a scalar `0 < w ≤ 1` (Dinur's `F`-truncation ratio; the dense case uses `w = 1/(t·ρ)`
so the effective density becomes `ρ_w = w·ρ = 1/t`), the `w²`-scaled second moment obeys

  `w²·E_lazy,On[N²] ≤ c₂·√t·(w·ρ)`,

provided the numeric closing hypothesis `henv` holds at the scaled density `ρ_w = w·ρ`. The
`w²` factor scales the quadratic envelope `|I|·ρ + (|I|²ρ² + |I|ρ·2/(1-r))`
(`lazy_expectNcountSqOn_le_envelope`) into `|I|·(wρ) + (|I|²(wρ)² + |I|(wρ)·2/(1-r))`: the
quadratic term is exact (`w²ρ² = (wρ)²`) and the two linear terms only shrink (`w²X ≤ wX` for
`0 ≤ w ≤ 1`, `X ≥ 0`), so the envelope closes at `ρ_w` with the same `c₂`. This weighting
replaces Dinur's truncation of the dart set and needs no divisibility. -/
theorem lazy_lemma_6_3_closed_scaledOn [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (σ : Assignment V S)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d) (c2 : ℝ)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hrho : 0 ≤ P.baseGraph.unsatFracOn σ)
    (hr0 : 0 ≤ P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))
    (hr1 : P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) < 1)
    (hreg : ∀ i ∈ middleWindow t, ∀ j ∈ (middleWindow t).erase i,
      (i - 1 + (t - (i - 1)) = t) ∧
      (1 + (t - (i - 1) - 1) = t - (i - 1)) ∧
      (1 ≤ t - (i - 1) - 1))
    (hdiag : ∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i =
      ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ)
    (ww : ℝ) (hww0 : 0 < ww) (hww1 : ww ≤ 1)
    (henv :
      ((middleWindow t).card : ℝ) * (ww * P.baseGraph.unsatFracOn σ) +
        (((middleWindow t).card : ℝ) ^ 2 * (ww * P.baseGraph.unsatFracOn σ) ^ 2 +
          ((middleWindow t).card : ℝ) * (ww * P.baseGraph.unsatFracOn σ) *
            (2 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))))))
        ≤ c2 * Real.sqrt t * (ww * P.baseGraph.unsatFracOn σ)) :
    ww ^ 2 * P.lazy_expectNcountSqOn t σ ≤
      c2 * Real.sqrt t * (ww * P.baseGraph.unsatFracOn σ) := by
  set L := ((middleWindow t).card : ℝ) with hL
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  set W := 2 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))) with hW
  have hLnn : 0 ≤ L := by rw [hL]; positivity
  have hWnn : 0 ≤ W := by
    rw [hW]; have : 0 < 1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) := by linarith
    positivity
  have hraw := P.lazy_expectNcountSqOn_le_envelope hd t σ lam hlam0 hlamd i₀ cc hb hgap
    hrho hr0 hr1 hreg hdiag
  -- `w²·E[N²] ≤ w²·(L·ρ + (L²ρ² + LρW))`
  have h1 : ww ^ 2 * P.lazy_expectNcountSqOn t σ ≤
      ww ^ 2 * (L * ρ + (L ^ 2 * ρ ^ 2 + L * ρ * W)) :=
    mul_le_mul_of_nonneg_left hraw (by positivity)
  refine le_trans h1 (le_trans ?_ henv)
  -- `w²·(L·ρ + (L²ρ² + LρW)) ≤ L·(wρ) + (L²(wρ)² + L·(wρ)·W)`
  have hsq : ww ^ 2 ≤ ww := by nlinarith [hww0, hww1]
  have hLρnn : 0 ≤ L * ρ := mul_nonneg hLnn hrho
  have hLρWnn : 0 ≤ L * ρ * W := mul_nonneg hLρnn hWnn
  have hlin1 : ww ^ 2 * (L * ρ) ≤ ww * (L * ρ) :=
    mul_le_mul_of_nonneg_right hsq hLρnn
  have hlin2 : ww ^ 2 * (L * ρ * W) ≤ ww * (L * ρ * W) :=
    mul_le_mul_of_nonneg_right hsq hLρWnn
  nlinarith [hlin1, hlin2]

end PoweringData

end
end PCP.Dinur
