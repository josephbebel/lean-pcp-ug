import PCP.Dinur.SelfLoop.WalkModel
import PCP.Dinur.Amplification.MomentBounds
import PCP.Dinur.SelfLoop.Decay
import PCP.Dinur.Spectral.CountedSelfLoop
import PCP.Dinur.Amplification.KVector

/-!
# The self-looped-walk second moment `lazy_expectZiZj`

This module defines the second moment of Dinur's §6.2 on the self-looped ("lazy")
walk, following the marked-self-loop binomial mixture of Equations (9)–(10). Where
`expectZiZj` (`PCP.Dinur.Amplification.MomentBounds`) is the loopless uniform-walk second
moment (its collapse landing on the loopless operator `normalizedAdj baseGraph (2d)`,
`expectZiZj_eq_pow_inner`), the lazy second moment lives on the uniform self-looped
`t`-step walk (the uniform distribution on the edges of `Gᵗ` in Dinur's §6.2): the
Markov chain whose per-step law is the marked-self-loop mixture with move probability
`p = 1 − 1/d`. The file also identifies the normalized adjacency of the base graph with
added self-loops as a lazy operator (`normalizedAdj_addSelfLoopsCount_baseGraph`), and
defines the versions of the gap statistic and second moment for an arbitrary assignment `σ`.

## The model

Dinur's Eq (9)–(10) express the self-looped walk's reading distribution as the binomial
mixture `Pr[X_{u,ℓ}=a] = ∑_{k≤ℓ} Pr[B_{ℓ,p}=k]·Pr[X'_{u,k}=a]` with `p = 1 − 1/d`: marking
one self-loop per vertex, a length-`ℓ` self-looped walk takes `k ∼ Binomial(ℓ,p)`
non-marked steps, each a uniform loopless step, and stays put on the remaining `ℓ−k`
steps. This is the first-moment object `selfLoopReadProb` (`PCP.Dinur.SelfLoop.WalkModel`).

The second moment uses the same mixture. By the Markov property (in the proof of
Prop 6.5: "if `j > i > 1` we don't care where the random walk visited during its first
`i−1` steps"), the joint `F`-event at edge positions `i < j` of the self-looped walk
depends only on the moves in the gap `(i, j)`; the prefix (length `i−1`) and
suffix (length `t−j`) move counts integrate out (their binomials sum to 1,
`Binomial.sum_binomPMF`). Hence the lazy second moment is the binomial mixture over the
gap move count `kg ∼ Binomial(j−i−1, p)` of the loopless gap walk-count statistic.

`lazy_expectZiZj` is defined as this binomial mixture (`Binomial.binomPMF`) of the loopless
combinatorial gap statistic. Its collapse to `M_lazy^{j−i−1}` (`lazy_expectZiZj_eq_pow_inner`,
in `PCP.Dinur.SelfLoop.MomentBridge`) is the operator binomial theorem
`∑_k binomPMF n p k · M_loopless^k = (stay·I + move·M_loopless)^n` with `stay = 1−p`,
`move = p`. The loopless and lazy second moments differ in general when `stay > 0`.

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

/-! ## The marked-self-loop step probabilities (Dinur Eq (10)) -/

/-- **Move probability** `p = 1 − 1/d` of the marked-self-loop walk (Dinur Eq (10)): one
of the `d` darts at each vertex is the marked self-loop, so a step uses a non-marked edge
with probability `1 − 1/d`. -/
noncomputable def lazyMoveProb (P : PoweringData V S) : ℝ := 1 - 1 / (P.d : ℝ)

/-- **Marked-self-loop "stay" probability** `stay = 1/d` (Dinur Eq (10)): the walk stays
put (uses the one marked self-loop) with probability `1/d`. -/
noncomputable def lazyStayProb (P : PoweringData V S) : ℝ := 1 / (P.d : ℝ)

omit [Fintype S] [DecidableEq S] in
/-- `stay + move = 1` (the two marked-self-loop probabilities partition the step). -/
theorem lazy_stay_add_move (P : PoweringData V S) :
    P.lazyStayProb + P.lazyMoveProb = 1 := by
  unfold lazyStayProb lazyMoveProb; ring

omit [Fintype S] [DecidableEq S] in
theorem lazyStayProb_nonneg (P : PoweringData V S) (hd : 0 < P.d) :
    0 ≤ P.lazyStayProb := by
  unfold lazyStayProb
  have : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  positivity

omit [Fintype S] [DecidableEq S] in
theorem lazyMoveProb_nonneg (P : PoweringData V S) (hd : 0 < P.d) :
    0 ≤ P.lazyMoveProb := by
  unfold lazyMoveProb
  have hdR : (1 : ℝ) ≤ (P.d : ℝ) := by exact_mod_cast hd
  have : 1 / (P.d : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

omit [Fintype S] [DecidableEq S] in
theorem lazyMoveProb_le_one (P : PoweringData V S) (hd : 0 < P.d) :
    P.lazyMoveProb ≤ 1 := by
  unfold lazyMoveProb
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have : 0 ≤ 1 / (P.d : ℝ) := by positivity
  linarith

omit [Fintype S] [DecidableEq S] in
/-- **Strict positivity of the move probability** for `d ≥ 2`. `p = 1 − 1/d > 0`
since `1/d < 1` when `d ≥ 2`. (For `d = 1`, `p = 0`, so `d ≥ 2` is needed: the
marked-self-loop walk moves only when there is a non-marked dart.) -/
theorem lazyMoveProb_pos (P : PoweringData V S) (hd2 : 2 ≤ P.d) :
    0 < P.lazyMoveProb := by
  unfold lazyMoveProb
  have hdR : (2 : ℝ) ≤ (P.d : ℝ) := by exact_mod_cast hd2
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by linarith
  have : 1 / (P.d : ℝ) < 1 := by
    rw [div_lt_one hdpos]; linarith
  linarith

/-! ## The lazy gap statistic

The loopless cross term factors through the gap statistic `tailStat`, whose sum over
length-`K` walks from `m'` is `d^{K−1}·⟪𝟙_{m'}, M_loopless^{j−i−1} (genVec fWeight)⟫`
(`sum_tailStat_eq_pow_inner`). The self-looped gap of length `j−i−1` reads via
Eq (9)–(10): it takes `kg ∼ Binomial(j−i−1, p)` moves, each a loopless step, so its gap
walk-count statistic is the binomial mixture of the loopless gap-`kg` statistic. This is
the lazy analogue of `selfLoopReadProb` specialised to the gap segment of the cross term. -/

/-- **Lazy gap inner statistic** at suffix start `m'` (Dinur Eq (9)–(10), applied to the
gap segment of the cross term of §6.2). The self-looped gap of length `j−i−1` takes
`kg ∼ Binomial(j−i−1, p)` moves; given `kg`, the gap contributes the loopless gap-`kg`
quadratic form `⟪𝟙_{m'}, M_loopless^{kg} (genVec fWeight)⟫`. Marginalising over `kg`:

  `lazyGapInner m' = ∑_{kg ≤ j−i−1} binomPMF (j−i−1) p kg ·
       ⟪𝟙_{m'}, M_loopless^{kg} (genVec fWeight)⟫`.

By the operator binomial theorem `lazy_binom_gap_collapse`, this mixture of loopless
operator powers equals the lazy quadratic form with `M_lazy^{j−i−1}`
(`lazyGapInner_eq_inner_pow`). -/
noncomputable def lazyGapInner [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (m' : V) : ℝ :=
  ∑ kg ∈ Finset.range (j - i),
    Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
      ⟪indicatorVec ({m'} : Finset V),
        ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
          (genVec (P.fWeight t sigmaTilde))⟫

/-- **The lazy second moment `E_lazy[ZᵢZⱼ]`** (Dinur §6.2, Prop 6.5), the expectation over
the uniform self-looped `t`-step walk, built from the marked-self-loop binomial mixture of
Eq (9)–(10): the prefix (length `i−1`) walk count and the first `F`-edge weight
(`leftWeight`) mark the entry to the gap; the gap of length `j−i−1` reads via the binomial
mixture `lazyGapInner` over its move count; the prefix/suffix move counts integrate out
(Markov property), leaving the `d`-power normalization of the loopless prefix and the
uniform normalizer `|walkSpace t|`:

  `E_lazy[ZᵢZⱼ] = d^{(i−1)+(K−1)}·(∑_{m'} leftWeight m' · lazyGapInner m') / |walkSpace t|`,
  `K := t−(i−1)−1`.

Its collapse to `⟪genVec leftWeight, M_lazy^{j−i−1} (genVec fWeight)⟫` (for `i < j`) is the
theorem `lazy_expectZiZj_eq_pow_inner`. -/
noncomputable def lazy_expectZiZj [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) : ℝ :=
  (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
      (∑ m' : V, (P.leftWeight t sigmaTilde m') * P.lazyGapInner t sigmaTilde i j m') /
    ((P.walkSpace t).card : ℝ)

/-! ## Eq (11): the lazy second moment `E_lazy[Z²]` -/

/-- The **lazy second moment** `E_lazy[Z²] = ∑_{i,j∈I} E_lazy[ZᵢZⱼ]` (Dinur Eq (11)), the
self-looped analogue of `expectZcountSq_eq_sum`. -/
noncomputable def lazy_expectZcountSq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  ∑ i ∈ middleWindow t, ∑ j ∈ middleWindow t,
    P.lazy_expectZiZj t sigmaTilde i j

/-! ## The self-looped graph's normalized adjacency (cf. Dinur Cor 2.4) -/

omit [Fintype S] [DecidableEq S] in
/-- Adding `c` self-loops per vertex to the base graph and normalising at the resulting degree
`2d + 2c` gives the lazy operator with `stay = c/(d+c)`, `move = d/(d+c)`. The adjacency count
matrix of `baseGraph` is `2·adjMatrix` (each edge as two darts), which is why the
denominator is `d+c`. The collapse lemmas do not use this identity: the walk model uses the
binomial mixture with `p = 1 − 1/d`, which corresponds to the non-integer `c = d/(d−1)`. -/
theorem normalizedAdj_addSelfLoopsCount_baseGraph (P : PoweringData V S)
    (hd : 0 < P.d) (c : ℕ) :
    normalizedAdj (addSelfLoopsCount P.baseGraph c) (2 * P.d + 2 * c) =
      lazyNormalizedAdj P.baseGraph (2 * P.d)
        ((c : ℝ) / (P.d + c)) ((P.d : ℝ) / (P.d + c)) := by
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hdne : (P.d : ℝ) ≠ 0 := hdR.ne'
  have hsum : (P.d : ℝ) + (c : ℝ) > 0 := by positivity
  have hsumne : (P.d : ℝ) + (c : ℝ) ≠ 0 := hsum.ne'
  have hden : (2 * (P.d : ℝ) + 2 * (c : ℝ)) ≠ 0 := by
    have : 2 * (P.d : ℝ) + 2 * (c : ℝ) = 2 * ((P.d : ℝ) + (c : ℝ)) := by ring
    rw [this]; positivity
  unfold lazyNormalizedAdj normalizedAdj
  rw [adjCountMatrix_addSelfLoopsCount, adjCountMatrix_baseGraph_eq]
  rw [map_add, map_smul, map_smul]
  have hone : Matrix.toEuclideanLin (1 : Matrix V V ℝ) =
      (LinearMap.id : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
    ext x i; simp
  rw [hone]
  -- Both sides are scalar combinations of `toEuclideanLin A` and `id`; match coefficients.
  ext x i
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hcast : ((2 * P.d + 2 * c : ℕ) : ℝ) = 2 * (P.d : ℝ) + 2 * (c : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp
  push_cast
  ring

/-! ## The `σ`-generic lazy gap statistic and second moment -/

/-- **The `σ`-generic lazy gap inner statistic.** Same shape as `lazyGapInner`, with
`fWeight t sigmaTilde` replaced by the `σ`-generic `fWeightOn σ`. Neither `t` nor
`sigmaTilde` is needed: they enter `lazyGapInner` only through the decoder inside
`fWeight`. -/
noncomputable def lazyGapInnerOn (P : PoweringData V S) (σ : Assignment V S)
    (i j : ℕ) (m' : V) : ℝ :=
  ∑ kg ∈ Finset.range (j - i),
    Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
      ⟪indicatorVec ({m'} : Finset V),
        ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
          (genVec (P.fWeightOn σ))⟫

/-- `lazyGapInner` is `lazyGapInnerOn` at the decoder `popularOpinion`. -/
theorem lazyGapInner_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (m' : V) :
    P.lazyGapInner t sigmaTilde i j m' =
      P.lazyGapInnerOn (P.popularOpinion t sigmaTilde) i j m' := by
  unfold lazyGapInner lazyGapInnerOn
  rw [P.fWeight_eq_on t sigmaTilde]

/-- **The `σ`-generic lazy second moment `E_lazy,On[ZᵢZⱼ]`.** Same shape as
`lazy_expectZiZj`, with `leftWeight t sigmaTilde` replaced by `leftWeightOn σ` and
`lazyGapInner t sigmaTilde` by `lazyGapInnerOn σ`. The `d`-power normalization and the
normalizer `|walkSpace t|` do not depend on the decoder, so only `t` is kept. -/
noncomputable def lazy_expectZiZjOn (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (i j : ℕ) : ℝ :=
  (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
      (∑ m' : V, (P.leftWeightOn σ m') * P.lazyGapInnerOn σ i j m') /
    ((P.walkSpace t).card : ℝ)

/-- `lazy_expectZiZj` is `lazy_expectZiZjOn` at the decoder `popularOpinion`. -/
theorem lazy_expectZiZj_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) :
    P.lazy_expectZiZj t sigmaTilde i j =
      P.lazy_expectZiZjOn t (P.popularOpinion t sigmaTilde) i j := by
  unfold lazy_expectZiZj lazy_expectZiZjOn
  rw [P.leftWeight_eq_on t sigmaTilde]
  simp_rw [P.lazyGapInner_eq_on t sigmaTilde]

end PoweringData

end
end PCP.Dinur
