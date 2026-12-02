import PCP.Dinur.SelfLoop.WalkSpace
import PCP.Dinur.SelfLoop.FirstMomentSplit
import PCP.Dinur.SelfLoop.MomentBounds
import PCP.Dinur.SelfLoop.Split

/-!
# Self-looped first and second moments

This module relates the self-looped sample space `selfLoopWalkSpace`, weighted by the
binomial-mixture weights `lazyWalkWeight`, to the lazy moment expressions of Equations
(9)–(11) of I. Dinur, *The PCP theorem by gap amplification*.  Writing `p = lazyMoveProb`,
the first-moment identity is

`∑ w, weight w * lazyNcount w = p * lazy_expectN` (`selfLoop_avg_N_eq`).

The second moment of the bare count `Z` splits into a diagonal term with factor `p` and an
off-diagonal term with factor `p²` (`selfLoop_avg_Zsq_eq`); the `min`/`max` ordering there
covers the two orientations of a pair of distinct positions.  The factors `p` and `p²`
appear because the hit indicators vanish on steps that stay put.

`selfLoop_avg_N_eq` sums the per-index identity `selfLoop_avg_Ni_eq_of` of
`PCP.Dinur.SelfLoop.Split`.  It assumes `hpopAnchor`, `hpopP` and `hpopS`, which identify the
popular opinions at the ball, prefix and suffix lengths.  The first moment uses seated
prefix/suffix reading counts, keeping the ball-membership conditions of `hitByEdgeSL`; the
second moment of `Z` has no opinion or ball conditions.  From these the file proves the
second-moment bound `∑ w·N² ≤ 2·lazy_expectNcountSq` (`selfLoop_avg_Nsq_le`, using
`N ≤ Z`) and its positivity (`selfLoop_Nsq_pos`, from `0 < lazy_expectN`).  The last two
sections repeat these results for an arbitrary decoder `σ`, without the `hpop` hypotheses.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The per-index first-moment counting bijection -/

/-- Per-index first-moment identity for a self-looped walk (Dinur equations (9)--(10)).

The weighted hit count equals `lazyMoveProb * lazy_expectNi`. A hit requires a
move at the selected step, accounting for the probability factor. The hypotheses
identify the popular symbols for the anchor, prefix, and suffix lengths;
`lazy_expectNi` retains the seated reading counts needed for the ball alphabet.
The split identity is `selfLoop_avg_Ni_eq_of` in `PCP.Dinur.SelfLoop.Split`. -/
theorem selfLoop_avg_Ni_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t)
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ m : V, P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ m' : V, P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i)
      = P.lazyMoveProb * P.lazy_expectNi t sigmaTilde i :=
  P.selfLoop_avg_Ni_eq_of t sigmaTilde i hi hle hpopAnchor hpopP hpopS

/-- Summing the per-index identities gives the first moment
`∑ w, lazyWalkWeight w * lazyNcount w = lazyMoveProb * lazy_expectN`.
The finite sum over the middle window commutes with the weighted walk sum. -/
theorem selfLoop_avg_N_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ i ∈ middleWindow t, ∀ m : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ i ∈ middleWindow t, ∀ m' : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNcount t sigmaTilde w)
      = P.lazyMoveProb * P.lazy_expectN t sigmaTilde := by
  unfold lazyNcount lazy_expectN
  -- Distribute the weight through the middle-window sum, then swap the sums.
  have hdistr : ∀ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * (∑ i ∈ middleWindow t, P.lazyNi t sigmaTilde w i)
        = ∑ i ∈ middleWindow t, P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i :=
    fun w _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl hdistr, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact P.selfLoop_avg_Ni_eq t sigmaTilde i (middleWindow_one_le hi)
    (mem_middleWindow.mp hi).1 hpopAnchor (hpopP i hi) (hpopS i hi)

/-! ## The pair / second-moment counting bijection -/

/-- Bare-Z second moment (Dinur equation (11)).

Expand the square into diagonal and off-diagonal terms. Since `lazyZi` is an
indicator, its diagonal square is itself. One forced move contributes
`lazyMoveProb`; two distinct forced moves contribute `lazyMoveProb²`.
The off-diagonal kernel reads the earlier position first, using `min i j` and
`max i j`, while the sum includes both orientations. -/
theorem selfLoop_avg_Zsq_eq [Nonempty S] [Nonempty V] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyZcountSL t sigmaTilde w ^ 2)
      = P.lazyMoveProb * (∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i)
        + P.lazyMoveProb ^ 2 *
          (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazy_expectZiZj t sigmaTilde (min i j) (max i j)) :=
  P.selfLoop_avg_Zsq_eq_of hd t sigmaTilde

/-! ## The factor 2 from the two orientations of an off-diagonal pair -/

/-- **Pointwise factor-2 split.**  For `i ≠ j`, the min/max term equals the sum of the two
ordered terms `lazy_expectZiZj i j + lazy_expectZiZj j i`: one of them is the min/max term,
and the other, with the larger index first, is `0` (`lazy_expectZiZj_eq_zero_of_gt`). -/
theorem lazy_expectZiZj_minmax_eq_add [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i ≠ j) :
    P.lazy_expectZiZj t sigmaTilde (min i j) (max i j)
      = P.lazy_expectZiZj t sigmaTilde i j + P.lazy_expectZiZj t sigmaTilde j i := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le,
      P.lazy_expectZiZj_eq_zero_of_gt t sigmaTilde j i hlt, add_zero]
  · rw [min_eq_right hgt.le, max_eq_left hgt.le,
      P.lazy_expectZiZj_eq_zero_of_gt t sigmaTilde i j hgt, zero_add]

/-- **The min/max off-diagonal sum is twice the ordered off-diagonal sum:**
`∑_{i≠j} lazy_expectZiZj (min i j) (max i j) = 2·∑_{i≠j} lazy_expectZiZj i j`.
This is the factor 2 in the second moment of `Z`: the symmetric product `lazyZi i · lazyZi j`
counts each unordered pair twice in the sum over ordered pairs. -/
theorem offdiag_minmax_eq_two_offdiag [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZj t sigmaTilde (min i j) (max i j))
      = 2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZj t sigmaTilde i j := by
  classical
  -- Pointwise: the min/max term is `EZZ i j + EZZ j i` (one of them is `0`).
  have hpt : (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZj t sigmaTilde (min i j) (max i j))
      = (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          (P.lazy_expectZiZj t sigmaTilde i j + P.lazy_expectZiZj t sigmaTilde j i)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    exact P.lazy_expectZiZj_minmax_eq_add t sigmaTilde i j
      (Finset.ne_of_mem_erase hj).symm
  rw [hpt, Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib]
  -- The swapped sum equals the original, by reindexing the symmetric domain.
  have hswap : (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZj t sigmaTilde j i)
      = ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZj t sigmaTilde i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.2, (hp.2.1).symm, hp.1⟩
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.2, (hp.2.1).symm, hp.1⟩
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
  rw [hswap]; ring

/-! ## Nonnegativity of the diagonal and off-diagonal `Z`-moment sums -/

/-- **The lazy diagonal `Z`-moment is nonnegative.**  `0 ≤ lazy_expectZi i`: the numerator
is a sum of products of nonnegative factors (`d`-powers, walk counts, the `{0,1}`-valued
`ZiKernel`) over the nonnegative normalizer `|walkSpace t|`. -/
theorem lazy_expectZi_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    0 ≤ P.lazy_expectZi t sigmaTilde i := by
  unfold lazy_expectZi
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun m' _ => ?_
  positivity

/-- **The sum of the lazy diagonal `Z`-moments over the middle window is nonnegative.** -/
theorem lazy_diagSum_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    0 ≤ ∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i :=
  Finset.sum_nonneg fun i _ => P.lazy_expectZi_nonneg t sigmaTilde i

/-- **The sum of the lazy off-diagonal `Z`-moments over the middle window is nonnegative.**
By `selfLoop_avg_Zsq_eq`, `p²` times it equals
`∑_{i≠j} ∑_w lazyWalkWeight·lazyZi·lazyZj ≥ 0` (nonnegative weights times `{0,1}`-valued
products), and `p² > 0` since `d ≥ 2`. -/
theorem lazy_offdiagSum_nonneg [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd2 : 2 ≤ P.d) (t : ℕ)
    (hd : 0 < P.d) (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    0 ≤ ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      P.lazy_expectZiZj t sigmaTilde i j := by
  classical
  have hp : 0 < P.lazyMoveProb := P.lazyMoveProb_pos hd2
  have hp2 : 0 < P.lazyMoveProb ^ 2 := by positivity
  -- The self-looped off-diagonal weighted sum is nonnegative.
  have hwsum : 0 ≤ ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      ∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w *
          (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    refine Finset.sum_nonneg fun w _ => ?_
    refine mul_nonneg (P.lazyWalkWeight_nonneg t hd w) ?_
    have h1 : 0 ≤ P.lazyZi t sigmaTilde w i := by unfold lazyZi; split <;> norm_num
    have h2 : 0 ≤ P.lazyZi t sigmaTilde w j := by unfold lazyZi; split <;> norm_num
    exact mul_nonneg h1 h2
  -- Each inner weighted sum is `p² · lazy_expectZiZj`.
  have hrw : (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      ∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w *
          (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j))
      = P.lazyMoveProb ^ 2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZj t sigmaTilde (min i j) (max i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact P.selfLoop_avg_ZiZj_eq hd t sigmaTilde i j (Finset.ne_of_mem_erase hj).symm
      (middleWindow_one_le hi) (mem_middleWindow.mp hi).1
      (middleWindow_one_le (Finset.mem_of_mem_erase hj))
      (mem_middleWindow.mp (Finset.mem_of_mem_erase hj)).1
  rw [hrw, P.offdiag_minmax_eq_two_offdiag t sigmaTilde] at hwsum
  -- `0 ≤ p²·2·(ordered off-diagonal sum)` and `p² > 0`.
  by_contra hneg
  push Not at hneg
  have : P.lazyMoveProb ^ 2 *
      (2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZj t sigmaTilde i j) < 0 := by
    have h2 : (2 : ℝ) * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZj t sigmaTilde i j < 0 := by linarith
    exact mul_neg_of_pos_of_neg hp2 h2
  linarith

/-- **The arithmetic of `selfLoop_avg_Nsq_le`.**  If `p ≤ 1`, `p² ≤ 1`, `D ≥ 0` and `Q ≥ 0`,
then `p·D + p²·(2Q) ≤ 2·(D + Q)`. -/
theorem lazy_pZsq_le_two_expectNcountSq_aux (p D Q : ℝ)
    (hp1 : p ≤ 1) (hp2 : p ^ 2 ≤ 1) (hD : 0 ≤ D) (hQ : 0 ≤ Q) :
    p * D + p ^ 2 * (2 * Q) ≤ 2 * (D + Q) := by
  nlinarith [mul_le_of_le_one_left hD hp1, mul_le_of_le_one_left hQ hp2]

/-- **Second-moment bound with factor 2**:
`∑_w lazyWalkWeight·lazyNcount² ≤ 2·lazy_expectNcountSq`.  The proof combines
`selfLoop_Nsq_le_Zsq` (`∑ w·N² ≤ ∑ w·Z²`) with `selfLoop_avg_Zsq_eq`
(`∑ w·Z² = p·diag + p²·(min/max off-diagonal)`).  By `offdiag_minmax_eq_two_offdiag` the
min/max off-diagonal sum is twice the ordered one, since the symmetric product
`lazyZi·lazyZi` counts each unordered pair twice.  Hence
`∑ w·Z² = p·diag + 2p²·(ordered off-diagonal) ≤ 2·(diag + ordered off-diagonal)
= 2·lazy_expectNcountSq`.  The factor 2 enters the final constant `p²c1²/(2c2)` of the
amplification theorem. -/
theorem selfLoop_avg_Nsq_le [Nonempty S] [Nonempty V] (P : PoweringData V S) (hd : 0 < P.d)
    (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNcount t sigmaTilde w ^ 2)
      ≤ 2 * P.lazy_expectNcountSq t sigmaTilde := by
  have hNZ := P.selfLoop_Nsq_le_Zsq t sigmaTilde (P.lazyWalkWeight t)
    (fun w _ => P.lazyWalkWeight_nonneg t hd w)
  rw [P.selfLoop_avg_Zsq_eq hd t sigmaTilde,
    P.offdiag_minmax_eq_two_offdiag t sigmaTilde] at hNZ
  -- `p·diag + 2p²·offdiag ≤ 2·(diag + offdiag) = 2·lazy_expectNcountSq`.
  have hp0 : 0 ≤ P.lazyMoveProb := P.lazyMoveProb_nonneg hd
  have hp1 : P.lazyMoveProb ≤ 1 := P.lazyMoveProb_le_one hd
  have hp2 : P.lazyMoveProb ^ 2 ≤ 1 := by nlinarith
  have hdiag := P.lazy_diagSum_nonneg t sigmaTilde
  have hoff := P.lazy_offdiagSum_nonneg hd2 t hd sigmaTilde
  have hkey :
      P.lazyMoveProb * (∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i)
        + P.lazyMoveProb ^ 2 *
          (2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazy_expectZiZj t sigmaTilde i j)
      ≤ 2 * P.lazy_expectNcountSq t sigmaTilde := by
    rw [lazy_expectNcountSq, lazy_expectZcountSq_diag]
    exact lazy_pZsq_le_two_expectNcountSq_aux P.lazyMoveProb _ _ hp1 hp2 hdiag hoff
  exact le_trans hNZ hkey

/-! ## Positivity of the weighted second moment -/

/-- **A positive weighted sum of nonnegative terms has a positive summand.**  If
`∑_{w∈s} f w > 0` and every `f w ≥ 0`, some `w ∈ s` has `0 < f w`. -/
theorem exists_pos_of_sum_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hpos : 0 < ∑ w ∈ s, f w) :
    ∃ w ∈ s, 0 < f w := by
  by_contra hcon
  push Not at hcon
  have : ∑ w ∈ s, f w ≤ 0 := Finset.sum_nonpos fun w hw => hcon w hw
  linarith

/-- **The weighted second moment of `N` is positive** when `0 < lazy_expectN` (and under
`hpopAnchor`, `hpopP`, `hpopS`).  Dinur's Lemma 6.2 gives `0 < lazy_expectN` from
`c₁√t·ρ ≤ E_lazy[N]` with `c₁, √t, ρ > 0`.  By `selfLoop_avg_N_eq`,
`0 < ∑_w lazyWalkWeight·lazyNcount`, so some walk `w` has `0 < lazyWalkWeight w` and
`0 < lazyNcount w`; its term `lazyWalkWeight w · lazyNcount w ^ 2` is positive and all terms
are nonnegative. -/
theorem selfLoop_Nsq_pos [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d)
    (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ i ∈ middleWindow t, ∀ m : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ i ∈ middleWindow t, ∀ m' : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m')
    (hEN : 0 < P.lazy_expectN t sigmaTilde) :
    0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyNcount t sigmaTilde w ^ 2 := by
  -- `0 < ∑ w·N = p·lazy_expectN`, by `selfLoop_avg_N_eq` and `0 < p` (`d ≥ 2`).
  have hsumN : 0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyNcount t sigmaTilde w := by
    rw [P.selfLoop_avg_N_eq t sigmaTilde hpopAnchor hpopP hpopS]
    exact mul_pos (P.lazyMoveProb_pos hd2) hEN
  obtain ⟨w, hwmem, hwpos⟩ :=
    exists_pos_of_sum_pos (P.selfLoopWalkSpace t)
      (fun w => P.lazyWalkWeight t w * P.lazyNcount t sigmaTilde w) hsumN
  -- Both factors of the positive product are positive.
  have hwt_nonneg : 0 ≤ P.lazyWalkWeight t w := P.lazyWalkWeight_nonneg t hd w
  have hN_nonneg : 0 ≤ P.lazyNcount t sigmaTilde w := P.lazyNcount_nonneg t sigmaTilde w
  have hwt_pos : 0 < P.lazyWalkWeight t w := by
    rcases lt_or_eq_of_le hwt_nonneg with h | h
    · exact h
    · exfalso; rw [← h] at hwpos; simp at hwpos
  have hN_pos : 0 < P.lazyNcount t sigmaTilde w := by
    rcases lt_or_eq_of_le hN_nonneg with h | h
    · exact h
    · exfalso; rw [← h] at hwpos; simp at hwpos
  -- That walk gives a positive squared term; all terms are `≥ 0`.
  refine Finset.sum_pos' (fun w' hw' => ?_) ⟨w, hwmem, ?_⟩
  · exact mul_nonneg (P.lazyWalkWeight_nonneg t hd w') (sq_nonneg _)
  · exact mul_pos hwt_pos (pow_pos hN_pos 2)

/-! ## First-moment identities for a decoder `σ` -/

omit [Fintype S] in
/-- `lazyNcountOn` is nonnegative (a sum of `{0,1}` indicators). -/
theorem lazyNcountOn_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) :
    0 ≤ P.lazyNcountOn t sigmaTilde σ w := by
  unfold lazyNcountOn lazyNiOn
  refine Finset.sum_nonneg fun i _ => ?_
  split <;> norm_num

omit [Fintype S] in
/-- **Per-index first-moment identity for a decoder `σ`.**
The analogue of `selfLoop_avg_Ni_eq`: the `lazyWalkWeight`-weighted sum of `lazyNiOn σ`
equals `p · lazy_expectNiOn σ i`.  The three `hpop*` hypotheses are not needed, because the
same `σ` appears in `lazyNiOn` and `lazy_expectNiOn` (see `selfLoop_avg_NiOn_eq_of`). -/
theorem selfLoop_avg_NiOn_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i)
      = P.lazyMoveProb * P.lazy_expectNiOn t sigmaTilde σ i :=
  P.selfLoop_avg_NiOn_eq_of t sigmaTilde σ i hi hle

omit [Fintype S] in
/-- **First-moment identity for a decoder `σ`.**  The analogue of `selfLoop_avg_N_eq`:
`∑_w lazyWalkWeight·lazyNcountOn σ = p·lazy_expectNOn σ`, by summing
`selfLoop_avg_NiOn_eq` over the middle window. -/
theorem selfLoop_avg_NOn_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNcountOn t sigmaTilde σ w)
      = P.lazyMoveProb * P.lazy_expectNOn t sigmaTilde σ := by
  unfold lazyNcountOn lazy_expectNOn
  have hdistr : ∀ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * (∑ i ∈ middleWindow t, P.lazyNiOn t sigmaTilde σ w i)
        = ∑ i ∈ middleWindow t, P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i :=
    fun w _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl hdistr, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact P.selfLoop_avg_NiOn_eq t sigmaTilde σ i (middleWindow_one_le hi)
    (mem_middleWindow.mp hi).1

omit [Fintype S] in
/-- **Positivity of the second moment for a decoder `σ`.**  The analogue of
`selfLoop_Nsq_pos`: if `0 < lazy_expectNOn σ`, the weighted second moment of
`lazyNcountOn σ` is positive.  By `selfLoop_avg_NOn_eq`, some walk `w` has
`0 < lazyWalkWeight w · lazyNcountOn σ w`; its squared term is positive and all terms are
`≥ 0`. -/
theorem selfLoop_NsqOn_pos [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (hEN : 0 < P.lazy_expectNOn t sigmaTilde σ) :
    0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2 := by
  have hsumN : 0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyNcountOn t sigmaTilde σ w := by
    rw [P.selfLoop_avg_NOn_eq t sigmaTilde σ]
    exact mul_pos (P.lazyMoveProb_pos hd2) hEN
  obtain ⟨w, hwmem, hwpos⟩ :=
    exists_pos_of_sum_pos (P.selfLoopWalkSpace t)
      (fun w => P.lazyWalkWeight t w * P.lazyNcountOn t sigmaTilde σ w) hsumN
  have hwt_nonneg : 0 ≤ P.lazyWalkWeight t w := P.lazyWalkWeight_nonneg t hd w
  have hN_nonneg : 0 ≤ P.lazyNcountOn t sigmaTilde σ w :=
    P.lazyNcountOn_nonneg t sigmaTilde σ w
  have hwt_pos : 0 < P.lazyWalkWeight t w := by
    rcases lt_or_eq_of_le hwt_nonneg with h | h
    · exact h
    · exfalso; rw [← h] at hwpos; simp at hwpos
  have hN_pos : 0 < P.lazyNcountOn t sigmaTilde σ w := by
    rcases lt_or_eq_of_le hN_nonneg with h | h
    · exact h
    · exfalso; rw [← h] at hwpos; simp at hwpos
  refine Finset.sum_pos' (fun w' hw' => ?_) ⟨w, hwmem, ?_⟩
  · exact mul_nonneg (P.lazyWalkWeight_nonneg t hd w') (sq_nonneg _)
  · exact mul_pos hwt_pos (pow_pos hN_pos 2)

/-! ## The second moment of `Z` and the factor 2 for a decoder `σ` -/

omit [Fintype S] in
/-- The analogue of `selfLoop_avg_Zsq_eq` for a decoder `σ`: the second moment of
`lazyZcountSLOn σ` splits into `p·diag + p²·(min/max off-diagonal)`.  It follows from the
per-position identities via `selfLoop_avg_ZsqOn_eq_of` (`PCP.Dinur.SelfLoop.Split`). -/
theorem selfLoop_avg_ZsqOn_eq [Nonempty S] [Nonempty V] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ) (σ : Assignment V S) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyZcountSLOn t σ w ^ 2)
      = P.lazyMoveProb * (∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i)
        + P.lazyMoveProb ^ 2 *
          (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazy_expectZiZjOn t σ (min i j) (max i j)) :=
  P.selfLoop_avg_ZsqOn_eq_of hd t σ

omit [Fintype S] in
/-- The analogue of `selfLoop_Nsq_le_Zsq` for a decoder `σ`: for nonnegative weights, the
weighted second moment of `lazyNcountOn σ` is at most that of `lazyZcountSLOn σ`, since
`0 ≤ N ≤ Z` pointwise (`selfLoop_N_le_ZOn`). -/
theorem selfLoop_NsqOn_le_ZsqOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (weight : SelfLoopWalkIndex P t → ℝ)
    (hw : ∀ w ∈ P.selfLoopWalkSpace t, 0 ≤ weight w) :
    (∑ w ∈ P.selfLoopWalkSpace t, weight w * P.lazyNcountOn t sigmaTilde σ w ^ 2) ≤
      (∑ w ∈ P.selfLoopWalkSpace t, weight w * P.lazyZcountSLOn t σ w ^ 2) := by
  refine Finset.sum_le_sum fun w hw' => ?_
  have hN0 : 0 ≤ P.lazyNcountOn t sigmaTilde σ w := P.lazyNcountOn_nonneg t sigmaTilde σ w
  have hNZ : P.lazyNcountOn t sigmaTilde σ w ≤ P.lazyZcountSLOn t σ w :=
    P.selfLoop_N_le_ZOn t sigmaTilde σ w
  have hsq : P.lazyNcountOn t sigmaTilde σ w ^ 2 ≤ P.lazyZcountSLOn t σ w ^ 2 :=
    pow_le_pow_left₀ hN0 hNZ 2
  exact mul_le_mul_of_nonneg_left hsq (hw w hw')

omit [Fintype S] in
/-- `σ`-generic version of `lazy_expectZiZj_eq_zero_of_gt`.
Same proof as the single-decoder version, with the `On`-objects substituted. -/
theorem lazy_expectZiZjOn_eq_zero_of_gt [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (i j : ℕ) (hgt : j < i) :
    P.lazy_expectZiZjOn t σ i j = 0 := by
  unfold lazy_expectZiZjOn
  have hempty : j - i = 0 := by omega
  have hgapzero : ∀ m' : V, P.lazyGapInnerOn σ i j m' = 0 := by
    intro m'
    unfold lazyGapInnerOn
    rw [hempty, Finset.range_zero, Finset.sum_empty]
  rw [Finset.sum_congr rfl fun m' _ => by rw [hgapzero m', mul_zero]]
  simp

omit [Fintype S] in
/-- `σ`-generic version of `lazy_expectZiZj_minmax_eq_add`.
Same proof as the single-decoder version, with the `On`-objects substituted. -/
theorem lazy_expectZiZjOn_minmax_eq_add [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (i j : ℕ) (hij : i ≠ j) :
    P.lazy_expectZiZjOn t σ (min i j) (max i j)
      = P.lazy_expectZiZjOn t σ i j + P.lazy_expectZiZjOn t σ j i := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le,
      P.lazy_expectZiZjOn_eq_zero_of_gt t σ j i hlt, add_zero]
  · rw [min_eq_right hgt.le, max_eq_left hgt.le,
      P.lazy_expectZiZjOn_eq_zero_of_gt t σ i j hgt, zero_add]

omit [Fintype S] in
/-- `σ`-generic version of `offdiag_minmax_eq_two_offdiag`.
Same proof as the single-decoder version, with the `On`-objects substituted. -/
theorem offdiag_minmaxOn_eq_two_offdiag [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) :
    (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZjOn t σ (min i j) (max i j))
      = 2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZjOn t σ i j := by
  classical
  -- Pointwise: the min/max term is `EZZ i j + EZZ j i` (one of them is `0`).
  have hpt : (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZjOn t σ (min i j) (max i j))
      = (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          (P.lazy_expectZiZjOn t σ i j + P.lazy_expectZiZjOn t σ j i)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    exact P.lazy_expectZiZjOn_minmax_eq_add t σ i j
      (Finset.ne_of_mem_erase hj).symm
  rw [hpt, Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib]
  -- The swapped sum equals the original, by reindexing the symmetric domain.
  have hswap : (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZjOn t σ j i)
      = ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZjOn t σ i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.2, (hp.2.1).symm, hp.1⟩
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.2, (hp.2.1).symm, hp.1⟩
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
  rw [hswap]; ring

omit [Fintype S] in
/-- `σ`-generic version of `lazy_expectZi_nonneg`.
Same proof as the single-decoder version, with the `On`-objects substituted. -/
theorem lazy_expectZiOn_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (i : ℕ) :
    0 ≤ P.lazy_expectZiOn t σ i := by
  unfold lazy_expectZiOn
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun m' _ => ?_
  positivity

omit [Fintype S] in
/-- `σ`-generic version of `lazy_diagSum_nonneg`.
Same proof as the single-decoder version, with the `On`-objects substituted. -/
theorem lazy_diagSumOn_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) :
    0 ≤ ∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i :=
  Finset.sum_nonneg fun i _ => P.lazy_expectZiOn_nonneg t σ i

omit [Fintype S] in
/-- `σ`-generic version of `lazy_offdiagSum_nonneg`.
Same proof as the single-decoder version, with the `On`-objects substituted. -/
theorem lazy_offdiagSumOn_nonneg [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd2 : 2 ≤ P.d) (t : ℕ)
    (hd : 0 < P.d) (σ : Assignment V S) :
    0 ≤ ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      P.lazy_expectZiZjOn t σ i j := by
  classical
  have hp : 0 < P.lazyMoveProb := P.lazyMoveProb_pos hd2
  have hp2 : 0 < P.lazyMoveProb ^ 2 := by positivity
  -- The self-looped off-diagonal weighted sum is nonnegative.
  have hwsum : 0 ≤ ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      ∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w *
          (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    refine Finset.sum_nonneg fun w _ => ?_
    refine mul_nonneg (P.lazyWalkWeight_nonneg t hd w) ?_
    have h1 : 0 ≤ P.lazyZiOn t σ w i := by unfold lazyZiOn; split <;> norm_num
    have h2 : 0 ≤ P.lazyZiOn t σ w j := by unfold lazyZiOn; split <;> norm_num
    exact mul_nonneg h1 h2
  -- Each inner weighted sum is `p² · lazy_expectZiZjOn`.
  have hrw : (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
      ∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w *
          (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j))
      = P.lazyMoveProb ^ 2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZjOn t σ (min i j) (max i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact P.selfLoop_avg_ZiZjOn_eq hd t σ i j (Finset.ne_of_mem_erase hj).symm
      (middleWindow_one_le hi) (mem_middleWindow.mp hi).1
      (middleWindow_one_le (Finset.mem_of_mem_erase hj))
      (mem_middleWindow.mp (Finset.mem_of_mem_erase hj)).1
  rw [hrw, P.offdiag_minmaxOn_eq_two_offdiag t σ] at hwsum
  -- `0 ≤ p²·2·(ordered off-diagonal sum)` and `p² > 0`.
  by_contra hneg
  push Not at hneg
  have : P.lazyMoveProb ^ 2 *
      (2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZjOn t σ i j) < 0 := by
    have h2 : (2 : ℝ) * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
        P.lazy_expectZiZjOn t σ i j < 0 := by linarith
    exact mul_neg_of_pos_of_neg hp2 h2
  linarith

omit [Fintype S] in
/-- **Second-moment bound for a decoder `σ`.**  The analogue of `selfLoop_avg_Nsq_le`:
`∑_w lazyWalkWeight·lazyNcountOn σ² ≤ 2·lazy_expectNcountSqOn σ`.

The proof is that of `selfLoop_avg_Nsq_le`: the bound `N ≤ Z` (`selfLoop_NsqOn_le_ZsqOn`)
followed by `selfLoop_avg_ZsqOn_eq` (whose per-position identities
`selfLoop_avg_ZiOn_eq`/`selfLoop_avg_ZiZjOn_eq`/`selfLoop_avg_ZsqOn_eq_of` are in
`PCP.Dinur.SelfLoop.Split`), the factor 2 from `offdiag_minmaxOn_eq_two_offdiag`, and
`lazy_pZsq_le_two_expectNcountSq_aux`. -/
theorem selfLoop_avg_NsqOn_le [Nonempty S] [Nonempty V] (P : PoweringData V S) (hd : 0 < P.d)
    (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2)
      ≤ 2 * P.lazy_expectNcountSqOn t σ := by
  have hNZ := P.selfLoop_NsqOn_le_ZsqOn t sigmaTilde σ (P.lazyWalkWeight t)
    (fun w _ => P.lazyWalkWeight_nonneg t hd w)
  rw [P.selfLoop_avg_ZsqOn_eq hd t σ,
    P.offdiag_minmaxOn_eq_two_offdiag t σ] at hNZ
  -- `p·diag + 2p²·offdiag ≤ 2·(diag + offdiag) = 2·lazy_expectNcountSqOn`.
  have hp0 : 0 ≤ P.lazyMoveProb := P.lazyMoveProb_nonneg hd
  have hp1 : P.lazyMoveProb ≤ 1 := P.lazyMoveProb_le_one hd
  have hp2 : P.lazyMoveProb ^ 2 ≤ 1 := by nlinarith
  have hdiag := P.lazy_diagSumOn_nonneg t σ
  have hoff := P.lazy_offdiagSumOn_nonneg hd2 t hd σ
  have hkey :
      P.lazyMoveProb * (∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i)
        + P.lazyMoveProb ^ 2 *
          (2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazy_expectZiZjOn t σ i j)
      ≤ 2 * P.lazy_expectNcountSqOn t σ := by
    rw [lazy_expectNcountSqOn, lazy_expectZcountSq_diagOn]
    exact lazy_pZsq_le_two_expectNcountSq_aux P.lazyMoveProb _ _ hp1 hp2 hdiag hoff
  exact le_trans hNZ hkey

end PoweringData

end
end PCP.Dinur
