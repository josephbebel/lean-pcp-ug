import PCP.Dinur.SelfLoop.WalkSpace
import PCP.Dinur.SelfLoop.Powering
import PCP.Dinur.SelfLoop.FirstMoment
import PCP.Dinur.SelfLoop.MomentBounds
import PCP.Dinur.Powering.WalkFactorization
import PCP.Dinur.SelfLoop.SplitBijection
import PCP.Dinur.Amplification.WindowRegime
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Self-looped split bijections (Eq (9)–(10) and Eq (11) counting)

This module proves the combinatorial counting identities on which the self-looped moment
computations of `PCP.Dinur.SelfLoop.Marginal` rest (Dinur §6, Eq (9)–(10) and Eq (11)).
Each identity says that the weighted sum of a per-position hit indicator over the
self-looped sample space `selfLoopWalkSpace` equals `lazyMoveProb` (for a pair of
positions, `lazyMoveProb²`) times the corresponding edge-indexed lazy moment.

## Main results

* `Binomial.binomPMF_add_convolve`: the additive binomial convolution
  `binomPMF (a+b) p k = ∑_{j≤k} binomPMF a p j · binomPMF b p (k-j)` (Vandermonde), and
  the pattern-counting lemmas `card_patMoveCount_fiber`, `sum_patMoveCount_group`.
* `sum_lazyWalkWeight_eq_one`: the self-looped walk weight is a probability measure.
* `selfLoop_avg_Zi_eq`, `selfLoop_avg_Ni_eq_of`: the first-moment (diagonal) identities
  for the bare `Zᵢ` and the opinion-matching `Nᵢ` indicators.
* `selfLoop_avg_ZiZj_eq`, `selfLoop_avg_Zsq_eq_of`: the second-moment identities.
* `σ`-generic (`On`) versions of all of these, for an arbitrary decoder `σ`.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open scoped BigOperators

namespace Binomial

/-! ## Binomial convolution (Vandermonde) -/

/-- **Additive binomial convolution (Vandermonde).**  For real `p`,
`binomPMF (a+b) p k = ∑_{j∈range (k+1)} binomPMF a p j · binomPMF b p (k-j)`.

Proven from `Nat.add_choose_eq` (the integer Vandermonde
`(a+b).choose k = ∑_{ij∈antidiagonal k} a.choose ij.1 · b.choose ij.2`), converting the
antidiagonal to `range (k+1)`, then splitting the `p`-power and the `(1-p)`-power on
the support (off-support terms vanish since `a.choose j = 0` for `j > a`). -/
theorem binomPMF_add_convolve (a b : ℕ) (p : ℝ) (k : ℕ) :
    binomPMF (a + b) p k =
      ∑ j ∈ Finset.range (k + 1), binomPMF a p j * binomPMF b p (k - j) := by
  classical
  -- Expand the `(a+b).choose k` factor via Vandermonde over the antidiagonal.
  unfold binomPMF
  rw [Nat.add_choose_eq a b k]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  -- Convert the antidiagonal sum to a `range (k+1)` sum: `ij ↦ (j, k-j)`.
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  -- For `j ≤ k`: split the powers `p^k = p^j·p^(k-j)` and
  -- `(1-p)^(a+b-k) = (1-p)^(a-j)·(1-p)^(b-(k-j))`.
  by_cases hja : j ≤ a
  · by_cases hjb : k - j ≤ b
    · -- on-support: both choices nonzero, arithmetic splits.
      have hpk : p ^ k = p ^ j * p ^ (k - j) := by
        rw [← pow_add]; congr 1; omega
      have h1p : (1 - p) ^ (a + b - k) = (1 - p) ^ (a - j) * (1 - p) ^ (b - (k - j)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpk, h1p]; ring
    · -- `k - j > b`: `b.choose (k-j) = 0`.
      push Not at hjb
      rw [Nat.choose_eq_zero_of_lt hjb]
      push_cast; ring
  · -- `j > a`: `a.choose j = 0`.
    push Not at hja
    rw [Nat.choose_eq_zero_of_lt hja]
    push_cast; ring

/-- `binomPMF 1 p 1 = p`. -/
theorem binomPMF_one_one (p : ℝ) : binomPMF 1 p 1 = p := by
  unfold binomPMF; simp

/-- `binomPMF 1 p 0 = 1 - p`. -/
theorem binomPMF_one_zero (p : ℝ) : binomPMF 1 p 0 = 1 - p := by
  unfold binomPMF; simp

/-- **Two-fold binomial convolution at a triple split `a + b + c`.**  The move-count
distribution over a length-`(a+b+c)` pattern factors as a convolution of the three
segment move-count distributions:

`binomPMF (a + b + c) p k =
  ∑_{i≤k} ∑_{j≤k-i} binomPMF a p i · binomPMF b p j · binomPMF c p (k-i-j)`.

Proven by applying `binomPMF_add_convolve` to `(a+b)+c` then to `a+b`. -/
theorem binomPMF_add3_convolve (a b c : ℕ) (p : ℝ) (k : ℕ) :
    binomPMF (a + b + c) p k =
      ∑ i ∈ Finset.range (k + 1), binomPMF a p i *
        (∑ j ∈ Finset.range (k - i + 1),
          binomPMF b p j * binomPMF c p (k - i - j)) := by
  classical
  rw [add_assoc, binomPMF_add_convolve a (b + c) p k]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [binomPMF_add_convolve b c p (k - i), Finset.mul_sum]

/-- `PoweringData.patMoveCount pre ≤ n` for `pre : Fin n → Bool` (it is a `card` of a subset of
`Fin n`). -/
theorem patMoveCount_le (n : ℕ) (pre : Fin n → Bool) :
    PoweringData.patMoveCount pre ≤ n := by
  classical
  unfold PoweringData.patMoveCount
  calc (Finset.univ.filter (fun s => pre s = false)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

/-- **The move-count fiber has cardinality `C(n, j)`.**  The number of stay/move patterns
`pre : Fin n → Bool` with exactly `j` moves (`PoweringData.patMoveCount pre = j`) is `n.choose j`:
the map `pre ↦ {s | pre s = false}` is a bijection `(Fin n → Bool) ≃ Finset (Fin n)`
sending the `PoweringData.patMoveCount = j` fiber to the `j`-subsets of `Fin n`. -/
theorem card_patMoveCount_fiber (n j : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
        (fun pre => PoweringData.patMoveCount pre = j)).card = n.choose j := by
  classical
  -- bijection with `j`-subsets of `Fin n` via `pre ↦ {s | pre s = false}`.
  rw [show n.choose j = (Finset.univ : Finset (Fin n)).card.choose j by
        rw [Finset.card_univ, Fintype.card_fin],
      ← Finset.card_powersetCard j (Finset.univ : Finset (Fin n))]
  refine Finset.card_bij'
    (i := fun pre _ => (Finset.univ.filter (fun s => pre s = false)))
    (j := fun (T : Finset (Fin n)) _ => (fun s => decide (s ∉ T)))
    ?_ ?_ ?_ ?_
  · intro pre hpre
    rw [Finset.mem_filter] at hpre
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have := hpre.2
    unfold PoweringData.patMoveCount at this
    exact this
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold PoweringData.patMoveCount
    rw [show (Finset.univ.filter (fun s => decide (s ∉ T) = false)) = T by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        not_not]]
    exact hT.2
  · intro pre _
    funext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : pre s <;> simp
  · intro T _
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_not]

/-- **Move-count grouping of a pattern sum.** For any `g : ℕ → ℝ`, summing
`g (PoweringData.patMoveCount pre)` over all stay/move patterns `pre : Fin n → Bool` partitions by
the move-count value `j`, with exactly `C(n, j)` patterns of move-count `j`:

`∑_{pre : Fin n → Bool} g (PoweringData.patMoveCount pre) = ∑_{j ∈ range (n+1)} (n.choose j) · g j`.

This connects the per-pattern weighting `p^(PoweringData.patMoveCount)` of the split
bijections with the `binomPMF` mixture of the seated reading counts. -/
theorem sum_patMoveCount_group (n : ℕ) (g : ℕ → ℝ) :
    (∑ pre : Fin n → Bool, g (PoweringData.patMoveCount pre))
      = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * g j := by
  classical
  -- group the patterns by their move-count value (which lands in `range (n+1)`).
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun pre : Fin n → Bool => PoweringData.patMoveCount pre)
    (s := (Finset.univ : Finset (Fin n → Bool)))
    (t := Finset.range (n + 1))
    (fun pre _ => ?_)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    -- on the fiber `{pre : PoweringData.patMoveCount pre = j}`, the summand is the constant `g j`.
    rw [Finset.sum_congr rfl (fun pre hpre => by
      rw [(Finset.mem_filter.mp hpre).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- the fiber has cardinality `C(n, j)`: choosing which positions are `false`.
    rw [card_patMoveCount_fiber n j]
  · -- `PoweringData.patMoveCount pre ≤ n`, so it lands in `range (n+1)`.
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact patMoveCount_le n pre

end Binomial

namespace PoweringData

open ConstraintGraph
open scoped RealInnerProductSpace
open Matrix

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]


/-! ## Walk-reversal for endpoint-filtered counts -/

omit [Fintype S] [DecidableEq S] in
/-- **Reversal of an endpoint-filtered walk count.**  For a predicate `Q : V → Prop`
depending only on the far endpoint `u`, the number of length-`k` walks `u → m`
satisfying `Q u` equals the number of length-`k` walks `m → u` satisfying `Q u`
(via `Walk.reverse`).  Summed over `u`, this reverses the bijection's prefix walk
`q : u → m` onto `readCountSeated`'s convention `m → u`. -/
theorem sum_card_filter_walk_reverse (P : PoweringData V S) (k : ℕ) (m : V)
    (Q : V → Prop) [DecidablePred Q] :
    (∑ u : V, ((P.toGraph.finsetWalkLength k u m).filter (fun _ => Q u)).card)
      = ∑ u : V, ((P.toGraph.finsetWalkLength k m u).filter (fun _ => Q u)).card := by
  classical
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.card_bij'
    (i := fun (q : P.toGraph.Walk u m) _ => q.reverse)
    (j := fun (q : P.toGraph.Walk m u) _ => q.reverse)
    ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hq ⊢
    exact ⟨by rw [SimpleGraph.Walk.length_reverse]; exact hq.1, hq.2⟩
  · intro q hq
    rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hq ⊢
    exact ⟨by rw [SimpleGraph.Walk.length_reverse]; exact hq.1, hq.2⟩
  · intro q _; exact q.reverse_reverse
  · intro q _; exact q.reverse_reverse

omit [DecidableEq V] in
/-- **Generic pattern/edge sum interchange.**  Factors the double pattern sum onto the
prefix/suffix marginals: with a global constant `C`, pattern weight `x`, edge weight
`W m m'`, and pattern-indexed marginals `Pr pre m`, `Sf suf m'`,

`∑_pre ∑_suf C·(x^kpre·x^ksuf)·(∑_m ∑_m' W m m'·Pr pre m·Sf suf m')
   = C·∑_m ∑_m' W m m'·(∑_pre x^kpre·Pr pre m)·(∑_suf x^ksuf·Sf suf m')`. -/
theorem sum_pattern_edge_interchange {a b : ℕ} (C x : ℝ)
    (W : V → V → ℝ) (Pr : (Fin a → Bool) → V → ℝ) (Sf : (Fin b → Bool) → V → ℝ) :
    (∑ pre : Fin a → Bool, ∑ suf : Fin b → Bool,
      C * (x ^ (patMoveCount pre) * x ^ (patMoveCount suf)) *
        ∑ m : V, ∑ m' : V, W m m' * Pr pre m * Sf suf m')
      = C * ∑ m : V, ∑ m' : V, W m m' *
          (∑ pre : Fin a → Bool, x ^ (patMoveCount pre) * Pr pre m) *
          (∑ suf : Fin b → Bool, x ^ (patMoveCount suf) * Sf suf m') := by
  classical
  -- Both sides equal the 4-fold sum `∑_pre ∑_suf ∑_m ∑_m' C·(x^kpre·x^ksuf)·(W·Pr·Sf)`.
  trans (∑ pre : Fin a → Bool, ∑ suf : Fin b → Bool, ∑ m : V, ∑ m' : V,
      C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m'))
  · -- Left side: distribute the inner `∑_m ∑_m'` into the pattern weight.
    refine Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun suf _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
  -- Right side: reorder to `∑_m ∑_m' ∑_pre ∑_suf`, then factor.
  rw [show (∑ pre : Fin a → Bool, ∑ suf : Fin b → Bool, ∑ m : V, ∑ m' : V,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m'))
      = ∑ pre : Fin a → Bool, ∑ m : V, ∑ suf : Fin b → Bool, ∑ m' : V,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m')
      from Finset.sum_congr rfl fun pre _ => Finset.sum_comm]
  rw [show (∑ pre : Fin a → Bool, ∑ m : V, ∑ suf : Fin b → Bool, ∑ m' : V,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m'))
      = ∑ m : V, ∑ pre : Fin a → Bool, ∑ suf : Fin b → Bool, ∑ m' : V,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m')
      from Finset.sum_comm]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_rhs => rw [Finset.mul_sum]
  rw [show (∑ pre : Fin a → Bool, ∑ suf : Fin b → Bool, ∑ m' : V,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m'))
      = ∑ pre : Fin a → Bool, ∑ m' : V, ∑ suf : Fin b → Bool,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m')
      from Finset.sum_congr rfl fun pre _ => Finset.sum_comm]
  rw [show (∑ pre : Fin a → Bool, ∑ m' : V, ∑ suf : Fin b → Bool,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m'))
      = ∑ m' : V, ∑ pre : Fin a → Bool, ∑ suf : Fin b → Bool,
        C * (x ^ patMoveCount pre * x ^ patMoveCount suf) * (W m m' * Pr pre m * Sf suf m')
      from Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  -- Factor the RHS product of marginals into the double pattern sum (Finset.sum_mul_sum).
  rw [show C * ((W m m' * ∑ pre : Fin a → Bool, x ^ patMoveCount pre * Pr pre m) *
        (∑ suf : Fin b → Bool, x ^ patMoveCount suf * Sf suf m'))
      = C * W m m' * ((∑ pre : Fin a → Bool, x ^ patMoveCount pre * Pr pre m) *
        (∑ suf : Fin b → Bool, x ^ patMoveCount suf * Sf suf m')) by ring]
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pre _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun suf _ => ?_
  ring

omit [Fintype S] [DecidableEq S] in
/-- **A constant-predicate filter card is the card times the indicator.**  For a
proposition `Q` not depending on the filtered element, `((s.filter (fun _ => Q)).card : ℝ)
= s.card · (if Q then 1 else 0)`. -/
theorem filter_const_card_eq {α : Type*} (s : Finset α) (Q : Prop) [Decidable Q] :
    ((s.filter (fun _ => Q)).card : ℝ) = (s.card : ℝ) * (if Q then (1:ℝ) else 0) := by
  by_cases hQ : Q
  · rw [ite_eq_left hQ, Finset.filter_true_of_mem (fun _ _ => hQ), mul_one]
  · rw [ite_eq_right hQ, Finset.filter_false_of_mem (fun _ _ => hQ), Finset.card_empty,
      Nat.cast_zero, mul_zero]

/-! ## The seated reading-count mixture as a binomial-coefficient sum -/

omit [Fintype S] [DecidableEq S] in
/-- **`(1-lazyMoveProb)·d = 1`.**  Since `lazyMoveProb = 1 - 1/d`, `1 - lazyMoveProb = 1/d`,
so `(1-lazyMoveProb)·d = 1` (for `d ≠ 0`). -/
theorem one_sub_lazyMoveProb_mul_d (P : PoweringData V S) (hd : 0 < P.d) :
    (1 - P.lazyMoveProb) * (P.d : ℝ) = 1 := by
  have hdR : (P.d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
    exact ne_of_gt this
  unfold lazyMoveProb
  rw [sub_sub_cancel]
  field_simp

omit [Fintype S] in
/-- **The seated lazy reading count as a binomial-coefficient sum.**  Expanding the
`binomPMF`/`readProbSeated` mixture and using `(1-p)·d = 1` (`p = lazyMoveProb`), the
`(1-p)^{k-j}·d^{k-j}` factors all collapse to `1`, leaving

`selfLoopReadCountSeated p k m a = ∑_{j∈range(k+1)} C(k,j)·p^j · (readCountSeated j m a : ℝ)`.

This is exactly the form the split bijection's prefix/suffix pattern sum produces
(`sum_patMoveCount_group` applied to the per-length seated walk count). -/
theorem selfLoopReadCountSeated_eq_sum_choose [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (k : ℕ)
    (m : V) (a : S) :
    P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb k m a =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * P.lazyMoveProb ^ j *
          (P.readCountSeated t sigmaTilde j m a : ℝ) := by
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hdne : (P.d : ℝ) ≠ 0 := ne_of_gt hdR
  unfold selfLoopReadCountSeated selfLoopReadProbSeated readProbSeated Binomial.binomPMF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  -- d^k · (C(k,j) p^j (1-p)^(k-j)) · (readCountSeated/d^j)
  --   = C(k,j) p^j · readCountSeated · (d^k/d^j · (1-p)^(k-j))
  --   = C(k,j) p^j · readCountSeated · ((1-p)·d)^(k-j) = ...·1.
  have hcollapse : (P.d : ℝ) ^ k * (1 - P.lazyMoveProb) ^ (k - j) / (P.d : ℝ) ^ j = 1 := by
    rw [show (P.d : ℝ) ^ k = (P.d : ℝ) ^ j * (P.d : ℝ) ^ (k - j) by
          rw [← pow_add]; congr 1; omega]
    rw [show (P.d : ℝ) ^ j * (P.d : ℝ) ^ (k - j) * (1 - P.lazyMoveProb) ^ (k - j)
            / (P.d : ℝ) ^ j
          = (P.d : ℝ) ^ (k - j) * (1 - P.lazyMoveProb) ^ (k - j) by
        field_simp]
    rw [← mul_pow, mul_comm (P.d : ℝ), P.one_sub_lazyMoveProb_mul_d hd, one_pow]
  calc (P.d : ℝ) ^ k *
          ((k.choose j : ℝ) * P.lazyMoveProb ^ j * (1 - P.lazyMoveProb) ^ (k - j) *
            ((P.readCountSeated t sigmaTilde j m a : ℝ) / (P.d : ℝ) ^ j))
      = ((k.choose j : ℝ) * P.lazyMoveProb ^ j *
            (P.readCountSeated t sigmaTilde j m a : ℝ)) *
          ((P.d : ℝ) ^ k * (1 - P.lazyMoveProb) ^ (k - j) / (P.d : ℝ) ^ j) := by
        field_simp
    _ = (k.choose j : ℝ) * P.lazyMoveProb ^ j *
            (P.readCountSeated t sigmaTilde j m a : ℝ) := by rw [hcollapse, mul_one]

omit [Fintype S] in
/-- **The prefix pattern sum of the split bijection is the seated reading count.** Summing
`p^(patMoveCount pre)` times the *endpoint-filtered* loopless prefix walk count
`∑_u #{q ∈ WL(patMoveCount pre, u, m) : m ∈ ball u ∧ opinionAt u m = a}` over all prefix
patterns `pre : Fin n → Bool` gives `selfLoopReadCountSeated p n m a`.

Proof: reverse `q : u → m` onto the `m → u` convention of `readCountSeated`
(`sum_card_filter_walk_reverse`), group the pattern sum by move count
(`sum_patMoveCount_group`), then recognise the binomial-coefficient sum as the seated
lazy reading count (`selfLoopReadCountSeated_eq_sum_choose`). This is the prefix half of
the collapse in `selfLoop_avg_Ni_eq_of`; the suffix half is the `n := t-i` instance with
the second `ballFinset`/opinion conjunct. -/
theorem prefix_pattern_sum_eq_selfLoopReadCountSeated [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (n : ℕ)
    (m : V) (a : S) :
    (∑ pre : Fin n → Bool, P.lazyMoveProb ^ (patMoveCount pre) *
        (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).filter
          (fun _ => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = a)).card))
      = P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb n m a := by
  classical
  -- reverse each prefix walk `u → m` to `m → u` so the count is `readCountSeated`.
  have hrev : ∀ pre : Fin n → Bool,
      (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).filter
          (fun _ => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = a)).card)
        = P.readCountSeated t sigmaTilde (patMoveCount pre) m a := by
    intro pre
    rw [P.sum_card_filter_walk_reverse (patMoveCount pre) m
      (fun u => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = a)]
    rfl
  rw [Finset.sum_congr rfl (fun pre _ => by rw [hrev pre])]
  -- group by move-count: ∑_pre p^k·g(k) = ∑_j C(n,j) p^j g(j) = selfLoopReadCountSeated.
  rw [show (∑ pre : Fin n → Bool, P.lazyMoveProb ^ (patMoveCount pre) *
            (P.readCountSeated t sigmaTilde (patMoveCount pre) m a : ℝ))
        = ∑ pre : Fin n → Bool,
            (fun k => P.lazyMoveProb ^ k * (P.readCountSeated t sigmaTilde k m a : ℝ))
              (patMoveCount pre) from rfl]
  rw [Binomial.sum_patMoveCount_group n
    (fun k => P.lazyMoveProb ^ k * (P.readCountSeated t sigmaTilde k m a : ℝ))]
  rw [P.selfLoopReadCountSeated_eq_sum_choose t sigmaTilde hd n m a]
  refine Finset.sum_congr rfl fun j _ => by ring

omit [Fintype S] in
/-- **The suffix pattern sum of the split bijection is the seated reading count.** Summing
`p^(patMoveCount suf)` times `∑_v #{r ∈ WL(patMoveCount suf, m', v) : m' ∈ ball v ∧
opinionAt v m' = a}` over all suffix patterns gives `selfLoopReadCountSeated p n m' a`.
Unlike the prefix, the suffix walk `r : m' → v` already matches the `m' → v` convention of
`readCountSeated` (reader `v`, read `m'`), so no reversal is needed; group the pattern
sum by move count and recognise the binomial-coefficient sum as the seated lazy count. -/
theorem suffix_pattern_sum_eq_selfLoopReadCountSeated [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (n : ℕ)
    (m' : V) (a : S) :
    (∑ suf : Fin n → Bool, P.lazyMoveProb ^ (patMoveCount suf) *
        (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
          (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = a)).card))
      = P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb n m' a := by
  classical
  -- the suffix walk `m' → v` already matches `readCountSeated`'s convention (no reversal).
  have hcount : ∀ suf : Fin n → Bool,
      (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
          (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = a)).card)
        = P.readCountSeated t sigmaTilde (patMoveCount suf) m' a := by
    intro suf; unfold readCountSeated; rfl
  rw [Finset.sum_congr rfl (fun suf _ => by rw [hcount suf])]
  rw [show (∑ suf : Fin n → Bool, P.lazyMoveProb ^ (patMoveCount suf) *
            (P.readCountSeated t sigmaTilde (patMoveCount suf) m' a : ℝ))
        = ∑ suf : Fin n → Bool,
            (fun k => P.lazyMoveProb ^ k * (P.readCountSeated t sigmaTilde k m' a : ℝ))
              (patMoveCount suf) from rfl]
  rw [Binomial.sum_patMoveCount_group n
    (fun k => P.lazyMoveProb ^ k * (P.readCountSeated t sigmaTilde k m' a : ℝ))]
  rw [P.selfLoopReadCountSeated_eq_sum_choose t sigmaTilde hd n m' a]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ## The total self-looped mass is `1` -/

/-- **Pattern move-count power sum** `∑_{pat : Fin t → Bool} x^(patMoveCount pat) = (1+x)^t`.
Writing `x^#{s : pat s = false} = ∏_s (if pat s = false then x else 1)` and pushing the
sum over `pat : Fin t → Bool` through the product (`Finset.prod_univ_sum`), each factor
becomes `∑_{b:Bool} (if b = false then x else 1) = 1 + x`, so the product is `(1+x)^t`. -/
theorem sum_pow_patMoveCount (t : ℕ) (x : ℝ) :
    ∑ pat : Fin t → Bool, x ^ (patMoveCount pat) = (1 + x) ^ t := by
  classical
  unfold patMoveCount
  have key : ∀ pat : Fin t → Bool,
      x ^ ((Finset.univ.filter (fun s => pat s = false)).card)
        = ∏ s : Fin t, (if pat s = false then x else 1) := by
    intro pat
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [key]
  rw [← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun (_ : Fin t) => (Finset.univ : Finset Bool))
      (fun (_ : Fin t) (b : Bool) => if b = false then x else 1)]
  have hb : ∀ _ : Fin t, ∑ b : Bool, (if b = false then x else 1 : ℝ) = 1 + x := by
    intro _; rw [Fintype.sum_bool]; simp
  rw [Finset.prod_congr rfl (fun i _ => hb i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

omit [Fintype S] [DecidableEq S] in
/-- **`∑_w lazyWalkWeight w = 1`**: the self-looped weight is a probability measure
(Dinur Eq (9)–(10)). By `sum_selfLoopWalkSpace` the sum is
`∑_pat ∑_u ∑_v ∑_{moves∈WL_k(u,v)} (1/|V|)(1/d)^t · lazyMoveProb^k`. The innermost
`∑_{moves}` counts `#WL_k(u,v)`; the free endpoint sum `∑_v #WL_k(u,v) = d^k`
(`sum_card_finsetWalkLength_eq_pow`, row) and the free start sum `∑_u d^k = |V|·d^k`
recover the spatial `d`-powers. Pulling out the `pat`-independent constant
`(1/|V|)(1/d)^t · |V| = (1/d)^t` leaves `∑_pat (lazyMoveProb·d)^(patMoveCount pat)`, which by
`sum_pow_patMoveCount` is `(1 + lazyMoveProb·d)^t = d^t` (since `lazyMoveProb·d = d−1`), and
`(1/d)^t · d^t = 1`. -/
theorem sum_lazyWalkWeight_eq_one (P : PoweringData V S) (t : ℕ) (hd : 0 < P.d)
    [Nonempty V] :
    ∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w = 1 := by
  classical
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this
  rw [P.sum_selfLoopWalkSpace]
  -- Step 1: collapse the innermost move-walk sum to its cardinality, then the v-sum to d^k,
  -- then the u-sum to |V|·d^k.
  have hinner : ∀ pat : Fin t → Bool,
      (∑ u : V, ∑ v : V,
        ∑ _moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
          P.lazyWalkWeight t (⟨pat, u, v, _moves⟩ : SelfLoopWalkIndex P t)) =
        (Fintype.card V : ℝ) * (P.d : ℝ) ^ (patMoveCount pat) *
          ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
            P.lazyMoveProb ^ (patMoveCount pat)) := by
    intro pat
    -- the weight only depends on `patMoveCount pat`, a constant inside these sums.
    have hwconst : ∀ u v : V, ∀ moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
        P.lazyWalkWeight t (⟨pat, u, v, moves⟩ : SelfLoopWalkIndex P t) =
          (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
            P.lazyMoveProb ^ (patMoveCount pat) := by
      intro u v moves _; rfl
    calc (∑ u : V, ∑ v : V,
            ∑ _moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
              P.lazyWalkWeight t (⟨pat, u, v, _moves⟩ : SelfLoopWalkIndex P t))
        = ∑ u : V, ∑ v : V,
            ((P.toGraph.finsetWalkLength (patMoveCount pat) u v).card : ℝ) *
              ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
                P.lazyMoveProb ^ (patMoveCount pat)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_congr rfl (fun moves hm => hwconst u v moves hm),
            Finset.sum_const, nsmul_eq_mul]
      _ = ∑ u : V, (∑ v : V,
            ((P.toGraph.finsetWalkLength (patMoveCount pat) u v).card : ℝ)) *
              ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
                P.lazyMoveProb ^ (patMoveCount pat)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ u : V, ((P.d : ℝ) ^ (patMoveCount pat)) *
              ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
                P.lazyMoveProb ^ (patMoveCount pat)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          congr 1
          have := P.sum_card_finsetWalkLength_eq_pow (patMoveCount pat) u
          calc (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount pat) u v).card : ℝ))
              = ((∑ v : V, (P.toGraph.finsetWalkLength (patMoveCount pat) u v).card : ℕ) : ℝ) := by
                push_cast; rfl
            _ = ((P.d ^ (patMoveCount pat) : ℕ) : ℝ) := by rw [this]
            _ = (P.d : ℝ) ^ (patMoveCount pat) := by push_cast; rfl
      _ = (Fintype.card V : ℝ) * (P.d : ℝ) ^ (patMoveCount pat) *
            ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
              P.lazyMoveProb ^ (patMoveCount pat)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl (fun pat _ => hinner pat)]
  -- Step 2: pull out the pat-independent constant and apply the pattern power-sum.
  have hconst : ∀ pat : Fin t → Bool,
      (Fintype.card V : ℝ) * (P.d : ℝ) ^ (patMoveCount pat) *
        ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          P.lazyMoveProb ^ (patMoveCount pat))
        = (1 / (P.d : ℝ)) ^ t * (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pat) := by
    intro pat
    rw [mul_pow]
    field_simp
  rw [Finset.sum_congr rfl (fun pat _ => hconst pat), ← Finset.mul_sum,
    sum_pow_patMoveCount t (P.lazyMoveProb * (P.d : ℝ))]
  -- Step 3: 1 + lazyMoveProb·d = d, so (1/d)^t · d^t = 1.
  have hmd : 1 + P.lazyMoveProb * (P.d : ℝ) = (P.d : ℝ) := by
    unfold lazyMoveProb
    field_simp
    ring
  rw [hmd, ← mul_pow]
  rw [one_div, inv_mul_cancel₀ (ne_of_gt hdR), one_pow]

/-! ## Stay-step vanishing of the hit indicators

A self-looped hit at position `i` (with `1 ≤ i`) requires a `G`-edge
`Adj (getVertSL (i-1)) (getVertSL i)`. If the pattern *stays* at step `i-1`
(`pat ⟨i-1⟩ = true`), the move-prefix-count does not advance from `i-1` to `i`, so
`getVertSL (i-1) = getVertSL i`, and the loopless graph has no self-edge; hence the
indicator is `0`. The split bijections use this to discard the stay patterns. -/

/-- **The move-prefix-count is unchanged across a stay step.**  If `pat ⟨i-1⟩ = true`
(stay) and `1 ≤ i ≤ t`, then `movePrefixCount pat i = movePrefixCount pat (i-1)`: the
only position that distinguishes the two filters is `i-1`, which is a stay. -/
theorem movePrefixCount_stay_eq {t : ℕ} (pat : Fin t → Bool) {i : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t) (hstay : pat ⟨i - 1, by omega⟩ = true) :
    movePrefixCount pat i = movePrefixCount pat (i - 1) := by
  classical
  unfold movePrefixCount
  congr 1
  apply Finset.filter_congr
  intro s _
  -- the predicates `(s < i ∧ pat s = false)` and `(s < i-1 ∧ pat s = false)` agree:
  -- the only difference is `s = i-1`, where `pat s = true ≠ false`.
  by_cases hs : (s : ℕ) = i - 1
  · -- `s = i-1`: pat s = true, so `pat s = false` is false on both sides.
    have hpt : pat s = true := by
      have : s = (⟨i - 1, by omega⟩ : Fin t) := by
        apply Fin.ext; simpa using hs
      rw [this]; exact hstay
    simp only [hpt, Bool.true_eq_false, and_false]
  · -- `s ≠ i-1`: `s < i ↔ s < i-1`.
    have hsi : ((s : ℕ) < i) ↔ ((s : ℕ) < i - 1) := by omega
    exact and_congr_left fun _ => hsi

omit [Fintype S] [DecidableEq S] in
/-- **`getVertSL` is unchanged across a stay step.**  If the pattern stays at step
`i-1`, the reconstructed trajectory does not advance: `getVertSL i = getVertSL (i-1)`. -/
theorem getVertSL_stay_eq (P : PoweringData V S) (t : ℕ) (w : SelfLoopWalkIndex P t)
    {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (hstay : w.pat ⟨i - 1, by omega⟩ = true) :
    P.getVertSL t w i = P.getVertSL t w (i - 1) := by
  unfold getVertSL
  rw [movePrefixCount_stay_eq w.pat hi hit hstay]

/-- **A stay step kills the `N`-hit indicator.**  Under a stay at step `i-1`,
`hitByEdgeSL` fails (it requires `Adj (getVertSL (i-1)) (getVertSL i)`, but the two
vertices coincide and the loopless graph is irreflexive), so `lazyNi w i = 0`. -/
theorem lazyNi_stay_zero [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w : SelfLoopWalkIndex P t)
    {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (hstay : w.pat ⟨i - 1, by omega⟩ = true) :
    P.lazyNi t sigmaTilde w i = 0 := by
  unfold lazyNi
  rw [ite_eq_right]
  rintro ⟨hadj, _⟩
  rw [getVertSL_stay_eq P t w hi hit hstay] at hadj
  exact P.toGraph.irrefl hadj

/-- **A stay step kills the `Z`-hit indicator.**  Same as `lazyNi_stay_zero` for the
bare-`Z` indicator. -/
theorem lazyZi_stay_zero [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w : SelfLoopWalkIndex P t)
    {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (hstay : w.pat ⟨i - 1, by omega⟩ = true) :
    P.lazyZi t sigmaTilde w i = 0 := by
  unfold lazyZi
  rw [ite_eq_right]
  rintro ⟨hadj, _⟩
  rw [getVertSL_stay_eq P t w hi hit hstay] at hadj
  exact P.toGraph.irrefl hadj

/-! ## The `{0,1}`-indicator square split

`lazyZi ∈ {0,1}`, so `lazyZi² = lazyZi`; hence
`(∑_{i∈I} g i)² = ∑_i g i + ∑_i ∑_{j∈I.erase i} g i · g j` for any `g i ∈ {0,1}`. -/

/-- **Square-of-sum split for `{0,1}`-valued families.**  For `g : ℕ → ℝ` with each
`g i ∈ {0,1}` on `s` (so `g i ^ 2 = g i`),
`(∑_{i∈s} g i)^2 = (∑_{i∈s} g i) + ∑_{i∈s} ∑_{j∈s.erase i} g i · g j`. -/
theorem sq_sum_indicator_split {s : Finset ℕ} (g : ℕ → ℝ)
    (hg : ∀ i ∈ s, g i ^ 2 = g i) :
    (∑ i ∈ s, g i) ^ 2 =
      (∑ i ∈ s, g i) + ∑ i ∈ s, ∑ j ∈ s.erase i, g i * g j := by
  classical
  rw [sq, Finset.sum_mul_sum]
  -- ∑_i ∑_j g i · g j = ∑_i (g i · g i + ∑_{j∈erase i} g i · g j).
  have hsplit : ∀ i ∈ s, ∑ j ∈ s, g i * g j =
      g i * g i + ∑ j ∈ s.erase i, g i * g j := by
    intro i hi
    rw [← Finset.sum_erase_add s _ hi]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← sq, hg i hi]

/-- **`lazyZi` is idempotent under squaring** (it is a `{0,1}` indicator). -/
theorem lazyZi_sq_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.lazyZi t sigmaTilde w i ^ 2 = P.lazyZi t sigmaTilde w i := by
  unfold lazyZi
  split <;> norm_num

/-- **`lazyZi` on a split-reconstructed walk reads the `ZiKernel` of the move-edge `(m,m')`.**
On the reconstructed walk `⟨patJoin pre suf, u, v, q.append (e.append r)⟩` with
`q.length = patMoveCount pre` and `e ∈ WL 1 m m'`, the self-looped trajectory at `i-1` is
`m` (`getVertSL_split_mid`) and at `i` is `m'` (`getVertSL_split_cur`), so the bare-`Z`
indicator `lazyZi` reduces to `(ZiKernel m m' : ℝ)`. -/
theorem lazyZi_split_eq_kernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
    {u m m' v : V} (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
    (r : P.toGraph.Walk m' v) (hq : q.length = patMoveCount pre) (he : e.length = 1) :
    P.lazyZi t sigmaTilde
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (P.ZiKernel t sigmaTilde m m' : ℝ) := by
  have hmid := P.getVertSL_split_mid hi hle pre suf q e r hq
  have hcur := P.getVertSL_split_cur hi hle pre suf q e r hq he
  unfold lazyZi ZhitByEdgeSL ZiKernel
  simp only [hmid, hcur]
  split <;> simp

/-- **`lazyNi` on a split-reconstructed walk factors into edge × prefix-seat × suffix-seat.**
On `⟨patJoin pre suf, u, v, q.append (e.append r)⟩` the self-looped trajectory reads `m`
at `i-1` and `m'` at `i`, so the six conjuncts of `hitByEdgeSL` split as the product of
the bare `ZiKernel m m'` (the `Adj ∧ rel-reject` pair, edge-only), the prefix seat-match
indicator `[m ∈ ball u ∧ opinionAt u m = σ m]` (reader `u = w.u`), and the suffix
seat-match indicator `[m' ∈ ball v ∧ opinionAt v m' = σ m']` (reader `v = w.v`), with
`σ = popularOpinion`. This is the `Nᵢ` analogue of `lazyZi_split_eq_kernel`: here the
prefix and suffix couple the walk endpoints, so the collapse uses
`prefix_pattern_sum_eq_selfLoopReadCountSeated` (the seated reading count) rather than the
bare `d^k` of the `Z` side. -/
theorem lazyNi_split_eq_seatedKernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
    {u m m' v : V} (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
    (r : P.toGraph.Walk m' v) (hq : q.length = patMoveCount pre) (he : e.length = 1) :
    P.lazyNi t sigmaTilde
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (P.ZiKernel t sigmaTilde m m' : ℝ)
        * (if m ∈ P.ballFinset t u ∧
              P.opinionAt t sigmaTilde u m = P.popularOpinion t sigmaTilde m then (1:ℝ) else 0)
        * (if m' ∈ P.ballFinset t v ∧
              P.opinionAt t sigmaTilde v m' = P.popularOpinion t sigmaTilde m' then (1:ℝ) else 0)
      := by
  have hmid := P.getVertSL_split_mid hi hle pre suf q e r hq
  have hcur := P.getVertSL_split_cur hi hle pre suf q e r hq he
  unfold lazyNi hitByEdgeSL ZiKernel
  simp only [hmid, hcur]
  -- the 6-conjunct `if` is the product of the three `{0,1}` factors.
  by_cases hedge : P.toGraph.Adj m m' ∧
      (P.popularOpinion t sigmaTilde m, P.popularOpinion t sigmaTilde m') ∉ P.rel m m'
  · by_cases hpu : (m ∈ P.ballFinset t u ∧
        P.opinionAt t sigmaTilde u m = P.popularOpinion t sigmaTilde m)
    · by_cases hpv : (m' ∈ P.ballFinset t v ∧
          P.opinionAt t sigmaTilde v m' = P.popularOpinion t sigmaTilde m')
      · rw [ite_eq_left ⟨hedge.1, hedge.2, hpu.2, hpv.2, hpu.1, hpv.1⟩, ite_eq_left hedge, ite_eq_left hpu,
          ite_eq_left hpv]; norm_num
      · rw [ite_eq_right (fun h => hpv ⟨h.2.2.2.2.2, h.2.2.2.1⟩), ite_eq_left hedge, ite_eq_right hpv,
          mul_zero]
    · rw [ite_eq_right (fun h => hpu ⟨h.2.2.2.2.1, h.2.2.1⟩), ite_eq_left hedge, ite_eq_right hpu,
        mul_zero, zero_mul]
  · rw [ite_eq_right (fun h => hedge ⟨h.1, h.2.1⟩), ite_eq_right hedge, Nat.cast_zero, zero_mul, zero_mul]

/-! ## The per-position counting bijections

These are the Eq (9)–(10) / Eq (11) counting identities used by
`PCP.Dinur.SelfLoop.Marginal`: the binomial-mixture-weighted self-looped per-position
indicator, summed over the whole self-looped sample space, equals `lazyMoveProb` (for a
pair of positions, `lazyMoveProb²`) times the corresponding edge-indexed lazy moment.
Each is reduced (via `sum_selfLoopWalkSpace`, the stay-step vanishing and
`binomPMF_add_convolve`) to the loopless walk split `sum_walk_eq_sum_split` over the move
segments, with the prefix/suffix collapse by `sum_selfLoopReadCount_eq_pow`. -/

/-- **Per-position bare-`Z` first-moment identity** (Dinur Eq (9)–(10), diagonal case).
`∑_w lazyWalkWeight·lazyZi w i = lazyMoveProb · lazy_expectZi i`.

The bare-`Z` indicator `lazyZi` is `[Adj ∧ rel-reject]` (ball-free), matching the
ball-free numerator of `lazy_expectZi`. With the weight
`lazyWalkWeight w = (1/|V|)(1/d)^t · lazyMoveProb^(patMoveCount w.pat)`, a self-looped
`t`-walk hitting at `i` (necessarily moving at step `i`, since `lazyZi_stay_zero` kills
stay patterns) splits as (prefix self-looped `(i-1)`-walk) × (one move at `i`) × (suffix
self-looped `(t-i)`-walk). The weight factors multiplicatively, with no convolution:
`k = kp + 1 + ks` gives `lazyMoveProb^kp · lazyMoveProb · lazyMoveProb^ks`. The free start
sum `∑_u` collapses the prefix loopless walk count to `d^{i-1}`
(`sum_card_finsetWalkLength_eq_pow_col`, column) and the free end sum `∑_v` collapses the
suffix to `d^{t-i}` (`sum_card_finsetWalkLength_eq_pow`, row); the `(1/|V|)(1/d)^t`
prefactor is reconciled against `|walkSpace t| = |V|·d^t` (`walkSpace_card_eq_pow`),
matching the numerator `∑ d^{i-1}·#WL1·ZiKernel·d^{t-i}` of `lazy_expectZi`. This is the
self-looped analogue of `sum_walk_eq_sum_split`. -/
theorem selfLoop_avg_Zi_eq [Nonempty S] [Nonempty V] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyZi t sigmaTilde w i)
      = P.lazyMoveProb * P.lazy_expectZi t sigmaTilde i := by
  classical
  -- (1) gate: stay patterns at `i-1` kill `lazyZi` (`lazyZi_stay_zero`).
  have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * P.lazyZi t sigmaTilde w i)
      = ∑ w ∈ P.selfLoopWalkSpace t,
          if w.pat ⟨i - 1, by omega⟩ = false then
            P.lazyWalkWeight t w * P.lazyZi t sigmaTilde w i else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : w.pat ⟨i - 1, by omega⟩ = false
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
        cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
      rw [P.lazyZi_stay_zero t sigmaTilde w hi hle hstay, mul_zero]
  rw [hgate, P.selfLoop_sum_split_at_i t i hi hle
    (fun w => P.lazyWalkWeight t w * P.lazyZi t sigmaTilde w i)]
  -- (2) rewrite each summand: the weight is `(1/|V|)(1/d)^t·p^(kpre+1+ksuf)` and `lazyZi`
  -- reads `ZiKernel m m'`.  Both are independent of `q,r,u,v` and (via count) of `e`.
  have hsummand : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
      (u m m' v : V) (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
      (r : P.toGraph.Walk m' v),
      e ∈ P.toGraph.finsetWalkLength 1 m m' →
      q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m →
      P.lazyWalkWeight t ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ *
        P.lazyZi t sigmaTilde ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          (P.ZiKernel t sigmaTilde m m' : ℝ) := by
    intro pre suf u m m' v q e r he hq
    have heq : e.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he
    have hql : q.length = patMoveCount pre := SimpleGraph.mem_finsetWalkLength_iff.mp hq
    have hZ := lazyZi_split_eq_kernel P t sigmaTilde hi hle pre suf q e r hql heq
    have hW : P.lazyWalkWeight t
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩
        = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
            (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
              P.lazyMoveProb ^ (patMoveCount suf)) := by
      unfold lazyWalkWeight
      simp only
      rw [patMoveCount_join hi hle pre suf, pow_add, pow_add, pow_one]
    rw [hZ, hW]
  -- (3) apply hsummand and collapse the inner walk sums to `d`-powers.
  have hcollapse : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool),
      (∑ u : V, ∑ m : V,
        ∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m,
          ∑ m' : V, ∑ v : V,
            ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
              ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
                P.lazyWalkWeight t
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                  P.lazyZi t sigmaTilde
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) *
          (∑ m : V, ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernel t sigmaTilde m m' : ℝ)) := by
    intro pre suf
    set C : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
      (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
        P.lazyMoveProb ^ (patMoveCount suf)) with hC
    -- rewrite each innermost summand via `hsummand`, then collapse from the inside out.
    have hstep : ∀ (u m : V) (_q : P.toGraph.Walk u m)
        (_hq : _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m),
        (∑ m' : V, ∑ v : V,
          ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyZi t sigmaTilde
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
        = ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernel t sigmaTilde m m' : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) * C := by
      intro u m _q hq
      refine Finset.sum_congr rfl fun m' _ => ?_
      -- ∑ v ∑ e ∑ r (C·K) = #WL1 · K · (∑ v #WL_ksuf) · C ; ∑ v #WL_ksuf m' v = d^ksuf.
      have hinner : ∀ v : V,
          (∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyZi t sigmaTilde
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
          = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ) *
              (C * (P.ZiKernel t sigmaTilde m m' : ℝ)) := by
        intro v
        rw [Finset.sum_congr rfl (fun _e he =>
          Finset.sum_congr rfl (fun _r _ =>
            hsummand pre suf u m m' v _q _e _r he hq))]
        rw [Finset.sum_congr rfl (fun _e _ => by
          rw [Finset.sum_const, nsmul_eq_mul])]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl (fun v _ => hinner v)]
      rw [Finset.sum_congr rfl (fun v _ => by
        rw [show ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ) *
              (C * (P.ZiKernel t sigmaTilde m m' : ℝ))
            = ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ) *
              (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
                (C * (P.ZiKernel t sigmaTilde m m' : ℝ))) by ring])]
      rw [← Finset.sum_mul]
      have hrow : (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ))
          = (P.d : ℝ) ^ (patMoveCount suf) := by
        have := P.sum_card_finsetWalkLength_eq_pow (patMoveCount suf) m'
        calc (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ))
            = (((∑ v : V, (P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℕ)) : ℝ) := by
              push_cast; rfl
          _ = ((P.d ^ (patMoveCount suf) : ℕ) : ℝ) := by rw [this]
          _ = (P.d : ℝ) ^ (patMoveCount suf) := by push_cast; rfl
      rw [hrow]; ring
    -- now collapse the prefix: ∑ u ∑ m ∑ q (the q-sum counts WLkpre(u,m)).
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ =>
      Finset.sum_congr rfl (fun _q hq => hstep u m _q hq)))]
    -- summand is now independent of q: ∑ q (const) = #WLkpre(u,m)·const.
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ => by
      rw [Finset.sum_const, nsmul_eq_mul]))]
    -- Swap `∑ u` and `∑ m` and collapse the column sum `∑_u #WL_kpre(u,m) = d^kpre`.
    rw [Finset.sum_comm]
    have hcol : ∀ m : V,
        (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ) *
          ∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) * C)
        = (P.d : ℝ) ^ (patMoveCount pre) *
            (∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernel t sigmaTilde m m' : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) * C) := by
      intro m
      rw [← Finset.sum_mul]
      have hc : (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ))
          = (P.d : ℝ) ^ (patMoveCount pre) := by
        have := P.sum_card_finsetWalkLength_eq_pow_col (patMoveCount pre) m
        calc (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ))
            = (((∑ u : V, (P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℕ)) : ℝ) := by
              push_cast; rfl
          _ = ((P.d ^ (patMoveCount pre) : ℕ) : ℝ) := by rw [this]
          _ = (P.d : ℝ) ^ (patMoveCount pre) := by push_cast; rfl
      rw [hc]
    rw [Finset.sum_congr rfl (fun m _ => hcol m)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    ring
  -- (4) apply hcollapse, then collapse the ∑pre ∑suf pattern sums to d-powers.
  rw [Finset.sum_congr rfl (fun pre _ => Finset.sum_congr rfl (fun suf _ =>
    hcollapse pre suf))]
  set E : ℝ := ∑ m : V, ∑ m' : V,
    ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernel t sigmaTilde m m' : ℝ) with hE
  -- rearrange each summand into `[(1/|V|)(1/d)^t·p·E] · (p·d)^kpre · (p·d)^ksuf`.
  have hrearr : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool),
      (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
        (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
          P.lazyMoveProb ^ (patMoveCount suf)) *
        ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) * E
      = ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb * E) *
          ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)) := by
    intro pre suf
    rw [mul_pow, mul_pow]; ring
  rw [Finset.sum_congr rfl (fun pre _ => Finset.sum_congr rfl (fun suf _ => hrearr pre suf))]
  -- pull the constant out and split the double pattern sum into a product.
  set Kc : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb * E
    with hKc
  have hdouble : (∑ pre : Fin (i - 1) → Bool, ∑ suf : Fin (t - i) → Bool,
        Kc * ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
          (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)))
      = Kc * ((∑ pre : Fin (i - 1) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre)) *
          (∑ suf : Fin (t - i) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [Finset.mul_sum]
  rw [hdouble]
  -- `∑pre (p·d)^kpre = (1+p·d)^(i-1) = d^(i-1)`, `∑suf … = d^(t-i)`.
  have hdR0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hmd : 1 + P.lazyMoveProb * (P.d : ℝ) = (P.d : ℝ) := by
    unfold lazyMoveProb; field_simp; ring
  have hpre : (∑ pre : Fin (i - 1) → Bool,
      (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre)) = (P.d : ℝ) ^ (i - 1) := by
    rw [sum_pow_patMoveCount (i - 1) (P.lazyMoveProb * (P.d : ℝ)), hmd]
  have hsuf : (∑ suf : Fin (t - i) → Bool,
      (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)) = (P.d : ℝ) ^ (t - i) := by
    rw [sum_pow_patMoveCount (t - i) (P.lazyMoveProb * (P.d : ℝ)), hmd]
  rw [hpre, hsuf]
  -- final normalizer reconciliation against `lazy_expectZi` over `|walkSpace t| = |V|·d^t`.
  unfold lazy_expectZi
  rw [P.walkSpace_card_eq_pow t]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this
  -- the `lazy_expectZi` numerator equals `d^(i-1)·d^(t-i)·E`.
  have hnum : (∑ m : V, ∑ m' : V,
      (P.d : ℝ) ^ (i - 1) * ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
        (P.ZiKernel t sigmaTilde m m' : ℝ) * (P.d : ℝ) ^ (t - i))
      = (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * E := by
    rw [hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    ring
  rw [hnum]
  rw [show ((Fintype.card V * P.d ^ t : ℕ) : ℝ) = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t by
    push_cast; ring]
  rw [hKc]
  have hVne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hVpos
  have hdne : (P.d : ℝ) ≠ 0 := ne_of_gt hdR0
  rw [show (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i)
        = (P.d : ℝ) ^ t * (P.d : ℝ)⁻¹ by
    rw [← pow_add]
    rw [show i - 1 + (t - i) = t - 1 by omega]
    rw [show (P.d : ℝ) ^ t = (P.d : ℝ) ^ (t - 1) * (P.d : ℝ) by
      rw [← pow_succ]; congr 1; omega]
    field_simp]
  rw [div_pow, one_pow]
  field_simp

omit [Fintype S] [DecidableEq S] in
/-- **On a `0`-regular base graph there are no length-`1` walks.**  `WL 1 m m'` is empty
when `d = 0`: a length-`1` walk is a `G`-edge `Adj m m'`, but a `0`-regular graph has no
neighbours. -/
theorem finsetWalkLength_one_eq_empty_of_d_zero (P : PoweringData V S) (hd0 : P.d = 0)
    (m m' : V) : P.toGraph.finsetWalkLength 1 m m' = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [SimpleGraph.mem_finsetWalkLength_iff] at he
  -- a length-1 walk gives `Adj m m'`; but `degree m = d = 0`, so `m` has no neighbour.
  have hadj : P.toGraph.Adj m m' := by
    cases e with
    | nil => simp at he
    | cons h e' =>
      cases e' with
      | nil => exact h
      | cons _ _ => simp at he
  have hdeg : P.toGraph.degree m = 0 := by rw [P.regular m, hd0]
  have hmem : m' ∈ P.toGraph.neighborFinset m := by
    rw [SimpleGraph.mem_neighborFinset]; exact hadj
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hdeg
  exact hdeg m' hmem

/-- **The `Nᵢ` first-moment identity in the degenerate case `d = 0`** (both sides are `0`).
When `d = 0` the base graph has no edges, so every move-at-`i` walk is impossible (left side
`= 0`) and the `lazy_expectNi` numerator carries the vanishing `#WL1` factor (right side
`= 0`). -/
theorem selfLoop_avg_Ni_eq_of_d_zero [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t)
    (hd0 : P.d = 0) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i)
      = P.lazyMoveProb * P.lazy_expectNi t sigmaTilde i := by
  classical
  -- RHS: the `lazy_expectNi` numerator carries the `#WL1 m m' = 0` factor, so RHS = 0.
  have hRHS : P.lazy_expectNi t sigmaTilde i = 0 := by
    unfold lazy_expectNi
    rw [show (∑ m : V, ∑ m' : V,
        ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
          P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m *
          P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m') = 0 from ?_,
      zero_div]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun m' _ => ?_
    rw [P.finsetWalkLength_one_eq_empty_of_d_zero hd0 m m', Finset.card_empty]
    push_cast; ring
  -- LHS: gate to move-at-`i`, split, and the forced move-edge `e ∈ WL1 m m' = ∅` kills it.
  have hLHS : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i) = 0 := by
    have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
          P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i)
        = ∑ w ∈ P.selfLoopWalkSpace t,
            if w.pat ⟨i - 1, by omega⟩ = false then
              P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hc : w.pat ⟨i - 1, by omega⟩ = false
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc]
        have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
          cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
        rw [P.lazyNi_stay_zero t sigmaTilde w hi hle hstay, mul_zero]
    rw [hgate, P.selfLoop_sum_split_at_i t i hi hle
      (fun w => P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i)]
    refine Finset.sum_eq_zero fun pre _ => Finset.sum_eq_zero fun suf _ =>
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun v _ => ?_
    rw [P.finsetWalkLength_one_eq_empty_of_d_zero hd0 m m']
    rw [Finset.sum_empty]
  rw [hLHS, hRHS, mul_zero]

/-- **The opinion-match argmax alignment (prefix).** The opinion-match conjunct of the
split bijection reads at `popularOpinion m` (Dinur's Eq-(4) plurality, the argmax of
`popularCount`, the length-`ballRadius t` reading count), whereas
`selfLoopPrefixVertexMatchSeated` in `lazy_expectNi` reads at `selfLoopPopular p (i-1) m`
(the argmax of the lazy-walk reading probability `selfLoopReadProb p (i-1) m`). Given the two
equalities `hpopAnchor` (the loopless opinion is the lazy plurality at length `ballRadius t`)
and `hstab` (that plurality equals the one at length `k`), the seated reading counts at the
two opinions agree. -/
theorem selfLoopReadCountSeated_popularOpinion_eq_selfLoopPopular [Nonempty S]
    (P : PoweringData V S) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (k : ℕ) (m : V)
    (hpopAnchor : P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hstab : P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb k m) :
    P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb k m
        (P.popularOpinion t sigmaTilde m)
      = P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb k m
        (P.selfLoopPopular t sigmaTilde P.lazyMoveProb k m) := by
  -- Rewrite along the plurality alignments `hpopAnchor` and `hstab`.
  rw [hpopAnchor, hstab]

/-- **Per-position `Nᵢ` first-moment identity** (Dinur Eq (9)–(10)).
`∑_w lazyWalkWeight·lazyNi w i = lazyMoveProb · lazy_expectNi i`, assuming the plurality
alignments `hpopAnchor`, `hpopP`, `hpopS`. These hypotheses assert, for every vertex, that
`popularOpinion` equals the lazy plurality `selfLoopPopular` at length `ballRadius t`, and
that this plurality equals the ones at lengths `i-1` and `t-i`.

A self-looped `t`-walk hitting at `i` (`hitByEdgeSL`) splits, via the marked-self-loop
decomposition, as (prefix self-looped `(i-1)`-walk reading `m` at the popular value) ×
(the move at step `i` traversing an `F`-edge `(m,m')`) × (suffix self-looped `(t-i)`-walk
reading `m'` at the popular value). Stay patterns at `i-1` contribute `0`
(`lazyNi_stay_zero`); the weight factors multiplicatively; the loopless move walk factors
by `sum_walk_eq_sum_split`; the prefix/suffix self-looped sub-walk sums collapse to the
seated reading counts (`prefix_pattern_sum_eq_selfLoopReadCountSeated` and its suffix
analogue); and the opinion-match conjuncts are aligned with the argmax `selfLoopPopular`
by the hypotheses, giving the numerator of `lazy_expectNi` over `|walkSpace t|`.

Both sides carry the ball restriction. `hitByEdgeSL` keeps its two `ballFinset`
conjuncts, which the rejection bound `selfLoop_walkRejects_of_Ncount_pos` needs:
`opinionAt` defaults to `Classical.arbitrary S` when a vertex is outside the ball, so an
opinion-match conjunct does not by itself imply membership in the ball. This follows Dinur
Def 6.1, where the opinion `~σ(u)_m` is defined only for `m ∈ ball(u)`. On the right,
`lazy_expectNi` uses the ball-restricted marginals
`selfLoopPrefixVertexMatchSeated`/`selfLoopSuffixVertexMatchSeated`, whose
`selfLoopReadCountSeated` filters by the same condition `m ∈ ballFinset t u`
(`readCountSeated`). -/
theorem selfLoop_avg_Ni_eq_of [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t)
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ m : V, P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ m' : V, P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i)
      = P.lazyMoveProb * P.lazy_expectNi t sigmaTilde i := by
  classical
  rcases Nat.eq_zero_or_pos P.d with hd0 | hd
  · -- d = 0: the 0-regular graph has no edges, so every WL1 m m' is empty. Both the
    -- LHS (every move-at-`i` walk needs an edge at step `i`) and the `lazy_expectNi`
    -- numerator (the `#WL1` factor) vanish.
    exact P.selfLoop_avg_Ni_eq_of_d_zero t sigmaTilde i hi hle hd0
  -- (1) gate: stay patterns at `i-1` kill `lazyNi` (`lazyNi_stay_zero`).
  have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i)
      = ∑ w ∈ P.selfLoopWalkSpace t,
          if w.pat ⟨i - 1, by omega⟩ = false then
            P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : w.pat ⟨i - 1, by omega⟩ = false
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
        cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
      rw [P.lazyNi_stay_zero t sigmaTilde w hi hle hstay, mul_zero]
  rw [hgate, P.selfLoop_sum_split_at_i t i hi hle
    (fun w => P.lazyWalkWeight t w * P.lazyNi t sigmaTilde w i)]
  set σ := P.popularOpinion t sigmaTilde with hσ
  -- (2) rewrite each summand: weight `(1/|V|)(1/d)^t·p^(kpre+1+ksuf)` times
  -- `ZiKernel m m' · prefix-seat(u) · suffix-seat(v)` (`lazyNi_split_eq_seatedKernel`).
  have hsummand : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
      (u m m' v : V) (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
      (r : P.toGraph.Walk m' v),
      e ∈ P.toGraph.finsetWalkLength 1 m m' →
      q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m →
      P.lazyWalkWeight t ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ *
        P.lazyNi t sigmaTilde ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.ZiKernel t sigmaTilde m m' : ℝ)
            * (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)
            * (if m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m' then (1:ℝ) else 0)) := by
    intro pre suf u m m' v q e r he hq
    have heq : e.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he
    have hql : q.length = patMoveCount pre := SimpleGraph.mem_finsetWalkLength_iff.mp hq
    have hN := lazyNi_split_eq_seatedKernel P t sigmaTilde hi hle pre suf q e r hql heq
    have hW : P.lazyWalkWeight t
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩
        = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
            (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
              P.lazyMoveProb ^ (patMoveCount suf)) := by
      unfold lazyWalkWeight
      simp only
      rw [patMoveCount_join hi hle pre suf, pow_add, pow_add, pow_one]
    rw [hN, hW]; ring
  -- (3) collapse the inner walk sums.  Reorder to expose, for each (pre,suf,m,m'),
  -- the prefix seat-count (∑u ∑q) and suffix seat-count (∑v ∑r).
  set C0 : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb with hC0
  -- abbreviations for the seat-count factors.
  set Pref : (Fin (i - 1) → Bool) → V → ℝ := fun pre m =>
    ∑ u : V, (((P.toGraph.finsetWalkLength (patMoveCount pre) u m).filter
      (fun _ => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m)).card : ℝ) with hPref
  set Suf : (Fin (t - i) → Bool) → V → ℝ := fun suf m' =>
    ∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
      (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ) with hSuf
  have hcollapse : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool),
      (∑ u : V, ∑ m : V,
        ∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m,
          ∑ m' : V, ∑ v : V,
            ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
              ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
                P.lazyWalkWeight t
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                  P.lazyNi t sigmaTilde
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
      = C0 * (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb ^ (patMoveCount suf)) *
          (∑ m : V, ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernel t sigmaTilde m m' : ℝ) * Pref pre m * Suf suf m') := by
    intro pre suf
    set K : ℝ := C0 * (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb ^ (patMoveCount suf))
      with hK
    -- innermost: ∑_e ∑_r [const]·ZiKernel·seatu·seatv where const = K (q,r,u,v,e indep).
    have hstep : ∀ (u m : V) (_q : P.toGraph.Walk u m)
        (_hq : _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m),
        (∑ m' : V, ∑ v : V,
          ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyNi t sigmaTilde
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
        = ∑ m' : V,
            (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0) *
              (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
                (P.ZiKernel t sigmaTilde m m' : ℝ) * Suf suf m') * K := by
      intro u m _q hq
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hinner : ∀ v : V,
          (∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyNi t sigmaTilde
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
          = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ) *
              (K * (P.ZiKernel t sigmaTilde m m' : ℝ) *
                (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)) := by
        intro v
        rw [Finset.sum_congr rfl (fun _e he =>
          Finset.sum_congr rfl (fun _r _ =>
            hsummand pre suf u m m' v _q _e _r he hq))]
        -- inner ∑_r is constant: collapses to #WL(ksuf,m',v)·(summand).
        rw [Finset.sum_congr rfl (fun _e _ => by rw [Finset.sum_const, nsmul_eq_mul])]
        -- ∑_e is constant: collapses to #WL1 m m'·(...).
        rw [Finset.sum_const, nsmul_eq_mul]
        -- rewrite the suffix filter-card via filter_const_card_eq and rearrange.
        rw [filter_const_card_eq (P.toGraph.finsetWalkLength (patMoveCount suf) m' v)
          (m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')]
        rw [hK]; ring
      rw [Finset.sum_congr rfl (fun v _ => hinner v)]
      -- ∑_v #WL1 · filtercard · (...) = #WL1 · (∑_v filtercard) · (...) = #WL1 · Suf · (...).
      rw [hSuf]
      simp only
      rw [show (∑ v : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ) *
              (K * (P.ZiKernel t sigmaTilde m m' : ℝ) *
                (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)))
          = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (K * (P.ZiKernel t sigmaTilde m m' : ℝ) *
                (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)) *
              (∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ)) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring]
      ring
    -- now collapse the prefix: ∑_u ∑_m ∑_q (the q-sum gives #WL(kpre,u,m)·[seatu]).
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ =>
      Finset.sum_congr rfl (fun _q hq => hstep u m _q hq)))]
    -- the summand is now q-independent: ∑_q (const) = #WL(kpre,u,m)·const.
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ => by
      rw [Finset.sum_const, nsmul_eq_mul]))]
    -- swap ∑_u and ∑_m; for fixed m, pull [seat-u] out of the ∑_m', collect Pref.
    rw [Finset.sum_comm]
    rw [hPref, hSuf]
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    -- first: ∑_u #WL·(∑_m' [seatu]·Y(m')·K) = (∑_u filtercard)·(∑_m' Y(m'))·K.
    have hPrefStep : (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ) *
            (∑ m' : V,
              (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0) *
                (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
                  (P.ZiKernel t sigmaTilde m m' : ℝ) *
                  ∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                    (fun _ => m' ∈ P.ballFinset t v ∧
                      P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ)) * K))
        = (∑ u : V, (((P.toGraph.finsetWalkLength (patMoveCount pre) u m).filter
            (fun _ => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m)).card : ℝ)) *
          ((∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
            (∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
              (fun _ => m' ∈ P.ballFinset t v ∧
                P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ))) * K) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [filter_const_card_eq (P.toGraph.finsetWalkLength (patMoveCount pre) u m)
        (m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m), Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => by ring
    rw [hPrefStep, mul_left_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => by ring
  -- (4) Rewrite all summands via `hcollapse`.
  rw [Finset.sum_congr rfl (fun pre _ => Finset.sum_congr rfl (fun suf _ =>
    hcollapse pre suf))]
  -- (5) Factor the pattern sums onto `Pref`/`Suf` (5a), collapse them to seated reading counts
  -- (5b), align `σ = popularOpinion` with `selfLoopPopular` (5c), and reconcile the prefactor
  -- `C0 = (1/|V|)(1/d)^t·p` against `|walkSpace t| = |V|·d^t` (5d).
  -- (5a) the generic 4-way interchange: factor the pattern sums onto Pref / Suf.
  rw [PoweringData.sum_pattern_edge_interchange C0 (P.lazyMoveProb)
    (fun m m' => ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernel t sigmaTilde m m' : ℝ)) Pref Suf]
  -- (5b) collapse the prefix/suffix pattern sums to seated reading counts (at σ = popular).
  have hPrefC : ∀ m : V,
      (∑ pre : Fin (i - 1) → Bool, P.lazyMoveProb ^ (patMoveCount pre) * Pref pre m)
        = P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (i - 1) m (σ m) := by
    intro m; rw [hPref]; simp only
    rw [← P.prefix_pattern_sum_eq_selfLoopReadCountSeated t sigmaTilde hd (i - 1) m (σ m)]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [Nat.cast_sum]
  have hSufC : ∀ m' : V,
      (∑ suf : Fin (t - i) → Bool, P.lazyMoveProb ^ (patMoveCount suf) * Suf suf m')
        = P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (t - i) m' (σ m') := by
    intro m'; rw [hSuf]; simp only
    rw [← P.suffix_pattern_sum_eq_selfLoopReadCountSeated t sigmaTilde hd (t - i) m' (σ m')]
    refine Finset.sum_congr rfl fun suf _ => ?_
    rw [Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => by
    rw [hPrefC m, hSufC m']))]
  -- (5c) pin σ = popularOpinion to selfLoopPopular, matching lazy_expectNi's marginals.
  rw [Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => by
    rw [hσ,
      P.selfLoopReadCountSeated_popularOpinion_eq_selfLoopPopular t sigmaTilde (i - 1) m
        (hpopAnchor m) (hpopP m),
      P.selfLoopReadCountSeated_popularOpinion_eq_selfLoopPopular t sigmaTilde (t - i) m'
        (hpopAnchor m') (hpopS m')]))]
  -- (5d) normalizer reconciliation: C0 = (1/|V|)(1/d)^t·p, |walkSpace t| = |V|·d^t.
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVcard
  · -- V empty: both sides are empty sums = 0.
    have hVe : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    unfold lazy_expectNi
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_div, mul_zero]
  unfold lazy_expectNi
  rw [P.walkSpace_card_eq_pow t, hC0]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVcard
  have hdR0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hVne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hVpos
  have hdne : (P.d : ℝ) ≠ 0 := ne_of_gt hdR0
  rw [show ((Fintype.card V * P.d ^ t : ℕ) : ℝ) = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t by
    push_cast; ring]
  -- unfold the RHS marginals to selfLoopReadCountSeated (definitional), matching the LHS.
  unfold selfLoopPrefixVertexMatchSeated selfLoopSuffixVertexMatchSeated
  -- clear the N-denominator: (c·E)·N = p·E with c·N = p (E the common edge-sum).
  rw [mul_div_assoc', eq_div_iff (by positivity)]
  rw [show (1 / (Fintype.card V : ℝ) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb *
        (∑ m : V, ∑ m' : V,
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) * (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (i - 1) m
              (P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (t - i) m'
              (P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m'))) *
        ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)
      = (1 / (Fintype.card V : ℝ) * (1 / (P.d : ℝ)) ^ t *
          ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)) * (P.lazyMoveProb *
        (∑ m : V, ∑ m' : V,
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) * (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (i - 1) m
              (P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (t - i) m'
              (P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m'))) by ring]
  rw [show (1 / (Fintype.card V : ℝ) * (1 / (P.d : ℝ)) ^ t *
        ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)) = 1 by
    rw [div_pow, one_pow]; field_simp]
  rw [one_mul]

/-! ## The `σ`-generic first-moment identity

`selfLoop_avg_Ni_eq_of` above assumes three decoder-alignment hypotheses
(`hpopAnchor`/`hpopP`/`hpopS`), which reconcile the decoder `popularOpinion` (fixed in
`lazyNi`/`ZiKernel`) with the three different `selfLoopPopular` argmaxes in the seated
marginals of `lazy_expectNi`. With a single explicit `σ` in the `On`-parameterized moments
(`lazyNiOn`, `ZiKernelOn`, `lazy_expectNiOn`) every occurrence reads the same symbol, so the
identity holds without these hypotheses. The two helper lemmas below are the `On` versions of
`lazyNi_stay_zero` and `lazyNi_split_eq_seatedKernel`, followed by the `d = 0` degenerate case
and the `σ`-generic identity `selfLoop_avg_NiOn_eq_of`. -/

omit [Fintype S] in
/-- **A stay step kills the `σ`-generic `N`-hit indicator.** The `On` version of
`lazyNi_stay_zero`, at the explicit decoder `σ`. -/
theorem lazyNiOn_stay_zero [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t)
    {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (hstay : w.pat ⟨i - 1, by omega⟩ = true) :
    P.lazyNiOn t sigmaTilde σ w i = 0 := by
  unfold lazyNiOn
  rw [ite_eq_right]
  rintro ⟨hadj, _⟩
  rw [getVertSL_stay_eq P t w hi hit hstay] at hadj
  exact P.toGraph.irrefl hadj

omit [Fintype S] in
/-- **`lazyNiOn` on a split-reconstructed walk factors into edge × prefix-seat ×
suffix-seat, at the explicit decoder `σ`.** The `On` version of
`lazyNi_split_eq_seatedKernel`, with the same proof and `popularOpinion` replaced by `σ`. -/
theorem lazyNiOn_split_eq_seatedKernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
    {u m m' v : V} (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
    (r : P.toGraph.Walk m' v) (hq : q.length = patMoveCount pre) (he : e.length = 1) :
    P.lazyNiOn t sigmaTilde σ
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (P.ZiKernelOn σ m m' : ℝ)
        * (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)
        * (if m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m' then (1:ℝ) else 0)
      := by
  have hmid := P.getVertSL_split_mid hi hle pre suf q e r hq
  have hcur := P.getVertSL_split_cur hi hle pre suf q e r hq he
  unfold lazyNiOn hitByEdgeSLOn ZiKernelOn
  simp only [hmid, hcur]
  by_cases hedge : P.toGraph.Adj m m' ∧ (σ m, σ m') ∉ P.rel m m'
  · by_cases hpu : (m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m)
    · by_cases hpv : (m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')
      · rw [ite_eq_left ⟨hedge.1, hedge.2, hpu.2, hpv.2, hpu.1, hpv.1⟩, ite_eq_left hedge, ite_eq_left hpu,
          ite_eq_left hpv]; norm_num
      · rw [ite_eq_right (fun h => hpv ⟨h.2.2.2.2.2, h.2.2.2.1⟩), ite_eq_left hedge, ite_eq_right hpv,
          mul_zero]
    · rw [ite_eq_right (fun h => hpu ⟨h.2.2.2.2.1, h.2.2.1⟩), ite_eq_left hedge, ite_eq_right hpu,
        mul_zero, zero_mul]
  · rw [ite_eq_right (fun h => hedge ⟨h.1, h.2.1⟩), ite_eq_right hedge, Nat.cast_zero, zero_mul, zero_mul]

omit [Fintype S] in
/-- **The `σ`-generic `Nᵢ` first-moment identity in the degenerate case `d = 0`.** The `On`
version of `selfLoop_avg_Ni_eq_of_d_zero`. -/
theorem selfLoop_avg_NiOn_eq_of_d_zero [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t) (hd0 : P.d = 0) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i)
      = P.lazyMoveProb * P.lazy_expectNiOn t sigmaTilde σ i := by
  classical
  have hRHS : P.lazy_expectNiOn t sigmaTilde σ i = 0 := by
    unfold lazy_expectNiOn
    rw [show (∑ m : V, ∑ m' : V,
        ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernelOn σ m m' : ℝ) *
          P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m *
          P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m') = 0 from ?_,
      zero_div]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun m' _ => ?_
    rw [P.finsetWalkLength_one_eq_empty_of_d_zero hd0 m m', Finset.card_empty]
    push_cast; ring
  have hLHS : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i) = 0 := by
    have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
          P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i)
        = ∑ w ∈ P.selfLoopWalkSpace t,
            if w.pat ⟨i - 1, by omega⟩ = false then
              P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hc : w.pat ⟨i - 1, by omega⟩ = false
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc]
        have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
          cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
        rw [P.lazyNiOn_stay_zero t sigmaTilde σ w hi hle hstay, mul_zero]
    rw [hgate, P.selfLoop_sum_split_at_i t i hi hle
      (fun w => P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i)]
    refine Finset.sum_eq_zero fun pre _ => Finset.sum_eq_zero fun suf _ =>
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun v _ => ?_
    rw [P.finsetWalkLength_one_eq_empty_of_d_zero hd0 m m']
    rw [Finset.sum_empty]
  rw [hLHS, hRHS, mul_zero]

omit [Fintype S] in
/-- **Per-position `Nᵢ` first-moment identity, `σ`-generic.**
`∑_w lazyWalkWeight·lazyNiOn σ w i = lazyMoveProb · lazy_expectNiOn σ i` for every
assignment `σ` and `1 ≤ i ≤ t`. This is the statement of `selfLoop_avg_Ni_eq_of` with the
decoder `popularOpinion` replaced throughout by `σ`; since both sides read the same `σ`, no
plurality-alignment hypotheses are needed. The proof is that of `selfLoop_avg_Ni_eq_of`
without its alignment step: the stay gate, the split bijection, `sum_walk_eq_sum_split`, the
prefix/suffix pattern-sum collapses, and the normalizer algebra. -/
theorem selfLoop_avg_NiOn_eq_of [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i)
      = P.lazyMoveProb * P.lazy_expectNiOn t sigmaTilde σ i := by
  classical
  rcases Nat.eq_zero_or_pos P.d with hd0 | hd
  · exact P.selfLoop_avg_NiOn_eq_of_d_zero t sigmaTilde σ i hi hle hd0
  -- (1) gate: stay patterns at `i-1` kill `lazyNiOn` (`lazyNiOn_stay_zero`).
  have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i)
      = ∑ w ∈ P.selfLoopWalkSpace t,
          if w.pat ⟨i - 1, by omega⟩ = false then
            P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : w.pat ⟨i - 1, by omega⟩ = false
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
        cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
      rw [P.lazyNiOn_stay_zero t sigmaTilde σ w hi hle hstay, mul_zero]
  rw [hgate, P.selfLoop_sum_split_at_i t i hi hle
    (fun w => P.lazyWalkWeight t w * P.lazyNiOn t sigmaTilde σ w i)]
  -- (2) rewrite each summand: weight `(1/|V|)(1/d)^t·p^(kpre+1+ksuf)` times
  -- `ZiKernelOn σ m m' · prefix-seat(u) · suffix-seat(v)` (`lazyNiOn_split_eq_seatedKernel`).
  have hsummand : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
      (u m m' v : V) (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
      (r : P.toGraph.Walk m' v),
      e ∈ P.toGraph.finsetWalkLength 1 m m' →
      q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m →
      P.lazyWalkWeight t ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ *
        P.lazyNiOn t sigmaTilde σ ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.ZiKernelOn σ m m' : ℝ)
            * (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)
            * (if m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m' then (1:ℝ) else 0)) := by
    intro pre suf u m m' v q e r he hq
    have heq : e.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he
    have hql : q.length = patMoveCount pre := SimpleGraph.mem_finsetWalkLength_iff.mp hq
    have hN := lazyNiOn_split_eq_seatedKernel P t sigmaTilde σ hi hle pre suf q e r hql heq
    have hW : P.lazyWalkWeight t
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩
        = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
            (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
              P.lazyMoveProb ^ (patMoveCount suf)) := by
      unfold lazyWalkWeight
      simp only
      rw [patMoveCount_join hi hle pre suf, pow_add, pow_add, pow_one]
    rw [hN, hW]; ring
  -- (3) collapse the inner walk sums.  Reorder to expose, for each (pre,suf,m,m'),
  -- the prefix seat-count (∑u ∑q) and suffix seat-count (∑v ∑r).
  set C0 : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb with hC0
  set Pref : (Fin (i - 1) → Bool) → V → ℝ := fun pre m =>
    ∑ u : V, (((P.toGraph.finsetWalkLength (patMoveCount pre) u m).filter
      (fun _ => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m)).card : ℝ) with hPref
  set Suf : (Fin (t - i) → Bool) → V → ℝ := fun suf m' =>
    ∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
      (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ) with hSuf
  have hcollapse : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool),
      (∑ u : V, ∑ m : V,
        ∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m,
          ∑ m' : V, ∑ v : V,
            ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
              ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
                P.lazyWalkWeight t
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                  P.lazyNiOn t sigmaTilde σ
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
      = C0 * (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb ^ (patMoveCount suf)) *
          (∑ m : V, ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernelOn σ m m' : ℝ) * Pref pre m * Suf suf m') := by
    intro pre suf
    set K : ℝ := C0 * (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb ^ (patMoveCount suf))
      with hK
    have hstep : ∀ (u m : V) (_q : P.toGraph.Walk u m)
        (_hq : _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m),
        (∑ m' : V, ∑ v : V,
          ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyNiOn t sigmaTilde σ
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
        = ∑ m' : V,
            (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0) *
              (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
                (P.ZiKernelOn σ m m' : ℝ) * Suf suf m') * K := by
      intro u m _q hq
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hinner : ∀ v : V,
          (∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyNiOn t sigmaTilde σ
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
          = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ) *
              (K * (P.ZiKernelOn σ m m' : ℝ) *
                (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)) := by
        intro v
        rw [Finset.sum_congr rfl (fun _e he =>
          Finset.sum_congr rfl (fun _r _ =>
            hsummand pre suf u m m' v _q _e _r he hq))]
        rw [Finset.sum_congr rfl (fun _e _ => by rw [Finset.sum_const, nsmul_eq_mul])]
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [filter_const_card_eq (P.toGraph.finsetWalkLength (patMoveCount suf) m' v)
          (m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')]
        rw [hK]; ring
      rw [Finset.sum_congr rfl (fun v _ => hinner v)]
      rw [hSuf]
      simp only
      rw [show (∑ v : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ) *
              (K * (P.ZiKernelOn σ m m' : ℝ) *
                (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)))
          = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (K * (P.ZiKernelOn σ m m' : ℝ) *
                (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0)) *
              (∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                (fun _ => m' ∈ P.ballFinset t v ∧ P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ)) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring]
      ring
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ =>
      Finset.sum_congr rfl (fun _q hq => hstep u m _q hq)))]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ => by
      rw [Finset.sum_const, nsmul_eq_mul]))]
    rw [Finset.sum_comm]
    rw [hPref, hSuf]
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hPrefStep : (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ) *
            (∑ m' : V,
              (if m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m then (1:ℝ) else 0) *
                (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
                  (P.ZiKernelOn σ m m' : ℝ) *
                  ∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
                    (fun _ => m' ∈ P.ballFinset t v ∧
                      P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ)) * K))
        = (∑ u : V, (((P.toGraph.finsetWalkLength (patMoveCount pre) u m).filter
            (fun _ => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m)).card : ℝ)) *
          ((∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernelOn σ m m' : ℝ) *
            (∑ v : V, (((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).filter
              (fun _ => m' ∈ P.ballFinset t v ∧
                P.opinionAt t sigmaTilde v m' = σ m')).card : ℝ))) * K) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [filter_const_card_eq (P.toGraph.finsetWalkLength (patMoveCount pre) u m)
        (m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = σ m), Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => by ring
    rw [hPrefStep, mul_left_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => by ring
  -- (4) Rewrite all summands via `hcollapse`.
  rw [Finset.sum_congr rfl (fun pre _ => Finset.sum_congr rfl (fun suf _ =>
    hcollapse pre suf))]
  -- (5) Factor the pattern sums onto `Pref`/`Suf` and collapse them to the seated reading
  -- counts at `σ`, which are the marginals of `lazy_expectNiOn`; no argmax alignment is needed.
  -- (5a) the generic 4-way interchange: factor the pattern sums onto Pref / Suf.
  rw [PoweringData.sum_pattern_edge_interchange C0 (P.lazyMoveProb)
    (fun m m' => ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernelOn σ m m' : ℝ)) Pref Suf]
  -- (5b) collapse the prefix/suffix pattern sums to seated reading counts (at σ).
  have hPrefC : ∀ m : V,
      (∑ pre : Fin (i - 1) → Bool, P.lazyMoveProb ^ (patMoveCount pre) * Pref pre m)
        = P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (i - 1) m (σ m) := by
    intro m; rw [hPref]; simp only
    rw [← P.prefix_pattern_sum_eq_selfLoopReadCountSeated t sigmaTilde hd (i - 1) m (σ m)]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [Nat.cast_sum]
  have hSufC : ∀ m' : V,
      (∑ suf : Fin (t - i) → Bool, P.lazyMoveProb ^ (patMoveCount suf) * Suf suf m')
        = P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (t - i) m' (σ m') := by
    intro m'; rw [hSuf]; simp only
    rw [← P.suffix_pattern_sum_eq_selfLoopReadCountSeated t sigmaTilde hd (t - i) m' (σ m')]
    refine Finset.sum_congr rfl fun suf _ => ?_
    rw [Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => by
    rw [hPrefC m, hSufC m']))]
  -- (5c) normalizer reconciliation: C0 = (1/|V|)(1/d)^t·p, |walkSpace t| = |V|·d^t.
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVcard
  · -- V empty: both sides are empty sums = 0.
    have hVe : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    unfold lazy_expectNiOn
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_div, mul_zero]
  unfold lazy_expectNiOn
  rw [P.walkSpace_card_eq_pow t, hC0]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVcard
  have hdR0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hVne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hVpos
  have hdne : (P.d : ℝ) ≠ 0 := ne_of_gt hdR0
  rw [show ((Fintype.card V * P.d ^ t : ℕ) : ℝ) = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t by
    push_cast; ring]
  -- unfold the RHS marginals to selfLoopReadCountSeated (definitional), matching the LHS.
  unfold selfLoopPrefixVertexMatchSeatedOn selfLoopSuffixVertexMatchSeatedOn
  -- clear the N-denominator: (c·E)·N = p·E with c·N = p (E the common edge-sum).
  rw [mul_div_assoc', eq_div_iff (by positivity)]
  rw [show (1 / (Fintype.card V : ℝ) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb *
        (∑ m : V, ∑ m' : V,
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) * (P.ZiKernelOn σ m m' : ℝ) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (i - 1) m (σ m) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (t - i) m' (σ m'))) *
        ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)
      = (1 / (Fintype.card V : ℝ) * (1 / (P.d : ℝ)) ^ t *
          ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)) * (P.lazyMoveProb *
        (∑ m : V, ∑ m' : V,
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) * (P.ZiKernelOn σ m m' : ℝ) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (i - 1) m (σ m) *
            P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (t - i) m' (σ m'))) by ring]
  rw [show (1 / (Fintype.card V : ℝ) * (1 / (P.d : ℝ)) ^ t *
        ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)) = 1 by
    rw [div_pow, one_pow]; field_simp]
  rw [one_mul]

/-- **`lazyZi` at the first move-step of a two-position split reads `ZiKernel a b`.**
On the reconstructed walk `q.append (e1.append (g.append (e2.append r)))`, the self-looped
trajectory reads `a` at `i-1` (`getVertSL_join3_at_i_pred`) and `b` at `i`
(`getVertSL_join3_at_i`), so `lazyZi · i = ZiKernel a b`. -/
theorem lazyZi_join3_eq_kernel_i [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjt : j ≤ t) (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1) :
    P.lazyZi t sigmaTilde
        ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ i
      = (P.ZiKernel t sigmaTilde a b : ℝ) := by
  have hpred := P.getVertSL_join3_at_i_pred hi hij hjt pre gap suf q e1 g e2 r hq
  have hcur := P.getVertSL_join3_at_i hi hij hjt pre gap suf q e1 g e2 r hq he1
  unfold lazyZi ZhitByEdgeSL ZiKernel
  simp only [hpred, hcur]
  split <;> simp

/-- **`lazyZi` at the second move-step of a two-position split reads `ZiKernel c e`.** -/
theorem lazyZi_join3_eq_kernel_j [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjt : j ≤ t) (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1)
    (hg : g.length = patMoveCount gap) (he2 : e2.length = 1) :
    P.lazyZi t sigmaTilde
        ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ j
      = (P.ZiKernel t sigmaTilde c e : ℝ) := by
  have hpred := P.getVertSL_join3_at_j_pred hi hij hjt pre gap suf q e1 g e2 r hq he1 hg
  have hcur := P.getVertSL_join3_at_j hi hij hjt pre gap suf q e1 g e2 r hq he1 hg he2
  unfold lazyZi ZhitByEdgeSL ZiKernel
  simp only [hpred, hcur]
  split <;> simp

/-- **The gap walk-count sum at fixed move-count `kg`.** The two-`F`-edge gap
walk-count·`ZiKernel` sum factors through `leftWeight`/`fWeight` and equals the
`d^{kg}`-rescaled bilinear form of the `kg`-th iterate of the `d`-regular walk operator
between the arriving (`genVec leftWeight`) and leaving (`genVec fWeight`) `F`-dart marks:

  `∑_a∑_b∑_c∑_e #WL1(a,b)·#WL(kg)(b,c)·#WL1(c,e)·ZiKernel a b·ZiKernel c e
     = d^{kg} · ⟪genVec leftWeight, M^{kg} (genVec fWeight)⟫`. -/
theorem gapWalkSum_eq_pow_inner [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (kg : ℕ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ e : V,
        ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
          ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
          (P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))
      = (P.d : ℝ) ^ kg *
          ⟪genVec (P.leftWeight t sigmaTilde),
            ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
              (genVec (P.fWeight t sigmaTilde))⟫ := by
  classical
  -- (1) fold the a-sum into leftWeight b and the e-sum into fWeight c.
  have hfold : (∑ a : V, ∑ b : V, ∑ c : V, ∑ e : V,
        ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
          ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
          (P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))
      = ∑ b : V, ∑ c : V,
          (P.leftWeight t sigmaTilde b) *
            ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            (P.fWeight t sigmaTilde c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- swap to bring c outside, then fold e into fWeight and a into leftWeight.
    rw [show (∑ a : V, ∑ c : V, ∑ e : V,
          ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
            (P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))
        = ∑ c : V, ∑ a : V, ∑ e : V,
          ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
            (P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ)
        from Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    -- ∑a ∑e [#WL1 a b · #WL(kg) b c · #WL1 c e · Z_ab · Z_ce]
    --   = (∑a #WL1 a b · Z_ab) · #WL(kg) b c · (∑e #WL1 c e · Z_ce).
    symm
    rw [leftWeight, fWeight]
    rw [show (∑ m : V, ((P.toGraph.finsetWalkLength 1 m b).card : ℝ)
                * (P.ZiKernel t sigmaTilde m b : ℝ))
            * ((P.toGraph.finsetWalkLength kg b c).card : ℝ)
            * (∑ m : V, ((P.toGraph.finsetWalkLength 1 c m).card : ℝ)
                * (P.ZiKernel t sigmaTilde c m : ℝ))
          = ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            ((∑ m : V, ((P.toGraph.finsetWalkLength 1 m b).card : ℝ)
                * (P.ZiKernel t sigmaTilde m b : ℝ))
              * (∑ m : V, ((P.toGraph.finsetWalkLength 1 c m).card : ℝ)
                * (P.ZiKernel t sigmaTilde c m : ℝ))) by ring]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hfold]
  -- (2) recognise the readout: ∑b leftWeight b · (∑c #WL(kg) b c · fWeight c)
  --    = ∑b leftWeight b · (d^kg · ⟪𝟙_b, M^kg (genVec fWeight)⟫).
  have hread : ∀ b : V,
      (∑ c : V, (P.leftWeight t sigmaTilde b) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) * (P.fWeight t sigmaTilde c))
        = (P.leftWeight t sigmaTilde b) * ((P.d : ℝ) ^ kg *
            ⟪indicatorVec ({b} : Finset V),
              ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
                (genVec (P.fWeight t sigmaTilde))⟫) := by
    intro b
    have hdne : (P.d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec P hd kg, Finset.sum_singleton]
    -- pull leftWeight b out of the LHS sum.
    have hreshape : (∑ c : V, (P.leftWeight t sigmaTilde b) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) * (P.fWeight t sigmaTilde c))
        = (P.leftWeight t sigmaTilde b) *
          ∑ c : V, ((P.toGraph.finsetWalkLength kg b c).card : ℝ) * (P.fWeight t sigmaTilde c) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [hreshape]
    -- The factor `d^kg·(1/d)^kg` cancels.
    rw [show (P.leftWeight t sigmaTilde b) * ((P.d : ℝ) ^ kg *
          (((P.d : ℝ)⁻¹) ^ kg *
            ∑ m : V, ((P.toGraph.finsetWalkLength kg b m).card : ℝ) * P.fWeight t sigmaTilde m))
        = (P.leftWeight t sigmaTilde b) *
          ((((P.d : ℝ)⁻¹) ^ kg * (P.d : ℝ) ^ kg) *
            ∑ m : V, ((P.toGraph.finsetWalkLength kg b m).card : ℝ) * P.fWeight t sigmaTilde m)
          by ring]
    rw [← mul_pow, inv_mul_cancel₀ hdne, one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun b _ => hread b)]
  -- (3) assemble via sum_smul_inner_indicatorVec_singleton, pulling d^kg out.
  rw [show (∑ b : V, (P.leftWeight t sigmaTilde b) * ((P.d : ℝ) ^ kg *
        ⟪indicatorVec ({b} : Finset V),
          ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg) (genVec (P.fWeight t sigmaTilde))⟫))
      = (P.d : ℝ) ^ kg * ∑ b : V, (P.leftWeight t sigmaTilde b) *
          ⟪indicatorVec ({b} : Finset V),
            ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg) (genVec (P.fWeight t sigmaTilde))⟫ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring]
  rw [sum_smul_inner_indicatorVec_singleton]

/-- **Summand rewrite for the two-position split.**  On the reconstructed walk
`q.append (e1.append (g.append (e2.append r)))` with the segment lengths matching
`kpre, 1, kgap, 1, ksuf`, the weighted product `lazyWalkWeight · (lazyZi i · lazyZi j)`
equals the explicit weight `(1/|V|)(1/d)^t · p^kpre·p·p^kgap·p·p^ksuf` times
`ZiKernel a b · ZiKernel c e`. -/
theorem ziZj_join3_summand [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjt : j ≤ t) (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1)
    (hg : g.length = patMoveCount gap) (he2 : e2.length = 1) :
    P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
        q.append (e1.append (g.append (e2.append r)))⟩ *
      (P.lazyZi t sigmaTilde ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ i *
        P.lazyZi t sigmaTilde ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ j)
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ)) := by
  rw [P.lazyZi_join3_eq_kernel_i t sigmaTilde hi hij hjt pre gap suf q e1 g e2 r hq he1]
  rw [P.lazyZi_join3_eq_kernel_j t sigmaTilde hi hij hjt pre gap suf q e1 g e2 r hq he1 hg he2]
  have hW : P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
      q.append (e1.append (g.append (e2.append r)))⟩
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) := by
    unfold lazyWalkWeight
    simp only
    rw [patMoveCount_join3 hi hij hjt pre gap suf]
    simp only [pow_add, pow_one]
  rw [hW]

omit [Fintype S] [DecidableEq S] in
/-- **Per-`kg` gap coefficient reconciliation** (the `1 − p = 1/d` cancel).  The
binomial-mixture coefficient of the bijection side (`(1/|V|)(1/d)^t·p²·d^{i-1}·d^{t-j}·
C(n,kg)·p^{kg}·d^{kg}`) equals that of `p²·lazy_expectZiZj` (`p²·d^{(i-1)+(t-i-1)}/(|V|d^t)·
C(n,kg)·p^{kg}·(1−p)^{n-kg}`) for every `kg ≤ n := j−i−1`, because the binomial
`(1−p)^{n-kg}` factor equals `(1/d)^{n-kg}` (`1 − p = lazyStayProb = 1/d`), and the
`d`-power exponents `(i−1)+(t−j)+kg` and `(i−1)+(t−i−1)−(n−kg)` coincide. -/
theorem gap_coeff_reconcile (P : PoweringData V S) (hd : 0 < P.d) [Nonempty V]
    {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) (kg : ℕ)
    (hkg : kg ≤ j - i - 1) (Inn : ℝ) :
    (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb ^ 2 *
        (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - j) *
        (((j - i - 1).choose kg : ℝ) * P.lazyMoveProb ^ kg) *
        ((P.d : ℝ) ^ kg * Inn)
      = P.lazyMoveProb ^ 2 *
          ((P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
            (Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg * Inn) /
              ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)) := by
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hdne : (P.d : ℝ) ≠ 0 := hdR.ne'
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this
  have hVne : (Fintype.card V : ℝ) ≠ 0 := hVpos.ne'
  -- 1 - p = 1/d, so (1-p)^(n-kg) = (1/d)^(n-kg).
  have h1p : 1 - P.lazyMoveProb = 1 / (P.d : ℝ) := by unfold lazyMoveProb; ring
  unfold Binomial.binomPMF
  rw [h1p]
  set n := j - i - 1 with hn
  rw [show (1 / (P.d : ℝ)) ^ t = 1 / (P.d : ℝ) ^ t by rw [div_pow, one_pow]]
  rw [show (1 / (P.d : ℝ)) ^ (n - kg) = 1 / (P.d : ℝ) ^ (n - kg) by rw [div_pow, one_pow]]
  -- The `d`-power collapse: `d^(i-1)·d^(t-j)·d^kg·d^(n-kg) = d^((i-1)+(t-i-1))` (kg cancels).
  have key : (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - j) * (P.d : ℝ) ^ kg
      = (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) / (P.d : ℝ) ^ (n - kg) := by
    rw [eq_div_iff (by positivity), ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  -- Put the LHS d-powers into `key`'s form, then both sides share the `d^B/d^(n-kg)` block.
  rw [show (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ) ^ t) * P.lazyMoveProb ^ 2 *
          (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - j) *
          ((n.choose kg : ℝ) * P.lazyMoveProb ^ kg) * ((P.d : ℝ) ^ kg * Inn)
        = (P.lazyMoveProb ^ 2 * ((n.choose kg : ℝ) * P.lazyMoveProb ^ kg) * Inn)
            * ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - j) * (P.d : ℝ) ^ kg)
            * (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ) ^ t) by ring]
  rw [key]
  rw [show P.lazyMoveProb ^ 2 *
        ((P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
          ((n.choose kg : ℝ) * P.lazyMoveProb ^ kg * (1 / (P.d : ℝ) ^ (n - kg)) * Inn) /
            ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t))
      = (P.lazyMoveProb ^ 2 * ((n.choose kg : ℝ) * P.lazyMoveProb ^ kg) * Inn)
          * ((P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) / (P.d : ℝ) ^ (n - kg))
          * (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ) ^ t) by
    rw [div_eq_mul_one_div]; ring]

/-- **Per-`(pre,gap,suf)` collapse of the two-position split summand block.**  For fixed
patterns, the 11-fold sum over `u,a,q,b,e1,c,g,e,e2,v,r` of the weighted kernel product
collapses (innermost walk-counts → cardinalities, free `u`/`v` endpoints → `d`-powers) to

  `(1/|V|)(1/d)^t·p^kpre·p·p^kgap·p·p^ksuf · d^kpre · d^ksuf · gapWalkSum(kgap)`,

with `gapWalkSum(kgap) = ∑_a∑_b∑_c∑_e #WL1·#WL(kgap)·#WL1·ZiKernel·ZiKernel`. -/
theorem ziZj_join3_collapse [Nonempty S] (P : PoweringData V S) {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool) :
    (∑ u : V, ∑ a : V,
        ∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u a,
          ∑ b : V, ∑ _e1 ∈ P.toGraph.finsetWalkLength 1 a b,
            ∑ c : V, ∑ _g ∈ P.toGraph.finsetWalkLength (patMoveCount gap) b c,
              ∑ e : V, ∑ _e2 ∈ P.toGraph.finsetWalkLength 1 c e,
                ∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
                  P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
                      _q.append (_e1.append (_g.append (_e2.append _r)))⟩ *
                    (P.lazyZi t sigmaTilde ⟨patJoin3 hi hij hjt pre gap suf, u, v,
                        _q.append (_e1.append (_g.append (_e2.append _r)))⟩ i *
                      P.lazyZi t sigmaTilde ⟨patJoin3 hi hij hjt pre gap suf, u, v,
                        _q.append (_e1.append (_g.append (_e2.append _r)))⟩ j))
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) *
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ e : V,
            ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
              ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
              (P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ)) := by
  classical
  set W : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
    (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
      P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
      P.lazyMoveProb ^ (patMoveCount suf)) with hW
  -- (1) rewrite every innermost summand via the summand factorization.
  have hsumm : ∀ (u a : V) (q : P.toGraph.Walk u a)
      (_hq : q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u a)
      (b : V) (e1 : P.toGraph.Walk a b)
      (_he1 : e1 ∈ P.toGraph.finsetWalkLength 1 a b)
      (c : V) (g : P.toGraph.Walk b c)
      (_hg : g ∈ P.toGraph.finsetWalkLength (patMoveCount gap) b c)
      (e : V) (e2 : P.toGraph.Walk c e)
      (_he2 : e2 ∈ P.toGraph.finsetWalkLength 1 c e)
      (v : V) (r : P.toGraph.Walk e v)
      (_hr : r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v),
      P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ *
        (P.lazyZi t sigmaTilde ⟨patJoin3 hi hij hjt pre gap suf, u, v,
            q.append (e1.append (g.append (e2.append r)))⟩ i *
          P.lazyZi t sigmaTilde ⟨patJoin3 hi hij hjt pre gap suf, u, v,
            q.append (e1.append (g.append (e2.append r)))⟩ j)
      = W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ)) := by
    intro u a q hq b e1 he1 c g hg e e2 he2 v r hr
    have hql : q.length = patMoveCount pre := SimpleGraph.mem_finsetWalkLength_iff.mp hq
    have he1l : e1.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he1
    have hgl : g.length = patMoveCount gap := SimpleGraph.mem_finsetWalkLength_iff.mp hg
    have he2l : e2.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he2
    rw [P.ziZj_join3_summand t sigmaTilde hi hij hjt pre gap suf q e1 g e2 r
      hql he1l hgl he2l]
  -- (2) collapse from the inside out: each walk-sum is constant, counting its index set;
  -- the free `v`-sum collapses the suffix count to `d^ksuf`, the free `u`-sum the prefix to
  -- `d^kpre`.  Build the closed form via repeated `Finset.sum_const`.
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun e1 he1 => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun e2 he2 => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun r hr => hsumm u a q hq b e1 he1 c g hg e e2 he2 v r hr]
  -- For fixed `(u, a)`, collapse the block over `b, e1, c, g, e, e2, v, r` to `#WL(kpre) u a`
  -- times `d^ksuf` times the `(b, c, e)`-sum.
  have hblock : ∀ u a : V,
      (∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u a,
        ∑ b : V, ∑ _e1 ∈ P.toGraph.finsetWalkLength 1 a b,
          ∑ c : V, ∑ _g ∈ P.toGraph.finsetWalkLength (patMoveCount gap) b c,
            ∑ e : V, ∑ _e2 ∈ P.toGraph.finsetWalkLength 1 c e,
              ∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
                W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ)))
      = ((P.toGraph.finsetWalkLength (patMoveCount pre) u a).card : ℝ) *
          ((P.d : ℝ) ^ (patMoveCount suf) *
            (∑ b : V, ∑ c : V, ∑ e : V,
              ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
                ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
                ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
                (W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))))) := by
    intro u a
    -- q-sum: constant ⇒ #WL(kpre) u a copies.
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- The deepest sub-block (per fixed a,b,c,e): collapse e2, r, then the free v-sum to d^ksuf.
    have hinner : ∀ b c e : V,
        (∑ _e2 ∈ P.toGraph.finsetWalkLength 1 c e,
          ∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
            W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ)))
        = ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) *
            (W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))) := by
      intro b c e
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [show (∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
              W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ)))
          = (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) e v).card : ℝ)) *
              (W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]]
      rw [show (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) e v).card : ℝ))
            = (P.d : ℝ) ^ (patMoveCount suf) by
        rw [← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow]; push_cast; rfl]
      ring
    -- Collapse the `e1`- and `g`-sums to `#WL1 a b` and `#WL(kgap) b c` copies and substitute
    -- `hinner`.
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun e _ => hinner b c e]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  -- now assemble: ∑u ∑a hblock, then ∑u #WL(kpre) u a = d^kpre (col).
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => hblock u a]
  -- swap ∑u/∑a, collapse ∑u #WL(kpre) u a = d^kpre.
  rw [Finset.sum_comm]
  rw [show (∑ a : V, ∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u a).card : ℝ) *
        ((P.d : ℝ) ^ (patMoveCount suf) *
          (∑ b : V, ∑ c : V, ∑ e : V,
            ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
              ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
              (W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))))))
      = ∑ a : V, (P.d : ℝ) ^ (patMoveCount pre) *
          ((P.d : ℝ) ^ (patMoveCount suf) *
            (∑ b : V, ∑ c : V, ∑ e : V,
              ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
                ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
                ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
                (W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))))) from ?_]
  · -- both sides = W·d^kpre·d^ksuf·(quadruple sum); pull W out of each inner triple sum.
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hWpull : (∑ b : V, ∑ c : V, ∑ e : V,
          ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
            ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
            (W * ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))))
        = W * (∑ b : V, ∑ c : V, ∑ e : V,
            ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
              ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
              ((P.ZiKernel t sigmaTilde a b : ℝ) * (P.ZiKernel t sigmaTilde c e : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [hWpull]
    ring_nf
  · -- ∑u #WL(kpre) u a = d^kpre (column sum).
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul]
    rw [show (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u a).card : ℝ))
          = (P.d : ℝ) ^ (patMoveCount pre) by
      rw [← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow_col]; push_cast; rfl]

/-- **Per-pair off-diagonal identity, the `i < j` orientation.**
`∑_w lazyWalkWeight·lazyZi w i·lazyZi w j = lazyMoveProb² · lazy_expectZiZj i j`.
The proof: gate both moves (`lazyZi_stay_zero`), split (`selfLoop_sum_split_at_two`),
collapse the five-segment block (`ziZj_join3_collapse`), read the gap walk count as an
operator power (`gapWalkSum_eq_pow_inner`), sum the prefix/suffix pattern weights to
`d^{i-1}`/`d^{t-j}` and the gap pattern weights to the binomial mixture
(`sum_patMoveCount_group`), and reconcile per `kg` against `lazy_expectZiZj`
(`gap_coeff_reconcile`, the `1−p = 1/d` cancellation). -/
theorem selfLoop_avg_ZiZj_eq_lt [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j))
      = P.lazyMoveProb ^ 2 * P.lazy_expectZiZj t sigmaTilde i j := by
  classical
  -- (1) Gate: a nonzero `lazyZi w i · lazyZi w j` forces moves at both `i-1` and `j-1`.
  have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j))
      = ∑ w ∈ P.selfLoopWalkSpace t,
          if w.pat ⟨i - 1, by omega⟩ = false ∧ w.pat ⟨j - 1, by omega⟩ = false then
            P.lazyWalkWeight t w * (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j)
          else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : w.pat ⟨i - 1, by omega⟩ = false ∧ w.pat ⟨j - 1, by omega⟩ = false
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      rw [not_and_or] at hc
      rcases hc with hc | hc
      · have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
          cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
        rw [P.lazyZi_stay_zero t sigmaTilde w hi (le_of_lt (lt_of_lt_of_le hij hjt)) hstay,
          zero_mul, mul_zero]
      · have hstay : w.pat ⟨j - 1, by omega⟩ = true := by
          cases hb : w.pat ⟨j - 1, by omega⟩ <;> simp_all
        rw [P.lazyZi_stay_zero t sigmaTilde w (by omega) hjt hstay, mul_zero, mul_zero]
  rw [hgate, P.selfLoop_sum_split_at_two t i j hi hij hjt
    (fun w => P.lazyWalkWeight t w * (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j))]
  -- (2) collapse each (pre,gap,suf) block via ziZj_join3_collapse.
  rw [Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun gap _ =>
    Finset.sum_congr rfl fun suf _ => P.ziZj_join3_collapse hi hij hjt sigmaTilde pre gap suf]
  -- (3) read the gap walk-count as `d^kgap·Inn(kgap)` (gapWalkSum_eq_pow_inner).
  set Inn : ℕ → ℝ := fun kg =>
    ⟪genVec (P.leftWeight t sigmaTilde),
      ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg) (genVec (P.fWeight t sigmaTilde))⟫ with hInn
  rw [Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun gap _ =>
    Finset.sum_congr rfl fun suf _ => by
      rw [P.gapWalkSum_eq_pow_inner hd t sigmaTilde (patMoveCount gap)]]
  -- (4) reorganize: factor each summand as `(p·d)^kpre · (p·d)^ksuf · F(kgap)`, where
  -- `F(kgap) = (1/|V|)(1/d)^t·p²·p^kgap·d^kgap·Inn(kgap)`.
  have hdR0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hmd : 1 + P.lazyMoveProb * (P.d : ℝ) = (P.d : ℝ) := by
    unfold lazyMoveProb; field_simp; ring
  set F : ℕ → ℝ := fun kg =>
    (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb ^ 2 *
      (P.lazyMoveProb ^ kg * (P.d : ℝ) ^ kg * Inn kg) with hF
  rw [Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun gap _ =>
    Finset.sum_congr rfl fun suf _ => show
      (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount gap) * Inn (patMoveCount gap))
        = (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)) by
      rw [hF, mul_pow, mul_pow]; ring]
  -- sum out `pre` and `suf` (their weights are independent of `gap`).
  rw [show (∑ pre : Fin (i - 1) → Bool, ∑ gap : Fin (j - i - 1) → Bool,
        ∑ suf : Fin (t - j) → Bool,
          (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)))
      = (∑ pre : Fin (i - 1) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre)) *
          ((∑ suf : Fin (t - j) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)) *
            (∑ gap : Fin (j - i - 1) → Bool, F (patMoveCount gap))) from ?_]
  · -- collapse pre/suf pattern sums to `d^{i-1}`/`d^{t-j}`, and gap to the binomial mixture.
    rw [sum_pow_patMoveCount (i - 1) (P.lazyMoveProb * (P.d : ℝ)), hmd]
    rw [sum_pow_patMoveCount (t - j) (P.lazyMoveProb * (P.d : ℝ)), hmd]
    -- gap sum: group by move-count via sum_patMoveCount_group (n = j-i-1).
    rw [Binomial.sum_patMoveCount_group (j - i - 1) F]
    rw [show j - i - 1 + 1 = j - i by omega]
    -- (A) the RHS gap factor: ∑_{m'} leftWeight·lazyGapInner = ∑_{kg∈range(j-i)} binomPMF·Inn(kg).
    have hgapinner : (∑ m' : V, (P.leftWeight t sigmaTilde m') * P.lazyGapInner t sigmaTilde i j m')
        = ∑ kg ∈ Finset.range (j - i),
            Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg * Inn kg := by
      unfold lazyGapInner
      -- `∑m' leftWeight·(∑kg binom·⟪𝟙_{m'},…⟫) = ∑kg binom·(∑m' leftWeight·⟪𝟙_{m'},…⟫)`
      -- `= ∑kg binom·Inn`.
      rw [show (∑ m' : V, (P.leftWeight t sigmaTilde m') *
            ∑ kg ∈ Finset.range (j - i),
              Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
                ⟪indicatorVec ({m'} : Finset V),
                  ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
                    (genVec (P.fWeight t sigmaTilde))⟫)
          = ∑ kg ∈ Finset.range (j - i), ∑ m' : V,
              Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
                ((P.leftWeight t sigmaTilde m') *
                  ⟪indicatorVec ({m'} : Finset V),
                    ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
                      (genVec (P.fWeight t sigmaTilde))⟫) by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun kg _ => ?_
        ring]
      refine Finset.sum_congr rfl fun kg _ => ?_
      rw [hInn, ← Finset.mul_sum, sum_smul_inner_indicatorVec_singleton]
    -- (B) unfold lazy_expectZiZj and the walkSpace normalizer.
    unfold lazy_expectZiZj
    rw [hgapinner, P.walkSpace_card_eq_pow t]
    rw [show ((Fintype.card V * P.d ^ t : ℕ) : ℝ) = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t by
      push_cast; ring]
    -- (C) distribute `d^{i-1}·d^{t-j}` into the gap sum, push the constants into `∑kg`, and
    -- match per `kg`.
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [show P.lazyMoveProb ^ 2 *
          ((P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
            (∑ kg ∈ Finset.range (j - i),
              Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg * Inn kg) /
            ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t))
        = ∑ kg ∈ Finset.range (j - i),
            P.lazyMoveProb ^ 2 *
              ((P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
                (Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg * Inn kg) /
                  ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)) by
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]]
    -- match per kg via gap_coeff_reconcile.
    refine Finset.sum_congr rfl fun kg hkg => ?_
    rw [Finset.mem_range] at hkg
    rw [hF]
    rw [show (P.d : ℝ) ^ (i - 1) * ((P.d : ℝ) ^ (t - j) *
          ((((j - i - 1).choose kg : ℝ)) *
            ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb ^ 2 *
              (P.lazyMoveProb ^ kg * (P.d : ℝ) ^ kg * Inn kg))))
        = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb ^ 2 *
            (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - j) *
            (((j - i - 1).choose kg : ℝ) * P.lazyMoveProb ^ kg) *
            ((P.d : ℝ) ^ kg * Inn kg) by ring]
    exact P.gap_coeff_reconcile hd hi hij hjt kg (by omega) (Inn kg)
  · -- the pre/suf/gap factoring (pure Finset algebra): each factor depends on one variable.
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [show (∑ gap : Fin (j - i - 1) → Bool, ∑ suf : Fin (t - j) → Bool,
          (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)))
        = (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            (∑ gap : Fin (j - i - 1) → Bool, ∑ suf : Fin (t - j) → Bool,
              (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun gap _ => ?_; rw [Finset.mul_sum]]
    congr 1
    -- ∑gap ∑suf S^ksuf·F kgap = (∑suf S^ksuf)·(∑gap F): swap and factor.
    rw [Finset.sum_comm, Finset.sum_mul_sum]

/-- **Per-pair off-diagonal second-moment identity** (Dinur Eq (11), Prop 6.5).
For distinct `i, j ∈ [1, t]` and `0 < P.d`,
`∑_w lazyWalkWeight·lazyZi w i·lazyZi w j = lazyMoveProb² · lazy_expectZiZj (min i j) (max i j)`.

The two-position analogue of `selfLoop_avg_Zi_eq`, on the ball-free `lazyZi`
(`[Adj ∧ rel-reject]`), matching the ball-free factorization of `lazy_expectZiZj`. For
`i < j`, the self-looped placement factors into prefix / gap / suffix segments; with the
weight `lazyMoveProb^(patMoveCount)` the mass factors multiplicatively across the three
segments' move counts `k = kp + 1 + kg + 1 + ks` (no convolution needed). The gap walk
reproduces `lazyGapInner i j m'` weighted by `leftWeight m'`, the free start sum collapses
the prefix to `d^{i-1}` and the free end sum the suffix to `d^{t-j}`, matching the form
`d^{(i-1)+(t-(i-1)-1-1)}·(∑_{m'} leftWeight·lazyGapInner)/|walkSpace t|` of
`lazy_expectZiZj`. Stay patterns at either marked position contribute zero
(`lazyZi_stay_zero`). The ordered case is `selfLoop_avg_ZiZj_eq_lt`; for `i > j` the proof
swaps the indices and uses the symmetry of the product. -/
theorem selfLoop_avg_ZiZj_eq [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i ≠ j)
    (hi : 1 ≤ i) (hit : i ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j))
      = P.lazyMoveProb ^ 2 *
          P.lazy_expectZiZj t sigmaTilde (min i j) (max i j) := by
  -- The left-side product `lazyZi w i * lazyZi w j` is symmetric in `i,j` (`mul_comm`), and
  -- `min/max` are symmetric, so the `i > j` case reduces to the `i < j` case by swapping.
  -- The `i < j` orientation is `selfLoop_avg_ZiZj_eq_lt`.
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    exact P.selfLoop_avg_ZiZj_eq_lt hd t sigmaTilde i j hi hlt hjt
  · -- `i > j`: swap, `min i j = j`, `max i j = i`; LHS product commutes.
    rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
    rw [Finset.sum_congr rfl fun w _ => by rw [mul_comm (P.lazyZi t sigmaTilde w i)]]
    exact P.selfLoop_avg_ZiZj_eq_lt hd t sigmaTilde j i hj hgt hit

/-- **The second moment of `Z` on the self-looped walk, via the per-position identities.**
`∑_w lazyWalkWeight·Z² = p·∑_{i∈I} lazy_expectZi i + p²·∑_{i∈I} ∑_{j∈I.erase i}
lazy_expectZiZj (min i j) (max i j)` with `p = lazyMoveProb`. Proved from the
`{0,1}`-square split (`sq_sum_indicator_split`), the diagonal identity `selfLoop_avg_Zi_eq`
(summed over the window) and the off-diagonal identity `selfLoop_avg_ZiZj_eq` (summed over
the punctured window); the right side has the Eq (11) diagonal/off-diagonal form of
`lazy_expectZcountSq_diag`. -/
theorem selfLoop_avg_Zsq_eq_of [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyZcountSL t sigmaTilde w ^ 2)
      = P.lazyMoveProb * (∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i)
        + P.lazyMoveProb ^ 2 *
          (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazy_expectZiZj t sigmaTilde (min i j) (max i j)) := by
  classical
  -- (1) expand Z² via the {0,1}-square split, pointwise in w.
  have hexp : ∀ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyZcountSL t sigmaTilde w ^ 2 =
        P.lazyWalkWeight t w * (∑ i ∈ middleWindow t, P.lazyZi t sigmaTilde w i) +
          P.lazyWalkWeight t w *
            (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
              P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j) := by
    intro w _
    unfold lazyZcountSL
    rw [sq_sum_indicator_split (P.lazyZi t sigmaTilde w)
      (fun i _ => P.lazyZi_sq_eq t sigmaTilde w i)]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  -- (2) the diagonal sum: distribute weight, swap, apply selfLoop_avg_Zi_eq.
  have hdiag : ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * (∑ i ∈ middleWindow t, P.lazyZi t sigmaTilde w i) =
        P.lazyMoveProb * ∑ i ∈ middleWindow t, P.lazy_expectZi t sigmaTilde i := by
    rw [Finset.sum_congr rfl (fun w _ => Finset.mul_sum _ _ _), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact P.selfLoop_avg_Zi_eq hd t sigmaTilde i (middleWindow_one_le hi)
      (mem_middleWindow.mp hi).1
  -- (3) the off-diagonal sum: distribute weight, swap twice, apply selfLoop_avg_ZiZj_eq.
  have hoff : ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w *
        (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j) =
        P.lazyMoveProb ^ 2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZj t sigmaTilde (min i j) (max i j) := by
    -- distribute the weight all the way inside the double sum, pointwise in w.
    have hdist : ∀ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w *
          (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j) =
          ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazyWalkWeight t w *
              (P.lazyZi t sigmaTilde w i * P.lazyZi t sigmaTilde w j) := by
      intro w _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hdist, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact P.selfLoop_avg_ZiZj_eq hd t sigmaTilde i j (Finset.ne_of_mem_erase hj).symm
      (middleWindow_one_le hi)
      (mem_middleWindow.mp hi).1
      (middleWindow_one_le (Finset.mem_of_mem_erase hj))
      (mem_middleWindow.mp (Finset.mem_of_mem_erase hj)).1
  rw [hdiag, hoff]

/-! ## The `σ`-generic `Z`-side counting identities

`σ`-generic versions of the diagonal (`selfLoop_avg_ZiOn_eq`) and off-diagonal
(`selfLoop_avg_ZiZjOn_eq`) `Z`-side identities and their helpers, with the decoder
`popularOpinion` replaced by an explicit `σ : Assignment V S`; the proofs are those of the
`popularOpinion` versions. They give the `σ`-generic second moment
`selfLoop_avg_ZsqOn_eq_of`, used by `selfLoop_avg_NsqOn_le` in
`PCP.Dinur.SelfLoop.Marginal`. -/

omit [Fintype S] in
/-- The `σ`-generic version of `lazyZi_stay_zero`. -/
theorem lazyZiOn_stay_zero [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (w : SelfLoopWalkIndex P t)
    {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (hstay : w.pat ⟨i - 1, by omega⟩ = true) :
    P.lazyZiOn t σ w i = 0 := by
  unfold lazyZiOn
  rw [ite_eq_right]
  rintro ⟨hadj, _⟩
  rw [getVertSL_stay_eq P t w hi hit hstay] at hadj
  exact P.toGraph.irrefl hadj

omit [Fintype S] in
/-- The `σ`-generic version of `lazyZi_sq_eq`. -/
theorem lazyZiOn_sq_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.lazyZiOn t σ w i ^ 2 = P.lazyZiOn t σ w i := by
  unfold lazyZiOn
  split <;> norm_num

omit [Fintype S] in
/-- The `σ`-generic version of `lazyZi_split_eq_kernel`. -/
theorem lazyZiOn_split_eq_kernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
    {u m m' v : V} (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
    (r : P.toGraph.Walk m' v) (hq : q.length = patMoveCount pre) (he : e.length = 1) :
    P.lazyZiOn t σ
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (P.ZiKernelOn σ m m' : ℝ) := by
  have hmid := P.getVertSL_split_mid hi hle pre suf q e r hq
  have hcur := P.getVertSL_split_cur hi hle pre suf q e r hq he
  unfold lazyZiOn ZhitByEdgeSLOn ZiKernelOn
  simp only [hmid, hcur]
  split <;> simp

omit [Fintype S] in
/-- The `σ`-generic version of `selfLoop_avg_Zi_eq`. -/
theorem selfLoop_avg_ZiOn_eq [Nonempty S] [Nonempty V] (P : PoweringData V S) (hd : 0 < P.d)
    (t : ℕ)
    (σ : Assignment V S) (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyZiOn t σ w i)
      = P.lazyMoveProb * P.lazy_expectZiOn t σ i := by
  classical
  -- (1) gate: stay patterns at `i-1` kill `lazyZiOn` (`lazyZiOn_stay_zero`).
  have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * P.lazyZiOn t σ w i)
      = ∑ w ∈ P.selfLoopWalkSpace t,
          if w.pat ⟨i - 1, by omega⟩ = false then
            P.lazyWalkWeight t w * P.lazyZiOn t σ w i else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : w.pat ⟨i - 1, by omega⟩ = false
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
        cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
      rw [P.lazyZiOn_stay_zero t σ w hi hle hstay, mul_zero]
  rw [hgate, P.selfLoop_sum_split_at_i t i hi hle
    (fun w => P.lazyWalkWeight t w * P.lazyZiOn t σ w i)]
  -- (2) rewrite each summand: the weight is `(1/|V|)(1/d)^t·p^(kpre+1+ksuf)` and `lazyZiOn`
  -- reads `ZiKernelOn σ m m'`.  Both are independent of `q,r,u,v` and (via count) of `e`.
  have hsummand : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
      (u m m' v : V) (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
      (r : P.toGraph.Walk m' v),
      e ∈ P.toGraph.finsetWalkLength 1 m m' →
      q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m →
      P.lazyWalkWeight t ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ *
        P.lazyZiOn t σ ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          (P.ZiKernelOn σ m m' : ℝ) := by
    intro pre suf u m m' v q e r he hq
    have heq : e.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he
    have hql : q.length = patMoveCount pre := SimpleGraph.mem_finsetWalkLength_iff.mp hq
    have hZ := lazyZiOn_split_eq_kernel P t σ hi hle pre suf q e r hql heq
    have hW : P.lazyWalkWeight t
        ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩
        = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
            (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
              P.lazyMoveProb ^ (patMoveCount suf)) := by
      unfold lazyWalkWeight
      simp only
      rw [patMoveCount_join hi hle pre suf, pow_add, pow_add, pow_one]
    rw [hZ, hW]
  -- (3) apply hsummand and collapse the inner walk sums to `d`-powers.
  have hcollapse : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool),
      (∑ u : V, ∑ m : V,
        ∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m,
          ∑ m' : V, ∑ v : V,
            ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
              ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
                P.lazyWalkWeight t
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                  P.lazyZiOn t σ
                    ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) *
          (∑ m : V, ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernelOn σ m m' : ℝ)) := by
    intro pre suf
    set C : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
      (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
        P.lazyMoveProb ^ (patMoveCount suf)) with hC
    -- rewrite each innermost summand via `hsummand`, then collapse from the inside out.
    have hstep : ∀ (u m : V) (_q : P.toGraph.Walk u m)
        (_hq : _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m),
        (∑ m' : V, ∑ v : V,
          ∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyZiOn t σ
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
        = ∑ m' : V,
            ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernelOn σ m m' : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) * C := by
      intro u m _q hq
      refine Finset.sum_congr rfl fun m' _ => ?_
      -- ∑ v ∑ e ∑ r (C·K) = #WL1 · K · (∑ v #WL_ksuf) · C ; ∑ v #WL_ksuf m' v = d^ksuf.
      have hinner : ∀ v : V,
          (∑ _e ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
              P.lazyWalkWeight t
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ *
                P.lazyZiOn t σ
                  ⟨patJoin hi hle pre suf, u, v, _q.append (_e.append _r)⟩ i)
          = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ) *
              (C * (P.ZiKernelOn σ m m' : ℝ)) := by
        intro v
        rw [Finset.sum_congr rfl (fun _e he =>
          Finset.sum_congr rfl (fun _r _ =>
            hsummand pre suf u m m' v _q _e _r he hq))]
        rw [Finset.sum_congr rfl (fun _e _ => by
          rw [Finset.sum_const, nsmul_eq_mul])]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl (fun v _ => hinner v)]
      rw [Finset.sum_congr rfl (fun v _ => by
        rw [show ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ) *
              (C * (P.ZiKernelOn σ m m' : ℝ))
            = ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ) *
              (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
                (C * (P.ZiKernelOn σ m m' : ℝ))) by ring])]
      rw [← Finset.sum_mul]
      have hrow : (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ))
          = (P.d : ℝ) ^ (patMoveCount suf) := by
        have := P.sum_card_finsetWalkLength_eq_pow (patMoveCount suf) m'
        calc (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℝ))
            = (((∑ v : V, (P.toGraph.finsetWalkLength (patMoveCount suf) m' v).card : ℕ)) : ℝ) := by
              push_cast; rfl
          _ = ((P.d ^ (patMoveCount suf) : ℕ) : ℝ) := by rw [this]
          _ = (P.d : ℝ) ^ (patMoveCount suf) := by push_cast; rfl
      rw [hrow]; ring
    -- now collapse the prefix: ∑ u ∑ m ∑ q (the q-sum counts WLkpre(u,m)).
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ =>
      Finset.sum_congr rfl (fun _q hq => hstep u m _q hq)))]
    -- summand is now independent of q: ∑ q (const) = #WLkpre(u,m)·const.
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun m _ => by
      rw [Finset.sum_const, nsmul_eq_mul]))]
    -- Swap `∑ u` and `∑ m` and collapse the column sum `∑_u #WL_kpre(u,m) = d^kpre`.
    rw [Finset.sum_comm]
    have hcol : ∀ m : V,
        (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ) *
          ∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernelOn σ m m' : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) * C)
        = (P.d : ℝ) ^ (patMoveCount pre) *
            (∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
              (P.ZiKernelOn σ m m' : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) * C) := by
      intro m
      rw [← Finset.sum_mul]
      have hc : (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ))
          = (P.d : ℝ) ^ (patMoveCount pre) := by
        have := P.sum_card_finsetWalkLength_eq_pow_col (patMoveCount pre) m
        calc (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℝ))
            = (((∑ u : V, (P.toGraph.finsetWalkLength (patMoveCount pre) u m).card : ℕ)) : ℝ) := by
              push_cast; rfl
          _ = ((P.d ^ (patMoveCount pre) : ℕ) : ℝ) := by rw [this]
          _ = (P.d : ℝ) ^ (patMoveCount pre) := by push_cast; rfl
      rw [hc]
    rw [Finset.sum_congr rfl (fun m _ => hcol m)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    ring
  -- (4) apply hcollapse, then collapse the ∑pre ∑suf pattern sums to d-powers.
  rw [Finset.sum_congr rfl (fun pre _ => Finset.sum_congr rfl (fun suf _ =>
    hcollapse pre suf))]
  set E : ℝ := ∑ m : V, ∑ m' : V,
    ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernelOn σ m m' : ℝ) with hE
  -- rearrange each summand into `[(1/|V|)(1/d)^t·p·E] · (p·d)^kpre · (p·d)^ksuf`.
  have hrearr : ∀ (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool),
      (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
        (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
          P.lazyMoveProb ^ (patMoveCount suf)) *
        ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) * E
      = ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb * E) *
          ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)) := by
    intro pre suf
    rw [mul_pow, mul_pow]; ring
  rw [Finset.sum_congr rfl (fun pre _ => Finset.sum_congr rfl (fun suf _ => hrearr pre suf))]
  -- pull the constant out and split the double pattern sum into a product.
  set Kc : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb * E
    with hKc
  have hdouble : (∑ pre : Fin (i - 1) → Bool, ∑ suf : Fin (t - i) → Bool,
        Kc * ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
          (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)))
      = Kc * ((∑ pre : Fin (i - 1) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre)) *
          (∑ suf : Fin (t - i) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [Finset.mul_sum]
  rw [hdouble]
  -- `∑pre (p·d)^kpre = (1+p·d)^(i-1) = d^(i-1)`, `∑suf … = d^(t-i)`.
  have hdR0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hmd : 1 + P.lazyMoveProb * (P.d : ℝ) = (P.d : ℝ) := by
    unfold lazyMoveProb; field_simp; ring
  have hpre : (∑ pre : Fin (i - 1) → Bool,
      (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre)) = (P.d : ℝ) ^ (i - 1) := by
    rw [sum_pow_patMoveCount (i - 1) (P.lazyMoveProb * (P.d : ℝ)), hmd]
  have hsuf : (∑ suf : Fin (t - i) → Bool,
      (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)) = (P.d : ℝ) ^ (t - i) := by
    rw [sum_pow_patMoveCount (t - i) (P.lazyMoveProb * (P.d : ℝ)), hmd]
  rw [hpre, hsuf]
  -- final normalizer reconciliation against `lazy_expectZiOn` over `|walkSpace t| = |V|·d^t`.
  unfold lazy_expectZiOn
  rw [P.walkSpace_card_eq_pow t]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this
  -- the `lazy_expectZiOn` numerator equals `d^(i-1)·d^(t-i)·E`.
  have hnum : (∑ m : V, ∑ m' : V,
      (P.d : ℝ) ^ (i - 1) * ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
        (P.ZiKernelOn σ m m' : ℝ) * (P.d : ℝ) ^ (t - i))
      = (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * E := by
    rw [hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    ring
  rw [hnum]
  rw [show ((Fintype.card V * P.d ^ t : ℕ) : ℝ) = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t by
    push_cast; ring]
  rw [hKc]
  have hVne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hVpos
  have hdne : (P.d : ℝ) ≠ 0 := ne_of_gt hdR0
  rw [show (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i)
        = (P.d : ℝ) ^ t * (P.d : ℝ)⁻¹ by
    rw [← pow_add]
    rw [show i - 1 + (t - i) = t - 1 by omega]
    rw [show (P.d : ℝ) ^ t = (P.d : ℝ) ^ (t - 1) * (P.d : ℝ) by
      rw [← pow_succ]; congr 1; omega]
    field_simp]
  rw [div_pow, one_pow]
  field_simp

omit [Fintype S] in
/-- The `σ`-generic version of `lazyZi_join3_eq_kernel_i`. -/
theorem lazyZiOn_join3_eq_kernel_i [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjt : j ≤ t) (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1) :
    P.lazyZiOn t σ
        ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ i
      = (P.ZiKernelOn σ a b : ℝ) := by
  have hpred := P.getVertSL_join3_at_i_pred hi hij hjt pre gap suf q e1 g e2 r hq
  have hcur := P.getVertSL_join3_at_i hi hij hjt pre gap suf q e1 g e2 r hq he1
  unfold lazyZiOn ZhitByEdgeSLOn ZiKernelOn
  simp only [hpred, hcur]
  split <;> simp

omit [Fintype S] in
/-- The `σ`-generic version of `lazyZi_join3_eq_kernel_j`. -/
theorem lazyZiOn_join3_eq_kernel_j [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjt : j ≤ t) (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1)
    (hg : g.length = patMoveCount gap) (he2 : e2.length = 1) :
    P.lazyZiOn t σ
        ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ j
      = (P.ZiKernelOn σ c e : ℝ) := by
  have hpred := P.getVertSL_join3_at_j_pred hi hij hjt pre gap suf q e1 g e2 r hq he1 hg
  have hcur := P.getVertSL_join3_at_j hi hij hjt pre gap suf q e1 g e2 r hq he1 hg he2
  unfold lazyZiOn ZhitByEdgeSLOn ZiKernelOn
  simp only [hpred, hcur]
  split <;> simp

omit [Fintype S] in
/-- The `σ`-generic version of `gapWalkSum_eq_pow_inner`. -/
theorem gapWalkSumOn_eq_pow_inner [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (_t : ℕ) (σ : Assignment V S) (kg : ℕ) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ e : V,
        ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
          ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
          (P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))
      = (P.d : ℝ) ^ kg *
          ⟪genVec (P.leftWeightOn σ),
            ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
              (genVec (P.fWeightOn σ))⟫ := by
  classical
  -- (1) fold the a-sum into leftWeight b and the e-sum into fWeight c.
  have hfold : (∑ a : V, ∑ b : V, ∑ c : V, ∑ e : V,
        ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
          ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
          (P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))
      = ∑ b : V, ∑ c : V,
          (P.leftWeightOn σ b) *
            ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            (P.fWeightOn σ c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- swap to bring c outside, then fold e into fWeight and a into leftWeight.
    rw [show (∑ a : V, ∑ c : V, ∑ e : V,
          ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
            (P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))
        = ∑ c : V, ∑ a : V, ∑ e : V,
          ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
            (P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ)
        from Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    -- ∑a ∑e [#WL1 a b · #WL(kg) b c · #WL1 c e · Z_ab · Z_ce]
    --   = (∑a #WL1 a b · Z_ab) · #WL(kg) b c · (∑e #WL1 c e · Z_ce).
    symm
    rw [leftWeightOn, fWeightOn]
    rw [show (∑ m : V, ((P.toGraph.finsetWalkLength 1 m b).card : ℝ)
                * (P.ZiKernelOn σ m b : ℝ))
            * ((P.toGraph.finsetWalkLength kg b c).card : ℝ)
            * (∑ m : V, ((P.toGraph.finsetWalkLength 1 c m).card : ℝ)
                * (P.ZiKernelOn σ c m : ℝ))
          = ((P.toGraph.finsetWalkLength kg b c).card : ℝ) *
            ((∑ m : V, ((P.toGraph.finsetWalkLength 1 m b).card : ℝ)
                * (P.ZiKernelOn σ m b : ℝ))
              * (∑ m : V, ((P.toGraph.finsetWalkLength 1 c m).card : ℝ)
                * (P.ZiKernelOn σ c m : ℝ))) by ring]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hfold]
  -- (2) recognise the readout: ∑b leftWeight b · (∑c #WL(kg) b c · fWeight c)
  --    = ∑b leftWeight b · (d^kg · ⟪𝟙_b, M^kg (genVec fWeight)⟫).
  have hread : ∀ b : V,
      (∑ c : V, (P.leftWeightOn σ b) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) * (P.fWeightOn σ c))
        = (P.leftWeightOn σ b) * ((P.d : ℝ) ^ kg *
            ⟪indicatorVec ({b} : Finset V),
              ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
                (genVec (P.fWeightOn σ))⟫) := by
    intro b
    have hdne : (P.d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [inner_indicatorVec_normalizedAdj_baseGraph_pow_genVec P hd kg, Finset.sum_singleton]
    -- pull leftWeight b out of the LHS sum.
    have hreshape : (∑ c : V, (P.leftWeightOn σ b) *
          ((P.toGraph.finsetWalkLength kg b c).card : ℝ) * (P.fWeightOn σ c))
        = (P.leftWeightOn σ b) *
          ∑ c : V, ((P.toGraph.finsetWalkLength kg b c).card : ℝ) * (P.fWeightOn σ c) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [hreshape]
    -- The factor `d^kg·(1/d)^kg` cancels.
    rw [show (P.leftWeightOn σ b) * ((P.d : ℝ) ^ kg *
          (((P.d : ℝ)⁻¹) ^ kg *
            ∑ m : V, ((P.toGraph.finsetWalkLength kg b m).card : ℝ) * P.fWeightOn σ m))
        = (P.leftWeightOn σ b) *
          ((((P.d : ℝ)⁻¹) ^ kg * (P.d : ℝ) ^ kg) *
            ∑ m : V, ((P.toGraph.finsetWalkLength kg b m).card : ℝ) * P.fWeightOn σ m)
          by ring]
    rw [← mul_pow, inv_mul_cancel₀ hdne, one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun b _ => hread b)]
  -- (3) assemble via sum_smul_inner_indicatorVec_singleton, pulling d^kg out.
  rw [show (∑ b : V, (P.leftWeightOn σ b) * ((P.d : ℝ) ^ kg *
        ⟪indicatorVec ({b} : Finset V),
          ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg) (genVec (P.fWeightOn σ))⟫))
      = (P.d : ℝ) ^ kg * ∑ b : V, (P.leftWeightOn σ b) *
          ⟪indicatorVec ({b} : Finset V),
            ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg) (genVec (P.fWeightOn σ))⟫ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring]
  rw [sum_smul_inner_indicatorVec_singleton]

omit [Fintype S] in
/-- The `σ`-generic version of `ziZj_join3_summand`. -/
theorem ziZjOn_join3_summand [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjt : j ≤ t) (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1)
    (hg : g.length = patMoveCount gap) (he2 : e2.length = 1) :
    P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
        q.append (e1.append (g.append (e2.append r)))⟩ *
      (P.lazyZiOn t σ ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ i *
        P.lazyZiOn t σ ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ j)
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ)) := by
  rw [P.lazyZiOn_join3_eq_kernel_i t σ hi hij hjt pre gap suf q e1 g e2 r hq he1]
  rw [P.lazyZiOn_join3_eq_kernel_j t σ hi hij hjt pre gap suf q e1 g e2 r hq he1 hg he2]
  have hW : P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
      q.append (e1.append (g.append (e2.append r)))⟩
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) := by
    unfold lazyWalkWeight
    simp only
    rw [patMoveCount_join3 hi hij hjt pre gap suf]
    simp only [pow_add, pow_one]
  rw [hW]

omit [Fintype S] in
/-- The `σ`-generic version of `ziZj_join3_collapse`. -/
theorem ziZjOn_join3_collapse [Nonempty S] (P : PoweringData V S) {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (σ : Assignment V S)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool) :
    (∑ u : V, ∑ a : V,
        ∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u a,
          ∑ b : V, ∑ _e1 ∈ P.toGraph.finsetWalkLength 1 a b,
            ∑ c : V, ∑ _g ∈ P.toGraph.finsetWalkLength (patMoveCount gap) b c,
              ∑ e : V, ∑ _e2 ∈ P.toGraph.finsetWalkLength 1 c e,
                ∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
                  P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
                      _q.append (_e1.append (_g.append (_e2.append _r)))⟩ *
                    (P.lazyZiOn t σ ⟨patJoin3 hi hij hjt pre gap suf, u, v,
                        _q.append (_e1.append (_g.append (_e2.append _r)))⟩ i *
                      P.lazyZiOn t σ ⟨patJoin3 hi hij hjt pre gap suf, u, v,
                        _q.append (_e1.append (_g.append (_e2.append _r)))⟩ j))
      = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) *
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ e : V,
            ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
              ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
              (P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ)) := by
  classical
  set W : ℝ := (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
    (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
      P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
      P.lazyMoveProb ^ (patMoveCount suf)) with hW
  -- (1) rewrite every innermost summand via the summand factorization.
  have hsumm : ∀ (u a : V) (q : P.toGraph.Walk u a)
      (_hq : q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u a)
      (b : V) (e1 : P.toGraph.Walk a b)
      (_he1 : e1 ∈ P.toGraph.finsetWalkLength 1 a b)
      (c : V) (g : P.toGraph.Walk b c)
      (_hg : g ∈ P.toGraph.finsetWalkLength (patMoveCount gap) b c)
      (e : V) (e2 : P.toGraph.Walk c e)
      (_he2 : e2 ∈ P.toGraph.finsetWalkLength 1 c e)
      (v : V) (r : P.toGraph.Walk e v)
      (_hr : r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v),
      P.lazyWalkWeight t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
          q.append (e1.append (g.append (e2.append r)))⟩ *
        (P.lazyZiOn t σ ⟨patJoin3 hi hij hjt pre gap suf, u, v,
            q.append (e1.append (g.append (e2.append r)))⟩ i *
          P.lazyZiOn t σ ⟨patJoin3 hi hij hjt pre gap suf, u, v,
            q.append (e1.append (g.append (e2.append r)))⟩ j)
      = W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ)) := by
    intro u a q hq b e1 he1 c g hg e e2 he2 v r hr
    have hql : q.length = patMoveCount pre := SimpleGraph.mem_finsetWalkLength_iff.mp hq
    have he1l : e1.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he1
    have hgl : g.length = patMoveCount gap := SimpleGraph.mem_finsetWalkLength_iff.mp hg
    have he2l : e2.length = 1 := SimpleGraph.mem_finsetWalkLength_iff.mp he2
    rw [P.ziZjOn_join3_summand t σ hi hij hjt pre gap suf q e1 g e2 r
      hql he1l hgl he2l]
  -- (2) collapse from the inside out: each walk-sum is constant, counting its index set;
  -- the free `v`-sum collapses the suffix count to `d^ksuf`, the free `u`-sum the prefix to
  -- `d^kpre`.  Build the closed form via repeated `Finset.sum_const`.
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun e1 he1 => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun e2 he2 => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun r hr => hsumm u a q hq b e1 he1 c g hg e e2 he2 v r hr]
  -- For fixed `(u, a)`, collapse the block over `b, e1, c, g, e, e2, v, r` to `#WL(kpre) u a`
  -- times `d^ksuf` times the `(b, c, e)`-sum.
  have hblock : ∀ u a : V,
      (∑ _q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u a,
        ∑ b : V, ∑ _e1 ∈ P.toGraph.finsetWalkLength 1 a b,
          ∑ c : V, ∑ _g ∈ P.toGraph.finsetWalkLength (patMoveCount gap) b c,
            ∑ e : V, ∑ _e2 ∈ P.toGraph.finsetWalkLength 1 c e,
              ∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
                W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ)))
      = ((P.toGraph.finsetWalkLength (patMoveCount pre) u a).card : ℝ) *
          ((P.d : ℝ) ^ (patMoveCount suf) *
            (∑ b : V, ∑ c : V, ∑ e : V,
              ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
                ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
                ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
                (W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))))) := by
    intro u a
    -- q-sum: constant ⇒ #WL(kpre) u a copies.
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- The deepest sub-block (per fixed a,b,c,e): collapse e2, r, then the free v-sum to d^ksuf.
    have hinner : ∀ b c e : V,
        (∑ _e2 ∈ P.toGraph.finsetWalkLength 1 c e,
          ∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
            W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ)))
        = ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) * (P.d : ℝ) ^ (patMoveCount suf) *
            (W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))) := by
      intro b c e
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [show (∑ v : V, ∑ _r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
              W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ)))
          = (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) e v).card : ℝ)) *
              (W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]]
      rw [show (∑ v : V, ((P.toGraph.finsetWalkLength (patMoveCount suf) e v).card : ℝ))
            = (P.d : ℝ) ^ (patMoveCount suf) by
        rw [← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow]; push_cast; rfl]
      ring
    -- Collapse the `e1`- and `g`-sums to `#WL1 a b` and `#WL(kgap) b c` copies and substitute
    -- `hinner`.
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun e _ => hinner b c e]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  -- now assemble: ∑u ∑a hblock, then ∑u #WL(kpre) u a = d^kpre (col).
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => hblock u a]
  -- swap ∑u/∑a, collapse ∑u #WL(kpre) u a = d^kpre.
  rw [Finset.sum_comm]
  rw [show (∑ a : V, ∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u a).card : ℝ) *
        ((P.d : ℝ) ^ (patMoveCount suf) *
          (∑ b : V, ∑ c : V, ∑ e : V,
            ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
              ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
              (W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))))))
      = ∑ a : V, (P.d : ℝ) ^ (patMoveCount pre) *
          ((P.d : ℝ) ^ (patMoveCount suf) *
            (∑ b : V, ∑ c : V, ∑ e : V,
              ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
                ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
                ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
                (W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))))) from ?_]
  · -- both sides = W·d^kpre·d^ksuf·(quadruple sum); pull W out of each inner triple sum.
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hWpull : (∑ b : V, ∑ c : V, ∑ e : V,
          ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
            ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
            ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
            (W * ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))))
        = W * (∑ b : V, ∑ c : V, ∑ e : V,
            ((P.toGraph.finsetWalkLength 1 a b).card : ℝ) *
              ((P.toGraph.finsetWalkLength (patMoveCount gap) b c).card : ℝ) *
              ((P.toGraph.finsetWalkLength 1 c e).card : ℝ) *
              ((P.ZiKernelOn σ a b : ℝ) * (P.ZiKernelOn σ c e : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [hWpull]
    ring_nf
  · -- ∑u #WL(kpre) u a = d^kpre (column sum).
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul]
    rw [show (∑ u : V, ((P.toGraph.finsetWalkLength (patMoveCount pre) u a).card : ℝ))
          = (P.d : ℝ) ^ (patMoveCount pre) by
      rw [← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow_col]; push_cast; rfl]

omit [Fintype S] in
/-- The `σ`-generic version of `selfLoop_avg_ZiZj_eq_lt`. -/
theorem selfLoop_avg_ZiZjOn_eq_lt [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ)
    (σ : Assignment V S) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j))
      = P.lazyMoveProb ^ 2 * P.lazy_expectZiZjOn t σ i j := by
  classical
  -- (1) Gate: a nonzero `lazyZiOn w i · lazyZiOn w j` forces moves at both `i-1` and `j-1`.
  have hgate : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j))
      = ∑ w ∈ P.selfLoopWalkSpace t,
          if w.pat ⟨i - 1, by omega⟩ = false ∧ w.pat ⟨j - 1, by omega⟩ = false then
            P.lazyWalkWeight t w * (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j)
          else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : w.pat ⟨i - 1, by omega⟩ = false ∧ w.pat ⟨j - 1, by omega⟩ = false
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      rw [not_and_or] at hc
      rcases hc with hc | hc
      · have hstay : w.pat ⟨i - 1, by omega⟩ = true := by
          cases hb : w.pat ⟨i - 1, by omega⟩ <;> simp_all
        rw [P.lazyZiOn_stay_zero t σ w hi (le_of_lt (lt_of_lt_of_le hij hjt)) hstay,
          zero_mul, mul_zero]
      · have hstay : w.pat ⟨j - 1, by omega⟩ = true := by
          cases hb : w.pat ⟨j - 1, by omega⟩ <;> simp_all
        rw [P.lazyZiOn_stay_zero t σ w (by omega) hjt hstay, mul_zero, mul_zero]
  rw [hgate, P.selfLoop_sum_split_at_two t i j hi hij hjt
    (fun w => P.lazyWalkWeight t w * (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j))]
  -- (2) collapse each (pre,gap,suf) block via `ziZjOn_join3_collapse`.
  rw [Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun gap _ =>
    Finset.sum_congr rfl fun suf _ => P.ziZjOn_join3_collapse hi hij hjt σ pre gap suf]
  -- (3) read the gap walk-count as `d^kgap·Inn(kgap)` (`gapWalkSumOn_eq_pow_inner`).
  set Inn : ℕ → ℝ := fun kg =>
    ⟪genVec (P.leftWeightOn σ),
      ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg) (genVec (P.fWeightOn σ))⟫ with hInn
  rw [Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun gap _ =>
    Finset.sum_congr rfl fun suf _ => by
      rw [P.gapWalkSumOn_eq_pow_inner hd t σ (patMoveCount gap)]]
  -- (4) reorganize: factor each summand as `(p·d)^kpre · (p·d)^ksuf · F(kgap)`, where
  -- `F(kgap) = (1/|V|)(1/d)^t·p²·p^kgap·d^kgap·Inn(kgap)`.
  have hdR0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hmd : 1 + P.lazyMoveProb * (P.d : ℝ) = (P.d : ℝ) := by
    unfold lazyMoveProb; field_simp; ring
  set F : ℕ → ℝ := fun kg =>
    (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb ^ 2 *
      (P.lazyMoveProb ^ kg * (P.d : ℝ) ^ kg * Inn kg) with hF
  rw [Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun gap _ =>
    Finset.sum_congr rfl fun suf _ => show
      (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
          (P.lazyMoveProb ^ (patMoveCount pre) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount gap) * P.lazyMoveProb *
            P.lazyMoveProb ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount pre) * (P.d : ℝ) ^ (patMoveCount suf)) *
          ((P.d : ℝ) ^ (patMoveCount gap) * Inn (patMoveCount gap))
        = (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)) by
      rw [hF, mul_pow, mul_pow]; ring]
  -- sum out `pre` and `suf` (their weights are independent of `gap`).
  rw [show (∑ pre : Fin (i - 1) → Bool, ∑ gap : Fin (j - i - 1) → Bool,
        ∑ suf : Fin (t - j) → Bool,
          (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)))
      = (∑ pre : Fin (i - 1) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre)) *
          ((∑ suf : Fin (t - j) → Bool, (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf)) *
            (∑ gap : Fin (j - i - 1) → Bool, F (patMoveCount gap))) from ?_]
  · -- collapse pre/suf pattern sums to `d^{i-1}`/`d^{t-j}`, and gap to the binomial mixture.
    rw [sum_pow_patMoveCount (i - 1) (P.lazyMoveProb * (P.d : ℝ)), hmd]
    rw [sum_pow_patMoveCount (t - j) (P.lazyMoveProb * (P.d : ℝ)), hmd]
    -- gap sum: group by move-count via sum_patMoveCount_group (n = j-i-1).
    rw [Binomial.sum_patMoveCount_group (j - i - 1) F]
    rw [show j - i - 1 + 1 = j - i by omega]
    -- (A) the RHS gap factor: ∑_{m'} leftWeight·lazyGapInner = ∑_{kg∈range(j-i)} binomPMF·Inn(kg).
    have hgapinner : (∑ m' : V, (P.leftWeightOn σ m') * P.lazyGapInnerOn σ i j m')
        = ∑ kg ∈ Finset.range (j - i),
            Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg * Inn kg := by
      unfold lazyGapInnerOn
      -- `∑m' leftWeight·(∑kg binom·⟪𝟙_{m'},…⟫) = ∑kg binom·(∑m' leftWeight·⟪𝟙_{m'},…⟫)`
      -- `= ∑kg binom·Inn`.
      rw [show (∑ m' : V, (P.leftWeightOn σ m') *
            ∑ kg ∈ Finset.range (j - i),
              Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
                ⟪indicatorVec ({m'} : Finset V),
                  ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
                    (genVec (P.fWeightOn σ))⟫)
          = ∑ kg ∈ Finset.range (j - i), ∑ m' : V,
              Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg *
                ((P.leftWeightOn σ m') *
                  ⟪indicatorVec ({m'} : Finset V),
                    ((normalizedAdj P.baseGraph (2 * P.d)) ^ kg)
                      (genVec (P.fWeightOn σ))⟫) by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun kg _ => ?_
        ring]
      refine Finset.sum_congr rfl fun kg _ => ?_
      rw [hInn, ← Finset.mul_sum, sum_smul_inner_indicatorVec_singleton]
    -- (B) unfold lazy_expectZiZjOn and the walkSpace normalizer.
    unfold lazy_expectZiZjOn
    rw [hgapinner, P.walkSpace_card_eq_pow t]
    rw [show ((Fintype.card V * P.d ^ t : ℕ) : ℝ) = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t by
      push_cast; ring]
    -- (C) distribute `d^{i-1}·d^{t-j}` into the gap sum, push the constants into `∑kg`, and
    -- match per `kg`.
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [show P.lazyMoveProb ^ 2 *
          ((P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
            (∑ kg ∈ Finset.range (j - i),
              Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg * Inn kg) /
            ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t))
        = ∑ kg ∈ Finset.range (j - i),
            P.lazyMoveProb ^ 2 *
              ((P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
                (Binomial.binomPMF (j - i - 1) P.lazyMoveProb kg * Inn kg) /
                  ((Fintype.card V : ℝ) * (P.d : ℝ) ^ t)) by
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]]
    -- match per kg via gap_coeff_reconcile.
    refine Finset.sum_congr rfl fun kg hkg => ?_
    rw [Finset.mem_range] at hkg
    rw [hF]
    rw [show (P.d : ℝ) ^ (i - 1) * ((P.d : ℝ) ^ (t - j) *
          ((((j - i - 1).choose kg : ℝ)) *
            ((1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb ^ 2 *
              (P.lazyMoveProb ^ kg * (P.d : ℝ) ^ kg * Inn kg))))
        = (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t * P.lazyMoveProb ^ 2 *
            (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - j) *
            (((j - i - 1).choose kg : ℝ) * P.lazyMoveProb ^ kg) *
            ((P.d : ℝ) ^ kg * Inn kg) by ring]
    exact P.gap_coeff_reconcile hd hi hij hjt kg (by omega) (Inn kg)
  · -- the pre/suf/gap factoring (pure Finset algebra): each factor depends on one variable.
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [show (∑ gap : Fin (j - i - 1) → Bool, ∑ suf : Fin (t - j) → Bool,
          (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            ((P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)))
        = (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount pre) *
            (∑ gap : Fin (j - i - 1) → Bool, ∑ suf : Fin (t - j) → Bool,
              (P.lazyMoveProb * (P.d : ℝ)) ^ (patMoveCount suf) * F (patMoveCount gap)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun gap _ => ?_; rw [Finset.mul_sum]]
    congr 1
    -- ∑gap ∑suf S^ksuf·F kgap = (∑suf S^ksuf)·(∑gap F): swap and factor.
    rw [Finset.sum_comm, Finset.sum_mul_sum]

omit [Fintype S] in
/-- The `σ`-generic version of `selfLoop_avg_ZiZj_eq`. -/
theorem selfLoop_avg_ZiZjOn_eq [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ)
    (σ : Assignment V S) (i j : ℕ) (hij : i ≠ j)
    (hi : 1 ≤ i) (hit : i ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w * (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j))
      = P.lazyMoveProb ^ 2 *
          P.lazy_expectZiZjOn t σ (min i j) (max i j) := by
  -- The left-side product `lazyZiOn w i * lazyZiOn w j` is symmetric in `i,j` (`mul_comm`), and
  -- `min/max` are symmetric, so the `i > j` case reduces to the `i < j` case by swapping.
  -- The `i < j` orientation is `selfLoop_avg_ZiZjOn_eq_lt`.
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    exact P.selfLoop_avg_ZiZjOn_eq_lt hd t σ i j hi hlt hjt
  · -- `i > j`: swap, `min i j = j`, `max i j = i`; LHS product commutes.
    rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
    rw [Finset.sum_congr rfl fun w _ => by rw [mul_comm (P.lazyZiOn t σ w i)]]
    exact P.selfLoop_avg_ZiZjOn_eq_lt hd t σ j i hj hgt hit

omit [Fintype S] in
/-- The `σ`-generic version of `selfLoop_avg_Zsq_eq_of`. -/
theorem selfLoop_avg_ZsqOn_eq_of [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ)
    (σ : Assignment V S) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w * P.lazyZcountSLOn t σ w ^ 2)
      = P.lazyMoveProb * (∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i)
        + P.lazyMoveProb ^ 2 *
          (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazy_expectZiZjOn t σ (min i j) (max i j)) := by
  classical
  -- (1) expand Z² via the {0,1}-square split, pointwise in w.
  have hexp : ∀ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * P.lazyZcountSLOn t σ w ^ 2 =
        P.lazyWalkWeight t w * (∑ i ∈ middleWindow t, P.lazyZiOn t σ w i) +
          P.lazyWalkWeight t w *
            (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
              P.lazyZiOn t σ w i * P.lazyZiOn t σ w j) := by
    intro w _
    unfold lazyZcountSLOn
    rw [sq_sum_indicator_split (P.lazyZiOn t σ w)
      (fun i _ => P.lazyZiOn_sq_eq t σ w i)]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  -- (2) the diagonal sum: distribute weight, swap, apply `selfLoop_avg_ZiOn_eq`.
  have hdiag : ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w * (∑ i ∈ middleWindow t, P.lazyZiOn t σ w i) =
        P.lazyMoveProb * ∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i := by
    rw [Finset.sum_congr rfl (fun w _ => Finset.mul_sum _ _ _), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact P.selfLoop_avg_ZiOn_eq hd t σ i (middleWindow_one_le hi)
      (mem_middleWindow.mp hi).1
  -- (3) the off-diagonal sum: distribute weight, swap twice, apply `selfLoop_avg_ZiZjOn_eq`.
  have hoff : ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyWalkWeight t w *
        (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazyZiOn t σ w i * P.lazyZiOn t σ w j) =
        P.lazyMoveProb ^ 2 * ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
          P.lazy_expectZiZjOn t σ (min i j) (max i j) := by
    -- distribute the weight all the way inside the double sum, pointwise in w.
    have hdist : ∀ w ∈ P.selfLoopWalkSpace t,
        P.lazyWalkWeight t w *
          (∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazyZiOn t σ w i * P.lazyZiOn t σ w j) =
          ∑ i ∈ middleWindow t, ∑ j ∈ (middleWindow t).erase i,
            P.lazyWalkWeight t w *
              (P.lazyZiOn t σ w i * P.lazyZiOn t σ w j) := by
      intro w _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hdist, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact P.selfLoop_avg_ZiZjOn_eq hd t σ i j (Finset.ne_of_mem_erase hj).symm
      (middleWindow_one_le hi)
      (mem_middleWindow.mp hi).1
      (middleWindow_one_le (Finset.mem_of_mem_erase hj))
      (mem_middleWindow.mp (Finset.mem_of_mem_erase hj)).1
  rw [hdiag, hoff]


end PoweringData

end
end PCP.Dinur
