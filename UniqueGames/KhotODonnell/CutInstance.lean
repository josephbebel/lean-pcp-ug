import Boolean.Cube.Basic

/-!
# Max-Cut-Gain instances

Khot–O'Donnell, *SDP gaps and UGC-hardness for Max-Cut-Gain*, §2.1: a Max-Cut-Gain instance is a
Quadratic Programming instance `A` (a symmetric matrix with `∑ |aᵢⱼ| = 1`) all of whose entries
are non-positive; equivalently, the negative of a probability operator.  Its gain is the advantage
over `1/2` of the best cut.

We take that as the definition, rather than the unweighted `Finset`-of-edges graph used by
`UniqueGames.DKKMS.BundledGraph`.  The reason is that the Khot–O'Donnell construction produces a
weighted pair distribution, and blowing up vertices to simulate edge multiplicities does not
preserve cut values: it can strictly increase the max-cut fraction (`C_6` cuts all `6` edges where
the weighted triangle it simulates cuts only `2/3`).  `BundledGraph.toNegProbOp` (module
`UniqueGames.KhotODonnell.Bundled`) is the exact embedding `BundledGraph ↪ NegProbOp`.  For
zero-diagonal weighted instances, `Blowup.exists_bundledGraph_poly` supplies a quasirandom
simple-graph construction with cut-fraction transfer in both directions up to any positive
additive error, together with a polynomial size bound.

## Main results

* `NegProbOp.cutFraction_eq_half_add_half_gain` — `Pr[f(x) ≠ f(y)] = 1/2 + ½⟨f, A f⟩`, the identity
  used in §5.5 of the paper.  Statements about cuts are transferred across it, so the analysis
  works with the `gain`, which has a Fourier expansion.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

/-- A Max-Cut-Gain instance: a symmetric matrix with non-positive entries of total mass `1`,
i.e. the negative of a probability operator (Khot–O'Donnell §2.1).

The entries `-A i j` are the probabilities of the edge distribution; `total_abs` normalizes them. -/
structure NegProbOp (V : Type*) [Fintype V] where
  /-- The matrix; all entries are non-positive. -/
  A : V → V → ℝ
  /-- Max-Cut-Gain is quadratic programming restricted to non-positive coefficients. -/
  nonpos : ∀ i j, A i j ≤ 0
  /-- The instance is undirected. -/
  symm : ∀ i j, A i j = A j i
  /-- `-A` is a probability distribution on ordered pairs. -/
  total_abs : ∑ i, ∑ j, |A i j| = 1

namespace NegProbOp

variable {V : Type*} [Fintype V] (P : NegProbOp V)

/-- `-A i j`, the probability that the edge distribution picks the ordered pair `(i, j)`. -/
def w (i j : V) : ℝ := -P.A i j

lemma w_nonneg (i j : V) : 0 ≤ P.w i j := by
  simpa [w] using neg_nonneg.mpr (P.nonpos i j)

lemma abs_A (i j : V) : |P.A i j| = P.w i j := by
  rw [abs_of_nonpos (P.nonpos i j), w]

lemma sum_w : ∑ i, ∑ j, P.w i j = 1 := by
  rw [← P.total_abs]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (P.abs_A i j).symm

/-- The gain `⟨f, A f⟩` of the cut `s`, where `f = sgn ∘ s`; the cut fraction is `1/2 + gain/2`
(`cutFraction_eq_half_add_half_gain`). -/
def gain (s : V → Bool) : ℝ := ∑ i, ∑ j, P.A i j * sgn (s i) * sgn (s j)

/-- The fraction of the edge mass cut by `s`. -/
def cutFraction (s : V → Bool) : ℝ :=
  ∑ i, ∑ j, P.w i j * (if s i = s j then (0 : ℝ) else 1)

/-- The `±1` form of the cut indicator: `1[a ≠ b] = (1 - sgn a · sgn b)/2`. -/
lemma cut_indicator (a b : Bool) :
    (if a = b then (0 : ℝ) else 1) = (1 - sgn a * sgn b) / 2 := by
  cases a <;> cases b <;> norm_num

/-- `Pr[f(x) ≠ f(y)] = 1/2 + ½⟨f, A f⟩`, the identity of Khot–O'Donnell §5.5 relating a Max-Cut
instance to the quadratic form of its (negative probability) operator. -/
theorem cutFraction_eq_half_add_half_gain (s : V → Bool) :
    P.cutFraction s = 1 / 2 + 1 / 2 * P.gain s := by
  have hinner : ∀ i : V,
      ∑ j, P.w i j * (if s i = s j then (0 : ℝ) else 1)
        = 1 / 2 * (∑ j, P.w i j) + 1 / 2 * ∑ j, P.A i j * sgn (s i) * sgn (s j) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cut_indicator, w]
    ring
  calc P.cutFraction s
      = ∑ i, (1 / 2 * (∑ j, P.w i j) + 1 / 2 * ∑ j, P.A i j * sgn (s i) * sgn (s j)) :=
        Finset.sum_congr rfl fun i _ => hinner i
    _ = 1 / 2 * (∑ i, ∑ j, P.w i j) + 1 / 2 * ∑ i, ∑ j, P.A i j * sgn (s i) * sgn (s j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = 1 / 2 + 1 / 2 * P.gain s := by
        rw [P.sum_w]
        simp only [gain]
        ring

/-- Gain and cut fraction move together, so a gain lower bound is a cut lower bound. -/
lemma half_add_half_mul_le_cutFraction {c : ℝ} {s : V → Bool} (h : c ≤ P.gain s) :
    1 / 2 + c / 2 ≤ P.cutFraction s := by
  rw [cutFraction_eq_half_add_half_gain]
  linarith

/-- Conversely, a cut upper bound is a gain upper bound. -/
lemma gain_le_of_cutFraction_le {c : ℝ} {s : V → Bool} (h : P.cutFraction s ≤ 1 / 2 + c / 2) :
    P.gain s ≤ c := by
  rw [cutFraction_eq_half_add_half_gain] at h
  linarith

end NegProbOp

end UniqueGames.KhotODonnell
