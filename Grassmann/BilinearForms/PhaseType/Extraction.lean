import Mathlib.Algebra.Order.Round
import Grassmann.BilinearForms.PhaseType.CommonPhase
import Probability.Average.Fubini

/-!
# Parity-phase extraction in the phase-type lemma

This file proves Step 1 of the phase-type lemma (`phaseTypeLemma`). A function `F` that is
antisymmetric (`F (τ x) = -F x`) and within mean squared distance `η²` of a translate
`α + 2ℤ` is equally close to the opposite translate `-α + 2ℤ`. The two translates are separated by
twice the distance from `α` to its nearest integer `n`, so `F` is within mean squared distance
`4η²` of the parity lattice of `n` (`exists_parityPhase_of_antisymmetric_translated_close`).
When `F(x) + G(y)` is close to the even lattice on independent inputs, some fiber `y` supplies
the translate, and Step 2 (`parityPhases_eq_of_independent_sum_close`) shows that `F` and `G`
get the same parity phase (`exists_commonParityPhase_of_antisymmetric_independent_sum_close`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The real translate `alpha + 2 * ℤ`. -/
def translatedEvenLattice (alpha : ℝ) : Set ℝ :=
  {r | ∃ k : ℤ, r = alpha + 2 * (k : ℝ)}

/-- Every translate of the even integers is nonempty. -/
theorem translatedEvenLattice_nonempty (alpha : ℝ) :
    (translatedEvenLattice alpha).Nonempty := by
  refine ⟨alpha, 0, ?_⟩
  norm_num

/-- Distance from a real number to `alpha + 2 * ℤ`. -/
def translatedEvenLatticeDistance (alpha r : ℝ) : ℝ :=
  Metric.infDist r (translatedEvenLattice alpha)

/-- Negation sends the translate by `alpha` onto the translate by `-alpha`. -/
theorem image_neg_translatedEvenLattice (alpha : ℝ) :
    (fun r : ℝ ↦ -r) '' translatedEvenLattice alpha =
      translatedEvenLattice (-alpha) := by
  ext r
  constructor
  · rintro ⟨x, ⟨k, hk⟩, rfl⟩
    refine ⟨-k, ?_⟩
    rw [hk]
    push_cast
    ring
  · rintro ⟨k, hk⟩
    refine ⟨alpha + 2 * ((-k : ℤ) : ℝ), ?_, ?_⟩
    · refine ⟨-k, rfl⟩
    · rw [hk]
      push_cast
      ring

/-- Negating both the point and the translate parameter preserves lattice distance. -/
theorem translatedEvenLatticeDistance_neg (alpha r : ℝ) :
    translatedEvenLatticeDistance (-alpha) (-r) =
      translatedEvenLatticeDistance alpha r := by
  have hneg : Isometry (fun x : ℝ ↦ -x) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Real.dist_eq]
  unfold translatedEvenLatticeDistance
  rw [← image_neg_translatedEvenLattice alpha]
  exact Metric.infDist_image hneg

/-- The nearest integer determines one of the two parity lattices. -/
theorem intCast_mem_some_parityLattice (n : ℤ) :
    ∃ theta : F2, (n : ℝ) ∈ parityLattice theta := by
  rcases n.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨0, k, ?_⟩
    simp
    ring
  · refine ⟨1, k, ?_⟩
    simp
    ring

/-- Any point of `α + 2ℤ` and any point of `-α + 2ℤ` are at distance at least
`2 |α - round α|`. -/
theorem two_mul_abs_sub_round_le_dist_of_mem_opposite_translates
    (alpha : ℝ) {x y : ℝ}
    (hx : x ∈ translatedEvenLattice alpha)
    (hy : y ∈ translatedEvenLattice (-alpha)) :
    2 * |alpha - (round alpha : ℝ)| ≤ dist x y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hround := round_le alpha (-k + l)
  rw [Real.dist_eq, hk, hl]
  push_cast at hround ⊢
  have hrewrite :
      alpha + 2 * (k : ℝ) - (-alpha + 2 * (l : ℝ)) =
        2 * (alpha - ((-k + l : ℤ) : ℝ)) := by
    push_cast
    ring
  rw [hrewrite, abs_mul]
  norm_num
  nlinarith

/-- If every point of the nonempty set `s` is at distance at least `c` from every point of the
nonempty set `t`, then `c ≤ infDist x s + infDist x t` for every `x`. -/
theorem separation_le_infDist_add_infDist {alpha : Type*} [PseudoMetricSpace alpha]
    (s t : Set alpha) (hs : s.Nonempty) (ht : t.Nonempty) (c : ℝ)
    (hseparated : ∀ y ∈ s, ∀ z ∈ t, c ≤ dist y z) (x : alpha) :
    c ≤ Metric.infDist x s + Metric.infDist x t := by
  by_contra hnot
  have hsum : Metric.infDist x s + Metric.infDist x t < c := lt_of_not_ge hnot
  let epsilon := (c - (Metric.infDist x s + Metric.infDist x t)) / 3
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hs).mp
    (show Metric.infDist x s < Metric.infDist x s + epsilon by linarith)
  obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff ht).mp
    (show Metric.infDist x t < Metric.infDist x t + epsilon by linarith)
  have hyx : dist y x < Metric.infDist x s + epsilon := by
    rw [dist_comm]
    exact hxy
  have hcontra : c < c := by
    calc
      c ≤ dist y z := hseparated y hy z hz
      _ ≤ dist y x + dist x z := dist_triangle _ _ _
      _ < (Metric.infDist x s + epsilon) +
          (Metric.infDist x t + epsilon) := add_lt_add hyx hxz
      _ < c := by
        dsimp [epsilon]
        linarith
  exact (lt_irrefl c) hcontra

/-- `2 |α - round α|² ≤ d(r, α + 2ℤ)² + d(r, -α + 2ℤ)²` for every real `r`. -/
theorem two_mul_abs_sub_round_sq_le_translatedDistance_sq_add_sq
    (alpha r : ℝ) :
    2 * |alpha - (round alpha : ℝ)| ^ 2 ≤
      translatedEvenLatticeDistance alpha r ^ 2 +
        translatedEvenLatticeDistance (-alpha) r ^ 2 := by
  have hsep : 2 * |alpha - (round alpha : ℝ)| ≤
      translatedEvenLatticeDistance alpha r +
        translatedEvenLatticeDistance (-alpha) r := by
    exact separation_le_infDist_add_infDist
      (translatedEvenLattice alpha) (translatedEvenLattice (-alpha))
      (translatedEvenLattice_nonempty alpha)
      (translatedEvenLattice_nonempty (-alpha))
      (2 * |alpha - (round alpha : ℝ)|)
      (fun y hy z hz ↦
        two_mul_abs_sub_round_le_dist_of_mem_opposite_translates alpha hy hz) r
  have hleft : 0 ≤ translatedEvenLatticeDistance alpha r := Metric.infDist_nonneg
  have hright : 0 ≤ translatedEvenLatticeDistance (-alpha) r := Metric.infDist_nonneg
  have hround : 0 ≤ |alpha - (round alpha : ℝ)| := abs_nonneg _
  nlinarith [sq_nonneg
    (translatedEvenLatticeDistance alpha r -
      translatedEvenLatticeDistance (-alpha) r)]

/-- If `F` is antisymmetric under the permutation `τ` and within mean squared distance `η²` of
`α + 2ℤ`, it is within mean squared distance `η²` of `-α + 2ℤ`. -/
theorem avg_sq_opposite_translatedDistance_le_of_antisymmetric
    {X : Type*} [Fintype X] (tau : X ≃ X) (F : X → ℝ) (alpha eta : ℝ)
    (hantisymmetric : ∀ x, F (tau x) = -F x)
    (hclose : Probability.avg (fun x ↦ translatedEvenLatticeDistance alpha (F x) ^ 2) ≤
      eta ^ 2) :
    Probability.avg (fun x ↦ translatedEvenLatticeDistance (-alpha) (F x) ^ 2) ≤
      eta ^ 2 := by
  rw [← Probability.avg_equiv tau
    (fun x ↦ translatedEvenLatticeDistance (-alpha) (F x) ^ 2)]
  have heq : (fun x ↦ translatedEvenLatticeDistance (-alpha) (F (tau x)) ^ 2) =
      fun x ↦ translatedEvenLatticeDistance alpha (F x) ^ 2 := by
    funext x
    rw [hantisymmetric, translatedEvenLatticeDistance_neg]
  rw [heq]
  exact hclose

/-- If every point of `s` has a point of `t` within `delta`, then distance to `t` is at
most distance to `s` plus `delta`. -/
theorem infDist_le_infDist_add_of_mem_dist {alpha : Type*} [PseudoMetricSpace alpha]
    (s t : Set alpha) (hs : s.Nonempty) (delta : ℝ)
    (hmap : ∀ y ∈ s, ∃ z ∈ t, dist y z ≤ delta) (x : alpha) :
    Metric.infDist x t ≤ Metric.infDist x s + delta := by
  by_contra hnot
  have hgap : Metric.infDist x s + delta < Metric.infDist x t := lt_of_not_ge hnot
  let epsilon := (Metric.infDist x t - (Metric.infDist x s + delta)) / 2
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hs).mp
    (show Metric.infDist x s < Metric.infDist x s + epsilon by linarith)
  obtain ⟨z, hz, hyz⟩ := hmap y hy
  have hcontra : Metric.infDist x t < Metric.infDist x t := by
    calc
      Metric.infDist x t ≤ dist x z := Metric.infDist_le_dist_of_mem hz
      _ ≤ dist x y + dist y z := dist_triangle _ _ _
      _ < Metric.infDist x s + epsilon + delta := by linarith
      _ < Metric.infDist x t := by
        dsimp [epsilon]
        linarith
  exact (lt_irrefl _) hcontra

/-- Moving the translate parameter to an integer in a parity lattice increases distance by
at most the size of that move. -/
theorem parityLatticeDistance_le_translatedDistance_add_abs_sub_int
    (alpha : ℝ) (n : ℤ) (theta : F2)
    (hn : (n : ℝ) ∈ parityLattice theta) (r : ℝ) :
    parityLatticeDistance theta r ≤ translatedEvenLatticeDistance alpha r +
      |alpha - (n : ℝ)| := by
  apply infDist_le_infDist_add_of_mem_dist
    (translatedEvenLattice alpha) (parityLattice theta)
    (translatedEvenLattice_nonempty alpha) |alpha - (n : ℝ)|
  intro y hy
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := hn
  refine ⟨(n : ℝ) + 2 * (k : ℝ), ?_, ?_⟩
  · refine ⟨l + k, ?_⟩
    rw [hl]
    push_cast
    ring
  · rw [Real.dist_eq, hk]
    ring_nf
    exact le_rfl

/-- Step 1 of the phase-type lemma. If `F` is antisymmetric under the permutation `τ` and within
mean squared distance `η²` of some translate `α + 2ℤ`, then for some parity `θ` it is within mean
squared distance `4η²` of the parity lattice of `θ`. -/
theorem exists_parityPhase_of_antisymmetric_translated_close
    {X : Type*} [Fintype X] [Nonempty X]
    (tau : X ≃ X) (F : X → ℝ) (alpha eta : ℝ)
    (hantisymmetric : ∀ x, F (tau x) = -F x)
    (hclose : Probability.avg (fun x ↦ translatedEvenLatticeDistance alpha (F x) ^ 2) ≤
      eta ^ 2) :
    ∃ theta : F2,
      Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤ 4 * eta ^ 2 := by
  let n : ℤ := round alpha
  obtain ⟨theta, htheta⟩ := intCast_mem_some_parityLattice n
  refine ⟨theta, ?_⟩
  have hopposite :
      Probability.avg (fun x ↦ translatedEvenLatticeDistance (-alpha) (F x) ^ 2) ≤
        eta ^ 2 :=
    avg_sq_opposite_translatedDistance_le_of_antisymmetric
      tau F alpha eta hantisymmetric hclose
  have hroundSq : |alpha - (n : ℝ)| ^ 2 ≤ eta ^ 2 := by
    have havg : 2 * |alpha - (n : ℝ)| ^ 2 ≤
        Probability.avg (fun x ↦ translatedEvenLatticeDistance alpha (F x) ^ 2) +
          Probability.avg (fun x ↦ translatedEvenLatticeDistance (-alpha) (F x) ^ 2) := by
      calc
        2 * |alpha - (n : ℝ)| ^ 2 =
            Probability.avg (fun _x : X ↦ 2 * |alpha - (n : ℝ)| ^ 2) := by
          rw [Probability.avg_const]
        _ ≤ Probability.avg (fun x ↦ translatedEvenLatticeDistance alpha (F x) ^ 2 +
            translatedEvenLatticeDistance (-alpha) (F x) ^ 2) := by
          apply Probability.avg_le_avg
          intro x
          exact two_mul_abs_sub_round_sq_le_translatedDistance_sq_add_sq alpha (F x)
        _ = Probability.avg (fun x ↦ translatedEvenLatticeDistance alpha (F x) ^ 2) +
            Probability.avg (fun x ↦ translatedEvenLatticeDistance (-alpha) (F x) ^ 2) := by
          rw [Probability.avg_add]
    dsimp [n] at havg ⊢
    nlinarith
  have hpointwise : ∀ x,
      parityLatticeDistance theta (F x) ^ 2 ≤
        2 * translatedEvenLatticeDistance alpha (F x) ^ 2 +
          2 * |alpha - (n : ℝ)| ^ 2 := by
    intro x
    have hdist := parityLatticeDistance_le_translatedDistance_add_abs_sub_int
      alpha n theta htheta (F x)
    have hparityNonneg : 0 ≤ parityLatticeDistance theta (F x) :=
      Metric.infDist_nonneg
    have htranslatedNonneg : 0 ≤ translatedEvenLatticeDistance alpha (F x) :=
      Metric.infDist_nonneg
    have habsNonneg : 0 ≤ |alpha - (n : ℝ)| := abs_nonneg _
    nlinarith [sq_nonneg
      (translatedEvenLatticeDistance alpha (F x) - |alpha - (n : ℝ)|)]
  calc
    Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤
        Probability.avg (fun x ↦ 2 * translatedEvenLatticeDistance alpha (F x) ^ 2 +
          2 * |alpha - (n : ℝ)| ^ 2) := Probability.avg_le_avg hpointwise
    _ = 2 * Probability.avg (fun x ↦ translatedEvenLatticeDistance alpha (F x) ^ 2) +
        2 * |alpha - (n : ℝ)| ^ 2 := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
    _ ≤ 4 * eta ^ 2 := by nlinarith

/-- If the average over `α × β` of `f a b` is at most `c`, then some fiber `a` has average over `b`
at most `c`. -/
theorem exists_avg_le_of_avg_prod_le {alpha beta : Type*}
    [Fintype alpha] [Fintype beta] [Nonempty alpha] [Nonempty beta]
    (f : alpha → beta → ℝ) (c : ℝ)
    (h : Probability.avg (fun pair : alpha × beta ↦ f pair.1 pair.2) ≤ c) :
    ∃ a : alpha, Probability.avg (fun b ↦ f a b) ≤ c := by
  rw [Probability.avg_prod_eq_avg_avg] at h
  by_contra hnone
  push Not at hnone
  let fiberAvg : alpha → ℝ := fun a ↦ Probability.avg (fun b ↦ f a b)
  have hneg : Probability.avg (fun a ↦ -fiberAvg a) < -c := by
    apply Probability.avg_lt_of_forall_lt
    intro a
    dsimp [fiberAvg]
    linarith [hnone a]
  have hnegEq : Probability.avg (fun a ↦ -fiberAvg a) = -Probability.avg fiberAvg := by
    rw [show (fun a ↦ -fiberAvg a) = fun a ↦ (-1) * fiberAvg a by
      funext a
      ring]
    rw [Probability.avg_mul_left]
    ring
  rw [hnegEq] at hneg
  exact (not_lt_of_ge h) (by simpa [fiberAvg] using (show c < Probability.avg fiberAvg by linarith))

/-- Translating both the point and the lattice identifies a translated even lattice with
the even parity lattice. -/
theorem parityLatticeDistance_zero_add_eq_translatedEvenLatticeDistance_neg
    (g r : ℝ) :
    parityLatticeDistance 0 (r + g) = translatedEvenLatticeDistance (-g) r := by
  have htranslate : Isometry (fun x : ℝ ↦ x + g) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Real.dist_eq]
  have himage : (fun x : ℝ ↦ x + g) '' translatedEvenLattice (-g) =
      parityLattice 0 := by
    ext x
    constructor
    · rintro ⟨y, ⟨k, hk⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [hk]
      simp
    · rintro ⟨k, hk⟩
      refine ⟨-g + 2 * (k : ℝ), ?_, ?_⟩
      · exact ⟨k, rfl⟩
      · rw [hk]
        simp
  unfold parityLatticeDistance translatedEvenLatticeDistance
  rw [← himage]
  exact Metric.infDist_image htranslate

/-- If `F(x) + G(y)` is within mean squared distance `η²` of the even lattice over independent `x`
and `y`, then for some translate `α` the function `F` is within mean squared distance `η²` of
`α + 2ℤ`. The translate is `-G y` for a suitable fiber `y`. -/
theorem exists_translated_close_of_independent_sum_close
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      parityLatticeDistance 0 (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    ∃ translate : ℝ,
      Probability.avg (fun x ↦ translatedEvenLatticeDistance translate (F x) ^ 2) ≤
        eta ^ 2 := by
  obtain ⟨y, hy⟩ := exists_avg_le_of_avg_prod_le
    (fun y x ↦ parityLatticeDistance 0 (F x + G y) ^ 2) (eta ^ 2) (by
      have havgEq := Probability.avg_equiv (Equiv.prodComm beta alpha)
        (fun pair : alpha × beta ↦
          parityLatticeDistance 0 (F pair.1 + G pair.2) ^ 2)
      change Probability.avg (fun pair : beta × alpha ↦
        parityLatticeDistance 0 (F pair.2 + G pair.1) ^ 2) = _ at havgEq
      rw [havgEq]
      exact hSum)
  refine ⟨-G y, ?_⟩
  have heq : (fun x ↦ translatedEvenLatticeDistance (-G y) (F x) ^ 2) =
      fun x ↦ parityLatticeDistance 0 (F x + G y) ^ 2 := by
    funext x
    rw [parityLatticeDistance_zero_add_eq_translatedEvenLatticeDistance_neg]
  rw [heq]
  exact hy

/-- Step 1 for one summand of an independent sum: if `F` is antisymmetric and `F(x) + G(y)` is
within mean squared distance `η²` of the even lattice, then `F` is within mean squared distance
`4η²` of some parity lattice. -/
theorem exists_parityPhase_of_antisymmetric_independent_sum_close
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (hantisymmetric : ∀ x, F (tau x) = -F x)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      parityLatticeDistance 0 (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    ∃ theta : F2,
      Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤ 4 * eta ^ 2 := by
  obtain ⟨translate, htranslate⟩ :=
    exists_translated_close_of_independent_sum_close F G eta hSum
  exact exists_parityPhase_of_antisymmetric_translated_close
    tau F translate eta hantisymmetric htranslate

/-- Steps 1 and 2 of the phase-type lemma. Let `0 ≤ η ≤ 1/20`, let `F` and `G` be antisymmetric,
and let `F(x) + G(y)` be within mean squared distance `η²` of the even lattice over independent
`x, y`. Then there is one parity `θ` such that both `F` and `G` are within mean squared distance
`4η²` of the parity lattice of `θ`. -/
theorem exists_commonParityPhase_of_antisymmetric_independent_sum_close
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hantisymmetricF : ∀ x, F (tau x) = -F x)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      parityLatticeDistance 0 (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    ∃ theta : F2,
      Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤ 4 * eta ^ 2 ∧
      Probability.avg (fun y ↦ parityLatticeDistance theta (G y) ^ 2) ≤ 4 * eta ^ 2 := by
  obtain ⟨thetaF, hthetaF⟩ :=
    exists_parityPhase_of_antisymmetric_independent_sum_close
      tau F G eta hantisymmetricF hSum
  have hSumComm : Probability.avg (fun pair : beta × alpha ↦
      parityLatticeDistance 0 (G pair.1 + F pair.2) ^ 2) ≤ eta ^ 2 := by
    rw [← Probability.avg_equiv (Equiv.prodComm alpha beta)
      (fun pair : beta × alpha ↦
        parityLatticeDistance 0 (G pair.1 + F pair.2) ^ 2)]
    simpa [add_comm] using hSum
  obtain ⟨thetaG, hthetaG⟩ :=
    exists_parityPhase_of_antisymmetric_independent_sum_close
      sigma G F eta hantisymmetricG hSumComm
  have hphase : thetaF = thetaG := parityPhases_eq_of_independent_sum_close
    F G thetaF thetaG eta heta hetaSmall hthetaF hthetaG hSum
  refine ⟨thetaF, hthetaF, ?_⟩
  rw [hphase]
  exact hthetaG

end
end Grassmann.BilinearForms
