import Invariance.Mossel.LongCode.OverlapQary
import UniqueGames.InfluenceList.FiberwiseProductInvariance
import Gaussian.Borell.J.Basic

/-!
# Mossel's low-influence Gaussian bound for long codes

This file states the two-function Gaussian bound of Mossel, *Gaussian bounds for noise correlation
of functions* (with the Borell input of Mossel, O'Donnell and Oleszkiewicz), as the
`Prop`-valued structure `ProductInfluenceGaussianBoundQary`, in the form used by long-code
soundness arguments. The statement uses the library's definitions of `q`-ary long-code noise,
the uniform inner product, low-degree influence, and Borell's function `J` (`borellJ`). The rest
of the file derives the fiberwise bound for influence partitions from it.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators
open UniqueGames

noncomputable section

/--
Mossel's product-influence Gaussian bound for `q`-ary long-code functions, at noise rate `ρ`.

The proposition asserts: for every `ε > 0` there are a degree cutoff `L` and an overlap threshold
`κ > 0` such that, for every `R` and permutation `π` of `Fin R`, all `[0,1]`-valued `f, g` whose
low-degree product influence `longCodeFiberInfluenceProductOverlap L π f g` is at most `κ` satisfy
`⟨f, T_ρ (g ∘ π)⟩ ≤ J(E f, E g, ρ) + ε`. This is the upper bound of Theorem 6.3 of Mossel's
paper for `q`-ary long-code noise, with the influence condition replaced by a summed product of
low-degree influences, in the spirit of the relaxed two-function condition
`max_i min(Inf_i f, Inf_i g) ≤ τ` of Proposition 1.15. It is a strong universal claim, and the
results below take it as a hypothesis.
-/
structure ProductInfluenceGaussianBoundQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ L : ℕ, ∃ κ : ℝ, 0 < κ ∧
        ∀ {R : ℕ} [NeZero R],
          ∀ (π : Equiv.Perm (Fin R)) (f g : LongCodeRealFunc q R),
            (∀ x, 0 ≤ f x) →
            (∀ x, f x ≤ 1) →
            (∀ x, 0 ≤ g x) →
            (∀ x, g x ≤ 1) →
            longCodeFiberInfluenceProductOverlap
              (q := q) (R := R) L π f g ≤ κ →
            longCodeInner (q := q) (R := R) f
                (longCodeNoise (q := q) (R := R) ρ
                  (longCodePermuteRealFunc (q := q) (R := R) π g))
              ≤
            borellJ (longCodeMean f) (longCodeMean g) ρ + ε

/--
Each same-answer fiber product overlap is bounded by the partition-level score overlap
`longCodeInfluenceScoreOverlap`.
-/
theorem longCodeFiberInfluenceProductOverlap_le_scoreOverlap
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) (a : LongCodeValue q) :
    longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π (h0 a) (h1 a)
      ≤
    longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 := by
  have hsingle :
      longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π (h0 a) (h1 a)
        ≤
      ∑ b : LongCodeValue q,
        longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π (h0 b) (h1 b) := by
    exact Finset.single_le_sum
      (fun b _hb =>
        longCodeFiberInfluenceProductOverlap_nonneg (q := q) (R := R) L π (h0 b) (h1 b))
      (Finset.mem_univ a)
  exact hsingle.trans
    (sum_longCodeFiberInfluenceProductOverlap_le_scoreOverlap
      (q := q) (R := R) L π h0 h1)

/--
Given `ProductInfluenceGaussianBoundQary q ρ`, a small partition-level score overlap gives the
Borell `J` bound on every same-answer fiber of two nonnegative influence partitions summing to
one.
-/
theorem exists_fiberwise_gaussian_bound_of_scoreOverlap
    {q : ℕ} [NeZero q] {ρ ε : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hε : 0 < ε) :
    ∃ L : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R)) {h0 h1 : LongCodeInfluencePartition q R},
          LongCodeInfluencePartitionNonneg h0 →
          LongCodeInfluencePartitionNonneg h1 →
          LongCodeInfluencePartitionSumsToOne h0 →
          LongCodeInfluencePartitionSumsToOne h1 →
          longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 ≤ κ →
          ∀ a : LongCodeValue q,
            longCodeInner (q := q) (R := R) (h0 a)
                (longCodeNoise (q := q) (R := R) ρ
                  (longCodePermuteRealFunc (q := q) (R := R) π (h1 a)))
              ≤
            borellJ (longCodeMean (h0 a)) (longCodeMean (h1 a)) ρ + ε := by
  rcases H.bound hε with ⟨L, κ, hκ, hbound⟩
  refine ⟨L, κ, hκ, ?_⟩
  intro R _instR π h0 h1 h0non h1non h0sum h1sum hoverlap a
  exact hbound π (h0 a) (h1 a)
    (fun x => h0non a x)
    (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
    (fun x => h1non a x)
    (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
    ((longCodeFiberInfluenceProductOverlap_le_scoreOverlap
        (q := q) (R := R) L π h0 h1 a).trans hoverlap)

end

end Invariance.Mossel
