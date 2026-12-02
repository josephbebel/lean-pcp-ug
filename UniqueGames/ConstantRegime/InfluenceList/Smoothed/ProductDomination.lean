import UniqueGames.LongCodeMOO.Smoothed.SmoothingIdentity
import UniqueGames.LongCodeMOO.Smoothed.InfluenceTail
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic
import Gaussian.Borell.J.ProductDomination

/-!
# UniqueGames.ConstantRegime.InfluenceList.Smoothed.ProductDomination

The product-domination step for the smoothed two-function route.

After rewriting `<f, T_rho g>` as
`<T_lam f, T_rhoPrime T_lam g>`, the smoothed endpoints are still
`[0,1]`-valued.  Product domination for regularized Borell `J` then reduces
the original product statistic to a regularized `J`-replacement estimate.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

open scoped BigOperators

/-- Correlated finite average of the regularized Borell comparison function. -/
def longCodeCorrelatedBorellJRegularizedAvg
    {q R : ℕ} [NeZero q]
    (kernelRho jRho δ : ℝ)
    (F G : LongCodeRealFunc q R) : ℝ :=
  Probability.avg fun x : LongCodePoint q R =>
    ∑ y : LongCodePoint q R,
      longCodeKernel (q := q) (R := R) kernelRho x y *
        borellJRegularized jRho δ (F x) (G y)

/--
Regularized product domination under the finite long-code correlated kernel.

This is the finite form of
`E[F(X)G(Y)] ≤ E[J_{rho,δ}(F(X),G(Y))] + 3δ`.
-/
theorem longCodeInner_le_correlatedBorellJRegularizedAvg_add_three_delta
    {q R : ℕ} [NeZero q]
    {kernelRho jRho δ : ℝ}
    (hkernel0 : 0 ≤ kernelRho) (hkernel1 : kernelRho ≤ 1)
    (hjRho : 0 < jRho ∧ jRho < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) :
    longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) kernelRho G)
      ≤
    longCodeCorrelatedBorellJRegularizedAvg
      (q := q) (R := R) kernelRho jRho δ F G + 3 * δ := by
  classical
  let Javg : LongCodePoint q R → ℝ := fun x =>
    ∑ y : LongCodePoint q R,
      longCodeKernel (q := q) (R := R) kernelRho x y *
        borellJRegularized jRho δ (F x) (G y)
  have hpoint :
      ∀ x : LongCodePoint q R,
        F x * longCodeNoise (q := q) (R := R) kernelRho G x
          ≤ Javg x + 3 * δ := by
    intro x
    have hsum :
        ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) kernelRho x y *
              (borellJRegularized jRho δ (F x) (G y) + 3 * δ)
          =
        Javg x + 3 * δ := by
      calc
        ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) kernelRho x y *
              (borellJRegularized jRho δ (F x) (G y) + 3 * δ)
            =
          Javg x +
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) kernelRho x y * (3 * δ) := by
            simp [Javg, mul_add, Finset.sum_add_distrib]
        _ = Javg x +
            (∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) kernelRho x y) * (3 * δ) := by
            rw [Finset.sum_mul]
        _ = Javg x + 3 * δ := by
            rw [sum_longCodeKernel_eq_one (q := q) (R := R) kernelRho x]
            ring
    calc
      F x * longCodeNoise (q := q) (R := R) kernelRho G x
          =
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) kernelRho x y * (F x * G y) := by
          unfold longCodeNoise
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro y _hy
          ring
      _ ≤
        ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) kernelRho x y *
              (borellJRegularized jRho δ (F x) (G y) + 3 * δ) := by
          refine Finset.sum_le_sum ?_
          intro y _hy
          exact mul_le_mul_of_nonneg_left
            (mul_le_borellJRegularized_add_three_delta
              (x := F x) (y := G y) (ρ := jRho) (δ := δ)
              (hF x) (hG y) hjRho hδ)
            (longCodeKernel_nonneg (q := q) (R := R) hkernel0 hkernel1 x y)
      _ = Javg x + 3 * δ := hsum
  have havg :
      Probability.avg (fun x : LongCodePoint q R =>
        F x * longCodeNoise (q := q) (R := R) kernelRho G x)
        ≤ Probability.avg (fun x : LongCodePoint q R => Javg x + 3 * δ) :=
    Probability.avg_le_of_pointwise _ _ hpoint
  have havg_add :
      Probability.avg (fun x : LongCodePoint q R => Javg x + 3 * δ)
        = Probability.avg Javg + 3 * δ := by
    unfold Probability.avg
    rw [Finset.sum_add_distrib]
    have hcard : (Fintype.card (LongCodePoint q R) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero)
    have hq_ne : (q : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_neZero q))
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard, hq_ne]
  calc
    longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) kernelRho G)
        =
      Probability.avg (fun x : LongCodePoint q R =>
        F x * longCodeNoise (q := q) (R := R) kernelRho G x) := by
        rfl
    _ ≤ Probability.avg (fun x : LongCodePoint q R => Javg x + 3 * δ) := havg
    _ = longCodeCorrelatedBorellJRegularizedAvg
        (q := q) (R := R) kernelRho jRho δ F G + 3 * δ := by
        rw [havg_add]
        rfl

/--
After the exact smoothing identity, the original noisy inner product is bounded
by the correlated regularized Borell average of the two smoothed endpoints.
-/
theorem longCodeInner_le_correlatedBorellJRegularizedAvg_smoothed_add_three_delta
    {q R : ℕ} [NeZero q]
    {rho rhoPrime lam δ : ℝ}
    (hrho : rho = rhoPrime * lam ^ 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hrhoPrime : 0 < rhoPrime ∧ rhoPrime < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g)
      ≤
    longCodeCorrelatedBorellJRegularizedAvg
        (q := q) (R := R) rhoPrime rhoPrime δ
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam g) +
      3 * δ := by
  rw [longCodeInner_smoothing_identity (q := q) (R := R) hrho f g]
  exact longCodeInner_le_correlatedBorellJRegularizedAvg_add_three_delta
    (q := q) (R := R)
    (kernelRho := rhoPrime) (jRho := rhoPrime) (δ := δ)
    (le_of_lt hrhoPrime.1) (le_of_lt hrhoPrime.2)
    hrhoPrime hδ
    (longCodeNoise (q := q) (R := R) lam f)
    (longCodeNoise (q := q) (R := R) lam g)
    (fun x =>
      longCodeNoise_mem_unitInterval_of_unitInterval
        (q := q) (R := R) hlam0 hlam1 hf0 hf1 x)
    (fun x =>
      longCodeNoise_mem_unitInterval_of_unitInterval
        (q := q) (R := R) hlam0 hlam1 hg0 hg1 x)

end

end UniqueGames.ConstantRegime
