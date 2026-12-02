import UniqueGames.ConstantRegime.CompressedQary.Local.CrossDecoder

/-!
# Exact sampled expansion of local cross acceptance

This file records the finite two-query expectation hidden inside
`localQuotientCrossAcceptance`: it is exactly the average over a left query and a noisy right
query of the transported equality indicator.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Local cross acceptance as an explicit noisy two-query equality expectation. -/
theorem localQuotientCrossAcceptance_eq_avg_kernel_eqIndicator
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R) :
    localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1 =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            if t0 x = localQuotientTransportTable (q := q) ιA θ t1 y
              then (1 : ℝ) else 0) := by
  classical
  unfold localQuotientCrossAcceptance longCodeInner longCodeNoise
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun x : LongCodePoint q R =>
          longCodeFiber t0 a x *
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y *
          ∑ a : LongCodeValue q,
            longCodeFiber t0 a x *
              longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y) := by
        rw [sum_avg_eq_avg_sum]
        apply avg_congr
        intro x
        calc
          ∑ a : LongCodeValue q,
              longCodeFiber t0 a x *
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y *
                    longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y
            =
          ∑ a : LongCodeValue q,
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                (longCodeFiber t0 a x *
                  longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _hy
              ring
          _ =
          ∑ y : LongCodePoint q R,
            ∑ a : LongCodeValue q,
              longCodeKernel (q := q) (R := R) ρ x y *
                (longCodeFiber t0 a x *
                  longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y) := by
              rw [Finset.sum_comm]
          _ =
          ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y *
              ∑ a : LongCodeValue q,
                longCodeFiber t0 a x *
                  longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y := by
              apply Finset.sum_congr rfl
              intro y _hy
              rw [Finset.mul_sum]
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y *
          if t0 x = localQuotientTransportTable (q := q) ιA θ t1 y
            then (1 : ℝ) else 0) := by
        apply avg_congr
        intro x
        apply Finset.sum_congr rfl
        intro y _hy
        rw [longCodeEqIndicator_eq_sum_crossFibers
          (q := q) (R := R) t0 (localQuotientTransportTable (q := q) ιA θ t1) x y]

end

end UniqueGames.ConstantRegime
