import UniqueGames.ConstantRegime.Coordinates.Active.MomentBounds

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.LabelCoeffParseval

Pointwise complex Parseval for the paper-coordinate active coefficient family.

For fixed `x,z`, the active discrete paper block at coordinate `k` is exactly the character
expansion of the complex active-label coefficient family. Averaging its squared norm over the
active label therefore recovers the corrected complex active mass

`V(x,z) = ∑ₐ ‖cₐ(x,z)‖²`.

This identifies the second-moment quantity used in the product-space `L³/L²` comparison.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem longCodePaperCoordinateDiscreteBlockC_update_eq_sum_activeCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (a : LongCodeValue q) :
    longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
      (Function.update x k a) z
      =
    ∑ b : LongCodeValue q,
      longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
        ZMod.stdAddChar (N := q) (b * a) := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d)
  let T : LongCodePoint q R → ℂ := fun β =>
    longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z
  have hterm :
      ∀ β : LongCodePoint q R,
        β k ≠ 0 →
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a)))
          =
        T β * ZMod.stdAddChar (N := q) (β k * a) := by
    intro β hk
    have hprod :
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j =>
            longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a))
        =
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjne : j ≠ k := by
        have hjgt : k.1 < j.1 := (Finset.mem_filter.mp hj).2
        intro hEq
        simp [hEq] at hjgt
      simp [longCodePaperDiscreteFactor, Function.update, hjne]
    unfold T longCodePaperCoordinateRestCoeffC
    rw [hprod]
    simp [longCodePaperDiscreteFactor, Function.update]
    ring
  calc
    longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
        (Function.update x k a) z =
      Finset.sum S (fun β => T β * ZMod.stdAddChar (N := q) (β k * a)) := by
        unfold longCodePaperCoordinateDiscreteBlockC S
        refine Finset.sum_congr rfl ?_
        intro β hβ
        exact hterm β (Finset.mem_filter.mp hβ).2.1
    _ = Finset.sum Finset.univ (fun b : LongCodeValue q =>
      Finset.sum S (fun β =>
        if β k = b then
          T β * ZMod.stdAddChar (N := q) (b * a)
        else
          0)) := by
            calc
              Finset.sum S (fun β => T β * ZMod.stdAddChar (N := q) (β k * a)) =
              Finset.sum S (fun β =>
                Finset.sum Finset.univ (fun b : LongCodeValue q =>
                  if β k = b then
                    T β * ZMod.stdAddChar (N := q) (b * a)
                  else
                    0)) := by
                      refine Finset.sum_congr rfl ?_
                      intro β hβ
                      simp
              _ = _ := by
                    rw [Finset.sum_comm]
    _ = Finset.sum Finset.univ (fun b : LongCodeValue q =>
      longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
        ZMod.stdAddChar (N := q) (b * a)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          by_cases hb0 : b = 0
          · have hsum0 :
              Finset.sum S (fun β =>
                if β k = b then
                  T β * ZMod.stdAddChar (N := q) (b * a)
                else
                  0) =
              0 := by
                refine Finset.sum_eq_zero ?_
                intro β hβ
                have hk : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
                simp [hb0, hk]
            simpa [longCodePaperCoordinateActiveCoeffC, hb0] using hsum0
          · have hfilter :
              S.filter (fun β : LongCodePoint q R => β k = b)
                =
              Finset.univ.filter
                (fun β : LongCodePoint q R => β k = b ∧ longCodeDegree (q := q) β ≤ d) := by
                  ext β
                  constructor
                  · intro hβ
                    rcases Finset.mem_filter.mp hβ with ⟨hβS, hk⟩
                    rcases Finset.mem_filter.mp hβS with ⟨_, hcond⟩
                    rcases hcond with ⟨hk0, hdeg⟩
                    exact Finset.mem_filter.mpr ⟨by simp, hk, hdeg⟩
                  · intro hβ
                    rcases Finset.mem_filter.mp hβ with ⟨_, hcond⟩
                    rcases hcond with ⟨hk, hdeg⟩
                    refine Finset.mem_filter.mpr ?_
                    refine ⟨?_, hk⟩
                    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
                    refine ⟨?_, hdeg⟩
                    rw [hk]
                    exact hb0
            calc
              Finset.sum S (fun β =>
                  if β k = b then
                    T β * ZMod.stdAddChar (N := q) (b * a)
                  else
                    0) =
              Finset.sum (S.filter (fun β : LongCodePoint q R => β k = b))
                (fun β => T β * ZMod.stdAddChar (N := q) (b * a)) := by
                    rw [← Finset.sum_filter]
              _ =
              Finset.sum
                (Finset.univ.filter
                  (fun β : LongCodePoint q R => β k = b ∧ longCodeDegree (q := q) β ≤ d))
                (fun β => T β * ZMod.stdAddChar (N := q) (b * a)) := by
                    rw [hfilter]
              _ =
              (Finset.sum
                (Finset.univ.filter
                  (fun β : LongCodePoint q R => β k = b ∧ longCodeDegree (q := q) β ≤ d))
                T) *
                ZMod.stdAddChar (N := q) (b * a) := by
                    rw [Finset.sum_mul]
              _ =
              longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
                ZMod.stdAddChar (N := q) (b * a) := by
                    simp [longCodePaperCoordinateActiveCoeffC, hb0, T,
                      longCodePaperCoordinateGaussianLabelCoeffC]

theorem avg_normSq_longCodePaperCoordinateDiscreteBlockC_update_eq_activeLabelNormSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      Complex.normSq
        (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
          (Function.update x k a) z))
      =
    longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
        Complex.normSq
          (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
            (Function.update x k a) z))
      =
    Probability.avg (fun a : LongCodeValue q =>
      Complex.normSq
        (∑ b : LongCodeValue q,
          longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
            ZMod.stdAddChar (N := q) (b * a))) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [longCodePaperCoordinateDiscreteBlockC_update_eq_sum_activeCoeffC
            (q := q) (R := R) γ d k h x z a]
    _ =
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b) := by
          exact avg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq
            (q := q)
            (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z)
    _ =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq
        (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z) := by
          exact sum_normSq_longCodePaperCoordinateActiveCoeffC_eq_sum_normSq
            (q := q) (R := R) γ d k h x z
    _ =
    longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x z := by
          rfl

end

end UniqueGames.ConstantRegime
