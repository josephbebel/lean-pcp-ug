import Grassmann.Pseudorandom.Lemma73.HoistedTermTwo
import Grassmann.Pseudorandom.Eq30.StaticBatch.TransportLinear
import Grassmann.Pseudorandom.Basis26.FourthRow.SourceLayout

/-!
# Lemma 7.3 of Khot–Minzer–Safra: additivity of the fourth-row outer split

Part of the formalization of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). This file is the fourth-row analogue of
`Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation`, used by `termTwoHoistedChartFiber`
(module `Grassmann.Pseudorandom.Eq30.TermTwo`). It proves:

* the additivity of the Lemma 7.3 outer split (`termTwoStaticOuterEquiv_symm_zero`,
  `termTwoStaticOuterEquiv_add'`, `termTwoStaticOuterEquiv_symm_add'`);
* the static assignment `m4FinalPrivateSemanticStatic` determined by the `M₄`-private
  variables alone, and its additivity;
* the splitting `semanticStaticOfFinalBatches_common_add_m4Private` of the static assignment
  into a key part and a private part;
* the description `paperTermTwoK4SourceOfRoles_eq_roleTail` of the `K₄` source slots as the
  Term 2 role tail.

None of this uses the geometry of the fourth row: it is the additivity of the regrouping of
outer coordinates together with `semanticStaticOfFinalBatches_add`, as for the first row. The
fourth-row private readout itself is in `Grassmann.Pseudorandom.Lemma73.PrivateSupport`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The batch of variables averaged only inside the `M₄` factor of Lemma 7.3: the
`M₄`-private outer block, the `Delta` batch and the `Psi` batch. It is definitionally equal to
`FourWiseCorrelation.Equation30.TermTwoFourthHoistedPrivateBatch`. The first-row analogue is
`MainTheorem.Eq30.FinalM1PrivateBatch`. -/
abbrev MainTheorem.Eq30.FinalM4PrivateBatch
    (data : Basis26.NormalForm A) (V : Type v) :=
  ((MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V) ×
      MainTheorem.Eq30.FinalStaticDelta data V) ×
    MainTheorem.Eq30.FinalStaticPsi data V

/-- The inverse of the Lemma 7.3 outer split sends the zero pair to the zero outer
assignment. The first-row analogue is `termOneStaticOuterEquiv_symm_zero`. -/
theorem MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_zero
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, 0) = 0 := by
  rw [Equiv.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · funext i
    rcases i with (((i | i) | i) | i) | (i | i) <;> rfl
  · funext i
    rcases i with (i | i) | (i | i) <;> rfl

/-- The Lemma 7.3 outer split is additive. Proved componentwise, as
`termOneStaticOuterEquiv_add'`. -/
theorem MainTheorem.Eq30.termTwoStaticOuterEquiv_add'
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (a b : MainTheorem.Eq30.FinalStaticOuter data V) :
    MainTheorem.Eq30.termTwoStaticOuterEquiv data V (a + b) =
      MainTheorem.Eq30.termTwoStaticOuterEquiv data V a +
        MainTheorem.Eq30.termTwoStaticOuterEquiv data V b := by
  refine Prod.ext ?_ ?_
  · funext i
    rcases i with (((i | i) | i) | i) | (i | i) <;> rfl
  · funext i
    rcases i with (i | i) | (i | i) <;> rfl

/-- The inverse of the Lemma 7.3 outer split is additive. -/
theorem MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_add'
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (a b : (MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) ×
      (MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)) :
    (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (a + b) =
      (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm a +
        (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm b := by
  apply (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).injective
  rw [Equiv.apply_symm_apply,
    MainTheorem.Eq30.termTwoStaticOuterEquiv_add' data V,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The static assignment at row 4 determined by the `M₄`-private variables alone.

The Lemma 7.3 key, the `GammaBar` batch and `Delta_P` are all zero; the only nonzero
variables are the `M₄`-private outer block `(r(4)∖r(2), u_Γ, p_Ω)`, the `Delta_Q` batch and
`Psi7b`. These are the three batches that `termTwoFourthBatchCoeffSquare` passes to
`MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff`.

The first-row analogue is `MainTheorem.Eq30.m1FinalPrivateSemanticStatic`. -/
noncomputable def MainTheorem.Eq30.m4FinalPrivateSemanticStatic
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (values : MainTheorem.Eq30.FinalM4PrivateBatch data V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  MainTheorem.Eq30.semanticStaticOfFinalBatches data V
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, values.1.1))
    0 values.2 0 values.1.2

/-- `m4FinalPrivateSemanticStatic` is additive in the batch; this linearity is used for the
fourth-row private readout. -/
theorem MainTheorem.Eq30.m4FinalPrivateSemanticStatic_add
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (u w : MainTheorem.Eq30.FinalM4PrivateBatch data V) :
    MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V (u + w) =
      MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V u +
        MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V w := by
  unfold MainTheorem.Eq30.m4FinalPrivateSemanticStatic
  have houter :
      (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, (u + w).1.1) =
        (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, u.1.1) +
          (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, w.1.1) := by
    rw [← MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_add' data V]
    congr 1
    refine Prod.ext ?_ rfl
    simp
  rw [houter]
  simpa using
    MainTheorem.Eq30.semanticStaticOfFinalBatches_add data V
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, u.1.1))
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, w.1.1))
      0 0 u.2 w.2 0 0 u.1.2 w.1.2

/-- The static assignment of the full outer batch `(common, private4)` together with
`Delta_Q` and `Psi7b` is the sum of the assignment of the key `common` alone and
`m4FinalPrivateSemanticStatic` of the private part.

The `M₄` conditional square is taken at the full static assignment, while the fourth-row
private readout (`m4FinalPrivateStaticShift`) covers only the private part. Since the static
assignment enters the coefficient only through a character, this splitting lets the private
readout be applied at a fixed key.

The first-row analogue is `semanticStaticOfFinalBatches_common_add_m1Private`. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_common_add_m4Private
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (private4 : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4))
        0 psiValues 0 deltaQ =
      MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
            (common, 0)) 0 0 0 0 +
        MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V
          ((private4, deltaQ), psiValues) := by
  unfold MainTheorem.Eq30.m4FinalPrivateSemanticStatic
  have houter :
      (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4) =
        (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (common, 0) +
          (MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
            (0, private4) := by
    rw [← MainTheorem.Eq30.termTwoStaticOuterEquiv_symm_add' data V]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  rw [houter]
  simpa using
    MainTheorem.Eq30.semanticStaticOfFinalBatches_add data V
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (common, 0))
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (0, private4))
      0 0 0 psiValues 0 0 0 deltaQ

/-! ## The `K₄` role tail -/

/-- The paper's eight `K₄` source slots, read at a `K₄` slot `k`, are the Term 2 role tail
`[W Z P Q][Y B T N]` read at the tail offset `termTwoFourthRowK4TailOffset k`, for any residual
role. Over `F₂` the `S`/`D`/`X` translates in the paper's `K₄` source cancel; this is the
frequency-side statement behind `Eq29.PaperFrequency.termTwoK4SourceOfRoles_residual_irrel`.

The tail index is given as an explicit `j` with `hj : j = termTwoFourthRowK4TailOffset k`,
as in the first-row analogue `MainTheorem.Eq30.paperTermOneK1SourceOfRoles_eq_roleTail`. -/
theorem MainTheorem.Eq30.paperTermTwoK4SourceOfRoles_eq_roleTail
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1)
    (residual :
      Eq29.PaperFrequency.TermTwoResidual V d0Right psi7a delta1)
    (k : Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1)
    (j : Fin ((sigma1 + sigma3 + phi5 + psi7a) +
      (sigma2 + sigma4 + phi6 + delta1)))
    (hj : (j : ℕ) = termTwoFourthRowK4TailOffset k) :
    Eq29.PaperFrequency.termTwoK4SourceOfRoles shared left residual k =
      Fin.append (termTwoSharedTail shared) (termTwoLeftTail left) j := by
  have hidx : j = termTwoFourthRowK4TailIndex k := by
    apply Fin.ext
    rw [hj, termTwoFourthRowK4TailIndex_val]
  subst hidx
  rcases k with (((((i | i) | i) | i) | i) | i) | (i | i) <;>
    simp [termTwoFourthRowK4TailIndex,
      Eq29.PaperFrequency.termTwoK4SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermTwoRoles,
      eq29ClearedK4SourceOf,
      Eq29.PaperFrequency.ofProduct, termTwoSharedTail, termTwoLeftTail]

end Grassmann.Pseudorandom
