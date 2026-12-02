import Grassmann.Pseudorandom.Eq30.Third.OmegaFinalBatches
import Grassmann.Pseudorandom.Lemma72.RoleSupport.PaperRolesNormalFormEquiv
import Grassmann.Pseudorandom.Average.AdditiveReindexing

/-!
# Lemma 7.2: removing the `Ω` copy from the third-row private average

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), which bounds Term₁ of equation (30), the term pairing
the Fourier coefficients read through `M₁` with those read through `M₃`. The static outer
coordinates of basis (26) split (`termOneStaticOuterEquiv`) into a block common to both
factors and two *private* blocks, each read by only one factor and therefore averaged inside it:
`firstPrivate = (r(1) \ r(3), v, p_Ω)` for `M₁` and `thirdPrivate = (w, q_Ω)` for `M₃`. Here
`p_Ω` and `q_Ω` are the `P` and `Q` copies of the static `Ω₁ ∪ Ω₂` coordinates (the Lemma A.3
indices of §5.4).

The module `Grassmann.Pseudorandom.Eq30.Third.OmegaFinalBatches` expresses the `M₃` private
`P`/`Q` sum law in the final static batch coordinates (the static coordinates grouped into the
batches averaged in one Cauchy–Schwarz step of (30)). This file transports it along
`termOneStaticOuterEquiv`:

* `thirdSquareFinal_termOneOuter_privatePQ_sum` shows that the coefficient square depends on the
  `Ω` copy in `firstPrivate` and the copy in `thirdPrivate` only through their sum.
* `avg_thirdPrivate_thirdSquareFinal_clear_firstOmega` removes the first copy by translation in
  the uniform `thirdPrivate` average.

`MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate` combines this with
vanishing on the remaining `r(1) \ r(3)` and `v` blocks to show that the average does not depend on
`firstPrivate` at all. The last section explains why the `r(1) \ r(3)` block must be empty for
this.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- Adding the `Ω` part of the `M₁`-private block to the `M₃`-private block is a translation of
the `M₃`-private coordinates. -/
theorem MainTheorem.Eq30.termOneThirdPrivate_omega_translate
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V]
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) :
    Sum.elim (fun i => third (Sum.inl i))
        (fun o => first (Sum.inr o) + third (Sum.inr o)) =
      (Sum.elim 0 (fun o => first (Sum.inr o)) :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) + third := by
  funext i
  rcases i with i | i
  · simp
  · simp

/-- The final-coordinate `M₃` coefficient square reads the duplicated `Ω` block only through the
sum of its `P` copy (inside `firstPrivate`) and its `Q` copy (inside `thirdPrivate`). -/
theorem MainTheorem.Eq30.thirdSquareFinal_termOneOuter_privatePQ_sum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (delta : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
        data hnormal B F shared residual
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), third)) gammaBar delta =
      MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
        data hnormal B F shared residual
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, Sum.elim (fun i => first (Sum.inl i)) 0),
            Sum.elim (fun i => third (Sum.inl i))
              (fun o => first (Sum.inr o) + third (Sum.inr o))))
        gammaBar delta := by
  have key := MainTheorem.Eq30.thirdSplitRowFourierCoeff_finalBatches_privatePQ_sum
    data hnormal B hB F
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
      ((common, first), third))
    (fun o => first (Sum.inr (MainTheorem.Eq30.termOneOmegaIndexEquiv data o)))
    (fun o => third (Sum.inr (MainTheorem.Eq30.termOneOmegaIndexEquiv data o)))
    gammaBar 0 0 delta
    (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
      (Eq29.PaperFrequency.termOneK3SourceOfRoles
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
        ({ Q := 0, N := 0, P := 0, T := 0 } :
          Eq29.ClearedFrequency.TermOneLeft V
            data.source.a7Rank data.source.delta1Count
            data.source.sharedA2.n5 data.source.sharedA2.n6)
        ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)))
  simp only [Pi.zero_apply, zero_add] at key
  unfold MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
  exact congrArg (fun x : ℝ => x ^ 2) key

/-- After averaging uniformly over the `M₃`-private block, the `Ω` part of the `M₁`-private block
is a translation of it and drops out: the average does not change when that part is set to zero.

The `r(1) \ r(3)` and `v` parts of `firstPrivate` are treated in
`MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate`. -/
theorem MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_clear_firstOmega
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (firstPrivate : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :
    Probability.avg (fun thirdPrivate :
        MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, firstPrivate), thirdPrivate))
              gammaBar deltaQ))) =
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      Sum.elim (fun i => firstPrivate (Sum.inl i)) 0),
                    thirdPrivate))
                gammaBar deltaQ))) := by
  classical
  set G : (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) → ℝ :=
    fun t =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, Sum.elim (fun i => firstPrivate (Sum.inl i)) 0), t))
              gammaBar deltaQ)) with hG
  have hpoint : ∀ thirdPrivate :
      MainTheorem.Eq30.TermOneThirdPrivateIndex data → V,
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, firstPrivate), thirdPrivate))
              gammaBar deltaQ)) =
        G ((Sum.elim 0 (fun o => firstPrivate (Sum.inr o)) :
              MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) +
            thirdPrivate) := by
    intro thirdPrivate
    rw [hG]
    simp only
    rw [← MainTheorem.Eq30.termOneThirdPrivate_omega_translate data V
      firstPrivate thirdPrivate]
    refine congrArg Probability.avg (funext fun deltaQ => ?_)
    refine congrArg Probability.avg (funext fun gammaBar => ?_)
    refine Finset.sum_congr rfl (fun residual _ => ?_)
    exact MainTheorem.Eq30.thirdSquareFinal_termOneOuter_privatePQ_sum
      data hnormal B hB F shared residual common firstPrivate thirdPrivate
      gammaBar deltaQ
  rw [congrArg Probability.avg (funext hpoint), avg_add_left_eq_avg]

/-!
## Why the `r(1) \ r(3)` block has to be empty

`MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_indep_firstPrivate` needs row three to ignore
the two remaining `M₁`-private outer blocks, `r(1) \ r(3)` and `v`. For the `v` block this holds
because `Basis26.isThirdRowVariable` is false on the `v` variables, so the span induction of
`Basis26.Source.basis26ThirdRowPsi_eq_zero` applies. For the `r(1) \ r(3)` block it holds only
because the block is empty for a `Basis26.NormalForm A` (`Basis26.NormalForm.r13_eq_zero`). For
general `NormalForm.Blocks` data with `n2 > 0`, row three does read that block.

Every `M₃`-side vanishing statement of this kind reduces, as
`MainTheorem.Eq30.thirdRow_psi_coordinate_eq_zero` does, to a claim of the form

```text
∀ z ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace,
  (basis26 …).repr z ⟨static index⟩ = 0.
```

For a static index in the `rRows` block (the removed rows `r` of §5.1, common to exactly three
of the matrices) this claim is false:

1. `MainTheorem.Eq30.termOneFirstPrivateOuterCoord` places the `M₁`-private
   `Fin data.HN.carriers.r13` summand in the `rRows` slot of `CleanKStaticCoreIndex`, and the
   field `rRows_eq` of `Basis26.Source.countsMatch` identifies the size of that slot with
   `Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)`. So the
   `rRows` static block is the first-three-intersection kernel block of `NormalForm.ambientBasis`.
2. `NormalForm.Assembly.generatedFactorFirstThreeIntersection A` is `(Q₀ ⊓ Q₁) ⊓ Q₂`, where
   `Qₛ = (generatedFactorRowSpace A s).map mkQ`; in particular it is contained in `Q₂`.
3. The kernel-block atoms of `NormalForm.ambientBasis` are `NormalForm.ambientLift` values, that
   is, arbitrary `mkQ`-preimages of a basis of that intersection. A preimage of an element of
   `Q₂` lies in `generatedFactorRowSpace A 2 ⊔ generatedFactorFourwiseIntersection A`, and
   `generatedFactorFourwiseIntersection A = RS₀ ⊓ RS₁ ⊓ RS₂ ⊓ RS₃ ≤ RS₂`
   (`NormalForm.Assembly.generatedFactorRowSpace A 2 =
   (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace`). So every ambient basis atom of the
   `rRows` block lies in the row space of `M₃`.
4. `extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel` (used in
   `basis26ThirdRowPsi_eq_zero`) shows that the coordinate changes of §5.5 (the Lemma A.2 and
   Lemma A.3 changes, the Step 2 split of `A₇` and the Step 3 split of `A₁₁`) leave the kernel
   blocks unchanged, so the basis-(26) coordinate of such an atom at its own `rRows` index is
   `1`, not `0`.

Hence `M₃` reads the whole `rRows` block, including the `n2 = carriers.r13` sub-block, whenever
`carriers.r13 > 0`. The formula `AmbientBlocks.r3 = n0+n1+n3` does not exclude `n2` from matrix
three: `n0, …, n3` are parameters of `NormalForm.AmbientBlocks.ofGeometricRenaming` constrained
only by `n0+n1+n2+n3 = finrank(firstThreeIntersection)`, and `AmbientBlocks.r3` enters only the
field `NormalForm.RowCoordinates.thirdRowEquiv`, which describes the `M₃` row index set and says
nothing about the ambient coordinate block.
-/

end Grassmann.Pseudorandom
