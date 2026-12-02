import Grassmann.Pseudorandom.Eq30.SignedBatchBound.Psi7bRolePostTerm

/-!
# The first absolute value and the post-Delta mass

For equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). The five-batch average of the role sum of
`MainTheorem.Eq30.paperRoleCoefficientProduct` is bounded, after the first absolute value and the
paper's Cauchy–Schwarz steps over `Psi7b` and the private `Delta` batches, by the average over the
outer and `GammaBar` batches of the role sum of `MainTheorem.Eq30.paperRolePostDeltaTerm`. The
file also proves the finite Fourier-inversion identities used to sum out a frequency block
(`sum_fourierCoeff_eq_apply_zero`, `sum_fourierCoeff_sumElim_right`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The first absolute value in equation (30), followed by the paper's Cauchy–Schwarz steps over
`Psi7b` and the private `Delta` batches: the absolute value of the five-batch average of
`∑ paper, paperRoleCoefficientProduct … paper` is at most the average over `outer` and
`gammaBarValues` of `∑ paper, paperRolePostDeltaTerm … paper`. -/
theorem MainTheorem.Eq30.abs_avg_paperRoleCoefficientProduct_le_postDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    |Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              ∑ paper : Eq29.PaperFrequency.Product V
                  data.source.sharedA2.n1 data.source.sharedA2.n2
                  data.source.sharedA2.n3 data.source.sharedA2.n4
                  data.source.sharedA2.n5 data.source.sharedA2.n6
                  data.source.a7Rank data.source.a7ComplementCount
                  data.source.delta1Count,
                MainTheorem.Eq30.paperRoleCoefficientProduct
                  data hnormal B F rows outer gammaBarValues psiValues
                  deltaP deltaQ paper)))))| ≤
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.paperRolePostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) := by
  classical
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun outer => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun gammaBarValues => ?_)
  calc
    |Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              MainTheorem.Eq30.paperRoleCoefficientProduct
                data hnormal B F rows outer gammaBarValues psiValues
                deltaP deltaQ paper)))| ≤
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              ∑ paper : Eq29.PaperFrequency.Product V
                  data.source.sharedA2.n1 data.source.sharedA2.n2
                  data.source.sharedA2.n3 data.source.sharedA2.n4
                  data.source.sharedA2.n5 data.source.sharedA2.n6
                  data.source.a7Rank data.source.a7ComplementCount
                  data.source.delta1Count,
                |MainTheorem.Eq30.paperRoleCoefficientProduct
                  data hnormal B F rows outer gammaBarValues psiValues
                  deltaP deltaQ paper|))) := by
      refine (Probability.abs_avg_le_avg_abs _).trans
        (Probability.avg_le_avg fun psiValues => ?_)
      refine (Probability.abs_avg_le_avg_abs _).trans
        (Probability.avg_le_avg fun deltaP => ?_)
      refine (Probability.abs_avg_le_avg_abs _).trans
        (Probability.avg_le_avg fun deltaQ => ?_)
      exact Finset.abs_sum_le_sum_abs (G := ℝ) _ _
    _ ≤ Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.paperRolePostPsiTerm
              data hnormal B F rows outer gammaBarValues deltaP deltaQ
              paper)) := by
      rw [Probability.avg_avg_comm]
      apply Probability.avg_le_avg
      intro deltaP
      rw [Probability.avg_avg_comm]
      apply Probability.avg_le_avg
      intro deltaQ
      rw [Probability.avg_sum_comm]
      exact Finset.sum_le_sum fun paper _ =>
        MainTheorem.Eq30.avg_abs_paperRoleCoefficientProduct_le_postPsi
          data hnormal B hB F rows hrows outer gammaBarValues deltaP deltaQ
          paper
    _ = ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperRolePostPsiTerm
              data hnormal B F rows outer gammaBarValues deltaP deltaQ
              paper)) := by
      apply Eq.trans
      · apply congrArg Probability.avg
        funext deltaP
        exact Probability.avg_sum_comm _
      · exact Probability.avg_sum_comm _
    _ ≤ ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        MainTheorem.Eq30.paperRolePostDeltaTerm
          data hnormal B F rows outer gammaBarValues paper := by
      exact Finset.sum_le_sum fun paper _ =>
        MainTheorem.Eq30.avg_paperRolePostPsiTerm_le_postDelta
          data hnormal B hB F rows hrows outer gammaBarValues paper

/-- The same bound with the absolute value taken role by role: the five-batch average of
`∑ paper, |paperRoleCoefficientProduct … paper|` is at most the average over `outer` and
`gammaBarValues` of `∑ paper, paperRolePostDeltaTerm … paper`. Each role term is bounded by
`MainTheorem.Eq30.avg_paperRolePostPsiTerm_le_postDelta`. -/
theorem MainTheorem.Eq30.paperRoleAbsoluteSum_le_postDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              ∑ paper : Eq29.PaperFrequency.Product V
                  data.source.sharedA2.n1 data.source.sharedA2.n2
                  data.source.sharedA2.n3 data.source.sharedA2.n4
                  data.source.sharedA2.n5 data.source.sharedA2.n6
                  data.source.a7Rank data.source.a7ComplementCount
                  data.source.delta1Count,
                |MainTheorem.Eq30.paperRoleCoefficientProduct
                  data hnormal B F rows outer gammaBarValues psiValues
                  deltaP deltaQ paper|))))) ≤
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.paperRolePostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) := by
  classical
  apply Probability.avg_le_avg
  intro outer
  apply Probability.avg_le_avg
  intro gammaBarValues
  calc
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              |MainTheorem.Eq30.paperRoleCoefficientProduct
                data hnormal B F rows outer gammaBarValues psiValues
                deltaP deltaQ paper|))) ≤
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              MainTheorem.Eq30.paperRolePostPsiTerm
                data hnormal B F rows outer gammaBarValues deltaP deltaQ
                paper)) := by
      rw [Probability.avg_avg_comm]
      apply Probability.avg_le_avg
      intro deltaP
      rw [Probability.avg_avg_comm]
      apply Probability.avg_le_avg
      intro deltaQ
      rw [Probability.avg_sum_comm]
      exact Finset.sum_le_sum fun paper _ =>
        MainTheorem.Eq30.avg_abs_paperRoleCoefficientProduct_le_postPsi
          data hnormal B hB F rows hrows outer gammaBarValues deltaP deltaQ
          paper
    _ = ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperRolePostPsiTerm
              data hnormal B F rows outer gammaBarValues deltaP deltaQ
              paper)) := by
      apply Eq.trans
      · apply congrArg Probability.avg
        funext deltaP
        exact Probability.avg_sum_comm _
      · exact Probability.avg_sum_comm _
    _ ≤ ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        MainTheorem.Eq30.paperRolePostDeltaTerm
          data hnormal B F rows outer gammaBarValues paper := by
      exact Finset.sum_le_sum fun paper _ =>
        MainTheorem.Eq30.avg_paperRolePostPsiTerm_le_postDelta
          data hnormal B hB F rows hrows outer gammaBarValues paper

universe u

/-- Summing all Fourier coefficients of a function recovers its value at the
zero vertex.  This is finite Fourier inversion evaluated at the zero tuple. -/
theorem sum_fourierCoeff_eq_apply_zero {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) :
    (∑ T : ι → V, fourierCoeff B F T) = F (fun _ => (0 : V)) := by
  classical
  have hinv := congrFun (hCharacterCombination_fourierCoeff_eq B hB F)
    (fun _ : ι => (0 : V))
  rw [← hinv]
  unfold hCharacterCombination
  refine Finset.sum_congr rfl ?_
  intro T _
  have hchar : hCharacter B T (fun _ : ι => (0 : V)) = 1 := by
    unfold hCharacter
    refine Finset.prod_eq_one ?_
    intro i _
    simp [walsh]
  rw [hchar, mul_one]

/-- Summing the Fourier coefficient of `G` at `Sum.elim k fs` over the whole right frequency
block `fs` gives the Fourier coefficient at `k` of `G` restricted to the zero right source. The
`Fintype` and `DecidableEq` instances on `L ⊕ S` are parameters, so the identity applies with
whatever instances the caller has on the coefficient split index. -/
theorem sum_fourierCoeff_sumElim_right {L S : Type u} {V : Type v}
    [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    [Fintype (L ⊕ S)] [DecidableEq (L ⊕ S)]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (L ⊕ S) V → ℝ) (k : L → V) :
    (∑ fs : S → V, fourierCoeff B G (Sum.elim k fs)) =
      fourierCoeff B
        (fun u : HVertex L V => G (Sum.elim u (fun _ => (0 : V)))) k := by
  classical
  obtain rfl := Subsingleton.elim (instFintypeSum L S) ‹Fintype (L ⊕ S)›
  obtain rfl := Subsingleton.elim
    (instDecidableEqSum : DecidableEq (L ⊕ S)) ‹DecidableEq (L ⊕ S)›
  have hstep : ∀ fs : S → V,
      fourierCoeff B G (Sum.elim k fs) =
        fourierCoeff B
          (fun u : HVertex L V =>
            fourierCoeff B (fun v : HVertex S V => G (Sum.elim u v)) fs) k :=
    fun fs => (partialFourierCoeff_fourierCoeff B G k fs).symm
  rw [Finset.sum_congr rfl (fun fs _ => hstep fs)]
  rw [← fourierCoeff_sum B
    (fun (fs : S → V) (u : HVertex L V) =>
      fourierCoeff B (fun v : HVertex S V => G (Sum.elim u v)) fs) k]
  refine congrArg (fun H => fourierCoeff B H k) ?_
  funext u
  exact sum_fourierCoeff_eq_apply_zero B hB
    (fun v : HVertex S V => G (Sum.elim u v))

/-- The tuple action of the left-summand restriction map extends a tuple by
zero on the right summand. -/
theorem tupleLinearMapAction_funLeft_inl {L S : Type*}
    [Fintype L] [DecidableEq L] [DecidableEq (L ⊕ S)]
    {V : Type v} [AddCommMonoid V] [Module F2 V] (u : HVertex L V) :
    tupleLinearMapAction
        (LinearMap.funLeft F2 F2 (fun k : L => (Sum.inl k : L ⊕ S))) u =
      Sum.elim u (fun _ : S => (0 : V)) := by
  classical
  funext c
  rcases c with j | s
  · show frequencyCombination u
      (LinearMap.funLeft F2 F2 (fun k : L => (Sum.inl k : L ⊕ S))
        (Pi.single (Sum.inl j) 1)) = u j
    have harg :
        (LinearMap.funLeft F2 F2 (fun k : L => (Sum.inl k : L ⊕ S))
          (Pi.single (Sum.inl j) (1 : F2))) = Pi.single j (1 : F2) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp [LinearMap.funLeft_apply]
      · rw [LinearMap.funLeft_apply]
        rw [Pi.single_eq_of_ne (by simpa using hk)]
        rw [Pi.single_eq_of_ne hk]
    rw [harg, frequencyCombination_piSingle]
  · show frequencyCombination u
      (LinearMap.funLeft F2 F2 (fun k : L => (Sum.inl k : L ⊕ S))
        (Pi.single (Sum.inr s) 1)) = 0
    have harg :
        (LinearMap.funLeft F2 F2 (fun k : L => (Sum.inl k : L ⊕ S))
          (Pi.single (Sum.inr s) (1 : F2))) = 0 := by
      funext k
      rw [LinearMap.funLeft_apply]
      rw [Pi.single_eq_of_ne (by simp)]
      rfl
    rw [harg]
    exact map_zero (Fintype.linearCombination F2 u)


end Grassmann.Pseudorandom
