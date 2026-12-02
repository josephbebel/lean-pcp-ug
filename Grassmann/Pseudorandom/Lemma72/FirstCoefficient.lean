import Grassmann.Pseudorandom.Lemma72.FirstSourceAction
import Grassmann.Pseudorandom.Lemma72.OuterSplit
import Grassmann.Pseudorandom.Lemma72.QtSeparation

/-!
# The first-row coefficient at a fixed static assignment

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30). The fixed-static
first-row (`M₁ = A 0`, Lean row `0`) prefix coefficient `termOneD1FixedStaticRolePrefixCoeff` is
the `M₁` live Fourier coefficient (in the live variables, which §7 Fourier-expands) at the
equation-(29) role frequency `termOneD1RoleLiveShift` (`fixedStaticFirstCoefficient_eq_liveCoeff`).
With this, `avg_Qt_sum_left_genuineFirstCoefficient_sq_le_final` bounds the averaged square of
that coefficient by the Lemma 3.20 bound `lemma320FinalBound`. Here `Qt` is the block of static
coordinates private to `M₁` (`r(1) \ r(3)`, `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, `v`, `Γ̄`), the averaged
`t`-block of Lemma 3.20. The file also contains the block reindexings
`termOneM1FinalPrivateBatchEquivQt` and `termOneM1QtIndexEquiv` of the private first-row
variables used to state these results.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The equivalence between the three private first-row batches (`TermOneFirstPrivateIndex`, the
final `Δ_{[2:m]}` batch and the final `Γ̄` batch) and tuples indexed by the `Qt` block
`Fin (r13 + deltaTail + omega1 + omega2 + v + gammaBar)`, with the blocks in the paper's order
`r(1) \ r(3)`, `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, `v`, `Γ̄`.

It only reorders blocks and casts their sizes. It is not the readout equivalence
`MainTheorem.Eq30.m1FinalPrivateReadoutEquiv` of these values through the first row, which may
differ from it by a triangular correction in the `Γ̄` block. -/
noncomputable def MainTheorem.Eq30.termOneM1FinalPrivateBatchEquivQt
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    (((MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
        MainTheorem.Eq30.FinalStaticDelta data V) ×
      MainTheorem.Eq30.FinalStaticGammaBar data V) ≃
    HVertex
      (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)) V := by
  let pack :
      (((MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
          MainTheorem.Eq30.FinalStaticDelta data V) ×
        MainTheorem.Eq30.FinalStaticGammaBar data V) ≃
      (FirstInputQtIndex data.HN.carriers.r13 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2
        data.HN.carriers.v data.HN.carriers.gammaBar → V) := {
    toFun := fun values q =>
      match q with
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) =>
          values.1.1 (Sum.inl (Sum.inl i))
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
          values.1.2 (Fin.cast data.countsMatch.deltaTail_eq i)
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
          values.1.1 (Sum.inr (Sum.inl i))
      | Sum.inl (Sum.inl (Sum.inr i)) =>
          values.1.1 (Sum.inr (Sum.inr i))
      | Sum.inl (Sum.inr i) =>
          values.1.1 (Sum.inl (Sum.inr i))
      | Sum.inr i =>
          values.2 (Fin.cast data.countsMatch.gammaBar_eq i)
    invFun := fun values =>
      ((fun i =>
          match i with
          | Sum.inl (Sum.inl j) =>
              values (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))
          | Sum.inl (Sum.inr j) =>
              values (Sum.inl (Sum.inr j))
          | Sum.inr (Sum.inl j) =>
              values (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))
          | Sum.inr (Sum.inr j) =>
              values (Sum.inl (Sum.inl (Sum.inr j))),
        fun i =>
          values (Sum.inl (Sum.inl (Sum.inl (Sum.inl
            (Sum.inr (Fin.cast data.countsMatch.deltaTail_eq.symm i))))))),
        fun i =>
          values (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq.symm i)))
    left_inv := by
      rintro ⟨⟨first, delta⟩, gammaBar⟩
      apply Prod.ext
      · apply Prod.ext
        · funext i
          rcases i with (i | i) | (i | i) <;> rfl
        · funext i
          simp
      · funext i
        simp
    right_inv := by
      intro values
      funext q
      rcases q with ((((q | q) | q) | q) | q) | q <;> simp }
  exact pack.trans
    (Equiv.arrowCongr firstInputQtEquiv (Equiv.refl V))

/-- Averaging over the three private first-row batches is averaging over the `Qt`-indexed tuple,
along `termOneM1FinalPrivateBatchEquivQt` (an instance of `avg_comp_equiv`). -/
theorem MainTheorem.Eq30.avg_avg_avg_comp_termOneM1FinalPrivateBatchEquivQt
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V]
    [AddCommGroup V]
    (f : HVertex
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar)) V → ℝ) :
    Probability.avg (fun first :
        MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun delta : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          f (MainTheorem.Eq30.termOneM1FinalPrivateBatchEquivQt data V
            ((first, delta), gammaBar))))) =
      Probability.avg f := by
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  exact avg_comp_equiv
    (MainTheorem.Eq30.termOneM1FinalPrivateBatchEquivQt data V) f

/-- The reindexing of the first-row `Qt` blocks that replaces the leading block of size `n2` by
the block of size `r13` (equal by `r13_eq_n2`) and keeps the other blocks. -/
noncomputable def MainTheorem.Eq30.termOneM1QtIndexEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar ≃
      FirstInputQtIndex data.HN.carriers.r13 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar := by
  let e0 := Equiv.sumCongr
    (finCongr data.HN.carriers.r13_eq_n2.symm)
    (Equiv.refl (Fin data.HN.carriers.deltaTail))
  let e1 := Equiv.sumCongr e0
    (Equiv.refl (Fin data.HN.carriers.omega1))
  let e2 := Equiv.sumCongr e1
    (Equiv.refl (Fin data.HN.carriers.omega2))
  let e3 := Equiv.sumCongr e2
    (Equiv.refl (Fin data.HN.carriers.v))
  exact Equiv.sumCongr e3 (Equiv.refl (Fin data.HN.carriers.gammaBar))

/-- `termOneM1QtIndexEquiv` followed by `firstInputQtEquiv` is the contiguous static-tail index
`termOneD1QtTailIndex`. -/
theorem MainTheorem.Eq30.termOneM1QtIndexEquiv_tailIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : FirstInputQtIndex data.HN.carriers.n2
      data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    firstInputQtEquiv
        (MainTheorem.Eq30.termOneM1QtIndexEquiv data q) =
      data.termOneD1QtTailIndex q := by
  apply Fin.ext
  rcases q with ((((q | q) | q) | q) | q) | q <;>
    simp [MainTheorem.Eq30.termOneM1QtIndexEquiv,
      Basis26.NormalForm.termOneD1QtTailEquiv, firstInputQtOffset,
      data.HN.carriers.r13_eq_n2]

/-- The fixed-static first-row prefix coefficient at the role `(shared, left)` equals the Fourier
coefficient of the `M₁` (row-`0`) split row factor, in the live variables, at the role frequency
`termOneD1RoleLiveShift data (shared, left)`. -/
theorem fixedStaticFirstCoefficient_eq_liveCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5
        data.HN.carriers.phi6) :
    termOneD1FixedStaticRolePrefixCoeff data B F static (shared, left) =
      fourierCoeff B
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 0 static live)
        (termOneD1RoleLiveShift data (shared, left)) := by
  classical
  let zeroResidual :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  let sourceFrequency :=
    termOneK1SourceOfRoles data shared left zeroResidual
  let K1 : FullRowRankMap
      (MainTheorem.Eq30.FirstLiveSource data) (termOneD1LiveIndex data) :=
    ⟨eq29ClearedK1Map data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1,
      by
        intro x y hxy
        funext source
        have hx := dualFrequencyAction_eq29ClearedK1Map_target
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 x source
        have hy := dualFrequencyAction_eq29ClearedK1Map_target
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 y source
        rw [dualFrequencyAction_eq_linearMap_apply] at hx hy
        exact hx.symm.trans ((congrFun hxy _).trans hy)⟩
  have hrow :
      (fun live : HVertex (termOneD1LiveIndex data) V =>
        termOneD1CommonAmbientSplitRowFactor data F 0 static live) =
        fun live =>
          MainTheorem.Eq30.firstRestrictedFactor data F static
            (tupleLinearMapAction (K1 :
              (MainTheorem.Eq30.FirstLiveSource data → F2) →ₗ[F2]
                (termOneD1LiveIndex data → F2)) live) := by
    funext live
    exact MainTheorem.Eq30.firstRowFactor_eq_cleanPullback
      data hb F static live
  have hlive :
      termOneD1RoleLiveShift data (shared, left) =
        dualFrequencyAction (K1 :
          (MainTheorem.Eq30.FirstLiveSource data → F2) →ₗ[F2]
            (termOneD1LiveIndex data → F2)) sourceFrequency := by
    unfold termOneD1RoleLiveShift sourceFrequency zeroResidual K1
    exact termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map
      data shared left
        ({ Z := 0, B := 0 } :
          Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
            data.HN.carriers.sigma4)
  rw [hrow, hlive]
  rw [fourierCoeff_tupleLinearMapAction_fullRowRank B K1
    (MainTheorem.Eq30.firstRestrictedFactor data F static) sourceFrequency]
  let roleValues : TermOneD1FirstRoleIndex data → V :=
    Fin.append (termOneSharedTail shared) (termOneLeftTail left)
  let e := termOneD1FirstRoleIndexEquiv data
  have hfrequency :
      (fun source => roleValues (e source)) = sourceFrequency := by
    funext source
    have hread := termOne_roleTail_firstRowK1TailOffset
      data shared left zeroResidual source
    have heval : (e source).val = termOneFirstRowK1TailOffset source := by
      simp [e, termOneD1FirstRoleIndexEquiv]
    have hindex : e source =
        ⟨termOneFirstRowK1TailOffset source,
          by
            have := termOneFirstRowK1TailOffset_lt_total source
            omega⟩ := by
      apply Fin.ext
      exact heval
    rw [hindex]
    simpa [roleValues, sourceFrequency, termOneSharedTail, termOneLeftTail]
      using hread
  unfold termOneD1FixedStaticRolePrefixCoeff
  unfold prefixFourierCoefficientFunction
  calc
    fourierCoeff B
        (fun y => theorem213ZoomLevelTable F idx
          (finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append (termOneD1StaticSourceLayout data static).1.1
              (Fin.append
                (termOneD1StaticSourceLayout data static).1.2 y))))
        roleValues =
      fourierCoeff B
        (fun roleAssignment =>
          MainTheorem.Eq30.firstRestrictedFactor data F static
            (fun source => roleAssignment (e source)))
        roleValues := by
          apply congrArg (fun G => fourierCoeff B G roleValues)
          funext roleAssignment
          exact (firstRestrictedFactor_roleIndex
            data F static roleAssignment).symm
    _ = fourierCoeff B
        (MainTheorem.Eq30.firstRestrictedFactor data F static)
        (fun source => roleValues (e source)) := by
          exact fourierCoeff_comp_indexEquiv B
            (MainTheorem.Eq30.firstRestrictedFactor data F static)
            e roleValues
    _ = fourierCoeff B
        (MainTheorem.Eq30.firstRestrictedFactor data F static)
        sourceFrequency := by rw [hfrequency]

/-- The first-row bound of Lemma 7.2. Let `F` be `0/1`-valued, basis invariant and
`HPseudorandom F idx.1 eps`, with `idx.1 < l` and `B` orthogonal. For a fixed prefix value `a`,
shared frequency `shared` and kernel coordinate `kernel`, the average over the `Qt` values of
the sum over left frequencies of the squared `M₁` live Fourier coefficient at
`termOneD1RoleLiveShift data (shared, left)` is at most
`lemma320FinalBound idx.1 (termOneDim … * l) eps`.

By `fixedStaticFirstCoefficient_eq_liveCoeff` the left side is the averaged square of the
fixed-static prefix coefficient, which does not depend on `kernel`
(`avg_Qt_sum_left_fixedStaticRolePrefixCoeff_kernelEquiv_symm_sq`); this is the
prefix-parametrized mass of Lemma 3.20, which `termOneD1PrefixFirstFactor_le_final` bounds; the
bound is uniform in `a`, `shared` and `kernel`. -/
theorem avg_Qt_sum_left_genuineFirstCoefficient_sq_le_final
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) {eps : ℝ}
    (hpr : HPseudorandom F idx.1 eps) (hidx : idx.1 < l)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (kernel : TermOneD1StaticPrefixTailKernel (V := V) data hb) :
    Probability.avg
        (fun Qt : HVertex
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
          ∑ left :
              Eq29.ClearedFrequency.TermOneLeft V
                data.HN.carriers.psi7a data.HN.carriers.delta1
                data.HN.carriers.phi5 data.HN.carriers.phi6,
            (fourierCoeff B
              (fun live : HVertex (termOneD1LiveIndex data) V =>
                termOneD1CommonAmbientSplitRowFactor data F 0
                  ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
                    ((a, Qt), kernel)) live)
              (termOneD1RoleLiveShift data (shared, left))) ^ 2) ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5
          data.HN.carriers.phi6 * l) eps := by
  simp_rw [← fixedStaticFirstCoefficient_eq_liveCoeff
    data hb B F]
  rw [avg_Qt_sum_left_fixedStaticRolePrefixCoeff_kernelEquiv_symm_sq
    data hb B F a shared kernel]
  exact termOneD1PrefixFirstFactor_le_final
    data B hB F hBasis h01 hpr hidx a shared

end Grassmann.Pseudorandom
