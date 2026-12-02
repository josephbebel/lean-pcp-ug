import Grassmann.Pseudorandom.FinePartition.Step1.GammaBarReadout
import Grassmann.Pseudorandom.Basis26.FourthRow.KernelBasis

/-!
# The Step-1 `GammaBar` readout vanishes on the A₉-free part of the kernel

This file belongs to §5.5 and §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The `GammaBar` coordinates are the `u_{Γ̄}`
coordinates, the pure-left variables `u` that are not pivots `u_i, i ∈ Γ`, of the family A₁₂.
The fourth-row kernel after Lemma A.2 is the part of the `M₄` coefficient space left after
removing the seven Lemma A.2 blocks `A₁, …, A₇`; it is spanned by the families `A₈, …, A₁₃`.

`Grassmann.Pseudorandom.FinePartition.Step1.GammaBarReadout` proves that
`FinePartition.Step1.step1GammaBarKernelReadout` kills four of the five
parts of this kernel basis, `Basis26.FourthKernelBasis.fourthKernelBasis`:

* **A₈**  (`Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))`), by TR18-006 §5.5 Step 1;
* **A₁₀** (`Sum.inl (Sum.inl (Sum.inr o))`), by TR18-006 §5.5 Step 1;
* **A₁₁** (`Sum.inl (Sum.inr o)`), by TR18-006 §5.5 Step 3;
* **A₁₂/A₁₃** (`Sum.inr s`), the pure-left pullback basis, on which the readout vanishes.

Only the **A₉** part (`Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))`, i.e.
`B_s = {q_j + σ(p_{Δ[s+1:m]}) + σ(v,u)}`) survives, as in TR18-006,
which handles it by the `(p_{Δ_s}, q_{Δ_s})` Cauchy–Schwarz.

This file combines those four vanishings into the statement used by the
`GammaBar` clearing of the `M₄` term of equation (30) (the proof that, after the `z_{Ψ₇b}`
average, the `M₄` square does not depend on `u_{Γ̄}`): a fourth-row kernel vector whose
A₉ coordinates vanish has vanishing Step-1 `GammaBar` readout
(`step1GammaBarKernelReadout_eq_zero_of_a9_repr_eq_zero`).
-/

noncomputable section

namespace Grassmann.Pseudorandom



namespace FinePartition.Step1

open FinePartition.A11.ResidualGraph
open Grassmann.Pseudorandom.FinePartition.A11.FinalPureLeftBasis Boolean

/-- **A₁₁, one row at a time.**  `step1GammaBarKernelReadout_a11LiftMap_eq_zero`
is stated for an arbitrary linear combination of the A₁₁ row lifts; this is its
specialisation to a single lift, which is the shape the kernel-basis expansion
below needs. -/
theorem step1GammaBarKernelReadout_fineA11_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (o : H.omega2) :
    step1GammaBarKernelReadout A H gammaBar
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o)) = 0 := by
  classical
  have h := step1GammaBarKernelReadout_a11LiftMap_eq_zero A H gammaBar
    (Finsupp.single o (1 : F2))
  rwa [a11LiftMap, Finsupp.linearCombination_single, one_smul] at h

/-- **A₁₂/A₁₃, at one basis vector.**  The residual branch of the kernel basis
is the A₁₂/A₁₃ pure-left pullback basis, on which the Step-1 readout vanishes. -/
theorem step1GammaBarKernelReadout_pureLeftResidual_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (s : FinePartition.PureLeftPullback.PureLeftPullbackIndex A (hPairDis := hPairDis)) :
    step1GammaBarKernelReadout A H gammaBar
        (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
          (hPairDis := hPairDis) s) = 0 :=
  step1GammaBarKernelReadout_fourthAfterPQ_eq_zero A H gammaBar
    (FinePartition.PureLeftPullback.pureLeftPullbackBasis A s)

/-- **The Step-1 `GammaBar` readout at one kernel basis vector.**

It vanishes at every basis vector except the A₉ ones. -/
theorem step1GammaBarKernelReadout_fourthKernelBasis_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (index : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H)
    (hindex : ∀ t : H.deltaTail,
      index ≠ (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))) :
        Basis26.FourthKernelBasis.FourthKernelBasisIndex A H)) :
    step1GammaBarKernelReadout A H gammaBar
        (Basis26.FourthKernelBasis.fourthKernelBasis A H index) = 0 := by
  classical
  match index with
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl d))) =>
      rw [Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
      exact step1GammaBarKernelReadout_a8_eq_zero A H gammaBar d
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr t))) =>
      exact absurd rfl (hindex t)
  | Sum.inl (Sum.inl (Sum.inr o)) =>
      rw [Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
      exact step1GammaBarKernelReadout_a10_eq_zero A H gammaBar o
  | Sum.inl (Sum.inr o) =>
      rw [Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
      exact step1GammaBarKernelReadout_fineA11_eq_zero A H gammaBar o
  | Sum.inr s =>
      rw [Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual]
      exact step1GammaBarKernelReadout_pureLeftResidual_eq_zero A H gammaBar s

/-- **The geometric core of the `GammaBar` clearing for the `M₄` term of equation (30).**

A fourth-row kernel vector (after Lemma A.2) whose A₉ (`B_s`) kernel-basis coordinates
all vanish has vanishing Step-1 normalised final `GammaBar` readout.

This is TR18-006 §5.5 after Steps 1 and 3: the `u`-variables have been
absorbed into the pivot `p`-variables (A₈, A₁₀) and the residual A₁₁ pure-left
content into `Γ` (Step 3), so the only remaining `u` in the fourth-row
kernel sits on `A₉ = B_2 ∪ … ∪ B_m`. -/
theorem step1GammaBarKernelReadout_eq_zero_of_a9_repr_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (ha9 : ∀ t : H.deltaTail,
      (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr x
          (Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))) = 0) :
    step1GammaBarKernelReadout A H gammaBar x = 0 := by
  classical
  conv_lhs =>
    rw [← (Basis26.FourthKernelBasis.fourthKernelBasis A H).linearCombination_repr x]
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply]
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero ?_
  intro index _
  by_cases hcase : ∃ t : H.deltaTail,
      index = (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))) :
        Basis26.FourthKernelBasis.FourthKernelBasisIndex A H)
  · obtain ⟨t, rfl⟩ := hcase
    rw [ha9 t, zero_smul]
  · have hne : ∀ t : H.deltaTail,
        index ≠ (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))) :
          Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) := by
      intro t ht
      exact hcase ⟨t, ht⟩
    have hzero := step1GammaBarKernelReadout_fourthKernelBasis_eq_zero
      A H gammaBar index hne
    simp only [Function.comp_apply, hzero, smul_zero]

end FinePartition.Step1

end Grassmann.Pseudorandom
