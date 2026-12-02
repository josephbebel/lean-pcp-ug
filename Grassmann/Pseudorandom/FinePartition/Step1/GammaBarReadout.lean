import Grassmann.Pseudorandom.FinePartition.Step1.PPivotShear
import Grassmann.Pseudorandom.FinePartition.Step3.GammaBarKernelReadout

/-!
# The final `GammaBar` readout in the Step-1 normalised ambient

The module `Grassmann.Pseudorandom.FinePartition.Step1.PPivotShear` realises Step 1 of §5.5 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), as an automorphism `Φ = id + N` of the form-(18) coefficient space, acting by
`p_i ↦ p_i + σ_i(u)`. This file reads the post-A.2 fourth-row kernel (the `M₄` coefficient
vectors left after removing the seven Lemma A.2 blocks `A₁, …, A₇`, spanned by `A₈, …, A₁₃`)
through that shear and proves the four vanishings needed to clear the `GammaBar` coordinates
(the `u_{Γ̄}` coordinates: pure-left variables that are not A₁₂ pivots) in equation (30).

## Why the final basis does not have to be rebuilt

`Φ` adds only pure-left (`u`) content and reads only the core-`p` block, so it
changes no core `(p,q)` coordinate. Concretely
`FinePartition.Step1.step1PureLeftProjOnFourthA2Kernel` differs from
`FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel` by
`step1PCorrection ∘ (core-p readout)`, and that correction vanishes on

* the whole A₁₂/A₁₃ residual `FinePartition.FourthRowRank.fourthAfterPQ`
  (its core `(p,q)` readout is zero by definition), and
* every A₁₁ row (`TriangularPartition.a11_fst`).

These are the two inputs from which
`FinePartition.A11.ResidualGraph.InitialGammaRange`,
`FinePartition.A11.ResidualGraph.residualProjection`,
`absorbedCount`/`retainedCount`, `finalGammaSpan` and `finalPureLeftBasis` are
built, so the Step-1 shear leaves the final `Gamma`/`GammaBar` basis and
all of its counts unchanged. Only the input map of the readout changes.

## Main results

`step1GammaBarKernelReadout` vanishes on four of the summands of
`FinePartition.CorePQLift.fineCorePQLift`:

* **A₈** (`Sum.inl (Sum.inl (Sum.inl d))`, `d ∈ Δ₁`), by Step 1;
* **A₁₀** (`Sum.inl (Sum.inr o)`, `o ∈ Ω₁ ⊕ Ω₂`), by Step 1;
* **A₁₁** (`Sum.inr o`), as in Step 3
  (`finalGammaBarKernelReadout_a11LiftMap_eq_zero`);
* **A₁₂/A₁₃** (`fourthAfterPQ`), as in Step 3
  (`finalGammaBarKernelReadout_fourthAfterPQ_eq_zero`).

The **A₉** (`B_s`) summand is not cleared: TR18-006 keeps its `u` and
handles it with the `(p_{Δ_s}, q_{Δ_s})` Cauchy–Schwarz step, which on the Fourier
side is the average over the `q_Δ` coordinates in
`MainTheorem.Eq30.avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs`.
-/

noncomputable section

namespace Grassmann.Pseudorandom



namespace FinePartition.Step1

open FinePartition.A11.ResidualGraph
open Grassmann.Pseudorandom.FinePartition.A11.FinalPureLeftBasis Boolean

/-- The core-`p` readout of a post-A.2 fourth-row kernel vector. -/
def corePProjOnFourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2]
      NormalForm.BlockCount.CoreP A :=
  (LinearMap.fst F2 (NormalForm.BlockCount.CoreP A) (NormalForm.BlockCount.CoreQ A)).comp
    (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis)

/-- **The Step-1 normalised pure-left readout** on the post-A.2 fourth-row
kernel: the pure-left (`u`) coordinate of a kernel vector *after* the ambient
`p`-pivot shear `p_i ↦ p_i + σ_i(u)`. -/
def step1PureLeftProjOnFourthA2Kernel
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
  FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel A hPairDis +
    (step1PCorrection A H).comp (corePProjOnFourthA2Kernel A hPairDis)

/-- The Step-1 normalised readout agrees with the plain pure-left readout on
every kernel vector with vanishing core-`p` readout. -/
theorem step1PureLeftProjOnFourthA2Kernel_of_corePProj_eq_zero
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
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (hx : corePProjOnFourthA2Kernel A hPairDis x = 0) :
    step1PureLeftProjOnFourthA2Kernel A H x =
      FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel A hPairDis x := by
  simp [step1PureLeftProjOnFourthA2Kernel, hx]

/-- **The Step-1 normalised final `GammaBar` readout.**  The final-basis
`GammaBar` coordinate of the Step-1 normalised pure-left readout.  The basis is
the *same* `finalPureLeftBasis` used by
`FinePartition.A11.FinalPureLeftBasis.finalGammaBarKernelReadout`; see the
module docstring for why Step 1 does not move it. -/
def step1GammaBarKernelReadout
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
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2] F2 :=
  (Finsupp.lapply
      (Sum.inr gammaBar :
        FinalGammaIndex A (hPairDis := hPairDis) H ⊕
          FinalGammaBarIndex A (hPairDis := hPairDis) H)).comp
    (((finalPureLeftBasis A H).repr.toLinearMap).comp
      (step1PureLeftProjOnFourthA2Kernel A H))

/-- The Step-1 normalised `GammaBar` readout agrees with the un-normalised one
on every kernel vector with vanishing core-`p` readout. -/
theorem step1GammaBarKernelReadout_of_corePProj_eq_zero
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
    (hx : corePProjOnFourthA2Kernel A hPairDis x = 0) :
    step1GammaBarKernelReadout A H gammaBar x =
      finalGammaBarKernelReadout A H gammaBar x := by
  simp only [step1GammaBarKernelReadout, finalGammaBarKernelReadout,
    LinearMap.comp_apply,
    step1PureLeftProjOnFourthA2Kernel_of_corePProj_eq_zero A H x hx]

/-! ### The four vanishings -/

/-- **A₁₂/A₁₃.**  Inherited: the post-`p,q` residual has vanishing core `(p,q)`
readout, so Step 1 does not move it. -/
theorem step1GammaBarKernelReadout_fourthAfterPQ_eq_zero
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
    (x : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :
    step1GammaBarKernelReadout A H gammaBar
        (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) = 0 := by
  have hx : corePProjOnFourthA2Kernel A hPairDis
      (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) = 0 := by
    have hker : FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
        (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) = 0 :=
      LinearMap.mem_ker.mp x.2
    simp [corePProjOnFourthA2Kernel, hker]
  rw [step1GammaBarKernelReadout_of_corePProj_eq_zero A H gammaBar _ hx]
  exact finalGammaBarKernelReadout_fourthAfterPQ_eq_zero A H gammaBar x

/-- The core-`p` readout of an A₁₁ row lift vanishes
(`TriangularPartition.a11_fst`). -/
theorem corePProjOnFourthA2Kernel_a11Lift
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
    (o : H.omega2) :
    corePProjOnFourthA2Kernel A hPairDis
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o)) = 0 := by
  have h := FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H (Sum.inr o)
  have h1 := congrArg Prod.fst h
  simp only [H.a11_fst o] at h1
  exact h1

/-- **A₁₁.**  Inherited from Step 3: the A₁₁ rows are pure-`q`, so Step 1 does
not move them. -/
theorem step1GammaBarKernelReadout_a11LiftMap_eq_zero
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
    (c : A11Coordinates H) :
    step1GammaBarKernelReadout A H gammaBar (a11LiftMap A H c) = 0 := by
  have hx : corePProjOnFourthA2Kernel A hPairDis (a11LiftMap A H c) = 0 := by
    rw [a11LiftMap, Finsupp.apply_linearCombination]
    have hzero : ((corePProjOnFourthA2Kernel A hPairDis) ∘
        fun j : H.omega2 =>
          FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr j)) = 0 := by
      funext j
      exact corePProjOnFourthA2Kernel_a11Lift A H j
    rw [hzero, Finsupp.linearCombination_zero_apply]
  rw [step1GammaBarKernelReadout_of_corePProj_eq_zero A H gammaBar _ hx]
  exact finalGammaBarKernelReadout_a11LiftMap_eq_zero A H gammaBar c

/-- **A₈, the Step-1 clause.**  The Step-1 normalised pure-left readout of
an A₈ row lift (`p_i + σ(q) + σ(v,u,w)`, `i ∈ Δ₁`) vanishes outright. -/
theorem step1PureLeftProjOnFourthA2Kernel_a8_eq_zero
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
    (d : H.delta1) :
    step1PureLeftProjOnFourthA2Kernel A H
        (FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl d)))) = 0 := by
  have hp : corePProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inl (Sum.inl d)))) =
        H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr d))))) := by
    have h := FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H
      (Sum.inl (Sum.inl (Sum.inl d)))
    have h1 := congrArg Prod.fst h
    simp only [H.a8_fst d] at h1
    exact h1
  simp only [step1PureLeftProjOnFourthA2Kernel, LinearMap.add_apply,
    LinearMap.comp_apply, hp, step1PCorrection_delta1 A H d]
  exact add_self_eq_zero_f2 _

/-- **A₁₀, the Step-1 clause.**  The Step-1 normalised pure-left readout of
an A₁₀ row lift (`p_i + σ(q_{Ω₁}) + σ(v,u,w)`, `i ∈ Ω₁ ∪ Ω₂`) vanishes
outright. -/
theorem step1PureLeftProjOnFourthA2Kernel_a10_eq_zero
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
    (o : H.omega1 ⊕ H.omega2) :
    step1PureLeftProjOnFourthA2Kernel A H
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) = 0 := by
  have hp : corePProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) =
        H.pBasis (H.partition.symm
          (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) o)) := by
    have h := FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H (Sum.inl (Sum.inr o))
    have h1 := congrArg Prod.fst h
    simp only [H.a10_fst o] at h1
    exact h1
  simp only [step1PureLeftProjOnFourthA2Kernel, LinearMap.add_apply,
    LinearMap.comp_apply, hp, step1PCorrection_omega A H o]
  exact add_self_eq_zero_f2 _

/-- **A₈.**  The Step-1 normalised final `GammaBar` readout kills the A₈ row
lifts.  This is TR18-006 §5.5 Step 1's clause "`u`-variables can be absorbed
into the pivot `p`-variables", at the A₈ pivots. -/
theorem step1GammaBarKernelReadout_a8_eq_zero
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
    (d : H.delta1) :
    step1GammaBarKernelReadout A H gammaBar
        (FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl d)))) = 0 := by
  simp only [step1GammaBarKernelReadout, LinearMap.comp_apply,
    step1PureLeftProjOnFourthA2Kernel_a8_eq_zero A H d, map_zero]

/-- **A₁₀.**  The Step-1 normalised final `GammaBar` readout kills the A₁₀ row
lifts. -/
theorem step1GammaBarKernelReadout_a10_eq_zero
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
    (o : H.omega1 ⊕ H.omega2) :
    step1GammaBarKernelReadout A H gammaBar
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) = 0 := by
  simp only [step1GammaBarKernelReadout, LinearMap.comp_apply,
    step1PureLeftProjOnFourthA2Kernel_a10_eq_zero A H o, map_zero]

end FinePartition.Step1

end Grassmann.Pseudorandom
