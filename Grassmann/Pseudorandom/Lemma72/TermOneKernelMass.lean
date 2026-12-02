import Grassmann.Pseudorandom.Lemma72.Disintegration.BatchPrefixCoordinates
import Grassmann.Pseudorandom.Lemma72.Kernel.Averaging

/-!
# Lemma 7.2: Term1 static-pair averages

Names for the two static-pair averages in the Term1 part of the proof of Lemma 7.2 of
Khot–Minzer–Safra (ECCC TR18-006): the average over pairs with a common prefix and zero first
residual kernel, and the average with independent tails and kernels. Both are instances of the
generic averages of `Grassmann.Pseudorandom.Lemma72.Kernel.Averaging` at the decomposition
`termOneD1StaticPrefixTailKernelEquiv`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The Term1 static-pair average `sharedPrefixPairAverage`: the average of
`firstWeight x * thirdWeight y` over pairs `(x, y)` of static assignments with zero first residual
kernel and a common prefix. -/
noncomputable def MainTheorem.Eq30.termOneSharedPrefixPairAverage
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (firstWeight thirdWeight :
      HVertex (termOneD1StaticIndex data) V → ℝ) : ℝ :=
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  sharedPrefixPairAverage e firstWeight thirdWeight

/-- The Term1 static-pair average `fullKernelPairAverage`: the same product averaged over a
common prefix and independent tails and residual kernels for the two assignments. -/
noncomputable def MainTheorem.Eq30.termOneFullKernelPairAverage
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (firstWeight thirdWeight :
      HVertex (termOneD1StaticIndex data) V → ℝ) : ℝ :=
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  fullKernelPairAverage e firstWeight thirdWeight

end Grassmann.Pseudorandom
