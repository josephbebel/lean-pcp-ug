import Grassmann.Pseudorandom.Lemma72.TermOneKernelMass

/-!
# Restoring the first residual kernel in row zero (Lemma 7.2)

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for the first term `Term₁` of equation (30); row zero is
the matrix `M₁`. Once the two `M₁` source frequencies have the same live frequency (the
frequency on the Fourier-expanded variables `K₁`), their summed static character factors through
the prefix/static-tail projection. Hence its average over static pairs with zero first kernel
and common prefix (`sharedPrefixPairAverage`) equals the average with a common prefix and
independent tails and kernels (`fullKernelPairAverage`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- If the two row-zero sources have equal live frequency (`hLive`), the shared-prefix average
of their summed static character equals the full-kernel average, in which the first residual
kernel is free. -/
theorem MainTheorem.Eq30.avg_rowZeroPairCharacter_eq_fullKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (first second : Fin idx.1 → V)
    (hLive :
      termOneD1RowSourceLiveFrequency data 0 first =
        termOneD1RowSourceLiveFrequency data 0 second)
    (thirdWeight : HVertex (termOneD1StaticIndex data) V → ℝ) :
    let e :=
      termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
    let firstWeight := fun static : HVertex (termOneD1StaticIndex data) V =>
      hCharacter B
        (fun coordinate =>
          termOneD1RowSourceStaticFrequency data 0 first coordinate +
            termOneD1RowSourceStaticFrequency data 0 second coordinate)
        static
    sharedPrefixPairAverage e firstWeight thirdWeight =
      fullKernelPairAverage e firstWeight thirdWeight := by
  dsimp only
  unfold sharedPrefixPairAverage
  apply avg_sharedPrefixPair_eq_fullKernel
  intro values kernel
  exact MainTheorem.Eq30.rowZeroPairCharacter_kernel_independent
    data hb B first second hLive values kernel 0

/-- Multiplied by the two M₁ live guards `[first live = target] · [second live = target]`, the
shared-prefix pair average equals the full-kernel pair average: when both guards hold, the live
frequencies agree and `avg_rowZeroPairCharacter_eq_fullKernel` applies. -/
theorem MainTheorem.Eq30.liveGuards_mul_sharedPrefixPairAverage_eq_fullKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (first second : Fin idx.1 → V)
    (target : termOneD1LiveIndex data → V)
    (thirdWeight : HVertex (termOneD1StaticIndex data) V → ℝ) :
    let guard : ℝ :=
      (if termOneD1RowSourceLiveFrequency data 0 first = target then 1 else 0) *
        if termOneD1RowSourceLiveFrequency data 0 second = target then 1 else 0
    let firstWeight := fun static : HVertex (termOneD1StaticIndex data) V =>
      hCharacter B
        (fun coordinate =>
          termOneD1RowSourceStaticFrequency data 0 first coordinate +
            termOneD1RowSourceStaticFrequency data 0 second coordinate)
        static
    guard * MainTheorem.Eq30.termOneSharedPrefixPairAverage
        data hb firstWeight thirdWeight =
      guard * MainTheorem.Eq30.termOneFullKernelPairAverage
        data hb firstWeight thirdWeight := by
  dsimp only
  by_cases hfirst :
      termOneD1RowSourceLiveFrequency data 0 first = target
  · by_cases hsecond :
        termOneD1RowSourceLiveFrequency data 0 second = target
    · simp only [hfirst, hsecond, ite_true, one_mul]
      unfold MainTheorem.Eq30.termOneSharedPrefixPairAverage
        MainTheorem.Eq30.termOneFullKernelPairAverage
      exact MainTheorem.Eq30.avg_rowZeroPairCharacter_eq_fullKernel
        data hb B first second (hfirst.trans hsecond.symm)
          thirdWeight
    · simp [hsecond]
  · simp [hfirst]

/-- Weighted form of row-zero kernel restoration, matching one complete
Fourier summand. -/
theorem MainTheorem.Eq30.weightedRowZeroGuards_eq_fullKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (first second : Fin idx.1 → V)
    (target : termOneD1LiveIndex data → V)
    (thirdWeight : HVertex (termOneD1StaticIndex data) V → ℝ)
    (weight : ℝ) :
    let guard : ℝ :=
      (if termOneD1RowSourceLiveFrequency data 0 first = target then 1 else 0) *
        if termOneD1RowSourceLiveFrequency data 0 second = target then 1 else 0
    let firstWeight := fun static : HVertex (termOneD1StaticIndex data) V =>
      hCharacter B
        (fun coordinate =>
          termOneD1RowSourceStaticFrequency data 0 first coordinate +
            termOneD1RowSourceStaticFrequency data 0 second coordinate)
        static
    weight * (guard *
        MainTheorem.Eq30.termOneSharedPrefixPairAverage
          data hb firstWeight thirdWeight) =
      weight * (guard *
        MainTheorem.Eq30.termOneFullKernelPairAverage
          data hb firstWeight thirdWeight) := by
  dsimp only
  exact congrArg (fun value : ℝ => weight * value)
    (MainTheorem.Eq30.liveGuards_mul_sharedPrefixPairAverage_eq_fullKernel
      data hb B first second target thirdWeight)

end Grassmann.Pseudorandom
