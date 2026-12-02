import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Lemma72.Kernel.FullAssignmentCovariance
import Grassmann.Pseudorandom.Fourier.SubmoduleParseval

/-!
# Static fibers as affine kernel cosets in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30). The static
coordinates are those held fixed while §7 Fourier-expands the live ones. A static form-(18)
assignment is determined by its prefix/tail values `termOneD1StaticPrefixTailValues` (read off by
the map of the first row `M₁ = A 0`) together with a coordinate in the kernel
`TermOneD1StaticPrefixTailKernel` of that map; `termOneD1StaticPrefixTailKernelEquiv` is this
bijection. This file shows:

* the first component of the bijection is the prefix/tail readout, and each fiber over fixed
  prefix/tail values is a translate of the kernel;
* a row factor and a partial Fourier coefficient of the row factor, after the change from
  basis-(26) to form-(18) assignments, are evaluated on (averaged over) such an affine fiber;
* Parseval on an affine coset of the kernel (`sum_avg_termOneD1StaticKernel_affineCharacter_sq`)
  and its normalized form `normalizedStaticKernelEnergy_eq_avg_sq`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The first component of `termOneD1StaticPrefixTailKernelEquiv` is the prefix/tail readout
`termOneD1StaticPrefixTailValues`. -/
theorem termOneD1StaticPrefixTailKernelEquiv_fst
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (termOneD1StaticIndex data) V) :
    (termOneD1StaticPrefixTailKernelEquiv data hb static).1 =
      termOneD1StaticPrefixTailValues data static := by
  let image := termOneD1StaticPrefixTailKernelEquiv data hb static
  have h := termOneD1StaticPrefixTailValues_kernelEquiv_symm
    data hb image.1 image.2
  rw [show
    (termOneD1StaticPrefixTailKernelEquiv data hb).symm image =
      static by
        exact (termOneD1StaticPrefixTailKernelEquiv
          data hb).symm_apply_apply static] at h
  exact h.symm

/-- The static assignment with prefix/tail values `values` and kernel coordinate `kernel` is the
base point with values `values` and kernel coordinate `0`, plus `kernel`: each fiber of the
prefix/tail readout is a translate of the kernel. -/
theorem termOneD1StaticPrefixTailKernelEquiv_symm_eq_base_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (values : TermOneD1PrefixTailAssignment data V)
    (kernel :
      TermOneD1StaticPrefixTailKernel (V := V) data hb) :
    (termOneD1StaticPrefixTailKernelEquiv
        data hb).symm (values, kernel) =
      (termOneD1StaticPrefixTailKernelEquiv
          data hb).symm (values, 0) +
        (kernel : HVertex (termOneD1StaticIndex data) V) := by
  let C :=
    termOneD1StaticPrefixTailFullRowRankMap data hb
  have h :=
    FullRowRankMap.tupleLinearMapActionEquivProdKer_symm_apply_eq_base_add
      (V := V) C
      ((Fin.appendEquiv
        (termOneD1PrefixLength data)
        (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar)) values)
      kernel
  simpa [termOneD1StaticPrefixTailKernelEquiv, C] using h

/-- Every static assignment is the base point of its prefix/tail fiber plus its kernel
coordinate. -/
theorem termOneD1StaticPrefixTail_affineRepresentative_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (termOneD1StaticIndex data) V) :
    (termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (termOneD1StaticPrefixTailValues data static, 0) +
        (((termOneD1StaticPrefixTailKernelEquiv data hb) static).2 :
          HVertex (termOneD1StaticIndex data) V) =
      static := by
  rw [← termOneD1StaticPrefixTailKernelEquiv_fst
    data hb static]
  rw [← termOneD1StaticPrefixTailKernelEquiv_symm_eq_base_add
    data hb]
  exact (termOneD1StaticPrefixTailKernelEquiv
    data hb).symm_apply_apply static

/-- The basis-(26) row factor `paperSplitRowFactor` at `(static, live)` equals the form-(18)
row factor `termOneD1CommonAmbientSplitRowFactor` at the corresponding form-(18) assignment, with
its static part written as base point of its prefix/tail fiber plus kernel coordinate. -/
theorem MainTheorem.Eq30.paperSplitRowFactor_eq_affineStaticKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    let raw :=
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, live)
    let e :=
      termOneD1StaticPrefixTailKernelEquiv
        (V := V) data hb
    MainTheorem.Eq30.paperSplitRowFactor
        data F (data.paperRows hnormal) s static live =
      termOneD1CommonAmbientSplitRowFactor data F s
        (e.symm (termOneD1StaticPrefixTailValues data raw.1, 0) +
          ((e raw.1).2 :
            HVertex (termOneD1StaticIndex data) V))
        raw.2 := by
  dsimp only
  rw [MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment]
  apply congrArg (fun rawStatic =>
    termOneD1CommonAmbientSplitRowFactor data F s rawStatic
      (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, live)).2)
  let raw :=
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, live)
  let e :=
    termOneD1StaticPrefixTailKernelEquiv
      (V := V) data hb
  have hvalues :
      (e raw.1).1 =
        termOneD1StaticPrefixTailValues data raw.1 :=
    termOneD1StaticPrefixTailKernelEquiv_fst
      data hb raw.1
  calc
    raw.1 = e.symm (e raw.1) := (e.symm_apply_apply raw.1).symm
    _ = e.symm ((e raw.1).1, 0) +
          ((e raw.1).2 :
            HVertex (termOneD1StaticIndex data) V) :=
      termOneD1StaticPrefixTailKernelEquiv_symm_eq_base_add
        data hb (e raw.1).1 (e raw.1).2
    _ = _ := by rw [hvalues]

/-- The partial Fourier coefficient `paperSplitRowFourierCoeff` (in the live variables, at
`liveFrequency`) is the average over live assignments of the form-(18) row factor, with the
static part written as base point plus kernel coordinate as in
`paperSplitRowFactor_eq_affineStaticKernel`, times the character at `liveFrequency`. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_affineStaticKernelAverage
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff
        data B F (data.paperRows hnormal) s static liveFrequency =
      Probability.avg (fun live : HVertex data.source.simultaneousLiveIndex V =>
        let raw :=
          MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, live)
        let e :=
          termOneD1StaticPrefixTailKernelEquiv
            (V := V) data hb
        termOneD1CommonAmbientSplitRowFactor data F s
              (e.symm (termOneD1StaticPrefixTailValues data raw.1, 0) +
                ((e raw.1).2 :
                  HVertex (termOneD1StaticIndex data) V))
              raw.2 *
            hCharacter B liveFrequency live) := by
  unfold MainTheorem.Eq30.paperSplitRowFourierCoeff fourierCoeff
  apply Probability.avg_eq_of_const
  intro live
  rw [MainTheorem.Eq30.paperSplitRowFactor_eq_affineStaticKernel
    data hnormal hb F s static live]

/-- Parseval on an affine coset of the kernel: for orthogonal `B` and a function `G` on the
kernel, the sum over
static frequencies of the squared Fourier coefficients of `G` transported to the fiber over
`values` is `card Static / card Kernel` times the average of `G ^ 2`. -/
theorem sum_avg_termOneD1StaticKernel_affineCharacter_sq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (values : TermOneD1PrefixTailAssignment data V)
    (G : TermOneD1StaticPrefixTailKernel (V := V) data hb → ℝ) :
    (∑ frequency : HVertex (termOneD1StaticIndex data) V,
      (Probability.avg (fun kernel :
          TermOneD1StaticPrefixTailKernel (V := V) data hb =>
        G kernel *
          hCharacter B frequency
            ((termOneD1StaticPrefixTailKernelEquiv
              data hb).symm (values, kernel)))) ^ 2) =
      ((Fintype.card
            (HVertex (termOneD1StaticIndex data) V) : ℝ) /
          (Fintype.card
            (TermOneD1StaticPrefixTailKernel
              (V := V) data hb) : ℝ)) *
        Probability.avg (fun kernel :
          TermOneD1StaticPrefixTailKernel (V := V) data hb =>
            G kernel ^ 2) := by
  let e :=
    termOneD1StaticPrefixTailKernelEquiv
      (V := V) data hb
  let base : HVertex (termOneD1StaticIndex data) V :=
    e.symm (values, 0)
  have hcoset
      (kernel :
        TermOneD1StaticPrefixTailKernel (V := V) data hb) :
      e.symm (values, kernel) =
        base + (kernel : HVertex (termOneD1StaticIndex data) V) := by
    exact termOneD1StaticPrefixTailKernelEquiv_symm_eq_base_add
      data hb values kernel
  let originalCoefficient :=
    fun frequency : HVertex (termOneD1StaticIndex data) V =>
      Probability.avg (fun kernel :
          TermOneD1StaticPrefixTailKernel (V := V) data hb =>
        G kernel *
          hCharacter B frequency (e.symm (values, kernel)))
  let affineCoefficient :=
    fun frequency : HVertex (termOneD1StaticIndex data) V =>
      Probability.avg (fun kernel :
          TermOneD1StaticPrefixTailKernel (V := V) data hb =>
        G kernel *
          hCharacter B frequency
            (base + (kernel : HVertex (termOneD1StaticIndex data) V)))
  have hcoefficient : originalCoefficient = affineCoefficient := by
    funext frequency
    apply Probability.avg_eq_of_const
    intro kernel
    rw [hcoset kernel]
  change (∑ frequency, originalCoefficient frequency ^ 2) = _
  rw [hcoefficient]
  exact
    sum_affineTupleSubmoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq
      B hB
      (TermOneD1StaticPrefixTailKernel (V := V) data hb)
      base G

/-- The left side of `sum_avg_termOneD1StaticKernel_affineCharacter_sq` (the sum over static
frequencies of the squared coefficients of `G` on the fiber over `values`), multiplied by
`card Kernel / card Static`. By `normalizedStaticKernelEnergy_eq_avg_sq` it equals
the average of `G ^ 2` over the kernel; this normalized form is the one used in the proof of
Lemma 7.2. -/
noncomputable def normalizedStaticKernelEnergy
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (values : TermOneD1PrefixTailAssignment data V)
    (G : TermOneD1StaticPrefixTailKernel
      (V := V) data hb → ℝ) : ℝ :=
  ((Fintype.card
        (TermOneD1StaticPrefixTailKernel (V := V) data hb) : ℝ) /
      (Fintype.card (HVertex (termOneD1StaticIndex data) V) : ℝ)) *
    ∑ frequency : HVertex (termOneD1StaticIndex data) V,
      (Probability.avg (fun kernel :
          TermOneD1StaticPrefixTailKernel (V := V) data hb =>
        G kernel *
          hCharacter B frequency
            ((termOneD1StaticPrefixTailKernelEquiv
              (V := V) data hb).symm (values, kernel)))) ^ 2

/-- For orthogonal `B`, `normalizedStaticKernelEnergy` is the average of `G ^ 2` over the
kernel: the factor
`card Kernel / card Static` cancels the ratio produced by
`sum_avg_termOneD1StaticKernel_affineCharacter_sq`. -/
theorem normalizedStaticKernelEnergy_eq_avg_sq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (values : TermOneD1PrefixTailAssignment data V)
    (G : TermOneD1StaticPrefixTailKernel
      (V := V) data hb → ℝ) :
    normalizedStaticKernelEnergy
        data hb B values G =
      Probability.avg (fun kernel :
          TermOneD1StaticPrefixTailKernel (V := V) data hb =>
        G kernel ^ 2) := by
  unfold normalizedStaticKernelEnergy
  rw [sum_avg_termOneD1StaticKernel_affineCharacter_sq
    data hb B hB values G]
  have hStaticNZ :
      (Fintype.card (HVertex (termOneD1StaticIndex data) V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hKernelNZ :
      (Fintype.card
          (TermOneD1StaticPrefixTailKernel (V := V) data hb) : ℝ)
        ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, div_mul_div_comm,
    mul_comm
      (Fintype.card (TermOneD1StaticPrefixTailKernel (V := V) data hb) : ℝ)
      (Fintype.card (HVertex (termOneD1StaticIndex data) V) : ℝ),
    div_self (mul_ne_zero hStaticNZ hKernelNZ), one_mul]

end Grassmann.Pseudorandom
