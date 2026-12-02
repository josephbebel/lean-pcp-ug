import Grassmann.Pseudorandom.Eq30.StaticLive
import Grassmann.Pseudorandom.Section7.DeltaFubini

/-!
# Fixed-static row source expansion for TR18-006 equation (30)

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The *live* coordinates are the variables of
the §7 inputs `K₁, …, K₄` with the `σ(·)` terms removed ("clean"); the *static* coordinates are
the rest of basis (26), held fixed. Each clean-live Fourier coefficient of a row factor is
expanded over the original frequencies of the zoom-level table (the source frequencies), keeping
the character contributed by the fixed static assignment. The dependent projection formula
is packaged as one scalar weight, `termOneD1FixedStaticRowSourceWeight`, so that later reindexing
of the row layout unfolds only the selected row. The main result,
`commonAmbientCorrelation_eq_avg_fourSourceDiagonal`, writes the four-row common-ambient
correlation as the static average of the four-source diagonal.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The clean-live frequency transported from one original zoom-level source
frequency through row `s`. -/
noncomputable def termOneD1RowSourceLiveFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (s : Fin 4) (T : Fin idx.1 → V) : termOneD1LiveIndex data → V :=
  fun live =>
    dualFrequencyAction
      ((termOneCreprFin data s :
        FullRowRankMap (Fin idx.1)
          (Fin (Fintype.card data.form18BasisIndex))) :
        (Fin idx.1 → F2) →ₗ[F2]
          (Fin (Fintype.card data.form18BasisIndex) → F2)) T
      ((termOneReprSplit data).symm (Sum.inr live))

open Boolean
/-- The static frequency transported from one original zoom-level source
frequency through row `s`. -/
noncomputable def termOneD1RowSourceStaticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (s : Fin 4) (T : Fin idx.1 → V) : termOneD1StaticIndex data → V :=
  fun staticCoord =>
    dualFrequencyAction
      ((termOneCreprFin data s :
        FullRowRankMap (Fin idx.1)
          (Fin (Fintype.card data.form18BasisIndex))) :
        (Fin idx.1 → F2) →ₗ[F2]
          (Fin (Fintype.card data.form18BasisIndex) → F2)) T
      ((termOneReprSplit data).symm (Sum.inl staticCoord))

/-- Split form-(18) ("raw") frequencies into their static and live coordinate blocks. -/
noncomputable def MainTheorem.Eq30.rawFrequencySplitEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    [DecidableEq data.form18BasisIndex] :
    (Fin (Fintype.card data.form18BasisIndex) → V) ≃
      ((termOneD1StaticIndex data → V) ×
        (termOneD1LiveIndex data → V)) :=
  (Equiv.piCongrLeft
      (fun _ : Sum (termOneD1StaticIndex data)
        (termOneD1LiveIndex data) => V)
      (termOneReprSplit data)).trans
    (Equiv.sumPiEquivProdPi
      (fun _ : Sum (termOneD1StaticIndex data)
        (termOneD1LiveIndex data) => V))

/-- `rawFrequencySplitEquiv` is additive in the source frequency: it is built from
`Equiv.piCongrLeft`/`Equiv.sumPiEquivProdPi`, both of which are pointwise reindexings.  Used for
`MainTheorem.Eq30.semanticRawSplitFrequencyEquiv_add` in the kernel argument of Lemma 7.2. -/
theorem MainTheorem.Eq30.rawFrequencySplitEquiv_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (f g : Fin (Fintype.card data.form18BasisIndex) → V) :
    MainTheorem.Eq30.rawFrequencySplitEquiv data (fun coord => f coord + g coord) =
      ((MainTheorem.Eq30.rawFrequencySplitEquiv data f).1 +
          (MainTheorem.Eq30.rawFrequencySplitEquiv data g).1,
        (MainTheorem.Eq30.rawFrequencySplitEquiv data f).2 +
          (MainTheorem.Eq30.rawFrequencySplitEquiv data g).2) := by
  classical
  unfold MainTheorem.Eq30.rawFrequencySplitEquiv
  simp only [Equiv.trans_apply]
  apply Prod.ext
  · funext coord
    simp only [Equiv.sumPiEquivProdPi_apply, Pi.add_apply]
    rw [Equiv.piCongrLeft_apply_eq_cast, Equiv.piCongrLeft_apply_eq_cast,
      Equiv.piCongrLeft_apply_eq_cast]
    simp
  · funext coord
    simp only [Equiv.sumPiEquivProdPi_apply, Pi.add_apply]
    rw [Equiv.piCongrLeft_apply_eq_cast, Equiv.piCongrLeft_apply_eq_cast,
      Equiv.piCongrLeft_apply_eq_cast]
    simp

/-- Assemble static and live frequencies in the original form-(18) coordinate
order. -/
noncomputable def MainTheorem.Eq30.rawSplitFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (staticFrequency : termOneD1StaticIndex data → V)
    (liveFrequency : termOneD1LiveIndex data → V) :
    Fin (Fintype.card data.form18BasisIndex) → V :=
  fun coordinate =>
    Sum.elim staticFrequency liveFrequency
      (termOneReprSplit data coordinate)

/-- Evaluation of an assembled raw split frequency. -/
theorem MainTheorem.Eq30.rawSplitFrequency_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (staticFrequency : termOneD1StaticIndex data → V)
    (liveFrequency : termOneD1LiveIndex data → V)
    (coordinate : Fin (Fintype.card data.form18BasisIndex)) :
    MainTheorem.Eq30.rawSplitFrequency
        data staticFrequency liveFrequency coordinate =
      Sum.elim staticFrequency liveFrequency
        (termOneReprSplit data coordinate) := by
  rfl

open Boolean
/-- The signed amplitude of one original source frequency at a fixed static
assignment. -/
noncomputable def termOneD1FixedStaticRowSourceAmplitude
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (termOneD1StaticIndex data) V)
    (T : Fin idx.1 → V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F idx) T *
    hCharacter B (termOneD1RowSourceStaticFrequency data s T) static

open Boolean
/-- One summand in the fixed-static source expansion of row `s`.  Its live guard is the
transported source frequency, and its static contribution remains a signed character. -/
noncomputable def termOneD1FixedStaticRowSourceWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V) (T : Fin idx.1 → V) : ℝ :=
  if termOneD1RowSourceLiveFrequency data s T = liveFreq then
    termOneD1FixedStaticRowSourceAmplitude data B F s static T
  else 0

open Boolean
/-- Exact fixed-static source expansion of any of the four distinct row
factors. -/
theorem termOneD1CommonAmbientSplitRowFactor_fourierCoeff_eq_sum_sourceWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V) :
    fourierCoeff B
        (termOneD1CommonAmbientSplitRowFactor data F s static) liveFreq =
      ∑ T : Fin idx.1 → V,
        termOneD1FixedStaticRowSourceWeight data B F s static liveFreq T := by
  change fourierCoeff B
      (fun live : HVertex (termOneD1LiveIndex data) V =>
        CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) s
          (fun i => Sum.elim static live (termOneReprSplit data i))) liveFreq = _
  rw [commonAmbientFactor_fixedStatic_cleared B hB F idx
    (termOneCreprFin data) s (termOneReprSplit data) static liveFreq]
  apply Finset.sum_congr rfl
  intro T _
  unfold termOneD1FixedStaticRowSourceWeight
    termOneD1FixedStaticRowSourceAmplitude
    termOneD1RowSourceLiveFrequency termOneD1RowSourceStaticFrequency
  by_cases hfreq :
      (fun live : termOneD1LiveIndex data =>
        dualFrequencyAction
          ((termOneCreprFin data s :
            FullRowRankMap (Fin idx.1)
              (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2)) T
          ((termOneReprSplit data).symm (Sum.inr live))) = liveFreq <;>
    simp [hfreq]

open Boolean
/-- The named fixed-static row source sum is exactly a transported-frequency
delta fiber. -/
theorem sum_termOneD1FixedStaticRowSourceWeight_eq_deltaFiberValue
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V) :
    (∑ T : Fin idx.1 → V,
      termOneD1FixedStaticRowSourceWeight data B F s static liveFreq T) =
      deltaFiberValue
        (termOneD1FixedStaticRowSourceAmplitude data B F s static)
        (termOneD1RowSourceLiveFrequency data s) liveFreq := by
  apply Finset.sum_congr rfl
  intro T _
  unfold termOneD1FixedStaticRowSourceWeight
  by_cases hfreq : termOneD1RowSourceLiveFrequency data s T = liveFreq <;>
    simp [hfreq]

open Boolean
/-- The fixed-static four-source diagonal immediately before the equation-(29)
kernel reindexing. -/
noncomputable def termOneD1FixedStaticFourSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V) : ℝ :=
  ∑ T4 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
    ∑ T2 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
      termOneD1FixedStaticRowSourceAmplitude data B F 3 static T4 *
        termOneD1FixedStaticRowSourceAmplitude data B F 2 static T3 *
        termOneD1FixedStaticRowSourceAmplitude data B F 1 static T2 *
        termOneD1FixedStaticRowSourceAmplitude data B F 0 static T1 *
        (if termOneD1RowSourceLiveFrequency data 3 T4 +
              termOneD1RowSourceLiveFrequency data 2 T3 +
              termOneD1RowSourceLiveFrequency data 1 T2 +
              termOneD1RowSourceLiveFrequency data 0 T1 = 0
          then 1 else 0)

open Boolean
/-- The fixed-static live average is exactly the four-source transported
frequency diagonal. -/
theorem MainTheorem.Eq30.RowSource.termOne_fixedStaticLiveAvg_eq_fourSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V) :
    Probability.avg
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 0 static live *
            termOneD1CommonAmbientSplitRowFactor data F 1 static live *
            termOneD1CommonAmbientSplitRowFactor data F 2 static live *
            termOneD1CommonAmbientSplitRowFactor data F 3 static live) =
      termOneD1FixedStaticFourSourceDiagonal data B F static := by
  rw [MainTheorem.Eq30.StaticLive.termOne_fixedStaticLiveAvg_eq_fourierDiagonal
    data B hB F static]
  simp_rw [termOneD1CommonAmbientSplitRowFactor_fourierCoeff_eq_sum_sourceWeight
    data B hB F]
  simp_rw [sum_termOneD1FixedStaticRowSourceWeight_eq_deltaFiberValue
    data B F]
  have hdelta := sum_four_deltaFiberValue_indicator_eq
    (termOneD1FixedStaticRowSourceAmplitude data B F 3 static)
    (termOneD1RowSourceLiveFrequency data 3)
    (termOneD1FixedStaticRowSourceAmplitude data B F 2 static)
    (termOneD1RowSourceLiveFrequency data 2)
    (termOneD1FixedStaticRowSourceAmplitude data B F 1 static)
    (termOneD1RowSourceLiveFrequency data 1)
    (termOneD1FixedStaticRowSourceAmplitude data B F 0 static)
    (termOneD1RowSourceLiveFrequency data 0)
  unfold termOneD1FixedStaticFourSourceDiagonal
  calc
    _ = ∑ live4 : termOneD1LiveIndex data → V,
        ∑ live3 : termOneD1LiveIndex data → V,
          ∑ live2 : termOneD1LiveIndex data → V,
            ∑ live1 : termOneD1LiveIndex data → V,
              deltaFiberValue
                    (termOneD1FixedStaticRowSourceAmplitude data B F 3 static)
                    (termOneD1RowSourceLiveFrequency data 3) live4 *
                deltaFiberValue
                    (termOneD1FixedStaticRowSourceAmplitude data B F 2 static)
                    (termOneD1RowSourceLiveFrequency data 2) live3 *
                deltaFiberValue
                    (termOneD1FixedStaticRowSourceAmplitude data B F 1 static)
                    (termOneD1RowSourceLiveFrequency data 1) live2 *
                deltaFiberValue
                    (termOneD1FixedStaticRowSourceAmplitude data B F 0 static)
                    (termOneD1RowSourceLiveFrequency data 0) live1 *
                (if live4 + live3 + live2 + live1 = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro live4 _
          apply Finset.sum_congr rfl
          intro live3 _
          apply Finset.sum_congr rfl
          intro live2 _
          apply Finset.sum_congr rfl
          intro live1 _
          have hzero :
              (∀ i, live1 i + live2 i + live3 i + live4 i = 0) ↔
                live4 + live3 + live2 + live1 = 0 := by
            constructor
            · intro h
              funext i
              have hi := h i
              dsimp only [Pi.add_apply, Pi.zero_apply]
              rw [← hi]
              abel
            · intro h i
              have hi := congrFun h i
              dsimp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
              rw [← hi]
              abel
          rw [if_congr hzero rfl rfl]
          ring
    _ = _ := hdelta

open Boolean
/-- The four-row common-ambient correlation in the normal-form coordinates is the outer static
average of the equation-(30) four-source diagonal.  This finite Fubini identity is the starting
point of the equation-(29) source-kernel reindexing; no pair-square upper bound is introduced. -/
theorem MainTheorem.Eq30.RowSource.commonAmbientCorrelation_eq_avg_fourSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx (termOneCreprFin data) =
      Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
        termOneD1FixedStaticFourSourceDiagonal data B F static) := by
  rw [MainTheorem.Boundary.commonAmbientCorrelation_termOneCreprFin_eq_staticLiveAvg]
  apply Probability.avg_eq_of_const
  intro static
  exact MainTheorem.Eq30.RowSource.termOne_fixedStaticLiveAvg_eq_fourSourceDiagonal
    data B hB F static

end Grassmann.Pseudorandom
