import Grassmann.Pseudorandom.Theorem215.TermOneD1.CompanionPairCoeff

/-!
# Term₂ D1 layout index and row-fiber regrouping

The index types and named quantities for the D1 row-fiber grouping of Term₂ in Lemma 7.3 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), the Term₂ analogue of the Term₁ construction for Lemma 7.2. A Term₂ summand has a
first/third pair of frequencies `(T₁, T₃)` (`termTwoD1FirstPairIndex`) and a *companion pair*
`(T₂, T₄)` (`termTwoD1CompanionPairIndex`). Row `s` means the common-ambient coefficient map
`commonAmbientCoeffMap (termOneCreprFin data) s`; the first/third pair is read through row 3 and
the companion pair through row 1.

The file defines the layout index and its frequency, expands `termTwoCorrectedFirstFactor` as a
signed sum over first/third frequency pairs on the tail-diagonal fiber (pointwise and averaged
against a weight), defines the row-3 and row-1 frequencies of the two pairs, regroups the paired
sum by row frequency, and identifies the first/third row fiber with a Fourier coefficient of the
squared zoom table pulled back along row 3.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Fourier.NormalForm in
/-- Index for one exposed Term₂ first/third rank-layout frequency. -/
abbrev termTwoD1LayoutIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) : Type v :=
  ((Fin (idx.1 -
      ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
            data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
          (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
            data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V) ×
    (Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.gamma + data.HN.carriers.psi7b) → V)) ×
    (Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a ×
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)

open Fourier.NormalForm in
/-- The `Fin idx.1` Fourier frequency represented by a Term₂ D1 layout index. -/
def termTwoD1LayoutFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termTwoD1LayoutIndex data V) : Fin idx.1 → V :=
  termTwoRankLayoutFrequency data x.1.1 x.1.2 x.2.1 x.2.2

open Fourier.NormalForm in
/-- A D1 first/third pair of exposed Term₂ rank-layout frequencies. -/
abbrev termTwoD1FirstPairIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) : Type v :=
  termTwoD1LayoutIndex data V × termTwoD1LayoutIndex data V

/-- A Term₂ D1 companion pair `(T₂,T₄)`. -/
abbrev termTwoD1CompanionPairIndex (idx : Fin (l + 1)) (V : Type v) : Type v :=
  (Fin idx.1 → V) × (Fin idx.1 → V)

open Boolean
/-- The product `ĥ(T₁) ĥ(T₃)` of zoom-table Fourier coefficients at the two layout frequencies of
a Term₂ D1 first/third pair. -/
def termTwoD1FirstPairCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (x : termTwoD1FirstPairIndex data V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F idx) (termTwoD1LayoutFrequency data x.1) *
    fourierCoeff B (theorem213ZoomLevelTable F idx) (termTwoD1LayoutFrequency data x.2)

open Fourier.NormalForm in
/--
The Term₂ mirror of `termOneD1FirstPairTailDiagonal`: for a fixed shared
`(W,Z,P,Q)` block, the two first/third copies agree on the `t` block and the
private left block, and both shared blocks are the prescribed `shared`.
-/
def termTwoD1FirstPairTailDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (x : termTwoD1FirstPairIndex data V) : Prop :=
  x.1.1.2 = x.2.1.2 ∧ x.1.2.1 = shared ∧ x.2.2.1 = shared ∧ x.1.2.2 = x.2.2.2

open Fourier.NormalForm in
/-- Real-valued indicator of `termTwoD1FirstPairTailDiagonal`. -/
noncomputable def termTwoD1FirstPairTailDiagonalIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (x : termTwoD1FirstPairIndex data V) : ℝ := by
  classical
  exact
    (if x.1.1.2 = x.2.1.2 then (1 : ℝ) else 0) *
      (if x.1.2.1 = shared then (1 : ℝ) else 0) *
        (if x.2.2.1 = shared then (1 : ℝ) else 0) *
          (if x.1.2.2 = x.2.2.2 then (1 : ℝ) else 0)

open Boolean
/--
The corrected Term₂ first factor is exactly the signed first/third pair sum on
the Term₂ tail-diagonal fiber for the fixed shared block.  This is the Lemma
7.3 mirror of `termOneCorrectedFirstFactor_eq_firstPairTailDiagonalSum`.
-/
theorem termTwoCorrectedFirstFactor_eq_firstPairTailDiagonalSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    termTwoCorrectedFirstFactor data B F shared =
      ∑ x : termTwoD1FirstPairIndex data V,
        termTwoD1FirstPairCoeff data B F x *
          termTwoD1FirstPairTailDiagonalIndicator data shared x := by
  classical
  rw [termTwoCorrectedFirstFactor_eq_prefixPairSum]
  let coeff :
      (Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V) →
        (Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V) →
        Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 →
        ℝ :=
    fun pref Qt shared left =>
      fourierCoeff B (theorem213ZoomLevelTable F idx)
        (termTwoRankLayoutFrequency data pref Qt shared left)
  change (∑ Qt, ∑ left, ∑ pref₁, ∑ pref₂,
      coeff pref₁ Qt shared left * coeff pref₂ Qt shared left) =
    ∑ x : termTwoD1FirstPairIndex data V,
      termTwoD1FirstPairCoeff data B F x *
        termTwoD1FirstPairTailDiagonalIndicator data shared x
  rw [sum_tailDiagonal_pair_eq shared coeff]
  unfold termTwoD1FirstPairIndex termTwoD1LayoutIndex termTwoD1FirstPairCoeff
    termTwoD1LayoutFrequency termTwoD1FirstPairTailDiagonalIndicator
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p₁ _
  apply Finset.sum_congr rfl
  intro q₁ _
  apply Finset.sum_congr rfl
  intro s₁ _
  apply Finset.sum_congr rfl
  intro l₁ _
  apply Finset.sum_congr rfl
  intro p₂ _
  apply Finset.sum_congr rfl
  intro q₂ _
  apply Finset.sum_congr rfl
  intro s₂ _
  apply Finset.sum_congr rfl
  intro l₂ _
  simp [coeff]

open Boolean
/--
Shared-weighted aggregate form of the Term₂ first-factor square.

This is the Lemma 7.3 mirror of
`termOneCorrectedFirstFactor_weightedAvg_eq_firstPairTailDiagonalWeightedSum`:
the M₄ signed square can be paired against an arbitrary shared-dependent
weight by summing over first/third frequency pairs and averaging only the
Term₂ tail-diagonal indicator over the shared block.
-/
theorem termTwoCorrectedFirstFactor_weightedAvg_eq_firstPairTailDiagonalWeightedSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (phi :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a → ℝ) :
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a =>
          termTwoCorrectedFirstFactor data B F shared * phi shared) =
      ∑ x : termTwoD1FirstPairIndex data V,
        termTwoD1FirstPairCoeff data B F x *
          Probability.avg
            (fun shared :
                Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                  data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a =>
              termTwoD1FirstPairTailDiagonalIndicator data shared x * phi shared) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a
  calc
    Probability.avg
        (fun shared : Shared =>
          termTwoCorrectedFirstFactor data B F shared * phi shared)
        =
      Probability.avg
        (fun shared : Shared =>
          (∑ x : termTwoD1FirstPairIndex data V,
            termTwoD1FirstPairCoeff data B F x *
              termTwoD1FirstPairTailDiagonalIndicator data shared x) * phi shared) := by
          apply Probability.avg_eq_of_const
          intro shared
          rw [termTwoCorrectedFirstFactor_eq_firstPairTailDiagonalSum]
    _ =
      Probability.avg
        (fun shared : Shared =>
          ∑ x : termTwoD1FirstPairIndex data V,
            (termTwoD1FirstPairCoeff data B F x *
              termTwoD1FirstPairTailDiagonalIndicator data shared x) * phi shared) := by
          apply Probability.avg_eq_of_const
          intro shared
          rw [Finset.sum_mul]
    _ =
      ∑ x : termTwoD1FirstPairIndex data V,
        Probability.avg
          (fun shared : Shared =>
            (termTwoD1FirstPairCoeff data B F x *
              termTwoD1FirstPairTailDiagonalIndicator data shared x) * phi shared) := by
          rw [Probability.avg_sum_comm]
    _ =
      ∑ x : termTwoD1FirstPairIndex data V,
        termTwoD1FirstPairCoeff data B F x *
          Probability.avg
            (fun shared : Shared =>
              termTwoD1FirstPairTailDiagonalIndicator data shared x * phi shared) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            Probability.avg
                (fun shared : Shared =>
                  (termTwoD1FirstPairCoeff data B F x *
                    termTwoD1FirstPairTailDiagonalIndicator data shared x) * phi shared)
                =
              Probability.avg
                (fun shared : Shared =>
                  termTwoD1FirstPairCoeff data B F x *
                    (termTwoD1FirstPairTailDiagonalIndicator data shared x * phi shared)) := by
                  apply Probability.avg_eq_of_const
                  intro shared
                  ring
            _ =
              termTwoD1FirstPairCoeff data B F x *
                Probability.avg
                  (fun shared : Shared =>
                    termTwoD1FirstPairTailDiagonalIndicator data shared x * phi shared) := by
                  rw [Probability.avg_mul_left]

open Boolean
/--
Shared/right aggregate form of the Term₂ first-factor square: averaging
`termTwoCorrectedFirstFactor data B F shared * avg (psi shared)` over `shared` gives the sum over
first/third pairs `x` of `termTwoD1FirstPairCoeff x` times the average, over pairs
`(shared, right)`, of the tail-diagonal indicator times `psi shared right`.

This is the Lemma 7.3 mirror of
`termOneCorrectedFirstFactor_sharedRightAvg_eq_firstPairTailDiagonalRightWeightedSum`.
-/
theorem termTwoCorrectedFirstFactor_sharedRightAvg_eq_firstPairTailDiagonalRightWeightedSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    {Right : Type v} [Fintype Right] [Nonempty Right]
    (psi :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a → Right → ℝ) :
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a =>
          termTwoCorrectedFirstFactor data B F shared * Probability.avg (psi shared)) =
      ∑ x : termTwoD1FirstPairIndex data V,
        termTwoD1FirstPairCoeff data B F x *
          Probability.avg
            (fun sr :
                Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                  data.HN.carriers.sigma3 data.HN.carriers.phi5
                  data.HN.carriers.psi7a × Right =>
              termTwoD1FirstPairTailDiagonalIndicator data sr.1 x * psi sr.1 sr.2) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a
  rw [termTwoCorrectedFirstFactor_weightedAvg_eq_firstPairTailDiagonalWeightedSum
    (data := data) (B := B) (F := F) (phi := fun shared : Shared => Probability.avg (psi shared))]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun r : ℝ => termTwoD1FirstPairCoeff data B F x * r)
  calc
    Probability.avg
        (fun shared : Shared =>
          termTwoD1FirstPairTailDiagonalIndicator data shared x * Probability.avg (psi shared))
        =
      Probability.avg
        (fun shared : Shared =>
          Probability.avg
            (fun right : Right =>
              termTwoD1FirstPairTailDiagonalIndicator data shared x * psi shared right)) := by
          apply Probability.avg_eq_of_const
          intro shared
          rw [Probability.avg_mul_left]
    _ =
      Probability.avg
        (fun sr : Shared × Right =>
          termTwoD1FirstPairTailDiagonalIndicator data sr.1 x * psi sr.1 sr.2) := by
          exact (Probability.avg_prod_eq_avg_avg
            (f := fun shared (right : Right) =>
              termTwoD1FirstPairTailDiagonalIndicator data shared x * psi shared right)).symm

/-- The product `ĥ(T₂) ĥ(T₄)` of zoom-table Fourier coefficients of a Term₂ D1 companion pair. -/
def termTwoD1CompanionPairCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (y : termTwoD1CompanionPairIndex idx V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F idx) y.1 *
    fourierCoeff B (theorem213ZoomLevelTable F idx) y.2

open Boolean
/-- Row-3 common-ambient frequency of a Term₂ D1 first/third pair. -/
def termTwoD1FirstPairRowFreq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (x : termTwoD1FirstPairIndex data V) :
    Fin (Fintype.card data.form18BasisIndex) → V :=
  dualFrequencyAction
    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
    (fun k => termTwoD1LayoutFrequency data x.1 k + termTwoD1LayoutFrequency data x.2 k)

open Boolean
/-- Row-1 common-ambient frequency of a Term₂ D1 companion pair. -/
def termTwoD1CompanionPairRowFreq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (y : termTwoD1CompanionPairIndex idx V) :
    Fin (Fintype.card data.form18BasisIndex) → V :=
  dualFrequencyAction
    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
    (fun k => y.1 k + y.2 k)

open Boolean
/--
The Term₂ D1 row-fiber product: the sum over common-ambient frequencies `freq` of the
first/third coefficient sum over pairs with row-3 frequency `freq` times the companion
coefficient sum over pairs with row-1 frequency `freq`.

This is the Lemma 7.3 analogue of
`MainTheorem.FrequencyFilters.termOne_D1_rowFiberProduct`. The row-3 first/third fiber is the
M₄ factor that becomes `termTwoCorrectedFirstFactor`; the row-1 companion fiber is the M₂ factor,
bounded by Parseval.
-/
noncomputable def MainTheorem.FrequencyFilters.termTwo_D1_rowFiberProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  ∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
    (∑ x : termTwoD1FirstPairIndex data V,
      termTwoD1FirstPairCoeff data B F x *
        (if termTwoD1FirstPairRowFreq data x = freq then
          (1 : ℝ) else 0)) *
      ∑ y : termTwoD1CompanionPairIndex idx V,
        termTwoD1CompanionPairCoeff B F y *
          (if termTwoD1CompanionPairRowFreq data y = freq then
            (1 : ℝ) else 0)

open Boolean
/--
Term₂ D1 row-fiber regrouping: the sum over first/third pairs `x` and companion pairs `y` of
the coefficient products, restricted to pairs with equal row-3 and row-1 frequencies, equals
`termTwo_D1_rowFiberProduct` written out as a sum over the common frequency. This is the `(3,1)`
analogue of `MainTheorem.FrequencyFilters.termOne_D1_rowFiberRegroup`.
-/
theorem MainTheorem.FrequencyFilters.termTwo_D1_rowFiberRegroup
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termTwoD1FirstPairIndex data V,
        ∑ y : termTwoD1CompanionPairIndex idx V,
          termTwoD1FirstPairCoeff data B F x *
            termTwoD1CompanionPairCoeff B F y *
            (if termTwoD1FirstPairRowFreq data x =
                termTwoD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0)) =
      ∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        (∑ x : termTwoD1FirstPairIndex data V,
          termTwoD1FirstPairCoeff data B F x *
            (if termTwoD1FirstPairRowFreq data x = freq then
              (1 : ℝ) else 0)) *
          ∑ y : termTwoD1CompanionPairIndex idx V,
            termTwoD1CompanionPairCoeff B F y *
              (if termTwoD1CompanionPairRowFreq data y = freq then
                (1 : ℝ) else 0) := by
  classical
  exact
    sum_pair_coeff_if_freq_eq_eq_sum_fiber_mul
      (termTwoD1FirstPairCoeff data B F)
      (termTwoD1CompanionPairCoeff B F)
      (termTwoD1FirstPairRowFreq data)
      (termTwoD1CompanionPairRowFreq data)

open Boolean
/--
The Term₂ D1 first/third row fiber at `freq` is the Fourier coefficient at `freq` of the squared
zoom table pulled back along row `3` of the common-ambient coefficient map
`commonAmbientCoeffMap (termOneCreprFin data) 3`.
-/
theorem MainTheorem.FrequencyFilters.termTwo_D1_firstFiber_eq_rowThreePullbackSqCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    (∑ x : termTwoD1FirstPairIndex data V,
        termTwoD1FirstPairCoeff data B F x *
          (if termTwoD1FirstPairRowFreq data x = freq then
            (1 : ℝ) else 0)) =
      fourierCoeff B
        (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3) x)) ^ 2)
        freq := by
  classical
  let rowMap :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2) :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3
  let zoom : HVertex (Fin idx.1) V → ℝ := theorem213ZoomLevelTable F idx
  have hcoeff :=
    (fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if B hB rowMap rowMap
      zoom zoom freq).symm
  rw [show (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx (tupleLinearMapAction rowMap x)) ^ 2) =
        (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          zoom (tupleLinearMapAction rowMap x) * zoom (tupleLinearMapAction rowMap x)) by
          funext x
          rw [pow_two]]
  rw [← hcoeff]
  let summand : (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ := fun T1 T3 =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
      fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
        (if dualFrequencyAction rowMap (fun k => T1 k + T3 k) = freq then
          (1 : ℝ) else 0)
  have hreindex := sum_termTwoRankLayoutFrequency_pair_eq_sum data summand
  calc
    (∑ x : termTwoD1FirstPairIndex data V,
        termTwoD1FirstPairCoeff data B F x *
          (if termTwoD1FirstPairRowFreq data x = freq then
            (1 : ℝ) else 0))
        =
      ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        summand T1 T3 := by
          rw [← hreindex]
          simp only [termTwoD1FirstPairIndex, termTwoD1LayoutIndex,
            termTwoD1FirstPairCoeff, termTwoD1LayoutFrequency,
            termTwoD1FirstPairRowFreq, summand, rowMap,
            MainTheorem.Boundary.commonAmbientCoeffMap, Fintype.sum_prod_type]
          rfl
    _ =
      ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
        transportedPairCoeff B zoom zoom p *
          (if transportedPairFrequency rowMap rowMap p = freq then
            (1 : ℝ) else 0) := by
          simp only [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro T1 _
          apply Finset.sum_congr rfl
          intro T3 _
          rw [show transportedPairFrequency rowMap rowMap (T1, T3) =
              (fun i => dualFrequencyAction rowMap T1 i +
                dualFrequencyAction rowMap T3 i) by
            rfl]
          simp [summand, transportedPairCoeff, zoom, dualFrequencyAction_add]


end Grassmann.Pseudorandom
