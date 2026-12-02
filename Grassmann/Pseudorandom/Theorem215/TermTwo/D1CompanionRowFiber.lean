import Grassmann.Pseudorandom.Theorem215.TermTwo.D1LayoutIndex

/-!
# Row fibers for Term₂ D1 and the row-2 range guard for Term₁ D1

Part of the proofs of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). Row `s` means the common-ambient coefficient
map `commonAmbientCoeffMap (termOneCreprFin data) s`.

For Term₂ (Lemma 7.3), the first/third pair is read through row 3 and the companion pair through
row 1. The file proves that the companion fiber is the Fourier coefficient of the squared zoom
table pulled back along row 1, bounds its absolute value by the average of the squared zoom
table, deduces the triangle bound on the row-fiber sum, and rewrites the Term₂ rank-layout sum
over pairs.

For Term₁ (Lemma 7.2), it proves that the row-2 frequencies of companion pairs are exactly the
range of the row-2 map, that a first/third pair whose row-0 frequency lies in this range
satisfies the `Q,D,N` overlap constraint, the resulting bound on the guarded absolute first
fiber, and the rewriting of the Term₁ rank-layout sum over pairs.

Statements with the hypothesis `hb : data.form18Basis = data.migratedForm18Basis` assume that
the form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The Term₂ D1 companion fiber at `freq` is the Fourier coefficient at `freq` of the squared zoom
table pulled back along row 1.
-/
theorem MainTheorem.FrequencyFilters.termTwo_D1_companionFiber_eq_rowOnePullbackSqCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    (∑ y : termTwoD1CompanionPairIndex idx V,
        termTwoD1CompanionPairCoeff B F y *
          (if termTwoD1CompanionPairRowFreq data y = freq then
            (1 : ℝ) else 0)) =
      fourierCoeff B
        (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1) x)) ^ 2)
        freq := by
  classical
  let rowMap :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2) :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1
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
  simp only [termTwoD1CompanionPairIndex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  have hcoeffEq :
      termTwoD1CompanionPairCoeff B F (T2, T4) =
        transportedPairCoeff B zoom zoom (T2, T4) := by
    simp [termTwoD1CompanionPairCoeff, transportedPairCoeff, zoom]
  have hfreqEq :
      termTwoD1CompanionPairRowFreq data (T2, T4) =
        transportedPairFrequency rowMap rowMap (T2, T4) := by
    dsimp [termTwoD1CompanionPairRowFreq, transportedPairFrequency, rowMap,
      MainTheorem.Boundary.commonAmbientCoeffMap]
    rw [dualFrequencyAction_add]
    ext i
    rfl
  rw [hcoeffEq, hfreqEq]

open Boolean
/--
The absolute value of the Term₂ D1 companion fiber at any frequency is at most the average of
the squared zoom table; the Term₂ analogue of
`MainTheorem.FrequencyFilters.termOne_D1_companionFiber_abs_le_zoomAvgSq`.
-/
theorem MainTheorem.FrequencyFilters.termTwo_D1_companionFiber_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    |∑ y : termTwoD1CompanionPairIndex idx V,
        termTwoD1CompanionPairCoeff B F y *
          (if termTwoD1CompanionPairRowFreq data y = freq then
            (1 : ℝ) else 0)| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  convert
    MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_abs_le_zoomAvgSq
      data B hB F 1 freq using 1
  simp only [termTwoD1CompanionPairIndex, termTwoD1CompanionPairCoeff,
    termTwoD1CompanionPairRowFreq, Fintype.sum_prod_type]
  rfl

open Boolean
/--
The Term₂ D1 signed pair sum over pairs with equal row-3 and row-1 frequencies is at most the sum
over frequencies of the absolute value of the row-3 first/third fiber, times the average of the
squared zoom table. The companion fiber is bounded by
`MainTheorem.FrequencyFilters.termTwo_D1_companionFiber_abs_le_zoomAvgSq`.
-/
theorem MainTheorem.FrequencyFilters.termTwo_D1_rowFiber_le_sum_abs_firstFiber_mul_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termTwoD1FirstPairIndex data V,
        ∑ y : termTwoD1CompanionPairIndex idx V,
          termTwoD1FirstPairCoeff data B F x *
            termTwoD1CompanionPairCoeff B F y *
            (if termTwoD1FirstPairRowFreq data x =
                termTwoD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0)) ≤
      (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        |∑ x : termTwoD1FirstPairIndex data V,
          termTwoD1FirstPairCoeff data B F x *
            (if termTwoD1FirstPairRowFreq data x = freq then
              (1 : ℝ) else 0)|) *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  exact
    sum_pair_coeff_if_freq_eq_le_sum_abs_fiber_mul_bound
      (termTwoD1FirstPairCoeff data B F)
      (termTwoD1CompanionPairCoeff B F)
      (termTwoD1FirstPairRowFreq data)
      (termTwoD1CompanionPairRowFreq data)
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      (fun freq =>
        MainTheorem.FrequencyFilters.termTwo_D1_companionFiber_abs_le_zoomAvgSq
          data B hB F freq)

open Boolean
/--
The Term₂ D1 sum over rank layouts of `T₁, T₃` and over `T₂, T₄`, restricted to equal row-3 and
row-1 frequencies, equals the same sum over first/third pairs and companion pairs; the Term₂
analogue of `MainTheorem.FrequencyFilters.termOne_D1_rowZeroSurface_eq_rowFiberLHS`.
-/
theorem MainTheorem.FrequencyFilters.termTwo_D1_rowThreeSurface_eq_rowFiberLHS
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
            ∑ left1 :
              Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                        data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma3 data.HN.carriers.phi5
                      data.HN.carriers.psi7a,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                        data.HN.carriers.sigma4 data.HN.carriers.phi6
                        data.HN.carriers.delta1,
                      let T1 : Fin idx.1 → V :=
                        termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 1)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 3)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0) =
      ∑ x : termTwoD1FirstPairIndex data V,
        ∑ y : termTwoD1CompanionPairIndex idx V,
          termTwoD1FirstPairCoeff data B F x *
            termTwoD1CompanionPairCoeff B F y *
            (if termTwoD1FirstPairRowFreq data x =
                termTwoD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0) := by
  classical
  simp only [termTwoD1FirstPairIndex, termTwoD1LayoutIndex,
    termTwoD1CompanionPairIndex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pref1 _
  apply Finset.sum_congr rfl
  intro Qt1 _
  apply Finset.sum_congr rfl
  intro shared1 _
  apply Finset.sum_congr rfl
  intro left1 _
  apply Finset.sum_congr rfl
  intro pref2 _
  apply Finset.sum_congr rfl
  intro Qt2 _
  apply Finset.sum_congr rfl
  intro shared2 _
  apply Finset.sum_congr rfl
  intro left2 _
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  let x : termTwoD1FirstPairIndex data V :=
    (((pref1, Qt1), (shared1, left1)), ((pref2, Qt2), (shared2, left2)))
  by_cases h :
      termTwoD1FirstPairRowFreq data x =
        termTwoD1CompanionPairRowFreq data (T2, T4)
  · rw [ite_eq_left h]
    have hsymm :
        dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
              (fun k =>
                  termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                    termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2 k) := h.symm
    rw [ite_eq_left hsymm]
    simp [termTwoD1FirstPairCoeff, termTwoD1CompanionPairCoeff,
      termTwoD1LayoutFrequency, mul_assoc]
  · rw [ite_eq_right h]
    have hne :
        ¬ dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
              (fun k =>
                termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                  termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2 k) := by
      intro hrow
      exact h hrow.symm
    rw [ite_eq_right hne]
    simp

open Boolean
/--
The set of row-2 frequencies `row₂(T₂ + T₄)` of companion pairs is the range of the row-2 map:
one inclusion takes `T = T₂ + T₄`, the other the pair `(T, 0)`.
-/
theorem termOneD1CompanionPairRowFreq_range_eq_rowTwoRange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] :
    Set.range (fun y : termOneD1CompanionPairIndex idx V =>
        termOneD1CompanionPairRowFreq data y) =
      Set.range (fun T : Fin idx.1 → V =>
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) T) := by
  ext freq
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fun k => y.1 k + y.2 k, rfl⟩
  · rintro ⟨T, rfl⟩
    refine ⟨(T, fun _ => 0), ?_⟩
    simp [termOneD1CompanionPairRowFreq]

open Boolean
/--
If the row-0 frequency of a Term₁ D1 first/third pair lies in the range of the row-2 companion
frequencies, then the pair satisfies the `Q,D,N` overlap constraint `termOneD1FirstPairQDN`
(the pair form of `MainTheorem.FourierBounds.termOne_rowZeroRange_imp_QDN_eq`).
-/
theorem termOneD1FirstPairRowFreq_support_imp_QDN
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (x : termOneD1FirstPairIndex data V)
    (hfreq :
      termOneD1FirstPairRowFreq data x ∈
        Set.range (fun y : termOneD1CompanionPairIndex idx V =>
          termOneD1CompanionPairRowFreq data y)) :
    termOneD1FirstPairQDN data x := by
  classical
  rcases x with ⟨⟨⟨pref1, Qt1⟩, ⟨shared1, left1⟩⟩,
    ⟨⟨pref2, Qt2⟩, ⟨shared2, left2⟩⟩⟩
  have hrow :
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) ∈
        Set.range (fun T : Fin idx.1 → V =>
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) T) := by
    rw [← termOneD1CompanionPairRowFreq_range_eq_rowTwoRange data]
    simpa [termOneD1FirstPairRowFreq, termOneD1LayoutFrequency] using hfreq
  simpa [termOneD1FirstPairQDN] using
    MainTheorem.FourierBounds.termOne_rowZeroRange_imp_QDN_eq data hb pref1 pref2
      Qt1 Qt2 shared1 shared2 left1 left2 hrow

open Boolean
/--
The sum over frequencies of the absolute value of the guarded first/third fiber is at most
`∑_x |termOneD1FirstPairCoeff x| * termOneD1FirstPairQDNIndicator x`, since every pair whose
row-0 frequency lies in the row-2 range satisfies the `Q,D,N` overlap constraint.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_supportedFirstFiber_abs_le_QDNSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        |(∑ x : termOneD1FirstPairIndex data V,
            termOneD1FirstPairCoeff data B F x *
              (if termOneD1FirstPairRowFreq data x = freq then
                (1 : ℝ) else 0)) *
          (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
              termOneD1CompanionPairRowFreq data y) then
            (1 : ℝ) else 0)|) ≤
      ∑ x : termOneD1FirstPairIndex data V,
        |termOneD1FirstPairCoeff data B F x| *
          termOneD1FirstPairQDNIndicator data x := by
  classical
  let support : (Fin (Fintype.card data.form18BasisIndex) → V) → Prop := fun freq =>
    freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
      termOneD1CompanionPairRowFreq data y)
  let coeff : termOneD1FirstPairIndex data V → ℝ :=
    termOneD1FirstPairCoeff data B F
  let rowFreq : termOneD1FirstPairIndex data V →
      (Fin (Fintype.card data.form18BasisIndex) → V) :=
    termOneD1FirstPairRowFreq data
  calc
    (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        |(∑ x : termOneD1FirstPairIndex data V,
            termOneD1FirstPairCoeff data B F x *
              (if termOneD1FirstPairRowFreq data x = freq then
                (1 : ℝ) else 0)) *
          (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
              termOneD1CompanionPairRowFreq data y) then
            (1 : ℝ) else 0)|)
        ≤ ∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
            ∑ x : termOneD1FirstPairIndex data V,
              |coeff x *
                (if rowFreq x = freq then (1 : ℝ) else 0) *
                (if support freq then (1 : ℝ) else 0)| := by
          apply Finset.sum_le_sum
          intro freq _
          calc
            |(∑ x : termOneD1FirstPairIndex data V,
                termOneD1FirstPairCoeff data B F x *
                  (if termOneD1FirstPairRowFreq data x = freq then
                    (1 : ℝ) else 0)) *
              (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
                  termOneD1CompanionPairRowFreq data y) then
                (1 : ℝ) else 0)|
                =
              |∑ x : termOneD1FirstPairIndex data V,
                coeff x *
                  (if rowFreq x = freq then (1 : ℝ) else 0) *
                  (if support freq then (1 : ℝ) else 0)| := by
                  rw [Finset.sum_mul]
            _ ≤ ∑ x : termOneD1FirstPairIndex data V,
                |coeff x *
                  (if rowFreq x = freq then (1 : ℝ) else 0) *
                  (if support freq then (1 : ℝ) else 0)| :=
                  Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : termOneD1FirstPairIndex data V,
          ∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
            |coeff x *
              (if rowFreq x = freq then (1 : ℝ) else 0) *
              (if support freq then (1 : ℝ) else 0)| := by
          rw [Finset.sum_comm]
    _ = ∑ x : termOneD1FirstPairIndex data V,
          |coeff x| * (if support (rowFreq x) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_eq_single (rowFreq x)]
          · by_cases hs : support (rowFreq x)
            · simp [hs]
            · simp [hs]
          · intro freq _ hfreq
            have hne : rowFreq x ≠ freq := fun h => hfreq h.symm
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ (rowFreq x)))
    _ ≤ ∑ x : termOneD1FirstPairIndex data V,
        |termOneD1FirstPairCoeff data B F x| *
          termOneD1FirstPairQDNIndicator data x := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hs : support (rowFreq x)
          · have hqdn : termOneD1FirstPairQDN data x :=
              termOneD1FirstPairRowFreq_support_imp_QDN data hb x hs
            simp [termOneD1FirstPairQDNIndicator, coeff, rowFreq, hs, hqdn]
          · by_cases hqdn : termOneD1FirstPairQDN data x
            · simp [termOneD1FirstPairQDNIndicator, coeff, rowFreq, hs, hqdn, abs_nonneg]
            · simp [termOneD1FirstPairQDNIndicator, coeff, rowFreq, hs, hqdn]

open Boolean
/--
The Term₁ D1 sum over rank layouts of `T₁, T₃` and over `T₂, T₄`, restricted to equal row-0 and
row-2 frequencies, equals the same sum over first/third pairs and companion pairs (no range
guard). The left side is the form produced by
`MainTheorem.RoleReindexing.termOneRankLayoutPair_staticLiveIndicators_eq_rowZeroFilter`.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_rowZeroSurface_eq_rowFiberLHS
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
            ∑ left1 :
              Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.v + data.HN.carriers.gammaBar) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right) +
                      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 0)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0) =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
            (if termOneD1FirstPairRowFreq data x =
                termOneD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0) := by
  classical
  simp only [termOneD1FirstPairIndex, termOneD1LayoutIndex,
    termOneD1CompanionPairIndex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pref1 _
  apply Finset.sum_congr rfl
  intro Qt1 _
  apply Finset.sum_congr rfl
  intro shared1 _
  apply Finset.sum_congr rfl
  intro left1 _
  apply Finset.sum_congr rfl
  intro pref2 _
  apply Finset.sum_congr rfl
  intro Qt2 _
  apply Finset.sum_congr rfl
  intro shared2 _
  apply Finset.sum_congr rfl
  intro left2 _
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  let x : termOneD1FirstPairIndex data V :=
    (((pref1, Qt1), (shared1, left1)), ((pref2, Qt2), (shared2, left2)))
  by_cases h :
      termOneD1FirstPairRowFreq data x =
        termOneD1CompanionPairRowFreq data (T2, T4)
  · rw [ite_eq_left h]
    have hsymm :
        dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k =>
                  termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                    termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) := h.symm
    rw [ite_eq_left hsymm]
    simp [termOneD1FirstPairCoeff, termOneD1CompanionPairCoeff,
      termOneD1LayoutFrequency, mul_assoc]
  · rw [ite_eq_right h]
    have hne :
        ¬ dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k =>
                termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                  termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) := by
      intro hrow
      exact h hrow.symm
    rw [ite_eq_right hne]
    simp


end Grassmann.Pseudorandom
