import Grassmann.Pseudorandom.Lemma72.Disintegration.PrefixOuterCorrelation

/-!
# Lemma 7.2: the `P`/`Q` batch shear at a fixed prefix

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the private `P`/`Q` batches at a fixed common-coordinate
tuple are reindexed by the shear `termOneFixedPrefixPQBatchShear`, an involution over `F₂`
(it adds the M₁-private `Omega` part to the M₃-private one and `Delta_P` to `Delta_Q`).  This
file proves that the shear leaves the M₁ row factor unchanged and replaces the M₃ row factor by
its private-`Q` collapse, transports the product of the two coefficient squares accordingly,
and collects the averaging and Fubini lemmas used with it.

`Delta_P` and `Delta_Q` are the `P` and `Q` copies of the private `Δ_{[2:m]}` batch, and the
`Omega` parts are the copies of the `Ω₁ ∪ Ω₂` coordinates private to `M₁` and to `M₃`; the two
copies come from the Cauchy–Schwarz step that bounds `Term₁` of equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- For any fixed common-coordinate tuple, the shear acts on the private coordinates as the
simultaneous `Omega`/`Delta` shear acts on the clean-K batch coordinates. -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_outerDeltaCoordinates
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [Add V]
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    let outerOf :
        MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V →
          MainTheorem.Eq30.FinalStaticOuter data V :=
      fun values =>
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm pref,
              values.1.1.1),
            values.1.1.2)
    let sheared :=
      MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch
    let deltaOf :
        MainTheorem.Eq30.StaticDelta data V →
          CleanKStaticDeltaAssignment V data.HN.carriers.deltaTail :=
      fun delta coordinate =>
        delta (Fin.cast data.countsMatch.deltaTail_eq coordinate)
    (((MainTheorem.Eq30.termOneStaticCountEquiv data V) (outerOf sheared),
        deltaOf sheared.1.2),
      deltaOf sheared.2) =
      cleanKStaticPQBatchShearFun data.HN.carriers.g
        data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma
        data.HN.carriers.w V
        ((((MainTheorem.Eq30.termOneStaticCountEquiv data V) (outerOf batch),
            deltaOf batch.1.2),
          deltaOf batch.2)) := by
  rcases batch with ⟨⟨⟨first, third⟩, deltaP⟩, deltaQ⟩
  rfl

/-- Reconstructing the complete static assignment intertwines the
fixed-common-coordinate batch shear with the clean-K ambient shear. -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_staticAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    let outerOf :
        MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V →
          MainTheorem.Eq30.FinalStaticOuter data V :=
      fun values =>
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm pref,
              values.1.1.1),
            values.1.1.2)
    let sheared :=
      MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch
    let castStatic :
        HVertex (MainTheorem.Eq30.FinalStaticIndex data) V →
          HVertex (termOneD1StaticIndex data) V :=
      Equiv.arrowCongr
        (Basis26.NormalForm.finalStaticIndexEquivForm18 data)
        (Equiv.refl V)
    castStatic
        (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf sheared)
          gammaBarValues psiValues sheared.1.2 sheared.2) =
      cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2
        data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b V
        (castStatic
          (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf batch)
            gammaBarValues psiValues batch.1.2 batch.2)) := by
  rcases batch with ⟨⟨⟨first, third⟩, deltaP⟩, deltaQ⟩
  dsimp only
  let rawGammaBar : Fin data.HN.carriers.gammaBar → V :=
    (Equiv.arrowCongr (finCongr data.countsMatch.gammaBar_eq)
      (Equiv.refl V)).symm gammaBarValues
  let rawPsi : Fin data.HN.carriers.psi7b → V :=
    (Equiv.arrowCongr (finCongr data.countsMatch.psi7b_eq)
      (Equiv.refl V)).symm psiValues
  let rawDelta :
      MainTheorem.Eq30.StaticDelta data V →
        CleanKStaticDeltaAssignment V data.HN.carriers.deltaTail :=
    fun delta coordinate =>
      delta (Fin.cast data.countsMatch.deltaTail_eq coordinate)
  let outerOf :
      MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V →
        MainTheorem.Eq30.FinalStaticOuter data V :=
    fun values =>
      (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm pref,
            values.1.1.1),
          values.1.1.2)
  let castStatic :
      HVertex (MainTheorem.Eq30.FinalStaticIndex data) V →
        HVertex (termOneD1StaticIndex data) V :=
    Equiv.arrowCongr
      (Basis26.NormalForm.finalStaticIndexEquivForm18 data)
      (Equiv.refl V)
  have hcast
      (values : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
      castStatic
          (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf values)
            gammaBarValues psiValues values.1.2 values.2) =
        cleanKStaticAssignmentOfPQBatch data.HN.carriers.g
          data.HN.carriers.rRows data.HN.carriers.v
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b V rawGammaBar rawPsi
          ((((MainTheorem.Eq30.termOneStaticCountEquiv data V)
              (outerOf values), rawDelta values.1.2),
            rawDelta values.2)) := by
    funext coordinate
    rcases coordinate with
      ((((((((g | r) | v) | (deltaP' | deltaQ')) |
        (omega1P | omega1Q)) | (omega2P | omega2Q)) |
        gamma) | gammaBar) | w) | psi <;> rfl
  let values : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V :=
    (((first, third), deltaP), deltaQ)
  let sheared :=
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V values
  change
    castStatic
        (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf sheared)
          gammaBarValues psiValues sheared.1.2 sheared.2) =
      cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2
        data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b V
        (castStatic
          (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf values)
            gammaBarValues psiValues values.1.2 values.2))
  rw [hcast sheared, hcast values]
  rw [MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_outerDeltaCoordinates
    data V pref values]
  exact cleanKStaticPQBatchShear_reconstruct data.HN.carriers.g
    data.HN.carriers.rRows data.HN.carriers.v data.HN.carriers.deltaTail
    data.HN.carriers.omega1 data.HN.carriers.omega2
    data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
    data.HN.carriers.psi7b V rawGammaBar rawPsi
    ((((MainTheorem.Eq30.termOneStaticCountEquiv data V) (outerOf values),
        rawDelta values.1.2),
      rawDelta values.2))

/-- After the `P`/`Q` batch shear, the reconstructed static assignment gives the same M₁ row
factor, and the M₃ row factor of the private-`Q` collapsed assignment.  Both laws are used
together when the phase space is reindexed in the proof of Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_rowFactors
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    let outerOf :
        MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V →
          MainTheorem.Eq30.FinalStaticOuter data V :=
      fun values =>
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm pref,
              values.1.1.1),
            values.1.1.2)
    let sheared :=
      MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch
    let castStatic :
        HVertex (MainTheorem.Eq30.FinalStaticIndex data) V →
          HVertex (termOneD1StaticIndex data) V :=
      Equiv.arrowCongr
        (Basis26.NormalForm.finalStaticIndexEquivForm18 data)
        (Equiv.refl V)
    let before := castStatic
      (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf batch)
        gammaBarValues psiValues batch.1.2 batch.2)
    let after := castStatic
      (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf sheared)
        gammaBarValues psiValues sheared.1.2 sheared.2)
    termOneD1CommonAmbientSplitRowFactor data F 0 after live =
        termOneD1CommonAmbientSplitRowFactor data F 0 before live ∧
      termOneD1CommonAmbientSplitRowFactor data F 2 after live =
        termOneD1CommonAmbientSplitRowFactor data F 2
          (cleanKStaticPrivateQCollapse data.HN.carriers.g
            data.HN.carriers.rRows data.HN.carriers.v
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.gamma
            data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b V before) live := by
  dsimp only
  rw [MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_staticAssignment
    data pref gammaBarValues psiValues batch]
  constructor
  · exact
      termOneD1CommonAmbientSplitRowFactor_zero_cleanKStaticPQShear
        data F _ live
  · exact
      termOneD1CommonAmbientSplitRowFactor_two_cleanKStaticPQShear_eq_collapse
        data F _ live

/-- The `P`/`Q` batch shear transports the product of the M₁ and M₃ partial-Fourier
coefficient squares: row zero is unchanged, and row two is read on the private-`Q` collapsed
static assignment.  The coefficients are not expanded.  This is used before the reindexing of
the Term₁ roles in Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_coefficientSquares
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V)
    (firstFrequency thirdFrequency : HVertex (termOneD1LiveIndex data) V) :
    let outerOf :
        MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V →
          MainTheorem.Eq30.FinalStaticOuter data V :=
      fun values =>
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm pref,
              values.1.1.1),
            values.1.1.2)
    let sheared :=
      MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch
    let castStatic :
        HVertex (MainTheorem.Eq30.FinalStaticIndex data) V →
          HVertex (termOneD1StaticIndex data) V :=
      Equiv.arrowCongr
        (Basis26.NormalForm.finalStaticIndexEquivForm18 data)
        (Equiv.refl V)
    let before := castStatic
      (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf batch)
        gammaBarValues psiValues batch.1.2 batch.2)
    let after := castStatic
      (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf sheared)
        gammaBarValues psiValues sheared.1.2 sheared.2)
    let collapsed :=
      cleanKStaticPrivateQCollapse data.HN.carriers.g
        data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma
        data.HN.carriers.gammaBar data.HN.carriers.w
        data.HN.carriers.psi7b V before
    fourierCoeff B
          (termOneD1CommonAmbientSplitRowFactor data F 0 after)
          firstFrequency ^ 2 *
        fourierCoeff B
          (termOneD1CommonAmbientSplitRowFactor data F 2 after)
          thirdFrequency ^ 2 =
      fourierCoeff B
          (termOneD1CommonAmbientSplitRowFactor data F 0 before)
          firstFrequency ^ 2 *
      fourierCoeff B
          (termOneD1CommonAmbientSplitRowFactor data F 2 collapsed)
          thirdFrequency ^ 2 := by
  dsimp only
  apply congrArg₂ (fun first third : ℝ => first ^ 2 * third ^ 2)
  · unfold fourierCoeff
    apply congrArg Probability.avg
    funext live
    have hrow :=
      (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_rowFactors
        data F pref gammaBarValues psiValues batch live).1
    rw [hrow]
  · unfold fourierCoeff
    apply congrArg Probability.avg
    funext live
    have hrow :=
      (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_rowFactors
        data F pref gammaBarValues psiValues batch live).2
    rw [hrow]

/-- The `P`/`Q` batch shear at a fixed common-coordinate tuple as an equivalence of
`TermOneFixedPrefixPQBatch data V` with itself; it is its own inverse
(`termOneFixedPrefixPQBatchShearFun_involutive`). -/
def MainTheorem.Eq30.termOneFixedPrefixPQBatchShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V] :
    MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V ≃
      MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V where
  toFun := MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V
  invFun := MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V
  left_inv :=
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_involutive data V
  right_inv :=
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_involutive data V

/-- Uniform averaging over the four fixed-common-coordinate private batches
is invariant under their simultaneous P/Q shear. -/
theorem MainTheorem.Eq30.avg_comp_termOneFixedPrefixPQBatchShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (f : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V → ℝ) :
    Probability.avg (fun batch =>
        f (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear data V batch)) =
      Probability.avg f := by
  exact avg_comp_equiv
    (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear data V) f

/-- An equivalence of a four-factor product reindexes the corresponding
nested uniform averages. -/
theorem avg_avg_avg_avg_comp_equiv
    {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (e : (((α × β) × γ) × δ) ≃ (((α × β) × γ) × δ))
    (f : (((α × β) × γ) × δ) → ℝ) :
    Probability.avg (fun a : α =>
      Probability.avg (fun b : β =>
        Probability.avg (fun c : γ =>
          Probability.avg (fun d : δ => f (e (((a, b), c), d)))))) =
      Probability.avg (fun a : α =>
        Probability.avg (fun b : β =>
          Probability.avg (fun c : γ =>
            Probability.avg (fun d : δ => f (((a, b), c), d))))) := by
  let nestedAvg := fun (weight : (((α × β) × γ) × δ) → ℝ) =>
    Probability.avg (fun a : α =>
      Probability.avg (fun b : β =>
        Probability.avg (fun c : γ =>
          Probability.avg (fun d : δ => weight (((a, b), c), d)))))
  have nestedAvg_eq_avg (weight : (((α × β) × γ) × δ) → ℝ) :
      nestedAvg weight = Probability.avg weight := by
    unfold nestedAvg
    calc
      _ = Probability.avg (fun pair : α × β =>
          Probability.avg (fun c : γ =>
            Probability.avg (fun d : δ => weight ((pair, c), d)))) := by
        exact (Probability.avg_prod_eq_avg_avg
          (fun a b =>
            Probability.avg (fun c =>
              Probability.avg (fun d => weight (((a, b), c), d))))).symm
      _ = Probability.avg (fun pair : (α × β) × γ =>
          Probability.avg (fun d : δ => weight (pair, d))) := by
        exact (Probability.avg_prod_eq_avg_avg
          (fun pair c => Probability.avg (fun d => weight ((pair, c), d)))).symm
      _ = Probability.avg weight := by
        exact (Probability.avg_prod_eq_avg_avg
          (fun pair d => weight (pair, d))).symm
  calc
    nestedAvg (fun batch => f (e batch)) =
        Probability.avg (fun batch => f (e batch)) :=
      nestedAvg_eq_avg
        (fun batch : (((α × β) × γ) × δ) => f (e batch))
    _ = Probability.avg f := avg_comp_equiv e f
    _ = nestedAvg f := (nestedAvg_eq_avg f).symm

/-- Moving two finite sums inside four uniform averages: the Fubini step, at fixed batches,
for the two anchor and two difference variables in the square product of Lemma 7.2. -/
theorem sum_sum_avg_avg_avg_avg_eq_avg_avg_avg_avg_sum_sum
    {Source Residual A B C D : Type*}
    [Fintype Source] [Fintype Residual]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (weight : Source → Residual → A → B → C → D → ℝ) :
    (∑ source, ∑ residual,
      Probability.avg (fun a =>
        Probability.avg (fun b =>
          Probability.avg (fun c =>
            Probability.avg (fun d =>
              weight source residual a b c d))))) =
      Probability.avg (fun a =>
        Probability.avg (fun b =>
          Probability.avg (fun c =>
            Probability.avg (fun d =>
              ∑ source, ∑ residual,
                weight source residual a b c d)))) := by
  simp only [← Probability.avg_sum_comm]

/-- Four independent finite averages factor a product whose first term uses
the first and third variables and whose second term uses the other two. -/
theorem avg_avg_avg_avg_mul_separable
    {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (first : A → C → ℝ) (second : B → D → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun c : C =>
          Probability.avg (fun d : D => first a c * second b d)))) =
      Probability.avg (fun a : A => Probability.avg (first a)) *
        Probability.avg (fun b : B => Probability.avg (second b)) := by
  let secondAvg := Probability.avg (fun b : B => Probability.avg (second b))
  have hinner (a : A) (c : C) :
      Probability.avg (fun b : B =>
          Probability.avg (fun d : D => first a c * second b d)) =
        first a c * secondAvg := by
    unfold secondAvg
    simp_rw [Probability.avg_mul_left]
  calc
    _ = Probability.avg (fun a : A =>
          Probability.avg (fun c : C =>
            Probability.avg (fun b : B =>
              Probability.avg (fun d : D => first a c * second b d)))) := by
        apply congrArg Probability.avg
        funext a
        rw [Probability.avg_avg_comm (α := B) (β := C)]
    _ = _ := by
      simp_rw [hinner]
      simp_rw [avg_mul_right]
      rfl

/-- The four-average factorization `avg_avg_avg_avg_mul_separable` inside three outer
averages, in the nesting used in the proof of Lemma 7.2. -/
theorem avg_threeFiberwise_four_mul_separable
    {O₁ O₂ O₃ A B C D : Type*}
    [Fintype O₁] [Fintype O₂] [Fintype O₃]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (first : O₁ → O₂ → O₃ → A → C → ℝ)
    (second : O₁ → O₂ → O₃ → B → D → ℝ) :
    Probability.avg (fun outer₁ : O₁ =>
      Probability.avg (fun outer₂ : O₂ =>
        Probability.avg (fun outer₃ : O₃ =>
          Probability.avg (fun a : A =>
            Probability.avg (fun b : B =>
              Probability.avg (fun c : C =>
                Probability.avg (fun d : D =>
                  first outer₁ outer₂ outer₃ a c *
                    second outer₁ outer₂ outer₃ b d))))))) =
      Probability.avg (fun outer₁ : O₁ =>
        Probability.avg (fun outer₂ : O₂ =>
          Probability.avg (fun outer₃ : O₃ =>
            Probability.avg (fun a : A =>
                Probability.avg (first outer₁ outer₂ outer₃ a)) *
              Probability.avg (fun b : B =>
                Probability.avg (second outer₁ outer₂ outer₃ b))))) := by
  apply congrArg Probability.avg
  funext outer₁
  apply congrArg Probability.avg
  funext outer₂
  apply congrArg Probability.avg
  funext outer₃
  exact avg_avg_avg_avg_mul_separable
    (first outer₁ outer₂ outer₃) (second outer₁ outer₂ outer₃)

/-- Weighted Fubini, in the nesting that arises after the two fixed-live Fourier squares are
expanded in the proof of Lemma 7.2. -/
theorem avg_threeFiberwise_four_weighted_mul_separable
    {O₁ O₂ O₃ A B C D : Type*}
    [Fintype O₁] [Fintype O₂] [Fintype O₃]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (firstWeight thirdWeight : ℝ)
    (first : O₁ → O₂ → O₃ → A → C → ℝ)
    (third : O₁ → O₂ → O₃ → B → D → ℝ) :
    Probability.avg (fun outer₁ : O₁ =>
      Probability.avg (fun outer₂ : O₂ =>
        Probability.avg (fun outer₃ : O₃ =>
          Probability.avg (fun a : A =>
            Probability.avg (fun b : B =>
              Probability.avg (fun c : C =>
                Probability.avg (fun d : D =>
                  firstWeight * first outer₁ outer₂ outer₃ a c *
                    (thirdWeight * third outer₁ outer₂ outer₃ b d)))))))) =
      firstWeight * thirdWeight *
        Probability.avg (fun outer₁ : O₁ =>
          Probability.avg (fun outer₂ : O₂ =>
            Probability.avg (fun outer₃ : O₃ =>
              Probability.avg (fun a : A =>
                  Probability.avg (first outer₁ outer₂ outer₃ a)) *
                Probability.avg (fun b : B =>
                  Probability.avg (third outer₁ outer₂ outer₃ b))))) := by
  rw [avg_threeFiberwise_four_mul_separable
    (fun outer₁ outer₂ outer₃ a c =>
      firstWeight * first outer₁ outer₂ outer₃ a c)
    (fun outer₁ outer₂ outer₃ b d =>
      thirdWeight * third outer₁ outer₂ outer₃ b d)]
  simp_rw [Probability.avg_mul_left]
  have hpoint (outer₁ : O₁) (outer₂ : O₂) (outer₃ : O₃) :
      firstWeight *
            Probability.avg (fun a : A =>
              Probability.avg (fun c : C => first outer₁ outer₂ outer₃ a c)) *
          (thirdWeight *
            Probability.avg (fun b : B =>
              Probability.avg (fun d : D => third outer₁ outer₂ outer₃ b d))) =
        firstWeight * thirdWeight *
          (Probability.avg (fun a : A =>
              Probability.avg (fun c : C => first outer₁ outer₂ outer₃ a c)) *
            Probability.avg (fun b : B =>
              Probability.avg (fun d : D => third outer₁ outer₂ outer₃ b d))) := by
    ring
  simp_rw [hpoint]
  simp_rw [Probability.avg_mul_left]

/-- Four fixed Fourier weights pulled out of the seven jointly sheared batch averages; the
M₁ and M₃ character factors stay together. -/
theorem avg_six_avg_weighted_mul_joint
    {A B C D E F G : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] [Fintype G]
    (firstWeight₁ firstWeight₂ thirdWeight₁ thirdWeight₂ : ℝ)
    (first : A → B → C → D → E → F → ℝ)
    (third : A → B → C → D → E → G → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun c : C =>
          Probability.avg (fun d : D =>
            Probability.avg (fun e : E =>
              Probability.avg (fun f : F =>
                firstWeight₁ * firstWeight₂ * first a b c d e f *
                  (thirdWeight₁ * thirdWeight₂ *
                    Probability.avg (third a b c d e)))))))) =
      firstWeight₁ * firstWeight₂ * thirdWeight₁ * thirdWeight₂ *
        Probability.avg (fun a : A =>
          Probability.avg (fun b : B =>
            Probability.avg (fun c : C =>
              Probability.avg (fun d : D =>
                Probability.avg (fun e : E =>
                  Probability.avg (fun f : F =>
                    Probability.avg (fun g : G =>
                      first a b c d e f * third a b c d e g))))))) := by
  have hpoint (a : A) (b : B) (c : C) (d : D) (e : E) (f : F) :
      firstWeight₁ * firstWeight₂ * first a b c d e f *
          (thirdWeight₁ * thirdWeight₂ *
            Probability.avg (third a b c d e)) =
        Probability.avg (fun g : G =>
          (firstWeight₁ * firstWeight₂ * thirdWeight₁ * thirdWeight₂) *
            (first a b c d e f * third a b c d e g)) := by
    rw [← Probability.avg_mul_left]
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext g
    ring
  simp_rw [hpoint]
  exact avg_seven_mul_left
    (firstWeight₁ * firstWeight₂ * thirdWeight₁ * thirdWeight₂)
    (fun a b c d e f g =>
      first a b c d e f * third a b c d e g)


end Grassmann.Pseudorandom
