import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierTransport

/-!
# Source fibers of transported coefficients in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). A form-(18) ("raw") coefficient transported from
basis-(26) ("semantic") frequencies is the sum of the source coefficients over the fiber cut out
by its semantic static and live source frequencies (`form18Coefficient_eq_paperSourceFiber`);
the live coordinates are the §7 variables `K₁, …, K₄`, the static ones are held fixed. This
row-by-row statement is used for the common-prefix character kernel of the first term `Term₁`
of equation (30). The file also proves the finite Fubini identities used to sum over such
fibers.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Finite Fubini for one source fiber with an additional source-side condition: summing over the
target frequency evaluates `weight` at the source frequency,
`∑ t, (∑ s, a s · [freq s = t ∧ cond s]) · w t = ∑ s, a s · [cond s] · w (freq s)`. -/
theorem sum_sourceFiber_guard_mul
    {Source Target : Type*}
    [Fintype Source] [Fintype Target] [DecidableEq Target]
    (amplitude : Source → ℝ) (frequency : Source → Target)
    (condition : Source → Prop) [DecidablePred condition]
    (weight : Target → ℝ) :
    (∑ target,
        (∑ source,
          amplitude source *
            (if frequency source = target ∧ condition source then 1 else 0)) *
          weight target) =
      ∑ source,
        amplitude source * (if condition source then 1 else 0) *
          weight (frequency source) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro source _
  by_cases hcondition : condition source
  · simp [hcondition]
  · simp [hcondition]

/-- Fourfold finite Fubini for the joint static-frequency fiber. The four
target-frequency sums are replaced by four source-frequency sums; the source-side live
conditions stay inside their indicators. -/
theorem sum_four_sourceFiber_guards_mul
    {T₁ T₂ T₃ T₄ S : Type*}
    [Fintype T₁] [Fintype T₂] [Fintype T₃] [Fintype T₄]
    [Fintype S] [DecidableEq S]
    (a₁ : T₁ → ℝ) (a₂ : T₂ → ℝ) (a₃ : T₃ → ℝ) (a₄ : T₄ → ℝ)
    (f₁ : T₁ → S) (f₂ : T₂ → S) (f₃ : T₃ → S) (f₄ : T₄ → S)
    (q₁ : T₁ → Prop) (q₂ : T₂ → Prop)
    (q₃ : T₃ → Prop) (q₄ : T₄ → Prop)
    [DecidablePred q₁] [DecidablePred q₂]
    [DecidablePred q₃] [DecidablePred q₄]
    (weight : S → S → S → S → ℝ) :
    (∑ s₄, ∑ s₃, ∑ s₂, ∑ s₁,
      ((∑ t₁, a₁ t₁ *
          (if f₁ t₁ = s₁ ∧ q₁ t₁ then 1 else 0)) *
          (∑ t₂, a₂ t₂ *
            (if f₂ t₂ = s₂ ∧ q₂ t₂ then 1 else 0)) *
        (∑ t₃, a₃ t₃ *
          (if f₃ t₃ = s₃ ∧ q₃ t₃ then 1 else 0)) *
      (∑ t₄, a₄ t₄ *
        (if f₄ t₄ = s₄ ∧ q₄ t₄ then 1 else 0))) *
        weight s₁ s₂ s₃ s₄) =
      ∑ t₄, ∑ t₃, ∑ t₂, ∑ t₁,
        ((a₁ t₁ * (if q₁ t₁ then 1 else 0)) *
            (a₂ t₂ * (if q₂ t₂ then 1 else 0)) *
          (a₃ t₃ * (if q₃ t₃ then 1 else 0)) *
        (a₄ t₄ * (if q₄ t₄ then 1 else 0))) *
          weight (f₁ t₁) (f₂ t₂) (f₃ t₃) (f₄ t₄) := by
  classical
  let fiber₁ := fun s₁ => ∑ t₁, a₁ t₁ *
    (if f₁ t₁ = s₁ ∧ q₁ t₁ then 1 else 0)
  let fiber₂ := fun s₂ => ∑ t₂, a₂ t₂ *
    (if f₂ t₂ = s₂ ∧ q₂ t₂ then 1 else 0)
  let fiber₃ := fun s₃ => ∑ t₃, a₃ t₃ *
    (if f₃ t₃ = s₃ ∧ q₃ t₃ then 1 else 0)
  let fiber₄ := fun s₄ => ∑ t₄, a₄ t₄ *
    (if f₄ t₄ = s₄ ∧ q₄ t₄ then 1 else 0)
  change (∑ s₄, ∑ s₃, ∑ s₂, ∑ s₁,
    fiber₁ s₁ * fiber₂ s₂ * fiber₃ s₃ * fiber₄ s₄ *
      weight s₁ s₂ s₃ s₄) = _
  calc
    _ = ∑ s₄, fiber₄ s₄ *
        (∑ s₃, ∑ s₂, ∑ s₁,
          fiber₁ s₁ * fiber₂ s₂ * fiber₃ s₃ *
            weight s₁ s₂ s₃ s₄) := by
      apply Finset.sum_congr rfl
      intro s₄ _
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s₃ _
      apply Finset.sum_congr rfl
      intro s₂ _
      apply Finset.sum_congr rfl
      intro s₁ _
      ring
    _ = ∑ t₄, a₄ t₄ * (if q₄ t₄ then 1 else 0) *
        (∑ s₃, ∑ s₂, ∑ s₁,
          fiber₁ s₁ * fiber₂ s₂ * fiber₃ s₃ *
            weight s₁ s₂ s₃ (f₄ t₄)) := by
      exact sum_sourceFiber_guard_mul a₄ f₄ q₄ _
    _ = ∑ t₄, ∑ t₃,
        (a₄ t₄ * (if q₄ t₄ then 1 else 0)) *
          (a₃ t₃ * (if q₃ t₃ then 1 else 0)) *
          (∑ s₂, ∑ s₁, fiber₁ s₁ * fiber₂ s₂ *
            weight s₁ s₂ (f₃ t₃) (f₄ t₄)) := by
      apply Finset.sum_congr rfl
      intro t₄ _
      rw [show (∑ s₃, ∑ s₂, ∑ s₁,
          fiber₁ s₁ * fiber₂ s₂ * fiber₃ s₃ *
            weight s₁ s₂ s₃ (f₄ t₄)) =
          ∑ s₃, fiber₃ s₃ * (∑ s₂, ∑ s₁,
            fiber₁ s₁ * fiber₂ s₂ *
              weight s₁ s₂ s₃ (f₄ t₄)) by
        apply Finset.sum_congr rfl
        intro s₃ _
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s₂ _
        apply Finset.sum_congr rfl
        intro s₁ _
        ring]
      rw [sum_sourceFiber_guard_mul a₃ f₃ q₃]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₃ _
      ring_nf
    _ = ∑ t₄, ∑ t₃, ∑ t₂,
        (a₄ t₄ * (if q₄ t₄ then 1 else 0)) *
          (a₃ t₃ * (if q₃ t₃ then 1 else 0)) *
          (a₂ t₂ * (if q₂ t₂ then 1 else 0)) *
          (∑ s₁, fiber₁ s₁ *
            weight s₁ (f₂ t₂) (f₃ t₃) (f₄ t₄)) := by
      apply Finset.sum_congr rfl
      intro t₄ _
      apply Finset.sum_congr rfl
      intro t₃ _
      rw [show (∑ s₂, ∑ s₁, fiber₁ s₁ * fiber₂ s₂ *
          weight s₁ s₂ (f₃ t₃) (f₄ t₄)) =
          ∑ s₂, fiber₂ s₂ * (∑ s₁,
            fiber₁ s₁ * weight s₁ s₂ (f₃ t₃) (f₄ t₄)) by
        apply Finset.sum_congr rfl
        intro s₂ _
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s₁ _
        ring]
      rw [sum_sourceFiber_guard_mul a₂ f₂ q₂]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₂ _
      ring_nf
    _ = ∑ t₄, ∑ t₃, ∑ t₂, ∑ t₁,
        ((a₁ t₁ * (if q₁ t₁ then 1 else 0)) *
            (a₂ t₂ * (if q₂ t₂ then 1 else 0)) *
          (a₃ t₃ * (if q₃ t₃ then 1 else 0)) *
        (a₄ t₄ * (if q₄ t₄ then 1 else 0))) *
          weight (f₁ t₁) (f₂ t₂) (f₃ t₃) (f₄ t₄) := by
      apply Finset.sum_congr rfl
      intro t₄ _
      apply Finset.sum_congr rfl
      intro t₃ _
      apply Finset.sum_congr rfl
      intro t₂ _
      rw [sum_sourceFiber_guard_mul a₁ f₁ q₁]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₁ _
      ring

/-- Finite Fubini for the fourth source fiber when the amplitude still contains three inner
source sums: the target weight is evaluated at the fourth-source frequency. -/
theorem sum_fourfold_sourceFiber_mul
    {K T₁ T₂ T₃ T₄ : Type*}
    [Fintype K] [DecidableEq K]
    [Fintype T₁] [Fintype T₂] [Fintype T₃] [Fintype T₄]
    (amplitude : T₄ → T₃ → T₂ → T₁ → ℝ)
    (tail : T₄ → T₃ → T₂ → T₁ → ℝ)
    (frequency : T₄ → K) (weight : K → ℝ) :
    (∑ target,
      (∑ t₄, ∑ t₃, ∑ t₂, ∑ t₁,
        amplitude t₄ t₃ t₂ t₁ *
          (if frequency t₄ = target then 1 else 0) *
          tail t₄ t₃ t₂ t₁) * weight target) =
      ∑ t₄, ∑ t₃, ∑ t₂, ∑ t₁,
        amplitude t₄ t₃ t₂ t₁ * tail t₄ t₃ t₂ t₁ *
          weight (frequency t₄) := by
  classical
  have hsingle
      (a : T₄ → ℝ) :
      (∑ target,
        (∑ t₄, a t₄ * (if frequency t₄ = target then 1 else 0)) *
          weight target) =
        ∑ t₄, a t₄ * weight (frequency t₄) := by
    simpa using sum_sourceFiber_guard_mul a frequency
      (fun _ => True) weight
  calc
    _ = ∑ target,
        (∑ t₄, (∑ t₃, ∑ t₂, ∑ t₁,
          amplitude t₄ t₃ t₂ t₁ * tail t₄ t₃ t₂ t₁) *
          (if frequency t₄ = target then 1 else 0)) * weight target := by
      apply Finset.sum_congr rfl
      intro target _
      apply congrArg (· * weight target)
      apply Finset.sum_congr rfl
      intro t₄ _
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t₃ _
      apply Finset.sum_congr rfl
      intro t₂ _
      apply Finset.sum_congr rfl
      intro t₁ _
      ring
    _ = ∑ t₄, (∑ t₃, ∑ t₂, ∑ t₁,
          amplitude t₄ t₃ t₂ t₁ * tail t₄ t₃ t₂ t₁) *
        weight (frequency t₄) := by
      exact hsingle _
    _ = _ := by
      simp_rw [Finset.sum_mul]

/-- Transported form-(18) coefficients are exactly the source fibers selected
by the semantic static and live frequencies of the same row. -/
theorem MainTheorem.Eq30.form18Coefficient_eq_paperSourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (staticFrequency : data.source.simultaneousStaticIndex A → V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) s)
        (dualFrequencyAction
          (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
          (Sum.elim staticFrequency liveFrequency)) =
      ∑ sourceFrequency : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency *
          (if MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) s sourceFrequency =
                staticFrequency ∧
              MainTheorem.Eq30.paperRowSourceLiveFrequency data
                  (data.paperRows hnormal) s sourceFrequency =
                liveFrequency
            then 1 else 0) := by
  classical
  rw [CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if
    B hB F idx (termOneCreprFin data) s]
  apply Finset.sum_congr rfl
  intro sourceFrequency _
  apply congrArg (fun guard : ℝ =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency * guard)
  let coordinateEquiv := data.form18ToBasis26CoordinateEquiv hnormal
  let sourceStatic := MainTheorem.Eq30.paperRowSourceStaticFrequency data
    (data.paperRows hnormal) s sourceFrequency
  let sourceLive := MainTheorem.Eq30.paperRowSourceLiveFrequency data
    (data.paperRows hnormal) s sourceFrequency
  let form18Frequency := dualFrequencyAction
    ((termOneCreprFin data s :
      FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
      (Fin idx.1 → F2) →ₗ[F2]
        (Fin (Fintype.card data.form18BasisIndex) → F2)) sourceFrequency
  let semanticFrequency := Sum.elim staticFrequency liveFrequency
  have hrightInverse (frequency : data.source.simultaneousSplitIndex A → V) :
      dualFrequencyAction coordinateEquiv.toLinearMap
          (dualFrequencyAction coordinateEquiv.symm.toLinearMap frequency) =
        frequency := by
    rw [dualFrequencyAction_comp]
    have hcomp :
        coordinateEquiv.toLinearMap.comp coordinateEquiv.symm.toLinearMap =
          (LinearMap.id :
            (data.source.simultaneousSplitIndex A → F2) →ₗ[F2]
              (data.source.simultaneousSplitIndex A → F2)) := by
      apply LinearMap.ext
      intro value
      exact coordinateEquiv.apply_symm_apply value
    rw [hcomp, dualFrequencyAction_id]
  have hleftInverse
      (frequency : Fin (Fintype.card data.form18BasisIndex) → V) :
      dualFrequencyAction coordinateEquiv.symm.toLinearMap
          (dualFrequencyAction coordinateEquiv.toLinearMap frequency) =
        frequency := by
    rw [dualFrequencyAction_comp]
    have hcomp :
        coordinateEquiv.symm.toLinearMap.comp coordinateEquiv.toLinearMap =
          (LinearMap.id :
            (Fin (Fintype.card data.form18BasisIndex) → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2)) := by
      apply LinearMap.ext
      intro value
      exact coordinateEquiv.symm_apply_apply value
    rw [hcomp, dualFrequencyAction_id]
  have hiff :
      form18Frequency =
          dualFrequencyAction coordinateEquiv.symm.toLinearMap
            semanticFrequency ↔
        sourceStatic = staticFrequency ∧ sourceLive = liveFrequency := by
    constructor
    · intro h
      have hsemantic := congrArg
        (dualFrequencyAction coordinateEquiv.toLinearMap) h
      rw [hrightInverse] at hsemantic
      have hsource : Sum.elim sourceStatic sourceLive = semanticFrequency := by
        rw [data.paperSourceFrequency_eq_form18Action
          hnormal s sourceFrequency]
        exact hsemantic
      constructor
      · funext static
        exact congrFun hsource (Sum.inl static)
      · funext live
        exact congrFun hsource (Sum.inr live)
    · rintro ⟨hstatic, hlive⟩
      have hsemantic : Sum.elim sourceStatic sourceLive = semanticFrequency := by
        funext coord
        rcases coord with static | live
        · exact congrFun hstatic static
        · exact congrFun hlive live
      have hacted :
          dualFrequencyAction coordinateEquiv.toLinearMap form18Frequency =
            dualFrequencyAction coordinateEquiv.toLinearMap
              (dualFrequencyAction coordinateEquiv.symm.toLinearMap
                semanticFrequency) := by
        calc
          dualFrequencyAction coordinateEquiv.toLinearMap form18Frequency =
              Sum.elim sourceStatic sourceLive :=
            (data.paperSourceFrequency_eq_form18Action
              hnormal s sourceFrequency).symm
          _ = semanticFrequency := hsemantic
          _ = dualFrequencyAction coordinateEquiv.toLinearMap
                (dualFrequencyAction coordinateEquiv.symm.toLinearMap
                  semanticFrequency) := (hrightInverse semanticFrequency).symm
      have h := congrArg
        (dualFrequencyAction coordinateEquiv.symm.toLinearMap) hacted
      rw [hleftInverse, hleftInverse] at h
      exact h
  by_cases hsource :
      form18Frequency =
        dualFrequencyAction coordinateEquiv.symm.toLinearMap semanticFrequency
  · rw [ite_eq_left hsource, ite_eq_left (hiff.mp hsource)]
  · have hpair :
        ¬ (sourceStatic = staticFrequency ∧ sourceLive = liveFrequency) := by
      exact fun h => hsource (hiff.mpr h)
    rw [ite_eq_right hsource, ite_eq_right hpair]

/-- A full semantic row coefficient is the exact joint static/live fiber of
the original zoom-frequency coefficient. -/
theorem MainTheorem.Eq30.paperSemanticRowFourierCoeff_eq_sourceFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (staticFrequency : data.source.simultaneousStaticIndex A → V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    fourierCoeff B
        (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s)
        (Sum.elim staticFrequency liveFrequency) =
      ∑ sourceFrequency : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency *
          (if MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) s sourceFrequency =
                staticFrequency ∧
              MainTheorem.Eq30.paperRowSourceLiveFrequency data
                  (data.paperRows hnormal) s sourceFrequency =
                liveFrequency
            then 1 else 0) := by
  classical
  let coordinateEquiv := data.form18ToBasis26CoordinateEquiv hnormal
  have hinverse :
      dualFrequencyAction coordinateEquiv.toLinearMap
          (dualFrequencyAction coordinateEquiv.symm.toLinearMap
            (Sum.elim staticFrequency liveFrequency)) =
        Sum.elim staticFrequency liveFrequency := by
    rw [dualFrequencyAction_comp]
    have hcomp :
        coordinateEquiv.toLinearMap.comp coordinateEquiv.symm.toLinearMap =
          (LinearMap.id :
            (data.source.simultaneousSplitIndex A → F2) →ₗ[F2]
              (data.source.simultaneousSplitIndex A → F2)) := by
      apply LinearMap.ext
      intro frequency
      exact coordinateEquiv.apply_symm_apply frequency
    rw [hcomp, dualFrequencyAction_id]
  rw [← hinverse]
  rw [MainTheorem.Eq30.paperSemanticRowFourierCoeff_eq_form18
    data hnormal B F s]
  exact MainTheorem.Eq30.form18Coefficient_eq_paperSourceFiber
    data hnormal B hB F s staticFrequency liveFrequency

end Grassmann.Pseudorandom
