import UniqueGames.LongCode.Basic
import Mathlib.Data.Finset.Max
import Probability.Average.Lemmas

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.ChartAgreement

Finite chart-agreement combinatorics for quotient patches.

If local labels are decoded in independently randomized charts, pair agreement inside each
uncharted quotient implies the existence of a plurality uncharted label.  This is the first
positive statement behind the chart-randomized quotient-patch route.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace ChartAgreement

private lemma exists_value_fiberAvg_ge_pairAgreement
    {A Γ : Type*} [Fintype A] [Nonempty A] [Fintype Γ] [Nonempty Γ]
    [DecidableEq A] (z : Γ → A) :
    ∃ t : A,
      Probability.avg (fun γ : Γ => if z γ = t then (1 : ℝ) else 0) ≥
        Probability.avg (fun γ₁ : Γ =>
          Probability.avg (fun γ₂ : Γ => if z γ₁ = z γ₂ then (1 : ℝ) else 0)) := by
  classical
  let p : A → ℝ := fun t => Probability.avg (fun γ : Γ => if z γ = t then (1 : ℝ) else 0)
  let vals : Finset ℝ := (Finset.univ : Finset A).image p
  have hvals : vals.Nonempty := by
    rcases (inferInstance : Nonempty A) with ⟨a⟩
    refine ⟨p a, ?_⟩
    simp [vals]
  rcases Finset.mem_image.mp (Finset.max'_mem vals hvals) with ⟨t, _ht, htmax⟩
  refine ⟨t, ?_⟩
  have hmax : ∀ t' : A, p t' ≤ p t := by
    intro t'
    have hle := Finset.le_max' vals (p t') (by simp [vals])
    simpa [htmax] using hle
  have hinner : ∀ γ₁ : Γ,
      Probability.avg (fun γ₂ : Γ => if z γ₁ = z γ₂ then (1 : ℝ) else 0) = p (z γ₁) := by
    intro γ₁
    unfold p
    apply Probability.avg_eq_of_const
    intro γ₂
    by_cases h : z γ₁ = z γ₂
    · simp [h]
    · simp [h, eq_comm]
  calc
    Probability.avg (fun γ₁ : Γ =>
        Probability.avg (fun γ₂ : Γ => if z γ₁ = z γ₂ then (1 : ℝ) else 0))
        = Probability.avg (fun γ₁ : Γ => p (z γ₁)) := by
            apply Probability.avg_eq_of_const
            exact hinner
    _ ≤ Probability.avg (fun _γ₁ : Γ => p t) := by
          exact Probability.avg_le_avg (fun γ₁ => hmax (z γ₁))
    _ = p t := by
          exact Probability.avg_const (p t)

/-- Same-quotient agreement after undoing each chart. -/
def sameQuotientChartAgreement {Q A Γ : Type*}
    [Fintype Q] [Fintype Γ] [DecidableEq A]
    (act : Γ → Equiv.Perm A) (a : Q → Γ → A) : ℝ :=
  Probability.avg (fun Q₀ : Q =>
    Probability.avg (fun γ₁ : Γ =>
      Probability.avg (fun γ₂ : Γ =>
        if (act γ₁).symm (a Q₀ γ₁) = (act γ₂).symm (a Q₀ γ₂) then (1 : ℝ) else 0)))

/-- Mass explained by an uncharted quotient-label assignment `b`. -/
def chartExplanationMass {Q A Γ : Type*}
    [Fintype Q] [Fintype Γ] [DecidableEq A]
    (act : Γ → Equiv.Perm A) (a : Q → Γ → A) (b : Q → A) : ℝ :=
  Probability.avg (fun Q₀ : Q =>
    Probability.avg (fun γ : Γ => if a Q₀ γ = act γ (b Q₀) then (1 : ℝ) else 0))

/--
Plurality decoding from chart agreement.

For every quotient `Q₀`, choose the most frequent uncharted value
`(act γ)⁻¹ (a Q₀ γ)`.  Its one-sample success dominates the two-sample agreement probability.
-/
theorem chartPlurality_success_ge_pairAgreement
    {Q A Γ : Type*} [Fintype Q] [Fintype A] [Fintype Γ]
    [Nonempty A] [Nonempty Γ] [DecidableEq A]
    (act : Γ → Equiv.Perm A) (a : Q → Γ → A) :
    ∃ b : Q → A,
      sameQuotientChartAgreement act a ≤ chartExplanationMass act a b := by
  classical
  have hlocal : ∀ Q₀ : Q, ∃ t : A,
      Probability.avg (fun γ : Γ =>
          if (act γ).symm (a Q₀ γ) = t then (1 : ℝ) else 0) ≥
        Probability.avg (fun γ₁ : Γ =>
          Probability.avg (fun γ₂ : Γ =>
            if (act γ₁).symm (a Q₀ γ₁) = (act γ₂).symm (a Q₀ γ₂) then (1 : ℝ) else 0)) := by
    intro Q₀
    exact exists_value_fiberAvg_ge_pairAgreement (fun γ => (act γ).symm (a Q₀ γ))
  choose b hb using hlocal
  refine ⟨b, ?_⟩
  unfold sameQuotientChartAgreement chartExplanationMass
  refine le_trans (Probability.avg_le_avg (fun Q₀ => hb Q₀)) ?_
  apply le_of_eq
  apply Probability.avg_eq_of_const
  intro Q₀
  apply Probability.avg_eq_of_const
  intro γ
  by_cases h : (act γ).symm (a Q₀ γ) = b Q₀
  · have h' : a Q₀ γ = act γ (b Q₀) := by
      rw [← h]
      simp
    simp [h']
  · have h' : a Q₀ γ ≠ act γ (b Q₀) := by
      intro ha
      apply h
      rw [ha]
      simp
    simp [h, h']

/--
The same-quotient chart test is perfectly satisfied by any uncharted assignment transported
through the chart action.

This is the formal version of the warning that same-quotient chart agreement canonicalizes labels
down to `b Q`, but does not by itself force `b Q` to be of the form `Q λ`.
-/
theorem sameQuotientChartAgreement_of_unchartedAssignment
    {Q A Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    [DecidableEq A]
    (act : Γ → Equiv.Perm A) (b : Q → A) :
    sameQuotientChartAgreement act (fun Q₀ γ => act γ (b Q₀)) = 1 := by
  unfold sameQuotientChartAgreement
  simp [avg_const]

end ChartAgreement

end

end UniqueGames.ConstantRegime
