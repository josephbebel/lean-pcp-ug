import PCP.Dinur.LongCode.ParityBranch
import PCP.Dinur.LongCode.AppendixB

/-!
# Proposition 7.3 — the full modified-test soundness dichotomy

This file proves Dinur's Proposition 7.3 for the concrete modified test `T′`, which runs the
Appendix-B test `T` or a parity check, each with probability `½`. The proof splits into two cases:

* **case (a)** — `A` is `¼`-far from *every* `ψ`-satisfying dictator: the Appendix-B strong
  soundness (`ConcreteAppendixBTest_strongSoundness`) makes the `T`-branch reject a constant
  `≥ c/4`, so `T′` rejects `≥ c/8`;
* **case (b)** — `A` is `¼`-close to some satisfying dictator `a'`: the parity branch
  (`parityReject_ge_of_dictator`) rejects `≥ δ/2` where `δ` lower-bounds the `X`-distance from
  `σ` to every satisfying assignment, so `T′` rejects `≥ δ/4`.

Using the **fixed** `¼` closeness threshold (rather than Dinur's `δ/2`) keeps both bounds
linear/constant with no `δ(1−δ)` degradation, giving the uniform conclusion
`min(c/8, δ/4) ≤ modifiedRejectProb`.  Together with the gadget count bounds, this
gives the per-edge `LongCodeRejectionBound`.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

/-- The `X`-distance `rdist(σ, a) = #{i | σ i ≠ a i} / s` between two bit-assignments. -/
noncomputable def rdistBits {s : ℕ} (σ a : Fin s → Bool) : ℝ :=
  ((Finset.univ.filter (fun i : Fin s => σ i ≠ a i)).card : ℝ) / (Fintype.card (Fin s) : ℝ)

theorem rdistBits_nonneg {s : ℕ} (σ a : Fin s → Bool) : 0 ≤ rdistBits σ a := by
  unfold rdistBits; positivity

/-- **Proposition 7.3** (the full modified-test soundness), with the explicit Appendix-B
constant `c = appendixBStrongSoundnessConstant hFKN`.  Given the FKN statement, for any folded
`A` and any `σ` that is `δ`-far (in the `X`-metric) from every `ψ`-satisfying assignment, the
concrete modified test `T′` rejects with probability at least `min(c/8, δ/4)`.  The two cases
are the `¼`-dichotomy on `A`: either `A` is `¼`-far from all satisfying dictators (Appendix-B
`T`-branch, constant `c/8`) or it is `¼`-close to one (the parity branch, `δ/4`). -/
theorem concrete_modifiedReject_lb_full_explicit {s : ℕ} (hFKN : FKN_FirstTwoLevels) :
    ∀ (ψ : LongCodeInput s) (σ : Fin s → Bool) (A : LongCodeWord s),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin s → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (appendixBStrongSoundnessConstant hFKN / 8) (δ / 4) ≤
          modifiedRejectProb (ConcreteAppendixBTest s) σ A := by
  have hsound := ConcreteAppendixBTest_strongSoundness_explicit (s := s) hFKN
  intro ψ σ A hF δ hδ0 hδ1 hfar
  by_cases hcase : ∃ a' : Fin s → Bool, ψ a' = true ∧ wordDist A (Acode a') < 1 / 4
  · -- case (b): `A` is `¼`-close to a satisfying dictator `a'`; the parity branch rejects.
    obtain ⟨a', ha', hclose⟩ := hcase
    have hpar := parityReject_ge_of_dictator σ A a'
    have hrd : δ ≤ rdistBits σ a' := hfar a' ha'
    have h12 : (1 : ℝ) / 2 ≤ 1 - 2 * wordDist A (Acode a') := by nlinarith [hclose]
    have hprod : δ * (1 / 2) ≤ rdistBits σ a' * (1 - 2 * wordDist A (Acode a')) :=
      mul_le_mul hrd h12 (by norm_num) (rdistBits_nonneg σ a')
    have hpar2 : δ / 2 ≤ parityReject σ A := by
      have := le_trans hprod hpar
      linarith
    have hmodlb := modifiedReject_lb_of_parity (ConcreteAppendixBTest s) σ A
    have hmod : δ / 4 ≤ modifiedRejectProb (ConcreteAppendixBTest s) σ A := by
      linarith [hmodlb, hpar2]
    exact le_trans (min_le_right _ _) hmod
  · -- case (a): `A` is `¼`-far from every satisfying dictator; the Appendix-B branch rejects.
    push Not at hcase
    have hfar_q : ∀ a : Fin s → Bool, ψ a = true → (1 / 4 : ℝ) ≤ wordDist A (Acode a) := hcase
    have hrej :
        appendixBStrongSoundnessConstant hFKN * (1 / 4) ≤
          (ConcreteAppendixBTest s).rejectProb A :=
      hsound ψ A hF (1 / 4) (by norm_num) (by norm_num) hfar_q
    have hpar : 0 ≤ parityReject σ A := parityReject_nonneg σ A
    have hmod :
        appendixBStrongSoundnessConstant hFKN / 8 ≤
          modifiedRejectProb (ConcreteAppendixBTest s) σ A := by
      unfold modifiedRejectProb; nlinarith [hrej, hpar]
    exact le_trans (min_le_left _ _) hmod

/-- **Proposition 7.3**, in existential form: there is a constant `c > 0` with
`min(c/8, δ/4) ≤ modifiedRejectProb` under the hypotheses of
`concrete_modifiedReject_lb_full_explicit`. -/
theorem concrete_modifiedReject_lb_full {s : ℕ} (hFKN : FKN_FirstTwoLevels) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : LongCodeInput s) (σ : Fin s → Bool) (A : LongCodeWord s),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin s → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest s) σ A :=
  ⟨appendixBStrongSoundnessConstant hFKN,
    appendixBStrongSoundnessConstant_pos hFKN,
    concrete_modifiedReject_lb_full_explicit hFKN⟩

end LongCode
end
end PCP.Dinur
