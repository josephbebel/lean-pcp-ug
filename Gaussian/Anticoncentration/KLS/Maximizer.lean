import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure
import Gaussian.Anticoncentration.KLS.MaximizerAux

/-!
# An indecomposable maximizer

Fix a compact `K ⊂ ℝⁿ`, continuous `g, h` and `c`. The set `P` of log-concave probability
measures `ν` on `K` with `∫ g dν ≥ c` (the `Admissible` measures) is weakly compact (closed in the
compact set of probability measures on `K`, by `isClosed_isLogConcaveMeasure`). Let
`S = sup_P ∫ h dν`. Among the maximizers pick one maximizing the continuous, strictly convex
functional `Ψ ν = ∑ 2^{-(j+1)} (∫ φ_j dν)²`, where `φ_j` is a normalized dense sequence of
`C(K)`: such a maximizer is not a nontrivial convex combination of two distinct members of `P`
(`exists_indecomposable_maximizer`). In the Fradelizi–Guédon argument this takes the place of the
Krein–Milman theorem and Milman's converse.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory

noncomputable section

/-- `ν` is a log-concave probability measure on `K` with `∫ g dν ≥ c`. -/
def Admissible {n : ℕ} (K : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) (c : ℝ)
    (ν : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ ν (K)ᶜ = 0 ∧ IsLogConcaveMeasure ν ∧ c ≤ ∫ x, g x ∂ν


/-- If some measure is `Admissible K g c`, there is an admissible `νh` maximizing `∫ h` over all
admissible measures that is indecomposable: whenever `νh = t ν₁ + (1 - t) ν₂` with `0 < t < 1`
and `ν₁, ν₂` admissible, `ν₁ = ν₂`. -/
theorem exists_indecomposable_maximizer {n : ℕ} (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (g h : (Fin n → ℝ) → ℝ) (hg : Continuous g) (hh : Continuous h) (c : ℝ)
    (hne : ∃ μ, Admissible K g c μ) :
    ∃ νh : Measure (Fin n → ℝ), Admissible K g c νh ∧
      (∀ ν, Admissible K g c ν → ∫ x, h x ∂ν ≤ ∫ x, h x ∂νh) ∧
      ∀ (ν₁ ν₂ : Measure (Fin n → ℝ)) (t : ℝ), 0 < t → t < 1 →
        Admissible K g c ν₁ → Admissible K g c ν₂ →
        νh = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ → ν₁ = ν₂ := by
  have hcs : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- the set of admissible `ρ` on the compact subtype `K`
  let A : Set (ProbabilityMeasure K) :=
    {ρ | IsLogConcaveMeasure (toE K ρ) ∧ c ≤ pairing K g ρ}
  have hAdm : ∀ ν, Admissible K g c ν ↔ ∃ ρ ∈ A, toE K ρ = ν := by
    intro ν
    constructor
    · rintro ⟨hp, hKν, hlc, hc⟩
      obtain ⟨ρ, hρ⟩ := exists_toE_eq K hK ν hp hKν
      refine ⟨ρ, ⟨?_, ?_⟩, hρ⟩
      · rw [hρ]; exact hlc
      · rw [← integral_toE K ρ hg, hρ]; exact hc
    · rintro ⟨ρ, ⟨hlc, hc⟩, rfl⟩
      exact ⟨toE_isProbabilityMeasure K ρ, toE_compl K hK ρ, hlc,
        by rw [integral_toE K ρ hg]; exact hc⟩
  have hAclosed : IsClosed A := by
    have h1 : IsClosed {ρ : ProbabilityMeasure K | IsLogConcaveMeasure (toE K ρ)} := by
      have := (isClosed_isLogConcaveMeasure n).preimage
        (ProbabilityMeasure.continuous_map (f := (Subtype.val : K → Fin n → ℝ))
          continuous_subtype_val)
      exact this
    have h2 : IsClosed {ρ : ProbabilityMeasure K | c ≤ pairing K g ρ} :=
      isClosed_le continuous_const (continuous_pairing K hK hg)
    exact h1.inter h2
  have hAcomp : IsCompact A := hAclosed.isCompact
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨ρ₀, hρ₀A, -⟩ := (hAdm μ).mp hμ
  -- maximize `h`
  obtain ⟨ρm, hρmA, hρmmax⟩ := hAcomp.exists_isMaxOn ⟨ρ₀, hρ₀A⟩
    (continuous_pairing K hK hh).continuousOn
  set S := pairing K h ρm with hS
  have hleS : ∀ ρ ∈ A, pairing K h ρ ≤ S := fun ρ hρ => hρmmax hρ
  -- maximizers
  let M : Set (ProbabilityMeasure K) := A ∩ {ρ | pairing K h ρ = S}
  have hMcomp : IsCompact M :=
    hAcomp.inter_right (isClosed_eq (continuous_pairing K hK hh) continuous_const)
  obtain ⟨ρh, hρhM, hρhmax⟩ := hMcomp.exists_isMaxOn ⟨ρm, hρmA, rfl⟩
    (continuous_psi K).continuousOn
  refine ⟨toE K ρh, (hAdm _).mpr ⟨ρh, hρhM.1, rfl⟩, ?_, ?_⟩
  · intro ν hν
    obtain ⟨ρ, hρA, rfl⟩ := (hAdm ν).mp hν
    rw [integral_toE K ρ hh, integral_toE K ρh hh, hρhM.2]
    exact hleS ρ hρA
  · intro ν₁ ν₂ t ht0 ht1 hν₁ hν₂ hmix
    obtain ⟨ρ₁, hρ₁A, rfl⟩ := (hAdm ν₁).mp hν₁
    obtain ⟨ρ₂, hρ₂A, rfl⟩ := (hAdm ν₂).mp hν₂
    have hmixK := mix_of_toE K hK ρh ρ₁ ρ₂ t hmix
    have hlin := pairing_mix K ρh ρ₁ ρ₂ t hK hh hmixK ht0.le ht1.le
    have h1 := hleS ρ₁ hρ₁A
    have h2 := hleS ρ₂ hρ₂A
    have hSe : pairing K h ρh = S := hρhM.2
    have e1 : pairing K h ρ₁ = S := by nlinarith
    have e2 : pairing K h ρ₂ = S := by nlinarith
    have hρ := eq_of_psi_mix K ρh ρ₁ ρ₂ t ht0 ht1 hmixK
      (hρhmax ⟨hρ₁A, e1⟩) (hρhmax ⟨hρ₂A, e2⟩)
    rw [hρ]

end

end CarberyWright
end
end Gaussian
