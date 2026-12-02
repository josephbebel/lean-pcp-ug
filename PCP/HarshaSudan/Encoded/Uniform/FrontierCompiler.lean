import PCP.HarshaSudan.Encoded.Composition.FrontierDecision
import PCP.HarshaSudan.Encoded.Uniform.Finite
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierDecisionCircuit

namespace PCP.HarshaSudan.BinaryPolynomial

open Turing.MultiTapeTM Cslib.Circuits.Boolean

/-- Compile both decision procedures and certify the resulting finite verifier on all inputs. -/
theorem exists_frontierCompiledPCPVerifier (threshold C scale u floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ∃ (source decision : (n : ℕ) → Cslib.Circuits.Circuit signature n 1) (z z₂ : ℕ),
      (frontierNativeFinitePCPVerifier source decision threshold C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).PolyTime encBits := by
  obtain ⟨source, hs, _⟩ := exists_frontierHSFramedDecisionCircuits scale
  obtain ⟨decision, hd, _⟩ := exists_frontierComposedContextDecisionCircuits
  -- Polynomial time holds at any padding exponents. The correctness bounds constrain them.
  exact ⟨source, decision, 0, 0, frontierNativeFinitePCPVerifier_polyTime source decision
    threshold C scale u 0 floor c₀ c₁ t ρ 0 floor₂ c₂₀ c₂₁ t₂ ρ₂ hs hd⟩

end PCP.HarshaSudan.BinaryPolynomial
