import PCP.HarshaSudan.Encoded.Proof.FrontierSource
import PCP.HarshaSudan.Encoded.FrontierCNFEval
import PCP.HarshaSudan.Encoded.Uniform.ProofBlockVerifier

/-!
# The proof-string verifier, with small inputs decided directly

The Frontier proof-string verifier runs the twice-compressed decision above the decoded size
threshold. Below the threshold, it uses no randomness or proof and decides satisfiability with
`boundedEncodedDecision`.
-/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- The randomness length is zero for inputs handled by bounded search. -/
noncomputable def frontierFiniteRandomness
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : List Bool :=
  if threshold ≤ frontierTotalSourceSize source then
    List.replicate (frontierRecompressedRandomness C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source) false
  else []

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierFiniteRandomness_computableInPolyTime
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime (frontierFiniteRandomness threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits encBits := by
  have h := ComputableInPolyTime.ite
    (unary_le' (const threshold) frontierTotalSourceSize_computableInPolyTime)
    ((bitsReplicate false).comp (frontierRecompressedRandomness_computableInPolyTime
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)) (const [])
  apply h.of_enc_eq
  intro source
  by_cases hn : threshold ≤ frontierTotalSourceSize source <;>
    simp [frontierFiniteRandomness, Function.comp_def, hn]

/-- The length of the proof table, with no proof required for bounded instances. -/
noncomputable def frontierFiniteProofLength
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool) : ℕ :=
  if threshold ≤ frontierTotalSourceSize source then
    frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source *
    sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
  else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierFiniteProofLength_computableInPolyTime
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) :
    ComputableInPolyTime
      (frontierFiniteProofLength threshold C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) encBits Turing.MultiTapeTM.encUnary := by
  have hcount := frontierRecompressedProofCount_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have hwidth := sourceRecompressedProofWidthValue_computableInPolyTime
    C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have h := ComputableInPolyTime.ite
    (unary_le' (const threshold) frontierTotalSourceSize_computableInPolyTime)
    (unary_mul' hcount hwidth) (const 0)
  apply h.of_enc_eq
  intro source
  by_cases hn : threshold ≤ frontierTotalSourceSize source <;>
    simp [frontierFiniteProofLength, hn]

open UniqueGames.DKKMS in
/-- The thresholded nine-block verifier using Frontier's nonadaptive PCP interface. -/
noncomputable def frontierFinitePCPVerifierWithDecision (decision : List Bool → List Bool)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) : Cslib.Complexity.PCPVerifier (List Bool) :=
  proofBlockPCPVerifier 9
    (fun source => (frontierFiniteRandomness threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length)
    (fun source => if threshold ≤ frontierTotalSourceSize source then
      sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source else 0)
    (fun p => if h : p.2 < 9 then
      frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ ⟨p.2, h⟩ (wirePair p.1.1 p.1.2) else 0)
    (fun p => (if threshold ≤ frontierTotalSourceSize p.1.1 then
      decision (wirePair p.1.1 (wirePair p.1.2 p.2))
      else boundedEncodedDecision threshold p.1.1).getD 0 false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierFinitePCPVerifierWithDecision_polyTime (decision : List Bool → List Bool)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hd : ComputableInPolyTime decision encBits encBits) :
    (frontierFinitePCPVerifierWithDecision decision threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).PolyTime encBits := by
  have hc := unary_to_binary.comp (length_bits.comp
    (frontierFiniteRandomness_computableInPolyTime threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂))
  have hw := sourceRecompressedProofWidthValue_computableInPolyTime C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  have htest := unary_le' (const threshold) frontierTotalSourceSize_computableInPolyTime
  have hwidth : ComputableInPolyTime
      (fun source => if threshold ≤ frontierTotalSourceSize source then
        sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source else 0) encBits encUnary := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite htest hw (const 0)
  have ha := proofBlockAddress_computableInPolyTime 9
    (fun slot (p : List Bool × List Bool) => frontierRecompressedAddress C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ slot (wirePair p.1 p.2))
    (frontierRecompressedAddress_computableInPolyTime C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
  let sourceTape := encPair encBits encBits
  have hst := fst sourceTape encBits
  have hsource := (fst encBits encBits).comp hst
  have htape := (snd encBits encBits).comp hst
  have hpack := wirePair_computableInPolyTime.comp
    (hsource.prod (wirePair_computableInPolyTime.comp (htape.prod (snd sourceTape encBits))))
  have hlarge := hd.comp hpack
  have hsmall := (boundedEncodedDecision_computableInPolyTime threshold).comp hsource
  have hv := bitsGetDWithInput
    (ComputableInPolyTime.ite (htest.comp hsource) hlarge hsmall) (const 0) false
  apply proofBlockPCPVerifier_polyTime 9 hc hwidth ha
  apply hv.of_enc_eq
  intro p
  simp only [Function.comp_def, decide_eq_true_eq]

open Cslib.Circuits.Boolean in
noncomputable def frontierNativeFinitePCPVerifier
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) : Cslib.Complexity.PCPVerifier (List Bool) :=
  frontierFinitePCPVerifierWithDecision
    (frontierNativeRecompressedDecision sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
    threshold C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂

open Cslib.Circuits.Boolean Turing.MultiTapeTM in
theorem frontierNativeFinitePCPVerifier_polyTime
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hs : ComputableInPolyTime (fun n => (sourceCircuits n).code) encUnary encCode)
    (hd : ComputableInPolyTime (fun n => (decisionCircuits n).code) encUnary encCode) :
    (frontierNativeFinitePCPVerifier sourceCircuits decisionCircuits threshold C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).PolyTime encBits :=
  frontierFinitePCPVerifierWithDecision_polyTime _ threshold C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    (frontierNativeRecompressedDecision_computableInPolyTime sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hs hd)

end PCP.HarshaSudan.BinaryPolynomial
