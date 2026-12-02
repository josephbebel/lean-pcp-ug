import PCP.HarshaSudan.Encoded.Inner.Randomness
import PCP.HarshaSudan.Encoded.Uniform.Recompression
import PCP.HarshaSudan.Encoded.Uniform.Soundness
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierDecisionCircuit
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra
attribute [local irreducible] compressionCubeFieldProgram compressionFieldProgram
  compressionFieldThreshold compressionFieldCoefficient compressionGeometryProgram
  cubeCircuit
  sourceComposedConfigProgram sourceComposedDegreeProgram
  sourceRecompressedConfigProgram sourceRecompressedGeometryProgram sourceRecompressedCurveProgram
  sourceRecompressedQuestionProgram
  sourceRecompressedProofWidthValue
  sourceComposedAnswerWidthValue
  sourceComposedRandomnessProgram sourceRecompressedRandomnessProgram primeWordComposedProvers
  cubeBlockProjection tapeCircuitVerifier primeCubeGridEquiv

attribute [local irreducible] frontierNativeRecompressedProofDecision
  frontierNativeComposedCircuitAtTape frontierHSAnswerCircuit in
open Cslib.Circuits.Boolean in
theorem exists_uniform_frontierNativeRecompressedProofDecision
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ (scale c₀ c₁ t z floor z₂ floor₂ c₂₀ c₂₁ t₂ n₀ : ℕ)
      (ρ ρ₂ : ℝ) (first second : (n : ℕ) → Cslib.Circuits.Circuit signature n 1),
      Turing.MultiTapeTM.ComputableInPolyTime (fun n => (first n).code) Turing.MultiTapeTM.encUnary encCode ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun n => (second n).code) Turing.MultiTapeTM.encUnary encCode ∧
      ∃ K : ℕ, ∀ source : List Bool,
        n₀ ≤ PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) →
        let rProof := (sourceRecompressedRandomnessProgram 40 scale 2 z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length
        let wProof := sourceRecompressedProofWidthValue 40 scale 2 z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source
        let verify := fun (R : RandTape rProof) (proof : List Bool) =>
          frontierNativeRecompressedProofDecision first second
            40 scale 2 z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, List.ofFn R, proof) = [true]
        (source ∈ frontierThreeSATLanguage → ∃ proof : List Bool,
          proof.length = frontierRecompressedProofCount 40 scale 2 z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source * wProof ∧
          ∀ R, verify R proof) ∧
        (source ∉ frontierThreeSATLanguage →
          ∀ proof, Probability.eventProb (fun R => verify R proof) ≤ μ) ∧
        (rProof : ℝ) ≤ (6+ε)*PCP.logInputSize source.length ∧
        wProof ≤ K*(Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (200*(source.length+2))))+1)^5 ∧
        composedSourceInnerRandomnessValue 9
          (sourceRecompressedProofWidthValue 40 scale 2 z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) source = innerBits 9 wProof ∧
        ((composedSourceRandomnessProgram 9
          (sourceRecompressedProofWidthValue 40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂)
          (sourceRecompressedRandomnessProgram 40 scale 2 z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂) source).length : ℝ) ≤
          (6+2*ε)*PCP.logInputSize source.length := by
  classical
  let radius₂ := min (μ/600) (1/2)
  have hrad₂ : 0 < radius₂ := lt_min (by positivity) (by norm_num)
  have hrad₂1 : radius₂ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let η := radius₂^14
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := pow_le_one₀ hrad₂.le hrad₂1
  let radius := η/100
  have hrad : 0 < radius := by dsimp [radius]; positivity
  have hrad1 : radius ≤ 1 := by dsimp [radius]; linarith
  let δ := radius^8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ hrad.le hrad1
  let ρ := δ^((1 : ℝ)/(2*(3 : ℝ)+2))
  let ρ₂ := η^((1 : ℝ)/(2*(6 : ℝ)+2))
  have hradius : ρ = radius := by
    dsimp only [ρ]
    norm_num only [show 2*(3 : ℝ)+2 = 8 by norm_num]
    simpa only [δ, one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast hrad.le (by norm_num : (8 : ℕ) ≠ 0)
  have hradius₂ : ρ₂ = radius₂ := by
    dsimp only [ρ₂]
    norm_num only [show 2*(6 : ℝ)+2 = 14 by norm_num]
    simpa only [η, one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast hrad₂.le (by norm_num : (14 : ℕ) ≠ 0)
  obtain ⟨t, ht⟩ := exists_slack_exponent (show 0 < ρ by rwa [hradius])
  obtain ⟨t₂, ht₂⟩ := exists_slack_exponent (show 0 < ρ₂ by rwa [hradius₂])
  have hslack (r : ℝ) (s : ℕ) (hs : (1 : ℝ)/2^s ≤ r^2/2) :
      (1 : ℝ)/2^(s+1) ≤ r^2/4 := by
    calc
      (1 : ℝ)/2^(s+1) = ((1 : ℝ)/2^s)/2 := by rw [pow_succ]; ring
      _ ≤ (r^2/2)/2 := div_le_div_of_nonneg_right hs (by norm_num)
      _ = r^2/4 := by ring
  have hfirstBound : 45*ρ+(1 : ℝ)/2^(t+1) ≤ η := by
    have h := hslack ρ t ht
    rw [hradius] at h ⊢
    dsimp only [radius] at h ⊢
    nlinarith [sq_nonneg η]
  have hsecondBound : 269*ρ₂+(1 : ℝ)/2^(t₂+1) ≤ μ := by
    have h := hslack ρ₂ t₂ ht₂
    rw [hradius₂] at h ⊢
    have hle : radius₂ ≤ μ/600 := min_le_left _ _
    nlinarith
  obtain ⟨scale, n₀, hscale, hminScale, hsource⟩ :=
    exists_uniform_frontierHSContext_correct δ hδ ⌈100/min ε 1⌉₊
  obtain ⟨first, hfirstCode, hframed⟩ := exists_frontierHSFramedDecisionCircuits scale
  obtain ⟨z, hsize⟩ := frontierHSAnswerCircuitCode_size_bound first scale hfirstCode
  obtain ⟨second, hsecondCode, hcomposed⟩ := exists_frontierComposedContextDecisionCircuits
  obtain ⟨c₀,c₁,floor,c₂₀,c₂₁,z₂,floor₂,hfloor,hfloor₂,hverify⟩ :=
    exists_frontierNativeTwoCompressions_correct first second 40 scale 2 z hframed hcomposed hsecondCode
      δ η hδ hδ1 hη hη1 t t₂ ht ht₂ hfirstBound
  have hscaleSlack : 100/min ε 1 ≤ (scale : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hminScale)
  obtain ⟨Ninput,K,hinput⟩ := sourcePhysical_input_resource_bounds
    40 scale z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ ε
      (by norm_num) hscale hε hscaleSlack hfloor hfloor₂
  obtain ⟨Nfull,hfull⟩ := sourceRecompressed_innerRandomness_resources
    scale z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (2*ε)
      hscale (by positivity) (by simpa only [show (2*ε)/2=ε by ring] using hscaleSlack) hfloor hfloor₂
  refine ⟨scale,c₀,c₁,t,z,floor,z₂,floor₂,c₂₀,c₂₁,t₂,max n₀ (max Ninput Nfull),ρ,ρ₂,
    first, second, hfirstCode, hsecondCode,
    K,?_⟩
  intro source hn
  obtain ⟨he,hcap,hgrid,hnGrid,hirr,hcontext,hcomplete,hsound⟩ :=
    hsource source ((le_max_left _ _).trans hn)
  let : Fact (Irreducible (modulus (frontierSourceModuli 40 scale 2 source).1)) := ⟨hirr⟩
  have hcorrect := hverify source he (by norm_num) hcap hgrid hnGrid
  dsimp only at hcorrect
  specialize hcorrect (fun R => by
    rw [frontierHSAnswerCircuit_code]
    have hlen := hcontext (List.ofFn R)
    rw [← frontierHSPaddedAnswerWidth_eq_source] at hlen
    exact hsize 40 2 source (List.ofFn R) (frontierHSPaddedAnswerWidth 40 scale 2 source) rfl hlen)
  dsimp only at hcomplete hsound
  rw [← frontierHSPaddedAnswerWidth_eq_source] at hcomplete hsound
  obtain ⟨hrandom,hwidth⟩ := hinput source ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨hcapInner,hcoinsInner⟩ := hfull source ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  refine ⟨fun hsat => hcorrect.1 (hcomplete hsat), ?_, hrandom, hwidth, hcapInner, hcoinsInner⟩
  intro hreject proof
  exact (hcorrect.2 (hsound hreject) proof).trans hsecondBound

end PCP.HarshaSudan.BinaryPolynomial

