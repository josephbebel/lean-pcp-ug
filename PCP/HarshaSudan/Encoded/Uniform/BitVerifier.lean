import PCP.HarshaSudan.Encoded.Uniform.Finite
import PCP.HarshaSudan.Encoded.Uniform.Second

/-!
# The encoded verifier as a nonadaptive PCP verifier

`exists_uniform_frontierPCPVerifier` constructs a nonadaptive verifier with the CSLib Frontier
interface. It computes the queried bit positions and verdict in polynomial time, and preserves
randomness `(6+ε)·log n`, perfect completeness and soundness `μ`.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS

namespace BinaryPolynomial

open Polynomial in
theorem frontierFinitePCPVerifier_queries_lt (decision : List Bool → List Bool)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source : List Bool)
    (R : RandTape (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length)
    {i : ℕ} (hi : i ∈ (frontierFinitePCPVerifierWithDecision decision threshold
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).queries (source, List.ofFn R)) :
    i < frontierFiniteProofLength threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source := by
  by_cases hlarge : threshold ≤ frontierTotalSourceSize source
  · rw [frontierFiniteProofLength, ite_eq_left hlarge]
    unfold frontierFinitePCPVerifierWithDecision at hi
    have h := proofBlockPCPVerifier_queries_lt _ _ _ _ _ _
      (frontierRecompressedProofCount C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)
      (fun j hj => by
        simpa only [dite_eq_left hj] using frontierRecompressedAddress_lt_count
          C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source R ⟨j, hj⟩)
      hi
    simpa only [ite_eq_left hlarge] using h
  · simp [frontierFinitePCPVerifierWithDecision, proofBlockPCPVerifier, hlarge] at hi

/-- Every query on a tape of the verifier's declared length lies inside its proof. -/
theorem frontierFinitePCPVerifier_queries_lt_proofLength (decision : List Bool → List Bool)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape : List Bool)
    (htape : tape.length = (frontierFiniteRandomness threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length)
    {i : ℕ} (hi : i ∈ (frontierFinitePCPVerifierWithDecision decision threshold
      C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).queries (source, tape)) :
    i < frontierFiniteProofLength threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source := by
  by_cases hlarge : threshold ≤ frontierTotalSourceSize source
  · have hlength : tape.length = (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length := by
      simpa only [frontierFiniteRandomness, ite_eq_left hlarge, List.length_replicate,
        frontierRecompressedRandomness_eq_source] using htape
    let R := fun j => tape.get (Fin.cast hlength.symm j)
    have hbits : List.ofFn R = tape := by
      rw [← List.ofFn_congr hlength tape.get]
      exact List.ofFn_get tape
    rw [← hbits] at hi
    exact frontierFinitePCPVerifier_queries_lt decision threshold C scale u z floor
      c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source R hi
  · simp [frontierFinitePCPVerifierWithDecision,
      proofBlockPCPVerifier, hlarge] at hi

/-- Bounds for the recompressed verifier also bound its finite extension. -/
theorem frontierFinitePCPVerifier_resource_bounds
    (decision : List Bool → List Bool)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape : List Bool)
    (coinBound queryBlockBound : ℕ)
    (hcoins : threshold ≤ frontierTotalSourceSize source →
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤ coinBound)
    (hwidth : threshold ≤ frontierTotalSourceSize source →
      sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ≤ queryBlockBound) :
    (frontierFiniteRandomness threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤ coinBound ∧
    ((frontierFinitePCPVerifierWithDecision decision threshold C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).queries (source, tape)).length ≤ 9 * queryBlockBound := by
  by_cases hlarge : threshold ≤ frontierTotalSourceSize source
  · refine ⟨?_, ?_⟩
    · simpa only [frontierFiniteRandomness, ite_eq_left hlarge, List.length_replicate,
        frontierRecompressedRandomness_eq_source] using hcoins hlarge
    · simpa [frontierFinitePCPVerifierWithDecision, proofBlockPCPVerifier, hlarge] using
        Nat.mul_le_mul_left 9 (hwidth hlarge)
  · simp [frontierFiniteRandomness, frontierFinitePCPVerifierWithDecision, proofBlockPCPVerifier, hlarge]

open Cslib.Circuits.Boolean in
theorem frontierNativeFinitePCPVerifier_accepts
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (threshold C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (source tape proof : List Bool) :
    (frontierNativeFinitePCPVerifier sourceCircuits decisionCircuits threshold C scale u z floor
      c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂).accepts source proof tape =
      (if threshold ≤ frontierTotalSourceSize source then
        frontierNativeRecompressedProofDecision sourceCircuits decisionCircuits
          C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, tape, proof)
      else boundedEncodedDecision threshold source).getD 0 false := by
  unfold Cslib.Complexity.PCPVerifier.accepts frontierNativeFinitePCPVerifier
    frontierFinitePCPVerifierWithDecision
  rw [proofBlockPCPVerifier_answers]
  by_cases hn : threshold ≤ frontierTotalSourceSize source
  · simp only [proofBlockPCPVerifier, ite_eq_left hn, frontierNativeRecompressedProofDecision,
      frontierRecompressedProofAnswers, Fin.isLt, dite_true]
  · simp only [proofBlockPCPVerifier, ite_eq_right hn]

attribute [local irreducible] frontierRecompressedProofCount
  sourceRecompressedProofWidthValue sourceRecompressedRandomnessProgram in
open Turing.MultiTapeTM in
/-- An all-input Frontier verifier for encoded 3SAT, with the Harsha–Sudan resource bounds. -/
theorem exists_uniform_frontierPCPVerifier
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ (V : Cslib.Complexity.PCPVerifier (List Bool)) (K : ℕ) (proofLength : List Bool → ℕ),
      V.PolyTime encBits ∧ ComputableInPolyTime proofLength encBits encUnary ∧
      ∀ source : List Bool,
        (V.coins source : ℝ) ≤ (6+ε)*PCP.logInputSize source.length ∧
        (∀ tape : List Bool, tape.length = V.coins source →
          (V.queries (source, tape)).length ≤
            9*K*(Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (200*(source.length+2))))+1)^5 ∧
          ∀ i ∈ V.queries (source, tape), i < proofLength source) ∧
        (source ∈ frontierThreeSATLanguage → ∃ proof : List Bool,
          proof.length = proofLength source ∧
          ∀ tape : List Bool, tape.length = V.coins source → V.accepts source proof tape = true) ∧
        (source ∉ frontierThreeSATLanguage → ∀ proof : List Bool,
          Probability.eventProb (fun R : RandTape (V.coins source) =>
            V.accepts source proof (List.ofFn R) = true) ≤ μ) := by
  obtain ⟨scale,c₀,c₁,t,z,floor,z₂,floor₂,c₂₀,c₂₁,t₂,threshold,ρ,ρ₂,first,second,
    hs,hd,K,hcorrect⟩ := exists_uniform_frontierNativeRecompressedProofDecision μ ε hμ hε
  let decision := frontierNativeRecompressedDecision first second 40 scale 2 z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  let V := frontierNativeFinitePCPVerifier first second threshold 40 scale 2 z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  let proofLength := frontierFiniteProofLength threshold 40 scale 2 z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
  refine ⟨V,K,proofLength,frontierNativeFinitePCPVerifier_polyTime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hd,
    frontierFiniteProofLength_computableInPolyTime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,?_⟩
  intro source
  by_cases hlarge : threshold ≤ frontierTotalSourceSize source
  · obtain ⟨hcomplete,hsound,hcoins,hwidth,_,_⟩ :=
      hcorrect source ((frontierTotalSourceSize_eq_decode source) ▸ hlarge)
    have hVcoins : V.coins source = (sourceRecompressedRandomnessProgram 40 scale 2 z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length := by
      simp only [V, frontierNativeFinitePCPVerifier, frontierFinitePCPVerifierWithDecision, proofBlockPCPVerifier, frontierFiniteRandomness,
        ite_eq_left hlarge, List.length_replicate, frontierRecompressedRandomness_eq_source]
    have haccept (tape proof : List Bool) :
        V.accepts source proof tape = true ↔
          frontierNativeRecompressedProofDecision first second 40 scale 2 z floor c₀ c₁ t ρ
            z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (source, tape, proof) = [true] := by
      simp only [V, frontierNativeFinitePCPVerifier_accepts, ite_eq_left hlarge]
      unfold frontierNativeRecompressedProofDecision frontierNativeRecompressedDecision
        frontierRecompressedDecisionWithCube
      simp only [List.getD_cons_zero, List.cons.injEq, and_true]
    refine ⟨hVcoins.symm ▸ hcoins, ?_, ?_, ?_⟩
    · intro tape htape
      constructor
      · have h := (frontierFinitePCPVerifier_resource_bounds decision threshold
          40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape
          _ _ (fun _ => le_rfl) (fun _ => hwidth)).2
        simpa only [V, frontierNativeFinitePCPVerifier, decision, Nat.mul_assoc] using h
      · intro i hi
        exact frontierFinitePCPVerifier_queries_lt_proofLength decision threshold
          40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source tape htape hi
    · intro hsat
      obtain ⟨proof,hlen,hall⟩ := hcomplete hsat
      refine ⟨proof, by simpa only [proofLength, frontierFiniteProofLength, ite_eq_left hlarge] using hlen, ?_⟩
      intro tape htape
      rw [hVcoins] at htape
      let R := fun i => tape.get (Fin.cast htape.symm i)
      have ht : List.ofFn R = tape :=
        (List.ofFn_congr htape tape.get).symm.trans (List.ofFn_get tape)
      apply (haccept tape proof).2
      rw [← ht]
      exact hall R
    · intro hreject proof
      rw [congrArg (fun n => Probability.eventProb (fun R : RandTape n =>
        V.accepts source proof (List.ofFn R) = true)) hVcoins]
      convert hsound hreject proof using 1
      apply congrArg Probability.eventProb
      funext R
      exact propext (haccept (List.ofFn R) proof)
  · have hsmall := lt_of_not_ge hlarge
    have haccept (tape proof : List Bool) :
        V.accepts source proof tape = true ↔ source ∈ frontierThreeSATLanguage := by
      simp only [V, frontierNativeFinitePCPVerifier_accepts, ite_eq_right hlarge]
      rw [boundedEncodedDecision_getD, boundedEncodedDecision_eq_true_iff_frontier]
      simp [hsmall.le]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [V, frontierNativeFinitePCPVerifier, frontierFinitePCPVerifierWithDecision, proofBlockPCPVerifier, frontierFiniteRandomness,
        ite_eq_right hlarge, List.length_nil, Nat.cast_zero]
      apply mul_nonneg (by positivity)
      unfold PCP.logInputSize
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right source.length 2).trans' (by decide : 1 ≤ 2)))
        (Real.log_nonneg (by norm_num))
    · intro tape htape
      simp [V, frontierNativeFinitePCPVerifier, frontierFinitePCPVerifierWithDecision, proofBlockPCPVerifier, hlarge]
    · intro hsat
      exact ⟨[], by simp [proofLength, frontierFiniteProofLength, hlarge],
        fun tape _ => (haccept tape []).2 hsat⟩
    · intro hreject proof
      have hevent : (fun R : RandTape (V.coins source) =>
          V.accepts source proof (List.ofFn R) = true) = fun _ => False :=
        funext fun R => propext (iff_false_intro (hreject ∘ (haccept (List.ofFn R) proof).1))
      rw [hevent, Probability.eventProb_false]
      exact hμ.le

theorem frontierPCP_eventProb_le_half_iff (V : Cslib.Complexity.PCPVerifier (List Bool))
    (source proof : List Bool) :
    Probability.eventProb (fun R : RandTape (V.coins source) =>
      V.accepts source proof (List.ofFn R) = true) ≤ 1/2 ↔
    2 * Cslib.Complexity.acceptCount (fun x => V.accepts x.1 proof x.2) source (V.coins source) ≤
      2^V.coins source := by
  classical
  rw [Probability.eventProb_eq_filter_card_div]
  have hcard : Fintype.card (RandTape (V.coins source)) = 2^V.coins source := by
    simp [RandTape]
  have hcount :
      (@Finset.filter (RandTape (V.coins source))
        (fun R => V.accepts source proof (List.ofFn R) = true)
        (Classical.decPred _) Finset.univ).card =
      Cslib.Complexity.acceptCount (fun x => V.accepts x.1 proof x.2) source (V.coins source) := by
    unfold Cslib.Complexity.acceptCount
    congr 1
    ext R
    simp
  rw [hcount, hcard, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity : (0 : ℝ) < 2^V.coins source)]
  constructor <;> intro h
  · exact_mod_cast (show (2 : ℝ) * (Cslib.Complexity.acceptCount
      (fun x => V.accepts x.1 proof x.2) source (V.coins source) : ℝ) ≤ 2^V.coins source by
      linarith)
  · have h' : (2 : ℝ) * (Cslib.Complexity.acceptCount
      (fun x => V.accepts x.1 proof x.2) source (V.coins source) : ℝ) ≤ 2^V.coins source := by
      exact_mod_cast h
    linarith


open Turing.MultiTapeTM in
/-- The encoded 3SAT language has a Frontier PCP verifier with the explicit
Harsha–Sudan randomness and query budgets and soundness at most one half. -/
theorem frontierThreeSATLanguage_hasPCP (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Cslib.Complexity.PCPVerifier (List Bool)) (K : ℕ),
      V.PolyTime encBits ∧
      Cslib.Complexity.IsPCPVerifier encBits
        (fun n => ⌈(6+ε)*PCP.logInputSize n⌉₊)
        (fun n => 9*K*(Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (200*(n+2))))+1)^5)
        V frontierThreeSATLanguage := by
  classical
  obtain ⟨V,K,_,hV,_,hcorrect⟩ := exists_uniform_frontierPCPVerifier (1/2) ε (by norm_num) hε
  refine ⟨V,K,hV,⟨?_,?_,?_,?_⟩⟩
  · intro source
    exact_mod_cast (hcorrect source).1.trans (Nat.le_ceil _)
  · intro source tape htape
    exact ((hcorrect source).2.1 tape htape).1
  · intro source hsat
    obtain ⟨proof,_,haccept⟩ := (hcorrect source).2.2.1 hsat
    exact ⟨proof,haccept⟩
  · intro source hreject proof
    exact (frontierPCP_eventProb_le_half_iff V source proof).mp ((hcorrect source).2.2.2 hreject proof)

open Turing.MultiTapeTM in
theorem frontierThreeSATLanguage_mem_PCP (ε : ℝ) (hε : 0 < ε) :
    frontierThreeSATLanguage ∈ Cslib.Complexity.PCP
      (fun n => ⌈(6+ε)*PCP.logInputSize n⌉₊)
      (fun n => (Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (200*(n+2))))+1)^5) encBits := by
  obtain ⟨V,K,hV,hcorrect⟩ := frontierThreeSATLanguage_hasPCP ε hε
  exact ⟨V,1,9*K,hV,by simpa only [one_mul] using hcorrect⟩

end BinaryPolynomial
end PCP.HarshaSudan
