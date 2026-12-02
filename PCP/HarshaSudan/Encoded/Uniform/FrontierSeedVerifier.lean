import PCP.HarshaSudan.Encoded.Uniform.FrontierSeed
import PCP.HarshaSudan.Encoded.Uniform.FrontierSeedProgram

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
/-- The sixteen-query seed as a Frontier PCP verifier, with perfect completeness and
soundness at most three quarters. -/
theorem exists_uniform_frontierSeedVerifier (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Cslib.Complexity.PCPVerifier (List Bool)) (count : List Bool → ℕ),
      V.PolyTime encBits ∧ ComputableInPolyTime count encBits encUnary ∧
      ∀ source : List Bool,
        (V.coins source : ℝ) ≤ (6+ε)*PCP.logInputSize source.length ∧
        (∀ tape, (V.queries (source, tape)).length = 16) ∧
        (∀ tape, tape.length = V.coins source →
          ∀ i ∈ V.queries (source, tape), i < count source) ∧
        (source ∈ frontierThreeSATLanguage →
          ∃ proof : List Bool, proof.length = count source ∧
            ∀ tape, tape.length = V.coins source → V.accepts source proof tape = true) ∧
        (source ∉ frontierThreeSATLanguage → ∀ proof : List Bool,
          Probability.eventProb (fun R : RandTape (V.coins source) =>
            V.accepts source proof (List.ofFn R) = true) ≤ (3/4 : ℝ)) := by
  obtain ⟨ruler,count,address,verdict,readout,hruler,hcount,haddress,hverdict,_,hcorrect⟩ :=
    exists_uniform_frontierInnerProofVerifier ε hε
  let locate := fun (slot : Fin 16) (p : List Bool × List Bool) => address slot (wirePair p.1 p.2)
  let position := fun p : (List Bool × List Bool) × ℕ =>
    if h : p.2 < 16 then locate ⟨p.2,h⟩ p.1 else 0
  let V := frontierSeedPCPVerifier ruler address verdict
  refine ⟨V, count, frontierSeedPCPVerifier_polyTime ruler address verdict hruler haddress hverdict,
    hcount, ?_⟩
  have haccept (source tape proof : List Bool) :
      V.accepts source proof tape = true ↔ readout (wirePair source (wirePair tape proof)) = [true] := by
    unfold Cslib.Complexity.PCPVerifier.accepts V frontierSeedPCPVerifier
    rw [proofBlockPCPVerifier_answers]
    simp only [proofBlockPCPVerifier, Fin.isLt, dite_true, decide_eq_true_eq]
    rw [(hcorrect source).2.1 tape proof]
  intro source
  refine ⟨(hcorrect source).1,?_,?_,?_,?_⟩
  · intro tape
    simp [V, frontierSeedPCPVerifier, proofBlockPCPVerifier]
  · intro tape htape i hi
    change tape.length = (ruler source).length at htape
    let R := fun j => tape.get (Fin.cast htape.symm j)
    have ht : List.ofFn R = tape := (List.ofFn_congr htape tape.get).symm.trans (List.ofFn_get tape)
    change i ∈ (List.range (16*1)).map (fun j =>
      position ((source,tape),j/1)*1+j%1) at hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have hj' : j < 16 := by simpa using List.mem_range.mp hj
    simpa only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, position, locate,
      dite_eq_left hj', ht] using (hcorrect source).2.2.1 R ⟨j,hj'⟩
  · intro hsat
    obtain ⟨proof,hlen,hall⟩ := (hcorrect source).2.2.2.1 hsat
    refine ⟨proof,hlen,fun tape htape => (haccept source tape proof).2 ?_⟩
    change tape.length = (ruler source).length at htape
    let R := fun j => tape.get (Fin.cast htape.symm j)
    have ht : List.ofFn R = tape := (List.ofFn_congr htape tape.get).symm.trans (List.ofFn_get tape)
    rw [← ht]
    exact hall R
  · intro hno proof
    exact (Probability.eventProb_mono (fun R h => (haccept source (List.ofFn R) proof).1 h)).trans
      ((hcorrect source).2.2.2.2 hno proof)

end PCP.HarshaSudan.BinaryPolynomial
