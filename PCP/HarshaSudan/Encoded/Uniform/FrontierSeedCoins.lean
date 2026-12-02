import PCP.HarshaSudan.Encoded.Uniform.FrontierSeedVerifier
import PCP.HarshaSudan.Encoded.Uniform.FrontierLengthCoins

/-! The Frontier 3SAT seed with a length-only coin budget. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The sixteen-query Frontier seed with a length-only polynomial-time coin budget. -/
theorem exists_constructible_frontierThreeSAT_seed (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ → ℕ) (count : List Bool → ℕ) (V : Cslib.Complexity.PCPVerifier (List Bool)),
      ComputableInPolyTime r encUnary encUnary ∧
      ComputableInPolyTime count encBits encUnary ∧ V.PolyTime encBits ∧
      V.coins = (fun source => r source.length) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ (6+ε)*PCP.logInputSize n) ∧
      ∀ source : List Bool,
        (∀ tape, (V.queries (source, tape)).length = 16) ∧
        (∀ tape, tape.length = r source.length →
          ∀ i ∈ V.queries (source, tape), i < count source) ∧
        (source ∈ frontierThreeSATLanguage →
          ∃ proof : List Bool, proof.length = count source ∧
            ∀ tape, tape.length = r source.length → V.accepts source proof tape = true) ∧
        (source ∉ frontierThreeSATLanguage → ∀ proof : List Bool,
          Probability.eventProb (fun R : RandTape (r source.length) =>
            V.accepts source proof (List.ofFn R) = true) ≤ (3/4 : ℝ)) := by
  obtain ⟨k,hk,hbudget⟩ := exists_sourceLengthCoinBudget ε hε
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨V,count,hV,hcount,hcorrect⟩ := exists_uniform_frontierSeedVerifier (1/k) (by positivity)
  let r := sourceLengthCoinBudget k
  have hr := sourceLengthCoinBudget_computableInPolyTime k
  have hdom (source : List Bool) : V.coins source ≤ r source.length := by
    exact_mod_cast (hcorrect source).1.trans (sourceLengthCoinBudget_dominates k source.length hk)
  obtain ⟨W,hW,hcoins,hqueries,haccept⟩ := frontierPCPVerifier_padCoins V r hV hr
  refine ⟨r,count,W,hr,hcount,hW,hcoins,hbudget,?_⟩
  intro source
  obtain ⟨_,hlen,haddr,hcomplete,hsound⟩ := hcorrect source
  have htake (tape : List Bool) (htape : tape.length = r source.length) :
      (tape.take (V.coins source)).length = V.coins source := by
    rw [List.length_take, htape, Nat.min_eq_left (hdom source)]
  refine ⟨?_,?_,?_,?_⟩
  · intro tape
    rw [hqueries]
    exact hlen _
  · intro tape htape
    rw [hqueries]
    exact haddr _ (htake tape htape)
  · intro hsat
    obtain ⟨proof,hproof,hall⟩ := hcomplete hsat
    refine ⟨proof,hproof,fun tape htape => ?_⟩
    rw [haccept]
    exact hall _ (htake tape htape)
  · intro hno proof
    simp_rw [haccept]
    rw [sourceCoinEvent_take (hdom source) (fun tape => V.accepts source proof tape = true)]
    exact hsound hno proof

end PCP.HarshaSudan.BinaryPolynomial
