import PCP.MRTwoQuery.Encoded.WalkCoins
import PCP.MRTwoQuery.Encoded.VisitRepetition
import PCP.HarshaSudan.Encoded.Uniform.FrontierSeedCoins

/-!
# Frontier repetition of the source verifier

Expander walks amplify the soundness of the 16-query 3SAT seed verifier on a single proof.
The low-error family uses logarithmically many visits in the inverse target error.
-/

namespace PCP.MRTwoQuery

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
  PCP.HarshaSudan.BinaryPolynomial in
/-- Expander-walk repetition on a single proof using the Frontier 3SAT seed and rotation. -/
theorem exists_uniform_frontier_runtime_repetition :
    ∃ (r : ℕ → ℕ) (count : List Bool → ℕ) (C N : ℕ),
      0 < C ∧ ComputableInPolyTime r encUnary encUnary ∧
      ComputableInPolyTime count encBits encUnary ∧
      (∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n) ∧
      ∀ k : ℕ → ℕ, ComputableInPolyTime k encUnary encUnary → ∃ (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool)),
        ComputableInPolyTime R encUnary encUnary ∧ (∀ n, R n ≤ r n+C*k n) ∧
        W.PolyTime encBits ∧ W.coins = (fun source => R source.length) ∧
        ∀ source : List Bool,
          (∀ tape, (W.queries (source,tape)).length = (k source.length+1)*16) ∧
          (∀ tape i, i ∈ W.queries (source,tape) → i < count source) ∧
          (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
            ∃ proof : List Bool, proof.length = count source ∧
              ∀ tape, W.accepts source proof tape = true) ∧
          (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → ∀ proof : List Bool,
            Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
              W.accepts source proof (List.ofFn tape) = true) ≤ (7/8 : ℝ)^(k source.length)) := by
  obtain ⟨r,count,V,hr,hcount,hV,_,hlog,hcorrect⟩ :=
    exists_constructible_frontierThreeSAT_seed 1 (by norm_num)
  have hlog' : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n := by
    simpa only [show (6+(1:ℝ))=7 by norm_num] using hlog
  obtain ⟨u,_,hbound⟩ := frontierDyadicWalk_power_bound
  obtain ⟨N,hN⟩ := hlog'
  let C := max 1 (u*arithmeticCoinWidth)
  refine ⟨r,count,C,N,lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left _ _),hr,hcount,hN,?_⟩
  intro k hk
  let R := fun n => r n + (k n*u)*arithmeticCoinWidth
  let visit := fun p : (List Bool × List Bool) × ℕ => frontierSeedWalkVisit r (p.2*u) p.1
  have hR : ComputableInPolyTime R encUnary encUnary :=
    unary_add' hr (unary_mul' (unary_mul' hk (const u)) (const arithmeticCoinWidth))
  let data := encPair encBits encBits
  have hvisit : ComputableInPolyTime visit (encPair data encUnary) encBits :=
    (frontierSeedWalkVisit_runtime_computableInPolyTime r hr ⟨N,hN⟩).comp
      ((fst data encUnary).prod (unary_mul' (snd data encUnary) (const u)))
  obtain ⟨W,hW,hcoins,hrepeat⟩ := exists_frontier_runtime_visit_repetition V hV 16
    (fun p => (hcorrect p.1).1 p.2) R (fun n => k n+1) hR (unary_add' hk (const 1)) visit hvisit
  refine ⟨R,W,hR,?_,hW,hcoins,?_⟩
  · intro n
    apply Nat.add_le_add_left
    calc
      (k n*u)*arithmeticCoinWidth = (u*arithmeticCoinWidth)*k n := by ring
      _ ≤ C*k n := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  · intro source
    obtain ⟨_,haddr,hyes,hno⟩ := hcorrect source
    refine ⟨fun tape => (hrepeat source tape).2.1,?_,?_,?_⟩
    · intro tape i hi
      rw [(hrepeat source tape).1] at hi
      obtain ⟨row,hrow,hi⟩ := List.mem_flatten.mp hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrow
      exact haddr _ (frontierSeedWalkVisit_length r source tape _) i hi
    · intro hsat
      obtain ⟨proof,hlen,hall⟩ := hyes hsat
      refine ⟨proof,hlen,fun tape => ((hrepeat source tape).2.2 proof).mpr ?_⟩
      intro j
      exact hall _ (frontierSeedWalkVisit_length r source tape _)
    · intro hreject proof
      let width := r source.length
      let E := fun tape => V.accepts source proof tape = true
      let A := fun i : Fin (2^width) => E (Cslib.BitString.lowBits width i.val)
      have hA : Probability.eventProb A ≤ (3/4 : ℝ) := by
        have hevent : Probability.eventProb (fun tape : Fin width → Bool => E (List.ofFn tape)) =
            Probability.eventProb A := by
          apply Probability.eventProb_equiv (Cslib.BitString.equivFin width)
          intro tape
          have hh : Cslib.BitString.lowBits width ((Cslib.BitString.equivFin width) tape).val =
              List.ofFn tape := by
            rw [← Turing.MultiTapeTM.ofBits_ofFn, Turing.MultiTapeTM.ofBits_eq_lsbValue]
            simpa only [List.length_ofFn] using Cslib.BitString.lowBits_lsbValue (List.ofFn tape)
          simp only [A,hh]
        rw [← hevent]
        exact hno hreject proof
      have hevent : (fun tape : Fin (R source.length) → Bool =>
          W.accepts source proof (List.ofFn tape) = true) =
          fun tape => ∀ j : Fin (k source.length+1), E (visit ((source,List.ofFn tape),j.val)) := by
        funext tape
        exact propext ((hrepeat source (List.ofFn tape)).2.2 proof)
      rw [hevent, frontierSeedWalkVisit_power_eventProb r source u (k source.length) E]
      exact hbound (2^width) (pow_pos (by decide) _) A hA (k source.length)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
  PCP.HarshaSudan.BinaryPolynomial in
/-- Expander-walk repetition on a single proof using the Frontier 3SAT seed and rotation. -/
theorem exists_uniform_frontier_repetition :
    ∃ (r : ℕ → ℕ) (count : List Bool → ℕ) (C N : ℕ),
      0 < C ∧ ComputableInPolyTime r encUnary encUnary ∧
      ComputableInPolyTime count encBits encUnary ∧
      (∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n) ∧
      ∀ k : ℕ, ∃ (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool)),
        ComputableInPolyTime R encUnary encUnary ∧ (∀ n, R n ≤ r n+C*k) ∧
        W.PolyTime encBits ∧ W.coins = (fun source => R source.length) ∧
        ∀ source : List Bool,
          (∀ tape, (W.queries (source,tape)).length = (k+1)*16) ∧
          (∀ tape i, i ∈ W.queries (source,tape) → i < count source) ∧
          (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
            ∃ proof : List Bool, proof.length = count source ∧
              ∀ tape, W.accepts source proof tape = true) ∧
          (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → ∀ proof : List Bool,
            Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
              W.accepts source proof (List.ofFn tape) = true) ≤ (7/8 : ℝ)^k) := by
  obtain ⟨r,count,C,N,hC,hr,hcount,hN,hfamily⟩ := exists_uniform_frontier_runtime_repetition
  exact ⟨r,count,C,N,hC,hr,hcount,hN,fun k => hfamily (fun _ => k) (const k)⟩

open Turing.MultiTapeTM in
/-- One Frontier verifier family provides any positive target soundness error. -/
theorem exists_uniform_frontier_lowError_source :
    ∃ (r : ℕ → ℕ) (count : List Bool → ℕ) (coinC N : ℕ) (walkC : ℝ),
      0 < coinC ∧ 0 < walkC ∧ ComputableInPolyTime r encUnary encUnary ∧
      ComputableInPolyTime count encBits encUnary ∧
      (∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ 7*PCP.logInputSize n) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∃ (t : ℕ) (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool)),
          0 < t ∧ (t : ℝ) ≤ walkC*Real.log (1/η)+walkC ∧
          ComputableInPolyTime R encUnary encUnary ∧ (∀ n, R n ≤ r n+coinC*t) ∧
          W.PolyTime encBits ∧ W.coins = (fun source => R source.length) ∧
          ∀ source : List Bool,
            (∀ tape, (W.queries (source,tape)).length = 16*t) ∧
            (∀ tape i, i ∈ W.queries (source,tape) → i < count source) ∧
            (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
              ∃ proof : List Bool, proof.length = count source ∧
                ∀ tape, W.accepts source proof tape = true) ∧
            (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → ∀ proof : List Bool,
              Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
                W.accepts source proof (List.ofFn tape) = true) ≤ η) := by
  obtain ⟨r,count,coinC,N,hcoin,hr,hcount,hN,hfamily⟩ := exists_uniform_frontier_repetition
  obtain ⟨walkC,hwalk,hchoose⟩ := PCP.exists_geometric_walkLength_uniform
    (theta := (7/8:ℝ)) (by norm_num) (by norm_num)
  refine ⟨r,count,coinC,N,walkC,hcoin,hwalk,hr,hcount,hN,?_⟩
  intro η hη hη1
  obtain ⟨t,ht,hdecay,htbound⟩ := hchoose η hη hη1
  obtain ⟨R,W,hR,hcoins,hW,hcoinEq,hcorrect⟩ := hfamily (t-1)
  have hlength : t-1+1=t := Nat.sub_add_cancel ht
  refine ⟨t,R,W,ht,htbound,hR,?_,hW,hcoinEq,?_⟩
  · intro n
    exact (hcoins n).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  · intro source
    obtain ⟨hlen,haddr,hyes,hno⟩ := hcorrect source
    refine ⟨?_,haddr,hyes,fun h proof => (hno h proof).trans hdecay⟩
    simpa only [hlength,Nat.mul_comm] using hlen

end PCP.MRTwoQuery
