import PCP.Dinur.MainStep.RoutedHadamardIteration
import PCP.Dinur.VerifierFamily
import PCP.Dinur.EdgePadding
import PCP.Dinur.ShortPCP.ThreeSATGraph
import PCP.Dinur.ShortPCP.TwoVariable
import PCP.Dinur.BenSassonSudan.Citation
import PCP.Dinur.ShortPCP.Composition
import PCP.Verifier.ThreeSAT

/-!
# Short-PCP seed for Dinur's almost-linear theorem

Dinur's Lemma 8.3 (*The PCP theorem by gap amplification*) supplies the seed for the
almost-linear-size PCP: a nearly-linear-size constraint graph over a fixed constant
alphabet, with perfect completeness and inverse-polylogarithmic unsat gap. Applying
`O(log log n)` rounds of gap amplification and alphabet reduction to it then gives a
constant gap.

This file states that lemma in constraint-graph form (`combpcpLemma83_shortPCPSeed`) and
follows it by `O(log log n)` rounds of Dinur's main step (preprocessing, powering, and
alphabet reduction by long-code composition over a Hadamard source), each given by
`exists_positiveGraphState_routedHadamard_next_uniform`; we call these routed-Hadamard
rounds. The number of rounds depends only
on the input size and the seed's gap exponent, not on whether the formula is satisfiable.

## Main results

* `combpcpLemma83_shortPCPSeed`: Lemma 8.3 for sized 3SAT instances, over `Fin 8`.
* `combpcpLemma83_tail_constantGap`: the seed followed by the routed-Hadamard rounds gives a
  constant gap with size `B^{O(log log n)} · n · polylog n`.
* `combpcpLemma83_tail_familyVerifier`, `combpcpLemma83_tail_commonEdgeFamilyVerifier`: the
  same result as a finite PCP verifier family for each input size; the second version pads
  all graphs of one size to a common edge count.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace RoutedPrep1

open scoped BigOperators

noncomputable section

/-! ## The direct 3SAT constraint graph -/

/--
The direct 3SAT constraint graph `ofThreeSAT` as a positive graph state: it is satisfiable
iff `φ` is, it has gap at least `1 / |E|` when `φ` is unsatisfiable, and its size is at most
`4n`.

This is not Lemma 8.3: the size is linear, but the gap `1 / |E|` is far below the
inverse-polylogarithmic gap of the Ben-Sasson–Sudan short-PCP seed that Dinur uses.
-/
theorem directThreeSAT_positiveGraphState (n : ℕ) (φ : PCP.SizedThreeSAT n) :
    ∃ st : PositiveGraphState ThreeSATSymbol,
      (st.graph.Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ) ∧
      (¬ PCP.sizedThreeSATSatisfiable φ →
        1 / ((st.graph.numEdges : ℕ) : ℝ) ≤ st.gap) ∧
      st.rsize ≤ (4 * n : ℕ) := by
  classical
  let st : PositiveGraphState ThreeSATSymbol :=
    { V := ThreeSATVertex φ.1
      fintype := inferInstance
      decidableEq := inferInstance
      graph := ofThreeSAT φ.1
      numEdges_pos := numEdges_ofThreeSAT_pos φ.1 }
  refine ⟨st, ?_, ?_, ?_⟩
  · simpa [st, PCP.sizedThreeSATSatisfiable] using
      satisfiable_ofThreeSAT_iff φ.1
  · intro hunsat
    simpa [st, PositiveGraphState.gap, PCP.sizedThreeSATSatisfiable] using
      one_div_numEdges_le_UNSAT_ofThreeSAT_of_unsat φ.1 hunsat
  · have hsize := PCP.Dinur.ConstraintGraph.size_ofThreeSAT_le_four_mul_sized φ
    dsimp [st, PositiveGraphState.rsize]
    exact_mod_cast hsize

/-- For `ε > 0` there is `N` with `2 ≤ ε · 2^N`. -/
theorem exists_pow_two_ge_two_div (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ ε * 2 ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, ?_⟩
  have h2 : (N : ℝ) < 2 ^ N := by exact_mod_cast N.lt_two_pow_self
  have hlt : 2 / ε < 2 ^ N := lt_trans hN h2
  rw [div_lt_iff₀ hε] at hlt
  linarith

/--
Dinur's Lemma 8.3 (the Ben-Sasson–Sudan short-PCP seed), in constraint-graph form. There are
exponents `pSize, pGap > 0` such that every 3SAT instance `φ` of size `n` (variables plus
clauses) has a positive graph state over `Fin 8` that is satisfiable iff `φ` is, has gap at least
`1 / (log₂ n + 2)^pGap` when `φ` is unsatisfiable, and has size at most
`n · (log₂ n + 2)^pSize`.

The proof combines `benSassonSudan_main` with `shortPCPComposition_main` (at
`localScale = (log₂ n + 2)^a₂`) and absorbs their size and gap constants into the two
exponents. `PCP.Dinur.ShortPCP.TwoVariable` supplies the two-variable consistency graph,
satisfiability equivalence for positive arity, and the `1/(2q)` gap loss from a
half-rejecting arity-`q` system.
-/
theorem combpcpLemma83_shortPCPSeed :
    ∃ pSize pGap : ℕ, 0 < pSize ∧ 0 < pGap ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
        ∃ st : PositiveGraphState (Fin 8),
          (st.graph.Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ) ∧
          (¬ PCP.sizedThreeSATSatisfiable φ →
            1 / ((Nat.log 2 n : ℝ) + 2) ^ pGap ≤ st.gap) ∧
          st.rsize ≤ (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize := by
  classical
  obtain ⟨a1, a2, ha1, ha2, hbss⟩ := benSassonSudan_main
  obtain ⟨ε, b, hε_pos, hε_le, hb_pos, hcomp⟩ := shortPCPComposition_main
  obtain ⟨N, hN⟩ := exists_pow_two_ge_two_div ε hε_pos
  refine ⟨a1 + a2 * (b + 1) + 2, a2 + N, by positivity, by omega, ?_⟩
  intro n φ
  obtain ⟨B, hBsat, hBhalf⟩ := hbss n φ
  let := B.fintypeX
  let := B.decidableEqX
  have hlocalScale : 2 ≤ (Nat.log 2 n + 2) ^ a2 := by
    have hbase : 2 ≤ Nat.log 2 n + 2 := by omega
    calc
      2 ≤ Nat.log 2 n + 2 := hbase
      _ = (Nat.log 2 n + 2) ^ 1 := by simp
      _ ≤ (Nat.log 2 n + 2) ^ a2 :=
        Nat.pow_le_pow_right (by omega) ha2
  obtain ⟨st, hstsat, hstgap, hstsize⟩ :=
    hcomp B.X B.q B.q_pos B.csp B.constraints_pos
      ((Nat.log 2 n + 2) ^ a2) hlocalScale B.q_le B.predicateSize_le
  refine ⟨st, ?_, ?_, ?_⟩
  · exact hstsat.trans
      ((ShortPCPSeed.twoVariableGraph_satisfiable_iff B.csp B.q_pos).trans hBsat)
  · intro hunsat
    have hhalf := hBhalf hunsat
    have htwovar : (1 : ℝ) / (2 * (B.q : ℝ)) ≤ (ShortPCPSeed.twoVariableGraph B.csp).UNSAT :=
      ShortPCPSeed.twoVariableGraph_UNSAT_ge_of_half_reject B.csp B.constraints_pos B.q_pos hhalf
    set L : ℝ := (Nat.log 2 n : ℝ) + 2 with hL_def
    have hL2 : (2 : ℝ) ≤ L := by
      have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)
      linarith
    have hqR_pos : (0 : ℝ) < (B.q : ℝ) := by exact_mod_cast B.q_pos
    have hqR_le : (B.q : ℝ) ≤ L ^ a2 := by
      have hnat := B.q_le
      calc (B.q : ℝ) ≤ ((Nat.log 2 n + 2) ^ a2 : ℕ) := by exact_mod_cast hnat
        _ = L ^ a2 := by push_cast [hL_def]; ring
    have hLN : (2 : ℝ) ^ N ≤ L ^ N := pow_le_pow_left₀ (by norm_num) hL2 N
    have hεLN : (2 : ℝ) ≤ ε * L ^ N :=
      hN.trans (mul_le_mul_of_nonneg_left hLN hε_pos.le)
    have key : (1 : ℝ) / L ^ (a2 + N) ≤ ε / (2 * (B.q : ℝ)) := by
      rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (2 : ℝ) * (B.q : ℝ) ≤ (ε * L ^ N) * (B.q : ℝ) :=
        mul_le_mul_of_nonneg_right hεLN hqR_pos.le
      have h2 : (ε * L ^ N) * (B.q : ℝ) ≤ (ε * L ^ N) * L ^ a2 :=
        mul_le_mul_of_nonneg_left hqR_le (by positivity)
      nlinarith [h1, h2]
    have hgap1 :
        ε * (1 / (2 * (B.q : ℝ))) ≤ ε * (ShortPCPSeed.twoVariableGraph B.csp).UNSAT :=
      mul_le_mul_of_nonneg_left htwovar hε_pos.le
    have hrw : ε / (2 * (B.q : ℝ)) = ε * (1 / (2 * (B.q : ℝ))) := by ring
    rw [hrw] at key
    linarith [key, hgap1, hstgap]
  · set L : ℝ := (Nat.log 2 n : ℝ) + 2 with hL_def
    have hL2 : (2 : ℝ) ≤ L := by
      have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)
      linarith
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hXR_le : (Fintype.card B.X : ℝ) ≤ (n : ℝ) * L ^ a1 := by
      have hnat := B.varCard_le
      calc (Fintype.card B.X : ℝ) ≤ ((n * (Nat.log 2 n + 2) ^ a1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
        _ = (n : ℝ) * L ^ a1 := by push_cast [hL_def]; ring
    have hmR_le : (B.csp.constraints.length : ℝ) ≤ (n : ℝ) * L ^ a1 := by
      have hnat := B.constraints_le
      calc (B.csp.constraints.length : ℝ) ≤ ((n * (Nat.log 2 n + 2) ^ a1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
        _ = (n : ℝ) * L ^ a1 := by push_cast [hL_def]; ring
    have hqR_le : (B.q : ℝ) ≤ L ^ a2 := by
      have hnat := B.q_le
      calc (B.q : ℝ) ≤ ((Nat.log 2 n + 2) ^ a2 : ℕ) := by exact_mod_cast hnat
        _ = L ^ a2 := by push_cast [hL_def]; ring
    have hpow_a1 : L ^ a1 ≤ L ^ (a1 + a2) := by
      rw [pow_add]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
    have hXR_common :
        (Fintype.card B.X : ℝ) ≤ (n : ℝ) * L ^ (a1 + a2) :=
      hXR_le.trans (mul_le_mul_of_nonneg_left hpow_a1 (by positivity))
    have hmR_common :
        (B.csp.constraints.length : ℝ) ≤ (n : ℝ) * L ^ (a1 + a2) :=
      hmR_le.trans (mul_le_mul_of_nonneg_left hpow_a1 (by positivity))
    have hmqR_common :
        (B.csp.constraints.length : ℝ) * (B.q : ℝ) ≤
          (n : ℝ) * L ^ (a1 + a2) := by
      calc
        (B.csp.constraints.length : ℝ) * (B.q : ℝ)
            ≤ ((n : ℝ) * L ^ a1) * L ^ a2 := by gcongr
        _ = (n : ℝ) * L ^ (a1 + a2) := by rw [pow_add]; ring
    have hsource :
        ((ShortPCPSeed.twoVariableGraph B.csp).size : ℝ) ≤
          3 * (n : ℝ) * L ^ (a1 + a2) := by
      rw [ShortPCPSeed.twoVariableGraph_size]
      push_cast
      nlinarith [hXR_common, hmR_common, hmqR_common]
    have hscale :
        (((Nat.log 2 n + 2) ^ a2 : ℕ) : ℝ) = L ^ a2 := by
      push_cast [hL_def]
      ring
    have hthree : (3 : ℝ) ≤ L ^ 2 := by nlinarith
    calc st.rsize
        ≤ ((ShortPCPSeed.twoVariableGraph B.csp).size : ℝ) *
            (((Nat.log 2 n + 2) ^ a2 : ℕ) : ℝ) ^ b := hstsize
      _ = ((ShortPCPSeed.twoVariableGraph B.csp).size : ℝ) * (L ^ a2) ^ b := by
          rw [hscale]
      _ ≤ (3 * (n : ℝ) * L ^ (a1 + a2)) * (L ^ a2) ^ b := by gcongr
      _ = 3 * (n : ℝ) * L ^ (a1 + a2 + a2 * b) := by
          rw [← pow_mul]
          conv_rhs => rw [pow_add]
          ring
      _ ≤ (n : ℝ) * L ^ (a1 + a2 + a2 * b + 2) := by
          have hpow_nonneg : (0 : ℝ) ≤ L ^ (a1 + a2 + a2 * b) := by positivity
          have hbase :
              3 * L ^ (a1 + a2 + a2 * b) ≤
                L ^ (a1 + a2 + a2 * b) * L ^ 2 := by
            calc
              3 * L ^ (a1 + a2 + a2 * b)
                  ≤ L ^ 2 * L ^ (a1 + a2 + a2 * b) :=
                mul_le_mul_of_nonneg_right hthree hpow_nonneg
              _ = L ^ (a1 + a2 + a2 * b) * L ^ 2 := by ring
          calc
            3 * (n : ℝ) * L ^ (a1 + a2 + a2 * b)
                = (n : ℝ) * (3 * L ^ (a1 + a2 + a2 * b)) := by ring
            _ ≤ (n : ℝ) * (L ^ (a1 + a2 + a2 * b) * L ^ 2) :=
              mul_le_mul_of_nonneg_left hbase (by positivity)
            _ = (n : ℝ) * L ^ (a1 + a2 + a2 * b + 2) := by
              simp only [pow_add]
      _ = (n : ℝ) * L ^ (a1 + a2 * (b + 1) + 2) := by
          congr 2
          ring

/-- The routed-Hadamard rounds after the seed, for an edge-expander family `E`. There are
constants `0 < γ ≤ 1` and `B ≥ 1` such that for every positive `Fin 8` graph state `st0` and
all `n, p` there is a state `stK` with: if `gap st0 ≥ 1 / (log₂ n + 2)^p` then
`gap stK ≥ γ`; if `gap st0 = 0` then `gap stK = 0`; and
`rsize stK ≤ B^(p (⌊log₂ (log₂ n + 2)⌋ + 1) + 1) · rsize st0`. The number of rounds is fixed
by `n` and `p`, independently of the gap of `st0`. -/
theorem positiveGraphState_fin8_tail_conditional_of_supply
    (E : EdgeExpanderSupply (Fin 8)) :
    ∃ gamma B : ℝ, 0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧
      ∀ (st0 : PositiveGraphState (Fin 8)) (n p : ℕ),
        ∃ stK : PositiveGraphState (Fin 8),
          (1 / ((Nat.log 2 n : ℝ) + 2) ^ p ≤ st0.gap → gamma ≤ stK.gap) ∧
          (st0.gap = 0 → stK.gap = 0) ∧
          stK.rsize ≤
            B ^ (p * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) * st0.rsize := by
  classical
  obtain ⟨β, _hβ, T, hgamma_pos, hgamma_le_one, hB_ge_one, hnext⟩ :=
    exists_positiveGraphState_routedHadamard_next_uniform E
  let gamma := routedPrep1OccurrenceHadamardAlphaFloor E β T
  let B := routedPrep1OccurrenceHadamardSizeBound E β T
  refine ⟨gamma, B, hgamma_pos, hgamma_le_one, hB_ge_one, ?_⟩
  intro st0 n p
  let next : PositiveGraphState (Fin 8) → PositiveGraphState (Fin 8) :=
    fun st => Classical.choose (hnext st)
  let stSeq : ℕ → PositiveGraphState (Fin 8) :=
    fun i => PositiveGraphState.iterate next i st0
  let s : ℕ → ℝ := fun i => (stSeq i).rsize
  let g : ℕ → ℝ := fun i => (stSeq i).gap
  let C : ℕ → ℝ := fun _ => B
  let a : ℕ → ℝ := fun _ => 2
  let L := Nat.log 2 (Nat.log 2 n + 2)
  let m := p * (L + 1) + 1
  let N := (Nat.log 2 n + 2) ^ p
  have hs : ∀ i, s (i + 1) ≤ C i * s i := by
    intro i
    have hspec := Classical.choose_spec (hnext (stSeq i))
    exact by
      simpa [s, C, stSeq, next, PositiveGraphState.iterate] using hspec.2.2
  have hgrow : ∀ i, min (a i * g i) gamma ≤ g (i + 1) := by
    intro i
    have hspec := Classical.choose_spec (hnext (stSeq i))
    exact by
      simpa [g, a, gamma, stSeq, next, PositiveGraphState.iterate] using hspec.1
  have ha : ∀ i, (2 : ℝ) ≤ a i := by
    intro i
    simp [a]
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    exact le_trans zero_le_one hB_ge_one
  have hCB : ∀ i, C i ≤ B := by
    intro i
    simp [C]
  have hs0 : 0 ≤ s 0 := by
    simp [s, stSeq, PositiveGraphState.rsize]
  have hNcast : (N : ℝ) = ((Nat.log 2 n : ℝ) + 2) ^ p := by
    simp [N]
  have hNpos : 0 < N := by
    simp [N]
  have hlog : Nat.log 2 N ≤ p * (L + 1) := by
    simp [N, L]
    exact VariableIteration.nat_log_pow_le 2 (Nat.log 2 n + 2) p (by norm_num)
  have hround : Nat.log 2 N + 1 ≤ m := by
    simp [m]
    exact hlog
  have hzero_seq : ∀ i, st0.gap = 0 → (stSeq i).gap = 0 := by
    intro i
    induction i with
    | zero =>
        intro hzero
        simp [stSeq, hzero]
    | succ i ih =>
        intro hzero
        have hprev : (stSeq i).gap = 0 := ih hzero
        have hspec := Classical.choose_spec (hnext (stSeq i))
        have hnext_zero : (next (stSeq i)).gap = 0 := hspec.2.1 hprev
        simpa [stSeq, next, PositiveGraphState.iterate] using hnext_zero
  refine ⟨stSeq (Nat.log 2 N + 1), ?_, ?_, ?_⟩
  · intro hgstart
    have hg0 : 0 ≤ g 0 := le_trans (by positivity) hgstart
    have hgstartN : 1 / (N : ℝ) ≤ g 0 := by
      rwa [hNcast]
    simpa [g] using
      VariableIteration.rounds_to_constant hgrow ha hgamma_pos.le hgamma_le_one
        hg0 N hNpos hgstartN
  · exact hzero_seq (Nat.log 2 N + 1)
  · have hsize :=
      VariableIteration.iterated_size_le_of_rounds_le hs hC hCB hB_ge_one hs0 hround
    simpa [s, stSeq, PositiveGraphState.iterate, m, L] using hsize

/-- Lemma 8.3 followed by `O(log log n)` routed-Hadamard rounds, for an edge-expander family
`E`: there are constants `0 < γ ≤ 1`, `B ≥ 1` and `pSize, pGap > 0` such that every
3SAT instance `φ` of size `n` has a `Fin 8` graph state that is satisfiable iff `φ` is,
has gap at least `γ` when `φ` is unsatisfiable, and has size at most
`B^(pGap (⌊log₂ (log₂ n + 2)⌋ + 1) + 1) · n · (log₂ n + 2)^pSize`. -/
theorem combpcpLemma83_tail_constantGap_of_supply
    (E : EdgeExpanderSupply (Fin 8)) :
    ∃ gamma B : ℝ, ∃ pSize pGap : ℕ,
      0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧ 0 < pSize ∧ 0 < pGap ∧
        ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
          ∃ stK : PositiveGraphState (Fin 8),
            (stK.graph.Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ) ∧
            (¬ PCP.sizedThreeSATSatisfiable φ → gamma ≤ stK.gap) ∧
            stK.rsize ≤
              B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
                ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize) := by
  classical
  obtain ⟨pSize, pGap, hpSize, hpGap, hseed⟩ := combpcpLemma83_shortPCPSeed
  obtain ⟨gamma, B, hgamma_pos, hgamma_le_one, hB_ge_one, htail⟩ :=
    positiveGraphState_fin8_tail_conditional_of_supply E
  refine ⟨gamma, B, pSize, pGap, hgamma_pos, hgamma_le_one, hB_ge_one,
    hpSize, hpGap, ?_⟩
  intro n φ
  obtain ⟨st0, hsat0, hgap0, hsize0⟩ := hseed n φ
  obtain ⟨stK, hgapK, hzeroK, hsizeK⟩ := htail st0 n pGap
  refine ⟨stK, ?_, ?_, ?_⟩
  · constructor
    · intro hsatK
      by_contra hunsat
      have hgap_pos : 0 < stK.gap := lt_of_lt_of_le hgamma_pos (hgapK (hgap0 hunsat))
      have hgap_zero : stK.gap = 0 := by
        have h := (UNSAT_eq_zero_iff_satisfiable stK.graph).mpr hsatK
        simpa [PositiveGraphState.gap] using h
      linarith
    · intro hsat
      have hsat_graph0 : st0.graph.Satisfiable := hsat0.mpr hsat
      have hgap0_zero : st0.gap = 0 := by
        have h := (UNSAT_eq_zero_iff_satisfiable st0.graph).mpr hsat_graph0
        simpa [PositiveGraphState.gap] using h
      have hgapK_zero : stK.gap = 0 := hzeroK hgap0_zero
      have hsat_graphK : stK.graph.Satisfiable :=
        (UNSAT_eq_zero_iff_satisfiable stK.graph).mp (by
          simpa [PositiveGraphState.gap] using hgapK_zero)
      exact hsat_graphK
  · intro hunsat
    exact hgapK (hgap0 hunsat)
  · have hpow_nonneg :
        0 ≤ B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) :=
      pow_nonneg (le_trans zero_le_one hB_ge_one) _
    exact le_trans hsizeK (mul_le_mul_of_nonneg_left hsize0 hpow_nonneg)

/-- `combpcpLemma83_tail_constantGap_of_supply` without the expander-family argument,
using the edge-expander family over `Fin 8` given by `exists_edgeExpanderSupply`. -/
theorem combpcpLemma83_tail_constantGap :
    ∃ gamma B : ℝ, ∃ pSize pGap : ℕ,
      0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧ 0 < pSize ∧ 0 < pGap ∧
        ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
          ∃ stK : PositiveGraphState (Fin 8),
            (stK.graph.Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ) ∧
            (¬ PCP.sizedThreeSATSatisfiable φ → gamma ≤ stK.gap) ∧
            stK.rsize ≤
              B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
                ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize) := by
  obtain ⟨E⟩ := exists_edgeExpanderSupply (Fin 8)
  exact combpcpLemma83_tail_constantGap_of_supply E

/-- `combpcpLemma83_tail_constantGap` as a PCP verifier family for each input size `n`
(`familyVerifier`, built from `ConstraintGraphVerifierFamily`): there is `0 < γ ≤ 1` such
that for every `n` the verifier over 3SAT instances of size `n` has a valid proof
for `φ` iff `φ` is satisfiable, has perfect completeness, and has soundness `1 - γ`. The
graph may depend on the formula; since the statements of a fixed size form a finite type,
the proof tables are padded to one maximum length and the edge-sampling randomness is the
dependent product of the per-formula edge spaces. -/
theorem combpcpLemma83_tail_familyVerifier :
    ∃ gamma : ℝ, 0 < gamma ∧ gamma ≤ 1 ∧
      ∀ n : ℕ,
        ∃ (Vtx : PCP.SizedThreeSAT n → Type)
          (instF : ∀ φ, Fintype (Vtx φ))
          (instD : ∀ φ, DecidableEq (Vtx φ))
          (G : ∀ φ, ConstraintGraph (Vtx φ) (Fin 8)),
          letI : ∀ φ, Fintype (Vtx φ) := instF
          letI : ∀ φ, DecidableEq (Vtx φ) := instD
          Nonempty ((φ : PCP.SizedThreeSAT n) → familyRand Vtx G φ) ∧
          (∀ φ,
            (familyVerifier Vtx G).HasValidProof φ ↔
              PCP.sizedThreeSATSatisfiable φ) ∧
          (familyVerifier Vtx G).CompletenessOne ∧
          (familyVerifier Vtx G).Soundness (1 - gamma) := by
  classical
  obtain ⟨gamma, _B, _pSize, _pGap, hgamma_pos, hgamma_le_one, _hB,
    _hpSize, _hpGap, hgraph⟩ := combpcpLemma83_tail_constantGap
  refine ⟨gamma, hgamma_pos, hgamma_le_one, ?_⟩
  intro n
  let st : PCP.SizedThreeSAT n → PositiveGraphState (Fin 8) :=
    fun φ => Classical.choose (hgraph n φ)
  let Vtx : PCP.SizedThreeSAT n → Type := fun φ => (st φ).V
  let instF : ∀ φ, Fintype (Vtx φ) := fun φ => (st φ).fintype
  let instD : ∀ φ, DecidableEq (Vtx φ) := fun φ => (st φ).decidableEq
  let : ∀ φ, Fintype (Vtx φ) := instF
  let : ∀ φ, DecidableEq (Vtx φ) := instD
  let G : ∀ φ, ConstraintGraph (Vtx φ) (Fin 8) := fun φ => (st φ).graph
  refine ⟨Vtx, instF, instD, G, ?_⟩
  have hspec :
      ∀ φ,
        (G φ).Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ := by
    intro φ
    have hφ := Classical.choose_spec (hgraph n φ)
    simpa [G, st] using hφ.1
  have hEdges : ∀ φ, 0 < (G φ).numEdges := by
    intro φ
    exact (st φ).numEdges_pos
  have hRandNonempty :
      Nonempty ((φ : PCP.SizedThreeSAT n) → familyRand Vtx G φ) := by
    exact ⟨fun φ => Classical.choice (familyRand_nonempty Vtx G hEdges φ)⟩
  have hSound :
      ∀ φ, ¬ PCP.sizedThreeSATSatisfiable φ → 1 - (G φ).UNSAT ≤ 1 - gamma := by
    intro φ hunsat
    have hφ := Classical.choose_spec (hgraph n φ)
    have hgap : gamma ≤ (Classical.choose (hgraph n φ)).gap := hφ.2.1 hunsat
    change 1 - (Classical.choose (hgraph n φ)).gap ≤ 1 - gamma
    linarith
  refine ⟨hRandNonempty, ?_, ?_, ?_⟩
  · intro φ
    exact familyVerifier_hasValidProof_iff Vtx G
      (fun φ => PCP.sizedThreeSATSatisfiable φ) hspec φ
  · exact familyVerifier_completenessOne Vtx G
  · exact familyVerifier_soundness Vtx G
      (fun φ => PCP.sizedThreeSATSatisfiable φ) hspec hEdges hSound

/-- If every statement-indexed proof length is at most a real number `B ≥ 0`, so is their
finite maximum `QueryPCPVerifier.uniformProofSize`. -/
theorem uniformProofSize_cast_le_of_forall {Stmt : Type} [Fintype Stmt]
    (proofLen : Stmt → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ, (proofLen φ : ℝ) ≤ B) :
    (PCP.QueryPCPVerifier.uniformProofSize proofLen : ℝ) ≤ B := by
  unfold PCP.QueryPCPVerifier.uniformProofSize
  refine Finset.sup_induction (s := (Finset.univ : Finset Stmt)) (f := proofLen)
    (p := fun N : ℕ => (N : ℝ) ≤ B) ?hbot ?hsup ?hmem
  · simpa using hB
  · intro a ha b hb
    rw [Nat.cast_max]
    exact max_le ha hb
  · intro φ _hφ
    exact h φ

/-- `combpcpLemma83_tail_familyVerifier` with one common edge-sampling space per input size,
and with size bounds. All graphs of size `n` are first padded to a common edge count
`edgeCount` by `padEdgesTo`, which preserves satisfiability and loses at most a factor two in
`UNSAT`; the verifier then samples from `Fin edgeCount`. Both `edgeCount` and the uniform
proof length are at most `max 1 sizeBudget`, where
`sizeBudget = B^(pGap (⌊log₂ (log₂ n + 2)⌋ + 1) + 1) · n · (log₂ n + 2)^pSize`, and the
soundness is `1 - γ` with `γ` half the constant of `combpcpLemma83_tail_constantGap`. -/
theorem combpcpLemma83_tail_commonEdgeFamilyVerifier :
    ∃ gamma B : ℝ, ∃ pSize pGap : ℕ,
      0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧ 0 < pSize ∧ 0 < pGap ∧
      ∀ n : ℕ,
        let sizeBudget : ℝ :=
          B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
            ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize)
        ∃ (Vtx : PCP.SizedThreeSAT n → Type)
          (instF : ∀ φ, Fintype (Vtx φ))
          (instD : ∀ φ, DecidableEq (Vtx φ))
          (G : ∀ φ, ConstraintGraph (Vtx φ) (Fin 8))
          (edgeCount : ℕ)
          (hEdgeCount : ∀ φ, (G φ).edgeList.length = edgeCount),
          letI : ∀ φ, Fintype (Vtx φ) := instF
          letI : ∀ φ, DecidableEq (Vtx φ) := instD
          0 < edgeCount ∧
          (edgeCount : ℝ) ≤ max 1 sizeBudget ∧
          (PCP.QueryPCPVerifier.uniformProofSize (familyProofLen Vtx) : ℝ) ≤
            max 1 sizeBudget ∧
          (∀ φ,
            (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).HasValidProof φ ↔
              PCP.sizedThreeSATSatisfiable φ) ∧
          (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).CompletenessOne ∧
          (familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount).Soundness (1 - gamma) := by
  classical
  obtain ⟨gammaRaw, _B, _pSize, _pGap, hgammaRaw_pos, hgammaRaw_le_one, _hB,
    _hpSize, _hpGap, hgraph⟩ := combpcpLemma83_tail_constantGap
  let gamma : ℝ := gammaRaw / 2
  have hgamma_pos : 0 < gamma := by
    dsimp [gamma]
    positivity
  have hgamma_le_one : gamma ≤ 1 := by
    dsimp [gamma]
    linarith
  refine ⟨gamma, _B, _pSize, _pGap, hgamma_pos, hgamma_le_one, _hB,
    _hpSize, _hpGap, ?_⟩
  intro n
  let sizeBudget : ℝ :=
    _B ^ (_pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
      ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ _pSize)
  let st : PCP.SizedThreeSAT n → PositiveGraphState (Fin 8) :=
    fun φ => Classical.choose (hgraph n φ)
  let Vtx : PCP.SizedThreeSAT n → Type := fun φ => (st φ).V
  let instF : ∀ φ, Fintype (Vtx φ) := fun φ => (st φ).fintype
  let instD : ∀ φ, DecidableEq (Vtx φ) := fun φ => (st φ).decidableEq
  let : ∀ φ, Fintype (Vtx φ) := instF
  let : ∀ φ, DecidableEq (Vtx φ) := instD
  let Graw : ∀ φ, ConstraintGraph (Vtx φ) (Fin 8) := fun φ => (st φ).graph
  let edgeTarget : ℕ :=
    PCP.QueryPCPVerifier.uniformProofSize (fun φ : PCP.SizedThreeSAT n =>
      (Graw φ).numEdges)
  let edgeCount : ℕ := max 1 edgeTarget
  have hedgeCount_pos : 0 < edgeCount := by
    simp [edgeCount]
  have hEdgesRaw : ∀ φ, 0 < (Graw φ).numEdges := by
    intro φ
    exact (st φ).numEdges_pos
  have hRawLeTarget : ∀ φ, (Graw φ).numEdges ≤ edgeTarget := by
    intro φ
    simpa [edgeTarget] using
      PCP.QueryPCPVerifier.proofSize_le_uniformProofSize
        (fun φ : PCP.SizedThreeSAT n => (Graw φ).numEdges) φ
  have hRawLeEdgeCount : ∀ φ, (Graw φ).numEdges ≤ edgeCount := by
    intro φ
    exact le_trans (hRawLeTarget φ) (le_max_right 1 edgeTarget)
  have hsizeBudget_nonneg : 0 ≤ sizeBudget := by
    have hB_nonneg : 0 ≤ _B := le_trans zero_le_one _hB
    exact mul_nonneg (pow_nonneg hB_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (by positivity : 0 ≤ (Nat.log 2 n : ℝ) + 2) _))
  have hRawSizeBound : ∀ φ, ((Graw φ).size : ℝ) ≤ sizeBudget := by
    intro φ
    have hφ := Classical.choose_spec (hgraph n φ)
    have hsize := hφ.2.2
    dsimp [PositiveGraphState.rsize] at hsize
    change (((st φ).graph).size : ℝ) ≤ sizeBudget at hsize
    change ((Graw φ).size : ℝ) ≤ sizeBudget
    exact hsize
  have hRawNumEdgesBound : ∀ φ, ((Graw φ).numEdges : ℝ) ≤ sizeBudget := by
    intro φ
    have hnum_size : (Graw φ).numEdges ≤ (Graw φ).size := by
      unfold ConstraintGraph.size ConstraintGraph.numEdges
      omega
    exact le_trans (by exact_mod_cast hnum_size) (hRawSizeBound φ)
  have hRawProofLenBound : ∀ φ, (familyProofLen Vtx φ : ℝ) ≤ sizeBudget := by
    intro φ
    have hcard_size : Fintype.card (Vtx φ) ≤ (Graw φ).size := by
      unfold ConstraintGraph.size
      omega
    exact le_trans (by
      exact_mod_cast hcard_size) (hRawSizeBound φ)
  have hEdgeTargetBound : (edgeTarget : ℝ) ≤ sizeBudget := by
    simpa [edgeTarget] using
      uniformProofSize_cast_le_of_forall
        (fun φ : PCP.SizedThreeSAT n => (Graw φ).numEdges)
        hsizeBudget_nonneg hRawNumEdgesBound
  have hEdgeCountBound : (edgeCount : ℝ) ≤ max 1 sizeBudget := by
    change ((max 1 edgeTarget : ℕ) : ℝ) ≤ max 1 sizeBudget
    rw [Nat.cast_max]
    exact max_le
      (show ((1 : ℕ) : ℝ) ≤ max 1 sizeBudget by
        norm_num)
      (le_trans hEdgeTargetBound (le_max_right (1 : ℝ) sizeBudget))
  have hProofLenBound :
      (PCP.QueryPCPVerifier.uniformProofSize (familyProofLen Vtx) : ℝ) ≤
        max 1 sizeBudget := by
    exact le_trans
      (uniformProofSize_cast_le_of_forall (familyProofLen Vtx)
        hsizeBudget_nonneg hRawProofLenBound)
      (le_max_right _ _)
  let G : ∀ φ, ConstraintGraph (Vtx φ) (Fin 8) :=
    fun φ => padEdgesTo (Graw φ) edgeCount (hEdgesRaw φ)
  have hEdgeCount : ∀ φ, (G φ).edgeList.length = edgeCount := by
    intro φ
    simp [G, edgeList_length, padEdgesTo_numEdges]
  refine ⟨Vtx, instF, instD, G, edgeCount, hEdgeCount, ?_⟩
  have hspecRaw :
      ∀ φ,
        (Graw φ).Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ := by
    intro φ
    have hφ := Classical.choose_spec (hgraph n φ)
    simpa [Graw, st] using hφ.1
  have hspec :
      ∀ φ,
        (G φ).Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ := by
    intro φ
    exact (padEdgesTo_satisfiable_iff (Graw φ) edgeCount (hEdgesRaw φ)
      (hRawLeEdgeCount φ)).trans (hspecRaw φ)
  have hEdges : ∀ φ, 0 < (G φ).numEdges := by
    intro φ
    simpa [G, padEdgesTo_numEdges] using hedgeCount_pos
  have hSound :
      ∀ φ, ¬ PCP.sizedThreeSATSatisfiable φ → 1 - (G φ).UNSAT ≤ 1 - gamma := by
    intro φ hunsat
    have hφ := Classical.choose_spec (hgraph n φ)
    have hgapRaw := hφ.2.1 hunsat
    have hpad :
        (Graw φ).UNSAT / 2 ≤ (G φ).UNSAT := by
      simpa [G] using
        UNSAT_le_two_mul_padEdgesTo_UNSAT (Graw φ) edgeCount (hEdgesRaw φ)
          (hRawLeEdgeCount φ)
    change 1 - (G φ).UNSAT ≤ 1 - gamma
    dsimp [gamma]
    dsimp [PositiveGraphState.gap, Graw, st] at hgapRaw
    have hgapRawGraph : gammaRaw ≤ (Graw φ).UNSAT := by
      change gammaRaw ≤ (st φ).graph.UNSAT
      exact hgapRaw
    linarith
  refine ⟨hedgeCount_pos, hEdgeCountBound, hProofLenBound, ?_, ?_, ?_⟩
  · intro φ
    exact familyVerifierCommonEdgeCount_hasValidProof_iff Vtx G edgeCount hEdgeCount
      (fun φ => PCP.sizedThreeSATSatisfiable φ) hspec φ
  · exact familyVerifierCommonEdgeCount_completenessOne Vtx G edgeCount hEdgeCount
  · exact familyVerifierCommonEdgeCount_soundness Vtx G edgeCount hEdgeCount
      (fun φ => PCP.sizedThreeSATSatisfiable φ) hspec hEdges hSound

end

end RoutedPrep1
end ConstraintGraph
end
end PCP.Dinur
