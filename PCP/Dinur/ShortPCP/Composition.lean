import PCP.Dinur.ShortPCP.CompositionTrace
import PCP.Dinur.MainStep.RoutedHadamardIteration

/-!
# Constructive short-PCP composition (alphabet reduction)

The "Composition" paragraph of the proof of Dinur's Lemma 8.3 reads: *"We next apply
composition to reduce the alphabet size from `log |Σ| = poly log n` to `O(1)`.
This is exactly as done in Lemma 1.8 except that we are somewhat more restricted
in our choice of the assignment tester algorithm `P` ..., in that the output
size of `P` must be polynomial in the input size. ... Existence of such an
algorithm `P` is an implicit consequence of the proof of the PCP Theorem of
`[3, 2]`, and was explicitly described in `[7, 11]`."*

In Dinur's bibliography, `[3]` = Arora–Safra ("Probabilistic checking of proofs: a new
characterization of NP"), `[2]` = Arora–Lund–Motwani–Sudan–Szegedy; `[7]` =
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, "Robust PCPs of proximity, shorter PCPs, and
applications to coding"; `[11]` = Dinur–Reingold, "Assignment testers: towards a
combinatorial proof of the PCP theorem".

This file does not use those assignment testers: it constructs the graph needed by
Lemma 8.3 directly (`shortPCPComposition_main`). It first uses
`PCP.Dinur.ShortPCP.CompositionTrace` to turn each local predicate of the CSP into a
linear-size `Fin 8` circuit-trace graph, losing a factor `5 * localScale` of UNSAT. It then
applies `3 (⌊log₂ localScale⌋ + 1)` times the one-round step
`exists_positiveGraphState_routedHadamard_next_uniform` of
`PCP.Dinur.MainStep.RoutedHadamardIteration` (one round of Dinur's main step:
preprocessing, powering, and alphabet reduction by long-code composition over a Hadamard
source), which returns a `Fin 8` graph.
Each round doubles the gap up to a constant ceiling, which restores a constant fraction of
the source gap, while the constant per-round size factor accumulates to one fixed power of
`localScale`. As elsewhere in this formalization, polynomial-time machine execution is not
modeled.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace RoutedPrep1

open ShortPCPSeed ShortPCPTrace

noncomputable section

/-! ## Quantitative iteration lemmas -/

/-- Iterating the one-round routed-Hadamard step
(`exists_positiveGraphState_routedHadamard_next_uniform`): there are constants `0 < γ ≤ 1`
and `B ≥ 1` such that for every positive `Fin 8` graph state `st0` and every `k` there is a
state `stK` with `min (2^k · gap st0) γ ≤ gap stK`, `gap stK = 0` whenever `gap st0 = 0`,
and `rsize stK ≤ B^k · rsize st0`. -/
theorem exists_fin8_routed_iteration :
    ∃ gamma B : ℝ, 0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧
      ∀ (st0 : PositiveGraphState (Fin 8)) (k : ℕ),
        ∃ stK : PositiveGraphState (Fin 8),
          min ((2 : ℝ) ^ k * st0.gap) gamma ≤ stK.gap ∧
          (st0.gap = 0 → stK.gap = 0) ∧
          stK.rsize ≤ B ^ k * st0.rsize := by
  classical
  obtain ⟨E⟩ := exists_edgeExpanderSupply (Fin 8)
  obtain ⟨beta, _hbeta, T, hgamma, hgammaOne, hB, hnext⟩ :=
    exists_positiveGraphState_routedHadamard_next_uniform E
  let gamma := routedPrep1OccurrenceHadamardAlphaFloor E beta T
  let B := routedPrep1OccurrenceHadamardSizeBound E beta T
  refine ⟨gamma, B, hgamma, hgammaOne, hB, ?_⟩
  intro st0 k
  let next : PositiveGraphState (Fin 8) → PositiveGraphState (Fin 8) :=
    fun st => Classical.choose (hnext st)
  let states : ℕ → PositiveGraphState (Fin 8) :=
    fun i => PositiveGraphState.iterate next i st0
  let sizes : ℕ → ℝ := fun i => (states i).rsize
  let gaps : ℕ → ℝ := fun i => (states i).gap
  have hsizeStep : ∀ i, sizes (i + 1) ≤ B * sizes i := by
    intro i
    have hi := Classical.choose_spec (hnext (states i))
    simpa [sizes, states, next, PositiveGraphState.iterate] using hi.2.2
  have hgapStep : ∀ i, min (2 * gaps i) gamma ≤ gaps (i + 1) := by
    intro i
    have hi := Classical.choose_spec (hnext (states i))
    simpa [gaps, states, next, PositiveGraphState.iterate] using hi.1
  have hzero : ∀ i, st0.gap = 0 → (states i).gap = 0 := by
    intro i
    induction i with
    | zero => simp [states]
    | succ i ih =>
        intro h0
        have hi := Classical.choose_spec (hnext (states i))
        have hprev : (states i).gap = 0 := ih h0
        have hnextZero : (next (states i)).gap = 0 := hi.2.1 hprev
        simpa [states, next, PositiveGraphState.iterate] using hnextZero
  have hsize := VariableIteration.iterated_size_le_of_rounds_le
    (s := sizes) (C := fun _ => B) (B := B) hsizeStep
    (fun _ => le_trans zero_le_one hB) (fun _ => le_rfl) hB
    (by simp [sizes, states, PositiveGraphState.rsize])
    (k := k) (m := k) (hkm := le_rfl)
  have hgap := VariableIteration.iterated_gap_ge_two_pow
    (g := gaps) (a := fun _ => 2) (γ := gamma) hgapStep
    (fun _ => le_rfl) hgamma.le
    (by
      change 0 ≤ st0.graph.UNSAT
      exact st0.graph.UNSAT_nonneg) k
  refine ⟨states k, ?_, hzero k, ?_⟩
  · simpa [gaps, states] using hgap
  · simpa [sizes, states] using hsize

/-- Three times the binary logarithmic scale supplies enough doublings to
overcome the trace graph's factor `5 * localScale` loss. -/
theorem five_mul_lt_two_pow_traceRounds (localScale : ℕ) (hscale : 2 ≤ localScale) :
    5 * localScale < 2 ^ (3 * (Nat.log 2 localScale + 1)) := by
  have hlog : 1 ≤ Nat.log 2 localScale := by
    have hmono : Nat.log 2 2 ≤ Nat.log 2 localScale := Nat.log_mono_right hscale
    norm_num at hmono ⊢
    exact hmono
  have hlocal : localScale < 2 ^ (Nat.log 2 localScale + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) localScale
  calc
    5 * localScale < 8 * localScale :=
      (Nat.mul_lt_mul_right (by omega : 0 < localScale)).2 (by norm_num)
    _ < 8 * 2 ^ (Nat.log 2 localScale + 1) :=
      (Nat.mul_lt_mul_left (by norm_num : 0 < 8)).2 hlocal
    _ = 2 ^ 3 * 2 ^ (Nat.log 2 localScale + 1) := by norm_num
    _ = 2 ^ (Nat.log 2 localScale + 4) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ (3 * (Nat.log 2 localScale + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)

/-- If a fixed real blowup `B` is bounded by `2^d`, its product over the trace
round count is bounded by `localScale^(6d)`. -/
theorem routed_blowup_pow_le_scale_pow {B : ℝ} (d localScale : ℕ)
    (hBnonneg : 0 ≤ B) (hBpow : B ≤ (2 : ℝ) ^ d) (hscale : 2 ≤ localScale) :
    B ^ (3 * (Nat.log 2 localScale + 1)) ≤
      (localScale : ℝ) ^ (6 * d) := by
  have hnat : 2 ^ (d * (3 * (Nat.log 2 localScale + 1))) ≤
      localScale ^ (6 * d) := by
    have hpowLog : 2 ^ Nat.log 2 localScale ≤ localScale :=
      Nat.pow_log_le_self 2 (by omega)
    have hbase : 2 ^ (Nat.log 2 localScale + 1) ≤ localScale ^ 2 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul hpowLog hscale
    have hround : 2 ^ (3 * (Nat.log 2 localScale + 1)) ≤ localScale ^ 6 := by
      calc
        2 ^ (3 * (Nat.log 2 localScale + 1))
            = (2 ^ (Nat.log 2 localScale + 1)) ^ 3 := by
              rw [← pow_mul]
              congr 1
              omega
        _ ≤ (localScale ^ 2) ^ 3 := Nat.pow_le_pow_left hbase 3
        _ = localScale ^ 6 := by ring
    calc
      2 ^ (d * (3 * (Nat.log 2 localScale + 1)))
          = (2 ^ (3 * (Nat.log 2 localScale + 1))) ^ d := by
            rw [Nat.mul_comm d, pow_mul]
      _ ≤ (localScale ^ 6) ^ d := Nat.pow_le_pow_left hround d
      _ = localScale ^ (6 * d) := by rw [pow_mul]
  calc
    B ^ (3 * (Nat.log 2 localScale + 1))
        ≤ ((2 : ℝ) ^ d) ^ (3 * (Nat.log 2 localScale + 1)) :=
      pow_le_pow_left₀ hBnonneg hBpow _
    _ = (2 : ℝ) ^ (d * (3 * (Nat.log 2 localScale + 1))) :=
      (pow_mul (2 : ℝ) d (3 * (Nat.log 2 localScale + 1))).symm
    _ ≤ (localScale : ℝ) ^ (6 * d) := by exact_mod_cast hnat

/-- For scale at least two, the initial factor `8 * localScale` is absorbed by
the fourth power of the scale. -/
theorem eight_mul_scale_le_pow_four (localScale : ℕ) (hscale : 2 ≤ localScale) :
    (8 : ℝ) * localScale ≤ (localScale : ℝ) ^ 4 := by
  have hnat : 8 * localScale ≤ localScale ^ 4 := by
    calc
      8 * localScale = 2 ^ 3 * localScale := by norm_num
      _ ≤ localScale ^ 3 * localScale :=
        Nat.mul_le_mul_right localScale (Nat.pow_le_pow_left hscale 3)
      _ = localScale ^ 4 := by ring
  exact_mod_cast hnat

/-- **The composition (alphabet-reduction) step of Dinur's Lemma 8.3.** There are constants
`0 < ε ≤ 1` and `b > 0` such that for every Boolean CSP `Ψ` of arity `0 < q ≤ localScale`
with at least one constraint, whose local predicate circuits have at most `localScale`
variables (`2 ≤ localScale`), there is a `Fin 8`-alphabet graph state that is satisfiable iff
the two-variable graph of `Ψ` is, whose gap is at least `ε · UNSAT` of that graph, and whose
size is at most `localScale ^ b` times its size. -/
theorem shortPCPComposition_main :
    ∃ (ε : ℝ) (b : ℕ), 0 < ε ∧ ε ≤ 1 ∧ 0 < b ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (q : ℕ) (_hq : 0 < q)
        (Ψ : ShortPCPSeed.BoolCSP X q) (_hΨ : 0 < Ψ.constraints.length)
        (localScale : ℕ) (_hscale : 2 ≤ localScale) (_hqScale : q ≤ localScale)
        (_hpredicateScale : ∀ c ∈ Ψ.constraints, c.predicate.numVars ≤ localScale),
        ∃ st : PositiveGraphState (Fin 8),
          (st.graph.Satisfiable ↔ (ShortPCPSeed.twoVariableGraph Ψ).Satisfiable) ∧
          ε * (ShortPCPSeed.twoVariableGraph Ψ).UNSAT ≤ st.gap ∧
          st.rsize ≤
            ((ShortPCPSeed.twoVariableGraph Ψ).size : ℝ) * (localScale : ℝ) ^ b := by
  classical
  obtain ⟨gamma, B, hgamma, hgammaOne, hB, hiterate⟩ := exists_fin8_routed_iteration
  obtain ⟨d, hd⟩ := exists_nat_gt B
  have hdPow : (d : ℝ) < (2 : ℝ) ^ d := by
    exact_mod_cast d.lt_two_pow_self
  have hBpow : B ≤ (2 : ℝ) ^ d := (le_of_lt hd).trans hdPow.le
  refine ⟨gamma, 6 * d + 4, hgamma, hgammaOne, by omega, ?_⟩
  intro X _instFintype _instDecidable q hq Psi hPsi localScale hscale hqScale
    hpredicateScale
  let st0 : PositiveGraphState (Fin 8) :=
    { V := ShortPCPTrace.Vertex Psi
      fintype := inferInstance
      decidableEq := inferInstance
      graph := ShortPCPTrace.graph Psi
      numEdges_pos := ShortPCPTrace.graph_numEdges_pos Psi hPsi hq }
  let k := 3 * (Nat.log 2 localScale + 1)
  obtain ⟨stK, hgapIter, hzeroIter, hsizeIter⟩ := hiterate st0 k
  have htraceGap :
      (1 : ℝ) / (5 * localScale) * (twoVariableGraph Psi).UNSAT ≤ st0.gap := by
    simpa [st0, PositiveGraphState.gap] using
      ShortPCPTrace.graph_UNSAT_ge Psi hPsi hq localScale (by omega) hqScale hpredicateScale
  have hroundsNat : 5 * localScale < 2 ^ k := by
    simpa [k] using five_mul_lt_two_pow_traceRounds localScale hscale
  have hrounds : (5 * localScale : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hroundsNat.le
  have hden : (0 : ℝ) < 5 * localScale := by positivity
  have hsourceNonneg : 0 ≤ (twoVariableGraph Psi).UNSAT :=
    (twoVariableGraph Psi).UNSAT_nonneg
  have hscaled : (twoVariableGraph Psi).UNSAT ≤ (2 : ℝ) ^ k * st0.gap := by
    calc
      (twoVariableGraph Psi).UNSAT
          = 1 * (twoVariableGraph Psi).UNSAT := by ring
      _ ≤ ((2 : ℝ) ^ k / (5 * localScale)) *
          (twoVariableGraph Psi).UNSAT := by
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hden).mpr (by simpa using hrounds)) hsourceNonneg
      _ = (2 : ℝ) ^ k *
          ((1 : ℝ) / (5 * localScale) * (twoVariableGraph Psi).UNSAT) := by ring
      _ ≤ (2 : ℝ) ^ k * st0.gap :=
        mul_le_mul_of_nonneg_left htraceGap (by positivity)
  have hsourceEdges : 0 < (twoVariableGraph Psi).numEdges :=
    twoVariableGraph_numEdges_pos Psi hPsi hq
  let sourceAssignment : Assignment (TwoVariableVertex Psi) (TwoVariableSymbol q) :=
    fun _ => Sum.inl false
  have hsourceCount : (twoVariableGraph Psi).unsatCount sourceAssignment ≤
      (twoVariableGraph Psi).numEdges := by
    unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges ConstraintGraph.numEdges
    exact Multiset.card_le_card
      (Multiset.filter_le (p := fun e => ¬ SatisfiesEdge sourceAssignment e) _)
  have hsourceOne : (twoVariableGraph Psi).UNSAT ≤ 1 := by
    calc
      (twoVariableGraph Psi).UNSAT ≤
          (twoVariableGraph Psi).unsatFracOn sourceAssignment :=
        (twoVariableGraph Psi).UNSAT_le sourceAssignment
      _ ≤ 1 := by
        unfold ConstraintGraph.unsatFracOn
        rw [div_le_one (by exact_mod_cast hsourceEdges)]
        exact_mod_cast hsourceCount
  have hgapMin : min ((twoVariableGraph Psi).UNSAT) gamma ≤ stK.gap :=
    (min_le_min hscaled le_rfl).trans hgapIter
  have hgapFinal : gamma * (twoVariableGraph Psi).UNSAT ≤ stK.gap := by
    apply le_trans _ hgapMin
    apply le_min
    · exact mul_le_of_le_one_left hsourceNonneg hgammaOne
    · exact mul_le_of_le_one_right hgamma.le hsourceOne
  have hsat : stK.graph.Satisfiable ↔ (twoVariableGraph Psi).Satisfiable := by
    constructor
    · intro hstK
      have hkzero : stK.gap = 0 := by
        exact (UNSAT_eq_zero_iff_satisfiable stK.graph).mpr hstK
      by_contra hsource
      have hsourceNe : (twoVariableGraph Psi).UNSAT ≠ 0 :=
        fun h0 => hsource ((UNSAT_eq_zero_iff_satisfiable (twoVariableGraph Psi)).mp h0)
      have hsourcePos : 0 < (twoVariableGraph Psi).UNSAT :=
        lt_of_le_of_ne hsourceNonneg (Ne.symm hsourceNe)
      have : 0 < gamma * (twoVariableGraph Psi).UNSAT := mul_pos hgamma hsourcePos
      linarith
    · intro hsource
      have htraceSat : (ShortPCPTrace.graph Psi).Satisfiable :=
        (ShortPCPTrace.graph_satisfiable_iff Psi hq).mpr hsource
      have htraceZero : st0.gap = 0 := by
        simpa [st0, PositiveGraphState.gap] using
          (UNSAT_eq_zero_iff_satisfiable (ShortPCPTrace.graph Psi)).mpr htraceSat
      exact (UNSAT_eq_zero_iff_satisfiable stK.graph).mp (hzeroIter htraceZero)
  have htraceSizeNat := ShortPCPTrace.graph_size_le_eight_mul
    Psi localScale (by omega) hqScale hpredicateScale
  have htraceSize : st0.rsize ≤
      (8 : ℝ) * localScale * ((twoVariableGraph Psi).size : ℝ) := by
    dsimp [st0, PositiveGraphState.rsize]
    exact_mod_cast htraceSizeNat
  have hblowup : B ^ k ≤ (localScale : ℝ) ^ (6 * d) := by
    simpa [k] using routed_blowup_pow_le_scale_pow d localScale
      (le_trans zero_le_one hB) hBpow hscale
  have hinitial := eight_mul_scale_le_pow_four localScale hscale
  have hst0Nonneg : 0 ≤ st0.rsize := by
    simp [PositiveGraphState.rsize]
  refine ⟨stK, hsat, hgapFinal, ?_⟩
  calc
    stK.rsize ≤ B ^ k * st0.rsize := hsizeIter
    _ ≤ (localScale : ℝ) ^ (6 * d) * st0.rsize :=
      mul_le_mul_of_nonneg_right hblowup hst0Nonneg
    _ ≤ (localScale : ℝ) ^ (6 * d) *
        ((8 : ℝ) * localScale * ((twoVariableGraph Psi).size : ℝ)) :=
      mul_le_mul_of_nonneg_left htraceSize (by positivity)
    _ ≤ (localScale : ℝ) ^ (6 * d) *
        ((localScale : ℝ) ^ 4 * ((twoVariableGraph Psi).size : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hinitial (by positivity)) (by positivity)
    _ = ((twoVariableGraph Psi).size : ℝ) *
        (localScale : ℝ) ^ (6 * d + 4) := by rw [pow_add]; ring

end
end RoutedPrep1
end ConstraintGraph
end
end PCP.Dinur
