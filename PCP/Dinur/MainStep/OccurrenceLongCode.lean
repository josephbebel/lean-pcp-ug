import PCP.Dinur.MainStep.Occurrence
import PCP.Dinur.MainStep.LongCode
import PCP.Dinur.Powering.SecondMomentDefs
import PCP.Dinur.MainStep.LongCodeLocal
import PCP.Dinur.MainStep.HadamardLongCodeLocal

/-!
# One round of Dinur's main step: occurrence powering then long-code composition

`PCP.Dinur.MainStep.Occurrence` proves one-round soundness, completeness and size bounds for
the `t`-step occurrence (multiset) powering of `G + X`, where `X` is a null expander. This file
composes that powered graph with an occurrence-local long-code assignment tester (Dinur §7),
which brings the alphabet back to `Fin 8`. Two testers are treated:

* the one-hot-source tester `LongCode.occLongCodeCompose` (`occurrenceLongCodeStep`), whose
  rejection factor `betaS` depends on the powered alphabet, and
* the Hadamard-source tester `LongCode.occHadLongCodeCompose`
  (`occurrenceHadamardLongCodeStep`), whose rejection factor
  `occurrenceHadamardLongCodeBeta` is an absolute constant.

For each, with `β_LC` the tester's rejection factor, the file proves the soundness bound
`β_LC · β √t · min(r · UNSAT(G), 1/t) ≤ UNSAT` for `t` beyond a threshold, where
`r = dG/(dG + dX)` is the degree ratio (equal to the edge dilution of `G` in `G + X`); its
conversion to the doubling form `min(2 · UNSAT(G), α) ≤ UNSAT`; completeness; and size bounds
with an alphabet-only factor. It also shows that for the Hadamard-source step a powering
length `t` meeting the doubling condition can be chosen below an explicit ceiling, that the
global (non-local) long-code composition has a size factor at least quadratic in the vertex
count, and instantiates the one-hot-source step with the Reingold–Vadhan–Wigderson (RVW) null
expander from `exists_nullExpanderWithLoops`.

All statements concern a single round at a given `t`; recurrences of the resulting shape are
iterated abstractly in `PCP.Dinur.MainStep.VariableIteration`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- If `G` is `dG`-regular and `X` is `dX`-regular counting self-loops, then `G + X` is
`(dG + dX)`-regular. -/
theorem occurrenceSumRegular {G X : ConstraintGraph V S} {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) :
    (G + X).IsRegular (dG + dX) :=
  isRegular_of_isRegularWithLoops ((isRegularWithLoops_of_isRegular hregG).add hregX)

/-- The `t`-step occurrence (multiset) powering `MultisetPowering.power` of `G + X`, a graph
over the ball alphabet `MultisetPowering.BallAlphabet (dG + dX) t`. -/
noncomputable def occurrencePower (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ConstraintGraph V (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) :=
  MultisetPowering.power (G + X) (occurrenceSumRegular hregG hregX) t

/-- One round of the main step: the occurrence-powered graph `occurrencePower G X hregG hregX t`
composed with the occurrence-local long-code tester `LongCode.occLongCodeCompose`, a graph over
the alphabet `Fin 8`. -/
noncomputable def occurrenceLongCodeStep [Nonempty V] [Nonempty S]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ConstraintGraph
      (LongCode.OccGVar (occurrencePower G X hregG hregX t)) (Fin 8) :=
  LongCode.occLongCodeCompose (occurrencePower G X hregG hregX t)

/-- One round of the main step with the Hadamard-source tester: the occurrence-powered graph
composed with `LongCode.occHadLongCodeCompose`, whose rejection factor is a constant independent
of the alphabet. -/
noncomputable def occurrenceHadamardLongCodeStep [Nonempty V] [Nonempty S]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ConstraintGraph
      (LongCode.OccHadGVar (occurrencePower G X hregG hregX t)) (Fin 8) :=
  LongCode.occHadLongCodeCompose (occurrencePower G X hregG hregX t)

/-- The occurrence-powered graph has a positive number of edges when `0 < dG + dX`. -/
theorem occurrencePower_numEdges_pos [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ)
    (hdpos : 0 < dG + dX) :
    0 < (occurrencePower G X hregG hregX t).numEdges := by
  rw [occurrencePower, MultisetPowering.numEdges_power]
  exact Nat.mul_pos Fintype.card_pos (pow_pos hdpos t)

/-- The one-round graph `occurrenceLongCodeStep` has a positive number of edges when
`0 < dG + dX`, so the next round can be applied to it. -/
theorem occurrenceLongCodeStep_numEdges_pos [Nonempty V] [Nonempty S]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ)
    (hdpos : 0 < dG + dX) :
    0 < (occurrenceLongCodeStep G X hregG hregX t).numEdges := by
  rw [occurrenceLongCodeStep, LongCode.occLongCodeCompose_numEdges]
  exact Nat.mul_pos
    (occurrencePower_numEdges_pos G X hregG hregX t hdpos)
    (LongCode.gadgetEdgesCount_pos
      (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t))

/-- The one-round graph `occurrenceHadamardLongCodeStep` has a positive number of edges when
`0 < dG + dX`. -/
theorem occurrenceHadamardLongCodeStep_numEdges_pos [Nonempty V] [Nonempty S]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ)
    (hdpos : 0 < dG + dX) :
    0 < (occurrenceHadamardLongCodeStep G X hregG hregX t).numEdges := by
  rw [occurrenceHadamardLongCodeStep]
  exact LongCode.occHadLongCodeCompose_numEdges_pos
    (G := occurrencePower G X hregG hregX t)
    (occurrencePower_numEdges_pos G X hregG hregX t hdpos)

/-- The occurrence-local long-code composition size factor for a fixed
alphabet.  Unlike the global `LongCode.concreteLongCodeComposeFactor`, this
depends only on the alphabet, not on the square of the source vertex set. -/
noncomputable def occurrenceLocalLongCodeComposeFactor (S : Type*) [Fintype S]
    [DecidableEq S] : ℝ :=
  ((LongCode.occGVarVertexFactor S + LongCode.gadgetEdgesCount (S := S)) : ℕ)

omit [Fintype V] [DecidableEq V] in
/-- The occurrence-local long-code composition size factor is nonnegative. -/
theorem occurrenceLocalLongCodeComposeFactor_nonneg :
    0 ≤ occurrenceLocalLongCodeComposeFactor S := by
  unfold occurrenceLocalLongCodeComposeFactor
  positivity

/-- The constant rejection factor of the Hadamard-source long-code tester,
`LongCode.hadBalancedBeta` applied to the Appendix-B strong-soundness constant. Unlike `betaS`,
it does not depend on the alphabet, so it does not shrink as the powered alphabet grows. -/
noncomputable def occurrenceHadamardLongCodeBeta : ℝ :=
  LongCode.hadBalancedBeta
    (LongCode.appendixBStrongSoundnessConstant LongCode.fkn_FirstTwoLevels)

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The Hadamard-source rejection factor `occurrenceHadamardLongCodeBeta` is positive. -/
theorem occurrenceHadamardLongCodeBeta_pos : 0 < occurrenceHadamardLongCodeBeta := by
  unfold occurrenceHadamardLongCodeBeta
  exact LongCode.hadBalancedBeta_pos
    (LongCode.appendixBStrongSoundnessConstant_pos LongCode.fkn_FirstTwoLevels)

/-- The `beta` field of `LongCode.hadamardSourceLongCodeListDecoderTester` is the constant
`occurrenceHadamardLongCodeBeta`. -/
theorem hadamardSourceLongCodeListDecoderTester_beta_eq [Nonempty S] :
    (LongCode.hadamardSourceLongCodeListDecoderTester
      (V := V) (S := S) LongCode.fkn_FirstTwoLevels).beta =
      occurrenceHadamardLongCodeBeta := by
  rfl

/-- The occurrence-local Hadamard-source composition size factor for a fixed
alphabet. -/
noncomputable def occurrenceHadamardLocalLongCodeComposeFactor (S : Type*) [Fintype S]
    [DecidableEq S] : ℝ :=
  ((LongCode.occHadGVarVertexFactor S + LongCode.hadBalancedGadgetEdgesCount S) : ℕ)

omit [Fintype V] [DecidableEq V] in
/-- The occurrence-local Hadamard-source composition size factor is
nonnegative. -/
theorem occurrenceHadamardLocalLongCodeComposeFactor_nonneg :
    0 ≤ occurrenceHadamardLocalLongCodeComposeFactor S := by
  unfold occurrenceHadamardLocalLongCodeComposeFactor
  positivity

/-! ## Regular graph edge ratios -/

omit [Fintype S] [DecidableEq S] in
/-- For regular summands, the edge-count dilution ratio is exactly the degree
ratio.  This is the handshake identity applied to `G` and to `G + X`. -/
theorem regular_edgeRatio_eq_degreeRatio [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hdpos : 0 < dG + dX) :
    (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) =
      (dG : ℝ) / (dG + dX : ℝ) := by
  have hNposNat : 0 < Fintype.card V := Fintype.card_pos
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hNposNat
  have hDpos : (0 : ℝ) < (dG : ℝ) + (dX : ℝ) := by exact_mod_cast hdpos
  have hG := MultisetPowering.handshake_regular G hregG
  have hsum := MultisetPowering.handshake_regular (G + X)
    (isRegular_of_isRegularWithLoops ((isRegularWithLoops_of_isRegular hregG).add hregX))
  have hGreal : (dG : ℝ) * (Fintype.card V : ℝ) = 2 * (G.numEdges : ℝ) := by
    exact_mod_cast hG
  have hsumrealNat :
      ((dG + dX : ℕ) : ℝ) * (Fintype.card V : ℝ) =
        2 * ((G + X).numEdges : ℝ) := by
    exact_mod_cast hsum
  have hsumreal :
      ((dG : ℝ) + (dX : ℝ)) * (Fintype.card V : ℝ) =
        2 * ((G + X).numEdges : ℝ) := by
    simpa [Nat.cast_add] using hsumrealNat
  have hEdgesSumPos : (0 : ℝ) < ((G + X).numEdges : ℝ) := by
    nlinarith
  rw [div_eq_div_iff hEdgesSumPos.ne' hDpos.ne']
  nlinarith

omit [Fintype S] [DecidableEq S] in
/-- Lower-bound form of `regular_edgeRatio_eq_degreeRatio`, convenient for
monotonicity through `min`. -/
theorem degreeRatio_le_regular_edgeRatio [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hdpos : 0 < dG + dX) :
    (dG : ℝ) / (dG + dX : ℝ) ≤
      (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) := by
  rw [regular_edgeRatio_eq_degreeRatio G X hregG hregX hdpos]

omit [Fintype S] [DecidableEq S] in
/-- For regular summands, the summed graph size is the source size multiplied by
the corresponding degree-size ratio. -/
theorem regular_add_size_eq_degreeFactor [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) :
    ((G + X).size : ℝ) =
      (((dG : ℝ) + (dX : ℝ) + 2) / ((dG : ℝ) + 2)) * (G.size : ℝ) := by
  have hG := MultisetPowering.handshake_regular G hregG
  have hX := MultisetPowering.handshake_regular X (isRegular_of_isRegularWithLoops hregX)
  have hGreal : (dG : ℝ) * (Fintype.card V : ℝ) = 2 * (G.numEdges : ℝ) := by
    exact_mod_cast hG
  have hXreal : (dX : ℝ) * (Fintype.card V : ℝ) = 2 * (X.numEdges : ℝ) := by
    exact_mod_cast hX
  have hsizeG :
      (G.size : ℝ) = (Fintype.card V : ℝ) + (G.numEdges : ℝ) := by
    unfold ConstraintGraph.size ConstraintGraph.numEdges
    push_cast
    ring
  have hsizeSum :
      ((G + X).size : ℝ) =
        (Fintype.card V : ℝ) + (G.numEdges : ℝ) + (X.numEdges : ℝ) := by
    unfold ConstraintGraph.size
    change ((Fintype.card V + (G + X).numEdges : ℕ) : ℝ) =
      (Fintype.card V : ℝ) + (G.numEdges : ℝ) + (X.numEdges : ℝ)
    rw [ConstraintGraph.numEdges_add]
    push_cast
    ring
  have hden : ((dG : ℝ) + 2) ≠ 0 := by positivity
  rw [hsizeSum, hsizeG]
  field_simp [hden]
  nlinarith

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The regular degree-size ratio is bounded by `dX + 1`, uniformly in the
current graph degree `dG`. -/
theorem degree_sizeFactor_le_succ (dG dX : ℕ) :
    (((dG : ℝ) + (dX : ℝ) + 2) / ((dG : ℝ) + 2)) ≤ (dX : ℝ) + 1 := by
  have hden : (0 : ℝ) < (dG : ℝ) + 2 := by positivity
  have hdG0 : (0 : ℝ) ≤ dG := by positivity
  have hdX0 : (0 : ℝ) ≤ dX := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

omit [Fintype S] [DecidableEq S] in
/-- Uniform size bound for adding a `dX`-regular null-expander: the summed graph
is at most `(dX + 1)` times the source size. -/
theorem regular_add_size_le_succ_degree [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) :
    ((G + X).size : ℝ) ≤ ((dX : ℝ) + 1) * (G.size : ℝ) := by
  rw [regular_add_size_eq_degreeFactor G X hregG hregX]
  exact mul_le_mul_of_nonneg_right (degree_sizeFactor_le_succ dG dX) (by positivity)

/-! ## One-round composed faces -/

/-- Soundness of the Hadamard-source round: if the occurrence-powered graph satisfies
`β √t · min(r · UNSAT(G), 1/t) ≤ UNSAT`, with `r = |E(G)|/|E(G + X)|`, then the composed graph
satisfies the same bound multiplied by `occurrenceHadamardLongCodeBeta`. -/
theorem occurrenceHadamardLongCodeStep_soundness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ)
    {β : ℝ}
    (hpow :
      β * Real.sqrt t *
          min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)
        ≤ (occurrencePower G X hregG hregX t).UNSAT) :
    occurrenceHadamardLongCodeBeta *
        (β * Real.sqrt t *
          min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t))
      ≤ (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  have hcomp :
      occurrenceHadamardLongCodeBeta *
          (occurrencePower G X hregG hregX t).UNSAT
        ≤ (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
    have h :=
      LongCode.occHadLongCodeCompose_concrete_unsat_lb
        (fkn_FirstTwoLevels := LongCode.fkn_FirstTwoLevels)
        (G := occurrencePower G X hregG hregX t)
    rw [hadamardSourceLongCodeListDecoderTester_beta_eq] at h
    simpa [occurrenceHadamardLongCodeStep] using h
  have hmono :
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t))
        ≤ occurrenceHadamardLongCodeBeta *
          (occurrencePower G X hregG hregX t).UNSAT :=
    mul_le_mul_of_nonneg_left hpow (le_of_lt occurrenceHadamardLongCodeBeta_pos)
  exact le_trans hmono hcomp

/-- Soundness of the Hadamard-source round from a spectral-gap witness for `X`: there are
`β > 0` and `T` such that for every `t ≥ T`,
`β_H · β √t · min(r · UNSAT(G), 1/t) ≤ UNSAT(occurrenceHadamardLongCodeStep G X t)`, with
`β_H = occurrenceHadamardLongCodeBeta` and `r = |E(G)|/|E(G + X)|`. Combines
`UNSAT_power_add_expander_ge_amplified` with `occurrenceHadamardLongCodeStep_soundness`. -/
theorem occurrenceHadamardLongCodeStep_soundness_of_witness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t))
        ≤ (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    UNSAT_power_add_expander_ge_amplified G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht => ?_⟩
  exact occurrenceHadamardLongCodeStep_soundness G X hregG hregX t (hT t ht)

/-- `occurrenceHadamardLongCodeStep_soundness_of_witness` with the edge ratio replaced by the
degree ratio `dG/(dG + dX)`, which is at most it (`degreeRatio_le_regular_edgeRatio`). -/
theorem occurrenceHadamardLongCodeStep_soundness_degreeRatio_of_witness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceHadamardLongCodeStep_soundness_of_witness G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht => ?_⟩
  have hdpos : 0 < dG + dX := by omega
  have hratio :
      (dG : ℝ) / (dG + dX : ℝ) ≤
        (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) :=
    degreeRatio_le_regular_edgeRatio G X hregG hregX hdpos
  have hUNSAT : 0 ≤ G.UNSAT := UNSAT_nonneg G
  have hmin :
      min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t) ≤
        min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t) :=
    min_le_min (mul_le_mul_of_nonneg_right hratio hUNSAT) (le_refl _)
  have hscale : 0 ≤ occurrenceHadamardLongCodeBeta * (β * Real.sqrt t) :=
    mul_nonneg (le_of_lt occurrenceHadamardLongCodeBeta_pos)
      (mul_nonneg (le_of_lt hβ) (Real.sqrt_nonneg t))
  have hscaled :
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)) := by
    calc
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
          = (occurrenceHadamardLongCodeBeta * (β * Real.sqrt t)) *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t) := by ring
      _ ≤ (occurrenceHadamardLongCodeBeta * (β * Real.sqrt t)) *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t) :=
          mul_le_mul_of_nonneg_left hmin hscale
      _ = occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)) := by ring
  exact le_trans hscaled (hT t ht)

omit [Fintype V] [DecidableEq V] in
/-- Hadamard-source soundness in degree-ratio form with constants uniform in the graph: for fixed
`dG`, `dX` and `lamX < dX` there are `β > 0` and `T` such that the bound of
`occurrenceHadamardLongCodeStep_soundness_degreeRatio_of_witness` holds for every vertex type,
every `dG`-regular `G`, every `dX`-regular self-looped `X` with a spectral-gap witness at
`lamX`, and every `t ≥ T`. -/
theorem occurrenceHadamardLongCodeStep_soundness_degreeRatio_uniform_constants
    [Nonempty S] {dG dX : ℕ} {lamX : ℝ}
    (hgapX : lamX < (dX : ℝ)) (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ,
      ∀ (V' : Type*) [Fintype V'] [DecidableEq V'] [Nonempty V'],
      ∀ (G X : ConstraintGraph V' S) (hregG : G.IsRegular dG)
        (hregX : X.IsRegularWithLoops dX) (_ : X.HasSelfLoops)
        (_ : SignedSpectralGapWitness X dX lamX) (t : ℕ), T ≤ t →
          occurrenceHadamardLongCodeBeta *
              (β * Real.sqrt t *
                min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
            ≤ (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    UNSAT_power_add_expander_ge_amplified_uniform_constants (S := S) hgapX hd2
  refine ⟨β, hβ, T, ?_⟩
  intro V' _ _ _ G X hregG hregX hloopsX WX t ht
  have hpow := hT V' G X hregG hregX hloopsX WX t ht
  have hraw := occurrenceHadamardLongCodeStep_soundness G X hregG hregX t hpow
  have hdpos : 0 < dG + dX := by omega
  have hratio :
      (dG : ℝ) / (dG + dX : ℝ) ≤
        (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) :=
    degreeRatio_le_regular_edgeRatio G X hregG hregX hdpos
  have hUNSAT : 0 ≤ G.UNSAT := UNSAT_nonneg G
  have hmin :
      min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t) ≤
        min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t) :=
    min_le_min (mul_le_mul_of_nonneg_right hratio hUNSAT) (le_refl _)
  have hscale : 0 ≤ occurrenceHadamardLongCodeBeta * (β * Real.sqrt t) :=
    mul_nonneg (le_of_lt occurrenceHadamardLongCodeBeta_pos)
      (mul_nonneg (le_of_lt hβ) (Real.sqrt_nonneg t))
  have hscaled :
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)) := by
    calc
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
          = (occurrenceHadamardLongCodeBeta * (β * Real.sqrt t)) *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t) := by ring
      _ ≤ (occurrenceHadamardLongCodeBeta * (β * Real.sqrt t)) *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t) :=
          mul_le_mul_of_nonneg_left hmin hscale
      _ = occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)) := by ring
  exact le_trans hscaled hraw

/-- From the soundness bound `β_H · β √t · min(r · UNSAT(G), 1/t) ≤ UNSAT` (with
`r = dG/(dG + dX)`) and the two parameter conditions `A ≤ β_H β √t r` and
`γ ≤ β_H β √t / t`, the round satisfies `min(A · UNSAT(G), γ) ≤ UNSAT`. -/
theorem occurrenceHadamardLongCodeStep_soundness_amplifies_factor [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    {β γ A : ℝ} {t : ℕ}
    (hraw :
      occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT)
    (hchoice :
      A ≤ occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)))
    (hgamma :
      γ ≤ occurrenceHadamardLongCodeBeta *
          (β * Real.sqrt t * (1 / (t : ℝ)))) :
    min (A * G.UNSAT) γ ≤
      (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  set r : ℝ := (dG : ℝ) / (dG + dX : ℝ)
  have hUNSAT : 0 ≤ G.UNSAT := UNSAT_nonneg G
  refine le_trans ?_ hraw
  rcases le_total (r * G.UNSAT) (1 / (t : ℝ)) with hcase | hcase
  · rw [min_eq_left hcase]
    calc
      min (A * G.UNSAT) γ ≤ A * G.UNSAT := min_le_left _ _
      _ ≤ (occurrenceHadamardLongCodeBeta * β * Real.sqrt t * r) * G.UNSAT :=
          mul_le_mul_of_nonneg_right (by simpa [r] using hchoice) hUNSAT
      _ = occurrenceHadamardLongCodeBeta * (β * Real.sqrt t * (r * G.UNSAT)) := by ring
  · rw [min_eq_right hcase]
    calc
      min (A * G.UNSAT) γ ≤ γ := min_le_right _ _
      _ ≤ occurrenceHadamardLongCodeBeta * (β * Real.sqrt t * (1 / (t : ℝ))) := hgamma

/-- The gap ceiling `min 1 (β_H · β √t / t)` reached by one Hadamard-source round at powering
length `t`, with `β_H = occurrenceHadamardLongCodeBeta`. The argument `_d` is not used. -/
noncomputable def occurrenceHadamardLongCodeStepAlpha (V S : Type*) [Fintype V]
    [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (_d t : ℕ) (β : ℝ) : ℝ :=
  min 1 (occurrenceHadamardLongCodeBeta * (β * Real.sqrt t * (1 / (t : ℝ))))

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The graph-independent constant `min 1 (β_H · β / T0)`. It is positive and lies below
`occurrenceHadamardLongCodeStepAlpha` for every `0 < t ≤ T0`, so it serves as a fixed gap
ceiling once the powering length is bounded by `T0`. -/
noncomputable def occurrenceHadamardLongCodeStepAlphaFloor (β : ℝ) (T0 : ℕ) : ℝ :=
  min 1 (occurrenceHadamardLongCodeBeta * (β * (1 / (T0 : ℝ))))

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- `occurrenceHadamardLongCodeStepAlphaFloor β T0` is positive when `β > 0` and `T0 > 0`. -/
theorem occurrenceHadamardLongCodeStepAlphaFloor_pos {β : ℝ} {T0 : ℕ}
    (hβ : 0 < β) (hT0 : 0 < T0) :
    0 < occurrenceHadamardLongCodeStepAlphaFloor β T0 := by
  unfold occurrenceHadamardLongCodeStepAlphaFloor
  apply lt_min one_pos
  have hT0real : (0 : ℝ) < T0 := by exact_mod_cast hT0
  exact mul_pos occurrenceHadamardLongCodeBeta_pos
    (mul_pos hβ (one_div_pos.mpr hT0real))

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- `occurrenceHadamardLongCodeStepAlphaFloor β T0 ≤ 1`. -/
theorem occurrenceHadamardLongCodeStepAlphaFloor_le_one (β : ℝ) (T0 : ℕ) :
    occurrenceHadamardLongCodeStepAlphaFloor β T0 ≤ 1 := by
  unfold occurrenceHadamardLongCodeStepAlphaFloor
  exact min_le_left _ _

/-- For `β > 0` and `0 < t ≤ T0`, `occurrenceHadamardLongCodeStepAlphaFloor β T0` is at most the
ceiling `occurrenceHadamardLongCodeStepAlpha V S d t β`. -/
theorem occurrenceHadamardLongCodeStepAlphaFloor_le_stepAlpha [Nonempty S]
    {d t T0 : ℕ} {β : ℝ} (hβ : 0 < β) (ht : 0 < t) (htub : t ≤ T0) :
    occurrenceHadamardLongCodeStepAlphaFloor β T0 ≤
      occurrenceHadamardLongCodeStepAlpha V S d t β := by
  unfold occurrenceHadamardLongCodeStepAlphaFloor occurrenceHadamardLongCodeStepAlpha
  apply min_le_min le_rfl
  have htReal : (0 : ℝ) < t := by exact_mod_cast ht
  have htubReal : (t : ℝ) ≤ T0 := by exact_mod_cast htub
  have hinv : 1 / (T0 : ℝ) ≤ 1 / (t : ℝ) :=
    one_div_le_one_div_of_le htReal htubReal
  have hone_le_t : (1 : ℝ) ≤ t := by
    exact_mod_cast (Nat.succ_le_iff.mpr ht)
  have hone_le_sqrt : (1 : ℝ) ≤ Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt hone_le_t
  have hinv_nonneg : 0 ≤ 1 / (t : ℝ) := by positivity
  have hinv_le_tail : 1 / (t : ℝ) ≤ Real.sqrt t * (1 / (t : ℝ)) := by
    calc
      1 / (t : ℝ) = 1 * (1 / (t : ℝ)) := by ring
      _ ≤ Real.sqrt t * (1 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hone_le_sqrt hinv_nonneg
  have htail : 1 / (T0 : ℝ) ≤ Real.sqrt t * (1 / (t : ℝ)) :=
    le_trans hinv hinv_le_tail
  have hcoeff : 0 ≤ occurrenceHadamardLongCodeBeta * β :=
    mul_nonneg occurrenceHadamardLongCodeBeta_pos.le hβ.le
  calc
    occurrenceHadamardLongCodeBeta * (β * (1 / (T0 : ℝ)))
        = (occurrenceHadamardLongCodeBeta * β) * (1 / (T0 : ℝ)) := by ring
    _ ≤ (occurrenceHadamardLongCodeBeta * β) *
          (Real.sqrt t * (1 / (t : ℝ))) :=
        mul_le_mul_of_nonneg_left htail hcoeff
    _ = occurrenceHadamardLongCodeBeta * (β * Real.sqrt t * (1 / (t : ℝ))) := by ring

/-- The ceiling `occurrenceHadamardLongCodeStepAlpha V S d t β` is positive when `β > 0` and
`t > 0`. -/
theorem occurrenceHadamardLongCodeStepAlpha_pos [Nonempty S] {d t : ℕ} {β : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    0 < occurrenceHadamardLongCodeStepAlpha V S d t β := by
  unfold occurrenceHadamardLongCodeStepAlpha
  apply lt_min one_pos
  have htreal : (0 : ℝ) < t := by exact_mod_cast ht
  exact mul_pos occurrenceHadamardLongCodeBeta_pos
    (mul_pos (mul_pos hβ (Real.sqrt_pos.mpr htreal)) (one_div_pos.mpr htreal))

/-- The ceiling `occurrenceHadamardLongCodeStepAlpha V S d t β` is at most one. -/
theorem occurrenceHadamardLongCodeStepAlpha_le_one [Nonempty S] (d t : ℕ) (β : ℝ) :
    occurrenceHadamardLongCodeStepAlpha V S d t β ≤ 1 := by
  unfold occurrenceHadamardLongCodeStepAlpha
  exact min_le_left _ _

/-- The Hadamard-source ceiling is at most `β_H · β √t / t`, the second term of the minimum in
the soundness bound. -/
theorem occurrenceHadamardLongCodeStepAlpha_le_saturated [Nonempty S] (d t : ℕ) (β : ℝ) :
    occurrenceHadamardLongCodeStepAlpha V S d t β ≤
      occurrenceHadamardLongCodeBeta * (β * Real.sqrt t * (1 / (t : ℝ))) := by
  unfold occurrenceHadamardLongCodeStepAlpha
  exact min_le_right _ _

/-- One-round amplification for the Hadamard-source step: there are `β > 0` and `T` such that for
every `t ≥ T` with `A ≤ β_H β √t · dG/(dG + dX)`,
`min(A · UNSAT(G), occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β) ≤ UNSAT` of the
round. -/
theorem occurrenceHadamardLongCodeStep_amplification_of_witness_at_choice
    [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ} {A : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      A ≤ occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      min (A * G.UNSAT) (occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β) ≤
        (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceHadamardLongCodeStep_soundness_degreeRatio_of_witness
      G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  exact occurrenceHadamardLongCodeStep_soundness_amplifies_factor G X hregG hregX
    (hT t ht) hchoice
    (occurrenceHadamardLongCodeStepAlpha_le_saturated (V := V) (S := S) (dG + dX) t β)

/-- `occurrenceHadamardLongCodeStep_amplification_of_witness_at_choice` for `A > 0`, together
with `0 < α ≤ 1` for the ceiling `α = occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β`. -/
theorem occurrenceHadamardLongCodeStep_amplification_data_of_witness_at_choice
    [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ} {A : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) (hA : 0 < A) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      A ≤ occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      0 < occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β ∧
        occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β ≤ 1 ∧
        min (A * G.UNSAT) (occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β) ≤
          (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceHadamardLongCodeStep_amplification_of_witness_at_choice
      (A := A) G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  have htpos : 0 < t := by
    by_contra ht0
    have htzero : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hzero :
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) = 0 := by
      rw [htzero]
      simp
    rw [hzero] at hchoice
    exact (not_lt_of_ge hchoice hA).elim
  exact ⟨occurrenceHadamardLongCodeStepAlpha_pos (V := V) (S := S) hβ htpos,
    occurrenceHadamardLongCodeStepAlpha_le_one (V := V) (S := S) (dG + dX) t β,
    hT t ht hchoice⟩

/-- The case `A = 2` of `occurrenceHadamardLongCodeStep_amplification_of_witness_at_choice`:
there are `β > 0` and `T` such that for `t ≥ T` with `2 ≤ β_H β √t · dG/(dG + dX)`, the round
satisfies `min(2 · UNSAT(G), α) ≤ UNSAT` with `α` the Hadamard-source ceiling. -/
theorem occurrenceHadamardLongCodeStep_doubling_of_witness_at_choice [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      2 ≤ occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      min (2 * G.UNSAT) (occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β) ≤
        (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceHadamardLongCodeStep_soundness_degreeRatio_of_witness
      G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  exact occurrenceHadamardLongCodeStep_soundness_amplifies_factor G X hregG hregX
    (hT t ht) hchoice
    (occurrenceHadamardLongCodeStepAlpha_le_saturated (V := V) (S := S) (dG + dX) t β)

/-- `occurrenceHadamardLongCodeStep_doubling_of_witness_at_choice` together with `0 < α ≤ 1` for
the ceiling `α`. -/
theorem occurrenceHadamardLongCodeStep_doubling_data_of_witness_at_choice
    [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      2 ≤ occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      0 < occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β ∧
        occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β ≤ 1 ∧
        min (2 * G.UNSAT) (occurrenceHadamardLongCodeStepAlpha V S (dG + dX) t β) ≤
          (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceHadamardLongCodeStep_doubling_of_witness_at_choice
      G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  have htpos : 0 < t := by
    by_contra ht0
    have htzero : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hzero :
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) = 0 := by
      rw [htzero]
      simp
    rw [hzero] at hchoice
    norm_num at hchoice
  exact ⟨occurrenceHadamardLongCodeStepAlpha_pos (V := V) (S := S) hβ htpos,
    occurrenceHadamardLongCodeStepAlpha_le_one (V := V) (S := S) (dG + dX) t β,
    hT t ht hchoice⟩

/-- Completeness of the Hadamard-source round: if `UNSAT(G) = 0` and `X` has no unsatisfied
edges under any assignment, the round has `UNSAT = 0`. -/
theorem occurrenceHadamardLongCodeStep_completeness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hnull : ∀ σ : Assignment V S, X.unsatCount σ = 0) (t : ℕ)
    (hG : G.UNSAT = 0) :
    (occurrenceHadamardLongCodeStep G X hregG hregX t).UNSAT = 0 := by
  have hpow :
      (occurrencePower G X hregG hregX t).UNSAT = 0 :=
    UNSAT_power_add_null_eq_zero_of_UNSAT_eq_zero G X hregG hregX hnull t hG
  simpa [occurrenceHadamardLongCodeStep] using
    LongCode.occHadLongCodeCompose_completeness
      (G := occurrencePower G X hregG hregX t) hpow

/-- Size of the Hadamard-source round: at most the local composition factor on the powered
alphabet times `(1 + (dG + dX)^t) · (G + X).size`. -/
theorem occurrenceHadamardLongCodeStep_size_le [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ((occurrenceHadamardLongCodeStep G X hregG hregX t).size : ℝ) ≤
      occurrenceHadamardLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ)) := by
  have hcomp :
      ((occurrenceHadamardLongCodeStep G X hregG hregX t).size : ℝ) ≤
        occurrenceHadamardLocalLongCodeComposeFactor
            (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
          ((occurrencePower G X hregG hregX t).size : ℝ) := by
    unfold occurrenceHadamardLongCodeStep occurrenceHadamardLocalLongCodeComposeFactor
    exact_mod_cast
      LongCode.occHadLongCodeCompose_size_le_factor
        (G := occurrencePower G X hregG hregX t)
  have hpow :
      ((occurrencePower G X hregG hregX t).size : ℝ) ≤
        ((1 + (dG + dX) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ) :=
    size_power_add_expander_le_const_mul_size G X hregG hregX t
  have hfactor :
      0 ≤ occurrenceHadamardLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) :=
    occurrenceHadamardLocalLongCodeComposeFactor_nonneg
  calc ((occurrenceHadamardLongCodeStep G X hregG hregX t).size : ℝ)
      ≤ occurrenceHadamardLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
          ((occurrencePower G X hregG hregX t).size : ℝ) := hcomp
    _ ≤ occurrenceHadamardLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hfactor

/-- Size bound after occurrence powering and Hadamard-source long-code
composition, with `(G + X).size` rewritten to the regular degree-size factor. -/
theorem occurrenceHadamardLongCodeStep_size_le_degreeFactor [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ((occurrenceHadamardLongCodeStep G X hregG hregX t).size : ℝ) ≤
      occurrenceHadamardLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) *
          ((((dG : ℝ) + (dX : ℝ) + 2) / ((dG : ℝ) + 2)) * (G.size : ℝ))) := by
  have hsize := occurrenceHadamardLongCodeStep_size_le G X hregG hregX t
  rw [regular_add_size_eq_degreeFactor G X hregG hregX] at hsize
  exact hsize

/-- Size bound after occurrence powering and Hadamard-source long-code
composition with the degree-size rational bounded by `dX + 1`. -/
theorem occurrenceHadamardLongCodeStep_size_le_succDegree [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ((occurrenceHadamardLongCodeStep G X hregG hregX t).size : ℝ) ≤
      occurrenceHadamardLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) * (((dX : ℝ) + 1) * (G.size : ℝ))) := by
  have hsize := occurrenceHadamardLongCodeStep_size_le G X hregG hregX t
  have hsum : ((G + X).size : ℝ) ≤ ((dX : ℝ) + 1) * (G.size : ℝ) :=
    regular_add_size_le_succ_degree G X hregG hregX
  have hpow : 0 ≤ (((1 + (dG + dX) ^ t : ℕ) : ℝ)) := by positivity
  have hfactor :
      0 ≤ occurrenceHadamardLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) :=
    occurrenceHadamardLocalLongCodeComposeFactor_nonneg
  refine le_trans hsize ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hpow) hfactor

/-- Soundness of the one-hot-source round: a lower bound
`β √t · min(r · UNSAT(G), 1/t)` on the powered graph gives the same bound times the tester's
`beta` on `occurrenceLongCodeStep`. -/
theorem occurrenceLongCodeStep_soundness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ)
    {β : ℝ}
    (hpow :
      β * Real.sqrt t *
          min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)
        ≤ (occurrencePower G X hregG hregX t).UNSAT) :
    (LongCode.concreteLongCodeAssignmentTester
        (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
        (β * Real.sqrt t *
          min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t))
      ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  classical
  set P := LongCode.concreteLongCodeAssignmentTester
    (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)
  have hcomp : P.beta * (occurrencePower G X hregG hregX t).UNSAT
      ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
    simpa [occurrenceLongCodeStep, P] using
      LongCode.occLongCodeCompose_concrete_unsat_lb
        (G := occurrencePower G X hregG hregX t)
  have hmono :
      P.beta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t))
        ≤ P.beta * (occurrencePower G X hregG hregX t).UNSAT :=
    mul_le_mul_of_nonneg_left hpow (le_of_lt P.beta_pos)
  simpa [P] using le_trans hmono hcomp

/-- Soundness of the one-hot-source round from a spectral-gap witness for `X`: there are `β > 0`
and `T` such that for every `t ≥ T`, `beta_t · β √t · min(r · UNSAT(G), 1/t) ≤ UNSAT` of the
round, where `beta_t` is the tester's `beta` on the powered alphabet and
`r = |E(G)|/|E(G + X)|`. Uses `UNSAT_power_add_expander_ge_amplified`. -/
theorem occurrenceLongCodeStep_soundness_of_witness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t))
        ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    UNSAT_power_add_expander_ge_amplified G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht => ?_⟩
  exact occurrenceLongCodeStep_soundness G X hregG hregX t (hT t ht)

/-- `occurrenceLongCodeStep_soundness_of_witness` with the edge ratio replaced by the degree
ratio `dG/(dG + dX)`. For regular `G` and `X` the two ratios are equal
(`regular_edgeRatio_eq_degreeRatio`). -/
theorem occurrenceLongCodeStep_soundness_degreeRatio_of_witness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceLongCodeStep_soundness_of_witness G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht => ?_⟩
  set P := LongCode.concreteLongCodeAssignmentTester
    (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)
  have hdpos : 0 < dG + dX := by omega
  have hratio :
      (dG : ℝ) / (dG + dX : ℝ) ≤
        (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) :=
    degreeRatio_le_regular_edgeRatio G X hregG hregX hdpos
  have hUNSAT : 0 ≤ G.UNSAT := UNSAT_nonneg G
  have hmin :
      min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t) ≤
        min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t) :=
    min_le_min (mul_le_mul_of_nonneg_right hratio hUNSAT) (le_refl _)
  have hscale : 0 ≤ P.beta * (β * Real.sqrt t) :=
    mul_nonneg (le_of_lt P.beta_pos) (mul_nonneg (le_of_lt hβ) (Real.sqrt_nonneg t))
  have hscaled :
      P.beta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ P.beta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)) := by
    calc
      P.beta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
          = (P.beta * (β * Real.sqrt t)) *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t) := by ring
      _ ≤ (P.beta * (β * Real.sqrt t)) *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t) :=
          mul_le_mul_of_nonneg_left hmin hscale
      _ = P.beta *
          (β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)) := by ring
  exact le_trans hscaled (by simpa [P] using hT t ht)

/-- From the soundness bound with degree ratio `r = dG/(dG + dX)` and the conditions
`A ≤ beta_t β √t r` and `γ ≤ beta_t β √t / t`, the round satisfies
`min(A · UNSAT(G), γ) ≤ UNSAT`. This is the parameter arithmetic of Dinur's Lemma 1.8 before
`t` is fixed: the first term of the minimum has prefactor at least `A`, the second is at least
the ceiling `γ`. -/
theorem occurrenceLongCodeStep_soundness_amplifies_factor [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    {β γ A : ℝ} {t : ℕ}
    (hraw :
      (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT)
    (hchoice :
      A ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)))
    (hgamma :
      γ ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          (β * Real.sqrt t * (1 / (t : ℝ)))) :
    min (A * G.UNSAT) γ ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  set P := LongCode.concreteLongCodeAssignmentTester
    (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)
  set r : ℝ := (dG : ℝ) / (dG + dX : ℝ)
  have hUNSAT : 0 ≤ G.UNSAT := UNSAT_nonneg G
  refine le_trans ?_ hraw
  rcases le_total (r * G.UNSAT) (1 / (t : ℝ)) with hcase | hcase
  · rw [min_eq_left hcase]
    calc
      min (A * G.UNSAT) γ ≤ A * G.UNSAT := min_le_left _ _
      _ ≤ (P.beta * β * Real.sqrt t * r) * G.UNSAT :=
          mul_le_mul_of_nonneg_right (by simpa [P, r] using hchoice) hUNSAT
      _ = P.beta * (β * Real.sqrt t * (r * G.UNSAT)) := by ring
  · rw [min_eq_right hcase]
    calc
      min (A * G.UNSAT) γ ≤ γ := min_le_right _ _
      _ ≤ P.beta * (β * Real.sqrt t * (1 / (t : ℝ))) := by
          simpa [P] using hgamma

/-- The case `A = 2` of `occurrenceLongCodeStep_soundness_amplifies_factor`: under
`2 ≤ beta_t β √t r` and `γ ≤ beta_t β √t / t`, the round satisfies
`min(2 · UNSAT(G), γ) ≤ UNSAT`. -/
theorem occurrenceLongCodeStep_soundness_amplifies [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    {β γ : ℝ} {t : ℕ}
    (hraw :
      (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          (β * Real.sqrt t *
            min (((dG : ℝ) / (dG + dX : ℝ)) * G.UNSAT) (1 / t))
        ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT)
    (hchoice :
      2 ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)))
    (hgamma :
      γ ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          (β * Real.sqrt t * (1 / (t : ℝ)))) :
    min (2 * G.UNSAT) γ ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT :=
  occurrenceLongCodeStep_soundness_amplifies_factor G X hregG hregX hraw hchoice hgamma

/-- Doubling for the one-hot-source round from a spectral-gap witness: there are `β > 0` and `T`
such that for every `t ≥ T` satisfying the two conditions of
`occurrenceLongCodeStep_soundness_amplifies`, `min(2 · UNSAT(G), γ) ≤ UNSAT` of the round. -/
theorem occurrenceLongCodeStep_doubling_of_witness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) {γ : ℝ} :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      2 ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      γ ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          (β * Real.sqrt t * (1 / (t : ℝ))) →
      min (2 * G.UNSAT) γ ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceLongCodeStep_soundness_degreeRatio_of_witness G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice hgamma => ?_⟩
  exact occurrenceLongCodeStep_soundness_amplifies G X hregG hregX
    (hT t ht) hchoice hgamma

/-! ## Finite powering-length choice -/

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Exact cardinality of the occurrence-powered alphabet. -/
theorem card_ballAlphabet (d t : ℕ) :
    Fintype.card (MultisetPowering.BallAlphabet (S := S) d t) =
      (Fintype.card S) ^ MultisetPowering.ballCap d t := by
  unfold MultisetPowering.BallAlphabet
  rw [Fintype.card_fun, Fintype.card_fin]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The long-code edge-gadget input dimension for a powered alphabet. -/
theorem longCode_sE_ballAlphabet_eq (d t : ℕ) :
    LongCode.sE (MultisetPowering.BallAlphabet (S := S) d t) =
      2 * (Fintype.card S) ^ MultisetPowering.ballCap d t := by
  unfold LongCode.sE LongCode.nS
  rw [card_ballAlphabet]
  omega

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Exact cardinality of the long-code input cube. -/
theorem longCodeInput_card_eq (s : ℕ) :
    Fintype.card (LongCode.LongCodeInput s) = 2 ^ (2 ^ s) := by
  change Fintype.card ((Fin s → Bool) → Bool) = 2 ^ (2 ^ s)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Exact cardinality of the Appendix-B noise coin space. -/
theorem noiseCoin_card_eq (s : ℕ) :
    Fintype.card (LongCode.NoiseCoin s) = LongCode.tauDen ^ (2 ^ s) := by
  change Fintype.card ((Fin s → Bool) → Fin LongCode.tauDen) =
    LongCode.tauDen ^ (2 ^ s)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fin]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Exact cardinality of the Appendix-B three-query coin space. -/
theorem bCoin_card_eq (s : ℕ) :
    Fintype.card (LongCode.BCoin s) =
      2 ^ (2 ^ s) * 2 ^ (2 ^ s) * LongCode.tauDen ^ (2 ^ s) := by
  unfold LongCode.BCoin
  rw [Fintype.card_prod, Fintype.card_prod, longCodeInput_card_eq, noiseCoin_card_eq]
  ring_nf

omit [Fintype V] [DecidableEq V] in
/-- Exact cardinality of the Hadamard source coordinate cube. -/
theorem hadCoord_card_eq :
    Fintype.card (LongCode.HadCoord S) = 2 ^ Fintype.card S := by
  unfold LongCode.HadCoord
  rw [Fintype.card_fun, Fintype.card_bool]

omit [Fintype V] [DecidableEq V] in
/-- Exact cardinality of the paired Hadamard source coordinate cube. -/
theorem hadPairCoord_card_eq :
    Fintype.card (LongCode.HadPairCoord S) = 2 * 2 ^ Fintype.card S := by
  unfold LongCode.HadPairCoord
  rw [Fintype.card_sum, hadCoord_card_eq]
  ring

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Closed form for the occurrence-local long-code size factor as a function of
the current alphabet size `q`.  Here `s = q + q` is the edge predicate input
dimension, `L = 2^(2^s)` is the long-code input count, and the noise coin count
is `100^(2^s)`. -/
def occurrenceLongCodeLocalAlphabetFactor (q : ℕ) : ℕ :=
  let s := q + q
  let L := 2 ^ (2 ^ s)
  q + L + 4 * (L * L * LongCode.tauDen ^ (2 ^ s)) + 4 * (s * L) + 1

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The closed-form occurrence-local alphabet factor is a nonzero size blowup
constant. -/
theorem occurrenceLongCodeLocalAlphabetFactor_ge_one (q : ℕ) :
    1 ≤ occurrenceLongCodeLocalAlphabetFactor q := by
  unfold occurrenceLongCodeLocalAlphabetFactor
  exact Nat.succ_le_succ (Nat.zero_le _)

omit [Fintype V] [DecidableEq V] in
/-- Exact alphabet-only form of the occurrence-local composition size factor. -/
theorem occurrenceLocalLongCodeComposeFactor_eq_alphabetFactor :
    occurrenceLocalLongCodeComposeFactor S =
      occurrenceLongCodeLocalAlphabetFactor (Fintype.card S) := by
  unfold occurrenceLocalLongCodeComposeFactor occurrenceLongCodeLocalAlphabetFactor
  unfold LongCode.occGVarVertexFactor LongCode.gadgetEdgesCount LongCode.nS LongCode.sE
  rw [longCodeInput_card_eq, bCoin_card_eq, Fintype.card_fin]
  ring_nf

omit [Fintype V] [DecidableEq V] in
/-- Exact closed form for the occurrence-local composition factor on a powered
alphabet. -/
theorem occurrenceLocalLongCodeComposeFactor_ballAlphabet_eq (d t : ℕ) :
    occurrenceLocalLongCodeComposeFactor
        (MultisetPowering.BallAlphabet (S := S) d t) =
      occurrenceLongCodeLocalAlphabetFactor
        ((Fintype.card S) ^ MultisetPowering.ballCap d t) := by
  rw [occurrenceLocalLongCodeComposeFactor_eq_alphabetFactor, card_ballAlphabet]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Closed form for the Hadamard-source occurrence-local long-code size factor
as a function of the current alphabet size `q`.  Here `h = 2^q` is the
Hadamard coordinate count, `s = 2h` is the packed source length, `L = 2^(2^s)`
is the long-code input count, and `B` is the Appendix-B coin count. -/
def occurrenceHadamardLongCodeLocalAlphabetFactor (q : ℕ) : ℕ :=
  let h := 2 ^ q
  let s := 2 * h
  let L := 2 ^ (2 ^ s)
  let B := L * L * LongCode.tauDen ^ (2 ^ s)
  h + L + B + s * L + 8 * B * (s * L)

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The closed-form Hadamard-source occurrence-local alphabet factor is a
nonzero size blowup constant. -/
theorem occurrenceHadamardLongCodeLocalAlphabetFactor_ge_one (q : ℕ) :
    1 ≤ occurrenceHadamardLongCodeLocalAlphabetFactor q := by
  unfold occurrenceHadamardLongCodeLocalAlphabetFactor
  exact Nat.succ_le_of_lt (by positivity)

omit [Fintype V] [DecidableEq V] in
/-- Exact alphabet-only form of the Hadamard-source occurrence-local
composition size factor. -/
theorem occurrenceHadamardLocalLongCodeComposeFactor_eq_alphabetFactor :
    occurrenceHadamardLocalLongCodeComposeFactor S =
      occurrenceHadamardLongCodeLocalAlphabetFactor (Fintype.card S) := by
  unfold occurrenceHadamardLocalLongCodeComposeFactor
    occurrenceHadamardLongCodeLocalAlphabetFactor
  unfold LongCode.occHadGVarVertexFactor LongCode.hadBalancedGadgetEdgesCount
    LongCode.hadBranchDenT LongCode.hadBranchDenP LongCode.sHadE
  rw [hadPairCoord_card_eq, hadCoord_card_eq, longCodeInput_card_eq, bCoin_card_eq,
    Fintype.card_fin]

omit [Fintype V] [DecidableEq V] in
/-- Exact closed form for the Hadamard-source occurrence-local composition
factor on a powered alphabet. -/
theorem occurrenceHadamardLocalLongCodeComposeFactor_ballAlphabet_eq (d t : ℕ) :
    occurrenceHadamardLocalLongCodeComposeFactor
        (MultisetPowering.BallAlphabet (S := S) d t) =
      occurrenceHadamardLongCodeLocalAlphabetFactor
        ((Fintype.card S) ^ MultisetPowering.ballCap d t) := by
  rw [occurrenceHadamardLocalLongCodeComposeFactor_eq_alphabetFactor, card_ballAlphabet]

/-! ## Concrete long-code beta algebra -/

/-- The `beta` of `LongCode.concreteLongCodeAssignmentTester` is the explicit `betaS`, built
from the Appendix-B constant for the Friedgut–Kalai–Naor (FKN) theorem; it does not depend on the
vertex type. -/
theorem concreteLongCodeAssignmentTester_beta_eq [Nonempty S] :
    (LongCode.concreteLongCodeAssignmentTester (V := V) (S := S)).beta =
      LongCode.betaS (S := S)
        (LongCode.appendixBStrongSoundnessConstant LongCode.fkn_FirstTwoLevels) := by
  rfl

/-- The tester's `beta` times the number of gadget edges equals the normalized Appendix-B
rejection numerator. -/
theorem concreteLongCodeAssignmentTester_beta_mul_gadgetEdges [Nonempty S] :
    (LongCode.concreteLongCodeAssignmentTester (V := V) (S := S)).beta *
        (LongCode.gadgetEdgesCount (S := S) : ℝ) =
      min 1
        (2 * LongCode.minDen (S := S) *
          min
            (LongCode.appendixBStrongSoundnessConstant LongCode.fkn_FirstTwoLevels / 8)
            (LongCode.deltaS (S := S) / 4)) := by
  rw [concreteLongCodeAssignmentTester_beta_eq, LongCode.betaS_mul_gadgetEdges]

/-! ## Size of the global long-code composition -/

omit [DecidableEq V] [DecidableEq S] in
/-- The current global long-code gadget type contains one `L` block for every
possible labelled constraint, independent of whether that constraint occurs in
the graph being composed. -/
theorem card_constraintEdge_le_card_gVar :
    Fintype.card (ConstraintEdge V S) ≤ Fintype.card (LongCode.GVar V S) := by
  classical
  let f : ConstraintEdge V S → LongCode.GVar V S :=
    fun e => LongCode.GVar.L e (fun _ => false)
  have hf : Function.Injective f := by
    intro e e' h
    simp [f] at h
    exact h
  exact Fintype.card_le_of_injective f hf

omit [DecidableEq V] [DecidableEq S] in
/-- Exact cardinality of labelled constraints: two endpoints and an arbitrary
binary relation on the alphabet. -/
theorem card_constraintEdge_eq :
    Fintype.card (ConstraintEdge V S) =
      Fintype.card V * Fintype.card V * Fintype.card (Finset (S × S)) := by
  rw [show Fintype.card (ConstraintEdge V S) =
      Fintype.card (V × V × Finset (S × S)) from
        Fintype.card_congr LongCode.constraintEdgeEquiv]
  simp [Fintype.card_prod, Nat.mul_assoc]

omit [DecidableEq V] [DecidableEq S] in
/-- The labelled-constraint space is at least quadratic in the vertex set. -/
theorem card_vertex_sq_le_card_constraintEdge :
    Fintype.card V * Fintype.card V ≤ Fintype.card (ConstraintEdge V S) := by
  rw [card_constraintEdge_eq]
  nth_rewrite 1 [← Nat.mul_one (Fintype.card V * Fintype.card V)]
  exact Nat.mul_le_mul_left _ (Fintype.card_pos (α := Finset (S × S)))

omit [DecidableEq V] [DecidableEq S] in
/-- The global long-code gadget vertex type has at least `|V|²` elements. Hence the size factor
of the global composition is not linear in the graph, and Dinur's almost-linear iteration needs
the occurrence-local composition instead. -/
theorem card_vertex_sq_le_card_gVar :
    Fintype.card V * Fintype.card V ≤ Fintype.card (LongCode.GVar V S) :=
  le_trans card_vertex_sq_le_card_constraintEdge card_constraintEdge_le_card_gVar

/-- The global long-code composition factor `LongCode.concreteLongCodeComposeFactor` is at
least `|V|²`. -/
theorem card_vertex_sq_le_concreteLongCodeComposeFactor [Nonempty S] :
    (Fintype.card V * Fintype.card V : ℝ) ≤
      LongCode.concreteLongCodeComposeFactor (V := V) (S := S) := by
  unfold LongCode.concreteLongCodeComposeFactor
  exact_mod_cast
    le_trans card_vertex_sq_le_card_gVar
      (Nat.le_add_right (Fintype.card (LongCode.GVar V S))
        (LongCode.concreteLongCodeAssignmentTester (V := V) (S := S)).edgeBound)

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The explicit ceiling used to choose a powering length with
`2 ≤ A * sqrt t` while also satisfying the lower threshold `T`. -/
noncomputable def sqrtChoiceCeil (A : ℝ) (T : ℕ) : ℕ :=
  Nat.ceil (max (T : ℝ) ((2 / A) ^ 2))

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The explicit square-root ceiling is at least the requested threshold. -/
theorem le_sqrtChoiceCeil {A : ℝ} (T : ℕ) :
    T ≤ sqrtChoiceCeil A T := by
  unfold sqrtChoiceCeil
  have hTle : (T : ℝ) ≤ (Nat.ceil (max (T : ℝ) ((2 / A) ^ 2)) : ℝ) := by
    exact le_trans (le_max_left _ _) (Nat.le_ceil _)
  exact_mod_cast hTle

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The explicit square-root ceiling makes the prefactor inequality true. -/
theorem two_le_mul_sqrtChoiceCeil {A : ℝ} (hA : 0 < A) (T : ℕ) :
    2 ≤ A * Real.sqrt (sqrtChoiceCeil A T) := by
  unfold sqrtChoiceCeil
  have hsq : (2 / A) ^ 2 ≤ (Nat.ceil (max (T : ℝ) ((2 / A) ^ 2)) : ℝ) := by
    exact le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hsqrt : 2 / A ≤ Real.sqrt (Nat.ceil (max (T : ℝ) ((2 / A) ^ 2))) :=
    Real.le_sqrt_of_sq_le hsq
  have hA_nonneg : 0 ≤ A := hA.le
  have hstep :
      A * (2 / A) ≤ A * Real.sqrt (Nat.ceil (max (T : ℝ) ((2 / A) ^ 2))) :=
    mul_le_mul_of_nonneg_left hsqrt hA_nonneg
  have hcancel : A * (2 / A) = 2 := by field_simp [hA.ne']
  linarith

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- For `A > 0` and any `T` there is `t` with `T ≤ t ≤ sqrtChoiceCeil A T` and `2 ≤ A √t`. The
upper bound lets size estimates bound every chosen powering length by a constant. -/
theorem exists_nat_ge_two_le_mul_sqrt_bounded {A : ℝ} (hA : 0 < A) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ t ≤ sqrtChoiceCeil A T ∧ 2 ≤ A * Real.sqrt t := by
  exact ⟨sqrtChoiceCeil A T, le_sqrtChoiceCeil (A := A) T, le_rfl,
    two_le_mul_sqrtChoiceCeil hA T⟩

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- For `A > 0` and any threshold `T` there is `t ≥ T` with `2 ≤ A √t`. -/
theorem exists_nat_ge_two_le_mul_sqrt {A : ℝ} (hA : 0 < A) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ 2 ≤ A * Real.sqrt t := by
  obtain ⟨t, ht, _htub, hchoice⟩ := exists_nat_ge_two_le_mul_sqrt_bounded hA T
  exact ⟨t, ht, hchoice⟩

/-- If the one-hot tester's `beta` on `BallAlphabet (dG + dX) t` is at least `βLC0 > 0` for all
`t ≥ T`, there is `t ≥ T` with `2 ≤ beta_t β √t · dG/(dG + dX)`. Since that `beta` decreases
with `t`, the hypothesis is not available, and this lemma does not by itself give Dinur's choice
of `t`. A tester with an alphabet-independent rejection constant does
(`exists_hadamard_occurrence_t_for_threshold`). -/
theorem exists_occurrence_t_for_choice_of_beta_floor [Nonempty V] [Nonempty S]
    {dG dX : ℕ} (hdG : 0 < dG) {β βLC0 : ℝ}
    (hβ : 0 < β) (hβLC0 : 0 < βLC0) (T : ℕ)
    (hLC :
      ∀ t : ℕ, T ≤ t →
        βLC0 ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta) :
    ∃ t : ℕ, T ≤ t ∧
      2 ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) := by
  classical
  have hdGreal : (0 : ℝ) < dG := by exact_mod_cast hdG
  have hdenNat : 0 < dG + dX := Nat.add_pos_left hdG dX
  have hden : (0 : ℝ) < (dG : ℝ) + (dX : ℝ) := by exact_mod_cast hdenNat
  have hratio : 0 < (dG : ℝ) / (dG + dX : ℝ) := div_pos hdGreal hden
  set A : ℝ := βLC0 * β * ((dG : ℝ) / (dG + dX : ℝ)) with hAdef
  have hApos : 0 < A := by
    exact mul_pos (mul_pos hβLC0 hβ) hratio
  obtain ⟨t, ht, hchoice⟩ := exists_nat_ge_two_le_mul_sqrt hApos T
  refine ⟨t, ht, ?_⟩
  set P := LongCode.concreteLongCodeAssignmentTester
    (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)
  have htail :
      0 ≤ β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) :=
    mul_nonneg (mul_nonneg hβ.le (Real.sqrt_nonneg _)) hratio.le
  calc
    2 ≤ A * Real.sqrt t := hchoice
    _ = βLC0 * (β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ))) := by
        rw [hAdef]
        ring
    _ ≤ P.beta * (β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ))) :=
        mul_le_mul_of_nonneg_right (by simpa [P] using hLC t ht) htail
    _ = P.beta * β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) := by ring

omit [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The explicit bounded powering length used by the Hadamard-source occurrence
step for a target threshold `C`.  The prefactor is
`occurrenceHadamardLongCodeBeta * β * dG/(dG+dX)`, and the finite ceiling is
applied after dividing by the target `C`. -/
noncomputable def hadamardOccurrenceChoiceCeil
    (dG dX : ℕ) (β C : ℝ) (T : ℕ) : ℕ :=
  sqrtChoiceCeil
    ((occurrenceHadamardLongCodeBeta *
        β * ((dG : ℝ) / (dG + dX : ℝ))) / C) T

omit [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- For `0 < dG`, `β > 0`, `C > 0` and any `T` there is `t` with
`T ≤ t ≤ hadamardOccurrenceChoiceCeil dG dX β C T` and `C ≤ β_H β √t · dG/(dG + dX)`. The
upper bound on `t` keeps the alphabet, and hence the size factor, bounded. -/
theorem exists_hadamard_occurrence_t_for_threshold_bounded
    {dG dX : ℕ} (hdG : 0 < dG) {β C : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ t ≤ hadamardOccurrenceChoiceCeil dG dX β C T ∧
      C ≤
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) := by
  classical
  have hdGreal : (0 : ℝ) < dG := by exact_mod_cast hdG
  have hdenNat : 0 < dG + dX := Nat.add_pos_left hdG dX
  have hden : (0 : ℝ) < (dG : ℝ) + (dX : ℝ) := by exact_mod_cast hdenNat
  have hratio : 0 < (dG : ℝ) / (dG + dX : ℝ) := div_pos hdGreal hden
  set P : ℝ := occurrenceHadamardLongCodeBeta * β * ((dG : ℝ) / (dG + dX : ℝ))
    with hPdef
  have hPpos : 0 < P := by
    exact mul_pos (mul_pos occurrenceHadamardLongCodeBeta_pos hβ) hratio
  set A : ℝ := P / C with hAdef
  have hApos : 0 < A := by
    exact div_pos hPpos hC
  obtain ⟨t, ht, htub, hchoice⟩ := exists_nat_ge_two_le_mul_sqrt_bounded hApos T
  refine ⟨t, ht, ?_, ?_⟩
  · unfold hadamardOccurrenceChoiceCeil
    rwa [hAdef, hPdef] at htub
  · have hmul : 2 * C ≤ A * Real.sqrt t * C :=
      mul_le_mul_of_nonneg_right hchoice hC.le
    have htarget :
        A * Real.sqrt t * C =
          occurrenceHadamardLongCodeBeta *
            β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) := by
      rw [hAdef, hPdef]
      field_simp [hC.ne']
    calc
      C ≤ 2 * C := by nlinarith [hC]
      _ ≤ A * Real.sqrt t * C := hmul
      _ =
          occurrenceHadamardLongCodeBeta *
            β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) := by
          exact htarget

omit [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- For `0 < dG`, `β > 0`, `C > 0` and any `T` there is `t ≥ T` with
`C ≤ β_H β √t · dG/(dG + dX)`. Since `β_H = occurrenceHadamardLongCodeBeta` does not depend on
`t`, the right-hand side grows like `√t`. -/
theorem exists_hadamard_occurrence_t_for_threshold
    {dG dX : ℕ} (hdG : 0 < dG) {β C : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧
      C ≤
        occurrenceHadamardLongCodeBeta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) := by
  obtain ⟨t, ht, _htub, hchoice⟩ :=
    exists_hadamard_occurrence_t_for_threshold_bounded hdG hβ hC T
  exact ⟨t, ht, hchoice⟩

/-! ## Chosen-length constant-gap ceiling -/

/-- The gap ceiling `min 1 (beta_t · β √t / t)` reached by one one-hot-source round at powering
length `t`, where `beta_t` is the `beta` of `LongCode.concreteLongCodeAssignmentTester` on the
powered alphabet. This is the analogue of the paper's `α = β₃β₂/√t`. -/
noncomputable def occurrenceLongCodeStepAlpha (V S : Type*) [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S] (d t : ℕ) (β : ℝ) : ℝ :=
  min 1
    ((LongCode.concreteLongCodeAssignmentTester
        (V := V) (S := MultisetPowering.BallAlphabet (S := S) d t)).beta *
      (β * Real.sqrt t * (1 / (t : ℝ))))

/-- The ceiling `occurrenceLongCodeStepAlpha V S d t β` is positive when `β > 0` and `t > 0`. -/
theorem occurrenceLongCodeStepAlpha_pos [Nonempty S] {d t : ℕ} {β : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    0 < occurrenceLongCodeStepAlpha V S d t β := by
  unfold occurrenceLongCodeStepAlpha
  set P := LongCode.concreteLongCodeAssignmentTester
    (V := V) (S := MultisetPowering.BallAlphabet (S := S) d t)
  apply lt_min one_pos
  have htreal : (0 : ℝ) < t := by exact_mod_cast ht
  exact mul_pos P.beta_pos
    (mul_pos (mul_pos hβ (Real.sqrt_pos.mpr htreal)) (one_div_pos.mpr htreal))

/-- The ceiling `occurrenceLongCodeStepAlpha V S d t β` is at most one. -/
theorem occurrenceLongCodeStepAlpha_le_one [Nonempty S] (d t : ℕ) (β : ℝ) :
    occurrenceLongCodeStepAlpha V S d t β ≤ 1 := by
  unfold occurrenceLongCodeStepAlpha
  exact min_le_left _ _

/-- The ceiling `occurrenceLongCodeStepAlpha` is at most `beta_t · β √t / t`, the second term of
the minimum in the soundness bound. -/
theorem occurrenceLongCodeStepAlpha_le_saturated [Nonempty S] (d t : ℕ) (β : ℝ) :
    occurrenceLongCodeStepAlpha V S d t β ≤
      (LongCode.concreteLongCodeAssignmentTester
        (V := V) (S := MultisetPowering.BallAlphabet (S := S) d t)).beta *
        (β * Real.sqrt t * (1 / (t : ℝ))) := by
  unfold occurrenceLongCodeStepAlpha
  exact min_le_right _ _

/-- One-round amplification for the one-hot-source step: there are `β > 0` and `T` such that for
every `t ≥ T` with `A ≤ beta_t β √t · dG/(dG + dX)`,
`min(A · UNSAT(G), occurrenceLongCodeStepAlpha V S (dG + dX) t β) ≤ UNSAT` of the round. A
large `t` makes `A` large enough to absorb losses elsewhere in the step. -/
theorem occurrenceLongCodeStep_amplification_of_witness_at_choice [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ} {A : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      A ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      min (A * G.UNSAT) (occurrenceLongCodeStepAlpha V S (dG + dX) t β) ≤
        (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceLongCodeStep_soundness_degreeRatio_of_witness G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  exact occurrenceLongCodeStep_soundness_amplifies_factor G X hregG hregX
    (hT t ht) hchoice
    (occurrenceLongCodeStepAlpha_le_saturated (V := V) (S := S) (dG + dX) t β)

/-- `occurrenceLongCodeStep_amplification_of_witness_at_choice` for `A > 0`, together with
`0 < α ≤ 1` for the ceiling `α = occurrenceLongCodeStepAlpha V S (dG + dX) t β`. -/
theorem occurrenceLongCodeStep_amplification_data_of_witness_at_choice [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ} {A : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) (hA : 0 < A) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      A ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      0 < occurrenceLongCodeStepAlpha V S (dG + dX) t β ∧
        occurrenceLongCodeStepAlpha V S (dG + dX) t β ≤ 1 ∧
        min (A * G.UNSAT) (occurrenceLongCodeStepAlpha V S (dG + dX) t β) ≤
          (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceLongCodeStep_amplification_of_witness_at_choice
      (A := A) G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  have htpos : 0 < t := by
    by_contra ht0
    have htzero : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hzero :
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) = 0 := by
      rw [htzero]
      simp
    rw [hzero] at hchoice
    exact (not_lt_of_ge hchoice hA).elim
  exact ⟨occurrenceLongCodeStepAlpha_pos (V := V) (S := S) hβ htpos,
    occurrenceLongCodeStepAlpha_le_one (V := V) (S := S) (dG + dX) t β,
    hT t ht hchoice⟩

/-- The case `A = 2` of `occurrenceLongCodeStep_amplification_of_witness_at_choice`: there are
`β > 0` and `T` such that for `t ≥ T` with `2 ≤ beta_t β √t · dG/(dG + dX)`, the round
satisfies `min(2 · UNSAT(G), occurrenceLongCodeStepAlpha V S (dG + dX) t β) ≤ UNSAT`. -/
theorem occurrenceLongCodeStep_doubling_of_witness_at_choice [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      2 ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      min (2 * G.UNSAT) (occurrenceLongCodeStepAlpha V S (dG + dX) t β) ≤
        (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceLongCodeStep_soundness_degreeRatio_of_witness G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  exact occurrenceLongCodeStep_soundness_amplifies G X hregG hregX
    (hT t ht) hchoice
    (occurrenceLongCodeStepAlpha_le_saturated (V := V) (S := S) (dG + dX) t β)

/-- `occurrenceLongCodeStep_doubling_of_witness_at_choice` together with `0 < α ≤ 1` for the
ceiling `α`. These are the hypotheses of the variable-parameter recurrence once `t` is chosen. -/
theorem occurrenceLongCodeStep_doubling_data_of_witness_at_choice [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      2 ≤
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) →
      0 < occurrenceLongCodeStepAlpha V S (dG + dX) t β ∧
        occurrenceLongCodeStepAlpha V S (dG + dX) t β ≤ 1 ∧
        min (2 * G.UNSAT) (occurrenceLongCodeStepAlpha V S (dG + dX) t β) ≤
          (occurrenceLongCodeStep G X hregG hregX t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    occurrenceLongCodeStep_doubling_of_witness_at_choice G X hregG hregX hloopsX WX hd2
  refine ⟨β, hβ, T, fun t ht hchoice => ?_⟩
  have htpos : 0 < t := by
    by_contra ht0
    have htzero : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hzero :
        (LongCode.concreteLongCodeAssignmentTester
          (V := V) (S := MultisetPowering.BallAlphabet (S := S) (dG + dX) t)).beta *
          β * Real.sqrt t * ((dG : ℝ) / (dG + dX : ℝ)) = 0 := by
      rw [htzero]
      simp
    rw [hzero] at hchoice
    norm_num at hchoice
  exact ⟨occurrenceLongCodeStepAlpha_pos (V := V) (S := S) hβ htpos,
    occurrenceLongCodeStepAlpha_le_one (V := V) (S := S) (dG + dX) t β,
    hT t ht hchoice⟩

/-- Completeness of the one-hot-source round: if `UNSAT(G) = 0` and `X` has no unsatisfied edges
under any assignment, the round has `UNSAT = 0`. -/
theorem occurrenceLongCodeStep_completeness [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hnull : ∀ σ : Assignment V S, X.unsatCount σ = 0) (t : ℕ)
    (hG : G.UNSAT = 0) :
    (occurrenceLongCodeStep G X hregG hregX t).UNSAT = 0 := by
  classical
  have hpow :
      (occurrencePower G X hregG hregX t).UNSAT = 0 :=
    UNSAT_power_add_null_eq_zero_of_UNSAT_eq_zero G X hregG hregX hnull t hG
  simpa [occurrenceLongCodeStep] using
    LongCode.occLongCodeCompose_completeness
      (G := occurrencePower G X hregG hregX t) hpow

/-- Size of the one-hot-source round: at most the local composition factor on the powered
alphabet times `(1 + (dG + dX)^t) · (G + X).size`. -/
theorem occurrenceLongCodeStep_size_le [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ((occurrenceLongCodeStep G X hregG hregX t).size : ℝ) ≤
      occurrenceLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ)) := by
  classical
  have hcomp :
      ((occurrenceLongCodeStep G X hregG hregX t).size : ℝ) ≤
        occurrenceLocalLongCodeComposeFactor
            (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
          ((occurrencePower G X hregG hregX t).size : ℝ) := by
    unfold occurrenceLongCodeStep occurrenceLocalLongCodeComposeFactor
    exact_mod_cast
      LongCode.occLongCodeCompose_size_le_factor
        (G := occurrencePower G X hregG hregX t)
  have hpow :
      ((occurrencePower G X hregG hregX t).size : ℝ) ≤
        ((1 + (dG + dX) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ) :=
    size_power_add_expander_le_const_mul_size G X hregG hregX t
  have hfactor :
      0 ≤ occurrenceLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) :=
    occurrenceLocalLongCodeComposeFactor_nonneg
  calc ((occurrenceLongCodeStep G X hregG hregX t).size : ℝ)
      ≤ occurrenceLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
          ((occurrencePower G X hregG hregX t).size : ℝ) := by
        exact hcomp
    _ ≤ occurrenceLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hfactor

/-- Size bound after occurrence powering and long-code composition, with
`(G + X).size` rewritten to the regular degree-size factor times `G.size`. -/
theorem occurrenceLongCodeStep_size_le_degreeFactor [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ((occurrenceLongCodeStep G X hregG hregX t).size : ℝ) ≤
      occurrenceLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) *
          ((((dG : ℝ) + (dX : ℝ) + 2) / ((dG : ℝ) + 2)) * (G.size : ℝ))) := by
  have hsize := occurrenceLongCodeStep_size_le G X hregG hregX t
  rw [regular_add_size_eq_degreeFactor G X hregG hregX] at hsize
  exact hsize

/-- Size bound after occurrence powering and long-code composition with the
degree-size rational bounded by the uniform factor `dX + 1`. -/
theorem occurrenceLongCodeStep_size_le_succDegree [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ((occurrenceLongCodeStep G X hregG hregX t).size : ℝ) ≤
      occurrenceLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) *
        (((1 + (dG + dX) ^ t : ℕ) : ℝ) * (((dX : ℝ) + 1) * (G.size : ℝ))) := by
  have hsize := occurrenceLongCodeStep_size_le G X hregG hregX t
  have hsum : ((G + X).size : ℝ) ≤ ((dX : ℝ) + 1) * (G.size : ℝ) :=
    regular_add_size_le_succ_degree G X hregG hregX
  have hpow : 0 ≤ (((1 + (dG + dX) ^ t : ℕ) : ℝ)) := by positivity
  have hfactor :
      0 ≤ occurrenceLocalLongCodeComposeFactor
          (MultisetPowering.BallAlphabet (S := S) (dG + dX) t) :=
    occurrenceLocalLongCodeComposeFactor_nonneg
  refine le_trans hsize ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hpow) hfactor

/-! ## Instantiation with the Reingold–Vadhan–Wigderson null expander -/

/-- The one-hot-source round with the RVW null expander: for a `dG`-regular `G` on `Fin n`,
`n ≥ 2`, there is a `D`-regular self-looped null expander `X` with `D ≥ 2` and a spectral-gap
witness, such that the round satisfies the degree-ratio soundness bound for all `t ≥ T`,
completeness, and the size bound `occurrenceLongCodeStep_size_le_degreeFactor`. -/
theorem exists_nullExpander_occurrence_longCode_main_step [Nonempty S]
    {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (G : ConstraintGraph (Fin n) S) {dG : ℕ}
    (hregG : G.IsRegular dG) :
    ∃ (X : ConstraintGraph (Fin n) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin n) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        (LongCode.concreteLongCodeAssignmentTester
            (V := Fin n) (S := MultisetPowering.BallAlphabet (S := S) (dG + D) t)).beta *
            (β * Real.sqrt t *
              min (((dG : ℝ) / (dG + D : ℝ)) * G.UNSAT) (1 / t))
          ≤ (occurrenceLongCodeStep G X hregG hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (occurrenceLongCodeStep G X hregG hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((occurrenceLongCodeStep G X hregG hregX t).size : ℝ) ≤
          occurrenceLocalLongCodeComposeFactor
              (MultisetPowering.BallAlphabet (S := S) (dG + D) t) *
            (((1 + (dG + D) ^ t : ℕ) : ℝ) *
              ((((dG : ℝ) + (D : ℝ) + 2) / ((dG : ℝ) + 2)) * (G.size : ℝ)))) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW⟩ :=
    exists_nullExpanderWithLoops S n hn
  obtain ⟨WX⟩ := hW
  have hd2 : 2 ≤ dG + D := le_trans hD (Nat.le_add_left D dG)
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, ⟨WX⟩, ?_, ?_, ?_⟩
  · exact occurrenceLongCodeStep_soundness_degreeRatio_of_witness G X hregG hregX hloopsX WX hd2
  · intro t hG
    exact occurrenceLongCodeStep_completeness G X hregG hregX hnull t hG
  · intro t
    exact occurrenceLongCodeStep_size_le_degreeFactor G X hregG hregX t

/-- `exists_nullExpander_occurrence_longCode_main_step` in doubling form: soundness is
`min(2 · UNSAT(G), α) ≤ UNSAT` with `0 < α ≤ 1` at every `t ≥ T` satisfying
`2 ≤ beta_t β √t · dG/(dG + D)`, and the size factor is
`occurrenceLongCodeLocalAlphabetFactor (|S| ^ ballCap (dG + D) t) · (1 + (dG + D)^t) · (D + 1)`. -/
theorem exists_nullExpander_occurrence_longCode_doubling_step [Nonempty S]
    {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (G : ConstraintGraph (Fin n) S) {dG : ℕ}
    (hregG : G.IsRegular dG) :
    ∃ (X : ConstraintGraph (Fin n) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin n) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        2 ≤
          (LongCode.concreteLongCodeAssignmentTester
            (V := Fin n) (S := MultisetPowering.BallAlphabet (S := S) (dG + D) t)).beta *
            β * Real.sqrt t * ((dG : ℝ) / (dG + D : ℝ)) →
        0 < occurrenceLongCodeStepAlpha (Fin n) S (dG + D) t β ∧
          occurrenceLongCodeStepAlpha (Fin n) S (dG + D) t β ≤ 1 ∧
          min (2 * G.UNSAT) (occurrenceLongCodeStepAlpha (Fin n) S (dG + D) t β) ≤
            (occurrenceLongCodeStep G X hregG hregX t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (occurrenceLongCodeStep G X hregG hregX t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((occurrenceLongCodeStep G X hregG hregX t).size : ℝ) ≤
          occurrenceLongCodeLocalAlphabetFactor
              ((Fintype.card S) ^ MultisetPowering.ballCap (dG + D) t) *
            (((1 + (dG + D) ^ t : ℕ) : ℝ) *
              (((D : ℝ) + 1) * (G.size : ℝ)))) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW⟩ :=
    exists_nullExpanderWithLoops S n hn
  obtain ⟨WX⟩ := hW
  have hd2 : 2 ≤ dG + D := le_trans hD (Nat.le_add_left D dG)
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, ⟨WX⟩, ?_, ?_, ?_⟩
  · exact occurrenceLongCodeStep_doubling_data_of_witness_at_choice
      G X hregG hregX hloopsX WX hd2
  · intro t hG
    exact occurrenceLongCodeStep_completeness G X hregG hregX hnull t hG
  · intro t
    have hsize := occurrenceLongCodeStep_size_le_succDegree G X hregG hregX t
    rw [occurrenceLocalLongCodeComposeFactor_ballAlphabet_eq] at hsize
    exact hsize

end ConstraintGraph
end
end PCP.Dinur
