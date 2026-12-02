import PCP.Dinur.Preprocess.NullExpander
import PCP.Dinur.Powering.MultisetAmplification
import PCP.Dinur.Powering.SpectralBridge

/-!
# Dinur's main amplification step on multiset constraint graphs

This module builds the main amplification step of Dinur, *The PCP theorem by gap
amplification*, directly for `ConstraintGraph`s given as multisets of edge occurrences, with
the powering `MultisetPowering.power` (rather than `PoweringData`).  It combines three
ingredients:

* the graph-sum spectral witness `signedSpectralGapWitness_add`;
* the powering amplification theorem with uniform constants
  `MultisetPowering.UNSAT_power_ge_amplified_uniform_constants`;
* the null expander built from the Reingold–Vadhan–Wigderson (RVW) zig-zag construction
  (`exists_nullExpanderWithLoops`), which supplies regularity, self-loops, constraints that
  every assignment satisfies, and a signed spectral witness.

The finite inequalities are those of Dinur's preprocessing step:
adding expander/null edges dilutes the `UNSAT` value by at most the edge ratio
(`UNSAT_add_ge_dilute`), and powering preserves satisfiability when the summed graph is
satisfiable.  The main result is `exists_nullExpander_occurrence_main_step`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Graph-sum finite bookkeeping -/

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- If the right summand has a self-loop at every vertex, then the graph sum has
a self-loop at every vertex. -/
theorem hasSelfLoops_add_right (G X : ConstraintGraph V S)
    (hX : X.HasSelfLoops) : (G + X).HasSelfLoops := by
  intro v
  obtain ⟨e, he, hfst, hsnd⟩ := hX v
  refine ⟨e, ?_, hfst, hsnd⟩
  rw [add_edges, Multiset.mem_add]
  exact Or.inr he

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Satisfaction is closed under graph sum. -/
theorem satisfies_add {G X : ConstraintGraph V S} {σ : Assignment V S}
    (hG : G.Satisfies σ) (hX : X.Satisfies σ) : (G + X).Satisfies σ := by
  intro e he
  rw [add_edges, Multiset.mem_add] at he
  cases he with
  | inl h => exact hG e h
  | inr h => exact hX e h

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- **Pointwise dilution.**  For any second summand `X`, the sum's unsat fraction
is at least the first summand's unsat fraction scaled by the edge ratio
`|E_G| / |E_{G+X}|`. -/
theorem unsatFracOn_add_ge_dilute (G X : ConstraintGraph V S) (σ : Assignment V S) :
    (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.unsatFracOn σ
      ≤ (G + X).unsatFracOn σ := by
  classical
  set a : ℝ := (G.unsatCount σ : ℝ) with ha
  set b : ℝ := (X.unsatCount σ : ℝ) with hb
  set p : ℝ := (G.numEdges : ℝ) with hp
  set q : ℝ := (X.numEdges : ℝ) with hq
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hN : ((G + X).numEdges : ℝ) = p + q := by
    rw [ConstraintGraph.numEdges_add]
    push_cast
    ring
  have hU : ((G + X).unsatCount σ : ℝ) = a + b := by
    rw [ConstraintGraph.unsatCount_add]
    push_cast
    ring
  have hGf : G.unsatFracOn σ = a / p := rfl
  have hGX : (G + X).unsatFracOn σ = (a + b) / (p + q) := by
    rw [ConstraintGraph.unsatFracOn, hN, hU]
  rw [hGf, hGX, hN]
  by_cases hpz : p = 0
  · rw [hpz]
    have h0 : (0 : ℝ) / (0 + q) * (a / 0) = 0 := by simp
    rw [h0]
    positivity
  · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
    have hNpos : 0 < p + q := by positivity
    have hstep1 : p / (p + q) * (a / p) = a / (p + q) := by
      field_simp
    rw [hstep1]
    gcongr
    linarith

/-- **Dilution at the `UNSAT` minimum.**  Adding a second edge multiset dilutes
the first graph's unsat value by at most the edge ratio. -/
theorem UNSAT_add_ge_dilute [Nonempty S] (G X : ConstraintGraph V S) :
    (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT ≤ (G + X).UNSAT := by
  classical
  have hc0 : 0 ≤ (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold ConstraintGraph.UNSAT
  refine Finset.le_inf' _ _ (fun σ _ => ?_)
  calc (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT
      ≤ (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.unsatFracOn σ :=
        mul_le_mul_of_nonneg_left (G.UNSAT_le σ) hc0
    _ ≤ (G + X).unsatFracOn σ := unsatFracOn_add_ge_dilute G X σ

/-! ## The main step for a general null expander -/

omit [Fintype V] [DecidableEq V] in
/-- **Uniform main-step soundness constants, general null-expander form.**  For fixed
base degree `dG`, expander degree `dX` with `2 ≤ dG + dX`, and spectral radius `lamX < dX`,
there are `β > 0` and `T` such that for every vertex type, every `dG`-regular `G`, every
`dX`-regular self-looped `X` with a signed spectral witness at `lamX`, and every `t ≥ T`,
`β · √t · min ((|E_G| / |E_{G+X}|) · UNSAT G) (1/t) ≤ UNSAT ((G + X)^t)`. -/
theorem UNSAT_power_add_expander_ge_amplified_uniform_constants [Nonempty S]
    {dG dX : ℕ} {lamX : ℝ} (hgapX : lamX < (dX : ℝ))
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ,
      ∀ (V' : Type*) [Fintype V'] [DecidableEq V'] [Nonempty V'],
      ∀ (G X : ConstraintGraph V' S) (hregG : G.IsRegular dG)
        (hregX : X.IsRegularWithLoops dX) (_ : X.HasSelfLoops)
        (_ : SignedSpectralGapWitness X dX lamX) (t : ℕ), T ≤ t →
          β * Real.sqrt t *
              min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)
            ≤ (MultisetPowering.power (G + X)
                (isRegular_of_isRegularWithLoops
                  ((isRegularWithLoops_of_isRegular hregG).add hregX)) t).UNSAT := by
  classical
  have hsumGap : (dG : ℝ) + lamX < ((dG + dX : ℕ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨β, hβ, T, hT⟩ :=
    MultisetPowering.UNSAT_power_ge_amplified_uniform_constants
      (S := S) hd2 hsumGap
  refine ⟨β, hβ, T, ?_⟩
  intro V' _ _ _ G X hregG hregX hloopsX WX t ht
  let hregGloops : G.IsRegularWithLoops dG := isRegularWithLoops_of_isRegular hregG
  let hregSumLoops : (G + X).IsRegularWithLoops (dG + dX) := hregGloops.add hregX
  let hregSum : (G + X).IsRegular (dG + dX) :=
    isRegular_of_isRegularWithLoops hregSumLoops
  obtain ⟨Wsum⟩ := signedSpectralGapWitness_add hregGloops hregX WX
  have hp :=
    hT V' (G + X) hregSum (hasSelfLoops_add_right G X hloopsX) Wsum t ht
  have hdil :
      (G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT ≤ (G + X).UNSAT :=
    UNSAT_add_ge_dilute G X
  have hmin :
      min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)
        ≤ min (G + X).UNSAT (1 / t) :=
    min_le_min hdil (le_refl _)
  have hpre : 0 ≤ β * Real.sqrt t :=
    mul_nonneg (le_of_lt hβ) (Real.sqrt_nonneg _)
  calc β * Real.sqrt t *
          min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)
      ≤ β * Real.sqrt t * min (G + X).UNSAT (1 / t) :=
        mul_le_mul_of_nonneg_left hmin hpre
    _ ≤ (MultisetPowering.power (G + X) hregSum t).UNSAT := hp

/-- **Main-step soundness, general null-expander form.**  If `X` is a regular
self-looped spectral expander on the vertex set of `G` and `2 ≤ dG + dX`, there are `β > 0`
and `T` such that for all `t ≥ T`, powering `G + X` gives
`β · √t · min ((|E_G| / |E_{G+X}|) · UNSAT G) (1/t) ≤ UNSAT ((G + X)^t)`. -/
theorem UNSAT_power_add_expander_ge_amplified [Nonempty S] [Nonempty V]
    (G X : ConstraintGraph V S) {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hloopsX : X.HasSelfLoops) (WX : SignedSpectralGapWitness X dX lamX)
    (hd2 : 2 ≤ dG + dX) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      β * Real.sqrt t *
          min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)
        ≤ (MultisetPowering.power (G + X)
            (isRegular_of_isRegularWithLoops
              ((isRegularWithLoops_of_isRegular hregG).add hregX)) t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    UNSAT_power_add_expander_ge_amplified_uniform_constants (S := S) WX.gap_lt hd2
  exact ⟨β, hβ, T, fun t ht => hT V G X hregG hregX hloopsX WX t ht⟩

/-- **Main-step completeness, general null-expander form.**  If `G` is satisfiable and
every assignment satisfies all edges of `X`, then every power of `G + X` is satisfiable. -/
theorem UNSAT_power_add_null_eq_zero_of_UNSAT_eq_zero [Nonempty S]
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX)
    (hnull : ∀ σ : Assignment V S, X.unsatCount σ = 0) (t : ℕ)
    (hG : G.UNSAT = 0) :
    (MultisetPowering.power (G + X)
      (isRegular_of_isRegularWithLoops
        ((isRegularWithLoops_of_isRegular hregG).add hregX)) t).UNSAT = 0 := by
  classical
  let hregSum : (G + X).IsRegular (dG + dX) :=
    isRegular_of_isRegularWithLoops ((isRegularWithLoops_of_isRegular hregG).add hregX)
  rcases (UNSAT_eq_zero_iff_satisfiable G).mp hG with ⟨σ, hσG⟩
  have hσX : X.Satisfies σ :=
    (X.satisfies_iff_unsatCount_eq_zero σ).mpr (hnull σ)
  exact MultisetPowering.UNSAT_power_eq_zero_of_satisfies (G + X) hregSum t σ
    (satisfies_add hσG hσX)

/-- **Main-step size, general null-expander form.**  The `t`-th power of `G + X`
has size at most `(1 + (dG+dX)^t)` times the size of `G + X`. -/
theorem size_power_add_expander_le_const_mul_size
    (G X : ConstraintGraph V S) {dG dX : ℕ}
    (hregG : G.IsRegular dG) (hregX : X.IsRegularWithLoops dX) (t : ℕ) :
    ((MultisetPowering.power (G + X)
      (isRegular_of_isRegularWithLoops
        ((isRegularWithLoops_of_isRegular hregG).add hregX)) t).size : ℝ)
      ≤ ((1 + (dG + dX) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ) := by
  exact MultisetPowering.size_power_le_const_mul_size (G + X)
    (isRegular_of_isRegularWithLoops
      ((isRegularWithLoops_of_isRegular hregG).add hregX)) t

/-! ## Instantiation with the RVW null expander -/

/-- **The main step with the RVW null expander.**  For a `dG`-regular constraint graph `G`
on `Fin n` with `n ≥ 2`, there is a null expander `X` on `Fin n` (degree `D ≥ 2`, regular with
self-loops, all edges satisfied by every assignment, with a signed spectral witness) such that
the powers of `G + X` satisfy:

* soundness: there are `β > 0` and `T` with
  `β · √t · min ((|E_G| / |E_{G+X}|) · UNSAT G) (1/t) ≤ UNSAT ((G + X)^t)` for `t ≥ T`;
* completeness: `UNSAT G = 0` implies `UNSAT ((G + X)^t) = 0`;
* size: `size ((G + X)^t) ≤ (1 + (dG + D)^t) · size (G + X)`. -/
theorem exists_nullExpander_occurrence_main_step [Nonempty S]
    {n : ℕ} (hn : 2 ≤ n) (G : ConstraintGraph (Fin n) S) {dG : ℕ}
    (hregG : G.IsRegular dG) :
    ∃ (X : ConstraintGraph (Fin n) S) (D : ℕ) (lam : ℝ)
      (hregX : X.IsRegularWithLoops D),
      2 ≤ D ∧ X.HasSelfLoops ∧
      (∀ σ : Assignment (Fin n) S, X.unsatCount σ = 0) ∧
      Nonempty (SignedSpectralGapWitness X D lam) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        β * Real.sqrt t *
            min ((G.numEdges : ℝ) / ((G + X).numEdges : ℝ) * G.UNSAT) (1 / t)
          ≤ (MultisetPowering.power (G + X)
              (isRegular_of_isRegularWithLoops
                ((isRegularWithLoops_of_isRegular hregG).add
                  hregX)) t).UNSAT) ∧
      (∀ t : ℕ, G.UNSAT = 0 →
        (MultisetPowering.power (G + X)
          (isRegular_of_isRegularWithLoops
            ((isRegularWithLoops_of_isRegular hregG).add
              hregX)) t).UNSAT = 0) ∧
      (∀ t : ℕ,
        ((MultisetPowering.power (G + X)
          (isRegular_of_isRegularWithLoops
            ((isRegularWithLoops_of_isRegular hregG).add
              hregX)) t).size : ℝ)
          ≤ ((1 + (dG + D) ^ t : ℕ) : ℝ) * ((G + X).size : ℝ)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, D, lam, hregX, hD, hloopsX, hnull, hW⟩ :=
    exists_nullExpanderWithLoops S n hn
  obtain ⟨WX⟩ := hW
  have hd2 : 2 ≤ dG + D := le_trans hD (Nat.le_add_left D dG)
  refine ⟨X, D, lam, hregX, hD, hloopsX, hnull, ⟨WX⟩, ?_, ?_, ?_⟩
  · exact UNSAT_power_add_expander_ge_amplified G X hregG hregX hloopsX WX hd2
  · intro t hG
    exact UNSAT_power_add_null_eq_zero_of_UNSAT_eq_zero G X hregG hregX hnull t hG
  · intro t
    exact size_power_add_expander_le_const_mul_size G X hregG hregX t

end ConstraintGraph
end
end PCP.Dinur
