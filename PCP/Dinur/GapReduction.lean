import PCP.Dinur.Unsat
import PCP.Verifier.GapReduction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination

/-!
# Dinur's main step and its iteration, for abstract transformations

This file states the structure of Dinur's combinatorial proof of the PCP theorem (I. Dinur,
*The PCP Theorem by Gap Amplification*, Section 1.4, "The Main Steps") for abstract graph
transformations, and proves the algebra that chains and iterates them.

The constraint-graph value problem is `unsatGapProblem`, a `PCP.GapProblem` whose objective is
the satisfaction value `1 - UNSAT G`: a satisfiable graph has value `1`, and increasing `UNSAT`
decreases the value.

## Transformations as structures

The three Dinur transformations, **preprocessing** (Lemma 1.7), **graph powering**
(Lemma 1.6) and **composition / alphabet reduction** (Lemma 1.8), and the combined
**amplification** step (Theorem 1.5) are each a structure (`PreprocessContract`,
`PowerContract`, `ComposeContract`, `AmplificationContract`) consisting of a transformation with
its size and `UNSAT` bounds, required for every input graph. Instances are built in
`PCP.Dinur.MainStep.Assembly` and `PCP.Dinur.MainStep.LongCode`.

## Main results

* `mainStep_completeness`, `mainStep_soundness`: the composite `prep → power → compose`
  preserves satisfiability and has `UNSAT ≥ b3·b2·√t·min (b1·UNSAT G) (1/t)`.
* `mainStep_soundness_amplifies`: for `t` with `2 ≤ b1·b2·b3·√t` and `alpha = b3·b2/√t`, this
  lower bound is at least `min (2·UNSAT G) alpha`.
* `iterateAmplify_soundness`: `k` iterations of an amplification step with fixed vertex and
  alphabet types give `UNSAT ≥ min alpha (2^k·UNSAT G)`.
* `Theorem_1_2`, `Theorem_1_2_of_size_bound`: from `0 < UNSAT G₀` (or `1/size ≤ UNSAT G₀`)
  some number `k` of iterations reaches `UNSAT ≥ alpha` with size at most `C^k · size`, and
  preserves satisfiability.
* `Theorem_1_2_explicit`: the same with `1/size ≤ UNSAT G₀` and the explicit
  `k = ⌈log₂(alpha·size)⌉` (`amplifySchedule`).
-/

namespace PCP.Dinur
section

open ConstraintGraph

/-! ### The UNSAT gap problem -/

/-- Dinur's value problem on constraint graphs, as a `GapProblem`.

The objective is the *satisfaction* fraction `1 - UNSAT G`, so satisfiable graphs have
value `1` and gap amplification (which increases `UNSAT`) decreases the value, matching the
maximization convention of `PCP.GapProblem`. -/
noncomputable def unsatGapProblem (V S : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] :
    GapProblem where
  Instance := ConstraintGraph V S
  value := fun G => 1 - G.UNSAT

@[simp]
theorem unsatGapProblem_value (V S : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    (unsatGapProblem V S).value G = 1 - G.UNSAT := rfl

/-! ### The four transformation contracts -/

/--
**Amplification contract** (Dinur Theorem 1.5, the combined main step seen as a
single `UNSAT`-doubling transform).

A transform `ConstraintGraph V S → ConstraintGraph V' S'` together with, for every input graph:

* `size_blowup`: the size grows at most by the factor `C`;
* `completeness`: satisfiability (`UNSAT = 0`) is preserved;
* `soundness`: `UNSAT` is at least `min (2 * UNSAT G) alpha`, i.e. the gap doubles until it
  saturates at the constant `alpha`. -/
structure AmplificationContract (V S V' S' : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype V'] [DecidableEq V'] [Fintype S'] [DecidableEq S'] [Nonempty S']
    (C alpha : ℝ) where
  /-- The underlying graph transformation. -/
  transform : ConstraintGraph V S → ConstraintGraph V' S'
  /-- Linear size blowup by the factor `C`. -/
  size_blowup : ∀ G : ConstraintGraph V S,
    ((transform G).size : ℝ) ≤ C * (G.size : ℝ)
  /-- Satisfiability is preserved. -/
  completeness : ∀ G : ConstraintGraph V S, G.UNSAT = 0 → (transform G).UNSAT = 0
  /-- The gap at least doubles, up to the saturation constant `alpha`. -/
  soundness : ∀ G : ConstraintGraph V S,
    min (2 * G.UNSAT) alpha ≤ (transform G).UNSAT

/--
**Preprocessing contract** (Dinur Lemma 1.7).

A transformation `prep` with linear size blowup `cprep` that changes `UNSAT` by at most a
constant factor: `b1 * UNSAT G ≤ UNSAT (prep G) ≤ UNSAT G` for every graph `G`. In Dinur's
Lemma 1.7 the output is moreover `d`-regular with a spectral gap; that property is not a field
of this structure. -/
structure PreprocessContract (V S V' : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype V'] [DecidableEq V'] (b1 cprep : ℝ) where
  /-- The preprocessing transformation. -/
  prep : ConstraintGraph V S → ConstraintGraph V' S
  /-- Linear size blowup by `cprep`. -/
  size_linear : ∀ G : ConstraintGraph V S,
    ((prep G).size : ℝ) ≤ cprep * (G.size : ℝ)
  /-- `UNSAT` shrinks by at most the factor `b1`. -/
  unsat_lb : ∀ G : ConstraintGraph V S, b1 * G.UNSAT ≤ (prep G).UNSAT
  /-- Preprocessing does not increase `UNSAT`. -/
  unsat_ub : ∀ G : ConstraintGraph V S, (prep G).UNSAT ≤ G.UNSAT

/--
**Powering contract** (Dinur Lemma 1.6, graph powering to the power `t`).

A transformation `power` with linear size blowup `cpow` that preserves satisfiability and
amplifies `UNSAT` by a factor of order `√t` until it saturates near `1/t`:
`b2 * √t * min (UNSAT G) (1/t) ≤ UNSAT (power G)`. The bound is required for every graph on
`V`; Dinur's Lemma 1.6 proves it for `d`-regular graphs with a self-loop at every vertex and
second eigenvalue at most `λ`. -/
structure PowerContract (V S S2 : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype S2] [DecidableEq S2] [Nonempty S2] (b2 cpow : ℝ) (t : ℕ) where
  /-- The `t`-th power transformation. -/
  power : ConstraintGraph V S → ConstraintGraph V S2
  /-- Linear size blowup by `cpow`. -/
  size_linear : ∀ G : ConstraintGraph V S,
    ((power G).size : ℝ) ≤ cpow * (G.size : ℝ)
  /-- Satisfiability is preserved. -/
  completeness : ∀ G : ConstraintGraph V S, G.UNSAT = 0 → (power G).UNSAT = 0
  /-- The `√t` amplification bound, saturating at `1/t`. -/
  unsat_lb : ∀ G : ConstraintGraph V S,
    b2 * Real.sqrt t * min G.UNSAT (1 / t) ≤ (power G).UNSAT

/--
**Composition / alphabet-reduction contract** (Dinur Lemma 1.8).

A transformation `compose` to a constant-size alphabet `S0`, with linear size blowup `ccomp`,
changing `UNSAT` by at most a constant factor: `b3 * UNSAT G ≤ UNSAT (compose G) ≤ UNSAT G`. -/
structure ComposeContract (V S V' S0 : Type*)
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0] [Nonempty S0]
    (b3 ccomp : ℝ) where
  /-- The composition transformation. -/
  compose : ConstraintGraph V S → ConstraintGraph V' S0
  /-- Linear size blowup by `ccomp`. -/
  size_linear : ∀ G : ConstraintGraph V S,
    ((compose G).size : ℝ) ≤ ccomp * (G.size : ℝ)
  /-- `UNSAT` shrinks by at most the factor `b3`. -/
  unsat_lb : ∀ G : ConstraintGraph V S, b3 * G.UNSAT ≤ (compose G).UNSAT
  /-- Composition does not increase `UNSAT`. -/
  unsat_ub : ∀ G : ConstraintGraph V S, (compose G).UNSAT ≤ G.UNSAT

/-! ### The combined main step `prep → power → compose` -/

section MainStep

variable {V S V' V'' S2 S0 : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype V'] [DecidableEq V']
  [Fintype V''] [DecidableEq V'']
  [Fintype S2] [DecidableEq S2] [Nonempty S2]
  [Fintype S0] [DecidableEq S0] [Nonempty S0]
  {b1 cprep b2 cpow b3 ccomp : ℝ} {t : ℕ}

/-- One iteration of Dinur's main step (Section 1.4): preprocess, then raise to the power
`t`, then compose with the assignment tester to reduce the alphabet back. -/
def mainStep
    (P : PreprocessContract V S V' b1 cprep)
    (Pw : PowerContract V' S S2 b2 cpow t)
    (Cmp : ComposeContract V' S2 V'' S0 b3 ccomp) :
    ConstraintGraph V S → ConstraintGraph V'' S0 :=
  fun G => Cmp.compose (Pw.power (P.prep G))

/-- **Completeness of the main step.** If `G` is satisfiable (`UNSAT G = 0`), then so is
`mainStep P Pw Cmp G`: each stage's `UNSAT` is squeezed to `0` between its upper bound and
`UNSAT_nonneg`. -/
theorem mainStep_completeness
    (P : PreprocessContract V S V' b1 cprep)
    (Pw : PowerContract V' S S2 b2 cpow t)
    (Cmp : ComposeContract V' S2 V'' S0 b3 ccomp)
    (G : ConstraintGraph V S) (hG : G.UNSAT = 0) :
    (mainStep P Pw Cmp G).UNSAT = 0 := by
  -- prep G has UNSAT 0: between b1 * 0 = 0 and UNSAT G = 0
  have hprep : (P.prep G).UNSAT = 0 := by
    have hub := P.unsat_ub G
    rw [hG] at hub
    exact le_antisymm hub (ConstraintGraph.UNSAT_nonneg _)
  -- powering preserves satisfiability
  have hpow : (Pw.power (P.prep G)).UNSAT = 0 := Pw.completeness _ hprep
  -- compose G has UNSAT 0: between b3 * 0 = 0 and UNSAT (power ...) = 0
  have hub := Cmp.unsat_ub (Pw.power (P.prep G))
  rw [hpow] at hub
  exact le_antisymm hub (ConstraintGraph.UNSAT_nonneg _)

/-! ### Soundness: chaining the lower bounds -/

/-- For `0 ≤ b2`, the preprocessing lower bound passes through the powering bound:
`b2 * √t * min (b1 * UNSAT G) (1/t) ≤ b2 * √t * min (UNSAT (prep G)) (1/t)`. -/
theorem mainStep_power_min_le
    (P : PreprocessContract V S V' b1 cprep)
    (G : ConstraintGraph V S)
    (hb2 : 0 ≤ b2) :
    b2 * Real.sqrt t * min (b1 * G.UNSAT) (1 / t) ≤
      b2 * Real.sqrt t * min (P.prep G).UNSAT (1 / t) := by
  have hfac : 0 ≤ b2 * Real.sqrt t := mul_nonneg hb2 (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hfac
  exact min_le_min (P.unsat_lb G) (le_refl _)

/-- **Soundness of the main step (chained bound).** For `0 ≤ b2` and `0 ≤ b3`, the `UNSAT` of
`mainStep P Pw Cmp G` is at least `b3 * (b2 * √t * min (b1 * UNSAT G) (1/t))`. The choice of
`t` and `alpha` that turns this into `min (2 * UNSAT G) alpha` is
`mainStep_soundness_amplifies`. -/
theorem mainStep_soundness
    (P : PreprocessContract V S V' b1 cprep)
    (Pw : PowerContract V' S S2 b2 cpow t)
    (Cmp : ComposeContract V' S2 V'' S0 b3 ccomp)
    (G : ConstraintGraph V S)
    (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) :
    b3 * (b2 * Real.sqrt t * min (b1 * G.UNSAT) (1 / t)) ≤
      (mainStep P Pw Cmp G).UNSAT := by
  -- Composition lower bound.
  have hcmp : b3 * (Pw.power (P.prep G)).UNSAT ≤ (mainStep P Pw Cmp G).UNSAT :=
    Cmp.unsat_lb (Pw.power (P.prep G))
  -- Powering lower bound on `prep G`, scaled by `b3 ≥ 0`.
  have hpow : b3 * (b2 * Real.sqrt t * min (P.prep G).UNSAT (1 / t)) ≤
      b3 * (Pw.power (P.prep G)).UNSAT :=
    mul_le_mul_of_nonneg_left (Pw.unsat_lb (P.prep G)) hb3
  -- Preprocessing lower bound through the min, scaled by `b3 ≥ 0`.
  have hprep : b3 * (b2 * Real.sqrt t * min (b1 * G.UNSAT) (1 / t)) ≤
      b3 * (b2 * Real.sqrt t * min (P.prep G).UNSAT (1 / t)) :=
    mul_le_mul_of_nonneg_left (mainStep_power_min_le P G hb2) hb3
  exact le_trans hprep (le_trans hpow hcmp)

/--
**Parameter-arithmetic step.** If `t` is chosen with `2 ≤ b1 * b2 * b3 * √t` (`htchoice`;
e.g. `t = ⌈(2 / (b1 * b2 * b3))²⌉`) and `alpha = b3 * b2 / √t`, the chained lower bound from
`mainStep_soundness` becomes `min (2 * UNSAT G) alpha`, which is the soundness field of an
`AmplificationContract`. -/
theorem mainStep_soundness_amplifies
    (P : PreprocessContract V S V' b1 cprep)
    (Pw : PowerContract V' S S2 b2 cpow t)
    (Cmp : ComposeContract V' S2 V'' S0 b3 ccomp)
    (G : ConstraintGraph V S)
    (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (ht : 0 < t)
    (htchoice : 2 ≤ b1 * b2 * b3 * Real.sqrt t)
    (halpha : alpha = b3 * b2 / Real.sqrt t) :
    min (2 * G.UNSAT) alpha ≤ (mainStep P Pw Cmp G).UNSAT := by
  -- The chained bound is `min (b1 b2 b3 √t · u) (b2 b3 / √t)`; with `α = b2 b3 / √t`
  -- and `b1 b2 b3 √t ≥ 2` it dominates `min (2u, α)`. Reduce to `mainStep_soundness`.
  refine le_trans ?_ (mainStep_soundness P Pw Cmp G hb2 hb3)
  have hu : 0 ≤ G.UNSAT := ConstraintGraph.UNSAT_nonneg G
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htR
  rcases le_total (b1 * G.UNSAT) (1 / (t : ℝ)) with hcase | hcase
  · -- `min (b1·u) (1/t) = b1·u`: the bound is `(b1 b2 b3 √t)·u ≥ 2u ≥ min (2u, α)`.
    rw [min_eq_left hcase]
    have hrw : b3 * (b2 * Real.sqrt t * (b1 * G.UNSAT))
        = (b1 * b2 * b3 * Real.sqrt t) * G.UNSAT := by ring
    rw [hrw]
    calc min (2 * G.UNSAT) alpha ≤ 2 * G.UNSAT := min_le_left _ _
      _ ≤ (b1 * b2 * b3 * Real.sqrt t) * G.UNSAT :=
          mul_le_mul_of_nonneg_right htchoice hu
  · -- `min (b1·u) (1/t) = 1/t`: the bound equals `α`, so `min (2u, α) ≤ α`.
    rw [min_eq_right hcase]
    have hrw : b3 * (b2 * Real.sqrt t * (1 / (t : ℝ))) = alpha := by
      have hsq : Real.sqrt t * Real.sqrt t = (t : ℝ) := Real.mul_self_sqrt htR.le
      rw [halpha]
      field_simp
      linear_combination (b3 * b2) * hsq
    rw [hrw]
    exact min_le_right _ _

end MainStep

/-! ### Fixed-alphabet iterated amplification -/

section Iterate

variable {V S : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  {C alpha : ℝ}

/-- `n`-fold iteration of an amplification step whose vertex and alphabet types are fixed.

In Dinur's construction the vertex and alphabet types change at every step; the iteration over
a dependent sequence of types is in `PCP.Dinur.MainStep.DependentIteration`. -/
def iterateAmplify
    (A : AmplificationContract V S V S C alpha) (n : ℕ) :
    ConstraintGraph V S → ConstraintGraph V S :=
  (A.transform)^[n]

/-- Completeness is preserved under iterated amplification: a satisfiable graph stays
satisfiable after any number of amplification steps. -/
theorem iterateAmplify_completeness
    (A : AmplificationContract V S V S C alpha) (n : ℕ)
    (G : ConstraintGraph V S) (hG : G.UNSAT = 0) :
    (iterateAmplify A n G).UNSAT = 0 := by
  induction n with
  | zero => simpa [iterateAmplify] using hG
  | succ k ih =>
    rw [iterateAmplify, Function.iterate_succ_apply']
    exact A.completeness _ ih

/-! ### Soundness: the real-induction `2^k`-doubling lower bound -/

/-- **Per-step doubling lemma (real arithmetic).**

This is the inductive step of Dinur's iteration soundness.  If the value `y` after `k`
steps satisfies `min alpha x ≤ y` (the inductive hypothesis, with `x = 2^k · u`),
and the per-step amplification bound gives `min (2 * y) alpha ≤ z`, then the value `z`
after `k + 1` steps satisfies `min alpha (2 * x) ≤ z`. The hypothesis `0 ≤ alpha` gives
`alpha ≤ 2 * alpha`. -/
theorem amplify_doubling_step {alpha x y z : ℝ}
    (halpha : 0 ≤ alpha) (hIH : min alpha x ≤ y) (hstep : min (2 * y) alpha ≤ z) :
    min alpha (2 * x) ≤ z := by
  refine le_trans ?_ hstep
  -- `min (2 * alpha) (2 * x) = 2 * min alpha x ≤ 2 * y`.
  have h2y : min (2 * alpha) (2 * x) ≤ 2 * y := by
    have : 2 * min alpha x ≤ 2 * y := by linarith [hIH]
    calc min (2 * alpha) (2 * x) = 2 * min alpha x := by
            rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ 2 * y := this
  apply le_min
  · -- `min alpha (2 * x) ≤ 2 * y`
    refine le_trans ?_ h2y
    apply le_min
    · exact le_trans (min_le_left _ _) (by linarith [halpha] : alpha ≤ 2 * alpha)
    · exact min_le_right _ _
  · -- `min alpha (2 * x) ≤ alpha`
    exact min_le_left _ _

end Iterate

section IterateSoundness

variable {V S : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  {C alpha : ℝ}

/-- **Soundness of iterated amplification (the `2^k`-doubling lower bound).**

For `0 ≤ alpha`, after `k` amplification steps the `UNSAT` value is at least
`min alpha (2^k · UNSAT G)`: the gap doubles each step until it saturates at `alpha`.
Proved by induction on `k` using `amplify_doubling_step` and `A.soundness`. -/
theorem iterateAmplify_soundness
    (A : AmplificationContract V S V S C alpha) (halpha : 0 ≤ alpha) (k : ℕ)
    (G : ConstraintGraph V S) :
    min alpha (2 ^ k * G.UNSAT) ≤ (iterateAmplify A k G).UNSAT := by
  induction k with
  | zero =>
    -- `2^0 * UNSAT = UNSAT`, and `min alpha UNSAT ≤ UNSAT`.
    simp only [iterateAmplify, Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact min_le_right alpha G.UNSAT
  | succ k ih =>
    rw [iterateAmplify, Function.iterate_succ_apply']
    have hstep : min (2 * (iterateAmplify A k G).UNSAT) alpha ≤
        (A.transform (iterateAmplify A k G)).UNSAT := A.soundness _
    have hrw : (2 : ℝ) ^ (k + 1) * G.UNSAT = 2 * (2 ^ k * G.UNSAT) := by
      rw [pow_succ]; ring
    rw [hrw]
    exact amplify_doubling_step halpha ih hstep

/-- **Saturation form of soundness.** Once the number of steps `k` is large enough that
`alpha ≤ 2^k · UNSAT G` (e.g. `k = ⌈log₂ (alpha / UNSAT G)⌉` when `UNSAT G > 0`), the
iterated value reaches the absolute constant `alpha`. -/
theorem iterateAmplify_soundness_saturated
    (A : AmplificationContract V S V S C alpha) (halpha : 0 ≤ alpha) (k : ℕ)
    (G : ConstraintGraph V S) (hk : alpha ≤ 2 ^ k * G.UNSAT) :
    alpha ≤ (iterateAmplify A k G).UNSAT := by
  have h := iterateAmplify_soundness A halpha k G
  rwa [min_eq_left hk] at h

/-- **Size growth of iterated amplification.** With a per-step linear blowup factor `C ≥ 0`,
the size after `k` steps is at most `C^k · size G`. For constant `C` and `k = O(log size)`
this is `size G · C^{O(log size)} = poly(size G)`. -/
theorem iterateAmplify_size_le
    (A : AmplificationContract V S V S C alpha) (hC : 0 ≤ C) (k : ℕ)
    (G : ConstraintGraph V S) :
    ((iterateAmplify A k G).size : ℝ) ≤ C ^ k * (G.size : ℝ) := by
  induction k with
  | zero => simp [iterateAmplify]
  | succ k ih =>
    rw [iterateAmplify, Function.iterate_succ_apply']
    have hblow : ((A.transform (iterateAmplify A k G)).size : ℝ) ≤
        C * ((iterateAmplify A k G).size : ℝ) := A.size_blowup _
    calc ((A.transform (iterateAmplify A k G)).size : ℝ)
        ≤ C * ((iterateAmplify A k G).size : ℝ) := hblow
      _ ≤ C * (C ^ k * (G.size : ℝ)) := by
            exact mul_le_mul_of_nonneg_left ih hC
      _ = C ^ (k + 1) * (G.size : ℝ) := by rw [pow_succ]; ring

/-- **Existence of an amplifying step count.** For `0 < u` there is a step count `k` with
`alpha ≤ 2^k · u`, by the Archimedean property (`pow_unbounded_of_one_lt`). -/
theorem exists_amplify_steps {alpha u : ℝ} (hu : 0 < u) :
    ∃ k : ℕ, alpha ≤ 2 ^ k * u := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (alpha / u) (one_lt_two)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ hu] at hk
  linarith

/--
**Dinur's Theorem 1.2 (gap amplification to a constant), structural form.**

Given an amplification step `A` with fixed vertex and alphabet types (size factor `C ≥ 0`,
saturation constant `alpha ≥ 0`), for every instance `G₀` with `0 < UNSAT G₀` there exists `k`
such that `k` iterations of `A`

* (soundness) give `UNSAT ≥ alpha` on `G₀`;
* (size) multiply the size of `G₀` by at most `C^k`;
* (completeness) send every satisfiable graph to a satisfiable graph.

This is the combinatorial content of Theorem 1.2; NP-hardness of a constant-gap
constraint-graph problem in Frontier's encoding is `frontierBinaryCSPGap_npHard`. -/
theorem Theorem_1_2
    (A : AmplificationContract V S V S C alpha) (halpha : 0 ≤ alpha) (hC : 0 ≤ C)
    (G₀ : ConstraintGraph V S) (hG₀ : 0 < G₀.UNSAT) :
    ∃ k : ℕ,
      alpha ≤ (iterateAmplify A k G₀).UNSAT ∧
      ((iterateAmplify A k G₀).size : ℝ) ≤ C ^ k * (G₀.size : ℝ) ∧
      (∀ G : ConstraintGraph V S, G.UNSAT = 0 → (iterateAmplify A k G).UNSAT = 0) := by
  obtain ⟨k, hk⟩ := exists_amplify_steps (alpha := alpha) hG₀
  refine ⟨k, ?_, ?_, ?_⟩
  · exact iterateAmplify_soundness_saturated A halpha k G₀ hk
  · exact iterateAmplify_size_le A hC k G₀
  · intro G hG; exact iterateAmplify_completeness A k G hG

/--
**Theorem 1.2, `1/size` form.** The conclusion of `Theorem_1_2`, under Dinur's quantitative
hypothesis `1 / size G₀ ≤ UNSAT G₀` (an unsatisfiable instance violates at least one of its
`numEdges ≤ size` edges) and `0 < size G₀`. -/
theorem Theorem_1_2_of_size_bound
    (A : AmplificationContract V S V S C alpha) (halpha : 0 ≤ alpha) (hC : 0 ≤ C)
    (G₀ : ConstraintGraph V S)
    (hsize_pos : 0 < (G₀.size : ℝ))
    (hbase : (1 : ℝ) / (G₀.size : ℝ) ≤ G₀.UNSAT) :
    ∃ k : ℕ,
      alpha ≤ (iterateAmplify A k G₀).UNSAT ∧
      ((iterateAmplify A k G₀).size : ℝ) ≤ C ^ k * (G₀.size : ℝ) ∧
      (∀ G : ConstraintGraph V S, G.UNSAT = 0 → (iterateAmplify A k G).UNSAT = 0) := by
  have hG₀ : 0 < G₀.UNSAT :=
    lt_of_lt_of_le (by positivity) hbase
  exact Theorem_1_2 A halpha hC G₀ hG₀

/-! ### The explicit `k = O(log |G|)` amplification schedule

The existential `Theorem_1_2`/`Theorem_1_2_of_size_bound` only assert *some* step count works.
Dinur's schedule is explicit: `k = O(log |G|)`.  Since the base gap is
`UNSAT G₀ ≥ 1/size`, and each step doubles the gap, after `k` steps the gap is
`≥ 2^k / size`, which reaches the saturation constant `α` exactly once `2^k ≥ α·size`, i.e.
`k = ⌈log₂(α·size)⌉`.  We realize this with the **natural** upper-logarithm `Nat.clog 2`
(not a real logarithm): `Nat.clog 2 n` is by definition the least `k` with `n ≤ 2^k`
(`Nat.clog_le_iff_le_pow`, `Nat.le_pow_clog`), so feeding it `n = ⌈α·size⌉₊` gives the schedule. -/

/-- **The explicit Dinur amplification schedule** `k = ⌈log₂(α·size)⌉`, realized as the
natural upper-logarithm `Nat.clog 2 ⌈α·size⌉₊` — the least number of gap-doubling steps that
drives the `1/size` base gap up to the saturation constant `α`.  This is the paper's
`k = O(log |G|)`. -/
noncomputable def amplifySchedule (alpha : ℝ) (sz : ℕ) : ℕ :=
  Nat.clog 2 ⌈alpha * (sz : ℝ)⌉₊

/-- The schedule overshoots the saturation threshold: `α·size ≤ 2 ^ (amplifySchedule α size)`.
By `Nat.le_pow_clog` (`n ≤ 2 ^ Nat.clog 2 n`) at `n = ⌈α·size⌉₊`, and `Nat.le_ceil`. -/
theorem amplifySchedule_pow_ge (alpha : ℝ) (sz : ℕ) :
    alpha * (sz : ℝ) ≤ 2 ^ (amplifySchedule alpha sz) := by
  unfold amplifySchedule
  have hceil : (⌈alpha * (sz : ℝ)⌉₊ : ℕ) ≤ 2 ^ Nat.clog 2 ⌈alpha * (sz : ℝ)⌉₊ :=
    Nat.le_pow_clog (by norm_num) _
  calc alpha * (sz : ℝ)
      ≤ (⌈alpha * (sz : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((2 ^ Nat.clog 2 ⌈alpha * (sz : ℝ)⌉₊ : ℕ) : ℝ) := by exact_mod_cast hceil
    _ = (2 : ℝ) ^ Nat.clog 2 ⌈alpha * (sz : ℝ)⌉₊ := by push_cast; ring

/--
**Dinur's Theorem 1.2 with the explicit `k = O(log |G|)` schedule.**

Same conclusion as `Theorem_1_2_of_size_bound`, but the iteration count is given *explicitly*
by the paper's `k = ⌈log₂(α·size)⌉ = amplifySchedule α (size G₀)` (no existential).  From the
base gap `1/size ≤ UNSAT G₀`, `k` doublings give `2^k · UNSAT ≥ 2^k / size ≥ α`
(`amplifySchedule_pow_ge`: `2^k ≥ α·size`).  Soundness/size/completeness are then exactly
`iterateAmplify_soundness_saturated`/`_size_le`/`_completeness` at this explicit `k`. -/
theorem Theorem_1_2_explicit
    (A : AmplificationContract V S V S C alpha) (halpha : 0 ≤ alpha) (hC : 0 ≤ C)
    (G₀ : ConstraintGraph V S)
    (hsize_pos : 0 < (G₀.size : ℝ))
    (hbase : (1 : ℝ) / (G₀.size : ℝ) ≤ G₀.UNSAT) :
    alpha ≤ (iterateAmplify A (amplifySchedule alpha G₀.size) G₀).UNSAT ∧
      ((iterateAmplify A (amplifySchedule alpha G₀.size) G₀).size : ℝ)
        ≤ C ^ (amplifySchedule alpha G₀.size) * (G₀.size : ℝ) ∧
      (∀ G : ConstraintGraph V S, G.UNSAT = 0 →
        (iterateAmplify A (amplifySchedule alpha G₀.size) G).UNSAT = 0) := by
  set k := amplifySchedule alpha G₀.size with hk_def
  have hpow : alpha * (G₀.size : ℝ) ≤ 2 ^ k := amplifySchedule_pow_ge alpha G₀.size
  have hk : alpha ≤ 2 ^ k * G₀.UNSAT := by
    have hle : alpha ≤ 2 ^ k * (1 / (G₀.size : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hsize_pos]; linarith [hpow]
    calc alpha ≤ 2 ^ k * (1 / (G₀.size : ℝ)) := hle
      _ ≤ 2 ^ k * G₀.UNSAT := mul_le_mul_of_nonneg_left hbase (by positivity)
  exact ⟨iterateAmplify_soundness_saturated A halpha k G₀ hk,
    iterateAmplify_size_le A hC k G₀,
    fun G hG => iterateAmplify_completeness A k G hG⟩

end IterateSoundness

end
end PCP.Dinur
