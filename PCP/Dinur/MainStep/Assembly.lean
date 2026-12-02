import PCP.Dinur.GapReduction
import PCP.Dinur.Powering.Basic
import PCP.Dinur.Powering.UniformSum
import PCP.Dinur.Preprocess.Expander
import PCP.Dinur.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Assembling Dinur's gap-amplification main step

This file turns the three constructions of Dinur, *The PCP theorem by gap amplification*,

* graph powering (`PoweringData.power` in `PCP.Dinur.Powering.Basic`, Lemma 1.6),
* expander preprocessing (`prep2` in `PCP.Dinur.Preprocess.Expander`, Lemma 1.7),
* alphabet reduction by composition (`compose` in `PCP.Dinur.Composition`, Lemma 1.8),

into instances of the abstract structures `PowerContract`, `PreprocessContract` and
`ComposeContract` of `PCP.Dinur.GapReduction` (each records a transform of constraint graphs
together with its size bound and its `UNSAT` bounds), and composes them with `mainStep` to
obtain an `AmplificationContract` in the form of Theorem 1.5 (`gapAmplificationStep`).

## Scope

The construction- and `UNSAT`-level guarantees come from
`UNSAT_power_eq_zero_of_unsat_eq_zero`, `prep2_completeness`, `prep2_soundness`,
`compose_completeness`, `compose_unsat_lb`, `compose_unsat_ub`.  The builder
`powerContractOfData` takes the powering soundness bound as an explicit hypothesis `hunsat`
and uses a constant transform, so it is not the per-instance powering transform of
Dinur's main theorem.  The powering amplification theorem for the self-looped weighted
power is `PoweringData.lazy_UNSAT_selfLoopPower_ge_amplified`; its finite uniform graph
realization is `PoweringData.selfLoopPower`, with `UNSAT_selfLoopPower_eq_selfLoopUNSAT`.
This file does not construct a per-instance powering transform as a `PowerContract`
(building the `PoweringData` from each preprocessed graph, with the size bound for
`selfLoopPower`).

The structures carry a `size_linear`/`size_blowup` field of the
linear form `size (transform G) ≤ C · size G`.  The construction files prove size
bounds in the forms `numEdges (transform G) ≤ …` and `size = …`; the
`C · size` form is a separate arithmetic fact about the specific
construction parameters, so each builder below takes the linear size bound as an
explicit hypothesis.
-/

namespace PCP.Dinur
section

open ConstraintGraph

/-! ### A `PowerContract` from a `PoweringData` -/

section PowerBuilder

variable {V S : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/-- A `PowerContract` (the graph-powering transform, Dinur Lemma 1.6) built from a
`PoweringData P` at power `t`.

The transform is the constant map `_ ↦ P.power t`: `PoweringData` already carries the
per-pair constraint `rel`, so the input graph enters only through the hypotheses.

* `size_linear` is the hypothesis `hsize` (the `cpow · size` form;
  the powering files prove only the `numEdges`/`size` counts);
* `completeness` is `UNSAT_power_eq_zero_of_unsat_eq_zero` applied to the
  satisfying assignment `σ` of the `rel`-CSP (the hypothesis `hsat`);
* `unsat_lb` is the hypothesis `hunsat`: the amplification bound with the fixed factor `b2`
  for every input graph `G`.

The mixing hypothesis `_hmix` is not used by the construction.  Since `hsat` makes
`UNSAT (P.power t) = 0`, the hypothesis `hunsat` forces
`b2 · √t · min (UNSAT G) (1/t) ≤ 0` for every `G`.  Dinur's main theorem needs instead a
per-instance powering transform built from the preprocessed graph itself, such as the
finite self-looped power `PoweringData.selfLoopPower`. -/
noncomputable def powerContractOfData
    (P : PoweringData V S) (t : ℕ) (b2 cpow : ℝ) (lam : ℝ)
    (hsize : ∀ G : ConstraintGraph V S,
      ((P.power t).size : ℝ) ≤ cpow * (G.size : ℝ))
    (σ : Assignment V S)
    (hsat : ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y)
    (_hmix : ∀ G : ConstraintGraph V S, ExpanderMixing G P.d lam)
    (hunsat : ∀ G : ConstraintGraph V S,
      b2 * Real.sqrt t * min G.UNSAT (1 / t) ≤ (P.power t).UNSAT) :
    PowerContract V S (P.BallAlphabet t) b2 cpow t where
  power := fun _ => P.power t
  size_linear := hsize
  completeness := fun _ _ => PoweringData.UNSAT_power_eq_zero_of_unsat_eq_zero P t σ hsat
  unsat_lb := hunsat

end PowerBuilder

/-! ### A `PreprocessContract` from `prep2` -/

section PreprocessBuilder

variable {V S : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/-- A `PreprocessContract` (Dinur Lemma 1.7) built from the expander-dilution
construction `prep2 G X`.

* `size_linear` is the hypothesis `hsize`;
* `unsat_ub` is `prep2_completeness` (`UNSAT (prep2 G X) ≤ UNSAT G`);
* `unsat_lb`: the edge-dilution bound `prep2_soundness` gives the
  edge-count-ratio lower bound `(|E| / |E'|) · UNSAT G ≤ UNSAT (prep2 G X)`.  The
  structure asks for a uniform factor `b1 · UNSAT G ≤ …`, which follows from the
  hypothesis `hratio` (`b1 ≤ |E|/|E'|` for every `G`) and `UNSAT_nonneg`.

The expander edge data is supplied as a family `Xf G`, one expander edge set per
base graph. -/
noncomputable def preprocessContractOfPrep2
    {d0' : ℕ} (Xf : ConstraintGraph V S → ExpanderEdges V S d0')
    (b1 cprep : ℝ)
    (hsize : ∀ G : ConstraintGraph V S,
      (((prep2 G (Xf G)).size : ℝ)) ≤ cprep * (G.size : ℝ))
    (hratio : ∀ G : ConstraintGraph V S,
      b1 ≤ (G.numEdges : ℝ) / ((prep2 G (Xf G)).numEdges : ℝ)) :
    PreprocessContract V S V b1 cprep where
  prep := fun G => prep2 G (Xf G)
  size_linear := hsize
  unsat_lb := fun G => by
    have hsound : (G.numEdges : ℝ) / ((prep2 G (Xf G)).numEdges : ℝ) * G.UNSAT ≤
        (prep2 G (Xf G)).UNSAT := prep2_soundness G (Xf G)
    refine le_trans ?_ hsound
    exact mul_le_mul_of_nonneg_right (hratio G) (UNSAT_nonneg G)
  unsat_ub := fun G => prep2_completeness G (Xf G)

end PreprocessBuilder

/-! ### A `ComposeContract` from `compose` (an `AssignmentTester`) -/

section ComposeBuilder

variable {V S V' S0 : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0] [Nonempty S0]

/-- A `ComposeContract` (Dinur Lemma 1.8) built from an `AssignmentTester P`.

* `size_linear` is the hypothesis `hsize`;
* `unsat_lb` is the tester's `compose_unsat_lb` (`P.beta · UNSAT G ≤ …`);
* `unsat_ub` is the tester's `compose_unsat_ub` (`UNSAT (compose G P) ≤ UNSAT G`).

The soundness factor `b3` is the tester's `P.beta`. -/
noncomputable def composeContractOfTester
    (P : AssignmentTester V S V' S0) (ccomp : ℝ)
    (hsize : ∀ G : ConstraintGraph V S,
      ((compose G P).size : ℝ) ≤ ccomp * (G.size : ℝ)) :
    ComposeContract V S V' S0 P.beta ccomp where
  compose := fun G => compose G P
  size_linear := hsize
  unsat_lb := fun G => compose_unsat_lb G P
  unsat_ub := fun G => compose_unsat_ub G P

end ComposeBuilder

/-! ### Assembling the amplification step

The three structures are composed by `mainStep` into an `AmplificationContract`.
The vertex and alphabet types are generic; the composition step may introduce
a new gadget vertex type `V''`, as the long-code tester does. -/

section Assemble

variable {V S V' V'' S2 S0 : Type*}
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype V'] [DecidableEq V']
  [Fintype V''] [DecidableEq V'']
  [Fintype S2] [DecidableEq S2] [Nonempty S2]
  [Fintype S0] [DecidableEq S0] [Nonempty S0]

/-- The size blowup of the composed transform `compose ∘ power ∘ prep`:
`size (mainStep G) ≤ (ccomp · cpow · cprep) · size G`, assuming `0 ≤ cpow` and
`0 ≤ ccomp`.  It chains the three `size_linear` bounds. -/
theorem mainStep_size_blowup
    {b1 cprep b2 cpow b3 ccomp : ℝ} {t : ℕ}
    (P : PreprocessContract V S V' b1 cprep)
    (Pw : PowerContract V' S S2 b2 cpow t)
    (Cmp : ComposeContract V' S2 V'' S0 b3 ccomp)
    (hcpow : 0 ≤ cpow) (hccomp : 0 ≤ ccomp)
    (G : ConstraintGraph V S) :
    ((mainStep P Pw Cmp G).size : ℝ) ≤ (ccomp * cpow * cprep) * (G.size : ℝ) := by
  -- size (prep G) ≤ cprep · size G
  have h1 : ((P.prep G).size : ℝ) ≤ cprep * (G.size : ℝ) := P.size_linear G
  -- size (power (prep G)) ≤ cpow · size (prep G)
  have h2 : ((Pw.power (P.prep G)).size : ℝ) ≤ cpow * ((P.prep G).size : ℝ) :=
    Pw.size_linear (P.prep G)
  -- size (compose (power (prep G))) ≤ ccomp · size (power (prep G))
  have h3 : ((Cmp.compose (Pw.power (P.prep G))).size : ℝ) ≤
      ccomp * ((Pw.power (P.prep G)).size : ℝ) := Cmp.size_linear _
  -- `ccomp · (cpow · (cprep · size)) = (ccomp · cpow · cprep) · size`
  have hsizeG : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
  calc ((mainStep P Pw Cmp G).size : ℝ)
      = ((Cmp.compose (Pw.power (P.prep G))).size : ℝ) := by rw [mainStep]
    _ ≤ ccomp * ((Pw.power (P.prep G)).size : ℝ) := h3
    _ ≤ ccomp * (cpow * ((P.prep G).size : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hccomp
    _ ≤ ccomp * (cpow * (cprep * (G.size : ℝ))) := by
        gcongr
    _ = (ccomp * cpow * cprep) * (G.size : ℝ) := by ring

/-- **The assembled gap-amplification step (in the form of Dinur Theorem 1.5).**

Given the three structures (preprocess, power, compose) and the parameter conditions
`0 ≤ cpow`, `0 ≤ ccomp`, `0 ≤ b2`, `0 ≤ b3`, `0 < t`, `mainStep` is an
`AmplificationContract` with linear size blowup `C = ccomp · cpow · cprep` and the saturating
doubling soundness `min (2 · UNSAT G) alpha ≤ UNSAT (transform G)`.

* `size_blowup` is `mainStep_size_blowup`;
* `completeness` is `mainStep_completeness`;
* `soundness` is `mainStep_soundness_amplifies`, using
  `htchoice : 2 ≤ b1·b2·b3·√t` and `halpha : alpha = b3·b2/√t`. -/
noncomputable def gapAmplificationStep
    {b1 cprep b2 cpow b3 ccomp alpha : ℝ} {t : ℕ}
    (P : PreprocessContract V S V' b1 cprep)
    (Pw : PowerContract V' S S2 b2 cpow t)
    (Cmp : ComposeContract V' S2 V'' S0 b3 ccomp)
    (hcpow : 0 ≤ cpow) (hccomp : 0 ≤ ccomp)
    (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (ht : 0 < t)
    (htchoice : 2 ≤ b1 * b2 * b3 * Real.sqrt t)
    (halpha : alpha = b3 * b2 / Real.sqrt t) :
    AmplificationContract V S V'' S0 (ccomp * cpow * cprep) alpha where
  transform := mainStep P Pw Cmp
  size_blowup := fun G =>
    mainStep_size_blowup P Pw Cmp hcpow hccomp G
  completeness := fun G hG =>
    mainStep_completeness P Pw Cmp G hG
  soundness := fun G =>
    mainStep_soundness_amplifies P Pw Cmp G hb2 hb3 ht htchoice halpha

end Assemble

end
end PCP.Dinur
