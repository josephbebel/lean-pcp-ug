import PCP.Dinur.MainStep.Assembly
import PCP.Dinur.LongCode.AssignmentTesterConcrete

/-!
# Dinur main step with the concrete long-code tester

This file instantiates the composition step of the gap-amplification main step
(`gapAmplificationStep` in `PCP.Dinur.MainStep.Assembly`, for Dinur, *The PCP theorem by gap
amplification*) with the §7 long-code assignment tester `concreteLongCodeAssignmentTester`
of `PCP.Dinur.LongCode.AssignmentTesterConcrete`.  The preprocessing and powering steps
remain parameters (`PreprocessContract`, `PowerContract`).
-/

namespace PCP.Dinur
section

open ConstraintGraph
open LongCode

universe u v w z

variable {V : Type u} {S : Type v} {V' : Type w} {S0 : Type z}
variable [Fintype V] [DecidableEq V] [Nonempty V]
variable [Fintype S] [DecidableEq S] [Nonempty S]
variable [Fintype V'] [DecidableEq V']
variable [Fintype S0] [DecidableEq S0] [Nonempty S0]

namespace ConstraintGraph

/-- A fixed assignment tester gives a linear size bound for composition, with
constant `|V'| + edgeBound`. -/
theorem compose_size_le_linear_nat
    (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    (compose G P).size ≤ (Fintype.card V' + P.edgeBound) * G.size := by
  have hcompose : (compose G P).size ≤ Fintype.card V' + P.edgeBound * G.numEdges :=
    compose_size_le G P
  have hsize_pos : 1 ≤ G.size := by
    unfold ConstraintGraph.size
    have hV : 0 < Fintype.card V := Fintype.card_pos
    omega
  have hnum_le : G.numEdges ≤ G.size := by
    unfold ConstraintGraph.size ConstraintGraph.numEdges
    omega
  have hcard :
      Fintype.card V' ≤ Fintype.card V' * G.size := by
    nth_rewrite 1 [← Nat.mul_one (Fintype.card V')]
    exact Nat.mul_le_mul_left _ hsize_pos
  have hedge :
      P.edgeBound * G.numEdges ≤ P.edgeBound * G.size :=
    Nat.mul_le_mul_left _ hnum_le
  refine le_trans hcompose ?_
  calc Fintype.card V' + P.edgeBound * G.numEdges
      ≤ Fintype.card V' * G.size + P.edgeBound * G.size :=
        Nat.add_le_add hcard hedge
    _ = (Fintype.card V' + P.edgeBound) * G.size := by ring

/-- Real-valued form of `compose_size_le_linear_nat`, matching
`ComposeContract.size_linear`. -/
theorem compose_size_le_linear
    (G : ConstraintGraph V S) (P : AssignmentTester V S V' S0) :
    ((compose G P).size : ℝ) ≤
      ((Fintype.card V' + P.edgeBound : ℕ) : ℝ) * (G.size : ℝ) := by
  exact_mod_cast compose_size_le_linear_nat (V' := V') (S0 := S0) G P

end ConstraintGraph

namespace LongCode

variable {V : Type u} {S : Type v}
variable [Fintype V] [DecidableEq V] [Nonempty V]
variable [Fintype S] [DecidableEq S] [Nonempty S]

/-- The linear composition-size factor for the concrete §7 long-code tester on
the fixed source type `(V, S)`. -/
noncomputable def concreteLongCodeComposeFactor : ℝ :=
  ((Fintype.card (GVar V S) +
      (concreteLongCodeAssignmentTester (V := V) (S := S)).edgeBound : ℕ) : ℝ)

/-- The concrete long-code tester as a `ComposeContract`: composition with
`concreteLongCodeAssignmentTester`, with soundness factor its `beta` and size factor
`concreteLongCodeComposeFactor`. -/
noncomputable def concreteLongCodeComposeContract :
    ComposeContract V S (GVar V S) (Fin 8)
      (concreteLongCodeAssignmentTester (V := V) (S := S)).beta
      (concreteLongCodeComposeFactor (V := V) (S := S)) :=
  composeContractOfTester
    (P := concreteLongCodeAssignmentTester (V := V) (S := S))
    (ccomp := concreteLongCodeComposeFactor (V := V) (S := S))
    (fun G => by
      unfold concreteLongCodeComposeFactor
      exact compose_size_le_linear
        (V' := GVar V S) (S0 := Fin 8)
        G (concreteLongCodeAssignmentTester (V := V) (S := S)))

end LongCode

section ConcreteMainStep

variable {V S Vp S2 : Type*}
variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
variable [Fintype Vp] [DecidableEq Vp] [Nonempty Vp]
variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

/--
Dinur's one-step gap amplification with the concrete §7 long-code composition
step: given preprocessing and powering structures `P`, `Pw` and the parameter conditions
(`0 ≤ cpow`, `0 ≤ b2`, `0 < t`, `2 ≤ b1 · b2 · β · √t` and `alpha = β · b2 / √t`, where `β`
is the tester's soundness factor), the composed transform is an `AmplificationContract`.
-/
noncomputable def gapAmplificationStepConcreteLongCode
    {b1 cprep b2 cpow alpha : ℝ} {t : ℕ}
    (P : PreprocessContract V S Vp b1 cprep)
    (Pw : PowerContract Vp S S2 b2 cpow t)
    (hcpow : 0 ≤ cpow) (hb2 : 0 ≤ b2) (ht : 0 < t)
    (htchoice : 2 ≤ b1 * b2 *
      (concreteLongCodeAssignmentTester (V := Vp) (S := S2)).beta * Real.sqrt t)
    (halpha : alpha =
      (concreteLongCodeAssignmentTester (V := Vp) (S := S2)).beta * b2 / Real.sqrt t) :
    AmplificationContract V S (GVar Vp S2) (Fin 8)
      (concreteLongCodeComposeFactor (V := Vp) (S := S2) * cpow * cprep) alpha :=
  gapAmplificationStep
    P Pw (concreteLongCodeComposeContract (V := Vp) (S := S2))
    hcpow
    (by unfold concreteLongCodeComposeFactor; positivity)
    hb2
    (le_of_lt (concreteLongCodeAssignmentTester (V := Vp) (S := S2)).beta_pos)
    ht htchoice halpha

end ConcreteMainStep

end
end PCP.Dinur
