import PCP.DHK.HadLR.ListDecoding
import PCP.LinearAlgebra.LinearFunctionalAgreement

/-!
# Had-LR conditioned linear agreement

Proposition 11.0.4 of Moshkovitz–Raz (MR) uses that a fixed Had-LR local linear answer and a
different restriction in the list agree on only a small fraction of outgoing edge parameters.
The edge sampler conditions the distinguished scalar coordinate `α` to be nonzero, so this file
derives the conditioned bound `2 / |F|` from the bound `1 / |F|` for distinct linear functionals
on the full parameter space, paying `1 / |F|` for the conditioning. It then proves the
list-decoding bound of MR's Propositions 11.0.3 and 11.0.4 with this collision bound
(`eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_linearCandidateBudget`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability PCP.HadLintest

variable {F : Type*} {k : ℕ}

section EdgeFullParameter

variable [Field F]

/--
A Had-LR outgoing-edge parameter viewed as a full linear-test parameter `(α, (t, β))` with
`α ≠ 0`.

Unlike `hadLRLinTestNonzeroOfEdgeParam`, the coefficient block is the edge coefficient block
itself, not divided by `α`.
-/
def hadLREdgeParamAsFullNonzero
    (p : HadLREdgeParam F k) :
    {q : HadLRLinTestParam F k // q.alpha ≠ 0} :=
  ⟨⟨p.alpha, (p.coeff, p.beta)⟩, p.alpha_ne_zero⟩

/-- The inverse of `hadLREdgeParamAsFullNonzero`. -/
def hadLREdgeParamOfFullNonzero
    (q : {q : HadLRLinTestParam F k // q.alpha ≠ 0}) :
    HadLREdgeParam F k :=
  ⟨q.1.coeff, (⟨q.1.alpha, q.2⟩, q.1.beta)⟩

/-- The bijection between Had-LR edge parameters and full parameters with `α ≠ 0`. -/
def hadLREdgeParamFullNonzeroEquiv :
    HadLREdgeParam F k ≃ {q : HadLRLinTestParam F k // q.alpha ≠ 0} where
  toFun := hadLREdgeParamAsFullNonzero
  invFun := hadLREdgeParamOfFullNonzero
  left_inv p := by
    rcases p with ⟨t, ab⟩
    rcases ab with ⟨α, β⟩
    rcases α with ⟨α, hα⟩
    ext j <;>
      simp [hadLREdgeParamAsFullNonzero, hadLREdgeParamOfFullNonzero,
        HadLRLinTestParam.alpha, HadLRLinTestParam.coeff, HadLRLinTestParam.beta,
        HadLREdgeParam.alpha, HadLREdgeParam.coeff, HadLREdgeParam.beta]

  right_inv q := by
    rcases q with ⟨q, hq⟩
    rcases q with ⟨α, tb⟩
    rcases tb with ⟨t, β⟩
    ext j <;>
      simp [hadLREdgeParamAsFullNonzero, hadLREdgeParamOfFullNonzero,
        HadLRLinTestParam.alpha, HadLRLinTestParam.coeff, HadLRLinTestParam.beta,
        HadLREdgeParam.alpha, HadLREdgeParam.coeff, HadLREdgeParam.beta]

/--
For any event `E` of the full parameter, its probability under the edge sampler (through
`hadLREdgeParamAsFullNonzero`) equals its probability under the uniform full parameter
conditioned on `α ≠ 0`.
-/
theorem eventProb_hadLREdgeParamAsFull_eq_nonzero
    [Fintype F] [DecidableEq F]
    (E : HadLRLinTestParam F k → Prop) :
    eventProb (fun p : HadLREdgeParam F k =>
      E (hadLREdgeParamAsFullNonzero p).1) =
        eventProb (fun q : {q : HadLRLinTestParam F k // q.alpha ≠ 0} =>
          E q.1) := by
  exact eventProb_equiv
    (hadLREdgeParamFullNonzeroEquiv (F := F) (k := k))
    (fun p : HadLREdgeParam F k => E (hadLREdgeParamAsFullNonzero p).1)
    (fun q : {q : HadLRLinTestParam F k // q.alpha ≠ 0} => E q.1)
    (by
      intro p
      rfl)

/--
For any event `E` of the full parameter, its probability under the edge sampler is at most its
probability under the uniform full parameter plus `1 / |F|`, the mass of `α = 0`.
-/
theorem eventProb_hadLREdgeParamAsFull_le_full_add_inv_card
    [Fintype F] [DecidableEq F]
    (E : HadLRLinTestParam F k → Prop) :
    eventProb (fun p : HadLREdgeParam F k =>
      E (hadLREdgeParamAsFullNonzero p).1) ≤
        eventProb E + 1 / (Fintype.card F : ℝ) := by
  rw [eventProb_hadLREdgeParamAsFull_eq_nonzero (F := F) (k := k) E]
  exact eventProb_hadLRLinTestParam_nonzero_le_full_add_inv_card
    (F := F) (k := k) E

/--
Two distinct linear functionals `g ≠ h` on the full parameter space agree at the edge parameter
with probability at most `2 / |F|`: `1 / |F|` over the full parameter space, plus `1 / |F|` for
conditioning on `α ≠ 0`.
-/
theorem eventProb_hadLREdgeParamAsFull_linearAgreement_le_two_div_card
    [Fintype F] [DecidableEq F]
    (g h : HadLRLinTestParam F k →ₗ[F] F) (hgh : g ≠ h) :
    eventProb (fun p : HadLREdgeParam F k =>
      g (hadLREdgeParamAsFullNonzero p).1 =
        h (hadLREdgeParamAsFullNonzero p).1) ≤
          2 / (Fintype.card F : ℝ) := by
  have hconditioned :=
    eventProb_hadLREdgeParamAsFull_le_full_add_inv_card
      (F := F) (k := k)
      (fun q : HadLRLinTestParam F k => g q = h q)
  have hfull :=
    linearMap_agreement_eventProb_le
      (K := F) (V := HadLRLinTestParam F k) (g := g) (h := h) hgh
  have htwo :
      1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) =
        2 / (Fintype.card F : ℝ) := by
    ring
  nlinarith

/--
MR Proposition 11.0.4 for a fixed left vertex: if every satisfied inside-list edge makes the
left answer agree with some `candidateLinear c`, `c ∈ Good`, each such candidate is distinct from
the left answer as a linear functional, `|Good| ≤ L`, and `L · (2/|F|) ≤ C · δ`, then the
probability that an edge is satisfied and inside the list is at most `C · δ`.
-/
theorem eventProb_hadLREdge_insideListSatisfied_linear_le_budget
    [Fintype F] [DecidableEq F]
    {Candidate : Type*} [Fintype Candidate] [DecidableEq Candidate]
    (Good : Finset Candidate)
    (leftLinear : HadLRLinTestParam F k →ₗ[F] F)
    (candidateLinear : Candidate → HadLRLinTestParam F k →ₗ[F] F)
    (Satisfied InsideList : HadLREdgeParam F k → Prop)
    {L C δ : ℝ}
    (hread : ∀ p : HadLREdgeParam F k, Satisfied p → InsideList p →
      ∃ c : Candidate, c ∈ Good ∧
        leftLinear (hadLREdgeParamAsFullNonzero p).1 =
          candidateLinear c (hadLREdgeParamAsFullNonzero p).1)
    (hdistinct : ∀ c : Candidate, c ∈ Good → leftLinear ≠ candidateLinear c)
    (hcard : (Good.card : ℝ) ≤ L)
    (hbudget : L * (2 / (Fintype.card F : ℝ)) ≤ C * δ) :
    eventProb (fun p : HadLREdgeParam F k => Satisfied p ∧ InsideList p) ≤
        C * δ := by
  have hη_nonneg : 0 ≤ 2 / (Fintype.card F : ℝ) := by positivity
  refine eventProb_hadLREdge_insideListSatisfied_le_budget
    (F := F) (k := k) Good
    (fun p : HadLREdgeParam F k => leftLinear (hadLREdgeParamAsFullNonzero p).1)
    (fun c p => candidateLinear c (hadLREdgeParamAsFullNonzero p).1)
    Satisfied InsideList
    (η := 2 / (Fintype.card F : ℝ)) (L := L) (C := C) (δ := δ)
    hη_nonneg hread ?_ hcard hbudget
  intro c hc
  exact eventProb_hadLREdgeParamAsFull_linearAgreement_le_two_div_card
    (F := F) (k := k) leftLinear (candidateLinear c) (hdistinct c hc)

/--
Had-LR list decoding for a uniform left vertex and outgoing edge: if satisfied edges with right
value outside the list have probability at most `δOutside` (Proposition 11.0.3), and the
hypotheses of the fixed-left Proposition 11.0.4 bound hold at every left vertex, then the
probability that an edge is satisfied and `LeftOutside` holds is at most
`δOutside + C · δInside`.
-/
theorem eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_linearCandidateBudget
    {Left Candidate : Type*}
    [Fintype F] [DecidableEq F]
    [Fintype Left] [Nonempty Left]
    [Fintype Candidate] [DecidableEq Candidate]
    (Good : Left → Finset Candidate)
    (leftLinear : Left → HadLRLinTestParam F k →ₗ[F] F)
    (candidateLinear : Left → Candidate → HadLRLinTestParam F k →ₗ[F] F)
    (Satisfied LeftOutside RightInside :
      Left × HadLREdgeParam F k → Prop)
    {L C δOutside δInside : ℝ}
    (houtside :
      eventProb (fun sample : Left × HadLREdgeParam F k =>
        Satisfied sample ∧ ¬ RightInside sample) ≤ δOutside)
    (hread :
      ∀ (a : Left) (p : HadLREdgeParam F k),
        Satisfied (a, p) → LeftOutside (a, p) → RightInside (a, p) →
          ∃ c : Candidate, c ∈ Good a ∧
            leftLinear a (hadLREdgeParamAsFullNonzero p).1 =
              candidateLinear a c (hadLREdgeParamAsFullNonzero p).1)
    (hdistinct :
      ∀ (a : Left) (c : Candidate), c ∈ Good a →
        leftLinear a ≠ candidateLinear a c)
    (hcard : ∀ a : Left, ((Good a).card : ℝ) ≤ L)
    (hbudget : L * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb (fun sample : Left × HadLREdgeParam F k =>
      Satisfied sample ∧ LeftOutside sample) ≤ δOutside + C * δInside := by
  refine eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_inside
    (F := F) (Left := Left) (k := k)
    Satisfied LeftOutside (fun sample => ¬ RightInside sample) houtside ?_
  intro a
  have hfixed :=
    eventProb_hadLREdge_insideListSatisfied_linear_le_budget
      (F := F) (k := k) (Good a) (leftLinear a) (candidateLinear a)
      (fun p : HadLREdgeParam F k => Satisfied (a, p) ∧ LeftOutside (a, p))
      (fun p : HadLREdgeParam F k => RightInside (a, p))
      (L := L) (C := C) (δ := δInside)
      (by
        intro p hp hright
        exact hread a p hp.1 hp.2 hright)
      (by
        intro c hc
        exact hdistinct a c hc)
      (hcard a) hbudget
  have hmono :
      eventProb (fun p : HadLREdgeParam F k =>
        Satisfied (a, p) ∧ LeftOutside (a, p) ∧ ¬ ¬ RightInside (a, p)) ≤
          eventProb (fun p : HadLREdgeParam F k =>
            (Satisfied (a, p) ∧ LeftOutside (a, p)) ∧ RightInside (a, p)) := by
    apply eventProb_mono
    intro p hp
    have hright : RightInside (a, p) := by
      by_contra hnot
      exact hp.2.2 hnot
    exact ⟨⟨hp.1, hp.2.1⟩, hright⟩
  exact le_trans hmono hfixed

end EdgeFullParameter

end HadLintest

end

end PCP.DHK
