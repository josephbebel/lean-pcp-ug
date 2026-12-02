import PCP.DHK.HadLintest.PlaneBLR

/-!
# Had-LR change of variables

This file formalizes the algebraic part of Moshkovitz–Raz (MR) Proposition 11.0.3, used in
the proof of the subspace-vs-point linearity test (DHK Lemma 6.11): after
conditioning the LinTest scalar `α` to be nonzero, the map `t'_j = α t_j`, `t'_{k+1} = α`,
`t'_{k+2} = β` is a bijection onto the Had-LR outgoing-edge parameter distribution. It also
proves the finite list-counting step of MR Proposition 11.0.4.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m k : ℕ}

section Parameters

variable [Field F]

/-- Raw LinTest parameters: scalar `α`, shift coefficients `t`, and scalar `β`. -/
abbrev HadLRLinTestParam (F : Type*) (k : ℕ) := F × ((Fin k → F) × F)

/-- Had-LR edge parameters: coefficients, a nonzero scalar, and the final scalar. -/
abbrev HadLREdgeParam (F : Type*) [Zero F] (k : ℕ) :=
  (Fin k → F) × ({α : F // α ≠ 0} × F)

/-- The scalar `α` of a LinTest parameter. -/
def HadLRLinTestParam.alpha (p : HadLRLinTestParam F k) : F := p.1

/-- The shift coefficients `t` of a LinTest parameter. -/
def HadLRLinTestParam.coeff (p : HadLRLinTestParam F k) : Fin k → F := p.2.1

/-- The scalar `β` of a LinTest parameter. -/
def HadLRLinTestParam.beta (p : HadLRLinTestParam F k) : F := p.2.2

/-- The coefficients `t'` of a Had-LR edge parameter. -/
def HadLREdgeParam.coeff (p : HadLREdgeParam F k) : Fin k → F := p.1

/-- The nonzero scalar `α` of a Had-LR edge parameter. -/
def HadLREdgeParam.alpha (p : HadLREdgeParam F k) : F := p.2.1.1

theorem HadLREdgeParam.alpha_ne_zero (p : HadLREdgeParam F k) :
    HadLREdgeParam.alpha p ≠ 0 := p.2.1.2

/-- The final scalar `β` of a Had-LR edge parameter. -/
def HadLREdgeParam.beta (p : HadLREdgeParam F k) : F := p.2.2

/-- The shifted LinTest query `α (z + Σ t_j x_j) + β y`. -/
def hadLRShiftedLinTestQuery
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLRLinTestParam F k) : HadAmbient F m :=
  p.alpha • (z + ∑ j : Fin k, p.coeff j • x j) + p.beta • y

/-- The Had-LR edge query `Σ t'_j x_j + α z + β y`. -/
def hadLREdgeQuery
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) : HadAmbient F m :=
  (∑ j : Fin k, p.coeff j • x j) + p.alpha • z + p.beta • y

/-- Convert a nonzero LinTest parameter sample to a Had-LR edge parameter. -/
def hadLREdgeParamOfLinTestNonzero
    (p : {p : HadLRLinTestParam F k // p.alpha ≠ 0}) :
    HadLREdgeParam F k :=
  ⟨fun j => p.1.alpha * p.1.coeff j, (⟨p.1.alpha, p.2⟩, p.1.beta)⟩

/-- Convert a Had-LR edge parameter back to a nonzero LinTest parameter. -/
def hadLRLinTestNonzeroOfEdgeParam
    (p : HadLREdgeParam F k) :
    {p : HadLRLinTestParam F k // p.alpha ≠ 0} :=
  ⟨⟨p.alpha, (fun j => p.alpha⁻¹ * p.coeff j, p.beta)⟩, p.alpha_ne_zero⟩

/-- The nonzero LinTest-to-Had-LR parameter change is a bijection. -/
def hadLRLinTestNonzeroEquivEdgeParam :
    {p : HadLRLinTestParam F k // p.alpha ≠ 0} ≃ HadLREdgeParam F k where
  toFun := hadLREdgeParamOfLinTestNonzero
  invFun := hadLRLinTestNonzeroOfEdgeParam
  left_inv p := by
    rcases p with ⟨p, hp⟩
    rcases p with ⟨α, tb⟩
    rcases tb with ⟨t, β⟩
    ext j <;>
      simp [hadLREdgeParamOfLinTestNonzero, hadLRLinTestNonzeroOfEdgeParam,
      HadLRLinTestParam.alpha, HadLRLinTestParam.coeff, HadLRLinTestParam.beta,
      HadLREdgeParam.alpha, HadLREdgeParam.coeff, HadLREdgeParam.beta]
    have hα : α ≠ 0 := by simpa [HadLRLinTestParam.alpha] using hp
    field_simp [hα]
  right_inv p := by
    rcases p with ⟨t, ab⟩
    rcases ab with ⟨α, β⟩
    rcases α with ⟨α, hα⟩
    ext j <;>
      simp [hadLREdgeParamOfLinTestNonzero, hadLRLinTestNonzeroOfEdgeParam,
      HadLRLinTestParam.alpha, HadLRLinTestParam.coeff, HadLRLinTestParam.beta,
      HadLREdgeParam.alpha, HadLREdgeParam.coeff, HadLREdgeParam.beta, hα]

/--
Conditioning a uniformly random LinTest parameter on `α ≠ 0` changes the probability of an
event by at most the probability `1 / |F|` of the case `α = 0`. This is the generic product
conditioning lemma `eventProb_nonzero_subtype_event_le_prod_event_add_inv_card` specialized
to `HadLRLinTestParam`.
-/
theorem eventProb_hadLRLinTestParam_nonzero_le_full_add_inv_card
    [Fintype F] [DecidableEq F]
    (E : HadLRLinTestParam F k → Prop) :
    eventProb (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} => E p.1) ≤
      eventProb E + 1 / (Fintype.card F : ℝ) := by
  have hbase :=
    eventProb_nonzero_subtype_event_le_prod_event_add_inv_card
      (A := F) (B := (Fin k → F) × F) E
  change eventProb (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} => E p.1) ≤
    eventProb E + 1 / (Fintype.card F : ℝ) at hbase
  simpa [HadLRLinTestParam.alpha, HadLRLinTestParam] using hbase

/--
The Had-LR edge sampler obtained by the nonzero LinTest change of variables
has the same law as the conditioned nonzero full parameter.
-/
theorem eventProb_hadLREdgeParam_lintestNonzero_eq_nonzero
    [Fintype F] [DecidableEq F]
    (E : HadLRLinTestParam F k → Prop) :
    eventProb (fun p : HadLREdgeParam F k => E (hadLRLinTestNonzeroOfEdgeParam p).1) =
      eventProb (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} => E p.1) := by
  exact eventProb_equiv
    (hadLRLinTestNonzeroEquivEdgeParam (F := F) (k := k)).symm
    (fun p : HadLREdgeParam F k => E (hadLRLinTestNonzeroOfEdgeParam p).1)
    (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} => E p.1)
    (fun _p => Iff.rfl)

/--
When `α ≠ 0`, the LinTest shifted query is exactly the Had-LR edge
query after the parameter change `t'_j = α t_j`.
-/
theorem hadLREdgeQuery_of_lintestNonzero_eq_shiftedLinTestQuery
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : {p : HadLRLinTestParam F k // p.alpha ≠ 0}) :
    hadLREdgeQuery x z y (hadLREdgeParamOfLinTestNonzero p) =
      hadLRShiftedLinTestQuery x z y p.1 := by
  ext i
  simp [hadLREdgeQuery, hadLRShiftedLinTestQuery, hadLREdgeParamOfLinTestNonzero,
    HadLRLinTestParam.alpha, HadLRLinTestParam.coeff, HadLRLinTestParam.beta,
    HadLREdgeParam.alpha, HadLREdgeParam.coeff, HadLREdgeParam.beta,
    Pi.add_apply, Pi.smul_apply, Finset.mul_sum]
  ring_nf

/--
The LinTest sampler conditioned on `α ≠ 0` and the Had-LR edge sampler give identical event
probabilities for every event depending on the queried ambient point.
-/
theorem eventProb_lintestNonzero_shiftedQuery_eq_hadLREdgeQuery
    [Fintype F] [DecidableEq F]
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (E : HadAmbient F m → Prop) :
    eventProb (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} =>
      E (hadLRShiftedLinTestQuery x z y p.1)) =
        eventProb (fun p : HadLREdgeParam F k =>
          E (hadLREdgeQuery x z y p)) := by
  exact eventProb_equiv (hadLRLinTestNonzeroEquivEdgeParam (F := F) (k := k))
    (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} =>
      E (hadLRShiftedLinTestQuery x z y p.1))
    (fun p : HadLREdgeParam F k => E (hadLREdgeQuery x z y p))
    (fun p => by
      change E (hadLRShiftedLinTestQuery x z y p.1) ↔
        E (hadLREdgeQuery x z y (hadLREdgeParamOfLinTestNonzero p))
      rw [hadLREdgeQuery_of_lintestNonzero_eq_shiftedLinTestQuery])

/--
MR Proposition 11.0.3, finite conditioning step: for every event depending on
the queried point, the unconditioned line-test parameter sampler is bounded by
the Had-LR edge sampler plus the zero-scalar loss `1 / |F|`.
-/
theorem eventProb_shiftedLinTestQuery_le_hadLREdgeQuery_add_inv_card
    [Fintype F] [DecidableEq F]
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (E : HadAmbient F m → Prop) :
    eventProb (fun p : HadLRLinTestParam F k =>
      E (hadLRShiftedLinTestQuery x z y p)) ≤
        eventProb (fun p : HadLREdgeParam F k =>
          E (hadLREdgeQuery x z y p)) +
            1 / (Fintype.card F : ℝ) := by
  have hbase :=
    eventProb_prod_event_le_nonzero_subtype_event_add_inv_card
      (A := F) (B := (Fin k → F) × F)
      (fun p : HadLRLinTestParam F k => E (hadLRShiftedLinTestQuery x z y p))
  have heq := eventProb_lintestNonzero_shiftedQuery_eq_hadLREdgeQuery
    (F := F) (m := m) (k := k) x z y E
  change eventProb (fun p : HadLRLinTestParam F k =>
      E (hadLRShiftedLinTestQuery x z y p)) ≤
        eventProb (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} =>
          E (hadLRShiftedLinTestQuery x z y p.1)) +
            1 / (Fintype.card F : ℝ) at hbase
  rw [heq] at hbase
  simpa [HadLRLinTestParam.alpha, HadLRLinTestParam] using hbase

/--
The direction used in MR Proposition 11.0.3: the Had-LR edge event is bounded
by the corresponding unconditioned LinTest event plus the zero-scalar loss.
-/
theorem eventProb_hadLREdgeQuery_le_shiftedLinTestQuery_add_inv_card
    [Fintype F] [DecidableEq F]
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (E : HadAmbient F m → Prop) :
    eventProb (fun p : HadLREdgeParam F k =>
      E (hadLREdgeQuery x z y p)) ≤
        eventProb (fun p : HadLRLinTestParam F k =>
          E (hadLRShiftedLinTestQuery x z y p)) +
            1 / (Fintype.card F : ℝ) := by
  have hbase :=
    eventProb_nonzero_subtype_event_le_prod_event_add_inv_card
      (A := F) (B := (Fin k → F) × F)
      (fun p : HadLRLinTestParam F k => E (hadLRShiftedLinTestQuery x z y p))
  have heq := eventProb_lintestNonzero_shiftedQuery_eq_hadLREdgeQuery
    (F := F) (m := m) (k := k) x z y E
  change eventProb (fun p : {p : HadLRLinTestParam F k // p.alpha ≠ 0} =>
      E (hadLRShiftedLinTestQuery x z y p.1)) ≤
        eventProb (fun p : HadLRLinTestParam F k =>
          E (hadLRShiftedLinTestQuery x z y p)) +
            1 / (Fintype.card F : ℝ) at hbase
  rw [heq] at hbase
  simpa [HadLRLinTestParam.alpha, HadLRLinTestParam] using hbase

/--
Numerical form of MR Proposition 11.0.3 after the event-level LinTest bound
has been supplied: the Had-LR edge bad event inherits the LinTest `C * δ`
bound, with the conditioning loss absorbed by `δ`.
-/
theorem eventProb_hadLREdgeQuery_le_linear_budget_of_shiftedLinTestQuery_bound
    [Fintype F] [DecidableEq F]
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (E : HadAmbient F m → Prop) {C δ : ℝ}
    (hlin :
      eventProb (fun p : HadLRLinTestParam F k =>
        E (hadLRShiftedLinTestQuery x z y p)) ≤ C * δ)
    (hzero : 1 / (Fintype.card F : ℝ) ≤ δ) :
    eventProb (fun p : HadLREdgeParam F k =>
      E (hadLREdgeQuery x z y p)) ≤ (C + 1) * δ := by
  have hcompare :=
    eventProb_hadLREdgeQuery_le_shiftedLinTestQuery_add_inv_card
      (F := F) (m := m) (k := k) x z y E
  nlinarith

/--
MR Proposition 11.0.4, finite list-counting core.  For a fixed Had-LR left
vertex, after the candidate list has been fixed, the event that the local
linear answer agrees with one of the listed restrictions is bounded by the
sum of the individual candidate-agreement probabilities.

The intended use is `η = 1 / |F|` (or the corresponding conditioned-slice
agreement bound) for every candidate restriction distinct from the local
answer.
-/
theorem eventProb_hadLREdge_candidateCollision_le_card_mul
    [Fintype F] [DecidableEq F]
    {Candidate : Type*} [Fintype Candidate] [DecidableEq Candidate]
    (Good : Finset Candidate)
    (leftValue : HadLREdgeParam F k → F)
    (candidateValue : Candidate → HadLREdgeParam F k → F)
    {η : ℝ}
    (hcollision : ∀ c : Candidate, c ∈ Good →
      eventProb (fun p : HadLREdgeParam F k => leftValue p = candidateValue c p) ≤ η) :
    eventProb (fun p : HadLREdgeParam F k =>
      ∃ c : Candidate, c ∈ Good ∧ leftValue p = candidateValue c p) ≤
        (Good.card : ℝ) * η := by
  classical
  let GoodCandidate := {c : Candidate // c ∈ Good}
  let Collision : GoodCandidate → HadLREdgeParam F k → Prop :=
    fun c p => leftValue p = candidateValue c.1 p
  have hmono :
      eventProb (fun p : HadLREdgeParam F k =>
        ∃ c : Candidate, c ∈ Good ∧ leftValue p = candidateValue c p) ≤
          eventProb (fun p : HadLREdgeParam F k =>
            ∃ c : GoodCandidate, Collision c p) := by
    apply eventProb_mono
    intro p hp
    rcases hp with ⟨c, hc, hval⟩
    exact ⟨⟨c, hc⟩, hval⟩
  have hunion :
      eventProb (fun p : HadLREdgeParam F k =>
        ∃ c : GoodCandidate, Collision c p) ≤
          ∑ c : GoodCandidate, eventProb (Collision c) :=
    eventProb_exists_le_sum Collision
  have hsum :
      (∑ c : GoodCandidate, eventProb (Collision c)) ≤
        ∑ _c : GoodCandidate, η := by
    apply Finset.sum_le_sum
    intro c _hc
    exact hcollision c.1 c.2
  have hcard : Fintype.card GoodCandidate = Good.card := by
    simp [GoodCandidate]
  calc
    eventProb (fun p : HadLREdgeParam F k =>
        ∃ c : Candidate, c ∈ Good ∧ leftValue p = candidateValue c p)
        ≤ eventProb (fun p : HadLREdgeParam F k =>
          ∃ c : GoodCandidate, Collision c p) := hmono
    _ ≤ ∑ c : GoodCandidate, eventProb (Collision c) := hunion
    _ ≤ ∑ _c : GoodCandidate, η := hsum
    _ = (Good.card : ℝ) * η := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [hcard]

/--
MR Proposition 11.0.4, fixed-left edge-error form.  If every satisfied edge
whose right value lies in the fixed candidate list forces an equality between
the local left answer and one listed restriction, and each such restriction
collides with the local answer with probability at most `η`, then the satisfied
inside-list edge event has probability at most `|Good| * η`.
-/
theorem eventProb_hadLREdge_insideListSatisfied_le_card_mul
    [Fintype F] [DecidableEq F]
    {Candidate : Type*} [Fintype Candidate] [DecidableEq Candidate]
    (Good : Finset Candidate)
    (leftValue : HadLREdgeParam F k → F)
    (candidateValue : Candidate → HadLREdgeParam F k → F)
    (Satisfied InsideList : HadLREdgeParam F k → Prop)
    {η : ℝ}
    (hread : ∀ p : HadLREdgeParam F k, Satisfied p → InsideList p →
      ∃ c : Candidate, c ∈ Good ∧ leftValue p = candidateValue c p)
    (hcollision : ∀ c : Candidate, c ∈ Good →
      eventProb (fun p : HadLREdgeParam F k => leftValue p = candidateValue c p) ≤ η) :
    eventProb (fun p : HadLREdgeParam F k => Satisfied p ∧ InsideList p) ≤
        (Good.card : ℝ) * η := by
  have hsubset :
      eventProb (fun p : HadLREdgeParam F k => Satisfied p ∧ InsideList p) ≤
        eventProb (fun p : HadLREdgeParam F k =>
          ∃ c : Candidate, c ∈ Good ∧ leftValue p = candidateValue c p) := by
    apply eventProb_mono
    intro p hp
    exact hread p hp.1 hp.2
  have hcoll :=
    eventProb_hadLREdge_candidateCollision_le_card_mul
      (F := F) (k := k) Good leftValue candidateValue hcollision
  exact le_trans hsubset hcoll

/--
Numerical Proposition 11.0.4 form: absorb the list size and one-candidate
agreement bound into the chosen `C * δ` budget.
-/
theorem eventProb_hadLREdge_insideListSatisfied_le_budget
    [Fintype F] [DecidableEq F]
    {Candidate : Type*} [Fintype Candidate] [DecidableEq Candidate]
    (Good : Finset Candidate)
    (leftValue : HadLREdgeParam F k → F)
    (candidateValue : Candidate → HadLREdgeParam F k → F)
    (Satisfied InsideList : HadLREdgeParam F k → Prop)
    {η L C δ : ℝ}
    (hη_nonneg : 0 ≤ η)
    (hread : ∀ p : HadLREdgeParam F k, Satisfied p → InsideList p →
      ∃ c : Candidate, c ∈ Good ∧ leftValue p = candidateValue c p)
    (hcollision : ∀ c : Candidate, c ∈ Good →
      eventProb (fun p : HadLREdgeParam F k => leftValue p = candidateValue c p) ≤ η)
    (hcard : (Good.card : ℝ) ≤ L)
    (hbudget : L * η ≤ C * δ) :
    eventProb (fun p : HadLREdgeParam F k => Satisfied p ∧ InsideList p) ≤
        C * δ := by
  have hbase :=
    eventProb_hadLREdge_insideListSatisfied_le_card_mul
      (F := F) (k := k) Good leftValue candidateValue Satisfied InsideList hread hcollision
  have hmul : (Good.card : ℝ) * η ≤ L * η :=
    mul_le_mul_of_nonneg_right hcard hη_nonneg
  exact le_trans hbase (le_trans hmul hbudget)

end Parameters

end HadLintest

end

end PCP.DHK
