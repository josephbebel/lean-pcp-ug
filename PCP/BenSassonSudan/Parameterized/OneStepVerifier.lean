import PCP.BenSassonSudan.Parameterized.Completeness
import PCP.BenSassonSudan.Parameterized.OneStepSoundness
import PCP.BenSassonSudan.Recursive.PolynomialDecomposition

/-!
# Degree-parameterized recursive Reed–Solomon verifier

This file builds one step of the recursive Reed–Solomon PCPP (probabilistically checkable proof
of proximity) verifier of Ben-Sasson and Sudan for a parent code of degree below `|L0| · d`, where
the column child verifiers test Reed–Solomon codes of degree `d` rather than the standard
`|columns| / 8`. Queries and acceptance are those of the degree-`d` child verifiers
(`structuredRecursiveQuery_at_degree`, `structuredRecursiveAccept_at_degree`). Completeness comes
from the nested-polynomial representation of a low-degree parent polynomial, and soundness from
the one-step soundness bound with explicit column degree.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- One step of the recursive Reed–Solomon PCPP verifier with column degree `d`. Given child
verifiers `V` with soundness `t ↦ t / κ` (row verifiers for the standard degree, column verifiers
for degree `d`), it is a `q`-query PCPP verifier for the Reed–Solomon code of degree below
`|L0| · d` on `L0 ⊔ L1`, with soundness `δ ↦ δ / (704 κ)`. It requires
`0 < d ≤ |columns| / 8`, `L0 ∩ L1 = 0`, and `L00 = L0 + ⟨u⟩ + ⟨v⟩` with `u`, `v` independent over
`L0` and `extra ∉ L00`. -/
def structuredRecursivePCPPVerifier_at_degree
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (κ : ℝ) (hκ : 0 < κ)
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (d : ℕ) (hd : 0 < d)
    (hdmax : d ≤ (structuredColumnCoordinates L0 L1).card / 8)
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex q Rand d
      (fun t : ℝ => t / κ) inferInstance inferInstance) :
    PCPPVerifier
      (Index := parentCoordinates (L0 ⊔ L1))
      (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
      q (structuredRecursiveRandom L1 L00 Rand)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * d))
      (fun δ : ℝ => δ / (704 * κ)) := by
  classical
  let parentQuery :
      structuredRecursiveRandom L1 L00 Rand → Fin q →
        parentCoordinates (L0 ⊔ L1) ⊕
          structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex :=
    fun r i =>
      Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
        (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V r i)
  refine
    { query := parentQuery
      accept := structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex
        q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    rcases hx with ⟨P, hP, rfl⟩
    have hPnat : P.natDegree ≤ Fintype.card L0 * d - 1 :=
      degreeLessThan_natDegree_le P (Fintype.card L0 * d) hP
    have hPstrict : P.natDegree < Fintype.card L0 * d := by
      exact lt_of_le_of_lt hPnat
        (Nat.sub_lt (Nat.mul_pos Fintype.card_pos hd) (by omega))
    have hq : (additiveVanishingPolynomial L0).Monic :=
      additiveVanishingPolynomial_monic L0
    have hqdeg : 0 < (additiveVanishingPolynomial L0).degree := by
      rw [Polynomial.degree_eq_natDegree hq.ne_zero,
        additiveVanishingPolynomial_natDegree]
      exact_mod_cast
        (Fintype.card_pos_iff.mpr (show Nonempty L0 from ⟨0⟩))
    obtain ⟨Q, hQeval, hQcoeff₀, hQbound⟩ :=
      exists_nestedPolynomialRepresentation
        (additiveVanishingPolynomial L0) P hq hqdeg
    have hQcoeff : ∀ i, (Q.coeff i).degree <
        (Fintype.card L0 : WithBot ℕ) := by
      intro i
      have hi := hQcoeff₀ i
      rw [Polynomial.degree_eq_natDegree hq.ne_zero,
        additiveVanishingPolynomial_natDegree] at hi
      exact hi
    have hQ : Q.natDegree < d := by
      calc
        Q.natDegree = P.natDegree / Fintype.card L0 := by
          simpa [additiveVanishingPolynomial_natDegree] using hQbound
        _ < d := Nat.div_lt_of_lt_mul hPstrict
    obtain ⟨π, hπ⟩ := structuredRecursiveCompleteness_honest_at_degree
      L0 L1 L00 extra hL0 u v hL00 hu hv hextra P Q hQeval hQcoeff d hQ
      RowIndex ColumnIndex q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V
    refine ⟨structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π, ?_⟩
    intro R
    have hanswers :
        (fun i => Sum.elim (evaluationTable (parentCoordinates (L0 ⊔ L1)) P)
          (structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π)
          (parentQuery R i)) =
        (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex
          (fun a => P.eval (a : F)) π
          (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V R i)) := by
      funext i
      cases hquery : structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex
          ColumnIndex q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V R i with
      | inl a =>
          simp [parentQuery, hquery, structuredParentOracle, evaluationTable,
            parentCoordinateEquiv_apply]
      | inr j =>
          simp [parentQuery, hquery, structuredParentOracle]
    rw [hanswers]
    exact hπ R
  · intro δ x hδ π
    let π' : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex :=
      { partialOracle := fun s => π (Sum.inl s)
        rowOracle := fun β i => π (Sum.inr (Sum.inl ⟨β, i⟩))
        columnOracle := fun α i => π (Sum.inr (Sum.inr ⟨α, i⟩)) }
    let p : (↥(L0 ⊔ L1)) → F := fun a =>
      x ((parentCoordinateEquiv (L0 ⊔ L1)) a)
    have hδ' : δ ≤ distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * d))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) := by
      simpa [p]
        using hδ
    have hstep := structuredOneStepSoundness_linear_at_degree
      L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra
      RowIndex ColumnIndex q Rand κ hκ inferInstance inferInstance d hd hdmax V p π' δ hδ'
    have hanswers : ∀ R : structuredRecursiveRandom L1 L00 Rand,
        (fun i => Sum.elim x
          π
          (parentQuery R i)) =
        (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π'
          (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V R i)) := by
      intro R
      funext i
      cases hquery : structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex
          ColumnIndex q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V R i with
      | inl a =>
          simp [parentQuery, hquery, structuredParentOracle, π', p]
      | inr j =>
          simp [parentQuery, hquery, structuredParentOracle, structuredProofValue, π']
          cases j with
          | inl s => rfl
          | inr j =>
              cases j with
              | inl row => rfl
              | inr column => rfl
    have hevent :
        structuredRecursiveReject_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V p π' =
        (fun R => ¬ structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex
          q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V R
          (fun i => Sum.elim x π (parentQuery R i))) := by
      funext R
      apply propext
      simp only [structuredRecursiveReject_at_degree]
      rw [hanswers R]
    calc
      δ / (704 * κ) ≤
          Probability.eventProb
            (structuredRecursiveReject_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
              q Rand d (fun t : ℝ => t / κ) inferInstance inferInstance V p π') := hstep
      _ = Probability.eventProb (fun R => ¬ structuredRecursiveAccept_at_degree L0 L1 L00
          extra RowIndex ColumnIndex q Rand d (fun t : ℝ => t / κ)
          inferInstance inferInstance V R (fun i => Sum.elim x π (parentQuery R i))) := by
          rw [hevent]

end
end
end PCP.BenSassonSudan
