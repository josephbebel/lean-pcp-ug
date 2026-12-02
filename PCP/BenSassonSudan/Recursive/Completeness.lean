import PCP.BenSassonSudan.Recursive.Verifier

/-!
# Completeness of one recursive Reed–Solomon step

This file proves perfect completeness for the one-step verifier of Definition 6.7 of
Ben-Sasson–Sudan (full version), built in `PCP.BenSassonSudan.Recursive.Verifier`. The honest
partial proof oracle evaluates the nested polynomial `Q` with `Q(Z_{L0}) = P`; its row and column
restrictions are Reed–Solomon codewords (`structuredRowRestriction_honest`,
`structuredColumnRestriction_honest`), and the row and column proof oracles are the proofs the
child verifiers' completeness supplies for them (`structuredRecursiveCompleteness_honest`).
Soundness is in `PCP.BenSassonSudan.Recursive.OneStepSoundness`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- The honest partial oracle on the structured domain `S` of Definition 6.7: the point `(x, y)`
is sent to the nested evaluation `Q(x, y)`. -/
def honestStructuredPartialOracle
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (Q : Polynomial (Polynomial F)) :
    structuredPartialDomain L0 L1 L00 extra → F :=
  fun z => nestedPolynomialEval Q z.1.1 z.1.2

/-- On the honest oracle, the row restriction at `β` is the word `x ↦ Q(x, Z_{L0}(β))`. -/
theorem structuredRowRestriction_honest
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (P : Polynomial F) (Q : Polynomial (Polynomial F))
    (hQeval : Polynomial.eval (additiveVanishingPolynomial L0) Q = P)
    (β : L1) (x : structuredRowCoordinates L0 L1 L00 extra β) :
    structuredRowRestriction L0 L1 L00 extra hL0
        (honestStructuredPartialOracle L0 L1 L00 extra Q)
        (fun a => P.eval (a : F)) β x =
      nestedPolynomialEval Q (x : F)
        ((additiveVanishingPolynomial L0).eval (β : F)) := by
  by_cases hz : (structuredRowPoint L0 L1 L00 extra hL0 β x).1 ∈
      structuredPartialDomain L0 L1 L00 extra
  · simp [structuredRowRestriction, structuredExtendedFunction,
      structuredRowPoint, honestStructuredPartialOracle,
      show ((x : F), (additiveVanishingPolynomial L0).eval (β : F)) ∈
        structuredPartialDomain L0 L1 L00 extra by
        simpa [structuredRowPoint] using hz]
  · have htrans : (structuredRowPoint L0 L1 L00 extra hL0 β x).1 ∈
      structuredTransversalDomain L0 L1 := by
      exact (structuredRowPoint L0 L1 L00 extra hL0 β x).property.resolve_left hz
    have htrans' : ((x : F), (additiveVanishingPolynomial L0).eval (β : F)) ∈
        structuredTransversalDomain L0 L1 := by
      simpa [structuredRowPoint] using htrans
    have hz' : ¬ ((x : F), (additiveVanishingPolynomial L0).eval (β : F)) ∈
        structuredPartialDomain L0 L1 L00 extra := by
      simpa [structuredRowPoint] using hz
    have heval := nestedPolynomialEval_on_structuredTransversal
      L0 L1 P Q hQeval
      ((x : F), (additiveVanishingPolynomial L0).eval (β : F)) htrans'
    simp [structuredRowRestriction, structuredExtendedFunction,
      structuredRowPoint, hz']
    exact heval.symm

/-- On the honest oracle, the column restriction at `α` is the word `y ↦ Q(α, y)`. -/
theorem structuredColumnRestriction_honest
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (P : Polynomial F) (Q : Polynomial (Polynomial F))
    (hQeval : Polynomial.eval (additiveVanishingPolynomial L0) Q = P)
    (α : L00) (s : structuredColumnCoordinates L0 L1) :
    structuredColumnRestriction L0 L1 L00 extra hL0
        (honestStructuredPartialOracle L0 L1 L00 extra Q)
        (fun a => P.eval (a : F)) α s =
      nestedPolynomialEval Q (α : F) (s : F) := by
  by_cases hz : (structuredColumnPoint L0 L1 L00 extra hL0 α s).1 ∈
      structuredPartialDomain L0 L1 L00 extra
  · simp [structuredColumnRestriction, structuredExtendedFunction,
      structuredColumnPoint, honestStructuredPartialOracle,
      show ((α : F), (s : F)) ∈ structuredPartialDomain L0 L1 L00 extra by
        simpa [structuredColumnPoint] using hz]
  · have htrans : (structuredColumnPoint L0 L1 L00 extra hL0 α s).1 ∈
      structuredTransversalDomain L0 L1 := by
      exact (structuredColumnPoint L0 L1 L00 extra hL0 α s).property.resolve_left hz
    have htrans' : ((α : F), (s : F)) ∈ structuredTransversalDomain L0 L1 := by
      simpa [structuredColumnPoint] using htrans
    have hz' : ¬ ((α : F), (s : F)) ∈
        structuredPartialDomain L0 L1 L00 extra := by
      simpa [structuredColumnPoint] using hz
    have heval := nestedPolynomialEval_on_structuredTransversal
      L0 L1 P Q hQeval
      ((α : F), (s : F)) htrans'
    simp [structuredColumnRestriction, structuredExtendedFunction,
      structuredColumnPoint, hz']
    exact heval.symm

/-- Perfect completeness for one recursive verifier step. If `P = Q(Z_{L0})`, every coefficient of
`Q` has degree `< |L0|`, and `Q` has degree `< |L1| / 8` (the paper's child degree hypotheses),
then for any complete child verifiers there is a proof `π` such that the verifier, reading the
evaluation table of `P` and `π`, accepts on every random string. -/
theorem structuredRecursiveCompleteness_honest
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (P : Polynomial F) (Q : Polynomial (Polynomial F))
    (hQeval : Polynomial.eval (additiveVanishingPolynomial L0) Q = P)
    (hQcoeff : ∀ i, (Q.coeff i).degree < (Fintype.card L0 : WithBot ℕ))
    (hQ : Q.natDegree < Fintype.card L1 / 8)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype) :
    ∃ π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex,
      ∀ r : structuredRecursiveRandom L1 L00 Rand,
        structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand s
          rowFintype columnFintype V r
          (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex
            (fun a => P.eval (a : F)) π
            (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
              q Rand s rowFintype columnFintype V r i)) := by
  let f : structuredPartialDomain L0 L1 L00 extra → F :=
    honestStructuredPartialOracle L0 L1 L00 extra Q
  have hrowmem : ∀ β : L1,
      (fun x : structuredRowCoordinates L0 L1 L00 extra β =>
        nestedPolynomialEval Q (x : F)
          ((additiveVanishingPolynomial L0).eval (β : F))) ∈
        reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
          ((structuredRowCoordinates L0 L1 L00 extra β).card / 8) := by
    intro β
    exact honestStructuredRow_mem_reedSolomonCode_at_paper_degree
      L0 L1 L00 extra β Q u v hL00 hu hv hextra hQcoeff
  have hcolmem : ∀ α : L00,
      (fun x : structuredColumnCoordinates L0 L1 =>
        nestedPolynomialEval Q (α : F) (x : F)) ∈
        reedSolomonCode (structuredColumnCoordinates L0 L1)
          ((structuredColumnCoordinates L0 L1).card / 8) := by
    intro α
    exact honestStructuredColumn_mem_reedSolomonCode_at_paper_degree
      L0 L1 L00 α Q hdisj hQ
  let rowOracle : ∀ β : L1, RowIndex β → F := fun β =>
    Classical.choose ((V.row β).completeness _ (hrowmem β))
  let columnOracle : ∀ α : L00, ColumnIndex α → F := fun α =>
    Classical.choose ((V.column α).completeness _ (hcolmem α))
  have hrowOracle : ∀ (β : L1) (R : Rand),
      (V.row β).accept R
        (fun i => Sum.elim
          (fun x : structuredRowCoordinates L0 L1 L00 extra β =>
            nestedPolynomialEval Q (x : F)
              ((additiveVanishingPolynomial L0).eval (β : F)))
          (rowOracle β) ((V.row β).query R i)) := by
    intro β R
    exact Classical.choose_spec ((V.row β).completeness _ (hrowmem β)) R
  have hcolumnOracle : ∀ (α : L00) (R : Rand),
      (V.column α).accept R
        (fun i => Sum.elim
          (fun x : structuredColumnCoordinates L0 L1 =>
            nestedPolynomialEval Q (α : F) (x : F))
          (columnOracle α) ((V.column α).query R i)) := by
    intro α R
    exact Classical.choose_spec ((V.column α).completeness _ (hcolmem α)) R
  let π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex :=
    { partialOracle := f
      rowOracle := rowOracle
      columnOracle := columnOracle }
  refine ⟨π, ?_⟩
  rintro ⟨b, ⟨β, R⟩, ⟨α, R'⟩⟩
  cases b with
  | false =>
      rw [structuredRecursiveAccept_column]
      have hview :
          PCPPVerifier.localView (V.column α)
              (structuredColumnRestriction L0 L1 L00 extra hL0
                π.partialOracle (fun a => P.eval (a : F)) α)
              (π.columnOracle α) R' =
            (fun i => Sum.elim
              (fun x : structuredColumnCoordinates L0 L1 =>
                nestedPolynomialEval Q (α : F) (x : F))
              (columnOracle α) ((V.column α).query R' i)) := by
        funext i
        rw [PCPPVerifier.localView]
        dsimp [π, f]
        have hrestr :
            structuredColumnRestriction L0 L1 L00 extra hL0
                (honestStructuredPartialOracle L0 L1 L00 extra Q)
                (fun a => P.eval (a : F)) α =
              (fun x : structuredColumnCoordinates L0 L1 =>
                nestedPolynomialEval Q (α : F) (x : F)) := by
          funext x
          exact structuredColumnRestriction_honest
            L0 L1 L00 extra hL0 P Q hQeval α x
        rw [hrestr]
      rw [hview]
      exact hcolumnOracle α R'
  | true =>
      rw [structuredRecursiveAccept_row]
      have hview :
          PCPPVerifier.localView (V.row β)
              (structuredRowRestriction L0 L1 L00 extra hL0
                π.partialOracle (fun a => P.eval (a : F)) β)
              (π.rowOracle β) R =
            (fun i => Sum.elim
              (fun x : structuredRowCoordinates L0 L1 L00 extra β =>
                nestedPolynomialEval Q (x : F)
                  ((additiveVanishingPolynomial L0).eval (β : F)))
              (rowOracle β) ((V.row β).query R i)) := by
        funext i
        rw [PCPPVerifier.localView]
        dsimp [π, f]
        have hrestr :
            structuredRowRestriction L0 L1 L00 extra hL0
                (honestStructuredPartialOracle L0 L1 L00 extra Q)
                (fun a => P.eval (a : F)) β =
              (fun x : structuredRowCoordinates L0 L1 L00 extra β =>
                nestedPolynomialEval Q (x : F)
                  ((additiveVanishingPolynomial L0).eval (β : F))) := by
          funext x
          exact structuredRowRestriction_honest
            L0 L1 L00 extra hL0 P Q hQeval β x
        rw [hrestr]
      rw [hview]
      exact hrowOracle β R

end

end
end PCP.BenSassonSudan
