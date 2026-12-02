import PCP.BenSassonSudan.Recursive.Completeness
import PCP.BenSassonSudan.Parameterized.Verifier

/-!
# Completeness of the recursive verifier with an explicit column degree

The recursive Reed–Solomon PCPP (PCP of proximity) step of Ben-Sasson–Sudan reads a nested
polynomial proof oracle through row and column child verifiers. In the standard recursive
family the column children test degree `/8` of their domain; here the column degree is an
arbitrary `d`. The theorem `structuredRecursiveCompleteness_honest_at_degree` shows that the
honest proof built from a decomposition `P = Q(Z_{L0}, ·)` is accepted on every random string, with
the rows tested at the paper's degree and the columns at degree `d`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- Completeness of the recursive step at column degree `d`. Let `P = Q(Z_{L0})` where `Z_{L0}` is
the vanishing polynomial of `L0`, every coefficient of `Q` has degree `< |L0|`, and `Q` has degree
`< d`. Then for any complete row and column child verifiers there is a proof `π` such that the
recursive verifier, reading the evaluation table of `P` and `π`, accepts on every random string. -/
theorem structuredRecursiveCompleteness_honest_at_degree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (P : Polynomial F) (Q : Polynomial (Polynomial F))
    (hQeval : Polynomial.eval (additiveVanishingPolynomial L0) Q = P)
    (hQcoeff : ∀ i, (Q.coeff i).degree < (Fintype.card L0 : WithBot ℕ))
    (d : ℕ) (hQ : Q.natDegree < d)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex q Rand d s
      rowFintype columnFintype) :
    ∃ π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex,
      ∀ r : structuredRecursiveRandom L1 L00 Rand,
        structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex q Rand d s
          rowFintype columnFintype V r
          (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex
            (fun a => P.eval (a : F)) π
            (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
              q Rand d s rowFintype columnFintype V r i)) := by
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
        reedSolomonCode (structuredColumnCoordinates L0 L1) d := by
    intro α
    exact honestStructuredColumn_mem_reedSolomonCode
      L0 L1 L00 α Q d hQ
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
      rw [structuredRecursiveAccept_column_at_degree]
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
      rw [structuredRecursiveAccept_row_at_degree]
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
