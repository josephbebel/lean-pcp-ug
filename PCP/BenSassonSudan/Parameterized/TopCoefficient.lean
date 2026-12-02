import PCP.BenSassonSudan.Recursive.TopCoefficientExtension

/-!
# The degree-parameterized recursive verifier, one degree higher

`structuredRecursivePCPPVerifier_at_degree_succ` extends the degree-parameterized structured
recursive verifier `structuredRecursivePCPPVerifier_at_degree` of Ben-Sasson–Sudan, a PCPP (PCP of
proximity) for the Reed–Solomon code of degree `< card L0 * d`, to the code of degree
`< card L0 * d + 1` by `topCoefficientPCPPVerifier`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The structured recursive PCPP verifier at degree `< card L0 * d + 1`: the verifier
`structuredRecursivePCPPVerifier_at_degree` for degree `< card L0 * d`, with one extra proof
symbol for the top coefficient (`topCoefficientPCPPVerifier`). -/
def structuredRecursivePCPPVerifier_at_degree_succ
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
      (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex ⊕ Unit)
      (Alphabet := F)
      (q + 1) (structuredRecursiveRandom L1 L00 Rand)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1)) (Fintype.card L0 * d + 1))
      (fun δ : ℝ => δ / (704 * κ)) :=
  topCoefficientPCPPVerifier
    (structuredRecursivePCPPVerifier_at_degree L0 L1 L00 extra hL0 hdisj u v hL00 hu hv
      hextra RowIndex ColumnIndex q Rand κ hκ d hd hdmax V)

end
end
end PCP.BenSassonSudan
