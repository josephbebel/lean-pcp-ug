import UniqueGames.KMS.Encoding.ReductionMap
import UniqueGames.KMS.Encoding.VariableMajor

/-! The exact output wire and game for variable-major copies of a regular source. -/

set_option autoImplicit false

namespace UniqueGames.KMS.ComputationalEncoding

open UniqueGames.DKKMS ExecutableSourceEncoding ExecutableSourceEncoding.Raw
open ExecutableExplicitGame

noncomputable section

/-- The explicitly indexed target game using the variable-major copied source table. -/
noncomputable def explicitKmsVariableMajorTargetGame
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    TransitiveGame.BundledGame :=
  let hp := disjointCopySourceTableVariableMajor_promises (max k m₀) I
  canonicalCatalogueDirectBundledGame (ell := ell) (k := k)
    (disjointCopySourceTableVariableMajor (max k m₀) I)
    hp.1 hp.2.1 hp.2.2 hell

/-- Total wire for the variable-major explicit game.  Malformed inputs use the fixed trivial game. -/
def explicitKmsEncodedReductionMapVariableMajor
    {m₀ ell k : ℕ} (input : List Bool) : List Bool :=
  let r : ℕ := max k m₀
  match bundledThreeLinInputDecode input with
  | some I =>
      let hp := disjointCopySourceTableVariableMajor_promises r I
      canonicalCatalogueDirectDataEncoding (ell := ell) (k := k)
        (disjointCopySourceTableVariableMajor r I) hp.1 hp.2.1 hp.2.2
  | none => TransitiveGame.encode trivialBundledGame

theorem explicitKmsEncodedReductionMapVariableMajor_on_source_eq_encode
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    explicitKmsEncodedReductionMapVariableMajor (m₀ := m₀) (ell := ell) (k := k)
      (bundledThreeLinInputWire I) =
      transitiveGameEncoding.encode
        (explicitKmsVariableMajorTargetGame (m₀ := m₀) (ell := ell) (k := k) hell I) := by
  unfold explicitKmsEncodedReductionMapVariableMajor explicitKmsVariableMajorTargetGame
  rw [bundledThreeLinInputDecode_encode]
  simp only
  exact canonicalCatalogueDirectDataEncoding_eq_encode
    (disjointCopySourceTableVariableMajor (max k m₀) I)
      (disjointCopySourceTableVariableMajor_promises (max k m₀) I).1
      (disjointCopySourceTableVariableMajor_promises (max k m₀) I).2.1
      (disjointCopySourceTableVariableMajor_promises (max k m₀) I).2.2 hell

end

end UniqueGames.KMS.ComputationalEncoding
