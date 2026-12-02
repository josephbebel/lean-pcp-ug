import UniqueGames.ConstantRegime.CompressedQary.Quotient.PatchUG

/-!
# UniqueGames.ConstantRegime.CompressedQary.Quotient.PatchSize

Polynomial-size bounds for the quotient-patch compressed skeleton.

For fixed `q`, `r`, and `D`, the vertex and edge spaces are polynomial in the affine outer
instance size and in the label-space size parameter `R = q^m`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

variable {q m D r U0 V0 R0 : ℕ} [NeZero q]

/--
Size bounds for the quotient-patch compressed skeleton, parameterized by an upper bound
`R0 ≥ q^m` for the affine label-space size.
-/
theorem quotientPatchCompressedUG_polynomial_size
    (G : AffineLongCodeOuter q m D)
    (hU : Fintype.card G.U ≤ U0)
    (hV : Fintype.card G.V ≤ V0)
    (hR : q ^ m ≤ R0) :
    Fintype.card (QuotientPatchCompressedVertex G r) ≤ V0 * (q ^ r * R0 ^ r) ∧
    Fintype.card (QuotientPatchCompressedEdge G r) ≤
      U0 * (D * D) * (q ^ r * R0 ^ r) * q ^ (q ^ r) ∧
    Fintype.card (SmallQuery q r → ZMod q) = q ^ (q ^ (q ^ r)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hPatch : q ^ r * (q ^ m) ^ r ≤ q ^ r * R0 ^ r := by
      exact Nat.mul_le_mul_left (q ^ r) (Nat.pow_le_pow_left hR r)
    exact le_trans QuotientPatchCompressedVertex.card_le_polynomial
      (Nat.mul_le_mul hV hPatch)
  · have hPatch : q ^ r * (q ^ m) ^ r ≤ q ^ r * R0 ^ r := by
      exact Nat.mul_le_mul_left (q ^ r) (Nat.pow_le_pow_left hR r)
    have hLeft : Fintype.card G.U * (D * D) ≤ U0 * (D * D) := by
      exact Nat.mul_le_mul_right (D * D) hU
    have hMain :
        Fintype.card G.U * (D * D) * (q ^ r * (q ^ m) ^ r) ≤
          U0 * (D * D) * (q ^ r * R0 ^ r) := by
      exact Nat.mul_le_mul hLeft hPatch
    exact le_trans QuotientPatchCompressedEdge.card_le_polynomial
      (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (q ^ (q ^ r)) hMain)
  · simp [SmallQuery, SmallLabelSpace, ZMod.card]

end

end UniqueGames.ConstantRegime
