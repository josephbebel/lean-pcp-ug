import UniqueGames.ConstantRegime.Triangle.Verifier.Acceptance

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.RawCompleteness

Concrete completeness and one-proof decoding statements for the triangle verifier model.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleVerifierStatements

variable {n2 n3 n4 : ℕ}

/-- The non-code baseline from the concrete triangle spectrum. -/
def triangleRawBaseline (Q : ℕ) : ℝ :=
  (25 : ℝ) / 32 + 7 / (32 * Q)

/-- The honest singleton/code-line acceptance value. -/
def triangleRawCompleteness (Q : ℕ) : ℝ :=
  (7 : ℝ) / 8 + 1 / (8 * Q)

theorem triangleRawBaseline_eq
    (Q : ℕ) :
    triangleRawBaseline Q =
      triangleVerifierAcceptance Q ((1 + (9 : ℝ) / 16) / 2) := by
  unfold triangleRawBaseline
  symm
  exact triangleVerifierAcceptance_bad Q

theorem triangleRawCompleteness_eq
    (Q : ℕ) :
    triangleRawCompleteness Q =
      triangleVerifierAcceptance Q ((1 + (3 : ℝ) / 4) / 2) := by
  unfold triangleRawCompleteness
  symm
  exact triangleVerifierAcceptance_good Q

theorem triangleRawCompleteness_gt_triangleRawBaseline
    (Q : ℕ) (hQ : 1 < Q) :
    triangleRawBaseline Q < triangleRawCompleteness Q := by
  unfold triangleRawBaseline triangleRawCompleteness
  have hQ0 : (0 : ℝ) < Q := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one hQ
  have hQ1 : (1 : ℝ) < Q := by
    exact_mod_cast hQ
  field_simp [hQ0.ne']
  nlinarith

theorem exists_triangle_label_of_rawAcceptance_above_baseline
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (Q : ℕ)
    (w : Finset (Fin 3) → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hzero : w ∅ = 1 / Q)
    (hacc :
      triangleRawBaseline Q
        <
      triangleLazyWeightedAcceptance
        (n2 := n2) (n3 := n3) (n4 := n4)
        a b u v 0 w) :
    ∃ i : Fin 3,
      (16 : ℝ) / 9 *
          (triangleLazyWeightedAcceptance
              (n2 := n2) (n3 := n3) (n4 := n4)
              a b u v 0 w
            - triangleRawBaseline Q)
        ≤
      w ({i} : Finset (Fin 3)) := by
  unfold triangleRawBaseline at hacc ⊢
  exact exists_triangle_label_of_rawWeightedAcceptance_gt_baseline
    (n2 := n2) (n3 := n3) (n4 := n4)
    (a := a) (b := b) (u := u) (v := v) (Q := Q) (w := w)
    ha hb hab hu hv hw_nonneg hsum hzero hacc

end TriangleVerifierStatements

end

end UniqueGames.ConstantRegime
