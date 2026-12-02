import UniqueGames.ConstantRegime.Triangle.SingletonMass
import UniqueGames.ConstantRegime.Triangle.Verifier.Certificate

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.Acceptance

Verifier-facing scalar consequences of the concrete triangle codebook.

This file packages the exact honest-codeword completeness formula and the explicit singleton-line
decoding corollary obtained from the lazy weighted spectral bounds.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleVerifierScalars

variable {n2 n3 n4 : ℕ}

/-- Acceptance of the unique equality verifier with alphabet size `Q` and tail zero-probability
`s`. -/
def triangleVerifierAcceptance (Q : ℕ) (s : ℝ) : ℝ :=
  (1 : ℝ) / Q + (1 - (1 : ℝ) / Q) * s

theorem triangleVerifierAcceptance_eq_of_eigenvalue
    (Q : ℕ) (lam : ℝ) :
    triangleVerifierAcceptance Q ((1 + lam) / 2)
      =
    (1 : ℝ) / Q + (1 - (1 : ℝ) / Q) * ((1 + lam) / 2) := by
  rfl

theorem triangleVerifierAcceptance_good
    (Q : ℕ) :
    triangleVerifierAcceptance Q ((1 + (3 : ℝ) / 4) / 2)
      =
    (7 : ℝ) / 8 + 1 / (8 * Q) := by
  unfold triangleVerifierAcceptance
  field_simp
  ring

theorem triangleVerifierAcceptance_bad
    (Q : ℕ) :
    triangleVerifierAcceptance Q ((1 + (9 : ℝ) / 16) / 2)
      =
    (25 : ℝ) / 32 + 7 / (32 * Q) := by
  unfold triangleVerifierAcceptance
  field_simp
  ring

theorem triangleVerifierAcceptance_generator_eq
    (Q : ℕ)
    (s : Tensor [n2, n3, n4])
    (hraw :
      rawPureEigenvalue
        (n2 := n2) (n3 := n3) (n4 := n4)
        s
      = (3 : ℝ) / 4) :
    triangleVerifierAcceptance Q
        ((1 + rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          s) / 2)
      =
    (7 : ℝ) / 8 + 1 / (8 * Q) := by
  rw [hraw]
  exact triangleVerifierAcceptance_good Q

theorem exists_triangle_label_of_rawWeightedAcceptance_gt_baseline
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
      (25 : ℝ) / 32 + 7 / (32 * Q)
        <
      triangleLazyWeightedAcceptance
        (n2 := n2) (n3 := n3) (n4 := n4)
        a b u v 0 w) :
    ∃ i : Fin 3,
      (16 : ℝ) / 9 *
          (triangleLazyWeightedAcceptance
              (n2 := n2) (n3 := n3) (n4 := n4)
              a b u v 0 w
            - ((25 : ℝ) / 32 + 7 / (32 * Q)))
        ≤
      w ({i} : Finset (Fin 3)) := by
  obtain ⟨i, hi⟩ :=
    exists_singleton_of_lazyWeightedAcceptance_gt_baseline
      (n2 := n2) (n3 := n3) (n4 := n4)
      (a := a) (b := b) (u := u) (v := v)
      (γ := 0) (Q := Q) (w := w)
      ha hb hab hu hv hw_nonneg hsum hzero (by norm_num)
  refine ⟨i, ?_⟩
  have hbase_le_bad :
      1 - 7 * (1 - (0 : ℝ)) / 16 + (7 * (1 - (0 : ℝ))) / (16 * Q)
        ≤
      (25 : ℝ) / 32 + 7 / (32 * Q) := by
    cases Q with
    | zero =>
        norm_num
    | succ Q' =>
        have hQpos : (0 : ℝ) < (Nat.succ Q' : ℝ) := by positivity
        have hQone : (1 : ℝ) ≤ (Nat.succ Q' : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le Q')
        field_simp [hQpos.ne']
        nlinarith
  have hdiff_le :
      triangleLazyWeightedAcceptance
          (n2 := n2) (n3 := n3) (n4 := n4)
          a b u v 0 w
        - ((25 : ℝ) / 32 + 7 / (32 * Q))
        ≤
      triangleLazyWeightedAcceptance
          (n2 := n2) (n3 := n3) (n4 := n4)
          a b u v 0 w
        - (1 - 7 * (1 - (0 : ℝ)) / 16 + (7 * (1 - (0 : ℝ))) / (16 * Q)) := by
    linarith
  have hi' :
      (16 : ℝ) / 9 *
          (triangleLazyWeightedAcceptance
              (n2 := n2) (n3 := n3) (n4 := n4)
              a b u v 0 w
            - (1 - 7 * (1 - (0 : ℝ)) / 16 + (7 * (1 - (0 : ℝ))) / (16 * Q)))
        ≤
      w ({i} : Finset (Fin 3)) := by
    simpa using hi
  exact (mul_le_mul_of_nonneg_left hdiff_le (show 0 ≤ (16 : ℝ) / 9 by norm_num)).trans hi'

end TriangleVerifierScalars

end

end UniqueGames.ConstantRegime
