import UniqueGames.ConstantRegime.Triangle.Verifier.EdgeAcceptance

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.Decoding

Named decoding consequences for the concrete triangle verifier.

The one-proof theorem turns weighted triangle acceptance at least `ε` above baseline into
a singleton mass of at least `(16 / 9) * ε`. The two-proof theorem assumes the stated
acceptance upper bound by aligned line masses and yields a label whose two endpoint masses
are each at least `((32 / 9) * ε)^2`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleNamedDecoding

variable {n2 n3 n4 : ℕ}

theorem triangle_oneProof_decoding
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (Q : ℕ)
    (w : Finset (Fin 3) → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hzero : w ∅ = 1 / Q)
    (ε : ℝ)
    (hacc :
      triangleRawBaseline Q + ε
        ≤
      triangleLazyWeightedAcceptance
        (n2 := n2) (n3 := n3) (n4 := n4)
        a b u v 0 w) :
    ∃ i : Fin 3,
      (16 : ℝ) / 9 * ε ≤ w ({i} : Finset (Fin 3)) := by
  by_cases hεpos : 0 < ε
  · have hacc' :
        triangleRawBaseline Q
          <
        triangleLazyWeightedAcceptance
          (n2 := n2) (n3 := n3) (n4 := n4)
          a b u v 0 w := by
      linarith
    obtain ⟨i, hi⟩ :=
      exists_triangle_label_of_rawAcceptance_above_baseline
        (n2 := n2) (n3 := n3) (n4 := n4)
        (a := a) (b := b) (u := u) (v := v) (Q := Q) (w := w)
        ha hb hab hu hv hw_nonneg hsum hzero hacc'
    refine ⟨i, ?_⟩
    have hεbound :
        ε ≤
          triangleLazyWeightedAcceptance
            (n2 := n2) (n3 := n3) (n4 := n4)
            a b u v 0 w
            - triangleRawBaseline Q := by
      linarith
    have hmul :
        (16 : ℝ) / 9 * ε
          ≤
        (16 : ℝ) / 9 *
          (triangleLazyWeightedAcceptance
              (n2 := n2) (n3 := n3) (n4 := n4)
              a b u v 0 w
            - triangleRawBaseline Q) := by
      have hfac : 0 ≤ (16 : ℝ) / 9 := by norm_num
      exact mul_le_mul_of_nonneg_left hεbound hfac
    exact hmul.trans hi
  · refine ⟨0, ?_⟩
    have hεnonpos : ε ≤ 0 := le_of_not_gt hεpos
    have hmul_nonpos : (16 : ℝ) / 9 * ε ≤ 0 := by
      nlinarith
    exact hmul_nonpos.trans (hw_nonneg ({0} : Finset (Fin 3)))

theorem triangle_twoProof_decoding
    (σ : Equiv.Perm (Fin 3))
    (Q : ℕ)
    (mu mv : Fin 3 → ℝ)
    (acc ε : ℝ)
    (hmu : ∀ i : Fin 3, 0 ≤ mu i)
    (hmv : ∀ i : Fin 3, 0 ≤ mv i)
    (hmu_le_one : ∀ i : Fin 3, mu i ≤ 1)
    (hmv_le_one : ∀ i : Fin 3, mv i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hupper :
      acc ≤
        triangleEdgeBaseline Q
          + (3 : ℝ) / 32 * ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i)))
    (hacc : triangleEdgeBaseline Q + ε ≤ acc) :
    ∃ i : Fin 3,
      (((32 : ℝ) / 9) * ε) ^ 2 ≤ mu i ∧
      (((32 : ℝ) / 9) * ε) ^ 2 ≤ mv (σ i) := by
  exact exists_aligned_label_with_sq_mass_of_edgeAcceptance
    (σ := σ) (Q := Q) (mu := mu) (mv := mv) (acc := acc) (ε := ε)
    hmu hmv hmu_le_one hmv_le_one hε_nonneg hupper hacc

end TriangleNamedDecoding

end

end UniqueGames.ConstantRegime
