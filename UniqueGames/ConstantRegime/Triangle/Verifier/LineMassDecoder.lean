import UniqueGames.ConstantRegime.Decoding.DictatorMass
import UniqueGames.ConstantRegime.Triangle.Verifier.Decoding

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.LineMassDecoder

Concrete decoding from triangle line-mass bounds.

Given an acceptance bound by the triangle baseline plus `(3 / 32) * ∑ i, M i`,
and bounds of each `M i` by the corresponding dictator-line mass, an excess `ε`
above baseline yields a quotient decoder with agreement at least `(32 / 9) * ε`.
The decoder theorem assumes nondegeneracy of the flipped dictator-mass pairing.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleLineMassToDecoder

variable {n1 n2 n3 n4 : ℕ}

local notation "G1" => G n1 [n2, n3, n4]
local notation "V1'" => V1 n1

theorem exists_triangle_lineMass_ge_third
    (M : Fin 3 → ℝ)
    (ε : ℝ)
    (hsum : (32 : ℝ) / 3 * ε ≤ ∑ i : Fin 3, M i) :
    ∃ i : Fin 3, (32 : ℝ) / 9 * ε ≤ M i := by
  have hsum' :
      (32 : ℝ) / 3 * ε ≤ M 0 + M 1 + M 2 := by
    rw [Fin.sum_univ_three] at hsum
    exact hsum
  by_cases h0 : (32 : ℝ) / 9 * ε ≤ M 0
  · exact ⟨0, h0⟩
  by_cases h1 : (32 : ℝ) / 9 * ε ≤ M 1
  · exact ⟨1, h1⟩
  refine ⟨2, ?_⟩
  have h0' : M 0 < (32 : ℝ) / 9 * ε := by linarith
  have h1' : M 1 < (32 : ℝ) / 9 * ε := by linarith
  linarith

theorem triangle_oneProof_decoder_of_lineMassBound
    (hB : dictatorMassPairingFlipNondegenerate (n1 := n1) (tailDims := [n2, n3, n4]))
    (F : G1 → V1')
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (Q : ℕ)
    (acc ε : ℝ)
    (M : Fin 3 → ℝ)
    (hupper :
      acc ≤
        triangleRawBaseline Q + (3 : ℝ) / 32 * ∑ i : Fin 3, M i)
    (hacc : triangleRawBaseline Q + ε ≤ acc)
    (hM :
      ∀ i : Fin 3,
        M i ≤
          dictatorMassLambdaMass
            (n1 := n1) (tailDims := [n2, n3, n4])
            F (triangleBasisGenerator a b u v i)) :
    ∃ i : Fin 3,
      ∃ g :
        (G1 ⧸
          (R
            (n1 := n1)
            (tailDims := [n2, n3, n4])
            (triangleBasisGenerator a b u v i)).toAddSubgroup) → V1',
        cosetAgreeProb
            (R :=
              (R
                (n1 := n1)
                (tailDims := [n2, n3, n4])
                (triangleBasisGenerator a b u v i)).toAddSubgroup)
            (F := F) g
          ≥
        (32 : ℝ) / 9 * ε := by
  have hsumMass :
      (32 : ℝ) / 3 * ε ≤ ∑ i : Fin 3, M i := by
    linarith
  obtain ⟨i, hi⟩ := exists_triangle_lineMass_ge_third (M := M) (ε := ε) hsumMass
  have hmass :
      (32 : ℝ) / 9 * ε
        ≤
      dictatorMassLambdaMass
        (n1 := n1) (tailDims := [n2, n3, n4])
        F (triangleBasisGenerator a b u v i) := by
    exact hi.trans (hM i)
  rcases exists_coset_decoder_of_dictator_mass
      (n1 := n1) (tailDims := [n2, n3, n4])
      (hB := hB) (F := F)
      (y := triangleBasisGenerator a b u v i)
      ((32 : ℝ) / 9 * ε) hmass with ⟨g, hg⟩
  exact ⟨i, g, hg⟩

end TriangleLineMassToDecoder

end

end UniqueGames.ConstantRegime
