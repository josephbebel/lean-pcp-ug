import UniqueGames.ConstantRegime.Triangle.Verifier.LineMassDecoder

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.CosetDecoder

One-proof triangle decoding from an explicit line-mass acceptance bound.

The theorem assumes acceptance is at most the triangle baseline plus `(3 / 32)`
times the sum of the three dictator-line masses. Under the stated pairing
nondegeneracy assumption, an excess `ε` above baseline yields a quotient decoder
on one of those lines with agreement at least `(32 / 9) * ε`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleOneProofEndpoint

variable {n1 n2 n3 n4 : ℕ}

local notation "G1" => G n1 [n2, n3, n4]
local notation "V1'" => V1 n1

theorem triangle_oneProof_cosetDecoder_of_acceptanceBound
    (hB : dictatorMassPairingFlipNondegenerate (n1 := n1) (tailDims := [n2, n3, n4]))
    (F : G1 → V1')
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (Q : ℕ)
    (acc ε : ℝ)
    (hupper :
      acc ≤
        triangleRawBaseline Q
          + (3 : ℝ) / 32 *
            ∑ i : Fin 3,
              dictatorMassLambdaMass
                (n1 := n1) (tailDims := [n2, n3, n4])
                F (triangleBasisGenerator a b u v i))
    (hacc : triangleRawBaseline Q + ε ≤ acc) :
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
  let M : Fin 3 → ℝ := fun i =>
    dictatorMassLambdaMass
      (n1 := n1) (tailDims := [n2, n3, n4])
      F (triangleBasisGenerator a b u v i)
  have hupper' :
      acc ≤ triangleRawBaseline Q + (3 : ℝ) / 32 * ∑ i : Fin 3, M i := by
    simpa [M] using hupper
  have hM :
      ∀ i : Fin 3,
        M i ≤
          dictatorMassLambdaMass
            (n1 := n1) (tailDims := [n2, n3, n4])
            F (triangleBasisGenerator a b u v i) := by
    intro i
    rfl
  exact triangle_oneProof_decoder_of_lineMassBound
    (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4)
    (hB := hB) (F := F) (a := a) (b := b) (u := u) (v := v)
    (Q := Q) (acc := acc) (ε := ε) (M := M) hupper' hacc hM

end TriangleOneProofEndpoint

end

end UniqueGames.ConstantRegime
