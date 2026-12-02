import PCP.MRTwoQuery.Statements.Core

/-!
# Theorem 5 of Moshkovitz–Raz in the low-error regime: the statement

The objects that Theorem 5 of Moshkovitz–Raz ("Two Query PCP with Sub-Constant Error")
provides in the low-error regime, and the derivation of the low-regime case of Theorem 10 from
them. The constructions in `PCP.MRTwoQuery.LowRegime.BandPGame` and
`PCP.MRTwoQuery.LowRegime.BandPFamily` produce these objects, and `theorem5_main` (in
`PCP.MRTwoQuery.LowRegime.Citation`) assembles them.

* `Theorem5LowRegimeVerifier n ε`: a two-query projection-test PCP verifier for
  `SizedThreeSAT n` at a single target error `ε`, given as a `φ`-indexed
  `PCP.ProjectionLabelCoverMultigraph` that is regular, perfectly complete and `ε`-sound. This is
  what Theorem 5 promises: "the PCP verifier makes two-query projection tests".
* `Theorem5LowRegimeProjectionPCPFamily β ε`: such verifiers for every `n` past a threshold `N`
  with `ε n ≤ 1/(log n)^β`, with size and alphabet bounds of the same shape as those of
  `Theorem10AssemblyData`.
* `theorem5main_of_family`: such a family gives the conclusion of
  `theorem5_lowRegime_labelCover_reduction_eventual`.
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section

/--
**Theorem 5 of Moshkovitz–Raz at one `(n, ε)`.** A two-query projection-test PCP verifier for
`SizedThreeSAT n` at soundness error `ε`: for every 3SAT formula `φ` of size `n`, a
`ProjectionLabelCoverMultigraph` on fixed vertex, edge and alphabet types
`A`/`B`/`Rand`/`SigmaA`/`SigmaB` (only the edge data depends on `φ`), regular on both sides,
perfectly complete, and sound at `ε`.

The projection `project : Rand → SigmaA → Option SigmaB` says that an answer on the `A` side
determines at most one accepting answer on the `B` side, as in the paper's §1.2 description of a
two-query projection test.
-/
structure Theorem5LowRegimeVerifier (n : ℕ) (ε : ℝ) where
  A : Type
  B : Type
  SigmaA : Type
  SigmaB : Type
  Rand : Type
  fintypeA : Fintype A
  fintypeB : Fintype B
  fintypeSigmaA : Fintype SigmaA
  fintypeSigmaB : Fintype SigmaB
  fintypeRand : Fintype Rand
  decEqA : DecidableEq A
  decEqB : DecidableEq B
  decEqSigmaB : DecidableEq SigmaB
  nonemptyRand : Nonempty Rand
  leftDegree : ℕ
  rightDegree : ℕ
  leftDegree_pos : 0 < leftDegree
  rightDegree_pos : 0 < rightDegree
  /-- The projection graph of `φ`; its edges are the verifier's random strings `Rand`. -/
  graphOf :
    PCP.SizedThreeSAT n → PCP.ProjectionLabelCoverMultigraph A B Rand SigmaA SigmaB
  left_regular :
    ∀ φ : PCP.SizedThreeSAT n,
      @PCP.ProjectionLabelCoverMultigraph.LeftRegular A B Rand SigmaA SigmaB
        fintypeRand decEqA (graphOf φ) leftDegree
  right_regular :
    ∀ φ : PCP.SizedThreeSAT n,
      @PCP.ProjectionLabelCoverMultigraph.RightRegular A B Rand SigmaA SigmaB
        fintypeRand decEqB (graphOf φ) rightDegree
  completeness :
    ∀ φ : PCP.SizedThreeSAT n,
      PCP.sizedThreeSATSatisfiable φ → (graphOf φ).CompletelySatisfiable
  soundness :
    ∀ φ : PCP.SizedThreeSAT n,
      ¬ PCP.sizedThreeSATSatisfiable φ →
        @PCP.ProjectionLabelCoverMultigraph.ValueAtMost A B Rand SigmaA SigmaB
          fintypeRand decEqSigmaB (graphOf φ) ε

/--
**Theorem 5 of Moshkovitz–Raz, low-regime family.** A threshold `N` and constants such that
every `n ≥ max N 2` with `ε n ≤ 1/(log n)^β` has a `Theorem5LowRegimeVerifier n (ε n)` with
vertex count at most `size_C · n · 2^(overhead n) · (1/ε n)^size_p` (`overhead` sublogarithmic),
`log |Σ_A| ≤ leftAlphabet_C · (1/ε n)^leftAlphabet_p` and
`log |Σ_B| ≤ rightAlphabet_C · log(1/ε n + 2)`. This asymmetric alphabet split (as in §3.3) is
what Corollary 16 needs; the one-alphabet wording of Theorem 5 does not give it. The bounds have
the shape of those of `Theorem10AssemblyData`.
-/
structure Theorem5LowRegimeProjectionPCPFamily (β : ℝ) (ε : ℕ → ℝ) where
  N : ℕ
  overhead : ℕ → ℝ
  overhead_nonneg : ∀ n : ℕ, 0 ≤ overhead n
  overhead_sublog :
    ∀ c' : ℝ, 0 < c' → ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n → overhead n ≤ c' * PCP.logInputSize n
  size_C : ℝ
  size_p : ℝ
  size_C_pos : 0 < size_C
  size_p_nonneg : 0 ≤ size_p
  leftAlphabet_C : ℝ
  leftAlphabet_p : ℝ
  leftAlphabet_C_pos : 0 < leftAlphabet_C
  leftAlphabet_p_nonneg : 0 ≤ leftAlphabet_p
  rightAlphabet_C : ℝ
  rightAlphabet_C_pos : 0 < rightAlphabet_C
  verifierOf :
    ∀ n : ℕ, N ≤ n → 2 ≤ n → ε n ≤ 1 / Real.log n ^ β → Theorem5LowRegimeVerifier n (ε n)
  size_bound :
    ∀ (n : ℕ) (hN : N ≤ n) (h2 : 2 ≤ n) (hfloor : ε n ≤ 1 / Real.log n ^ β),
      let V := verifierOf n hN h2 hfloor
      ((@Fintype.card V.A V.fintypeA + @Fintype.card V.B V.fintypeB : ℕ) : ℝ) ≤
        size_C * (n : ℝ) * Real.rpow 2 (overhead n) *
          Real.rpow (PCP.inverseErrorScale (ε n)) size_p
  leftAlphabet_bound :
    ∀ (n : ℕ) (hN : N ≤ n) (h2 : 2 ≤ n) (hfloor : ε n ≤ 1 / Real.log n ^ β),
      let V := verifierOf n hN h2 hfloor
      PCP.logNatSize (@Fintype.card V.SigmaA V.fintypeSigmaA) ≤
        leftAlphabet_C * Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p
  rightAlphabet_bound :
    ∀ (n : ℕ) (hN : N ≤ n) (h2 : 2 ≤ n) (hfloor : ε n ≤ 1 / Real.log n ^ β),
      let V := verifierOf n hN h2 hfloor
      PCP.logNatSize (@Fintype.card V.SigmaB V.fintypeSigmaB) ≤
        rightAlphabet_C * errorLogScale (ε n)

/--
A `Theorem5LowRegimeProjectionPCPFamily` gives the conclusion of
`theorem5_lowRegime_labelCover_reduction_eventual`: past the threshold and in the low regime,
every formula `φ` has a `Theorem10LabelCoverInstanceData` instance satisfying the family's
size and alphabet bounds. The instance is the verifier's graph for `φ`.
-/
theorem theorem5main_of_family
    (β : ℝ) (ε : ℕ → ℝ) (T5 : Theorem5LowRegimeProjectionPCPFamily β ε) :
    ∃ (N : ℕ) (overhead : ℕ → ℝ), (∀ n, 0 ≤ overhead n) ∧
      (∀ c' : ℝ, 0 < c' → ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n → overhead n ≤ c' * PCP.logInputSize n) ∧
      ∃ size_C size_p : ℝ, 0 < size_C ∧ 0 ≤ size_p ∧
      ∃ leftAlphabet_C leftAlphabet_p : ℝ, 0 < leftAlphabet_C ∧ 0 ≤ leftAlphabet_p ∧
      ∃ rightAlphabet_C : ℝ, 0 < rightAlphabet_C ∧
      ∀ n : ℕ, N ≤ n → 2 ≤ n → ε n ≤ 1 / Real.log n ^ β → ∀ φ : PCP.SizedThreeSAT n,
        ∃ inst : Theorem10LabelCoverInstanceData.{0} φ (ε n),
          ((@PCP.ProjectionLabelCoverMultigraph.vertexSize
              inst.A inst.B inst.Edge inst.SigmaA inst.SigmaB inst.fintypeA inst.fintypeB
              inst.graph : ℕ) : ℝ) ≤
            size_C * (n : ℝ) * Real.rpow 2 (overhead n) *
              Real.rpow (PCP.inverseErrorScale (ε n)) size_p ∧
          PCP.logNatSize (@Fintype.card inst.SigmaA inst.fintypeSigmaA) ≤
            leftAlphabet_C * Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p ∧
          PCP.logNatSize (@Fintype.card inst.SigmaB inst.fintypeSigmaB) ≤
            rightAlphabet_C * errorLogScale (ε n) := by
  refine ⟨T5.N, T5.overhead, T5.overhead_nonneg, T5.overhead_sublog,
    T5.size_C, T5.size_p, T5.size_C_pos, T5.size_p_nonneg,
    T5.leftAlphabet_C, T5.leftAlphabet_p, T5.leftAlphabet_C_pos, T5.leftAlphabet_p_nonneg,
    T5.rightAlphabet_C, T5.rightAlphabet_C_pos,
    fun n hN h2 hfloor φ => ?_⟩
  set V := T5.verifierOf n hN h2 hfloor with hV_def
  let inst : Theorem10LabelCoverInstanceData.{0} φ (ε n) :=
    { A := V.A, B := V.B, Edge := V.Rand, SigmaA := V.SigmaA, SigmaB := V.SigmaB,
      fintypeA := V.fintypeA, fintypeB := V.fintypeB, fintypeEdge := V.fintypeRand,
      fintypeSigmaA := V.fintypeSigmaA, fintypeSigmaB := V.fintypeSigmaB,
      decEqA := V.decEqA, decEqB := V.decEqB, decEqSigmaB := V.decEqSigmaB,
      leftDegree := V.leftDegree, rightDegree := V.rightDegree,
      leftDegree_pos := V.leftDegree_pos, rightDegree_pos := V.rightDegree_pos,
      graph := V.graphOf φ,
      left_regular := V.left_regular φ,
      right_regular := V.right_regular φ,
      completeness := V.completeness φ,
      soundness := V.soundness φ }
  refine ⟨inst, ?_, ?_, ?_⟩
  · exact T5.size_bound n hN h2 hfloor
  · exact T5.leftAlphabet_bound n hN h2 hfloor
  · exact T5.rightAlphabet_bound n hN h2 hfloor

end

end
end PCP.MRTwoQuery
