import Invariance.Mossel.SmoothedTheorem.LowDegreeMoment
import Invariance.Mossel.SmoothedTheorem.Final

/-!
# Mossel's Theorem 4.2 for an arbitrary source function

`smoothedTheorem_orderedHybrid_exists_constants` is stated for a vector coefficient model `Q`.
This file specializes the source side to an arbitrary finite vector-valued function `F` on the
product space, by expanding `F` in a complete source tensor-prefix basis; the target side is the
resulting coefficient model evaluated in the replacement basis. The source term in the
conclusion is then `F` itself, as in Mossel's Theorem 4.2, and the second-moment hypotheses on
the low-degree parts follow from `F` taking values in `[0,1]^k`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The `ζ = trunc` conclusion of Mossel's Theorem 4.2 for a source function `F`, with `Q` the
expansion of `F` in the complete source basis and constants `c, C > 0`: for `0 < γ < 1`,
`0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`, if `F` and the target evaluation of
`Q` take values in `[0,1]^k`, every low-degree influence of `Q` is at most `τ`, its low-degree
variance is at most `1` and its high-degree variance is at most `e^{-2γd}`, then the source
average of `ζ(F)` and the target average of `ζ(Q)` differ by at most `C τ^{cγ/K}`.
-/
def CompleteSourceTruncSmoothedEndpoint
    (F : NonemptyTensorPowerType Ω (n + 1) → Fin k → ℝ)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (K c C : ℝ) : Prop :=
  let Q :=
    CompleteFiniteOrthonormalEnsemble.vectorPrefixCoefficientModel ER (n + 1) F
  0 < c ∧ 0 < C ∧
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      let d := smoothedTruncationPowerDegree c K τ
      (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
        0 ≤ F x j ∧ F x j ≤ 1) →
      (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
        0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
      (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
      Q.lowDegreeVariance d ≤ 1 →
      Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => trunc (F x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (Q.tensorPrefixEval PS ES x))|
        ≤ C * τ ^ (c * γ / K)

/--
The `χ = truncProd` conclusion of Mossel's Theorem 4.2 for a source function `F`, with `Q` the
expansion of `F` in the complete source basis and constants `c, C > 0`: for `0 < γ < 1`,
`0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`, if every low-degree influence of
`Q` is at most `τ`, its low-degree variance is at most `1` and its high-degree variance is at
most `e^{-2γd}`, then the source average of `χ(F)` and the target average of `χ(Q)` differ by
at most `C τ^{cγ/K}`.
-/
def CompleteSourceProductSmoothedEndpoint
    (F : NonemptyTensorPowerType Ω (n + 1) → Fin k → ℝ)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (K c C : ℝ) : Prop :=
  let Q :=
    CompleteFiniteOrthonormalEnsemble.vectorPrefixCoefficientModel ER (n + 1) F
  0 < c ∧ 0 < C ∧
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      let d := smoothedTruncationPowerDegree c K τ
      (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
      Q.lowDegreeVariance d ≤ 1 →
      Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => truncProd (F x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (Q.tensorPrefixEval PS ES x))|
        ≤ C * τ ^ (c * γ / K)

/--
Mossel's Theorem 4.2 for an arbitrary source function `F`. If every nonzero atom of every
coordinate law has mass at least `α > 0` and the complete source bases and the target bases
agree in their moments up to degree two, there is `K₀` such that for every `K ≥ K₀` both
`CompleteSourceTruncSmoothedEndpoint` and `CompleteSourceProductSmoothedEndpoint` hold for some
constants.
-/
theorem smoothedTheorem_completeSource_exists_constants
    (F : NonemptyTensorPowerType Ω (n + 1) → Fin k → ℝ)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i)
        ((CompleteFiniteOrthonormalEnsemble.sequenceEnsemble ER i).basis)
        (ES i).basis)
    (hα0 : 0 < α) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      (∃ cζ Cζ : ℝ,
        CompleteSourceTruncSmoothedEndpoint F PR PS ER ES K cζ Cζ) ∧
      (∃ cχ Cχ : ℝ,
        CompleteSourceProductSmoothedEndpoint F PR PS ER ES K cχ Cχ) := by
  let Q :=
    CompleteFiniteOrthonormalEnsemble.vectorPrefixCoefficientModel ER (n + 1) F
  let ERbasis : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m :=
    CompleteFiniteOrthonormalEnsemble.sequenceEnsemble ER
  rcases
    VectorMultilinearCoefficientModel.smoothedTheorem_orderedHybrid_exists_constants
      Q PR PS ERbasis ES hatomR hatomS hmatch hα0 with
    ⟨K₀, hK₀⟩
  refine ⟨K₀, ?_⟩
  intro K hK
  rcases hK₀ K hK with ⟨hζ, hχ⟩
  constructor
  · rcases hζ with ⟨cζ, Cζ, hcζ, hCζ, hζend⟩
    refine ⟨cζ, Cζ, hcζ, hCζ, ?_⟩
    intro γ τ hγ0 hγ1 hτ0 hτhalf d hF htarget hsmall hvar htail
    have hsource :
        Q.tensorPrefixEval PR ERbasis = F := by
      rw [show Q.tensorPrefixEval PR ERbasis =
          (fun x : NonemptyTensorPowerType Ω (n + 1) => fun j : Fin k =>
            ((Q.coord j).tensorPrefixEval PR ERbasis x)) by rfl]
      simpa [Q, ERbasis] using
        CompleteFiniteOrthonormalEnsemble.vectorPrefixEval_vectorPrefixCoefficientModel
          ER (n + 1) F
    have hsourceRange :
        ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PR ERbasis x j ∧
            Q.tensorPrefixEval PR ERbasis x j ≤ 1 := by
      simpa [hsource] using hF
    have hlowR : ∀ j : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).secondMoment
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              Q.lowDegreeTensorPrefixEval PR ERbasis d x j)
          ≤ 1 := by
      intro j
      simpa [Q, ERbasis] using
        CompleteFiniteOrthonormalEnsemble.secondMoment_lowDegreeVectorPrefixEval_coord_le_one_of_source_mem_Icc
          (Pseq := PR) (Rseq := PR) ER ERbasis (n + 1) F hF d j
    have hlowS : ∀ j : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).secondMoment
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              Q.lowDegreeTensorPrefixEval PS ES d x j)
          ≤ 1 := by
      intro j
      simpa [Q] using
        CompleteFiniteOrthonormalEnsemble.secondMoment_lowDegreeVectorPrefixEval_coord_le_one_of_source_mem_Icc
          (Pseq := PR) (Rseq := PS) ER ES (n + 1) F hF d j
    have hbound :=
      hζend γ τ hγ0 hγ1 hτ0 hτhalf hsourceRange htarget
        hlowR hlowS hsmall hvar htail
    simpa [hsource] using hbound
  · rcases hχ with ⟨cχ, Cχ, hcχ, hCχ, hχend⟩
    refine ⟨cχ, Cχ, hcχ, hCχ, ?_⟩
    intro γ τ hγ0 hγ1 hτ0 hτhalf d hsmall hvar htail
    have hsource :
        Q.tensorPrefixEval PR ERbasis = F := by
      rw [show Q.tensorPrefixEval PR ERbasis =
          (fun x : NonemptyTensorPowerType Ω (n + 1) => fun j : Fin k =>
            ((Q.coord j).tensorPrefixEval PR ERbasis x)) by rfl]
      simpa [Q, ERbasis] using
        CompleteFiniteOrthonormalEnsemble.vectorPrefixEval_vectorPrefixCoefficientModel
          ER (n + 1) F
    have hbound :=
      hχend γ τ hγ0 hγ1 hτ0 hτhalf hsmall hvar htail
    simpa [hsource] using hbound

end

end Invariance.Mossel
