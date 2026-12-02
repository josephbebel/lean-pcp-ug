import Probability.FDist.TotalVariation.DataProcessingBindMap
import Games.Rao.Averages

/-!
# Averaged conditional-fiber total-variation estimates

This file proves averaged forms, over the coordinates `i ∉ S`, of the conditional-fiber estimate
in Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
applied after Rao's Corollary 27. Here `condFiberTv μ (Fine i) Coarse (Zvar i)` is the expected
total variation distance between the law of `Zvar i` given `Fine i` and its law given the coarsening
`Coarse (Fine i)`. The lemmas are statements about finite distributions and use no game structure.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {Ω F C Z : Type*}
variable [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z]

/-- If, on average over `i ∉ S`, the joint law of `(Fine i, Zvar i)` is within `δ` in total
variation of the law obtained by drawing `f` from `base i` and then `Zvar i` from its law given
`Coarse (Fine i) = Coarse f`, and the law of `Fine i` is within `η` of `base i` on average, then the
average of `condFiberTv μ (Fine i) Coarse (Zvar i)` over `i ∉ S` is at most `δ + η`. -/
theorem _root_.Probability.FDist.avgOutside_condFiberTv_le_of_joint_bind_coarse_base
    {n : ℕ} (S : Finset (Fin n))
    (μ : FDist Ω)
    (Fine : Fin n → Ω → F)
    (Coarse : F → C)
    (Zvar : Fin n → Ω → Z) [Nonempty Z]
    (base : Fin n → FDist F)
    {δ η : ℝ}
    (hjoint :
      avgOutside S
        (fun i =>
          FDist.tv
            (μ.map fun ω => (Fine i ω, Zvar i ω))
            ((base i).bind fun f =>
              (FDist.condLawGivenCoarse μ (Fine i) Coarse (Zvar i) (Coarse f)).map
                fun z => (f, z)))
        ≤ δ)
    (hbase :
      avgOutside S (fun i => FDist.tv (μ.map (Fine i)) (base i)) ≤ η) :
    avgOutside S
      (fun i => FDist.condFiberTv μ (Fine i) Coarse (Zvar i)) ≤ δ + η := by
  classical
  let cfTv : Fin n → ℝ := fun i =>
    FDist.condFiberTv μ (Fine i) Coarse (Zvar i)
  let jointTv : Fin n → ℝ := fun i =>
    FDist.tv
      (μ.map fun ω => (Fine i ω, Zvar i ω))
      ((base i).bind fun f =>
        (FDist.condLawGivenCoarse μ (Fine i) Coarse (Zvar i) (Coarse f)).map
          fun z => (f, z))
  let baseTv : Fin n → ℝ := fun i => FDist.tv (μ.map (Fine i)) (base i)
  have hpoint : ∀ i : Fin n, i ∉ S → cfTv i ≤ jointTv i + baseTv i := by
    intro i _hi
    dsimp [cfTv, jointTv, baseTv]
    exact FDist.condFiberTv_le_tv_joint_bind_coarse_base_det
      μ (Fine i) Coarse (Zvar i) (base i)
  calc
    avgOutside S (fun i => FDist.condFiberTv μ (Fine i) Coarse (Zvar i))
        = avgOutside S cfTv := by rfl
    _ ≤ avgOutside S (fun i => jointTv i + baseTv i) :=
        avgOutside_le_avgOutside_of_forall_le S cfTv (fun i => jointTv i + baseTv i)
          hpoint
    _ = avgOutside S jointTv + avgOutside S baseTv := by
        rw [avgOutside_add]
    _ ≤ δ + η := by
        exact add_le_add (by simpa [jointTv] using hjoint) (by simpa [baseTv] using hbase)

/-- The case of `avgOutside_condFiberTv_le_of_joint_bind_coarse_base` with the mixed base for
coordinate `i`: draw the coarse value `Coarse (Fine i)` from `μ`, then the fine value from `base₀`
conditioned on that coarse value. If the joint-law comparison against this base is at most `δ` on
average and the law of `Fine i` is within `β` of `base₀` on average, the average conditional-fiber
total variation is at most `δ + 2β`. -/
theorem _root_.Probability.FDist.avgOutside_condFiberTv_le_of_joint_mixed_coarse_base
    {n : ℕ} (S : Finset (Fin n))
    (μ : FDist Ω)
    (Fine : Fin n → Ω → F)
    (Coarse : F → C)
    (Zvar : Fin n → Ω → Z) [Nonempty Z]
    (base₀ : FDist F) [Nonempty F]
    {δ β : ℝ}
    (hjoint :
      avgOutside S
        (fun i =>
          FDist.tv
            (μ.map fun ω => (Fine i ω, Zvar i ω))
            ((((μ.map fun ω => Coarse (Fine i ω)).bind fun c =>
                FDist.condLawGiven base₀ Coarse id c).bind fun f =>
              (FDist.condLawGivenCoarse μ (Fine i) Coarse (Zvar i) (Coarse f)).map
                fun z => (f, z))))
        ≤ δ)
    (hcoord :
      avgOutside S (fun i => FDist.tv (μ.map (Fine i)) base₀) ≤ β) :
    avgOutside S
      (fun i => FDist.condFiberTv μ (Fine i) Coarse (Zvar i)) ≤ δ + 2 * β := by
  classical
  let mixedBase : Fin n → FDist F := fun i =>
    (μ.map fun ω => Coarse (Fine i ω)).bind fun c =>
      FDist.condLawGiven base₀ Coarse id c
  let coordTv : Fin n → ℝ := fun i => FDist.tv (μ.map (Fine i)) base₀
  let mixedTv : Fin n → ℝ := fun i => FDist.tv (μ.map (Fine i)) (mixedBase i)
  have hmixed_point : ∀ i : Fin n, i ∉ S → mixedTv i ≤ 2 * coordTv i := by
    intro i _hi
    have hmix :=
      FDist.tv_le_coarse_mixed_base_add_two_tv_det
        (source := μ.map (Fine i))
        (base := base₀)
        (Coarse := Coarse)
    simpa [mixedTv, mixedBase, coordTv, FDist.map_map] using hmix
  have hmixed :
      avgOutside S mixedTv ≤ 2 * β := by
    calc
      avgOutside S mixedTv ≤ avgOutside S (fun i => 2 * coordTv i) :=
        avgOutside_le_avgOutside_of_forall_le S mixedTv (fun i => 2 * coordTv i)
          hmixed_point
      _ = 2 * avgOutside S coordTv := by
        rw [avgOutside_const_mul]
      _ ≤ 2 * β := by
        exact mul_le_mul_of_nonneg_left (by simpa [coordTv] using hcoord) (by norm_num)
  exact
    FDist.avgOutside_condFiberTv_le_of_joint_bind_coarse_base
      S μ Fine Coarse Zvar mixedBase
      (by simpa [mixedBase] using hjoint)
      (by simpa [mixedTv] using hmixed)

end

end

end Games.Rao
