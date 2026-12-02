import Probability.FDist.Information.ConditionalMutualInfo
import Probability.FDist.Pi.Disintegration

/-!
# Data processing for conditional fibers

Deterministic postprocessing of the fiber variable does not increase the conditional-fiber
total-variation distance `condFiberTv` (`condFiberTv_map_le`) or relative entropy
`condFiberRelEnt` (`condFiberRelEnt_map_le`), and neither does extending it by a common kernel
(`condFiberTv_bind_right_le`). These are applied after the fixed-event small-support estimate in
Rao's parallel-repetition argument (Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*).
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {Ω F C Z W V : Type*}
variable [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] [Fintype W] [Fintype V]
variable [DecidableEq F] [DecidableEq C] [DecidableEq W]

/-- Conditional laws commute with deterministic postprocessing of the conditioned variable on
positive fibers. -/
theorem condLawGiven_map_of_fine_pos
    (μ : FDist Ω) (Fine : Ω → F) (Zvar : Ω → Z) [Nonempty Z]
    [Nonempty W] (g : Z → W) (f : F)
    (hf : (μ.map Fine).p f ≠ 0) :
    (condLawGiven μ Fine Zvar f).map g =
      condLawGiven μ Fine (fun ω => g (Zvar ω)) f := by
  exact
    condFst_map_right_of_marginal_ne_zero
      (μ := μ)
      (Cvar := Fine)
      (Zvar := Zvar)
      (f := g)
      (c := f)
      hf

omit [DecidableEq F] in
/-- Coarse conditional laws commute with deterministic postprocessing of the conditioned variable
on positive coarse fibers. -/
theorem condLawGivenCoarse_map_of_coarse_pos
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] [Nonempty W] (g : Z → W) (c : C)
    (hc : ((μ.map Fine).map Coarse).p c ≠ 0) :
    (condLawGivenCoarse μ Fine Coarse Zvar c).map g =
      condLawGivenCoarse μ Fine Coarse (fun ω => g (Zvar ω)) c := by
  rw [condLawGivenCoarse_eq_condLawGiven_coarseVar]
  rw [condLawGivenCoarse_eq_condLawGiven_coarseVar]
  exact
    condLawGiven_map_of_fine_pos
      (μ := μ)
      (Fine := fun ω => Coarse (Fine ω))
      (Zvar := Zvar)
      (g := g)
      (f := c)
      (by
        simpa [FDist.map_map] using hc)

/-- Deterministic postprocessing of the fiber variable cannot increase conditional-fiber TV. -/
theorem condFiberTv_map_le
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] [Nonempty W] (g : Z → W) :
    condFiberTv μ Fine Coarse (fun ω => g (Zvar ω)) ≤
      condFiberTv μ Fine Coarse Zvar := by
  classical
  unfold condFiberTv fiberTv
  change
    (∑ f : F, ((μ.map Fine).p f : ℝ) *
      FDist.tv
        (condLawGiven μ Fine (fun ω => g (Zvar ω)) f)
        (condLawGivenCoarse μ Fine Coarse (fun ω => g (Zvar ω)) (Coarse f))) ≤
    ∑ f : F, ((μ.map Fine).p f : ℝ) *
      FDist.tv
        (condLawGiven μ Fine Zvar f)
        (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
  refine Finset.sum_le_sum ?_
  intro f _hf
  by_cases hfine : (μ.map Fine).p f = 0
  · have hzero : μ.probNNReal (fun a => Fine a = f) = 0 := by
      simpa [FDist.map_apply] using hfine
    simp [hzero]
  · have hcoarse : ((μ.map Fine).map Coarse).p (Coarse f) ≠ 0 :=
      map_point_ne_zero_of_point_ne_zero (μ.map Fine) Coarse hfine
    have hfine_map :
        condLawGiven μ Fine (fun ω => g (Zvar ω)) f =
          (condLawGiven μ Fine Zvar f).map g := by
      rw [condLawGiven_map_of_fine_pos μ Fine Zvar g f hfine]
    have hcoarse_map :
        condLawGivenCoarse μ Fine Coarse (fun ω => g (Zvar ω)) (Coarse f) =
          (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map g := by
      rw [condLawGivenCoarse_map_of_coarse_pos μ Fine Coarse Zvar g (Coarse f) hcoarse]
    have htv :
        FDist.tv
            ((condLawGiven μ Fine Zvar f).map g)
            ((condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map g) ≤
          FDist.tv
            (condLawGiven μ Fine Zvar f)
            (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)) :=
      tv_map_le
        (condLawGiven μ Fine Zvar f)
        (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
        g
    simpa [hfine_map, hcoarse_map] using
      mul_le_mul_of_nonneg_left htv (NNReal.coe_nonneg _)

omit [Fintype Ω] [Fintype C] [Fintype V]
    [DecidableEq F] [DecidableEq C] [DecidableEq W] in
/-- If two laws on `F × Z` have the same first marginal, then the total-variation distance
between any common pushforwards of them is at most the first-marginal-weighted distance between
their conditional laws given the first coordinate. -/
theorem tv_map_le_fiberTv_condFst_of_map_fst_eq
    [Nonempty Z] (P Q : FDist (F × Z))
    (hfst : P.map Prod.fst = Q.map Prod.fst)
    (φ : F × Z → W) :
    FDist.tv (P.map φ) (Q.map φ) ≤
      FDist.fiberTv (P.map Prod.fst) (fun f => P.condFst f) (fun f => Q.condFst f) := by
  calc
    FDist.tv (P.map φ) (Q.map φ) ≤ FDist.tv P Q := FDist.tv_map_le P Q φ
    _ =
      FDist.fiberTv (P.map Prod.fst) (fun f => P.condFst f) (fun f => Q.condFst f) :=
        FDist.tv_eq_fiberTv_condFst_of_map_fst_eq P Q hfst

/-- Deterministic postprocessing of the fiber variable cannot increase conditional-fiber KL. -/
theorem condFiberRelEnt_map_le
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] [Nonempty W] (g : Z → W) :
    condFiberRelEnt μ Fine Coarse (fun ω => g (Zvar ω)) ≤
      condFiberRelEnt μ Fine Coarse Zvar := by
  classical
  unfold condFiberRelEnt fiberRelEnt
  change
    (∑ f : F, ((μ.map Fine).p f : ℝ) *
      relEnt
        (condLawGiven μ Fine (fun ω => g (Zvar ω)) f)
        (condLawGivenCoarse μ Fine Coarse (fun ω => g (Zvar ω)) (Coarse f))) ≤
    ∑ f : F, ((μ.map Fine).p f : ℝ) *
      relEnt
        (condLawGiven μ Fine Zvar f)
        (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
  refine Finset.sum_le_sum ?_
  intro f _hf
  by_cases hfine : (μ.map Fine).p f = 0
  · have hzero : μ.probNNReal (fun a => Fine a = f) = 0 := by
      simpa [FDist.map_apply] using hfine
    simp [hzero]
  · have hcoarse : ((μ.map Fine).map Coarse).p (Coarse f) ≠ 0 :=
      map_point_ne_zero_of_point_ne_zero (μ.map Fine) Coarse hfine
    have hfine_map :
        condLawGiven μ Fine (fun ω => g (Zvar ω)) f =
          (condLawGiven μ Fine Zvar f).map g := by
      rw [condLawGiven_map_of_fine_pos μ Fine Zvar g f hfine]
    have hcoarse_map :
        condLawGivenCoarse μ Fine Coarse (fun ω => g (Zvar ω)) (Coarse f) =
          (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map g := by
      rw [condLawGivenCoarse_map_of_coarse_pos μ Fine Coarse Zvar g (Coarse f) hcoarse]
    have hrel :
        relEnt
            ((condLawGiven μ Fine Zvar f).map g)
            ((condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map g) ≤
          relEnt
            (condLawGiven μ Fine Zvar f)
            (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)) :=
      relEnt_map_le
        (condLawGiven μ Fine Zvar f)
        (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
        (condLawGiven_ac_condLawGivenCoarse_of_fine_pos μ Fine Coarse Zvar f hfine)
        g
    simpa [hfine_map, hcoarse_map] using
      mul_le_mul_of_nonneg_left hrel (NNReal.coe_nonneg _)

omit [DecidableEq C] in
/-- Extending the fiber variable by the same finite kernel does not increase conditional-fiber
total variation: if `Full = (Base, V)` with `V` drawn from `K Base` in both the fine and the
coarse conditional laws, then `condFiberTv` for `Full` is at most that for `Base`.

After Rao's Claim 30 this adds the remaining views to a fixed variable without increasing the
distance. -/
theorem condFiberTv_bind_right_le
    {B : Type*} [Fintype B] [Nonempty B] [Nonempty V]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Base : Ω → B) (Full : Ω → B × V)
    (K : B → FDist V)
    (hFine : ∀ f, (μ.map Fine).p f ≠ 0 →
      condLawGiven μ Fine Full f =
        (condLawGiven μ Fine Base f).bind fun b => (K b).map fun v => (b, v))
    (hCoarse : ∀ f, (μ.map Fine).p f ≠ 0 →
      condLawGivenCoarse μ Fine Coarse Full (Coarse f) =
        (condLawGivenCoarse μ Fine Coarse Base (Coarse f)).bind fun b =>
          (K b).map fun v => (b, v)) :
    condFiberTv μ Fine Coarse Full ≤ condFiberTv μ Fine Coarse Base := by
  classical
  unfold condFiberTv fiberTv
  refine Finset.sum_le_sum ?_
  intro f _hf
  by_cases hfine : (μ.map Fine).p f = 0
  · have hzero : μ.probNNReal (fun a => Fine a = f) = 0 := by
      simpa [FDist.map_apply] using hfine
    simp [hzero]
  · have htv :
        FDist.tv
            ((condLawGiven μ Fine Base f).bind fun b => (K b).map fun v => (b, v))
            ((condLawGivenCoarse μ Fine Coarse Base (Coarse f)).bind fun b =>
              (K b).map fun v => (b, v)) ≤
          FDist.tv
            (condLawGiven μ Fine Base f)
            (condLawGivenCoarse μ Fine Coarse Base (Coarse f)) :=
      FDist.tv_bind_le
        (condLawGiven μ Fine Base f)
        (condLawGivenCoarse μ Fine Coarse Base (Coarse f))
        (fun b => (K b).map fun v => (b, v))
    have hfine_full := hFine f hfine
    have hcoarse_full := hCoarse f hfine
    simpa [hfine_full, hcoarse_full] using
      mul_le_mul_of_nonneg_left htv (NNReal.coe_nonneg _)

end FDist

end

end Probability
