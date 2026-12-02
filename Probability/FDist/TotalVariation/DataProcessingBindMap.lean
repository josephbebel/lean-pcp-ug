import Probability.FDist.TotalVariation.DataProcessingFiber
import Probability.FDist.TotalVariation.Triangle

/-!
# Data processing for binds, pushforwards and conditional fibers

Finite-distribution lemmas about binding, pushing forward and data processing, used in the
argument around Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*. A *packed* law is the joint law `base.bind fun a => (K a).map fun b => (a, b)` of a base
point and a kernel sample. The main
results express the conditional-fiber distance `condFiberTv` as a total-variation distance between
joint laws (`condFiberTv_eq_tv_joint_bind_coarse_det`), bound it after replacing the fine marginal
(`condFiberTv_le_tv_joint_bind_coarse_base_det`), and bound the cost of such a replacement by
`2 * tv` (`tv_le_coarse_mixed_base_add_two_tv_det`).
-/

namespace Probability

noncomputable section

namespace FDist

variable {Ω F C Z T : Type*}
variable [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] [Fintype T]

/-- Disintegrating along a finite observable and then applying deterministic postprocessing is
the same as directly pushing forward the original law. -/
theorem bind_condLawGiven_map_pair_eq_map_det
    (μ : FDist Ω) (Fine : Ω → F) (Zvar : Ω → Z) [Nonempty Z]
    (φ : F → Z → T) :
    (μ.map Fine).bind (fun f => (FDist.condLawGiven μ Fine Zvar f).map fun z => φ f z) =
      μ.map fun ω => φ (Fine ω) (Zvar ω) := by
  classical
  let J : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Fine := by
    dsimp [J]
    rw [FDist.map_map]
  calc
    (μ.map Fine).bind (fun f => (FDist.condLawGiven μ Fine Zvar f).map fun z => φ f z)
        =
      (J.map Prod.fst).bind (fun f => (J.condFst f).map fun z => φ f z) := by
        rw [← hJfst]
        rfl
    _ =
      ((J.map Prod.fst).bind (fun f => (J.condFst f).map fun z => (f, z))).map
        (fun p => φ p.1 p.2) := by
          symm
          rw [FDist.map_bind]
          congr
          funext f
          rw [FDist.map_map]
    _ = J.map (fun p => φ p.1 p.2) := by
          rw [FDist.bind_fst_condFst J]
    _ = μ.map fun ω => φ (Fine ω) (Zvar ω) := by
          dsimp [J]
          rw [FDist.map_map]

/-- Data processing for a kernel comparison after forgetting or recoding the base point: the
total-variation distance between the laws of `φ a b` is at most the distance between the packed
laws of `(a, b)`. -/
theorem tv_bind_kernel_map_le_packed_det
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (base : FDist α) (K L : α → FDist β) (φ : α → β → γ) :
    FDist.tv
        (base.bind fun a => (K a).map fun b => φ a b)
        (base.bind fun a => (L a).map fun b => φ a b) ≤
      FDist.tv
        (base.bind fun a => (K a).map fun b => (a, b))
        (base.bind fun a => (L a).map fun b => (a, b)) := by
  classical
  let packK : FDist (α × β) :=
    base.bind fun a => (K a).map fun b => (a, b)
  let packL : FDist (α × β) :=
    base.bind fun a => (L a).map fun b => (a, b)
  let ψ : α × β → γ := fun z => φ z.1 z.2
  have hK : packK.map ψ = base.bind fun a => (K a).map fun b => φ a b := by
    dsimp [packK, ψ]
    rw [FDist.map_bind]
    congr
    funext a
    rw [FDist.map_map]
  have hL : packL.map ψ = base.bind fun a => (L a).map fun b => φ a b := by
    dsimp [packL, ψ]
    rw [FDist.map_bind]
    congr
    funext a
    rw [FDist.map_map]
  calc
    FDist.tv
        (base.bind fun a => (K a).map fun b => φ a b)
        (base.bind fun a => (L a).map fun b => φ a b)
        =
      FDist.tv (packK.map ψ) (packL.map ψ) := by
        rw [hK, hL]
    _ ≤ FDist.tv packK packL := FDist.tv_map_le packK packL ψ

/-- Point mass of a packed kernel law at `(f, z)`. -/
theorem bind_pair_right_apply_det
    (base : FDist F) (K : F → FDist Z) (f : F) (z : Z) :
    (base.bind fun f' => (K f').map fun z' => (f', z')).p (f, z) =
      base.p f * (K f).p z := by
  classical
  rw [FDist.bind_apply]
  rw [Finset.sum_eq_single f]
  · rw [FDist.pair_right_map_apply_self]
  · intro f' _hf' hf'
    have hne : f' ≠ f := hf'
    rw [FDist.pair_right_map_apply_of_left_ne (K f') hne z]
    simp
  · intro hf
    simp at hf

/-- The total-variation distance between two packed kernel laws with the same base is the
base-weighted average distance between the kernels. -/
theorem tv_bind_pair_right_eq_fiberTv_det
    (base : FDist F) (K L : F → FDist Z) :
    FDist.tv
        (base.bind fun f => (K f).map fun z => (f, z))
        (base.bind fun f => (L f).map fun z => (f, z)) =
      FDist.fiberTv base K L := by
  classical
  unfold FDist.tv FDist.fiberTv
  rw [Fintype.sum_prod_type]
  calc
    (1 / 2 : ℝ) *
        ∑ f : F, ∑ z : Z,
          |(((base.bind fun f => (K f).map fun z => (f, z)).p (f, z) : NNReal) : ℝ) -
            (((base.bind fun f => (L f).map fun z => (f, z)).p (f, z) : NNReal) : ℝ)|
        =
      (1 / 2 : ℝ) *
        ∑ f : F, ∑ z : Z,
          |(base.p f : ℝ) * ((K f).p z : ℝ) -
            (base.p f : ℝ) * ((L f).p z : ℝ)| := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro f _hf
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [FDist.bind_pair_right_apply_det, FDist.bind_pair_right_apply_det]
        simp only [NNReal.coe_mul]
    _ =
      ∑ f : F, (base.p f : ℝ) *
        ((1 / 2 : ℝ) * ∑ z : Z, |((K f).p z : ℝ) - ((L f).p z : ℝ)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro f _hf
        calc
          (1 / 2 : ℝ) *
              ∑ z : Z,
                |(base.p f : ℝ) * ((K f).p z : ℝ) -
                  (base.p f : ℝ) * ((L f).p z : ℝ)|
              =
            (1 / 2 : ℝ) *
              ∑ z : Z, (base.p f : ℝ) *
                |((K f).p z : ℝ) - ((L f).p z : ℝ)| := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro z _hz
              rw [← mul_sub]
              rw [abs_mul]
              rw [abs_of_nonneg (NNReal.coe_nonneg (base.p f))]
          _ =
            (base.p f : ℝ) *
              ((1 / 2 : ℝ) * ∑ z : Z,
                |((K f).p z : ℝ) - ((L f).p z : ℝ)|) := by
              rw [← Finset.mul_sum]
              ring
    _ =
      ∑ f : F, (base.p f : ℝ) *
        FDist.tv (K f) (L f) := by
        rfl

/-- `condFiberTv` is the total-variation distance between the joint law of `(Fine, Z)` and the
law that samples `Fine` first and then `Z` from the conditional law given the coarse value. -/
theorem condFiberTv_eq_tv_joint_bind_coarse_det
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) [Nonempty Z] :
    FDist.condFiberTv μ Fine Coarse Zvar =
      FDist.tv
        (μ.map fun ω => (Fine ω, Zvar ω))
        ((μ.map Fine).bind fun f =>
          (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (f, z)) := by
  classical
  let J : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Fine := by
    dsimp [J]
    rw [FDist.map_map]
  have htrue :
      (μ.map Fine).bind (fun f =>
          (FDist.condLawGiven μ Fine Zvar f).map fun z => (f, z)) =
        μ.map fun ω => (Fine ω, Zvar ω) := by
    dsimp [FDist.condLawGiven]
    rw [← hJfst]
    exact FDist.bind_fst_condFst J
  unfold FDist.condFiberTv
  rw [← FDist.tv_bind_pair_right_eq_fiberTv_det]
  rw [htrue]

/-- For any law `base` of the fine variable, `condFiberTv` is at most the distance between the
joint law of `(Fine, Z)` and the law sampling `f ∼ base` and then `Z` from the coarse fiber of
`f`, plus `tv (μ.map Fine) base`. -/
theorem condFiberTv_le_tv_joint_bind_coarse_base_det
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) [Nonempty Z]
    (base : FDist F) :
    FDist.condFiberTv μ Fine Coarse Zvar ≤
      FDist.tv
        (μ.map fun ω => (Fine ω, Zvar ω))
        (base.bind fun f =>
          (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (f, z)) +
        FDist.tv (μ.map Fine) base := by
  classical
  let P : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  let K : F → FDist (F × Z) := fun f =>
    (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (f, z)
  let Iμ : FDist (F × Z) := (μ.map Fine).bind K
  let Ibase : FDist (F × Z) := base.bind K
  have hcond :
      FDist.condFiberTv μ Fine Coarse Zvar = FDist.tv P Iμ := by
    simpa [P, K, Iμ] using
      FDist.condFiberTv_eq_tv_joint_bind_coarse_det μ Fine Coarse Zvar
  have hbase : FDist.tv Ibase Iμ ≤ FDist.tv base (μ.map Fine) := by
    simpa [Ibase, Iμ, K] using
      FDist.tv_bind_le base (μ.map Fine) K
  have htri : FDist.tv P Iμ ≤ FDist.tv P Ibase + FDist.tv Ibase Iμ :=
    FDist.tv_triangle P Ibase Iμ
  calc
    FDist.condFiberTv μ Fine Coarse Zvar =
        FDist.tv P Iμ := hcond
    _ ≤ FDist.tv P Ibase + FDist.tv Ibase Iμ := htri
    _ ≤ FDist.tv P Ibase + FDist.tv base (μ.map Fine) := by
        exact add_le_add (le_refl (FDist.tv P Ibase)) hbase
    _ =
        FDist.tv P Ibase + FDist.tv (μ.map Fine) base := by
        rw [FDist.tv_comm base (μ.map Fine)]

/-- Disintegrating a law by a deterministic coarse variable and then forgetting the coarse tag
reconstructs the original law. -/
theorem coarse_bind_condLawGiven_id_eq_self_det
    (base : FDist F) (Coarse : F → C) [Nonempty F] :
    (base.map Coarse).bind (fun c => FDist.condLawGiven base Coarse id c) = base := by
  classical
  have h :=
    FDist.bind_condLawGiven_map_pair_eq_map_det
      base Coarse id (fun _c f => f)
  calc
    (base.map Coarse).bind (fun c => FDist.condLawGiven base Coarse id c) =
        (base.map Coarse).bind
          (fun c => (FDist.condLawGiven base Coarse id c).map fun f => f) := by
      congr
      funext c
      change FDist.condLawGiven base Coarse id c =
        (FDist.condLawGiven base Coarse id c).map id
      rw [FDist.map_id]
    _ = base.map (fun f => f) := h
    _ = base.map id := by
      rfl
    _ = base := by
      rw [FDist.map_id]

/-- Keeping the coarse marginal of `source` but using the conditional fine fibers of `base`
changes `source` by at most `2 * tv source base`. -/
theorem tv_le_coarse_mixed_base_add_two_tv_det
    (source base : FDist F) (Coarse : F → C) [Nonempty F] :
    FDist.tv source
        ((source.map Coarse).bind fun c => FDist.condLawGiven base Coarse id c) ≤
      2 * FDist.tv source base := by
  classical
  let mixedSource : FDist F :=
    (source.map Coarse).bind fun c => FDist.condLawGiven base Coarse id c
  let mixedBase : FDist F :=
    (base.map Coarse).bind fun c => FDist.condLawGiven base Coarse id c
  have hmixedBase : mixedBase = base := by
    simpa [mixedBase] using FDist.coarse_bind_condLawGiven_id_eq_self_det base Coarse
  have htriangle :
      FDist.tv source mixedSource ≤ FDist.tv source base + FDist.tv base mixedSource :=
    FDist.tv_triangle source base mixedSource
  have hbaseMixed :
      FDist.tv base mixedSource ≤ FDist.tv base source := by
    calc
      FDist.tv base mixedSource = FDist.tv mixedBase mixedSource := by
        rw [hmixedBase]
      _ ≤ FDist.tv (base.map Coarse) (source.map Coarse) := by
        simpa [mixedBase, mixedSource] using
          FDist.tv_bind_le (base.map Coarse) (source.map Coarse)
            (fun c => FDist.condLawGiven base Coarse id c)
      _ ≤ FDist.tv base source := by
        exact FDist.tv_map_le base source Coarse
  calc
    FDist.tv source mixedSource ≤
        FDist.tv source base + FDist.tv base mixedSource := htriangle
    _ ≤ FDist.tv source base + FDist.tv base source := by
        exact add_le_add (le_refl (FDist.tv source base)) hbaseMixed
    _ = 2 * FDist.tv source base := by
        rw [FDist.tv_comm base source]
        ring

end FDist

end

end Probability
