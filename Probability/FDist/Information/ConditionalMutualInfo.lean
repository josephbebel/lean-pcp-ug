import Probability.FDist.Disintegration
import Probability.FDist.Information.RelativeEntropy

/-!
# Finite conditional-fiber information estimates

For a base distribution on `F` and two families of laws `K f`, `L f` on `Z`, this file defines the
weighted relative entropy `fiberRelEnt` and weighted total variation `fiberTv`, and proves
Pinsker's inequality combined with Cauchy–Schwarz: the weighted average of the fiber total
variation distances is at most the square root of the weighted fiber relative entropy.

The main application is to a random variable `Fine` and a coarsening `Coarse ∘ Fine`:
`condFiberRelEnt` is the average over `f` of the relative entropy of the law of `Zvar` given
`Fine = f` against its law given `Coarse (Fine) = Coarse f`, which is the conditional mutual
information `I(Zvar; Fine | Coarse ∘ Fine)`. The bound
`weighted_fiber_tv_le_sqrt_condFiberRelEnt_auto` needs no hypotheses. These estimates are used in
the formalization of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {F Z Ω C : Type*}
variable [Fintype F] [Fintype Z] [Fintype Ω] [Fintype C]

/-- Weighted relative entropy `∑ f, base(f) · D(K f ‖ L f)` of a family of fiber laws. -/
def fiberRelEnt (base : FDist F) (K L : F → FDist Z) : ℝ :=
  ∑ f, (base.p f : ℝ) * relEnt (K f) (L f)

/-- Weighted total variation `∑ f, base(f) · tv(K f, L f)` of a family of fiber laws. -/
def fiberTv (base : FDist F) (K L : F → FDist Z) : ℝ :=
  ∑ f, (base.p f : ℝ) * tv (K f) (L f)

omit [Fintype Ω] [Fintype C] in
/-- If two joint laws have the same first-coordinate marginal, their total variation is exactly
the marginal-weighted average of the total variations between the second-coordinate conditional
fibers. -/
theorem tv_eq_fiberTv_condFst_of_map_fst_eq
    [Nonempty Z] (P Q : FDist (F × Z))
    (hfst : P.map Prod.fst = Q.map Prod.fst) :
    FDist.tv P Q =
      FDist.fiberTv (P.map Prod.fst) (fun f => P.condFst f) (fun f => Q.condFst f) := by
  classical
  let base : FDist F := P.map Prod.fst
  let Ppack : FDist (F × Z) :=
    base.bind fun f => (P.condFst f).map fun z => (f, z)
  let Qpack : FDist (F × Z) :=
    base.bind fun f => (Q.condFst f).map fun z => (f, z)
  have hPpack : Ppack = P := by
    dsimp [Ppack, base]
    exact FDist.bind_fst_condFst P
  have hQpack : Qpack = Q := by
    dsimp [Qpack, base]
    rw [hfst]
    exact FDist.bind_fst_condFst Q
  have hpack :
      FDist.tv Ppack Qpack =
        FDist.fiberTv base (fun f => P.condFst f) (fun f => Q.condFst f) := by
    have happly :
        ∀ (K : F → FDist Z) (f : F) (z : Z),
          (base.bind fun f' => (K f').map fun z' => (f', z')).p (f, z) =
            base.p f * (K f).p z := by
      intro K f z
      rw [FDist.bind_apply]
      rw [Finset.sum_eq_single f]
      · rw [FDist.pair_right_map_apply_self]
      · intro f' _hf' hf'
        have hne : f' ≠ f := hf'
        rw [FDist.pair_right_map_apply_of_left_ne (K f') hne z]
        simp
      · intro hf
        simp at hf
    dsimp [Ppack, Qpack]
    unfold FDist.tv FDist.fiberTv
    rw [Fintype.sum_prod_type]
    calc
      (1 / 2 : ℝ) *
          ∑ f : F, ∑ z : Z,
            |(((base.bind fun f => (P.condFst f).map fun z => (f, z)).p (f, z) :
                NNReal) : ℝ) -
              (((base.bind fun f => (Q.condFst f).map fun z => (f, z)).p (f, z) :
                NNReal) : ℝ)|
          =
        (1 / 2 : ℝ) *
          ∑ f : F, ∑ z : Z,
            |(base.p f : ℝ) * ((P.condFst f).p z : ℝ) -
              (base.p f : ℝ) * ((Q.condFst f).p z : ℝ)| := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro f _hf
          refine Finset.sum_congr rfl ?_
          intro z _hz
          rw [happly (fun f => P.condFst f) f z, happly (fun f => Q.condFst f) f z]
          simp only [NNReal.coe_mul]
      _ =
        ∑ f : F, (base.p f : ℝ) *
          ((1 / 2 : ℝ) * ∑ z : Z,
            |((P.condFst f).p z : ℝ) - ((Q.condFst f).p z : ℝ)|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro f _hf
          calc
            (1 / 2 : ℝ) *
                ∑ z : Z,
                  |(base.p f : ℝ) * ((P.condFst f).p z : ℝ) -
                    (base.p f : ℝ) * ((Q.condFst f).p z : ℝ)|
                =
              (1 / 2 : ℝ) *
                ∑ z : Z, (base.p f : ℝ) *
                  |((P.condFst f).p z : ℝ) - ((Q.condFst f).p z : ℝ)| := by
                congr 1
                refine Finset.sum_congr rfl ?_
                intro z _hz
                rw [← mul_sub]
                rw [abs_mul]
                rw [abs_of_nonneg (NNReal.coe_nonneg (base.p f))]
            _ =
              (base.p f : ℝ) *
                ((1 / 2 : ℝ) * ∑ z : Z,
                  |((P.condFst f).p z : ℝ) - ((Q.condFst f).p z : ℝ)|) := by
                rw [← Finset.mul_sum]
                ring
      _ =
        ∑ f : F, (base.p f : ℝ) *
          FDist.tv (P.condFst f) (Q.condFst f) := by
          rfl
  calc
    FDist.tv P Q = FDist.tv Ppack Qpack := by
      rw [hPpack, hQpack]
    _ = FDist.fiberTv base (fun f => P.condFst f) (fun f => Q.condFst f) := hpack
    _ = FDist.fiberTv (P.map Prod.fst) (fun f => P.condFst f) (fun f => Q.condFst f) := by
      rfl

/-- Weighted fiber relative entropy is nonnegative if `K f` is absolutely continuous with respect
to `L f` on every fiber of positive base weight. -/
theorem fiberRelEnt_nonneg_of_support
    (base : FDist F) (K L : F → FDist Z)
    (hac : ∀ f, base.p f ≠ 0 → ∀ z, (K f).p z ≠ 0 → (L f).p z ≠ 0) :
    0 ≤ fiberRelEnt base K L := by
  classical
  unfold fiberRelEnt
  exact Finset.sum_nonneg (by
    intro f _hf
    by_cases hf : base.p f = 0
    · have hw0 : ((base.p f : NNReal) : ℝ) = 0 := by
        simp [hf]
      simp [hw0]
    · exact mul_nonneg (NNReal.coe_nonneg _) (relEnt_nonneg (K f) (L f) (hac f hf)))

/-- Pinsker plus Cauchy–Schwarz for a finite family of fiber laws: if every `K f` is absolutely
continuous with respect to `L f`, then `fiberTv base K L ≤ √(fiberRelEnt base K L)`. -/
theorem weighted_fiber_tv_le_sqrt_fiberRelEnt
    (base : FDist F) (K L : F → FDist Z)
    (hac : ∀ f z, (K f).p z ≠ 0 → (L f).p z ≠ 0) :
    fiberTv base K L ≤ Real.sqrt (fiberRelEnt base K L) := by
  classical
  let w : F → ℝ := fun f => (base.p f : ℝ)
  let e : F → ℝ := fun f => relEnt (K f) (L f)
  let t : F → ℝ := fun f => tv (K f) (L f)
  have hw : ∀ f, 0 ≤ w f := fun f => NNReal.coe_nonneg _
  have he : ∀ f, 0 ≤ e f := fun f => relEnt_nonneg (K f) (L f) (hac f)
  have hpin : ∀ f, t f ≤ Real.sqrt (e f) := by
    intro f
    exact Real.le_sqrt_of_sq_le (pinsker_loose (K f) (L f) (hac f))
  have hterm :
      ∀ f, w f * t f ≤ Real.sqrt (w f) * Real.sqrt (w f * e f) := by
    intro f
    calc
      w f * t f ≤ w f * Real.sqrt (e f) := by
        exact mul_le_mul_of_nonneg_left (hpin f) (hw f)
      _ = Real.sqrt (w f) * Real.sqrt (w f * e f) := by
        have hwe : 0 ≤ w f * e f := mul_nonneg (hw f) (he f)
        rw [Real.sqrt_mul (hw f) (e f)]
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw f)]
  have hsum :
      ∑ f, w f * t f ≤
        ∑ f, Real.sqrt (w f) * Real.sqrt (w f * e f) := by
    exact Finset.sum_le_sum (by
      intro f _hf
      exact hterm f)
  have hcauchy :
      (∑ f, Real.sqrt (w f) * Real.sqrt (w f * e f)) ≤
        Real.sqrt (∑ f, w f) * Real.sqrt (∑ f, w f * e f) := by
    exact Real.sum_sqrt_mul_sqrt_le
      (s := (Finset.univ : Finset F)) (f := fun f => w f) (g := fun f => w f * e f)
      (by
        intro f
        exact hw f)
      (by
        intro f
        exact mul_nonneg (hw f) (he f))
  have hmass : (∑ f, w f) = 1 := by
    simpa [w] using base.sum_real_p_eq_one
  calc
    fiberTv base K L = ∑ f, w f * t f := by
      rfl
    _ ≤ ∑ f, Real.sqrt (w f) * Real.sqrt (w f * e f) := hsum
    _ ≤ Real.sqrt (∑ f, w f) * Real.sqrt (∑ f, w f * e f) := hcauchy
    _ = Real.sqrt (fiberRelEnt base K L) := by
      simp [fiberRelEnt, w, e, hmass]

/-- Pinsker plus Cauchy–Schwarz for a finite family of fiber laws, requiring absolute continuity
only on fibers of positive base weight.  Zero-weight fibers may be arbitrary fallback
conditionals. -/
theorem weighted_fiber_tv_le_sqrt_fiberRelEnt_of_support
    (base : FDist F) (K L : F → FDist Z)
    (hac : ∀ f, base.p f ≠ 0 → ∀ z, (K f).p z ≠ 0 → (L f).p z ≠ 0) :
    fiberTv base K L ≤ Real.sqrt (fiberRelEnt base K L) := by
  classical
  let w : F → ℝ := fun f => (base.p f : ℝ)
  let e : F → ℝ := fun f => relEnt (K f) (L f)
  let t : F → ℝ := fun f => tv (K f) (L f)
  have hw : ∀ f, 0 ≤ w f := fun f => NNReal.coe_nonneg _
  have hwe : ∀ f, 0 ≤ w f * e f := by
    intro f
    by_cases hf : base.p f = 0
    · have hw0 : w f = 0 := by
        simp [w, hf]
      simp [hw0]
    · exact mul_nonneg (hw f) (relEnt_nonneg (K f) (L f) (hac f hf))
  have hterm :
      ∀ f, w f * t f ≤ Real.sqrt (w f) * Real.sqrt (w f * e f) := by
    intro f
    by_cases hf : base.p f = 0
    · have hw0 : w f = 0 := by
        simp [w, hf]
      simp [hw0]
    · have he : 0 ≤ e f := relEnt_nonneg (K f) (L f) (hac f hf)
      have hpin : t f ≤ Real.sqrt (e f) :=
        Real.le_sqrt_of_sq_le (pinsker_loose (K f) (L f) (hac f hf))
      calc
        w f * t f ≤ w f * Real.sqrt (e f) := by
          exact mul_le_mul_of_nonneg_left hpin (hw f)
        _ = Real.sqrt (w f) * Real.sqrt (w f * e f) := by
          rw [Real.sqrt_mul (hw f) (e f)]
          rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw f)]
  have hsum :
      ∑ f, w f * t f ≤
        ∑ f, Real.sqrt (w f) * Real.sqrt (w f * e f) := by
    exact Finset.sum_le_sum (by
      intro f _hf
      exact hterm f)
  have hcauchy :
      (∑ f, Real.sqrt (w f) * Real.sqrt (w f * e f)) ≤
        Real.sqrt (∑ f, w f) * Real.sqrt (∑ f, w f * e f) := by
    exact Real.sum_sqrt_mul_sqrt_le
      (s := (Finset.univ : Finset F)) (f := fun f => w f) (g := fun f => w f * e f)
      (by
        intro f
        exact hw f)
      hwe
  have hmass : (∑ f, w f) = 1 := by
    simpa [w] using base.sum_real_p_eq_one
  calc
    fiberTv base K L = ∑ f, w f * t f := by
      rfl
    _ ≤ ∑ f, Real.sqrt (w f) * Real.sqrt (w f * e f) := hsum
    _ ≤ Real.sqrt (∑ f, w f) * Real.sqrt (∑ f, w f * e f) := hcauchy
    _ = Real.sqrt (fiberRelEnt base K L) := by
      simp [fiberRelEnt, w, e, hmass]

/-- Law of `Zvar` conditioned on `Fine = f`.  For zero-probability `f` this is the fallback
distribution of `condFst`; weighted statements multiply those fibers by zero. -/
def condLawGiven (μ : FDist Ω) (Fine : Ω → F) (Zvar : Ω → Z) [Nonempty Z]
    (f : F) : FDist Z :=
  ((μ.map fun ω => (Fine ω, Zvar ω)).condFst f)

/-- Law of `Zvar` conditioned on `Coarse (Fine) = c`, for a coarsening `Coarse : F → C`. -/
def condLawGivenCoarse (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] (c : C) : FDist Z :=
  ((μ.map fun ω => (Coarse (Fine ω), Zvar ω)).condFst c)

omit [Fintype F] in
/-- Coarse conditional laws are just ordinary conditional laws for the composed coarse
variable. -/
theorem condLawGivenCoarse_eq_condLawGiven_coarseVar
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] (c : C) :
    condLawGivenCoarse μ Fine Coarse Zvar c =
      condLawGiven μ (fun ω => Coarse (Fine ω)) Zvar c := by
  rfl

/-- Conditioning an independent product on a variable of the first coordinate leaves the second
coordinate independent and conditions only the first coordinate. -/
theorem condLawGiven_prod_fst_event_map
    {Ω M C Z : Type*}
    [Fintype Ω] [Fintype M] [Fintype C] [Fintype Z]
    [DecidableEq C] [DecidableEq Z]
    [Nonempty Ω] [Nonempty Z]
    (μ : FDist Ω) (ν : FDist M)
    (Cvar : Ω → C) (Zvar : Ω × M → Z)
    (c : C)
    (hc : (μ.map Cvar).p c ≠ 0) :
    condLawGiven (μ.prod ν) (fun rv : Ω × M => Cvar rv.1) Zvar c =
      (((μ.map fun ω => (Cvar ω, ω)).condFst c).prod ν).map
        (fun ev => Zvar (ev.1, ev.2)) := by
  classical
  let joint : FDist (C × Z) :=
    (μ.prod ν).map fun rv : Ω × M => (Cvar rv.1, Zvar rv)
  have hmarg :
      joint.map Prod.fst = μ.map Cvar := by
    unfold joint
    rw [FDist.map_map]
    exact FDist.prod_map_fst_fn μ ν Cvar
  have hjoint : (joint.map Prod.fst).p c ≠ 0 := by
    rw [hmarg]
    exact hc
  apply FDist.ext
  intro z
  unfold condLawGiven
  change (joint.condFst c).p z =
    ((((μ.map fun ω => (Cvar ω, ω)).condFst c).prod ν).map
      (fun ev => Zvar (ev.1, ev.2))).p z
  rw [FDist.condFst_apply_of_marginal_ne_zero joint c hjoint z]
  rw [hmarg]
  unfold joint
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_div]
  conv_rhs =>
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  have hpairMarg :
      ((μ.map fun ω => (Cvar ω, ω)).map Prod.fst).p c ≠ 0 := by
    rw [FDist.map_map]
    exact hc
  have hden : μ.probNNReal (fun a => Cvar a = c) ≠ 0 := by
    simpa [FDist.map_apply] using hc
  by_cases hC : Cvar ω = c
  · have hcond :
        ((μ.map fun ω => (Cvar ω, ω)).condFst c).p ω =
          μ.p ω / (μ.map Cvar).p c := by
      have hnumer :
          (μ.map fun ω => (Cvar ω, ω)).p (c, ω) = μ.p ω := by
        rw [FDist.map_apply]
        unfold FDist.probNNReal
        rw [Finset.sum_eq_single ω]
        · simp [hC]
        · intro ω' _hω' hne
          have hpair : (Cvar ω', ω') ≠ (c, ω) := by
            intro hp
            exact hne (Prod.ext_iff.mp hp).2
          simp [hpair]
        · intro hmem
          simp at hmem
      have hdenom :
          ((μ.map fun ω => (Cvar ω, ω)).map Prod.fst).p c =
            (μ.map Cvar).p c := by
        rw [FDist.map_map]
      rw [FDist.condFst_apply_of_marginal_ne_zero _ c hpairMarg ω, hnumer, hdenom]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro m _hm
    by_cases hz : Zvar (ω, m) = z
    · have hpair : (Cvar ω, Zvar (ω, m)) = (c, z) := by
        exact Prod.ext hC hz
      simp [hz, hC, FDist.prod_apply, hcond, div_eq_mul_inv, mul_assoc,
        mul_left_comm, mul_comm]
    · have hpair : (Cvar ω, Zvar (ω, m)) ≠ (c, z) := by
        intro hp
        exact hz (Prod.ext_iff.mp hp).2
      simp [hz, hpair]
  · have hcond :
        ((μ.map fun ω => (Cvar ω, ω)).condFst c).p ω = 0 := by
      have hnumer :
          (μ.map fun ω => (Cvar ω, ω)).p (c, ω) = 0 := by
        rw [FDist.map_apply]
        unfold FDist.probNNReal
        rw [Finset.sum_eq_zero]
        intro ω' _hω'
        have hpair : (Cvar ω', ω') ≠ (c, ω) := by
          intro hp
          have hω' : ω' = ω := (Prod.ext_iff.mp hp).2
          have hcω : Cvar ω = c := by
            rw [← hω']
            exact (Prod.ext_iff.mp hp).1
          exact hC hcω
        simp [hpair]
      rw [FDist.condFst_apply_of_marginal_ne_zero _ c hpairMarg ω, hnumer]
      simp
    rw [Finset.sum_eq_zero]
    · simp [hcond, FDist.prod_apply]
    · intro m _hm
      have hpair : (Cvar ω, Zvar (ω, m)) ≠ (c, z) := by
        intro hp
        exact hC (Prod.ext_iff.mp hp).1
      simp [hpair]

/-- Conditional-fiber relative entropy: the average over `f ∼ Fine` of the relative entropy of the
law of `Zvar` given `Fine = f` against its law given `Coarse (Fine) = Coarse f`.  This is the
conditional mutual information `I(Zvar; Fine | Coarse ∘ Fine)`. -/
def condFiberRelEnt (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] : ℝ :=
  fiberRelEnt (μ.map Fine)
    (fun f => condLawGiven μ Fine Zvar f)
    (fun f => condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))

/-- Conditional-fiber total variation: the average over `f ∼ Fine` of the total variation distance
between the law of `Zvar` given `Fine = f` and its law given `Coarse (Fine) = Coarse f`. -/
def condFiberTv (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] : ℝ :=
  fiberTv (μ.map Fine)
    (fun f => condLawGiven μ Fine Zvar f)
    (fun f => condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))

/-- Conditional-fiber relative entropy is nonnegative under support-wise absolute continuity. -/
theorem condFiberRelEnt_nonneg_of_support
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z]
    (hac :
      ∀ f, (μ.map Fine).p f ≠ 0 →
        ∀ z,
          (condLawGiven μ Fine Zvar f).p z ≠ 0 →
            (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).p z ≠ 0) :
    0 ≤ condFiberRelEnt μ Fine Coarse Zvar := by
  exact fiberRelEnt_nonneg_of_support
    (μ.map Fine)
    (fun f => condLawGiven μ Fine Zvar f)
    (fun f => condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
    hac

/-- Fine conditional laws are absolutely continuous with respect to their coarse conditional law
on every positive-probability fine fiber. -/
theorem condLawGiven_ac_condLawGivenCoarse_of_fine_pos
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] (f : F)
    (hf : (μ.map Fine).p f ≠ 0) :
    ∀ z,
      (condLawGiven μ Fine Zvar f).p z ≠ 0 →
        (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).p z ≠ 0 := by
  classical
  intro z hz
  let jointF : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  let jointC : FDist (C × Z) := μ.map fun ω => (Coarse (Fine ω), Zvar ω)
  have hf_marg : (jointF.map Prod.fst).p f ≠ 0 := by
    simpa [jointF, FDist.map_map] using hf
  have hfine_joint_ne : jointF.p (f, z) ≠ 0 := by
    unfold condLawGiven at hz
    rw [FDist.condFst_apply_of_marginal_ne_zero jointF f hf_marg z] at hz
    exact (div_ne_zero_iff.mp hz).1
  have hfine_le_coarse : jointF.p (f, z) ≤ jointC.p (Coarse f, z) := by
    change
      (μ.map fun ω => (Fine ω, Zvar ω)).p (f, z) ≤
        (μ.map fun ω => (Coarse (Fine ω), Zvar ω)).p (Coarse f, z)
    rw [FDist.map_apply, FDist.map_apply]
    exact μ.probNNReal_mono (by
      intro ω hω
      exact Prod.ext (congrArg Coarse (Prod.ext_iff.mp hω).1) (Prod.ext_iff.mp hω).2)
  have hcoarse_joint_ne : jointC.p (Coarse f, z) ≠ 0 := by
    have hfine_pos : 0 < jointF.p (f, z) := pos_iff_ne_zero.mpr hfine_joint_ne
    exact ne_of_gt (lt_of_lt_of_le hfine_pos hfine_le_coarse)
  have hc_marg : (jointC.map Prod.fst).p (Coarse f) ≠ 0 := by
    intro hc0
    have hc_sum := FDist.map_fst_apply jointC (Coarse f)
    rw [hc_sum] at hc0
    have hpoint := Finset.sum_eq_zero_iff.mp hc0 z (Finset.mem_univ z)
    exact hcoarse_joint_ne hpoint
  unfold condLawGivenCoarse
  rw [FDist.condFst_apply_of_marginal_ne_zero jointC (Coarse f) hc_marg z]
  exact div_ne_zero hcoarse_joint_ne hc_marg

/-- Conditional mutual information bounds conditional-fiber total variation:
`condFiberTv ≤ √condFiberRelEnt`, assuming each fine conditional law is absolutely continuous with
respect to the corresponding coarse one. -/
theorem weighted_fiber_tv_le_sqrt_condFiberRelEnt
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z]
    (hac :
      ∀ f z,
        (condLawGiven μ Fine Zvar f).p z ≠ 0 →
          (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).p z ≠ 0) :
    condFiberTv μ Fine Coarse Zvar ≤
      Real.sqrt (condFiberRelEnt μ Fine Coarse Zvar) := by
  exact weighted_fiber_tv_le_sqrt_fiberRelEnt
    (μ.map Fine)
    (fun f => condLawGiven μ Fine Zvar f)
    (fun f => condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
    hac

/-- `condFiberTv ≤ √condFiberRelEnt`, assuming absolute continuity only on fine fibers of positive
probability. -/
theorem weighted_fiber_tv_le_sqrt_condFiberRelEnt_of_support
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z]
    (hac :
      ∀ f, (μ.map Fine).p f ≠ 0 →
        ∀ z,
          (condLawGiven μ Fine Zvar f).p z ≠ 0 →
            (condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).p z ≠ 0) :
    condFiberTv μ Fine Coarse Zvar ≤
      Real.sqrt (condFiberRelEnt μ Fine Coarse Zvar) := by
  exact weighted_fiber_tv_le_sqrt_fiberRelEnt_of_support
    (μ.map Fine)
    (fun f => condLawGiven μ Fine Zvar f)
    (fun f => condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
    hac

/-- `condFiberTv ≤ √condFiberRelEnt` for a fine random variable and any deterministic coarsening,
with no hypotheses: the absolute continuity on positive fine fibers holds automatically
(`condLawGiven_ac_condLawGivenCoarse_of_fine_pos`). -/
theorem weighted_fiber_tv_le_sqrt_condFiberRelEnt_auto
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] :
    condFiberTv μ Fine Coarse Zvar ≤
      Real.sqrt (condFiberRelEnt μ Fine Coarse Zvar) := by
  exact weighted_fiber_tv_le_sqrt_condFiberRelEnt_of_support μ Fine Coarse Zvar
    (by
      intro f hf
      exact condLawGiven_ac_condLawGivenCoarse_of_fine_pos μ Fine Coarse Zvar f hf)

/-- Conditional-fiber relative entropy is nonnegative for a deterministic coarsening. -/
theorem condFiberRelEnt_nonneg_auto
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C)
    (Zvar : Ω → Z) [Nonempty Z] :
    0 ≤ condFiberRelEnt μ Fine Coarse Zvar := by
  exact condFiberRelEnt_nonneg_of_support μ Fine Coarse Zvar
    (by
      intro f hf
      exact condLawGiven_ac_condLawGivenCoarse_of_fine_pos μ Fine Coarse Zvar f hf)

end FDist

end

end Probability
