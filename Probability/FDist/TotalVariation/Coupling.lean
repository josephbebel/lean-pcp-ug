import Probability.FDist.Coupling
import Probability.FDist.TotalVariation.Triangle
import Probability.FDist.TotalVariation.Zero

/-!
# Couplings and total variation

This file relates couplings (`Coupling μ ν`, a joint law with marginals `μ` and `ν`) to total
variation. It proves the coupling inequality `tv_le_disagreeProb`: the total-variation distance
between two marginals is at most the probability that coupled samples disagree. It then
constructs the maximal coupling `maximalCoupling`, for which equality holds
(`maximalCoupling_disagreeProb`).
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem prob_ne_eq_sum_offDiag_fst (κ : FDist (α × α)) :
    κ.prob (fun z => z.1 ≠ z.2) =
      ∑ a, ∑ b ∈ Finset.univ.erase a, (κ.p (a, b) : ℝ) := by
  classical
  unfold prob probNNReal
  calc
    ((∑ z : α × α, if z.1 ≠ z.2 then κ.p z else 0 : NNReal) : ℝ)
        =
      ∑ z : α × α, ((if z.1 ≠ z.2 then κ.p z else 0 : NNReal) : ℝ) := by
        rw [NNReal.coe_sum]
    _ =
      ∑ z : α × α, if z.1 ≠ z.2 then (κ.p z : ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        by_cases h : z.1 ≠ z.2 <;> simp [h]
    _ =
      ∑ a, ∑ b, if a ≠ b then (κ.p (a, b) : ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ a, ∑ b ∈ Finset.univ.erase a, (κ.p (a, b) : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        have hfilter :
            (Finset.univ.filter fun b : α => a ≠ b) = Finset.univ.erase a := by
          ext b
          simp [eq_comm]
        calc
          (∑ b, if a ≠ b then (κ.p (a, b) : ℝ) else 0)
              =
            ∑ b ∈ Finset.univ.filter (fun b : α => a ≠ b), (κ.p (a, b) : ℝ) := by
              exact
                (Finset.sum_filter (s := (Finset.univ : Finset α))
                  (p := fun b : α => a ≠ b)
                  (f := fun b : α => (κ.p (a, b) : ℝ))).symm
          _ = ∑ b ∈ Finset.univ.erase a, (κ.p (a, b) : ℝ) := by
              rw [hfilter]

theorem prob_ne_eq_sum_offDiag_snd (κ : FDist (α × α)) :
    κ.prob (fun z => z.1 ≠ z.2) =
      ∑ a, ∑ b ∈ Finset.univ.erase a, (κ.p (b, a) : ℝ) := by
  classical
  unfold prob probNNReal
  calc
    ((∑ z : α × α, if z.1 ≠ z.2 then κ.p z else 0 : NNReal) : ℝ)
        =
      ∑ z : α × α, ((if z.1 ≠ z.2 then κ.p z else 0 : NNReal) : ℝ) := by
        rw [NNReal.coe_sum]
    _ =
      ∑ z : α × α, if z.1 ≠ z.2 then (κ.p z : ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        by_cases h : z.1 ≠ z.2 <;> simp [h]
    _ =
      ∑ a, ∑ b, if a ≠ b then (κ.p (a, b) : ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ a, ∑ b, if b ≠ a then (κ.p (b, a) : ℝ) else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ a, ∑ b ∈ Finset.univ.erase a, (κ.p (b, a) : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        have hfilter :
            (Finset.univ.filter fun b : α => b ≠ a) = Finset.univ.erase a := by
          ext b
          simp
        calc
          (∑ b, if b ≠ a then (κ.p (b, a) : ℝ) else 0)
              =
            ∑ b ∈ Finset.univ.filter (fun b : α => b ≠ a), (κ.p (b, a) : ℝ) := by
              exact
                (Finset.sum_filter (s := (Finset.univ : Finset α))
                  (p := fun b : α => b ≠ a)
                  (f := fun b : α => (κ.p (b, a) : ℝ))).symm
          _ = ∑ b ∈ Finset.univ.erase a, (κ.p (b, a) : ℝ) := by
              rw [hfilter]

namespace Coupling

variable {α β : Type*}
variable [Fintype α] [Fintype β]
variable {μ : FDist α} {ν : FDist β}

theorem fst_apply (C : Coupling μ ν) (a : α) :
    (∑ b, C.joint.p (a, b)) = μ.p a := by
  classical
  have hfiber :
      C.joint.probNNReal (fun z : α × β => z.1 = a) =
        ∑ b, C.joint.p (a, b) := by
    unfold probNNReal
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ha' ha'
      simp [ha']
    · intro ha
      simp at ha
  have hmarg := congrArg (fun η : FDist α => η.p a) C.fst_marginal
  change (C.joint.map Prod.fst).p a = μ.p a at hmarg
  rw [FDist.map_apply] at hmarg
  rw [← hfiber]
  exact hmarg

theorem snd_apply (C : Coupling μ ν) (b : β) :
    (∑ a, C.joint.p (a, b)) = ν.p b := by
  classical
  have hfiber :
      C.joint.probNNReal (fun z : α × β => z.2 = b) =
        ∑ a, C.joint.p (a, b) := by
    unfold probNNReal
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _hb' hb'
      simp [hb']
    · intro hb
      simp at hb
  have hmarg := congrArg (fun η : FDist β => η.p b) C.snd_marginal
  change (C.joint.map Prod.snd).p b = ν.p b at hmarg
  rw [FDist.map_apply] at hmarg
  rw [← hfiber]
  exact hmarg

section SameSpace

variable [DecidableEq α]
variable {μ ν : FDist α}

theorem fst_offDiag_add_diag (C : Coupling μ ν) (a : α) :
    (∑ b ∈ Finset.univ.erase a, C.joint.p (a, b)) + C.joint.p (a, a) = μ.p a := by
  rw [Finset.sum_erase_add (s := (Finset.univ : Finset α))
    (f := fun b => C.joint.p (a, b)) (a := a) (by simp)]
  exact C.fst_apply a

theorem snd_offDiag_add_diag (C : Coupling μ ν) (a : α) :
    (∑ b ∈ Finset.univ.erase a, C.joint.p (b, a)) + C.joint.p (a, a) = ν.p a := by
  rw [Finset.sum_erase_add (s := (Finset.univ : Finset α))
    (f := fun b => C.joint.p (b, a)) (a := a) (by simp)]
  exact C.snd_apply a

/-- Coupling inequality: total variation is bounded by the mismatch probability. -/
theorem tv_le_disagreeProb (C : Coupling μ ν) :
    FDist.tv μ ν ≤ C.disagreeProb := by
  classical
  let outMass : α → ℝ := fun a =>
    ∑ b ∈ Finset.univ.erase a, (C.joint.p (a, b) : ℝ)
  let inMass : α → ℝ := fun a =>
    ∑ b ∈ Finset.univ.erase a, (C.joint.p (b, a) : ℝ)
  have hpoint :
      ∀ a : α,
        |(μ.p a : ℝ) - (ν.p a : ℝ)| ≤ outMass a + inMass a := by
    intro a
    have hfst :
        outMass a + (C.joint.p (a, a) : ℝ) = (μ.p a : ℝ) := by
      dsimp [outMass]
      exact_mod_cast C.fst_offDiag_add_diag a
    have hsnd :
        inMass a + (C.joint.p (a, a) : ℝ) = (ν.p a : ℝ) := by
      dsimp [inMass]
      exact_mod_cast C.snd_offDiag_add_diag a
    have hdiff :
        (μ.p a : ℝ) - (ν.p a : ℝ) = outMass a - inMass a := by
      linarith
    have hout0 : 0 ≤ outMass a := by
      dsimp [outMass]
      exact Finset.sum_nonneg (by
        intro b _hb
        exact NNReal.coe_nonneg _)
    have hin0 : 0 ≤ inMass a := by
      dsimp [inMass]
      exact Finset.sum_nonneg (by
        intro b _hb
        exact NNReal.coe_nonneg _)
    rw [hdiff, abs_sub_le_iff]
    constructor <;> linarith
  have hsum :
      (∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|)
        ≤ ∑ a, (outMass a + inMass a) := by
    exact Finset.sum_le_sum (by
      intro a _ha
      exact hpoint a)
  have hout :
      (∑ a, outMass a) = C.disagreeProb := by
    dsimp [outMass]
    rw [disagreeProb, prob_ne_eq_sum_offDiag_fst]
  have hin :
      (∑ a, inMass a) = C.disagreeProb := by
    dsimp [inMass]
    rw [disagreeProb, prob_ne_eq_sum_offDiag_snd]
  unfold tv
  calc
    (1 / 2 : ℝ) * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|
        ≤ (1 / 2 : ℝ) * ∑ a, (outMass a + inMass a) := by
          exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = C.disagreeProb := by
          rw [Finset.sum_add_distrib, hout, hin]
          ring

end SameSpace

end Coupling

/-- Joint-distribution version of the coupling inequality. -/
theorem tv_of_coupling_mismatch
    (κ : FDist (α × α)) {μ ν : FDist α}
    (hleft : κ.map Prod.fst = μ)
    (hright : κ.map Prod.snd = ν) :
    FDist.tv μ ν ≤ κ.prob (fun aa => aa.1 ≠ aa.2) := by
  let C : Coupling μ ν :=
    { joint := κ
      fst_marginal := hleft
      snd_marginal := hright }
  exact Coupling.tv_le_disagreeProb C

section MaximalCouplingData

variable {α : Type*} [Fintype α]

/-- The pointwise common part of two finite distributions. -/
def commonPart (μ ν : FDist α) (a : α) : NNReal :=
  min (μ.p a) (ν.p a)

/-- The total common mass of two finite distributions. -/
def commonMass (μ ν : FDist α) : NNReal :=
  ∑ a, commonPart μ ν a

/-- The part of `μ` not shared pointwise with `ν`. -/
def leftResidual (μ ν : FDist α) (a : α) : NNReal :=
  μ.p a - commonPart μ ν a

/-- The part of `ν` not shared pointwise with `μ`. -/
def rightResidual (μ ν : FDist α) (a : α) : NNReal :=
  ν.p a - commonPart μ ν a

/-- The total residual mass after removing the pointwise common part. -/
def residualMass (μ ν : FDist α) : NNReal :=
  1 - commonMass μ ν

theorem commonPart_le_left (μ ν : FDist α) (a : α) :
    commonPart μ ν a ≤ μ.p a := by
  exact min_le_left _ _

theorem commonPart_le_right (μ ν : FDist α) (a : α) :
    commonPart μ ν a ≤ ν.p a := by
  exact min_le_right _ _

theorem commonMass_le_one_left (μ ν : FDist α) :
    commonMass μ ν ≤ 1 := by
  unfold commonMass
  rw [← μ.mass_one]
  exact Finset.sum_le_sum (by
    intro a _ha
    exact commonPart_le_left μ ν a)

theorem commonMass_le_one_right (μ ν : FDist α) :
    commonMass μ ν ≤ 1 := by
  unfold commonMass
  rw [← ν.mass_one]
  exact Finset.sum_le_sum (by
    intro a _ha
    exact commonPart_le_right μ ν a)

theorem leftResidual_sum (μ ν : FDist α) :
    (∑ a, leftResidual μ ν a) = residualMass μ ν := by
  unfold leftResidual residualMass commonMass
  rw [Finset.sum_tsub_distrib]
  · rw [μ.mass_one]
  · intro a _ha
    exact commonPart_le_left μ ν a

theorem rightResidual_sum (μ ν : FDist α) :
    (∑ a, rightResidual μ ν a) = residualMass μ ν := by
  unfold rightResidual residualMass commonMass
  rw [Finset.sum_tsub_distrib]
  · rw [ν.mass_one]
  · intro a _ha
    exact commonPart_le_right μ ν a

@[simp]
theorem leftResidual_eq_zero_of_le {μ ν : FDist α} {a : α}
    (h : μ.p a ≤ ν.p a) :
    leftResidual μ ν a = 0 := by
  unfold leftResidual commonPart
  rw [min_eq_left h, tsub_self]

@[simp]
theorem rightResidual_eq_zero_of_le {μ ν : FDist α} {a : α}
    (h : ν.p a ≤ μ.p a) :
    rightResidual μ ν a = 0 := by
  unfold rightResidual commonPart
  rw [min_eq_right h, tsub_self]

@[simp]
theorem leftResidual_mul_rightResidual_self (μ ν : FDist α) (a : α) :
    leftResidual μ ν a * rightResidual μ ν a = 0 := by
  unfold leftResidual rightResidual commonPart
  by_cases h : μ.p a ≤ ν.p a
  · rw [min_eq_left h, tsub_self, zero_mul]
  · have hle : ν.p a ≤ μ.p a := le_of_lt (not_le.mp h)
    rw [min_eq_right hle, tsub_self, mul_zero]

@[simp]
theorem rightResidual_mul_leftResidual_self (μ ν : FDist α) (a : α) :
    rightResidual μ ν a * leftResidual μ ν a = 0 := by
  rw [mul_comm, leftResidual_mul_rightResidual_self]

theorem commonPart_real (μ ν : FDist α) (a : α) :
    (commonPart μ ν a : ℝ) =
      ((μ.p a : ℝ) + (ν.p a : ℝ) - |(μ.p a : ℝ) - (ν.p a : ℝ)|) / 2 := by
  unfold commonPart
  by_cases h : μ.p a ≤ ν.p a
  · have hreal : (μ.p a : ℝ) ≤ (ν.p a : ℝ) := by exact_mod_cast h
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr hreal)]
    ring
  · have hle : ν.p a ≤ μ.p a := le_of_lt (not_le.mp h)
    have hreal : (ν.p a : ℝ) ≤ (μ.p a : ℝ) := by exact_mod_cast hle
    rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hreal)]
    ring

theorem commonMass_real (μ ν : FDist α) :
    (commonMass μ ν : ℝ) = 1 - FDist.tv μ ν := by
  calc
    (commonMass μ ν : ℝ)
        = ∑ a, (commonPart μ ν a : ℝ) := by
          simp [commonMass]
    _ =
        ∑ a,
          ((μ.p a : ℝ) + (ν.p a : ℝ) -
              |(μ.p a : ℝ) - (ν.p a : ℝ)|) / 2 := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          exact commonPart_real μ ν a
    _ =
        (1 / 2 : ℝ) *
          ∑ a,
            ((μ.p a : ℝ) + (ν.p a : ℝ) -
              |(μ.p a : ℝ) - (ν.p a : ℝ)|) := by
          rw [Finset.mul_sum]
          ring_nf
    _ =
        (1 / 2 : ℝ) *
          ((∑ a, ((μ.p a : ℝ) + (ν.p a : ℝ))) -
            ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|) := by
          rw [Finset.sum_sub_distrib]
    _ = 1 - FDist.tv μ ν := by
          rw [Finset.sum_add_distrib, μ.sum_real_p_eq_one, ν.sum_real_p_eq_one]
          unfold FDist.tv
          ring

theorem residualMass_real (μ ν : FDist α) :
    (residualMass μ ν : ℝ) = FDist.tv μ ν := by
  unfold residualMass
  rw [NNReal.coe_sub (commonMass_le_one_left μ ν), commonMass_real]
  norm_num

theorem residualMass_eq_zero_iff (μ ν : FDist α) :
    residualMass μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    have htv : FDist.tv μ ν = 0 := by
      rw [← residualMass_real μ ν, h]
      simp
    exact (FDist.tv_eq_zero_iff μ ν).mp htv
  · intro h
    subst h
    apply NNReal.eq
    rw [residualMass_real, FDist.tv_self]
    simp

theorem residualMass_ne_zero_of_ne {μ ν : FDist α} (h : μ ≠ ν) :
    residualMass μ ν ≠ 0 := by
  intro hzero
  exact h ((residualMass_eq_zero_iff μ ν).mp hzero)

section Decidable

variable [DecidableEq α]

theorem sum_rightResidual_erase_mul_left (μ ν : FDist α) (a : α) :
    (∑ b ∈ Finset.univ.erase a, leftResidual μ ν a * rightResidual μ ν b) =
      leftResidual μ ν a * residualMass μ ν := by
  rw [← Finset.mul_sum]
  have hsum :
      (∑ b ∈ Finset.univ.erase a, rightResidual μ ν b) + rightResidual μ ν a =
        residualMass μ ν := by
    rw [← rightResidual_sum μ ν]
    rw [Finset.sum_erase_add (s := (Finset.univ : Finset α))
      (f := rightResidual μ ν) (a := a) (by simp)]
  have hmul := congrArg (fun x => leftResidual μ ν a * x) hsum
  change leftResidual μ ν a *
      ((∑ b ∈ Finset.univ.erase a, rightResidual μ ν b) + rightResidual μ ν a) =
        leftResidual μ ν a * residualMass μ ν at hmul
  rw [mul_add, leftResidual_mul_rightResidual_self] at hmul
  simpa using hmul

theorem sum_leftResidual_erase_mul_right (μ ν : FDist α) (a : α) :
    (∑ b ∈ Finset.univ.erase a, leftResidual μ ν b * rightResidual μ ν a) =
      residualMass μ ν * rightResidual μ ν a := by
  rw [← Finset.sum_mul]
  have hsum :
      (∑ b ∈ Finset.univ.erase a, leftResidual μ ν b) + leftResidual μ ν a =
        residualMass μ ν := by
    rw [← leftResidual_sum μ ν]
    rw [Finset.sum_erase_add (s := (Finset.univ : Finset α))
      (f := leftResidual μ ν) (a := a) (by simp)]
  have hmul := congrArg (fun x => x * rightResidual μ ν a) hsum
  change ((∑ b ∈ Finset.univ.erase a, leftResidual μ ν b) + leftResidual μ ν a) *
      rightResidual μ ν a =
        residualMass μ ν * rightResidual μ ν a at hmul
  rw [add_mul, leftResidual_mul_rightResidual_self] at hmul
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul

end Decidable

section MaximalCoupling

variable [DecidableEq α]

/-- The joint law of the maximal coupling when `μ ≠ ν`, i.e. `δ = residualMass μ ν ≠ 0`. It puts the
common mass `min (μ a) (ν a)` on the diagonal and the product of the two residuals, divided by
`δ`, off the diagonal. -/
def maximalCouplingJointOfResidualNeZero
    (μ ν : FDist α) (hδ : residualMass μ ν ≠ 0) : FDist (α × α) := by
  classical
  refine
    { p := fun z =>
        if z.1 = z.2 then
          commonPart μ ν z.1
        else
          leftResidual μ ν z.1 * rightResidual μ ν z.2 / residualMass μ ν
      mass_one := ?_ }
  rw [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b,
        if a = b then
          commonPart μ ν a
        else
          leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
        =
      ∑ a,
        (commonPart μ ν a +
          ∑ b ∈ Finset.univ.erase a,
            leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [← Finset.sum_erase_add (s := (Finset.univ : Finset α))
          (f := fun b =>
            if a = b then
              commonPart μ ν a
            else
              leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
          (a := a) (by simp)]
        rw [add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl ?_
          intro b hb
          have hne : a ≠ b := by
            have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
            exact fun h => hbne h.symm
          simp [hne]
    _ =
      ∑ a,
        (commonPart μ ν a +
          (∑ b ∈ Finset.univ.erase a,
            leftResidual μ ν a * rightResidual μ ν b) / residualMass μ ν) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_div]
    _ =
      ∑ a, (commonPart μ ν a + leftResidual μ ν a) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [sum_rightResidual_erase_mul_left]
        rw [mul_div_assoc, div_self hδ, mul_one]
    _ = ∑ a, μ.p a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        unfold leftResidual
        rw [add_tsub_cancel_of_le (commonPart_le_left μ ν a)]
    _ = 1 := μ.mass_one

theorem maximalCouplingJointOfResidualNeZero_row_sum
    (μ ν : FDist α) (hδ : residualMass μ ν ≠ 0) (a : α) :
    (∑ b, (maximalCouplingJointOfResidualNeZero μ ν hδ).p (a, b)) = μ.p a := by
  classical
  change
    (∑ b,
      if a = b then
        commonPart μ ν a
      else
        leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν) = μ.p a
  calc
    (∑ b,
      if a = b then
        commonPart μ ν a
      else
        leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
        =
      commonPart μ ν a +
        ∑ b ∈ Finset.univ.erase a,
          leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν := by
        rw [← Finset.sum_erase_add (s := (Finset.univ : Finset α))
          (f := fun b =>
            if a = b then
              commonPart μ ν a
            else
              leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
          (a := a) (by simp)]
        rw [add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl ?_
          intro b hb
          have hne : a ≠ b := by
            have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
            exact fun h => hbne h.symm
          simp [hne]
    _ =
      commonPart μ ν a +
        (∑ b ∈ Finset.univ.erase a,
          leftResidual μ ν a * rightResidual μ ν b) / residualMass μ ν := by
        rw [Finset.sum_div]
    _ = commonPart μ ν a + leftResidual μ ν a := by
        rw [sum_rightResidual_erase_mul_left]
        rw [mul_div_assoc, div_self hδ, mul_one]
    _ = μ.p a := by
        unfold leftResidual
        rw [add_tsub_cancel_of_le (commonPart_le_left μ ν a)]

theorem maximalCouplingJointOfResidualNeZero_col_sum
    (μ ν : FDist α) (hδ : residualMass μ ν ≠ 0) (b : α) :
    (∑ a, (maximalCouplingJointOfResidualNeZero μ ν hδ).p (a, b)) = ν.p b := by
  classical
  change
    (∑ a,
      if a = b then
        commonPart μ ν a
      else
        leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν) = ν.p b
  calc
    (∑ a,
      if a = b then
        commonPart μ ν a
      else
        leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
        =
      commonPart μ ν b +
        ∑ a ∈ Finset.univ.erase b,
          leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν := by
        rw [← Finset.sum_erase_add (s := (Finset.univ : Finset α))
          (f := fun a =>
            if a = b then
              commonPart μ ν a
            else
              leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
          (a := b) (by simp)]
        rw [add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl ?_
          intro a ha
          have hne : a ≠ b := (Finset.mem_erase.mp ha).1
          simp [hne]
    _ =
      commonPart μ ν b +
        (∑ a ∈ Finset.univ.erase b,
          leftResidual μ ν a * rightResidual μ ν b) / residualMass μ ν := by
        rw [Finset.sum_div]
    _ = commonPart μ ν b + rightResidual μ ν b := by
        rw [sum_leftResidual_erase_mul_right]
        rw [mul_comm (residualMass μ ν), mul_div_assoc, div_self hδ, mul_one]
    _ = ν.p b := by
        unfold rightResidual
        rw [add_tsub_cancel_of_le (commonPart_le_right μ ν b)]

/-- The maximal coupling in the nonzero-residual case. -/
def maximalCouplingOfResidualNeZero
    (μ ν : FDist α) (hδ : residualMass μ ν ≠ 0) : Coupling μ ν where
  joint := maximalCouplingJointOfResidualNeZero μ ν hδ
  fst_marginal := by
    classical
    apply FDist.ext
    intro a
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simpa using maximalCouplingJointOfResidualNeZero_row_sum μ ν hδ a
    · intro a' _ha' ha'
      simp [ha']
    · intro ha
      simp at ha
  snd_marginal := by
    classical
    apply FDist.ext
    intro b
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · simpa using maximalCouplingJointOfResidualNeZero_col_sum μ ν hδ b
    · intro b' _hb' hb'
      simp [hb']
    · intro hb
      simp at hb

theorem maximalCouplingJointOfResidualNeZero_offDiag_row_sum
    (μ ν : FDist α) (hδ : residualMass μ ν ≠ 0) (a : α) :
    (∑ b,
      if a ≠ b then
        (maximalCouplingJointOfResidualNeZero μ ν hδ).p (a, b)
      else
        0) = leftResidual μ ν a := by
  classical
  change
    (∑ b,
      if a ≠ b then
        (if a = b then
          commonPart μ ν a
        else
          leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
      else
        0) = leftResidual μ ν a
  calc
    (∑ b,
      if a ≠ b then
        (if a = b then
          commonPart μ ν a
        else
          leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
      else
        0)
        =
      ∑ b ∈ Finset.univ.erase a,
        leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν := by
        rw [← Finset.sum_erase_add (s := (Finset.univ : Finset α))
          (f := fun b =>
            if a ≠ b then
              (if a = b then
                commonPart μ ν a
              else
                leftResidual μ ν a * rightResidual μ ν b / residualMass μ ν)
            else
              0)
          (a := a) (by simp)]
        have haa : ¬ a ≠ a := by simp
        rw [ite_eq_right haa]
        rw [add_zero]
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hne : a ≠ b := by
          have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
          exact fun h => hbne h.symm
        simp [hne]
    _ =
      (∑ b ∈ Finset.univ.erase a,
        leftResidual μ ν a * rightResidual μ ν b) / residualMass μ ν := by
        rw [Finset.sum_div]
    _ = leftResidual μ ν a := by
        rw [sum_rightResidual_erase_mul_left]
        rw [mul_div_assoc, div_self hδ, mul_one]

theorem maximalCouplingOfResidualNeZero_disagreeProb
    (μ ν : FDist α) (hδ : residualMass μ ν ≠ 0) :
    (maximalCouplingOfResidualNeZero μ ν hδ).disagreeProb = FDist.tv μ ν := by
  classical
  unfold Coupling.disagreeProb FDist.prob FDist.probNNReal
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ a, ∑ b,
        if a ≠ b then
          (maximalCouplingJointOfResidualNeZero μ ν hδ).p (a, b)
        else
          0) = residualMass μ ν := by
    calc
      (∑ a, ∑ b,
        if a ≠ b then
          (maximalCouplingJointOfResidualNeZero μ ν hδ).p (a, b)
        else
          0)
          = ∑ a, leftResidual μ ν a := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          exact maximalCouplingJointOfResidualNeZero_offDiag_row_sum μ ν hδ a
      _ = residualMass μ ν := leftResidual_sum μ ν
  change
    ((∑ a, ∑ b,
      if a ≠ b then
        (maximalCouplingJointOfResidualNeZero μ ν hδ).p (a, b)
      else
        0 : NNReal) : ℝ) = FDist.tv μ ν
  rw [hsum]
  exact residualMass_real μ ν

/-- A maximal coupling of two finite distributions: the diagonal coupling when `μ = ν`, and
`maximalCouplingOfResidualNeZero` otherwise. -/
def maximalCoupling (μ ν : FDist α) : Coupling μ ν := by
  classical
  by_cases hδ : residualMass μ ν = 0
  · have hμν : μ = ν := (residualMass_eq_zero_iff μ ν).mp hδ
    subst ν
    exact Coupling.diagonal μ
  · exact maximalCouplingOfResidualNeZero μ ν hδ

/-- The maximal coupling attains the coupling inequality: its disagreement probability equals the
total-variation distance. -/
theorem maximalCoupling_disagreeProb (μ ν : FDist α) :
    (maximalCoupling μ ν).disagreeProb = FDist.tv μ ν := by
  classical
  unfold maximalCoupling
  by_cases hδ : residualMass μ ν = 0
  · have hμν : μ = ν := (residualMass_eq_zero_iff μ ν).mp hδ
    subst ν
    simp [hδ]
  · simp [hδ, maximalCouplingOfResidualNeZero_disagreeProb]

theorem exists_maximalCoupling (μ ν : FDist α) :
    ∃ C : Coupling μ ν, C.disagreeProb = FDist.tv μ ν :=
  ⟨maximalCoupling μ ν, maximalCoupling_disagreeProb μ ν⟩

end MaximalCoupling

end MaximalCouplingData

end FDist

end

end Probability
