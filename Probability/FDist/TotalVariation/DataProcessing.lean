import Probability.FDist.MapBind
import Probability.FDist.Prod

/-!
# Data-processing inequalities for finite distributions

Total variation does not increase under a common pushforward (`tv_map_le`), a common independent
factor (`tv_prod_right_le`) or a common Markov kernel (`tv_bind_le`). Binding one source against
two kernels gives total variation at most the average distance between the kernels
(`tv_bind_kernels_le_sum_tv`), and pushing forward to the indicator of `{ν.p ≤ μ.p}` preserves
total variation exactly (`tv_map_positivePart_eq`).
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α β : Type*}
variable [Fintype α] [Fintype β]

theorem map_p_sub_eq_sum (μ ν : FDist α) (φ : α → β) (b : β) :
    letI : DecidableEq β := Classical.decEq β
    ((μ.map φ).p b : ℝ) - ((ν.map φ).p b : ℝ) =
      ∑ a, if φ a = b then ((μ.p a : ℝ) - (ν.p a : ℝ)) else 0 := by
  classical
  unfold map
  simp only [NNReal.coe_sum]
  have hsum :
      (∑ a : α, ((if φ a = b then μ.p a else 0 : NNReal) : ℝ)) -
          (∑ a : α, ((if φ a = b then ν.p a else 0 : NNReal) : ℝ))
        =
      ∑ a : α, (
        ((if φ a = b then μ.p a else 0 : NNReal) : ℝ) -
          ((if φ a = b then ν.p a else 0 : NNReal) : ℝ)) := by
    simp only [Finset.sum_sub_distrib]
  have hpoint :
      (∑ a : α, (
        ((if φ a = b then μ.p a else 0 : NNReal) : ℝ) -
          ((if φ a = b then ν.p a else 0 : NNReal) : ℝ)))
        =
      ∑ a, if φ a = b then ((μ.p a : ℝ) - (ν.p a : ℝ)) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro a _ha
    by_cases h : φ a = b <;> simp [h]
  simpa using hsum.trans hpoint

theorem sum_abs_fiber_le_sum_abs (d : α → ℝ) (φ : α → β) :
    letI : DecidableEq β := Classical.decEq β
    (∑ b, |∑ a, if φ a = b then d a else 0|) ≤ ∑ a, |d a| := by
  classical
  calc
    (∑ b, |∑ a, if φ a = b then d a else 0|)
        ≤
      ∑ b, ∑ a, |if φ a = b then d a else 0| := by
        refine Finset.sum_le_sum ?_
        intro b _hb
        exact Finset.abs_sum_le_sum_abs (fun a => if φ a = b then d a else 0)
          (Finset.univ : Finset α)
    _ =
      ∑ a, ∑ b, |if φ a = b then d a else 0| := by
        rw [Finset.sum_comm]
    _ = ∑ a, |d a| := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single (φ a)]
        · simp
        · intro b _hb hb
          have hne : φ a ≠ b := fun h => hb h.symm
          simp [hne]
        · intro hmem
          simp at hmem

/-- Total variation cannot increase under a pushforward. -/
theorem tv_map_le (μ ν : FDist α) (φ : α → β) :
    tv (μ.map φ) (ν.map φ) ≤ tv μ ν := by
  classical
  let d : α → ℝ := fun a => (μ.p a : ℝ) - (ν.p a : ℝ)
  have hsum :
      (∑ b, |((μ.map φ).p b : ℝ) - ((ν.map φ).p b : ℝ)|)
        ≤ ∑ a, |d a| := by
    calc
      (∑ b, |((μ.map φ).p b : ℝ) - ((ν.map φ).p b : ℝ)|)
          =
        ∑ b, |∑ a, if φ a = b then d a else 0| := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          have h := map_p_sub_eq_sum μ ν φ b
          simpa [d] using congrArg abs h
      _ ≤ ∑ a, |d a| := by
          simpa using sum_abs_fiber_le_sum_abs d φ
  unfold tv
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Taking the product with a common independent right factor does not increase total variation. -/
theorem tv_prod_right_le (μ ν : FDist α) (κ : FDist β) :
    tv (μ.prod κ) (ν.prod κ) ≤ tv μ ν := by
  classical
  have hsum :
      (∑ z : α × β,
          |((μ.prod κ).p z : ℝ) - ((ν.prod κ).p z : ℝ)|)
        =
      ∑ a : α, |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
    calc
      (∑ z : α × β,
          |((μ.prod κ).p z : ℝ) - ((ν.prod κ).p z : ℝ)|)
          =
        ∑ z : α × β,
          |((μ.p z.1 : ℝ) - (ν.p z.1 : ℝ)) * (κ.p z.2 : ℝ)| := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          rw [FDist.prod_apply, FDist.prod_apply]
          simp only [NNReal.coe_mul]
          congr 1
          ring
      _ =
        ∑ z : α × β,
          |(μ.p z.1 : ℝ) - (ν.p z.1 : ℝ)| * (κ.p z.2 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      _ =
        ∑ a : α, ∑ b : β,
          |(μ.p a : ℝ) - (ν.p a : ℝ)| * (κ.p b : ℝ) := by
          rw [Fintype.sum_prod_type]
      _ =
        ∑ a : α, |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          calc
            (∑ b : β, |(μ.p a : ℝ) - (ν.p a : ℝ)| * (κ.p b : ℝ))
                =
              |(μ.p a : ℝ) - (ν.p a : ℝ)| * ∑ b : β, (κ.p b : ℝ) := by
              rw [Finset.mul_sum]
            _ = |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
              have hmass : (∑ b : β, (κ.p b : ℝ)) = 1 := by
                exact_mod_cast κ.mass_one
              simp [hmass]
  unfold tv
  rw [hsum]

theorem bind_p_sub_eq_sum (μ ν : FDist α) (κ : α → FDist β) (b : β) :
    ((μ.bind κ).p b : ℝ) - ((ν.bind κ).p b : ℝ) =
      ∑ a, ((μ.p a : ℝ) - (ν.p a : ℝ)) * ((κ a).p b : ℝ) := by
  simp only [bind_apply, NNReal.coe_sum, NNReal.coe_mul]
  calc
    (∑ a, (μ.p a : ℝ) * ((κ a).p b : ℝ)) -
        (∑ a, (ν.p a : ℝ) * ((κ a).p b : ℝ))
        =
      ∑ a, ((μ.p a : ℝ) * ((κ a).p b : ℝ) -
        (ν.p a : ℝ) * ((κ a).p b : ℝ)) := by
        rw [Finset.sum_sub_distrib]
    _ =
      ∑ a, ((μ.p a : ℝ) - (ν.p a : ℝ)) * ((κ a).p b : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring

/-- Total variation cannot increase under a shared finite Markov kernel. -/
theorem tv_bind_le (μ ν : FDist α) (κ : α → FDist β) :
    tv (μ.bind κ) (ν.bind κ) ≤ tv μ ν := by
  classical
  let d : α → ℝ := fun a => (μ.p a : ℝ) - (ν.p a : ℝ)
  have hsum :
      (∑ b, |((μ.bind κ).p b : ℝ) - ((ν.bind κ).p b : ℝ)|)
        ≤ ∑ a, |d a| := by
    calc
      (∑ b, |((μ.bind κ).p b : ℝ) - ((ν.bind κ).p b : ℝ)|)
          =
        ∑ b, |∑ a, d a * ((κ a).p b : ℝ)| := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          have h := bind_p_sub_eq_sum μ ν κ b
          simpa [d] using congrArg abs h
      _ ≤ ∑ b, ∑ a, |d a * ((κ a).p b : ℝ)| := by
          refine Finset.sum_le_sum ?_
          intro b _hb
          exact Finset.abs_sum_le_sum_abs
            (fun a => d a * ((κ a).p b : ℝ)) (Finset.univ : Finset α)
      _ = ∑ a, ∑ b, |d a * ((κ a).p b : ℝ)| := by
          rw [Finset.sum_comm]
      _ = ∑ a, |d a| := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          calc
            (∑ b, |d a * ((κ a).p b : ℝ)|)
                =
              ∑ b, |d a| * ((κ a).p b : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro b _hb
              rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
            _ = |d a| * ∑ b, ((κ a).p b : ℝ) := by
              rw [Finset.mul_sum]
            _ = |d a| := by
              have hmass : (∑ b, ((κ a).p b : ℝ)) = 1 := by
                exact_mod_cast (κ a).mass_one
              simp [hmass]
  unfold tv
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem bind_kernel_p_sub_eq_sum
    (μ : FDist α) (κ κ₂ : α → FDist β) (b : β) :
    ((μ.bind κ).p b : ℝ) - ((μ.bind κ₂).p b : ℝ) =
      ∑ a, (μ.p a : ℝ) * (((κ a).p b : ℝ) - ((κ₂ a).p b : ℝ)) := by
  simp only [bind_apply, NNReal.coe_sum, NNReal.coe_mul]
  calc
    (∑ a, (μ.p a : ℝ) * ((κ a).p b : ℝ)) -
        (∑ a, (μ.p a : ℝ) * ((κ₂ a).p b : ℝ))
        =
      ∑ a,
        ((μ.p a : ℝ) * ((κ a).p b : ℝ) -
          (μ.p a : ℝ) * ((κ₂ a).p b : ℝ)) := by
        rw [Finset.sum_sub_distrib]
    _ =
      ∑ a, (μ.p a : ℝ) * (((κ a).p b : ℝ) - ((κ₂ a).p b : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring

/-- Binding one source `μ` against two kernels: `tv (μ.bind κ) (μ.bind κ₂)` is at most the
`μ`-average of the pointwise distances `tv (κ a) (κ₂ a)`. -/
theorem tv_bind_kernels_le_sum_tv
    (μ : FDist α) (κ κ₂ : α → FDist β) :
    tv (μ.bind κ) (μ.bind κ₂) ≤
      ∑ a, (μ.p a : ℝ) * tv (κ a) (κ₂ a) := by
  classical
  let d : α → β → ℝ := fun a b => ((κ a).p b : ℝ) - ((κ₂ a).p b : ℝ)
  have hpoint :
      ∀ b : β,
        |((μ.bind κ).p b : ℝ) - ((μ.bind κ₂).p b : ℝ)|
          ≤ ∑ a, (μ.p a : ℝ) * |d a b| := by
    intro b
    have hdiff := bind_kernel_p_sub_eq_sum μ κ κ₂ b
    calc
      |((μ.bind κ).p b : ℝ) - ((μ.bind κ₂).p b : ℝ)|
          =
        |∑ a, (μ.p a : ℝ) * d a b| := by
          simpa [d] using congrArg abs hdiff
      _ ≤ ∑ a, |(μ.p a : ℝ) * d a b| := by
          exact Finset.abs_sum_le_sum_abs (fun a => (μ.p a : ℝ) * d a b)
            (Finset.univ : Finset α)
      _ = ∑ a, (μ.p a : ℝ) * |d a b| := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
  have hsum :
      (∑ b, |((μ.bind κ).p b : ℝ) - ((μ.bind κ₂).p b : ℝ)|)
        ≤ ∑ b, ∑ a, (μ.p a : ℝ) * |d a b| := by
    exact Finset.sum_le_sum (by
      intro b _hb
      exact hpoint b)
  unfold tv
  calc
    (1 / 2 : ℝ) *
        (∑ b, |((μ.bind κ).p b : ℝ) - ((μ.bind κ₂).p b : ℝ)|)
        ≤
      (1 / 2 : ℝ) * (∑ b, ∑ a, (μ.p a : ℝ) * |d a b|) := by
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ =
      ∑ a, (μ.p a : ℝ) *
        ((1 / 2 : ℝ) * ∑ b, |d a b|) := by
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [← Finset.mul_sum]
        ring
    _ = ∑ a, (μ.p a : ℝ) * tv (κ a) (κ₂ a) := by
        rfl

/-- Mapping to the indicator of the event `{a : ν.p a ≤ μ.p a}` preserves total variation
exactly. This reduces Pinsker-type inequalities to distributions on `Bool`. -/
theorem tv_map_positivePart_eq (μ ν : FDist α) :
    FDist.tv
        (μ.map fun a => if ν.p a ≤ μ.p a then true else false)
        (ν.map fun a => if ν.p a ≤ μ.p a then true else false) =
      FDist.tv μ ν := by
  classical
  let E : α → Prop := fun a => ν.p a ≤ μ.p a
  let φ : α → Bool := fun a => if E a then true else false
  have htv_eq : FDist.tv μ ν = μ.prob E - ν.prob E := tv_eq_prob_ge_sub μ ν
  have hμmap : (μ.map φ).prob (fun b => b = true) = μ.prob E := by
    rw [prob_map_preimage]
    exact μ.prob_congr (by
      intro a
      simp [φ, E])
  have hνmap : (ν.map φ).prob (fun b => b = true) = ν.prob E := by
    rw [prob_map_preimage]
    exact ν.prob_congr (by
      intro a
      simp [φ, E])
  have hprob_nonneg : 0 ≤ μ.prob E - ν.prob E := by
    rw [← htv_eq]
    exact tv_nonneg μ ν
  have hlower : FDist.tv μ ν ≤ FDist.tv (μ.map φ) (ν.map φ) := by
    have habs := (μ.map φ).abs_prob_sub_le_tv (ν.map φ) (fun b => b = true)
    have habs' : |μ.prob E - ν.prob E| ≤ FDist.tv (μ.map φ) (ν.map φ) := by
      simpa [hμmap, hνmap] using habs
    rw [htv_eq]
    rwa [abs_of_nonneg hprob_nonneg] at habs'
  have hupper : FDist.tv (μ.map φ) (ν.map φ) ≤ FDist.tv μ ν := by
    exact tv_map_le μ ν φ
  change FDist.tv (μ.map φ) (ν.map φ) = FDist.tv μ ν
  exact le_antisymm hupper hlower

end FDist

end

end Probability
