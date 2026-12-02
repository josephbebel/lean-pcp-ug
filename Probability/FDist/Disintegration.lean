import Probability.FDist.MapBind

/-!
# Finite disintegration

Conditional kernels for finite joint distributions on a product `α × β`: `condFst` (the law of
the second coordinate given the first) and `condSnd`, with the reconstruction identities
`bind_fst_condFst` and `bind_snd_condSnd` (sampling a marginal and then the conditional law
recovers the joint distribution), and a total variation bound for conditioning two joint
distributions on a first coordinate of the same positive mass.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α β : Type*}
variable [Fintype α] [Fintype β]

/-- A finite distribution can only exist on a nonempty type. -/
theorem nonempty_of_fdist (μ : FDist α) : Nonempty α := by
  classical
  by_contra h
  have huniv : (Finset.univ : Finset α) = ∅ := by
    ext a
    simp [h ⟨a⟩]
  have hsum : (∑ a, μ.p a) = 0 := by
    simp [huniv]
  rw [μ.mass_one] at hsum
  norm_num at hsum

theorem map_fst_apply (μ : FDist (α × β)) (a : α) :
    (μ.map Prod.fst).p a = ∑ b, μ.p (a, b) := by
  classical
  rw [FDist.map_apply]
  unfold probNNReal
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ha' ha'
    simp [ha']
  · intro ha
    simp at ha

theorem map_snd_apply (μ : FDist (α × β)) (b : β) :
    (μ.map Prod.snd).p b = ∑ a, μ.p (a, b) := by
  classical
  rw [FDist.map_apply]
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

/-- Conditional distribution of the second coordinate given the first.  If the first-coordinate
marginal is zero, use an arbitrary fallback distribution; reconstruction lemmas multiply that
branch by zero. -/
def condFst (μ : FDist (α × β)) [Nonempty β] (a : α) : FDist β := by
  classical
  by_cases hzero : (μ.map Prod.fst).p a = 0
  · exact FDist.pure (Classical.choice (inferInstance : Nonempty β))
  · refine
      { p := fun b => μ.p (a, b) / (μ.map Prod.fst).p a
        mass_one := ?_ }
    calc
      (∑ b, μ.p (a, b) / (μ.map Prod.fst).p a)
          =
        (∑ b, μ.p (a, b)) / (μ.map Prod.fst).p a := by
          rw [Finset.sum_div]
      _ = 1 := by
          rw [← map_fst_apply μ a]
          exact div_self hzero

/-- Conditional distribution of the first coordinate given the second.  If the second-coordinate
marginal is zero, use an arbitrary fallback distribution; reconstruction lemmas multiply that
branch by zero. -/
def condSnd (μ : FDist (α × β)) [Nonempty α] (b : β) : FDist α := by
  classical
  by_cases hzero : (μ.map Prod.snd).p b = 0
  · exact FDist.pure (Classical.choice (inferInstance : Nonempty α))
  · refine
      { p := fun a => μ.p (a, b) / (μ.map Prod.snd).p b
        mass_one := ?_ }
    calc
      (∑ a, μ.p (a, b) / (μ.map Prod.snd).p b)
          =
        (∑ a, μ.p (a, b)) / (μ.map Prod.snd).p b := by
          rw [Finset.sum_div]
      _ = 1 := by
          rw [← map_snd_apply μ b]
          exact div_self hzero

theorem condFst_apply_of_marginal_ne_zero
    (μ : FDist (α × β)) [Nonempty β] (a : α)
    (h : (μ.map Prod.fst).p a ≠ 0) (b : β) :
    (μ.condFst a).p b = μ.p (a, b) / (μ.map Prod.fst).p a := by
  classical
  unfold condFst
  rw [dite_eq_right h]

/-- If two joint distributions give the first coordinate value `a` the same positive mass `p`,
then the total variation distance between their conditional laws given `a` is at most `p⁻¹`
times their total variation distance. -/
theorem tv_condFst_eq_prob_le
    (μ ν : FDist (α × β)) [Nonempty β]
    (a : α) {p : ℝ}
    (hp : 0 < p)
    (hμ : ((μ.map Prod.fst).p a : ℝ) = p)
    (hν : ((ν.map Prod.fst).p a : ℝ) = p) :
    FDist.tv (μ.condFst a) (ν.condFst a) ≤ p⁻¹ * FDist.tv μ ν := by
  classical
  have hμpos : 0 < ((μ.map Prod.fst).p a : ℝ) := by
    rw [hμ]
    exact hp
  have hνpos : 0 < ((ν.map Prod.fst).p a : ℝ) := by
    rw [hν]
    exact hp
  have hμne : (μ.map Prod.fst).p a ≠ 0 := by
    exact_mod_cast (ne_of_gt hμpos)
  have hνne : (ν.map Prod.fst).p a ≠ 0 := by
    exact_mod_cast (ne_of_gt hνpos)
  let fiberAbs : ℝ :=
    ∑ b : β, |(μ.p (a, b) : ℝ) - (ν.p (a, b) : ℝ)|
  let totalAbs : ℝ :=
    ∑ z : α × β, |(μ.p z : ℝ) - (ν.p z : ℝ)|
  have hpoint :
      ∀ b : β,
        |((μ.condFst a).p b : ℝ) - ((ν.condFst a).p b : ℝ)|
          ≤ p⁻¹ * |(μ.p (a, b) : ℝ) - (ν.p (a, b) : ℝ)| := by
    intro b
    calc
      |((μ.condFst a).p b : ℝ) - ((ν.condFst a).p b : ℝ)|
          =
        |(μ.p (a, b) : ℝ) / p - (ν.p (a, b) : ℝ) / p| := by
          rw [condFst_apply_of_marginal_ne_zero μ a hμne b]
          rw [condFst_apply_of_marginal_ne_zero ν a hνne b]
          change
            |(μ.p (a, b) : ℝ) / ((μ.map Prod.fst).p a : ℝ) -
                (ν.p (a, b) : ℝ) / ((ν.map Prod.fst).p a : ℝ)| =
              |(μ.p (a, b) : ℝ) / p - (ν.p (a, b) : ℝ) / p|
          rw [hμ, hν]
      _ = p⁻¹ * |(μ.p (a, b) : ℝ) - (ν.p (a, b) : ℝ)| := by
          have hdiv :
              (μ.p (a, b) : ℝ) / p - (ν.p (a, b) : ℝ) / p =
                ((μ.p (a, b) : ℝ) - (ν.p (a, b) : ℝ)) / p := by
            ring
          rw [hdiv, abs_div, abs_of_pos hp, div_eq_mul_inv]
          ring
      _ ≤ p⁻¹ * |(μ.p (a, b) : ℝ) - (ν.p (a, b) : ℝ)| := by
          rfl
  have hfiber_sum :
      (∑ b : β, |((μ.condFst a).p b : ℝ) - ((ν.condFst a).p b : ℝ)|)
        ≤ p⁻¹ * fiberAbs := by
    calc
      (∑ b : β, |((μ.condFst a).p b : ℝ) - ((ν.condFst a).p b : ℝ)|)
          ≤ ∑ b : β, p⁻¹ * |(μ.p (a, b) : ℝ) - (ν.p (a, b) : ℝ)| := by
            refine Finset.sum_le_sum ?_
            intro b _hb
            exact hpoint b
      _ = p⁻¹ * fiberAbs := by
            simp [fiberAbs, Finset.mul_sum]
  have hfiber_le_total : fiberAbs ≤ totalAbs := by
    dsimp [fiberAbs, totalAbs]
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (fun a' _ha' =>
        Finset.sum_nonneg (by
          intro b _hb
          exact abs_nonneg ((μ.p (a', b) : ℝ) - (ν.p (a', b) : ℝ))))
      (Finset.mem_univ a)
  have hinv_nonneg : 0 ≤ p⁻¹ := inv_nonneg.mpr (le_of_lt hp)
  unfold FDist.tv
  calc
    (1 / 2 : ℝ) *
        (∑ b : β, |((μ.condFst a).p b : ℝ) - ((ν.condFst a).p b : ℝ)|)
        ≤ (1 / 2 : ℝ) * (p⁻¹ * fiberAbs) := by
          exact mul_le_mul_of_nonneg_left hfiber_sum (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (p⁻¹ * totalAbs) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfiber_le_total hinv_nonneg)
            (by norm_num)
    _ = p⁻¹ * ((1 / 2 : ℝ) * totalAbs) := by
          ring

theorem condSnd_apply_of_marginal_ne_zero
    (μ : FDist (α × β)) [Nonempty α] (b : β)
    (h : (μ.map Prod.snd).p b ≠ 0) (a : α) :
    (μ.condSnd b).p a = μ.p (a, b) / (μ.map Prod.snd).p b := by
  classical
  unfold condSnd
  rw [dite_eq_right h]

theorem pair_right_map_apply_self (ν : FDist β) (a : α) (b : β) :
    (ν.map (fun b' => (a, b'))).p (a, b) = ν.p b := by
  classical
  rw [FDist.map_apply]
  unfold probNNReal
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _hb' hb'
    have hne : (a, b') ≠ (a, b) := by
      intro h
      exact hb' (Prod.ext_iff.mp h).2
    simp [hne]
  · intro hb
    simp at hb

theorem pair_right_map_apply_of_left_ne
    (ν : FDist β) {a a' : α} (h : a' ≠ a) (b : β) :
    (ν.map (fun b' => (a', b'))).p (a, b) = 0 := by
  classical
  rw [FDist.map_apply]
  unfold probNNReal
  rw [Finset.sum_eq_zero]
  intro b' _hb'
  have hne : (a', b') ≠ (a, b) := by
    intro hp
    exact h (Prod.ext_iff.mp hp).1
  simp [hne]

theorem pair_left_map_apply_self (ν : FDist α) (a : α) (b : β) :
    (ν.map (fun a' => (a', b))).p (a, b) = ν.p a := by
  classical
  rw [FDist.map_apply]
  unfold probNNReal
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ha' ha'
    have hne : (a', b) ≠ (a, b) := by
      intro h
      exact ha' (Prod.ext_iff.mp h).1
    simp [hne]
  · intro ha
    simp at ha

theorem pair_left_map_apply_of_right_ne
    (ν : FDist α) (a : α) {b b' : β} (h : b' ≠ b) :
    (ν.map (fun a' => (a', b'))).p (a, b) = 0 := by
  classical
  rw [FDist.map_apply]
  unfold probNNReal
  rw [Finset.sum_eq_zero]
  intro a' _ha'
  have hne : (a', b') ≠ (a, b) := by
    intro hp
    exact h (Prod.ext_iff.mp hp).2
  simp [hne]

/-- Reconstruct a joint distribution by sampling the first marginal and then the conditional
second-coordinate fiber. -/
theorem bind_fst_condFst (μ : FDist (α × β)) [Nonempty β] :
    (μ.map Prod.fst).bind (fun a => (μ.condFst a).map fun b => (a, b)) = μ := by
  classical
  ext z
  rw [FDist.bind_apply]
  rw [Finset.sum_eq_single z.1]
  · by_cases hz : (μ.map Prod.fst).p z.1 = 0
    · have hpoint : μ.p z = 0 := by
        have hsum : (∑ b, μ.p (z.1, b)) = 0 := by
          have hmarg := map_fst_apply μ z.1
          rwa [hmarg] at hz
        have hnonneg : ∀ b ∈ (Finset.univ : Finset β), 0 ≤ μ.p (z.1, b) := by
          intro b _hb
          exact zero_le
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum z.2 (by simp)
      rw [hz]
      simp [hpoint]
    · rw [pair_right_map_apply_self]
      rw [condFst_apply_of_marginal_ne_zero μ z.1 hz z.2]
      exact_mod_cast (mul_div_cancel₀ (μ.p z) hz)
  · intro a _ha ha
    have hne : a ≠ z.1 := ha
    rw [pair_right_map_apply_of_left_ne (μ.condFst a) hne z.2]
    simp
  · intro hzmem
    simp at hzmem

/-- Reconstruct a joint distribution by sampling the second marginal and then the conditional
first-coordinate fiber. -/
theorem bind_snd_condSnd (μ : FDist (α × β)) [Nonempty α] :
    (μ.map Prod.snd).bind (fun b => (μ.condSnd b).map fun a => (a, b)) = μ := by
  classical
  ext z
  rw [FDist.bind_apply]
  rw [Finset.sum_eq_single z.2]
  · by_cases hz : (μ.map Prod.snd).p z.2 = 0
    · have hpoint : μ.p z = 0 := by
        have hsum : (∑ a, μ.p (a, z.2)) = 0 := by
          have hmarg := map_snd_apply μ z.2
          rwa [hmarg] at hz
        have hnonneg : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ μ.p (a, z.2) := by
          intro a _ha
          exact zero_le
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum z.1 (by simp)
      rw [hz]
      simp [hpoint]
    · rw [pair_left_map_apply_self]
      rw [condSnd_apply_of_marginal_ne_zero μ z.2 hz z.1]
      exact_mod_cast (mul_div_cancel₀ (μ.p z) hz)
  · intro b _hb hb
    have hne : b ≠ z.2 := hb
    rw [pair_left_map_apply_of_right_ne (μ.condSnd b) z.1 hne]
    simp
  · intro hzmem
    simp at hzmem

end FDist

end

end Probability
