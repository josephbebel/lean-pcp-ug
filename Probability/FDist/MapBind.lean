import Probability.FDist.Conditioning

/-!
# Map and bind lemmas for finite distributions

These lemmas make pushforwards and finite kernels usable without repeatedly unfolding the
distribution constructors.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α β γ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ]

@[simp]
theorem bind_apply (μ : FDist α) (κ : α → FDist β) (b : β) :
    (μ.bind κ).p b = ∑ a, μ.p a * (κ a).p b := by
  rfl

@[simp]
theorem map_apply [DecidableEq β] (μ : FDist α) (f : α → β) (b : β) :
    (μ.map f).p b = μ.probNNReal (fun a => f a = b) := by
  unfold map probNNReal
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases h : f a = b <;> simp [h]

theorem probNNReal_bind (μ : FDist α) (κ : α → FDist β)
    (E : β → Prop) [DecidablePred E] :
    (μ.bind κ).probNNReal E = ∑ a, μ.p a * (κ a).probNNReal E := by
  unfold probNNReal bind
  calc
    (∑ b : β, if E b then (∑ a : α, μ.p a * (κ a).p b) else 0)
        =
      ∑ b : β, ∑ a : α, if E b then μ.p a * (κ a).p b else 0 := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hE : E b <;> simp [hE]
    _ =
      ∑ a : α, ∑ b : β, if E b then μ.p a * (κ a).p b else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ a : α, μ.p a * (∑ b : β, if E b then (κ a).p b else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hE : E b <;> simp [hE]

theorem prob_bind (μ : FDist α) (κ : α → FDist β)
    (E : β → Prop) [DecidablePred E] :
    (μ.bind κ).prob E = ∑ a, (μ.p a : ℝ) * (κ a).prob E := by
  rw [prob, probNNReal_bind]
  simp [prob]

theorem map_bind (μ : FDist α) (κ : α → FDist β) (f : β → γ) :
    (μ.bind κ).map f = μ.bind fun a => (κ a).map f := by
  classical
  ext c
  rw [map_apply, bind_apply, probNNReal_bind]
  have hnn :
      (∑ a, μ.p a * (κ a).probNNReal fun b => f b = c) =
        ∑ a, μ.p a * ((κ a).map f).p c := by
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [map_apply]
  exact_mod_cast hnn

@[simp]
theorem bind_pure (μ : FDist α) :
    μ.bind pure = μ := by
  classical
  ext a
  rw [bind_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _hb hb
    have hne : a ≠ b := fun h => hb h.symm
    simp [pure, hne]
  · intro ha
    simp at ha

@[simp]
theorem pure_bind [DecidableEq α] (a : α) (κ : α → FDist β) :
    (pure a).bind κ = κ a := by
  classical
  ext b
  rw [bind_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ha' ha'
    have hne : a' ≠ a := ha'
    simp [pure_apply_ne hne]
  · intro ha
    simp at ha

theorem map_const (μ : FDist α) (b : β) :
    μ.map (fun _ => b) = pure b := by
  classical
  ext b'
  rw [map_apply]
  unfold probNNReal pure
  by_cases hb : b = b'
  · subst b'
    simp [μ.mass_one]
  · have hb' : b' ≠ b := fun h => hb h.symm
    rw [Finset.sum_eq_zero]
    · simp [hb']
    · intro a _ha
      simp [hb]

@[simp]
theorem map_pure (a : α) (f : α → β) :
    (pure a).map f = pure (f a) := by
  classical
  ext b
  rw [map_apply]
  unfold probNNReal pure
  by_cases h : f a = b
  · rw [Finset.sum_eq_single a]
    · simp [h]
    · intro a' _ha' ha'
      have hne : a' ≠ a := ha'
      simp [hne]
    · intro ha
      simp at ha
  · rw [Finset.sum_eq_zero]
    · have hb : b ≠ f a := fun hb => h hb.symm
      simp [hb]
    · intro a' _ha'
      by_cases ha' : a' = a
      · subst a'
        simp [h]
      · simp [ha']

theorem bind_pure_comp (μ : FDist α) (f : α → β) :
    μ.bind (fun a => pure (f a)) = μ.map f := by
  classical
  ext b
  rw [bind_apply, map_apply]
  unfold probNNReal pure
  rw [NNReal.coe_sum, NNReal.coe_sum]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases h : f a = b
  · simp [h]
  · have hb : b ≠ f a := fun hb => h hb.symm
    simp [h, hb]

theorem probNNReal_map_preimage (μ : FDist α) (f : α → β)
    (E : β → Prop) [DecidablePred E] :
    (μ.map f).probNNReal E = μ.probNNReal (fun a => E (f a)) := by
  classical
  unfold probNNReal map
  calc
    (∑ b, if E b then (∑ a, if f a = b then μ.p a else 0) else 0)
        =
      ∑ b, ∑ a, if E b then (if f a = b then μ.p a else 0) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hE : E b <;> simp [hE]
    _ =
      ∑ a, ∑ b, if E b then (if f a = b then μ.p a else 0) else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ a, if E (f a) then μ.p a else 0 := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases hE : E (f a)
        · rw [Finset.sum_eq_single (f a)]
          · simp [hE]
          · intro b _hb hb
            have hb' : f a ≠ b := fun h => hb h.symm
            simp [hb']
          · intro hmem
            simp at hmem
        · rw [Finset.sum_eq_zero]
          · simp [hE]
          · intro b _hb
            by_cases hb : f a = b
            · subst b
              simp [hE]
            · simp [hb]

theorem prob_map_preimage (μ : FDist α) (f : α → β)
    (E : β → Prop) [DecidablePred E] :
    (μ.map f).prob E = μ.prob (fun a => E (f a)) := by
  rw [prob, prob, probNNReal_map_preimage]

theorem map_point_ne_zero_of_point_ne_zero [DecidableEq β]
    (μ : FDist α) (f : α → β) {a : α}
    (ha : μ.p a ≠ 0) :
    (μ.map f).p (f a) ≠ 0 := by
  classical
  intro hzero
  rw [map_apply] at hzero
  unfold probNNReal at hzero
  have hterm :
      (if f a = f a then μ.p a else 0) = 0 := by
    exact
      (Finset.sum_eq_zero_iff_of_nonneg (by
        intro x _hx
        exact zero_le)).mp hzero a (by simp)
  simp at hterm
  exact ha hterm

@[simp]
theorem map_id (μ : FDist α) :
    μ.map id = μ := by
  classical
  ext a
  rw [map_apply]
  unfold probNNReal
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _hb hb
    simp [hb]
  · intro ha
    simp at ha

theorem map_map (μ : FDist α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (fun a => g (f a)) := by
  classical
  ext c
  rw [map_apply, probNNReal_map_preimage, map_apply]

end FDist

end

end Probability
