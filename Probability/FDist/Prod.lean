import Probability.FDist.MapBind

/-!
# Product distribution lemmas

Elementary facts about the independent product `μ.prod ν` of two finite distributions: point
masses, marginals, probabilities of product events, pushforwards along coordinate maps, and
conditioning on events that depend on one coordinate or on each coordinate separately. They are
used to reason about coordinates of iid repeated question vectors.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α β : Type*}
variable [Fintype α] [Fintype β]

theorem prod_apply (μ : FDist α) (ν : FDist β) (z : α × β) :
    (μ.prod ν).p z = μ.p z.1 * ν.p z.2 := by
  classical
  unfold prod
  change (∑ a : α, μ.p a * ((ν.map fun b => (a, b)).p z)) = μ.p z.1 * ν.p z.2
  rw [Finset.sum_eq_single z.1]
  · have hmap : ((ν.map fun b => (z.1, b)).p z) = ν.p z.2 := by
      let : DecidableEq (α × β) := Classical.decEq (α × β)
      rw [map_apply]
      unfold probNNReal
      change (∑ b : β, if (z.1, b) = z then ν.p b else 0) = ν.p z.2
      rw [Finset.sum_eq_single z.2]
      · simp
      · intro b _hb hb
        have hne : (z.1, b) ≠ z := by
          intro h
          exact hb (Prod.ext_iff.mp h).2
        simp [hne]
      · intro hz
        simp at hz
    rw [hmap]
  · intro a _ha ha
    have hmap : ((ν.map fun b => (a, b)).p z) = 0 := by
      let : DecidableEq (α × β) := Classical.decEq (α × β)
      rw [map_apply]
      unfold probNNReal
      change (∑ b : β, if (a, b) = z then ν.p b else 0) = 0
      rw [Finset.sum_eq_zero]
      intro b _hb
      have hne : (a, b) ≠ z := by
        intro h
        exact ha (Prod.ext_iff.mp h).1
      simp [hne]
    rw [hmap, mul_zero]
  · intro hz
    simp at hz

theorem prod_fst_apply (μ : FDist α) (ν : FDist β) (a : α) :
    ((μ.prod ν).map Prod.fst).p a = μ.p a := by
  classical
  unfold map
  calc
    (∑ z : α × β, if z.1 = a then (μ.prod ν).p z else 0)
        =
      ∑ z : α × β, if z.1 = a then μ.p z.1 * ν.p z.2 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [prod_apply]
    _ =
      ∑ b : β, μ.p a * ν.p b := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ha' ha'
          simp [ha']
        · intro ha
          simp at ha
    _ = μ.p a * (∑ b : β, ν.p b) := by
        rw [Finset.mul_sum]
    _ = μ.p a := by
        simp [ν.mass_one]

theorem prod_snd_apply (μ : FDist α) (ν : FDist β) (b : β) :
    ((μ.prod ν).map Prod.snd).p b = ν.p b := by
  classical
  unfold map
  calc
    (∑ z : α × β, if z.2 = b then (μ.prod ν).p z else 0)
        =
      ∑ z : α × β, if z.2 = b then μ.p z.1 * ν.p z.2 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [prod_apply]
    _ =
      ∑ a : α, μ.p a * ν.p b := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _hb' hb'
          simp [hb']
        · intro hb
          simp at hb
    _ = (∑ a : α, μ.p a) * ν.p b := by
        rw [Finset.sum_mul]
    _ = ν.p b := by
        simp [μ.mass_one]

@[simp]
theorem prod_map_fst (μ : FDist α) (ν : FDist β) :
    (μ.prod ν).map Prod.fst = μ :=
  FDist.ext (prod_fst_apply μ ν)

@[simp]
theorem prod_map_snd (μ : FDist α) (ν : FDist β) :
    (μ.prod ν).map Prod.snd = ν :=
  FDist.ext (prod_snd_apply μ ν)

theorem probNNReal_prod_event (μ : FDist α) (ν : FDist β)
    (E : α → Prop) [DecidablePred E]
    (F : β → Prop) [DecidablePred F] :
    (μ.prod ν).probNNReal (fun z => E z.1 ∧ F z.2) =
      μ.probNNReal E * ν.probNNReal F := by
  classical
  unfold probNNReal
  calc
    (∑ z : α × β, if E z.1 ∧ F z.2 then (μ.prod ν).p z else 0)
        =
      ∑ z : α × β, if E z.1 ∧ F z.2 then μ.p z.1 * ν.p z.2 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [prod_apply]
    _ =
      ∑ a : α, ∑ b : β, if E a ∧ F b then μ.p a * ν.p b else 0 := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ a : α, if E a then μ.p a * (∑ b : β, if F b then ν.p b else 0) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases hE : E a
        · calc
            (∑ b : β, if E a ∧ F b then μ.p a * ν.p b else 0)
                =
              ∑ b : β, μ.p a * (if F b then ν.p b else 0) := by
                refine Finset.sum_congr rfl ?_
                intro b _hb
                by_cases hF : F b <;> simp [hE, hF]
            _ = μ.p a * (∑ b : β, if F b then ν.p b else 0) := by
                rw [Finset.mul_sum]
            _ = if E a then μ.p a * (∑ b : β, if F b then ν.p b else 0) else 0 := by
                simp [hE]
        · simp [hE]
    _ =
      (∑ a : α, if E a then μ.p a else 0) *
        (∑ b : β, if F b then ν.p b else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases hE : E a <;> simp [hE]

theorem prob_prod_event (μ : FDist α) (ν : FDist β)
    (E : α → Prop) [DecidablePred E]
    (F : β → Prop) [DecidablePred F] :
    (μ.prod ν).prob (fun z => E z.1 ∧ F z.2) =
      μ.prob E * ν.prob F := by
  rw [prob, prob, prob, probNNReal_prod_event]
  simp

theorem probNNReal_prod_fst_event (μ : FDist α) (ν : FDist β)
    (E : α → Prop) [DecidablePred E] :
    (μ.prod ν).probNNReal (fun z => E z.1) = μ.probNNReal E := by
  simpa using
    (probNNReal_prod_event μ ν E (fun _ : β => True))

/-- Pushing an independent product through a function of the first coordinate gives the
pushforward of the first marginal. -/
theorem prod_map_fst_fn (μ : FDist α) (ν : FDist β)
    {γ : Type*} [Fintype γ] (f : α → γ) :
    (μ.prod ν).map (fun z => f z.1) = μ.map f := by
  classical
  apply FDist.ext
  intro c
  rw [FDist.map_apply, FDist.map_apply]
  exact FDist.probNNReal_prod_fst_event μ ν (fun a => f a = c)

/-- Pushing an independent product through separate coordinate maps gives the product of the
pushforwards. -/
theorem prod_map_pair (μ : FDist α) (ν : FDist β)
    {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
    (f : α → γ) (g : β → δ) :
    (μ.prod ν).map (fun z => (f z.1, g z.2)) = (μ.map f).prod (ν.map g) := by
  classical
  apply FDist.ext
  intro z
  rw [FDist.map_apply, FDist.prod_apply, FDist.map_apply, FDist.map_apply]
  rw [FDist.probNNReal_congr (μ := μ.prod ν)
    (F := fun a : α × β => f a.1 = z.1 ∧ g a.2 = z.2)]
  · rw [FDist.probNNReal_prod_event (μ := μ) (ν := ν)
      (E := fun a => f a = z.1) (F := fun b => g b = z.2)]
  · intro a
    constructor
    · intro h
      exact ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩
    · intro h
      exact Prod.ext h.1 h.2

/-- Product with a point mass on the right is the graph law of the first marginal. -/
theorem prod_pure_right (μ : FDist α) [DecidableEq α] [DecidableEq β] (b : β) :
    μ.prod (FDist.pure b) = μ.map fun a => (a, b) := by
  classical
  ext z
  rw [FDist.prod_apply, FDist.map_apply]
  unfold FDist.probNNReal
  by_cases hz : z.2 = b
  · have hp : (z.1, b) = z := Prod.ext rfl hz.symm
    rw [hz]
    rw [FDist.pure_apply_self]
    simp only [mul_one]
    rw [Finset.sum_eq_single z.1]
    · simp [hp]
    · intro a _ha ha
      have hne : (a, b) ≠ z := by
        intro hp'
        exact ha (Prod.ext_iff.mp hp').1
      simp [hne]
    · intro hmem
      simp at hmem
  · rw [FDist.pure_apply_ne hz]
    simp only [mul_zero]
    rw [Finset.sum_eq_zero]
    intro a _ha
    have hne : (a, b) ≠ z := by
      intro hp
      exact hz (Prod.ext_iff.mp hp).2.symm
    simp [hne]

/-- Conditioning an independent product on an event depending only on the first coordinate
conditions the first factor and leaves the second factor unchanged:
`(μ.prod ν).cond (E ∘ fst) = (μ.cond E).prod ν`. -/
theorem cond_prod_fst_event (μ : FDist α) (ν : FDist β)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    (μ.prod ν).cond (fun z : α × β => E z.1) (by
      rw [FDist.probNNReal_prod_fst_event]
      exact hE) =
      (μ.cond E hE).prod ν := by
  classical
  ext z
  by_cases hz : E z.1
  · simp [FDist.cond_apply_of_mem, hz, FDist.prod_apply,
      FDist.probNNReal_prod_fst_event, div_eq_mul_inv, mul_assoc, mul_comm]
  · simp [FDist.cond_apply_of_not_mem, hz, FDist.prod_apply]

/-- Conditioning an independent product on a product event gives the product of the conditioned
marginals. -/
theorem cond_prod_event (μ : FDist α) (ν : FDist β)
    (E : α → Prop) [DecidablePred E]
    (F : β → Prop) [DecidablePred F]
    (hE : μ.probNNReal E ≠ 0)
    (hF : ν.probNNReal F ≠ 0) :
    (μ.prod ν).cond (fun z : α × β => E z.1 ∧ F z.2) (by
      rw [FDist.probNNReal_prod_event]
      exact mul_ne_zero hE hF) =
      (μ.cond E hE).prod (ν.cond F hF) := by
  classical
  ext z
  by_cases hzE : E z.1
  · by_cases hzF : F z.2
    · simp [FDist.cond_apply_of_mem, hzE, hzF, FDist.prod_apply,
        FDist.probNNReal_prod_event, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    · have hz : ¬ (E z.1 ∧ F z.2) := by
        intro h
        exact hzF h.2
      simp [FDist.cond_apply_of_not_mem, hzE, hzF, FDist.prod_apply]
  · have hz : ¬ (E z.1 ∧ F z.2) := by
      intro h
      exact hzE h.1
    simp [FDist.cond_apply_of_not_mem, hzE, FDist.prod_apply]

theorem probNNReal_prod_snd_event (μ : FDist α) (ν : FDist β)
    (F : β → Prop) [DecidablePred F] :
    (μ.prod ν).probNNReal (fun z => F z.2) = ν.probNNReal F := by
  simpa using
    (probNNReal_prod_event μ ν (fun _ : α => True) F)

theorem prob_prod_fst_event (μ : FDist α) (ν : FDist β)
    (E : α → Prop) [DecidablePred E] :
    (μ.prod ν).prob (fun z => E z.1) = μ.prob E := by
  rw [prob, prob, probNNReal_prod_fst_event]

theorem prob_prod_snd_event (μ : FDist α) (ν : FDist β)
    (F : β → Prop) [DecidablePred F] :
    (μ.prod ν).prob (fun z => F z.2) = ν.prob F := by
  rw [prob, prob, probNNReal_prod_snd_event]

end FDist

end

end Probability
