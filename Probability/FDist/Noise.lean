import Probability.FDist.MapBind
import Probability.FDist.Prod
import Probability.FDist.Pi.Basic
import Probability.FDist.Uniform

/-!
# Mixtures and the `ρ`-correlated pair law

The sampling primitive of long-code tests: `y ∼_ρ x`, "with probability `ρ` keep `x`, otherwise
resample from the base distribution `ν`", applied independently in each coordinate. Unlike the
uniform edge sets of a `Finset`-based game, this law has non-uniform weights.

Everything is built from the monad operations of `Probability.FDist` (`pure`, `map`, `bind`,
`pi`), so the resulting law is an `FDist` and can be used directly in
`Games.Fortification.EGame` and `Games.Game` through the module `Games.Weighted.EdgeGameBridge`.

## Implementation notes

* `mix` needs `t ≤ 1`. `NNReal` subtraction is truncated: for `t > 1` one has `1 - t = 0`, so
  the candidate masses would sum to `t ≠ 1` and there would be no distribution.
* `corrPair_snd` is derived from `corrPair_swap`, a computation on point masses: the second
  marginal being `ν` says that `ν` is stationary for the noise kernel.
* The two degenerate parameters: `corrPair_one` says `ρ = 1` gives the diagonal law and
  `corrPair_zero` says `ρ = 0` gives the independent product.
* `FDist` carries `mass_one`, so `FDist α` is inhabited only for nonempty `α`, and every
  `corrPair` below has total mass `1` by construction.
-/

namespace Probability



open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

/-! ## Mixtures -/

/-- The mixture `t · μ + (1 - t) · ν`.  The hypothesis `t ≤ 1` cannot be dropped: `NNReal`
subtraction is truncated. -/
def mix (t : NNReal) (ht : t ≤ 1) (μ ν : Probability.FDist α) :
    Probability.FDist α where
  p := fun a => t * μ.p a + (1 - t) * ν.p a
  mass_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.mass_one, ν.mass_one,
      mul_one, mul_one]
    exact add_tsub_cancel_of_le ht

@[simp]
theorem mix_apply (t : NNReal) (ht : t ≤ 1) (μ ν : Probability.FDist α) (a : α) :
    (mix t ht μ ν).p a = t * μ.p a + (1 - t) * ν.p a := rfl

theorem mix_one (μ ν : Probability.FDist α) :
    mix 1 le_rfl μ ν = μ := by
  ext a
  simp

theorem mix_zero (μ ν : Probability.FDist α) :
    mix 0 zero_le_one μ ν = ν := by
  ext a
  simp

/-! ## Two point-mass computations for pushforwards -/

theorem map_apply_of_injective {β : Type*} [Fintype β] [DecidableEq β]
    (μ : Probability.FDist α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (μ.map f).p (f a) = μ.p a := by
  classical
  rw [Probability.FDist.map_apply]
  unfold Probability.FDist.probNNReal
  have hsum : (∑ a' : α, if f a' = f a then μ.p a' else 0)
      = (if f a = f a then μ.p a else 0) :=
    Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (by
      intro a' _ha' hne
      have : ¬ (f a' = f a) := fun h => hne (hf h)
      simp [this])
  rw [hsum]
  simp

theorem map_apply_eq_zero_of_not_mem_range {β : Type*} [Fintype β] [DecidableEq β]
    (μ : Probability.FDist α) (f : α → β) (b : β) (hb : ∀ a, f a ≠ b) :
    (μ.map f).p b = 0 := by
  classical
  rw [Probability.FDist.map_apply]
  unfold Probability.FDist.probNNReal
  refine Finset.sum_eq_zero ?_
  intro a _ha
  simp [hb a]

/-! ## The noise kernel -/

variable [DecidableEq α]

/-- `noise ρ ν x` keeps `x` with probability `ρ` and resamples from `ν` with probability
`1 - ρ`.  This is the kernel of the noise operator `T_ρ` for the product measure `ν`. -/
def noise (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) (x : α) :
    Probability.FDist α :=
  mix ρ hρ (Probability.FDist.pure x) ν

theorem noise_apply (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) (x y : α) :
    (noise ρ hρ ν x).p y = ρ * (if y = x then 1 else 0) + (1 - ρ) * ν.p y := by
  simp [noise, Probability.FDist.pure]

/-! ## The `ρ`-correlated pair law -/

/-- The joint law of `(x, y)` with `x ∼ ν` and `y ∼_ρ x`. -/
def corrPair (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) :
    Probability.FDist (α × α) :=
  ν.bind fun x => (noise ρ hρ ν x).map fun y => (x, y)

theorem corrPair_apply (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) (x y : α) :
    (corrPair ρ hρ ν).p (x, y) = ν.p x * ((noise ρ hρ ν x).p y) := by
  classical
  have hpair : ∀ x' : α,
      ((noise ρ hρ ν x').map fun z => (x', z)).p (x, y)
        = if x' = x then (noise ρ hρ ν x').p y else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      have hinj : Function.Injective (fun z : α => (x', z)) := by
        intro z₁ z₂ h
        exact congrArg Prod.snd h
      simpa using map_apply_of_injective (noise ρ hρ ν x') (fun z => (x', z)) hinj y
    · simp only [hx, ite_false]
      refine map_apply_eq_zero_of_not_mem_range _ _ _ ?_
      intro z h
      exact hx (congrArg Prod.fst h)
  rw [corrPair, Probability.FDist.bind_apply]
  rw [Finset.sum_congr rfl (fun x' _ => by rw [hpair x'] :
    ∀ x' ∈ (Finset.univ : Finset α),
      ν.p x' * ((noise ρ hρ ν x').map fun z => (x', z)).p (x, y)
        = ν.p x' * (if x' = x then (noise ρ hρ ν x').p y else 0))]
  have hsum : (∑ x' : α, ν.p x' * (if x' = x then (noise ρ hρ ν x').p y else 0))
      = ν.p x * (if x = x then (noise ρ hρ ν x).p y else 0) :=
    Finset.sum_eq_single_of_mem x (Finset.mem_univ x) (by
      intro x' _hx' hne
      simp [hne])
  rw [hsum]
  simp

theorem corrPair_apply_expand (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α)
    (x y : α) :
    (corrPair ρ hρ ν).p (x, y)
      = ν.p x * (ρ * (if y = x then 1 else 0) + (1 - ρ) * ν.p y) := by
  rw [corrPair_apply, noise_apply]

/-- **Exchangeability.**  The `ρ`-correlated pair law is invariant under swapping the two
coordinates. -/
theorem corrPair_swap (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) :
    (corrPair ρ hρ ν).map Prod.swap = corrPair ρ hρ ν := by
  classical
  apply Probability.FDist.ext
  rintro ⟨x, y⟩
  have hswap : ((corrPair ρ hρ ν).map Prod.swap).p (x, y) = (corrPair ρ hρ ν).p (y, x) := by
    have : ((y, x) : α × α).swap = (x, y) := rfl
    rw [← this]
    exact map_apply_of_injective _ Prod.swap Prod.swap_injective (y, x)
  rw [hswap, corrPair_apply_expand, corrPair_apply_expand]
  by_cases h : x = y
  · subst h
    simp
  · have h1 : ¬ (x = y) := h
    have h2 : ¬ (y = x) := fun hh => h hh.symm
    simp only [h1, h2, ite_false, mul_zero, zero_add]
    ring

omit [DecidableEq α] in
/-- The first marginal of the `ρ`-correlated pair law is the base distribution. -/
theorem corrPair_fst (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) :
    (corrPair ρ hρ ν).map Prod.fst = ν := by
  classical
  rw [corrPair, Probability.FDist.map_bind]
  have hstep : ∀ x : α,
      ((noise ρ hρ ν x).map fun y => (x, y)).map Prod.fst
        = Probability.FDist.pure x := by
    intro x
    rw [Probability.FDist.map_map]
    exact Probability.FDist.map_const _ x
  rw [funext hstep]
  exact Probability.FDist.bind_pure ν

/-- The second marginal of the `ρ`-correlated pair law is the base distribution, i.e. `ν` is
stationary for the noise kernel. The proof deduces it from `corrPair_swap` and `corrPair_fst`. -/
theorem corrPair_snd (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) :
    (corrPair ρ hρ ν).map Prod.snd = ν := by
  classical
  have h : (corrPair ρ hρ ν).map Prod.snd
      = ((corrPair ρ hρ ν).map Prod.swap).map Prod.fst := by
    rw [Probability.FDist.map_map]
    rfl
  rw [h, corrPair_swap, corrPair_fst]


/-! ## Marginal sums, in point form -/

/-- Summing out the second coordinate returns the base distribution. -/
theorem corrPair_fst_sum (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) (x : α) :
    (∑ y : α, (corrPair ρ hρ ν).p (x, y)) = ν.p x := by
  classical
  calc
    (∑ y : α, (corrPair ρ hρ ν).p (x, y))
        = ∑ y : α, (ν.p x * (ρ * (if y = x then 1 else 0)) + ν.p x * ((1 - ρ) * ν.p y)) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          rw [corrPair_apply_expand, mul_add]
    _ = (∑ y : α, ν.p x * (ρ * (if y = x then 1 else 0)))
          + ∑ y : α, ν.p x * ((1 - ρ) * ν.p y) := by
          rw [Finset.sum_add_distrib]
    _ = ν.p x * ρ + ν.p x * (1 - ρ) := by
          congr 1
          · rw [← Finset.mul_sum, ← Finset.mul_sum]
            simp
          · rw [← Finset.mul_sum, ← Finset.mul_sum, ν.mass_one, mul_one]
    _ = ν.p x := by
          rw [← mul_add, add_tsub_cancel_of_le hρ, mul_one]

/-- Summing out the first coordinate returns the base distribution. -/
theorem corrPair_snd_sum (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) (y : α) :
    (∑ x : α, (corrPair ρ hρ ν).p (x, y)) = ν.p y := by
  classical
  have hswap : ∀ x : α, (corrPair ρ hρ ν).p (x, y) = (corrPair ρ hρ ν).p (y, x) := by
    intro x
    have h1 : ((corrPair ρ hρ ν).map Prod.swap).p (x, y) = (corrPair ρ hρ ν).p (y, x) := by
      have hxy : ((y, x) : α × α).swap = (x, y) := rfl
      rw [← hxy]
      exact map_apply_of_injective _ Prod.swap Prod.swap_injective (y, x)
    rw [← h1, corrPair_swap]
  rw [Finset.sum_congr rfl (fun x _ => hswap x)]
  exact corrPair_fst_sum ρ hρ ν y

/-! ## The coordinatewise `ρ`-correlated pair law

This is the law sampled by the long-code tests of §5 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games* (ECCC TR19-141): `y ∼_ρ x` independently in each coordinate, the two vectors being drawn
jointly. -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinatewise noise kernel: each coordinate of `x` is kept with probability `ρ` and
resampled from `ν` otherwise, independently across coordinates.  This is the conditional law of
`y` given `x` inside `corrPairPi`. -/
def noisePi (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) (x : ι → α) :
    Probability.FDist (ι → α) :=
  Probability.FDist.pi fun i => noise ρ hρ ν (x i)

omit [DecidableEq α] in
@[simp]
theorem noisePi_apply (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α)
    (x y : ι → α) :
    (noisePi (ι := ι) ρ hρ ν x).p y = ∏ i : ι, (noise ρ hρ ν (x i)).p (y i) := rfl

/-- The joint law of two vectors, coordinatewise `ρ`-correlated: `x i ∼ ν` and `y i ∼_ρ x i`,
independently across `i`. -/
def corrPairPi (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) :
    Probability.FDist ((ι → α) × (ι → α)) :=
  (Probability.FDist.pi fun _ : ι => corrPair ρ hρ ν).map
    fun z => (fun i => (z i).1, fun i => (z i).2)

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem corrPairPi_pairing_injective :
    Function.Injective fun z : ι → α × α => ((fun i => (z i).1), (fun i => (z i).2)) := by
  intro z₁ z₂ h
  funext i
  have h1 : (z₁ i).1 = (z₂ i).1 := congrFun (congrArg Prod.fst h) i
  have h2 : (z₁ i).2 = (z₂ i).2 := congrFun (congrArg Prod.snd h) i
  exact Prod.ext h1 h2

/-- **Product formula.** The coordinatewise correlated law factorises over coordinates:
`corrPairPi ρ ν (x, y) = ∏ᵢ corrPair ρ ν (x i, y i)`. -/
theorem corrPairPi_apply (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α)
    (x y : ι → α) :
    (corrPairPi (ι := ι) ρ hρ ν).p (x, y) = ∏ i : ι, (corrPair ρ hρ ν).p (x i, y i) := by
  classical
  have hpt : ((fun i => (x i, y i) : ι → α × α)) = fun i => (x i, y i) := rfl
  have := map_apply_of_injective
    (Probability.FDist.pi fun _ : ι => corrPair ρ hρ ν)
    (fun z : ι → α × α => ((fun i => (z i).1), (fun i => (z i).2)))
    corrPairPi_pairing_injective
    (fun i => (x i, y i))
  simpa [corrPairPi, hpt] using this

/-- The first marginal of the coordinatewise correlated law is the product of the base
distribution. -/
theorem corrPairPi_fst (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) :
    (corrPairPi (ι := ι) ρ hρ ν).map Prod.fst
      = Probability.FDist.pi fun _ : ι => ν := by
  classical
  apply Probability.FDist.ext
  intro x
  rw [Probability.FDist.map_apply]
  unfold Probability.FDist.probNNReal
  calc
    (∑ z : (ι → α) × (ι → α), if z.1 = x then (corrPairPi (ι := ι) ρ hρ ν).p z else 0)
        = ∑ y : ι → α, (corrPairPi (ι := ι) ρ hρ ν).p (x, y) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_single_of_mem x (Finset.mem_univ x) ?_ |>.trans ?_
          · intro u _hu hne
            refine Finset.sum_eq_zero ?_
            intro y _hy
            simp [hne]
          · simp
    _ = ∏ i : ι, ν.p (x i) := by
          rw [Finset.sum_congr rfl (fun y _ => corrPairPi_apply ρ hρ ν x y)]
          rw [← Fintype.prod_sum (f := fun (i : ι) (a : α) => (corrPair ρ hρ ν).p (x i, a))]
          refine Finset.prod_congr rfl ?_
          intro i _hi
          exact corrPair_fst_sum ρ hρ ν (x i)
    _ = (Probability.FDist.pi fun _ : ι => ν).p x := rfl

/-- The second marginal of the coordinatewise correlated law is the product of the base
distribution. -/
theorem corrPairPi_snd (ρ : NNReal) (hρ : ρ ≤ 1) (ν : Probability.FDist α) :
    (corrPairPi (ι := ι) ρ hρ ν).map Prod.snd
      = Probability.FDist.pi fun _ : ι => ν := by
  classical
  apply Probability.FDist.ext
  intro y
  rw [Probability.FDist.map_apply]
  unfold Probability.FDist.probNNReal
  calc
    (∑ z : (ι → α) × (ι → α), if z.2 = y then (corrPairPi (ι := ι) ρ hρ ν).p z else 0)
        = ∑ x : ι → α, (corrPairPi (ι := ι) ρ hρ ν).p (x, y) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          exact Finset.sum_eq_single_of_mem y (Finset.mem_univ y) (by
            intro v _hv hne
            simp [hne]) |>.trans (by simp)
    _ = ∏ i : ι, ν.p (y i) := by
          rw [Finset.sum_congr rfl (fun x _ => corrPairPi_apply ρ hρ ν x y)]
          rw [← Fintype.prod_sum (f := fun (i : ι) (a : α) => (corrPair ρ hρ ν).p (a, y i))]
          refine Finset.prod_congr rfl ?_
          intro i _hi
          exact corrPair_snd_sum ρ hρ ν (y i)
    _ = (Probability.FDist.pi fun _ : ι => ν).p y := rfl

end Pi

/-! ## The two degenerate parameters -/

/-- At `ρ = 1` the correlated pair is the diagonal law. -/
theorem corrPair_one (ν : Probability.FDist α) :
    corrPair 1 le_rfl ν = ν.map fun x => (x, x) := by
  classical
  have hinj : Function.Injective (fun x : α => (x, x)) := by
    intro z₁ z₂ h
    exact congrArg Prod.fst h
  apply Probability.FDist.ext
  rintro ⟨x, y⟩
  rw [corrPair_apply_expand]
  by_cases h : y = x
  · subst h
    have : ((ν.map fun z : α => (z, z)).p (y, y)) = ν.p y :=
      map_apply_of_injective ν (fun z => (z, z)) hinj y
    rw [this]
    simp
  · have hne : ∀ z : α, (fun w : α => (w, w)) z ≠ (x, y) := by
      intro z hz
      have h1 : z = x := congrArg Prod.fst hz
      have h2 : z = y := congrArg Prod.snd hz
      exact h (h1 ▸ h2 ▸ rfl)
    rw [map_apply_eq_zero_of_not_mem_range ν _ _ hne]
    simp [h]

/-- At `ρ = 0` the correlated pair is the independent product. -/
theorem corrPair_zero (ν : Probability.FDist α) :
    corrPair 0 zero_le_one ν = ν.prod ν := by
  classical
  apply Probability.FDist.ext
  rintro ⟨x, y⟩
  rw [corrPair_apply_expand, Probability.FDist.prod_apply]
  simp

end FDist

end

end Probability
