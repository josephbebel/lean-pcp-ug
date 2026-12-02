import Probability.FDist.Information.SmallSupportEntropy
import Probability.FDist.Disintegration
import Probability.FDist.TotalVariation.Triangle

/-!
# Public-fiber posterior transfer

In Rao's parallel-repetition argument (Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*), Corollary 27 splits a fixed event into a structured high-probability
subevent and the discarded complement. `Probability.FDist.Information.SmallSupportEntropy` proves
the tensorization estimate on the posterior of the structured subevent. This file proves the
finite total-variation estimates that transfer it to the full event.

## Main results

* `publicFiberPosteriorFull`: the posterior on `ρ × ζ` of a public-fiber event mass `m`.
* `publicEventFiberMass`: the public-fiber event masses of an event on a finite source.
* `publicFiberPosteriorFull_tv_le_one_sub_eventMass_div`: the posteriors of `m` and of a
  pointwise smaller `m'` are within `1 - P(m') / P(m)` in total variation.
* `mixed_publicFiber_kernel_tv_avg_le_of_subposterior_fintype` and
  `mixed_publicFiber_kernel_tv_avg_le_of_smallSupport_subevent_fintype`: an averaged kernel
  comparison bound `β` under the subevent's posterior gives `β + 2 (1 - P(m') / P(m))` under the
  full posterior.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {ρ ζ : Type*} [Fintype ρ] [Fintype ζ]

/-- The posterior on `ρ × ζ` of the public-fiber event mass `m`: the point `(r, a)` gets mass
`η(r) m(r, a) / ∑ η(r') m(r', a')`. Unlike the subtype posterior `publicFiberPosterior` it is
supported on all of `ρ × ζ` (with zero mass where `m = 0`), which makes it convenient for
comparing an event with a subevent. -/
def publicFiberPosteriorFull
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0) :
    FDist (ρ × ζ) := by
  classical
  refine
    { p := fun x => η.p x.1 * m x.1 x.2 / publicFiberEventMassNNReal η m
      mass_one := ?_ }
  have hsum :
      (∑ x : ρ × ζ, η.p x.1 * m x.1 x.2) =
        publicFiberEventMassNNReal η m := by
    unfold publicFiberEventMassNNReal
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro r _hr
    rw [Finset.mul_sum]
  calc
    (∑ x : ρ × ζ, η.p x.1 * m x.1 x.2 / publicFiberEventMassNNReal η m) =
        (∑ x : ρ × ζ, η.p x.1 * m x.1 x.2) /
          publicFiberEventMassNNReal η m := by
      rw [Finset.sum_div]
    _ = publicFiberEventMassNNReal η m / publicFiberEventMassNNReal η m := by
      rw [hsum]
    _ = 1 := div_self hE

@[simp]
theorem publicFiberPosteriorFull_apply
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (x : ρ × ζ) :
    (publicFiberPosteriorFull η m hE).p x =
      η.p x.1 * m x.1 x.2 / publicFiberEventMassNNReal η m := by
  rfl

/-- Probability of an event inside a positive first-coordinate fiber. -/
theorem condFst_probNNReal_eq_div_of_marginal_ne_zero
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [Nonempty β]
    (μ : FDist (α × β)) (a : α) (E : β → Prop) [DecidablePred E]
    (ha : (μ.map Prod.fst).p a ≠ 0) :
    (μ.condFst a).probNNReal E =
      μ.probNNReal (fun z : α × β => z.1 = a ∧ E z.2) /
        (μ.map Prod.fst).p a := by
  classical
  unfold FDist.probNNReal
  calc
    (∑ b : β, if E b then (μ.condFst a).p b else 0)
        =
      (∑ b : β, if E b then μ.p (a, b) / (μ.map Prod.fst).p a else 0) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hbE : E b
        · simp [hbE, FDist.condFst_apply_of_marginal_ne_zero μ a ha b]
        · simp [hbE]
    _ =
      (∑ b : β, if E b then μ.p (a, b) else 0) / (μ.map Prod.fst).p a := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hbE : E b <;> simp [hbE]
    _ =
      (∑ z : α × β, if z.1 = a ∧ E z.2 then μ.p z else 0) /
        (μ.map Prod.fst).p a := by
        congr 1
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ha' ha'
          have hne : a' ≠ a := ha'
          simp [hne]
        · intro hmem
          simp at hmem

/-- Fiber masses of an event `W` after exposing a public variable `Rvar` and a selected value
`Avar`.

For each public value `r` with `P(Rvar = r) > 0`, this is the conditional probability
`P(Avar = a ∧ W | Rvar = r)`; it is `0` on public values of probability zero. -/
def publicEventFiberMass
    {Ω : Type*} [Fintype Ω] [DecidableEq ρ] [DecidableEq ζ] [Nonempty ζ]
    (μ : FDist Ω) (Rvar : Ω → ρ) (Avar : Ω → ζ)
    (W : Ω → Prop) [DecidablePred W] :
    ρ → ζ → NNReal :=
  fun r a =>
    if (μ.map Rvar).p r = 0 then 0
    else
      (((μ.map fun ω => (Rvar ω, (Avar ω, decide (W ω)))).condFst r).probNNReal
        (fun ab : ζ × Bool => ab.1 = a ∧ ab.2 = true))

/-- Public event fibers have mass at most one. -/
theorem publicEventFiberMass_le_one
    {Ω : Type*} [Fintype Ω] [DecidableEq ρ] [DecidableEq ζ] [Nonempty ζ]
    (μ : FDist Ω) (Rvar : Ω → ρ) (Avar : Ω → ζ)
    (W : Ω → Prop) [DecidablePred W] :
    ∀ r a, (publicEventFiberMass μ Rvar Avar W r a : ℝ) ≤ 1 := by
  intro r a
  by_cases hr : (μ.map Rvar).p r = 0
  · have hrprob : μ.probNNReal (fun ω => Rvar ω = r) = 0 := by
      simpa [FDist.map_apply] using hr
    simp [publicEventFiberMass, FDist.map_apply, hrprob]
  · have hrprob : μ.probNNReal (fun ω => Rvar ω = r) ≠ 0 := by
      simpa [FDist.map_apply] using hr
    simpa [publicEventFiberMass, FDist.map_apply, hrprob] using
      (((μ.map fun ω => (Rvar ω, (Avar ω, decide (W ω)))).condFst r).probNNReal_le_one
        (fun ab : ζ × Bool => ab.1 = a ∧ ab.2 = true))

/-- The weighted public-fiber event mass equals the original joint atom. -/
theorem publicEventFiberMass_weighted_eq_probNNReal
    {Ω : Type*} [Fintype Ω] [DecidableEq ρ] [DecidableEq ζ] [Nonempty ζ]
    (μ : FDist Ω) (Rvar : Ω → ρ) (Avar : Ω → ζ)
    (W : Ω → Prop) [DecidablePred W]
    (r : ρ) (a : ζ) :
    (μ.map Rvar).p r * publicEventFiberMass μ Rvar Avar W r a =
      μ.probNNReal (fun ω => Rvar ω = r ∧ Avar ω = a ∧ W ω) := by
  classical
  let joint : FDist (ρ × (ζ × Bool)) :=
    μ.map fun ω => (Rvar ω, (Avar ω, decide (W ω)))
  have hfst : joint.map Prod.fst = μ.map Rvar := by
    dsimp [joint]
    simp [FDist.map_map]
  by_cases hr : (μ.map Rvar).p r = 0
  · have hevent_le :
        μ.probNNReal (fun ω => Rvar ω = r ∧ Avar ω = a ∧ W ω) ≤
          μ.probNNReal (fun ω => Rvar ω = r) := by
      exact μ.probNNReal_mono (by
        intro ω hω
        exact hω.1)
    have hrprob : μ.probNNReal (fun ω => Rvar ω = r) = 0 := by
      simpa [FDist.map_apply] using hr
    have hevent_zero :
        μ.probNNReal (fun ω => Rvar ω = r ∧ Avar ω = a ∧ W ω) = 0 := by
      exact le_antisymm (by simpa [hrprob] using hevent_le) (zero_le)
    rw [hr, hevent_zero]
    simp [publicEventFiberMass]
  · have hrjoint : (joint.map Prod.fst).p r ≠ 0 := by
      simpa [hfst] using hr
    have hcond :
        (joint.condFst r).probNNReal
            (fun ab : ζ × Bool => ab.1 = a ∧ ab.2 = true) =
          joint.probNNReal
              (fun z : ρ × (ζ × Bool) =>
                z.1 = r ∧ (z.2.1 = a ∧ z.2.2 = true)) /
            (joint.map Prod.fst).p r := by
      exact
        condFst_probNNReal_eq_div_of_marginal_ne_zero
          joint r (fun ab : ζ × Bool => ab.1 = a ∧ ab.2 = true) hrjoint
    have hjoint_event :
        joint.probNNReal
            (fun z : ρ × (ζ × Bool) =>
              z.1 = r ∧ (z.2.1 = a ∧ z.2.2 = true)) =
          μ.probNNReal (fun ω => Rvar ω = r ∧ Avar ω = a ∧ W ω) := by
      dsimp [joint]
      rw [FDist.probNNReal_map_preimage]
      apply FDist.probNNReal_congr
      intro ω
      by_cases hW : W ω <;> simp [hW]
    apply NNReal.coe_injective
    have hrreal : ((μ.map Rvar).p r : ℝ) ≠ 0 := by exact_mod_cast hr
    rw [publicEventFiberMass]
    simp only [hr, ↓reduceIte]
    rw [hcond, hjoint_event, hfst]
    simp only [NNReal.coe_mul, NNReal.coe_div]
    field_simp [hrreal]

/-- Event-fiber masses are monotone in the event. -/
theorem publicEventFiberMass_mono_event
    {Ω : Type*} [Fintype Ω] [DecidableEq ρ] [DecidableEq ζ] [Nonempty ζ]
    (μ : FDist Ω) (Rvar : Ω → ρ) (Avar : Ω → ζ)
    (W W' : Ω → Prop) [DecidablePred W] [DecidablePred W']
    (hsub : ∀ ω, W' ω → W ω) :
    ∀ r a,
      publicEventFiberMass μ Rvar Avar W' r a ≤
        publicEventFiberMass μ Rvar Avar W r a := by
  intro r a
  by_cases hr : (μ.map Rvar).p r = 0
  · have hrprob : μ.probNNReal (fun ω => Rvar ω = r) = 0 := by
      simpa [FDist.map_apply] using hr
    simp [publicEventFiberMass, FDist.map_apply, hrprob]
  · have hprob_le :
        μ.probNNReal (fun ω => Rvar ω = r ∧ Avar ω = a ∧ W' ω) ≤
          μ.probNNReal (fun ω => Rvar ω = r ∧ Avar ω = a ∧ W ω) := by
      exact μ.probNNReal_mono (by
        intro ω hω
        exact ⟨hω.1, hω.2.1, hsub ω hω.2.2⟩)
    have hmul_nn :
        (μ.map Rvar).p r * publicEventFiberMass μ Rvar Avar W' r a ≤
          (μ.map Rvar).p r * publicEventFiberMass μ Rvar Avar W r a := by
      rw [publicEventFiberMass_weighted_eq_probNNReal]
      rw [publicEventFiberMass_weighted_eq_probNNReal]
      exact hprob_le
    have hrpos : 0 < ((μ.map Rvar).p r : ℝ) := by
      exact_mod_cast (pos_iff_ne_zero.mpr hr)
    have hmul_real :
        ((μ.map Rvar).p r : ℝ) *
            (publicEventFiberMass μ Rvar Avar W' r a : ℝ) ≤
          ((μ.map Rvar).p r : ℝ) *
            (publicEventFiberMass μ Rvar Avar W r a : ℝ) := by
      exact_mod_cast hmul_nn
    apply NNReal.coe_le_coe.mp
    nlinarith

/-- Public-fiber event mass recovers the original event probability. -/
theorem publicEventFiberMass_eventMassNNReal_eq_probNNReal
    {Ω : Type*} [Fintype Ω] [DecidableEq ρ] [DecidableEq ζ] [Nonempty ζ]
    (μ : FDist Ω) (Rvar : Ω → ρ) (Avar : Ω → ζ)
    (W : Ω → Prop) [DecidablePred W] :
    publicFiberEventMassNNReal (μ.map Rvar) (publicEventFiberMass μ Rvar Avar W) =
      μ.probNNReal W := by
  classical
  calc
    publicFiberEventMassNNReal (μ.map Rvar) (publicEventFiberMass μ Rvar Avar W)
        =
      ∑ r : ρ, ∑ a : ζ,
        (μ.map Rvar).p r * publicEventFiberMass μ Rvar Avar W r a := by
        unfold publicFiberEventMassNNReal
        refine Finset.sum_congr rfl ?_
        intro r _hr
        rw [Finset.mul_sum]
    _ =
      ∑ r : ρ, ∑ a : ζ,
        μ.probNNReal (fun ω => Rvar ω = r ∧ Avar ω = a ∧ W ω) := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        refine Finset.sum_congr rfl ?_
        intro a _ha
        exact publicEventFiberMass_weighted_eq_probNNReal μ Rvar Avar W r a
    _ =
      ∑ x : ρ × ζ,
        μ.probNNReal (fun ω => Rvar ω = x.1 ∧ Avar ω = x.2 ∧ W ω) := by
        rw [Fintype.sum_prod_type]
    _ = μ.probNNReal W := by
        unfold FDist.probNNReal
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [Finset.sum_eq_single (Rvar ω, Avar ω)]
        · by_cases hW : W ω <;> simp [hW]
        · intro x _hx hx
          have hnot : ¬ (Rvar ω = x.1 ∧ Avar ω = x.2 ∧ W ω) := by
            intro h
            exact hx (Prod.ext h.1.symm h.2.1.symm)
          simp [hnot]
        · intro hmem
          simp at hmem

/-- Real-valued version of `publicEventFiberMass_eventMassNNReal_eq_probNNReal`. -/
theorem publicEventFiberMass_eventMass_eq_prob
    {Ω : Type*} [Fintype Ω] [DecidableEq ρ] [DecidableEq ζ] [Nonempty ζ]
    (μ : FDist Ω) (Rvar : Ω → ρ) (Avar : Ω → ζ)
    (W : Ω → Prop) [DecidablePred W] :
    publicFiberEventMass (μ.map Rvar) (publicEventFiberMass μ Rvar Avar W) =
      μ.prob W := by
  unfold FDist.prob
  rw [← publicFiberEventMassNNReal_coe]
  rw [publicEventFiberMass_eventMassNNReal_eq_probNNReal]

/-- The public-fiber posterior of an event is the joint public/selected-value law under the
conditioned source. -/
theorem publicFiberPosteriorFull_eq_cond_map_publicEventFiberMass
    {Ω : Type*} [Fintype Ω] [DecidableEq ρ] [DecidableEq ζ] [Nonempty ζ]
    (μ : FDist Ω) (Rvar : Ω → ρ) (Avar : Ω → ζ)
    (W : Ω → Prop) [DecidablePred W]
    (hW : μ.probNNReal W ≠ 0)
    (hE : publicFiberEventMassNNReal (μ.map Rvar)
        (publicEventFiberMass μ Rvar Avar W) ≠ 0) :
    publicFiberPosteriorFull (μ.map Rvar)
        (publicEventFiberMass μ Rvar Avar W) hE =
      (μ.cond W hW).map fun ω => (Rvar ω, Avar ω) := by
  classical
  apply FDist.ext
  intro x
  rw [publicFiberPosteriorFull_apply]
  rw [publicEventFiberMass_eventMassNNReal_eq_probNNReal]
  rw [publicEventFiberMass_weighted_eq_probNNReal μ Rvar Avar W x.1 x.2]
  rw [FDist.map_apply]
  rw [FDist.cond_probNNReal_eq]
  congr 1
  apply FDist.probNNReal_congr
  intro ω
  constructor
  · intro h
    exact ⟨h.2.2, Prod.ext h.1 h.2.1⟩
  · intro h
    have hp := Prod.ext_iff.mp h.2
    exact ⟨hp.1, hp.2, h.1⟩

/-- Bind after a pushforward is the same as binding the original source with the pulled-back
kernel. -/
theorem map_bind_left
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : FDist α) (f : α → β) (κ : β → FDist γ) :
    (μ.map f).bind κ = μ.bind fun a => κ (f a) := by
  classical
  ext c
  rw [FDist.bind_apply, FDist.bind_apply]
  simp only [NNReal.coe_sum, NNReal.coe_mul]
  change (∑ b : β, ((μ.map f).p b : ℝ) * ((κ b).p c : ℝ)) =
    ∑ a : α, (μ.p a : ℝ) * ((κ (f a)).p c : ℝ)
  simp_rw [FDist.map_apply]
  unfold FDist.probNNReal
  simp only [NNReal.coe_sum]
  calc
    (∑ b : β, (∑ a : α, ((if f a = b then μ.p a else 0 : NNReal) : ℝ)) *
        ((κ b).p c : ℝ)) =
        ∑ b : β, ∑ a : α,
          ((if f a = b then μ.p a else 0 : NNReal) : ℝ) * ((κ b).p c : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro b _hb
      rw [Finset.sum_mul]
    _ = ∑ a : α, ∑ b : β,
        ((if f a = b then μ.p a else 0 : NNReal) : ℝ) * ((κ b).p c : ℝ) := by
      rw [Finset.sum_comm]
    _ = ∑ a : α, (μ.p a : ℝ) * ((κ (f a)).p c : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro a _ha
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _hb hb
        have hne : f a ≠ b := fun h => hb h.symm
        simp [hne]
      · intro hmem
        simp at hmem

/-- The full-support public-fiber posterior is the pushforward of the positive-fiber subtype
posterior. -/
theorem publicFiberPosteriorFull_eq_active_map
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0) :
    (publicFiberPosterior η m hE).map (fun x => x.1) =
      publicFiberPosteriorFull η m hE := by
  classical
  ext x
  rw [FDist.map_apply, publicFiberPosteriorFull_apply]
  unfold FDist.probNNReal
  by_cases hx : m x.1 x.2 = 0
  · rw [Finset.sum_eq_zero]
    · simp [hx]
    · intro y _hy
      by_cases hyx : y.1 = x
      · have hyzero : m y.1.1 y.1.2 = 0 := by
          simpa [hyx] using hx
        exact False.elim (y.2 hyzero)
      · simp [hyx]
  · rw [Finset.sum_eq_single (⟨x, hx⟩ : {x : ρ × ζ // m x.1 x.2 ≠ 0})]
    · simp
    · intro y _hy hy
      have hyx : y.1 ≠ x := by
        intro hval
        apply hy
        exact Subtype.ext hval
      simp [hyx]
    · intro hmem
      simp at hmem

/-- Binding a full-support public-fiber posterior against a kernel that agrees with an
active-fiber kernel is the pushforward of the active-fiber bind. -/
theorem publicFiberPosteriorFull_bind_kernel_eq_active_map
    {α : Type*} [Fintype α]
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (K : {x : ρ × ζ // m x.1 x.2 ≠ 0} → FDist α)
    (Kfull : ρ × ζ → FDist α)
    (hK : ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, Kfull x.1 = K x) :
    ((publicFiberPosteriorFull η m hE).bind fun x =>
        (Kfull x).map fun a => (x, a)) =
      (((publicFiberPosterior η m hE).bind fun x =>
          (K x).map fun a => (x, a)).map fun y => (y.1.1, y.2)) := by
  classical
  rw [← publicFiberPosteriorFull_eq_active_map η m hE]
  rw [FDist.map_bind_left]
  rw [FDist.map_bind]
  apply FDist.ext
  intro y
  rw [FDist.bind_apply, FDist.bind_apply]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [hK x]
  rw [FDist.map_map]

/-- If the kernels `Kfull`, `Lfull` on `ρ × ζ` agree with `K`, `L` on the points where `m ≠ 0`,
then the total-variation distance between the two joint laws under the full posterior is at most
the distance between the corresponding joint laws under the subtype posterior (data
processing). -/
theorem publicFiberPosteriorFull_kernel_tv_le_active
    {α : Type*} [Fintype α]
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (K L : {x : ρ × ζ // m x.1 x.2 ≠ 0} → FDist α)
    (Kfull Lfull : ρ × ζ → FDist α)
    (hK : ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, Kfull x.1 = K x)
    (hL : ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, Lfull x.1 = L x) :
    FDist.tv
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Kfull x).map fun a => (x, a))
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Lfull x).map fun a => (x, a)) ≤
      FDist.tv
        ((publicFiberPosterior η m hE).bind fun x =>
          (K x).map fun a => (x, a))
        ((publicFiberPosterior η m hE).bind fun x =>
          (L x).map fun a => (x, a)) := by
  classical
  rw [publicFiberPosteriorFull_bind_kernel_eq_active_map η m hE K Kfull hK]
  rw [publicFiberPosteriorFull_bind_kernel_eq_active_map η m hE L Lfull hL]
  exact FDist.tv_map_le
    ((publicFiberPosterior η m hE).bind fun x => (K x).map fun a => (x, a))
    ((publicFiberPosterior η m hE).bind fun x => (L x).map fun a => (x, a))
    (fun y => (y.1.1, y.2))

/-- Averaged finite-index version of `publicFiberPosteriorFull_kernel_tv_le_active`: an averaged
bound `β` under the subtype posterior gives the same averaged bound under the full posterior. -/
theorem mixed_publicFiber_full_kernel_tv_avg_le_of_active_fintype
    {ι α : Type*} [Fintype ι] [Fintype α]
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (K L : {x : ρ × ζ // m x.1 x.2 ≠ 0} → ι → FDist α)
    (Kfull Lfull : ρ × ζ → ι → FDist α)
    (hK : ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, ∀ i, Kfull x.1 i = K x i)
    (hL : ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, ∀ i, Lfull x.1 i = L x i)
    {β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hactive :
      ((∑ i : ι,
        FDist.tv
          ((publicFiberPosterior η m hE).bind fun x =>
            (K x i).map fun a => (x, a))
          ((publicFiberPosterior η m hE).bind fun x =>
            (L x i).map fun a => (x, a))) /
          (Fintype.card ι : ℝ)) ≤ β) :
    ((∑ i : ι,
      FDist.tv
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Kfull x i).map fun a => (x, a))
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Lfull x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  let fullTv : ι → ℝ := fun i =>
    FDist.tv
      ((publicFiberPosteriorFull η m hE).bind fun x =>
        (Kfull x i).map fun a => (x, a))
      ((publicFiberPosteriorFull η m hE).bind fun x =>
        (Lfull x i).map fun a => (x, a))
  let activeTv : ι → ℝ := fun i =>
    FDist.tv
      ((publicFiberPosterior η m hE).bind fun x =>
        (K x i).map fun a => (x, a))
      ((publicFiberPosterior η m hE).bind fun x =>
        (L x i).map fun a => (x, a))
  have hpoint : ∀ i : ι, fullTv i ≤ activeTv i := by
    intro i
    dsimp [fullTv, activeTv]
    exact
      publicFiberPosteriorFull_kernel_tv_le_active
        η m hE (fun x => K x i) (fun x => L x i)
        (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x => hK x i) (fun x => hL x i)
  have hsum : (∑ i : ι, fullTv i) ≤ ∑ i : ι, activeTv i := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hpoint i)
  have hcard_pos_nat : 0 < Fintype.card ι := Nat.pos_of_ne_zero hι
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard_pos_nat
  have hactive' : (∑ i : ι, activeTv i) / (Fintype.card ι : ℝ) ≤ β := by
    simpa [activeTv] using hactive
  calc
    (∑ i : ι, fullTv i) / (Fintype.card ι : ℝ) ≤
        (∑ i : ι, activeTv i) / (Fintype.card ι : ℝ) := by
      exact div_le_div_of_nonneg_right hsum hcard_pos.le
    _ ≤ β := hactive'

/-- Averaged kernel comparison under the full posterior from a posterior log-cost bound: if each
fiber with `m(r, a) ≠ 0` satisfies `∑ᵢ TV(K x i, L x i) ≤ √(|ι| log₂ (1 / m(r, a)))` and
`publicFiberPosteriorLogCost η m ≤ β² |ι|`, then the average over `i` of the total-variation
distances under the full posterior is at most `β`. -/
theorem mixed_publicFiber_full_kernel_tv_avg_le_of_posteriorLogCost_fintype
    {ι α : Type*} [Fintype ι] [Fintype α]
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (hm : ∀ r a, (m r a : ℝ) ≤ 1)
    (K L : {x : ρ × ζ // m x.1 x.2 ≠ 0} → ι → FDist α)
    (Kfull Lfull : ρ × ζ → ι → FDist α)
    (hK : ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, ∀ i, Kfull x.1 i = K x i)
    (hL : ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, ∀ i, Lfull x.1 i = L x i)
    {β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hfiber :
      ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
        (∑ i : ι, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) *
            log2 (((m x.1.1 x.1.2 : ℝ))⁻¹)))
    (hbudget :
      publicFiberPosteriorLogCost η m ≤ β ^ 2 * (Fintype.card ι : ℝ)) :
    ((∑ i : ι,
      FDist.tv
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Kfull x i).map fun a => (x, a))
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Lfull x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  have hactive :
      ((∑ i : ι,
        FDist.tv
          ((publicFiberPosterior η m hE).bind fun x =>
            (K x i).map fun a => (x, a))
          ((publicFiberPosterior η m hE).bind fun x =>
            (L x i).map fun a => (x, a))) /
          (Fintype.card ι : ℝ)) ≤ β := by
    exact
      mixed_publicFiber_kernel_tv_avg_le_of_posteriorLogCost_fintype
        η m hE hm K L hι hβ hfiber hbudget
  exact
    mixed_publicFiber_full_kernel_tv_avg_le_of_active_fintype
      η m hE K L Kfull Lfull hK hL hι hactive

theorem publicFiberEventMass_mono
    (η : FDist ρ) {m m' : ρ → ζ → NNReal}
    (hm : ∀ r a, m' r a ≤ m r a) :
    publicFiberEventMass η m' ≤ publicFiberEventMass η m := by
  classical
  unfold publicFiberEventMass
  refine Finset.sum_le_sum ?_
  intro r _hr
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (by
      intro a _ha
      exact_mod_cast hm r a))
    (NNReal.coe_nonneg _)

/-- If one public-fiber event mass `m'` is pointwise dominated by another `m`, then the
posteriors differ in total variation by at most `1 - P(m') / P(m)`, the posterior mass of the
discarded part. -/
theorem publicFiberPosteriorFull_tv_le_one_sub_eventMass_div
    (η : FDist ρ) {m m' : ρ → ζ → NNReal}
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (hE' : publicFiberEventMassNNReal η m' ≠ 0)
    (hm : ∀ r a, m' r a ≤ m r a) :
    FDist.tv (publicFiberPosteriorFull η m hE)
        (publicFiberPosteriorFull η m' hE') ≤
      1 - publicFiberEventMass η m' / publicFiberEventMass η m := by
  classical
  let M : ℝ := publicFiberEventMass η m
  let N : ℝ := publicFiberEventMass η m'
  have hMpos : 0 < M := by
    dsimp [M]
    rw [← publicFiberEventMassNNReal_coe]
    exact_mod_cast (pos_iff_ne_zero.mpr hE)
  have hNpos : 0 < N := by
    dsimp [N]
    rw [← publicFiberEventMassNNReal_coe]
    exact_mod_cast (pos_iff_ne_zero.mpr hE')
  have hNM : N ≤ M := by
    dsimp [M, N]
    exact publicFiberEventMass_mono η hm
  have hdiff_nonneg : 0 ≤ M - N := by linarith
  let w : ρ × ζ → ℝ := fun x => (η.p x.1 : ℝ) * (m x.1 x.2 : ℝ)
  let v : ρ × ζ → ℝ := fun x => (η.p x.1 : ℝ) * (m' x.1 x.2 : ℝ)
  have hvw : ∀ x, v x ≤ w x := by
    intro x
    dsimp [v, w]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm x.1 x.2) (NNReal.coe_nonneg _)
  have hw_sum : (∑ x : ρ × ζ, w x) = M := by
    dsimp [w, M]
    unfold publicFiberEventMass
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro r _hr
    rw [Finset.mul_sum]
  have hv_sum : (∑ x : ρ × ζ, v x) = N := by
    dsimp [v, N]
    unfold publicFiberEventMass
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro r _hr
    rw [Finset.mul_sum]
  have hpoint :
      ∀ x : ρ × ζ,
        |w x / M - v x / N| ≤ (w x - v x) / M + v x * (M - N) / (M * N) := by
    intro x
    have hv_nonneg : 0 ≤ v x := by
      dsimp [v]
      positivity
    have hwv_nonneg : 0 ≤ w x - v x := sub_nonneg.mpr (hvw x)
    have hdecomp :
        w x / M - v x / N =
          (w x - v x) / M - v x * (M - N) / (M * N) := by
      field_simp [ne_of_gt hMpos, ne_of_gt hNpos]
      ring
    calc
      |w x / M - v x / N| =
          |(w x - v x) / M - v x * (M - N) / (M * N)| := by
        rw [hdecomp]
      _ ≤ |(w x - v x) / M| + |v x * (M - N) / (M * N)| := by
        simpa [sub_eq_add_neg] using
          abs_add_le ((w x - v x) / M) (-(v x * (M - N) / (M * N)))
      _ = (w x - v x) / M + v x * (M - N) / (M * N) := by
        have hleft_nonneg : 0 ≤ (w x - v x) / M := div_nonneg hwv_nonneg hMpos.le
        have hright_nonneg : 0 ≤ v x * (M - N) / (M * N) := by
          exact div_nonneg (mul_nonneg hv_nonneg hdiff_nonneg)
            (mul_nonneg hMpos.le hNpos.le)
        rw [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg]
  have hsum_abs :
      (∑ x : ρ × ζ, |w x / M - v x / N|)
        ≤ 2 * ((M - N) / M) := by
    calc
      (∑ x : ρ × ζ, |w x / M - v x / N|)
          ≤ ∑ x : ρ × ζ, ((w x - v x) / M + v x * (M - N) / (M * N)) := by
            exact Finset.sum_le_sum (by
              intro x _hx
              exact hpoint x)
      _ = 2 * ((M - N) / M) := by
            rw [Finset.sum_add_distrib]
            rw [← Finset.sum_div]
            rw [Finset.sum_sub_distrib, hw_sum, hv_sum]
            have hfactor :
                (∑ x : ρ × ζ, v x * (M - N) / (M * N)) =
                  (M - N) / M := by
              calc
                (∑ x : ρ × ζ, v x * (M - N) / (M * N)) =
                    (∑ x : ρ × ζ, v x * (M - N)) / (M * N) := by
                  rw [← Finset.sum_div]
                _ = (∑ x : ρ × ζ, v x) * (M - N) / (M * N) := by
                  rw [← Finset.sum_mul]
                _ = (M - N) / M := by
                  rw [hv_sum]
                  field_simp [ne_of_gt hMpos, ne_of_gt hNpos]
            rw [hfactor]
            ring
  calc
    FDist.tv (publicFiberPosteriorFull η m hE) (publicFiberPosteriorFull η m' hE')
        = (1 / 2 : ℝ) * ∑ x : ρ × ζ, |w x / M - v x / N| := by
          unfold FDist.tv
          congr 1
          refine Finset.sum_congr rfl ?_
          intro x _hx
          dsimp [w, v, M, N]
          rw [publicFiberPosteriorFull_apply, publicFiberPosteriorFull_apply]
          simp only [NNReal.coe_div, NNReal.coe_mul]
          rw [publicFiberEventMassNNReal_coe, publicFiberEventMassNNReal_coe]
    _ ≤ (1 / 2 : ℝ) * (2 * ((M - N) / M)) := by
          exact mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
    _ = 1 - publicFiberEventMass η m' / publicFiberEventMass η m := by
          rw [show (1 / 2 : ℝ) * (2 * ((M - N) / M)) = (M - N) / M by ring]
          change (M - N) / M = 1 - N / M
          have hMne : M ≠ 0 := ne_of_gt hMpos
          calc
            (M - N) / M = M / M - N / M := by ring
            _ = 1 - N / M := by rw [div_self hMne]

/-- Transfer from a subevent to the full event: if `m' ≤ m` pointwise and the averaged kernel
comparison under the posterior of `m'` is at most `β`, then under the posterior of `m` it is at
most `β + 2 (1 - P(m') / P(m))`. -/
theorem mixed_publicFiber_kernel_tv_avg_le_of_subposterior_fintype
    {ι α : Type*} [Fintype ι] [Fintype α]
    (η : FDist ρ) {m m' : ρ → ζ → NNReal}
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (hE' : publicFiberEventMassNNReal η m' ≠ 0)
    (hm : ∀ r a, m' r a ≤ m r a)
    (K L : ρ × ζ → ι → FDist α)
    {β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hsub :
      ((∑ i : ι,
        FDist.tv
          ((publicFiberPosteriorFull η m' hE').bind fun x =>
            (K x i).map fun a => (x, a))
          ((publicFiberPosteriorFull η m' hE').bind fun x =>
            (L x i).map fun a => (x, a))) /
          (Fintype.card ι : ℝ)) ≤ β) :
    ((∑ i : ι,
      FDist.tv
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (K x i).map fun a => (x, a))
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (L x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤
      β + 2 * (1 - publicFiberEventMass η m' / publicFiberEventMass η m) := by
  classical
  let full : FDist (ρ × ζ) := publicFiberPosteriorFull η m hE
  let sub : FDist (ρ × ζ) := publicFiberPosteriorFull η m' hE'
  let discard : ℝ := 1 - publicFiberEventMass η m' / publicFiberEventMass η m
  let fullTv : ι → ℝ := fun i =>
    FDist.tv
      (full.bind fun x => (K x i).map fun a => (x, a))
      (full.bind fun x => (L x i).map fun a => (x, a))
  let subTv : ι → ℝ := fun i =>
    FDist.tv
      (sub.bind fun x => (K x i).map fun a => (x, a))
      (sub.bind fun x => (L x i).map fun a => (x, a))
  have hdiscard :
      FDist.tv full sub ≤ discard := by
    dsimp [full, sub, discard]
    exact publicFiberPosteriorFull_tv_le_one_sub_eventMass_div η hE hE' hm
  have hpoint : ∀ i : ι, fullTv i ≤ subTv i + 2 * discard := by
    intro i
    let Kpack : ρ × ζ → FDist ((ρ × ζ) × α) :=
      fun x => (K x i).map fun a => (x, a)
    let Lpack : ρ × ζ → FDist ((ρ × ζ) × α) :=
      fun x => (L x i).map fun a => (x, a)
    have hleft :
        FDist.tv (full.bind Kpack) (sub.bind Kpack) ≤ discard := by
      exact le_trans (FDist.tv_bind_le full sub Kpack) hdiscard
    have hright :
        FDist.tv (sub.bind Lpack) (full.bind Lpack) ≤ discard := by
      rw [FDist.tv_comm]
      exact le_trans (FDist.tv_bind_le full sub Lpack) hdiscard
    have htri₁ :=
      FDist.tv_triangle (full.bind Kpack) (sub.bind Kpack) (full.bind Lpack)
    have htri₂ :=
      FDist.tv_triangle (sub.bind Kpack) (sub.bind Lpack) (full.bind Lpack)
    dsimp [fullTv, subTv, Kpack, Lpack] at *
    linarith
  have hsum :
      (∑ i : ι, fullTv i) ≤ (∑ i : ι, subTv i) +
        (Fintype.card ι : ℝ) * (2 * discard) := by
    calc
      (∑ i : ι, fullTv i) ≤ ∑ i : ι, (subTv i + 2 * discard) := by
        exact Finset.sum_le_sum (by
          intro i _hi
          exact hpoint i)
      _ = (∑ i : ι, subTv i) + (Fintype.card ι : ℝ) * (2 * discard) := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_pos_nat : 0 < Fintype.card ι := Nat.pos_of_ne_zero hι
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard_pos_nat
  have hsub' : (∑ i : ι, subTv i) / (Fintype.card ι : ℝ) ≤ β := by
    simpa [subTv, sub] using hsub
  calc
    (∑ i : ι, fullTv i) / (Fintype.card ι : ℝ) ≤
        ((∑ i : ι, subTv i) + (Fintype.card ι : ℝ) * (2 * discard)) /
          (Fintype.card ι : ℝ) := by
      exact div_le_div_of_nonneg_right hsum hcard_pos.le
    _ = (∑ i : ι, subTv i) / (Fintype.card ι : ℝ) + 2 * discard := by
      field_simp [ne_of_gt hcard_pos]
    _ ≤ β + 2 * discard := by
      linarith

/-- Small-support subevent form of `mixed_publicFiber_kernel_tv_avg_le_of_subposterior_fintype`,
the finite form of Rao's Corollary 27.

Suppose `m' ≤ m` and `m' ≤ 1` pointwise, every public fiber of `m'` has at most `2^h` points of
positive mass, `P(m') ≥ 2^{-d}`, `0 ≤ β`, `h + d ≤ β² |ι|`, and each fiber of `m'` satisfies
`∑ᵢ TV(K x i, L x i) ≤ √(|ι| log₂ (1 / m'(r, a)))`, where `Kfull`, `Lfull` agree with `K`, `L`
on the support of `m'`. Then the averaged comparison of `Kfull` and `Lfull` under the full
posterior of `m` is at most `β + 2 (1 - P(m') / P(m))`. -/
theorem mixed_publicFiber_kernel_tv_avg_le_of_smallSupport_subevent_fintype
    {ι α : Type*} [Fintype ι] [Fintype α]
    (η : FDist ρ) {m m' : ρ → ζ → NNReal}
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (hE' : publicFiberEventMassNNReal η m' ≠ 0)
    (hm_le : ∀ r a, m' r a ≤ m r a)
    (hm' : ∀ r a, (m' r a : ℝ) ≤ 1)
    (K L : {x : ρ × ζ // m' x.1 x.2 ≠ 0} → ι → FDist α)
    (Kfull Lfull : ρ × ζ → ι → FDist α)
    {h d β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hsupport :
      ∀ r : ρ, (Fintype.card {a : ζ // m' r a ≠ 0} : ℝ) ≤ pow2 h)
    (hprob : pow2 (-d) ≤ publicFiberEventMass η m')
    (hbudget : h + d ≤ β ^ 2 * (Fintype.card ι : ℝ))
    (hfiber :
      ∀ x : {x : ρ × ζ // m' x.1 x.2 ≠ 0},
        (∑ i : ι, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) *
            log2 (((m' x.1.1 x.1.2 : ℝ))⁻¹)))
    (hK : ∀ x : {x : ρ × ζ // m' x.1 x.2 ≠ 0}, ∀ i, Kfull x.1 i = K x i)
    (hL : ∀ x : {x : ρ × ζ // m' x.1 x.2 ≠ 0}, ∀ i, Lfull x.1 i = L x i) :
    ((∑ i : ι,
      FDist.tv
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Kfull x i).map fun a => (x, a))
        ((publicFiberPosteriorFull η m hE).bind fun x =>
          (Lfull x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤
      β + 2 * (1 - publicFiberEventMass η m' / publicFiberEventMass η m) := by
  classical
  have hactive :
      ((∑ i : ι,
        FDist.tv
          ((publicFiberPosterior η m' hE').bind fun x =>
            (K x i).map fun a => (x, a))
          ((publicFiberPosterior η m' hE').bind fun x =>
            (L x i).map fun a => (x, a))) /
          (Fintype.card ι : ℝ)) ≤ β := by
    exact
      mixed_publicFiber_kernel_tv_avg_le_of_smallSupport_eventMass_lower_fintype
        η m' hE' hm' K L hι hβ hsupport hprob hbudget hfiber
  have hsubFull :
      ((∑ i : ι,
        FDist.tv
          ((publicFiberPosteriorFull η m' hE').bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((publicFiberPosteriorFull η m' hE').bind fun x =>
            (Lfull x i).map fun a => (x, a))) /
          (Fintype.card ι : ℝ)) ≤ β := by
    exact
      mixed_publicFiber_full_kernel_tv_avg_le_of_active_fintype
        η m' hE' K L Kfull Lfull hK hL hι hactive
  exact
    mixed_publicFiber_kernel_tv_avg_le_of_subposterior_fintype
      η hE hE' hm_le Kfull Lfull hι hsubFull

end FDist

end

end Probability
