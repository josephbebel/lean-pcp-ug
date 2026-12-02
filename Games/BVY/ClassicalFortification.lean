import Games.BVY.ExpAverages
import Games.BVY.PR2

/-!
# Spectral expanders fortify (classical fortification theorem)

This file proves Theorem 1.2 ("Main-classical") of Bavarian–Vidick–Yuen, *Parallel repetition via
fortification: analytic view and the quantum case* (arXiv:1603.05349), following its proof in
Section 5.  Only classical substrategies are treated.

> Let `G` be a bi-regular game and `M`, `P` two bi-regular bipartite `λ`-spectral expanders.  If
> `λ ≤ (ε/2)√(δ/2)` then the concatenated game `G' = M ∘ G ∘ P` is `(ε, δ)`-weakly fortified
> against classical substrategies.

Theorem 3.4 of the paper (`Games.BVY.value_tensorPowE_le`) assumes `IsWeaklyFortifiedE`; the main
result here, `isWeaklyFortifiedE_game`, derives it from a spectral-expansion hypothesis on the
concatenating graphs.

## The two ingredients

1. **Normalization** (`valSub_le_value_add_dev`).  A substrategy pair `(f, g)` of any game
   factors as its mass `f(x)g(y)` times a conditional strategy pair; since the latter scores at
   most `val(G)`, the substrategy value is at most `val(G)·γ + E_μ|f(x)g(y) − γ|`, where
   `γ = E_μ f(x)g(y)` is the pair's mass.  This is the second displayed inequality of the proof of
   Theorem 1.2 in Section 5.
2. **Claim 5.1** (`Games.BVY.expect_abs_prod_sub_le`) bounds the deviation term, because the
   collapsed masses of a concatenated game's substrategies are exactly the induced functions
   `pull` of the outer masses along the concatenating graphs (`mass_collapseSub`).

Combining gives the first displayed inequality of that proof (`valSubE_game_le`), here with the
sharper constant `2λ√γ + 4λ²` in place of `2√2 λ√γ + 4λ²` (see `Games.BVY.ExpAverages`); the case
split on `γ ≤ δ` then gives the theorem with the paper's hypothesis on `λ`.

## Modelling the concatenating graph

A `ConcatData`'s left index structure is a bipartite graph: from an inner question `x`, draw an
index `r₁ ∼ ρ₁` and go to the outer question `leftQ x r₁`.  `ConcatData.leftStep` is its walk
kernel and `ConcatData.LeftRegular` says the walk maps the uniform law to the uniform law, the
paper's requirement that `μ'(x') = |N(x')|/d` be the uniform law on `X'`, i.e. that `M` be
**bi-regular**.  Under this hypothesis the walk kernel is a `Games.Fortification.WalkKernel`, and
`λ`-expansion is the variance contraction `HasVarianceContraction` of Proposition 2.13.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators

noncomputable section

/-! ## Normalizing a substrategy -/

section Normalize

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **The conditional strategy of a substrategy**: divide each answer weight by the total mass at
that question.  Lean's `x / 0 = 0` implements the paper's convention `0/0 = 0`. -/
def normSub (f : Substrategy X A) : Substrategy X A where
  w := fun x a => f.w x a / f.mass x
  nonneg := fun x a => div_nonneg (f.nonneg x a) (f.mass_nonneg x)
  mass_le_one := by
    intro x
    rw [← Finset.sum_div]
    have hm : (∑ a, f.w x a) = f.mass x := rfl
    rw [hm]
    by_cases h : f.mass x = 0
    · rw [h]; norm_num
    · rw [div_self h]

@[simp] theorem normSub_w (f : Substrategy X A) (x : X) (a : A) :
    (normSub f).w x a = f.w x a / f.mass x := rfl

/-- Multiplying the conditional strategy back by the mass recovers the substrategy. -/
theorem mass_mul_normSub (f : Substrategy X A) (x : X) (a : A) :
    f.mass x * (normSub f).w x a = f.w x a := by
  by_cases h : f.mass x = 0
  · have hzero : f.w x a = 0 := by
      have hsum : (∑ a', f.w x a') = 0 := h
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => f.nonneg x a')).mp hsum
      exact this a (Finset.mem_univ a)
    rw [h, hzero, zero_mul]
  · rw [normSub_w, mul_div_cancel₀ _ h]

end Normalize

/-! ## A substrategy scores its mass times a strategy -/

section Deviation

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The conditional win weight at a question pair: the value of the conditional strategy pair. -/
def condWin (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) (z : X × Y) : ℝ :=
  ∑ a : A, ∑ b : B, accW G z.1 z.2 a b * (normSub f).w z.1 a * (normSub g).w z.2 b

theorem condWin_nonneg (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B)
    (z : X × Y) : 0 ≤ condWin G f g z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (accW_nonneg G _ _ _ _) ((normSub f).nonneg _ _))
      ((normSub g).nonneg _ _)

theorem condWin_le_one (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B)
    (z : X × Y) : condWin G f g z ≤ 1 := by
  classical
  have hstep : condWin G f g z ≤
      ∑ a : A, ∑ b : B, (normSub f).w z.1 a * (normSub g).w z.2 b := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h1 : accW G z.1 z.2 a b * (normSub f).w z.1 a ≤ (normSub f).w z.1 a := by
      have := accW_le_one G z.1 z.2 a b
      nlinarith [(normSub f).nonneg z.1 a, accW_nonneg G z.1 z.2 a b]
    exact mul_le_mul_of_nonneg_right h1 ((normSub g).nonneg _ _)
  refine hstep.trans ?_
  rw [← Finset.sum_mul_sum]
  have h1 : (∑ a : A, (normSub f).w z.1 a) ≤ 1 := (normSub f).mass_le_one z.1
  have h2 : (∑ b : B, (normSub g).w z.2 b) ≤ 1 := (normSub g).mass_le_one z.2
  have h1' : 0 ≤ (∑ a : A, (normSub f).w z.1 a) :=
    Finset.sum_nonneg fun a _ => (normSub f).nonneg _ _
  have h2' : 0 ≤ (∑ b : B, (normSub g).w z.2 b) :=
    Finset.sum_nonneg fun b _ => (normSub g).nonneg _ _
  nlinarith

/-- The inner double sum of `valSub` factors as mass times conditional win weight. -/
theorem inner_sum_eq (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) (z : X × Y) :
    (∑ a : A, ∑ b : B, accW G z.1 z.2 a b * f.w z.1 a * g.w z.2 b) =
      (f.mass z.1 * g.mass z.2) * condWin G f g z := by
  classical
  unfold condWin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mass_mul_normSub f z.1 a, ← mass_mul_normSub g z.2 b]
  ring

variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B]

/-- The conditional strategy pair's average score is a substrategy value, hence at most
`val(G)`. -/
theorem expect_condWin_le_value (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    expect G.q (condWin G f g) ≤ G.value := by
  classical
  have heq : expect G.q (condWin G f g) = valSub G (normSub f) (normSub g) := by
    rw [valSub_eq_wsum]
    rfl
  rw [heq]
  exact valSub_le_value G _ _

/-- **The normalization inequality** (second display in the proof of Theorem 1.2 of [BVY]).  The
value of a game against a substrategy pair is at most `val(G)` times the pair's mass, plus the mean
deviation of the pointwise mass from its average. -/
theorem valSub_le_value_add_dev (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    valSub G f g ≤ G.value * massSub G f g +
      expect G.q (fun z => |f.mass z.1 * g.mass z.2 - massSub G f g|) := by
  classical
  set γ := massSub G f g with hγ
  have hγnn : 0 ≤ γ := massSub_nonneg G f g
  have hval : valSub G f g = expect G.q (fun z => (f.mass z.1 * g.mass z.2) * condWin G f g z) := by
    rw [valSub_eq_wsum]
    unfold expect wsum
    exact Finset.sum_congr rfl fun z _ => by rw [inner_sum_eq G f g z]
  have hpt : ∀ z : X × Y, (f.mass z.1 * g.mass z.2) * condWin G f g z ≤
      |f.mass z.1 * g.mass z.2 - γ| + γ * condWin G f g z := by
    intro z
    have h0 := condWin_nonneg G f g z
    have h1 := condWin_le_one G f g z
    have hd : (f.mass z.1 * g.mass z.2 - γ) * condWin G f g z ≤
        |f.mass z.1 * g.mass z.2 - γ| := by
      rcases le_or_gt 0 (f.mass z.1 * g.mass z.2 - γ) with hs | hs
      · rw [abs_of_nonneg hs]
        nlinarith
      · rw [abs_of_neg hs]
        nlinarith
    nlinarith
  rw [hval]
  refine (expect_mono G.q hpt).trans ?_
  rw [expect_add G.q (fun z => |f.mass z.1 * g.mass z.2 - γ|) (fun z => γ * condWin G f g z),
    expect_const_mul G.q γ (condWin G f g)]
  have hle := expect_condWin_le_value G f g
  nlinarith [hγnn]

end Deviation

/-! ## The walk kernel of a concatenating graph -/

section Kernel

variable {X Y A B R₁ R₂ W Z A' B' : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype R₁] [Fintype R₂] [Fintype W] [Fintype Z] [Fintype A'] [Fintype B']
variable [DecidableEq W] [DecidableEq Z]

namespace ConcatData

variable (c : ConcatData X Y A B R₁ R₂ W Z A' B')

/-- The walk kernel of Alice's concatenating graph: the probability that the outer question drawn
at the inner question `x` is `w`. -/
def leftStep : X → W → ℝ :=
  fun x w => ∑ r₁ : R₁, if c.leftQ x r₁ = w then (c.ρ₁.p r₁ : ℝ) else 0

/-- The walk kernel of Bob's concatenating graph. -/
def rightStep : Y → Z → ℝ :=
  fun y z => ∑ r₂ : R₂, if c.rightQ y r₂ = z then (c.ρ₂.p r₂ : ℝ) else 0

/-- **Bi-regularity of Alice's concatenating graph**: the walk from the uniform law on the inner
questions lands on the uniform law on the outer ones. -/
def LeftRegular : Prop :=
  ∀ w : W, (∑ x : X, c.leftStep x w) = (Fintype.card X : ℝ) / (Fintype.card W : ℝ)

/-- Bi-regularity of Bob's concatenating graph. -/
def RightRegular : Prop :=
  ∀ z : Z, (∑ y : Y, c.rightStep y z) = (Fintype.card Y : ℝ) / (Fintype.card Z : ℝ)

omit [DecidableEq Z] in
theorem leftStep_nonneg (x : X) (w : W) : 0 ≤ c.leftStep x w := by
  refine Finset.sum_nonneg fun r₁ _ => ?_
  split
  · exact NNReal.coe_nonneg _
  · exact le_rfl

omit [DecidableEq W] in
theorem rightStep_nonneg (y : Y) (z : Z) : 0 ≤ c.rightStep y z := by
  refine Finset.sum_nonneg fun r₂ _ => ?_
  split
  · exact NNReal.coe_nonneg _
  · exact le_rfl

omit [DecidableEq Z] in
theorem sum_leftStep (x : X) : (∑ w : W, c.leftStep x w) = 1 := by
  classical
  unfold leftStep
  rw [Finset.sum_comm]
  rw [show (∑ r₁ : R₁, ∑ w : W, if c.leftQ x r₁ = w then (c.ρ₁.p r₁ : ℝ) else 0) =
      ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) from
    Finset.sum_congr rfl fun r₁ _ => by
      rw [Finset.sum_ite_eq (Finset.univ : Finset W) (c.leftQ x r₁) fun _ => (c.ρ₁.p r₁ : ℝ)]
      simp]
  exact sum_coe_p c.ρ₁

omit [DecidableEq W] in
theorem sum_rightStep (y : Y) : (∑ z : Z, c.rightStep y z) = 1 := by
  classical
  unfold rightStep
  rw [Finset.sum_comm]
  rw [show (∑ r₂ : R₂, ∑ z : Z, if c.rightQ y r₂ = z then (c.ρ₂.p r₂ : ℝ) else 0) =
      ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) from
    Finset.sum_congr rfl fun r₂ _ => by
      rw [Finset.sum_ite_eq (Finset.univ : Finset Z) (c.rightQ y r₂) fun _ => (c.ρ₂.p r₂ : ℝ)]
      simp]
  exact sum_coe_p c.ρ₂

/-- Alice's concatenating graph, as a `Games.Fortification.WalkKernel`. -/
def leftKernel (h : c.LeftRegular) : WalkKernel X W where
  step := c.leftStep
  nonneg := c.leftStep_nonneg
  row_sum := c.sum_leftStep
  col_sum := h

/-- Bob's concatenating graph, as a `Games.Fortification.WalkKernel`. -/
def rightKernel (h : c.RightRegular) : WalkKernel Y Z where
  step := c.rightStep
  nonneg := c.rightStep_nonneg
  row_sum := c.sum_rightStep
  col_sum := h

omit [DecidableEq Z] in
/-- The induced function of Alice's kernel is the `ρ₁`-average along the concatenating graph. -/
theorem pull_leftKernel (h : c.LeftRegular) (φ : W → ℝ) (x : X) :
    pull (c.leftKernel h) φ x = ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) * φ (c.leftQ x r₁) := by
  classical
  unfold pull leftKernel leftStep
  show (∑ w : W, (∑ r₁ : R₁, if c.leftQ x r₁ = w then (c.ρ₁.p r₁ : ℝ) else 0) * φ w) = _
  rw [show (∑ w : W, (∑ r₁ : R₁, if c.leftQ x r₁ = w then (c.ρ₁.p r₁ : ℝ) else 0) * φ w) =
      ∑ w : W, ∑ r₁ : R₁, (if c.leftQ x r₁ = w then (c.ρ₁.p r₁ : ℝ) * φ w else 0) from
    Finset.sum_congr rfl fun w _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r₁ _ => by split <;> simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_ite_eq (Finset.univ : Finset W) (c.leftQ x r₁)
    fun w => (c.ρ₁.p r₁ : ℝ) * φ w]
  simp

omit [DecidableEq W] in
theorem pull_rightKernel (h : c.RightRegular) (ψ : Z → ℝ) (y : Y) :
    pull (c.rightKernel h) ψ y = ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) * ψ (c.rightQ y r₂) := by
  classical
  unfold pull rightKernel rightStep
  show (∑ z : Z, (∑ r₂ : R₂, if c.rightQ y r₂ = z then (c.ρ₂.p r₂ : ℝ) else 0) * ψ z) = _
  rw [show (∑ z : Z, (∑ r₂ : R₂, if c.rightQ y r₂ = z then (c.ρ₂.p r₂ : ℝ) else 0) * ψ z) =
      ∑ z : Z, ∑ r₂ : R₂, (if c.rightQ y r₂ = z then (c.ρ₂.p r₂ : ℝ) * ψ z else 0) from
    Finset.sum_congr rfl fun z _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r₂ _ => by split <;> simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [Finset.sum_ite_eq (Finset.univ : Finset Z) (c.rightQ y r₂)
    fun z => (c.ρ₂.p r₂ : ℝ) * ψ z]
  simp

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq Z] [DecidableEq B] in
/-- **The mass of a collapsed substrategy is the induced function of the outer mass.**  This is
the identity that lets Claim 5.1 (`expect_abs_prod_sub_le`) be applied to a concatenated game. -/
theorem mass_collapseSub (h : c.LeftRegular) (f : Substrategy W A') :
    (c.collapseSub f).mass = pull (c.leftKernel h) f.mass := by
  funext x
  have hs : (c.collapseSub f).mass x = ∑ a : A, c.collapseW f.w x a := rfl
  rw [hs, c.sum_collapseW f.w x, c.pull_leftKernel h f.mass x]
  rfl

omit [DecidableEq W] [DecidableEq A] in
theorem mass_collapseSub' (h : c.RightRegular) (g : Substrategy Z B') :
    (c.collapseSub' g).mass = pull (c.rightKernel h) g.mass := by
  funext y
  have hs : (c.collapseSub' g).mass y = ∑ b : B, c.collapseZ g.w y b := rfl
  rw [hs, c.sum_collapseZ g.w y, c.pull_rightKernel h g.mass y]
  rfl

end ConcatData

end Kernel

/-! ## The trivial estimate: a substrategy scores at most its mass -/

section Trivial

variable {Ω W Z A B : Type*}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]

theorem eaccW_le_one (E : EGame Ω W Z A B) (ω : Ω) (a : A) (b : B) : eaccW E ω a b ≤ 1 := by
  unfold eaccW; split <;> norm_num

/-- **The trivial estimate.**  The value of a hidden-edge game against a substrategy pair is at
most the pair's mass: acceptance is an indicator, and the answer weights sum to the masses. -/
theorem valSubE_le_massSubE (E : EGame Ω W Z A B) (f : Substrategy W A) (g : Substrategy Z B) :
    valSubE E f g ≤ massSubE E f g := by
  classical
  unfold valSubE wvalE massSubE
  refine Finset.sum_le_sum fun ω _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have hle : (∑ a : A, ∑ b : B, eaccW E ω a b * f.w (E.left ω) a * g.w (E.right ω) b) ≤
      ∑ a : A, ∑ b : B, f.w (E.left ω) a * g.w (E.right ω) b := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h1 : eaccW E ω a b * f.w (E.left ω) a ≤ f.w (E.left ω) a := by
      nlinarith [eaccW_le_one E ω a b, eaccW_nonneg E ω a b, f.nonneg (E.left ω) a]
    exact mul_le_mul_of_nonneg_right h1 (g.nonneg _ _)
  refine hle.trans (le_of_eq ?_)
  rw [Substrategy.mass, Substrategy.mass, Finset.sum_mul_sum]

end Trivial

/-! ## Elementary square-root bookkeeping -/

section Sqrt

/-- From `a² ≤ b²` and `0 ≤ b`, conclude `a ≤ b`. -/
theorem le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- The mean square of a `[0,1]`-valued function is at most `1`. -/
theorem sqrt_mean_sq_le_one {T : Type*} [Fintype T] [Nonempty T] {u : T → ℝ}
    (h0 : ∀ t, 0 ≤ u t) (h1 : ∀ t, u t ≤ 1) : Real.sqrt (mean (fun t => u t ^ 2)) ≤ 1 := by
  have hle : mean (fun t => u t ^ 2) ≤ 1 := by
    calc mean (fun t => u t ^ 2) ≤ mean (fun _ : T => (1 : ℝ)) := by
          refine mean_mono fun t => ?_
          nlinarith [h0 t, h1 t]
      _ = 1 := mean_const 1
  calc Real.sqrt (mean (fun t => u t ^ 2)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
    _ = 1 := Real.sqrt_one

/-- The mean square of a `[0,1]`-valued function is at most its mean. -/
theorem mean_sq_le_mean {T : Type*} [Fintype T] [Nonempty T] {u : T → ℝ}
    (h0 : ∀ t, 0 ≤ u t) (h1 : ∀ t, u t ≤ 1) : mean (fun t => u t ^ 2) ≤ mean u := by
  refine mean_mono fun t => ?_
  nlinarith [h0 t, h1 t]

end Sqrt

/-! ## The main estimate and Theorem 1.2 -/

section Main

variable {X Y A B R₁ R₂ W Z A' B' : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype R₁] [Fintype R₂] [Fintype W] [Fintype Z] [Fintype A'] [Fintype B']
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable [DecidableEq W] [DecidableEq Z]
variable [Nonempty X] [Nonempty Y] [Nonempty W] [Nonempty Z] [Nonempty A] [Nonempty B]

/-- **The main estimate** (first display in the proof of Theorem 1.2 of [BVY]).  For a
concatenated game whose two concatenating graphs are bi-regular `λ`-spectral expanders and whose
inner game is bi-regular,

`val(G', f, g) ≤ val(G)·γ + 2λ√γ + 4λ²`,  where `γ` is the mass of the substrategy pair.

(The paper's constant is `2√2 λ`; see `Games.BVY.ExpAverages` for why `2λ` is available.) -/
theorem valSubE_game_le (c : ConcatData X Y A B R₁ R₂ W Z A' B') (G : Game X Y A B)
    {lam : ℝ} (hlam : 0 ≤ lam) (hbi : IsBiregular G.q)
    (hXreg : c.LeftRegular) (hYreg : c.RightRegular)
    (hcX : HasVarianceContraction (c.leftKernel hXreg) lam)
    (hcY : HasVarianceContraction (c.rightKernel hYreg) lam)
    (f : Substrategy W A') (g : Substrategy Z B') :
    valSubE (c.game G) f g ≤
      G.value * massSubE (c.game G) f g +
        2 * lam * Real.sqrt (massSubE (c.game G) f g) + 4 * lam ^ 2 := by
  classical
  set HX := c.leftKernel hXreg with hHX
  set HY := c.rightKernel hYreg with hHY
  set cf := c.collapseSub f with hcf
  set cg := c.collapseSub' g with hcg
  set γ := massSub G cf cg with hγ
  have hγE : massSubE (c.game G) f g = γ := c.massSubE_game G f g
  have hγnn : 0 ≤ γ := massSub_nonneg G cf cg
  -- The collapsed masses are the induced functions of the outer masses.
  have hmf : cf.mass = pull HX f.mass := c.mass_collapseSub hXreg f
  have hmg : cg.mass = pull HY g.mass := c.mass_collapseSub' hYreg g
  -- Step 1: normalization.
  have hstep1 : valSubE (c.game G) f g ≤ G.value * γ +
      expect G.q (fun z => |cf.mass z.1 * cg.mass z.2 - γ|) := by
    rw [c.valSubE_game G f g]
    exact valSub_le_value_add_dev G cf cg
  -- Step 2: the deviation term, by Claim 5.1.
  set F₂ := Real.sqrt (mean (fun w => f.mass w ^ 2)) with hF₂
  set G₂ := Real.sqrt (mean (fun z => g.mass z ^ 2)) with hG₂
  have hγeq : γ = expect G.q (fun z => pull HX f.mass z.1 * pull HY g.mass z.2) := by
    rw [hγ]
    unfold massSub expect
    exact Finset.sum_congr rfl fun z _ => by rw [← hmf, ← hmg]
  have hdev : expect G.q (fun z => |cf.mass z.1 * cg.mass z.2 - γ|) ≤
      2 * lam * (F₂ * G₂) + 2 * lam ^ 2 * (F₂ * G₂) := by
    have hmain := expect_abs_prod_sub_le (μ := G.q) (HX := HX) (HY := HY)
      hbi hlam hcX hcY f.mass g.mass
    rw [← hγeq] at hmain
    refine le_trans (le_of_eq ?_) hmain
    refine expect_congr G.q fun z => ?_
    rw [hmf, hmg]
  -- Step 3: bounding `F₂ · G₂`.
  have hFnn : 0 ≤ F₂ := Real.sqrt_nonneg _
  have hGnn : 0 ≤ G₂ := Real.sqrt_nonneg _
  have hF1 : F₂ ≤ 1 :=
    sqrt_mean_sq_le_one (fun w => f.mass_nonneg w) (fun w => f.mass_le_one' w)
  have hG1 : G₂ ≤ 1 :=
    sqrt_mean_sq_le_one (fun z => g.mass_nonneg z) (fun z => g.mass_le_one' z)
  have hprod1 : F₂ * G₂ ≤ 1 := by nlinarith
  have hsq : (F₂ * G₂) ^ 2 ≤ mean f.mass * mean g.mass := by
    have e1 : F₂ ^ 2 = mean (fun w => f.mass w ^ 2) := Real.sq_sqrt (mean_sq_nonneg _)
    have e2 : G₂ ^ 2 = mean (fun z => g.mass z ^ 2) := Real.sq_sqrt (mean_sq_nonneg _)
    have h1 : mean (fun w => f.mass w ^ 2) ≤ mean f.mass :=
      mean_sq_le_mean (fun w => f.mass_nonneg w) (fun w => f.mass_le_one' w)
    have h2 : mean (fun z => g.mass z ^ 2) ≤ mean g.mass :=
      mean_sq_le_mean (fun z => g.mass_nonneg z) (fun z => g.mass_le_one' z)
    have hm1 : 0 ≤ mean (fun w => f.mass w ^ 2) := mean_sq_nonneg _
    have hm2 : 0 ≤ mean (fun z => g.mass z ^ 2) := mean_sq_nonneg _
    rw [mul_pow, e1, e2]
    nlinarith
  have hmeanprod : mean f.mass * mean g.mass ≤ γ + lam ^ 2 * (F₂ * G₂) := by
    have h := abs_expect_prod_sub_mul_le (μ := G.q) (HX := HX) (HY := HY)
      hbi hlam hcX hcY f.mass g.mass
    rw [← hγeq] at h
    have := (abs_le.mp h).2
    linarith
  have hA : F₂ * G₂ ≤ Real.sqrt γ + lam := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsg : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγnn
    have hsgnn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
    have hstep : (F₂ * G₂) ^ 2 ≤ γ + lam ^ 2 := by
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      nlinarith
    nlinarith
  rw [hγE]
  have hfinal : 2 * lam * (F₂ * G₂) + 2 * lam ^ 2 * (F₂ * G₂) ≤
      2 * lam * Real.sqrt γ + 4 * lam ^ 2 := by
    have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
    nlinarith
  linarith [hstep1, hdev, hfinal]

/-- **Theorem 1.2 of [BVY]** (classical fortification).

If `G` is bi-regular and the two concatenating graphs are bi-regular `λ`-spectral expanders with
`λ ≤ (ε/2)√(δ/2)`, `0 ≤ ε ≤ 1` and `0 ≤ δ`, then the concatenated game is `(ε, δ)`-weakly
fortified against classical substrategies, relative to `val(G)`.

This is the hypothesis `IsWeaklyFortifiedE` of Proposition 4.1 (`value_tensor_le`) and
Theorem 3.4 (`value_tensorPowE_le`). -/
theorem isWeaklyFortifiedE_game (c : ConcatData X Y A B R₁ R₂ W Z A' B') (G : Game X Y A B)
    {lam ε δ : ℝ} (hlam : 0 ≤ lam) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hcond : lam ≤ (ε / 2) * Real.sqrt (δ / 2))
    (hbi : IsBiregular G.q)
    (hXreg : c.LeftRegular) (hYreg : c.RightRegular)
    (hcX : HasVarianceContraction (c.leftKernel hXreg) lam)
    (hcY : HasVarianceContraction (c.rightKernel hYreg) lam) :
    IsWeaklyFortifiedE (c.game G) G.value ε δ := by
  classical
  intro f g
  set γ := massSubE (c.game G) f g with hγ
  have hγnn : 0 ≤ γ := massSubE_nonneg (c.game G) f g
  have hvnn : 0 ≤ G.value := G.value_nonneg
  rcases le_or_gt γ δ with hcase | hcase
  · -- Small mass: the trivial estimate `val(G', f, g) ≤ γ` suffices.
    have htriv : valSubE (c.game G) f g ≤ γ := valSubE_le_massSubE (c.game G) f g
    nlinarith
  · -- Large mass: divide the two error terms by `γ > δ`.
    have hmain := valSubE_game_le c G hlam hbi hXreg hYreg hcX hcY f g
    rw [← hγ] at hmain
    have hsq : lam ^ 2 ≤ ε ^ 2 * δ / 8 := by
      have hnn : (0 : ℝ) ≤ (ε / 2) * Real.sqrt (δ / 2) := by positivity
      have h2 : lam ^ 2 ≤ ((ε / 2) * Real.sqrt (δ / 2)) ^ 2 := by nlinarith
      have h3 : ((ε / 2) * Real.sqrt (δ / 2)) ^ 2 = (ε / 2) ^ 2 * (δ / 2) := by
        rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ δ / 2)]
      rw [h3] at h2
      linarith [h2]
    have hδγ : δ ≤ γ := le_of_lt hcase
    have hsg : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγnn
    have hsgnn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
    -- `2λ√γ ≤ εγ`, because `(2λ√γ)² = 4λ²γ ≤ (ε²δ/2)γ ≤ (εγ)²/2`.
    have hterm1 : 2 * lam * Real.sqrt γ ≤ ε * γ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have hexp : (2 * lam * Real.sqrt γ) ^ 2 = 4 * lam ^ 2 * γ := by
        rw [mul_pow, mul_pow, hsg]; ring
      rw [hexp]
      have hstep1 : 4 * lam ^ 2 * γ ≤ (ε ^ 2 * δ / 2) * γ :=
        mul_le_mul_of_nonneg_right (by linarith) hγnn
      have hstep2 : (ε ^ 2 * δ / 2) * γ ≤ (ε ^ 2 * γ / 2) * γ := by
        refine mul_le_mul_of_nonneg_right ?_ hγnn
        nlinarith [sq_nonneg ε]
      nlinarith [hstep1, hstep2, sq_nonneg (ε * γ)]
    -- `4λ² ≤ ε²δ/2 ≤ δ`.
    have hterm2 : 4 * lam ^ 2 ≤ δ := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hεδ : ε ^ 2 * δ ≤ δ := by nlinarith
      linarith
    nlinarith [hmain, hterm1, hterm2]

end Main

end

end Games.BVY
