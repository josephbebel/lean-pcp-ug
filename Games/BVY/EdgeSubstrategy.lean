import Games.BVY.Substrategy
import Games.Fortification.Descend

/-!
# Substrategies for hidden-edge games

This file develops classical substrategies (Definition 2.1 of Bavarian–Vidick–Yuen, *Parallel
repetition via fortification: analytic view and the quantum case*, arXiv:1603.05349) and the value
of a game against a substrategy pair (Definition 2.2) for hidden-edge games.

`Games.BVY.Substrategy` sets up substrategies for `Games.Game`, whose constraint is a function of
the *question pair*.  Theorem 3.4 of the paper is about **concatenated** games, which live on a
multigraph and are therefore modelled by `Games.Fortification.EGame` (the constraint is a function
of the hidden edge).  This file develops substrategies for `EGame`.

Everything is phrased through one bilinear form,

`wsum q V Φ Ψ = ∑_z q(z) ∑_{a,b} V(z, a, b) · Φ(z₁, a) · Ψ(z₂, b)`,

with the acceptance indicator entering as the weight `V`.  This lets the concatenation identity
(`Games.BVY.ConcatData.concat_wsum`) be proved once and used both for the value (`V` the
acceptance indicator) and for the mass (`V = 1`).

The main results are

* `wvalE_le_value_of_full` and `valSubE_le_value`: the value of a game against a substrategy pair
  is at most its deterministic value (substrategies do not help, and neither does shared
  randomness);
* `EGame.tensor`: the one-round product of two hidden-edge games, and `value_tensor_le_right`;
* `ESim`: a relabelling of the hidden-edge type, under which value and substrategy value are
  invariant.  It is needed because the hidden-edge type of a *product of concatenated games* is a
  reshuffle of the hidden-edge type of the *concatenation of the product games*.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## The bilinear form -/

section WSum

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **The weighted bilinear form** attached to a question law `q` and a weight `V`.

With `V` the acceptance indicator this is the value of a game against a substrategy pair; with
`V = 1` it is the substrategy pair's mass. -/
def wsum (q : FDist (X × Y)) (V : X → Y → A → B → ℝ) (Φ : X → A → ℝ) (Ψ : Y → B → ℝ) : ℝ :=
  ∑ z : X × Y, (q.p z : ℝ) * ∑ a : A, ∑ b : B, V z.1 z.2 a b * Φ z.1 a * Ψ z.2 b

theorem wsum_nonneg {q : FDist (X × Y)} {V : X → Y → A → B → ℝ} {Φ : X → A → ℝ} {Ψ : Y → B → ℝ}
    (hV : ∀ x y a b, 0 ≤ V x y a b) (hΦ : ∀ x a, 0 ≤ Φ x a) (hΨ : ∀ y b, 0 ≤ Ψ y b) :
    0 ≤ wsum q V Φ Ψ :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (NNReal.coe_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (hV _ _ _ _) (hΦ _ _)) (hΨ _ _))

/-- `wsum` is monotone in the weight, for nonnegative arguments. -/
theorem wsum_mono_weight {q : FDist (X × Y)} {V V' : X → Y → A → B → ℝ}
    {Φ : X → A → ℝ} {Ψ : Y → B → ℝ}
    (hV : ∀ x y a b, V x y a b ≤ V' x y a b)
    (hΦ : ∀ x a, 0 ≤ Φ x a) (hΨ : ∀ y b, 0 ≤ Ψ y b) :
    wsum q V Φ Ψ ≤ wsum q V' Φ Ψ := by
  refine Finset.sum_le_sum fun z _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hV z.1 z.2 a b) (hΦ z.1 a)) (hΨ z.2 b)

end WSum

/-! ## The acceptance weight of a game, and `valSub` / `massSub` as `wsum`s -/

section GameWSum

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The acceptance indicator of a game, as a `wsum` weight. -/
def accW (G : Game X Y A B) : X → Y → A → B → ℝ :=
  fun x y a b => if G.accept x y a b then (1 : ℝ) else 0

theorem accW_nonneg (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) : 0 ≤ accW G x y a b := by
  unfold accW; split <;> norm_num

theorem accW_le_one (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) : accW G x y a b ≤ 1 := by
  unfold accW; split <;> norm_num

theorem valSub_eq_wsum (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    valSub G f g = wsum G.q (accW G) f.w g.w := by
  classical
  unfold valSub wsum accW
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : G.accept z.1 z.2 a b <;> simp [h]

theorem massSub_eq_wsum (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    massSub G f g = wsum G.q (fun _ _ _ _ => (1 : ℝ)) f.w g.w := by
  classical
  unfold massSub wsum Substrategy.mass
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end GameWSum

/-! ## Substrategy value of a hidden-edge game -/

section EdgeValue

variable {Ω W Z A B : Type*}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]

/-- Acceptance of a hidden-edge game is an arbitrary predicate; decidability is classical. -/
instance eacceptDecidable (E : EGame Ω W Z A B) (ω : Ω) (a : A) (b : B) :
    Decidable (E.accept ω a b) := Classical.propDecidable _

/-- The acceptance indicator of a hidden-edge game. -/
def eaccW (E : EGame Ω W Z A B) : Ω → A → B → ℝ :=
  fun ω a b => if E.accept ω a b then (1 : ℝ) else 0

theorem eaccW_nonneg (E : EGame Ω W Z A B) (ω : Ω) (a : A) (b : B) : 0 ≤ eaccW E ω a b := by
  unfold eaccW; split <;> norm_num

/-- **The value of a hidden-edge game against a pair of weightings.** -/
def wvalE (E : EGame Ω W Z A B) (Φ : W → A → ℝ) (Ψ : Z → B → ℝ) : ℝ :=
  ∑ ω : Ω, (E.q.p ω : ℝ) *
    ∑ a : A, ∑ b : B, eaccW E ω a b * Φ (E.left ω) a * Ψ (E.right ω) b

/-- The value of a hidden-edge game against a substrategy pair. -/
def valSubE (E : EGame Ω W Z A B) (f : Substrategy W A) (g : Substrategy Z B) : ℝ :=
  wvalE E f.w g.w

/-- The mass of a substrategy pair, measured by the hidden-edge law. -/
def massSubE (E : EGame Ω W Z A B) (f : Substrategy W A) (g : Substrategy Z B) : ℝ :=
  ∑ ω : Ω, (E.q.p ω : ℝ) * (f.mass (E.left ω) * g.mass (E.right ω))

theorem wvalE_nonneg (E : EGame Ω W Z A B) {Φ : W → A → ℝ} {Ψ : Z → B → ℝ}
    (hΦ : ∀ w a, 0 ≤ Φ w a) (hΨ : ∀ z b, 0 ≤ Ψ z b) : 0 ≤ wvalE E Φ Ψ :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (NNReal.coe_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (eaccW_nonneg E _ _ _) (hΦ _ _)) (hΨ _ _))

theorem valSubE_nonneg (E : EGame Ω W Z A B) (f : Substrategy W A) (g : Substrategy Z B) :
    0 ≤ valSubE E f g :=
  wvalE_nonneg E (fun _ _ => f.nonneg _ _) (fun _ _ => g.nonneg _ _)

theorem massSubE_nonneg (E : EGame Ω W Z A B) (f : Substrategy W A) (g : Substrategy Z B) :
    0 ≤ massSubE E f g :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (f.mass_nonneg _) (g.mass_nonneg _))

/-- `wvalE` is monotone in each weighting. -/
theorem wvalE_mono (E : EGame Ω W Z A B) {Φ Φ' : W → A → ℝ} {Ψ Ψ' : Z → B → ℝ}
    (hΦ0 : ∀ w a, 0 ≤ Φ w a) (hΨ0 : ∀ z b, 0 ≤ Ψ z b)
    (hΦ : ∀ w a, Φ w a ≤ Φ' w a) (hΨ : ∀ z b, Ψ z b ≤ Ψ' z b) :
    wvalE E Φ Ψ ≤ wvalE E Φ' Ψ' := by
  refine Finset.sum_le_sum fun ω _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h1 := hΦ (E.left ω) a
  have h2 := hΨ (E.right ω) b
  have h3 := hΦ0 (E.left ω) a
  have h4 := hΨ0 (E.right ω) b
  have h5 := eaccW_nonneg E ω a b
  have hΦ'0 : 0 ≤ Φ' (E.left ω) a := le_trans h3 h1
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h5) h2 h4 (mul_nonneg h5 hΦ'0)

end EdgeValue

/-! ## Substrategies do not help

The value of a game against a substrategy pair is at most its deterministic value.  The proof
fills each substrategy up to a randomized strategy (which only increases the value), then samples
the whole randomized strategy in advance as a shared seed (a *function* `W → A` drawn from the
product of the per-question laws) and applies `EGame.randomized_strategies_do_not_help`. -/

section NoHelp

variable {Ω W Z A B : Type*}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B] [DecidableEq W] [DecidableEq Z] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
/-- **Randomized strategies do not help**, in weighting form. -/
theorem wvalE_le_value_of_full (E : EGame Ω W Z A B) (Φ : W → A → ℝ) (Ψ : Z → B → ℝ)
    (hΦ0 : ∀ w a, 0 ≤ Φ w a) (hΨ0 : ∀ z b, 0 ≤ Ψ z b)
    (hΦ1 : ∀ w, (∑ a, Φ w a) = 1) (hΨ1 : ∀ z, (∑ b, Ψ z b) = 1) :
    wvalE E Φ Ψ ≤ E.value := by
  classical
  set α : W → FDist A := fun w => fdistOfNonneg (Φ w) (hΦ0 w) (hΦ1 w) with hα
  set β : Z → FDist B := fun z => fdistOfNonneg (Ψ z) (hΨ0 z) (hΨ1 z) with hβ
  set ρ : FDist ((W → A) × (Z → B)) := (FDist.pi α).prod (FDist.pi β) with hρ
  set ind : Ω → ((W → A) × (Z → B)) → ℝ := fun ω r =>
    if E.accept ω (r.1 (E.left ω)) (r.2 (E.right ω)) then (1 : ℝ) else 0 with hind
  -- Each seeded strategy's win probability, as a sum over hidden edges.
  have hwin : ∀ r : (W → A) × (Z → B),
      E.winProb (r.1, r.2) = ∑ ω : Ω, (E.q.p ω : ℝ) * ind ω r := by
    intro r
    unfold EGame.winProb
    rw [FDist.prob_eq_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hacc : E.accept ω (r.1 (E.left ω)) (r.2 (E.right ω)) <;> simp [hind, hacc]
  -- The inner double sum is the seed average, evaluated coordinatewise.
  have hA : ∀ ω : Ω,
      (∑ a : A, ∑ b : B, eaccW E ω a b * Φ (E.left ω) a * Ψ (E.right ω) b) =
        ∑ r : (W → A) × (Z → B), (ρ.p r : ℝ) * ind ω r := by
    intro ω
    rw [hρ, sum_pi_prod_eval α β (E.left ω) (E.right ω)
      (fun a b => if E.accept ω a b then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hα, hβ]
    simp only [fdistOfNonneg_apply, eaccW]
    ring
  have hswap : (∑ ω : Ω, (E.q.p ω : ℝ) *
        ∑ r : (W → A) × (Z → B), (ρ.p r : ℝ) * ind ω r) =
      ∑ r : (W → A) × (Z → B), (ρ.p r : ℝ) * ∑ ω : Ω, (E.q.p ω : ℝ) * ind ω r := by
    calc
      (∑ ω : Ω, (E.q.p ω : ℝ) * ∑ r : (W → A) × (Z → B), (ρ.p r : ℝ) * ind ω r)
          = ∑ ω : Ω, ∑ r : (W → A) × (Z → B), (E.q.p ω : ℝ) * (ρ.p r : ℝ) * ind ω r :=
            Finset.sum_congr rfl fun ω _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : (W → A) × (Z → B), ∑ ω : Ω, (E.q.p ω : ℝ) * (ρ.p r : ℝ) * ind ω r :=
            Finset.sum_comm
      _ = ∑ r : (W → A) × (Z → B), (ρ.p r : ℝ) * ∑ ω : Ω, (E.q.p ω : ℝ) * ind ω r :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω _ => by ring
  have hkey : wvalE E Φ Ψ = ∑ r : (W → A) × (Z → B), (ρ.p r : ℝ) * E.winProb (r.1, r.2) := by
    unfold wvalE
    rw [Finset.sum_congr rfl fun ω _ => by rw [hA ω], hswap]
    exact Finset.sum_congr rfl fun r _ => by rw [hwin r]
  rw [hkey]
  exact E.randomized_strategies_do_not_help ρ (fun r => r.1) (fun r => r.2)

/-- Filling a substrategy up to a randomized strategy: put the missing mass on a fixed answer. -/
def fill (f : Substrategy W A) : W → A → ℝ :=
  fun w a => f.w w a + (if a = Classical.arbitrary A then 1 - f.mass w else 0)

omit [DecidableEq W] in
theorem fill_nonneg (f : Substrategy W A) (w : W) (a : A) : 0 ≤ fill f w a := by
  have h0 := f.nonneg w a
  have h1 : f.mass w ≤ 1 := f.mass_le_one w
  unfold fill
  split <;> linarith

omit [DecidableEq W] in
theorem le_fill (f : Substrategy W A) (w : W) (a : A) : f.w w a ≤ fill f w a := by
  have h1 : f.mass w ≤ 1 := f.mass_le_one w
  unfold fill
  split <;> linarith

omit [DecidableEq W] in
theorem sum_fill (f : Substrategy W A) (w : W) : (∑ a, fill f w a) = 1 := by
  unfold fill
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.univ : Finset A) (Classical.arbitrary A)
      (fun _ => 1 - f.mass w)]
  simp only [Finset.mem_univ, ite_true]
  have hm : (∑ a, f.w w a) = f.mass w := rfl
  rw [hm]
  ring

/-- **Substrategies do not help**: the value of `E` against any substrategy pair is at most
`val(E)`. -/
theorem valSubE_le_value (E : EGame Ω W Z A B) (f : Substrategy W A) (g : Substrategy Z B) :
    valSubE E f g ≤ E.value := by
  classical
  refine le_trans ?_ (wvalE_le_value_of_full E (fill f) (fill g)
    (fill_nonneg f) (fill_nonneg g) (sum_fill f) (sum_fill g))
  exact wvalE_mono E (fun _ _ => f.nonneg _ _) (fun _ _ => g.nonneg _ _)
    (le_fill f) (le_fill g)

end NoHelp

end

end Games.BVY

namespace Games.Fortification

open Games
open scoped BigOperators

noncomputable section

namespace EGame

variable {Ω₁ Ω₂ W₁ W₂ Z₁ Z₂ A₁ A₂ B₁ B₂ : Type*}
variable [Fintype Ω₁] [Fintype Ω₂] [Fintype W₁] [Fintype W₂] [Fintype Z₁] [Fintype Z₂]
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]

/-- **The one-round product of two hidden-edge games.**  Independent hidden edges, both
constraints must hold.  Unlike `Game.tensor`, no reshuffling is needed: the hidden edge of the
product is the pair of hidden edges. -/
def tensor (E₁ : EGame Ω₁ W₁ Z₁ A₁ B₁) (E₂ : EGame Ω₂ W₂ Z₂ A₂ B₂) :
    EGame (Ω₁ × Ω₂) (W₁ × W₂) (Z₁ × Z₂) (A₁ × A₂) (B₁ × B₂) where
  q := E₁.q.prod E₂.q
  left := fun ω => (E₁.left ω.1, E₂.left ω.2)
  right := fun ω => (E₁.right ω.1, E₂.right ω.2)
  accept := fun ω a b => E₁.accept ω.1 a.1 b.1 ∧ E₂.accept ω.2 a.2 b.2

@[simp]
theorem tensor_q (E₁ : EGame Ω₁ W₁ Z₁ A₁ B₁) (E₂ : EGame Ω₂ W₂ Z₂ A₂ B₂) :
    (E₁.tensor E₂).q = E₁.q.prod E₂.q := rfl

end EGame

end

end Games.Fortification

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

section Tensor

variable {Ω₁ Ω₂ W₁ W₂ Z₁ Z₂ A₁ A₂ B₁ B₂ : Type*}
variable [Fintype Ω₁] [Fintype Ω₂] [Fintype W₁] [Fintype W₂] [Fintype Z₁] [Fintype Z₂]
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]

/-- **A product is no better than either factor.**  For each fixed pair of first-round questions
the strategy restricts to a `E₂`-strategy, whose win probability is at most `val(E₂)`. -/
theorem value_tensor_le_right (E₁ : EGame Ω₁ W₁ Z₁ A₁ B₁) (E₂ : EGame Ω₂ W₂ Z₂ A₂ B₂)
    [Nonempty A₁] [Nonempty A₂] [Nonempty B₁] [Nonempty B₂] :
    (E₁.tensor E₂).value ≤ E₂.value := by
  classical
  refine EGame.value_le_of_forall_strategy _ ?_
  intro τ
  set sa : Ω₁ → W₂ → A₂ := fun ω₁ w => (τ.1 (E₁.left ω₁, w)).2 with hsa
  set sb : Ω₁ → Z₂ → B₂ := fun ω₁ z => (τ.2 (E₁.right ω₁, z)).2 with hsb
  have hle : (E₁.tensor E₂).winProb τ ≤
      ∑ ω₁ : Ω₁, (E₁.q.p ω₁ : ℝ) * E₂.winProb (sa ω₁, sb ω₁) := by
    unfold EGame.winProb
    rw [FDist.prob_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun ω₁ _ => ?_
    rw [FDist.prob_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω₂ _ => ?_
    have hqp : (((E₁.tensor E₂).q.p (ω₁, ω₂) : NNReal) : ℝ) =
        (E₁.q.p ω₁ : ℝ) * (E₂.q.p ω₂ : ℝ) := by
      rw [EGame.tensor_q, FDist.prod_apply]
      push_cast
      ring
    have hnn1 : (0 : ℝ) ≤ (E₁.q.p ω₁ : ℝ) := NNReal.coe_nonneg _
    have hnn2 : (0 : ℝ) ≤ (E₂.q.p ω₂ : ℝ) := NNReal.coe_nonneg _
    by_cases h2 : E₂.accept ω₂ (sa ω₁ (E₂.left ω₂)) (sb ω₁ (E₂.right ω₂))
    · by_cases h1 : E₁.accept ω₁ (τ.1 (E₁.left ω₁, E₂.left ω₂)).1
          (τ.2 (E₁.right ω₁, E₂.right ω₂)).1
      · have hacc : (E₁.tensor E₂).accept (ω₁, ω₂)
            (τ.1 ((E₁.tensor E₂).left (ω₁, ω₂))) (τ.2 ((E₁.tensor E₂).right (ω₁, ω₂))) :=
          ⟨h1, h2⟩
        rw [ite_eq_left hacc, ite_eq_left h2, hqp]
      · have hacc : ¬ ((E₁.tensor E₂).accept (ω₁, ω₂)
            (τ.1 ((E₁.tensor E₂).left (ω₁, ω₂))) (τ.2 ((E₁.tensor E₂).right (ω₁, ω₂)))) := by
          intro hc; exact h1 hc.1
        rw [ite_eq_right hacc, ite_eq_left h2]
        positivity
    · have hacc : ¬ ((E₁.tensor E₂).accept (ω₁, ω₂)
          (τ.1 ((E₁.tensor E₂).left (ω₁, ω₂))) (τ.2 ((E₁.tensor E₂).right (ω₁, ω₂)))) := by
        intro hc; exact h2 hc.2
      rw [ite_eq_right hacc, ite_eq_right h2]
      simp
  exact hle.trans (E₂.randomized_strategies_do_not_help E₁.q sa sb)

end Tensor

/-! ## Relabelling the hidden edge

The hidden-edge type of a *product of concatenated games* is a reshuffle of the hidden-edge type
of the *concatenation of the product games*.  `ESim` records such a reshuffle; value and
substrategy value are invariant under it. -/

section Sim

variable {Ω₁ Ω₂ Ω₃ W Z A B : Type*}
variable [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]

/-- **A relabelling of the hidden edge.**  Two hidden-edge games with the same question and
answer types whose hidden-edge types are matched by a measure-preserving bijection. -/
structure ESim (E₁ : EGame Ω₁ W Z A B) (E₂ : EGame Ω₂ W Z A B) where
  /-- The bijection between hidden-edge types. -/
  e : Ω₁ ≃ Ω₂
  /-- It preserves the verifier's law. -/
  hq : ∀ ω, ((E₂.q.p (e ω) : NNReal) : ℝ) = ((E₁.q.p ω : NNReal) : ℝ)
  /-- It preserves Alice's view. -/
  hl : ∀ ω, E₂.left (e ω) = E₁.left ω
  /-- It preserves Bob's view. -/
  hr : ∀ ω, E₂.right (e ω) = E₁.right ω
  /-- It preserves the constraint. -/
  hacc : ∀ ω a b, E₂.accept (e ω) a b ↔ E₁.accept ω a b

namespace ESim

variable {E₁ : EGame Ω₁ W Z A B} {E₂ : EGame Ω₂ W Z A B} {E₃ : EGame Ω₃ W Z A B}

/-- Relabelling is reflexive. -/
def refl (E : EGame Ω₁ W Z A B) : ESim E E where
  e := Equiv.refl _
  hq := fun _ => rfl
  hl := fun _ => rfl
  hr := fun _ => rfl
  hacc := fun _ _ _ => Iff.rfl

/-- Relabelling is transitive. -/
def trans (s : ESim E₁ E₂) (t : ESim E₂ E₃) : ESim E₁ E₃ where
  e := s.e.trans t.e
  hq := fun ω => by
    have := t.hq (s.e ω)
    have h2 := s.hq ω
    simpa [Equiv.trans_apply] using this.trans h2
  hl := fun ω => by
    have := t.hl (s.e ω)
    simpa [Equiv.trans_apply] using this.trans (s.hl ω)
  hr := fun ω => by
    have := t.hr (s.e ω)
    simpa [Equiv.trans_apply] using this.trans (s.hr ω)
  hacc := fun ω a b => by
    have := t.hacc (s.e ω) a b
    simpa [Equiv.trans_apply] using this.trans (s.hacc ω a b)

/-- Win probabilities are invariant under relabelling. -/
theorem winProb_eq (s : ESim E₁ E₂) (σ : Strategy W Z A B) : E₁.winProb σ = E₂.winProb σ := by
  classical
  unfold EGame.winProb
  rw [FDist.prob_eq_sum, FDist.prob_eq_sum]
  refine Fintype.sum_equiv s.e _ _ ?_
  intro ω
  have hiff : E₂.accept (s.e ω) (σ.1 (E₂.left (s.e ω))) (σ.2 (E₂.right (s.e ω))) ↔
      E₁.accept ω (σ.1 (E₁.left ω)) (σ.2 (E₁.right ω)) := by
    have hl : σ.1 (E₂.left (s.e ω)) = σ.1 (E₁.left ω) := by rw [s.hl ω]
    have hr : σ.2 (E₂.right (s.e ω)) = σ.2 (E₁.right ω) := by rw [s.hr ω]
    rw [hl, hr]
    exact s.hacc ω _ _
  by_cases h : E₁.accept ω (σ.1 (E₁.left ω)) (σ.2 (E₁.right ω))
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    exact (s.hq ω).symm
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mp hc))]

/-- Values are invariant under relabelling. -/
theorem value_eq (s : ESim E₁ E₂) [Nonempty A] [Nonempty B] : E₁.value = E₂.value := by
  classical
  refine le_antisymm ?_ ?_
  · refine EGame.value_le_of_forall_strategy _ fun σ => ?_
    rw [s.winProb_eq σ]
    exact EGame.strategyValue_le_value _ σ
  · refine EGame.value_le_of_forall_strategy _ fun σ => ?_
    rw [← s.winProb_eq σ]
    exact EGame.strategyValue_le_value _ σ

/-- Substrategy values are invariant under relabelling. -/
theorem wvalE_eq (s : ESim E₁ E₂) (Φ : W → A → ℝ) (Ψ : Z → B → ℝ) :
    wvalE E₁ Φ Ψ = wvalE E₂ Φ Ψ := by
  classical
  unfold wvalE
  refine Fintype.sum_equiv s.e _ _ ?_
  intro ω
  rw [s.hq ω, s.hl ω, s.hr ω]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hE : eaccW E₁ ω a b = eaccW E₂ (s.e ω) a b := by
    unfold eaccW
    by_cases h : E₁.accept ω a b
    · rw [ite_eq_left h, ite_eq_left ((s.hacc ω a b).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h ((s.hacc ω a b).mp hc))]
  rw [hE]

/-- Masses are invariant under relabelling. -/
theorem massSubE_eq (s : ESim E₁ E₂) (f : Substrategy W A) (g : Substrategy Z B) :
    massSubE E₁ f g = massSubE E₂ f g := by
  classical
  unfold massSubE
  refine Fintype.sum_equiv s.e _ _ ?_
  intro ω
  rw [s.hq ω, s.hl ω, s.hr ω]

end ESim

end Sim

end

end Games.BVY
