import Games.DinurSteurer.Collision
import Games.General.Edge

/-!
# The Dinur–Steurer collision value for partial edge games

This file proves Claim 2.3 of Dinur–Steurer, *Analytical approach to parallel repetition*
(arXiv:1305.1979), in squared form, `val(G)² ≤ collisionValueSq G ≤ val(G)`
(`value_collision_comparison`), for an `EdgeGame` whose constraints are partial projections: on each
hidden edge, a Bob answer is accepted together with at most one Alice answer.

The hidden edge stays inside the conditional average; only its endpoints are visible to the
strategies.  Left questions of probability zero use the fallback law of `condFst` and have weight
zero in the collision square.
-/

namespace Games.DinurSteurer.Edge
open Probability

open scoped BigOperators

noncomputable section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The probability, conditional on Alice's question `x`, that the hidden edge accepts the Alice
answer `a` together with Bob's answer under the deterministic assignment `b`. -/
def collisionMass (G : EdgeGame X Y A B E) (b : Y → B) (x : X) (a : A) : ℝ := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  exact ((G.q.map fun e => (G.left e, e)).condFst x).prob
    (fun e => G.accept e a (b (G.right e)))

/-- The collision square of one deterministic Bob strategy. -/
def collisionSquareFor (G : EdgeGame X Y A B E) (b : Y → B) : ℝ :=
  ∑ x, ((G.q.map G.left).p x : ℝ) * ∑ a, collisionMass G b x a ^ 2

/-- The largest collision square over deterministic Bob strategies. -/
def collisionValueSq (G : EdgeGame X Y A B E) [Nonempty B] : ℝ := by
  classical
  exact ((Finset.univ : Finset (Y → B)).image (collisionSquareFor G)).max'
    (by simp)

/-- **Claim 2.1 of Dinur–Steurer** for a deterministic strategy, disintegrated over Alice's
question: the win probability is the average over `x` of `collisionMass G b x (a x)`. -/
theorem winProb_eq_leftMarginal_collisionMass (G : EdgeGame X Y A B E)
    (a : X → A) (b : Y → B) :
    G.winProb (a, b) =
      ∑ x, ((G.q.map G.left).p x : ℝ) * collisionMass G b x (a x) := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  let μ := G.q.map fun e => (G.left e, e)
  have hMarg : μ.map Prod.fst = G.q.map G.left := by
    simp [μ, FDist.map_map]
  let wins : X × E → Prop := fun z => G.accept z.2 (a z.1) (b (G.right z.2))
  calc
    G.winProb (a, b) = μ.prob wins := by
      rw [FDist.prob_map_preimage]
      rfl
    _ = ((μ.map Prod.fst).bind
        (fun x => (μ.condFst x).map fun e => (x, e))).prob wins := by
      rw [FDist.bind_fst_condFst]
    _ = ∑ x, ((G.q.map G.left).p x : ℝ) * collisionMass G b x (a x) := by
      rw [FDist.prob_bind, hMarg]
      apply Finset.sum_congr rfl
      intro x _
      rw [FDist.prob_map_preimage]
      rfl

/-- The conditional projected-label mass is a subprobability, including rejection. -/
theorem collisionMass_sum_le_one (G : EdgeGame X Y A B E)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a')
    (b : Y → B) (x : X) : ∑ a, collisionMass G b x a ≤ 1 := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  let μ := (G.q.map fun e => (G.left e, e)).condFst x
  have hmass : ∑ a, μ.probNNReal (fun e => G.accept e a (b (G.right e))) ≤ 1 := by
    unfold FDist.probNNReal
    rw [Finset.sum_comm]
    calc
      (∑ e, ∑ a, if G.accept e a (b (G.right e)) then μ.p e else 0) ≤ ∑ e, μ.p e := by
        apply Finset.sum_le_sum
        intro e _
        by_cases hex : ∃ a, G.accept e a (b (G.right e))
        · obtain ⟨a, ha⟩ := hex
          have heq : ∀ a', G.accept e a' (b (G.right e)) ↔ a' = a := by
            intro a'
            constructor
            · intro ha'
              exact hproj e _ a' a ha' ha
            · rintro rfl
              exact ha
          simp [heq]
        · have hnone : ∀ a, ¬ G.accept e a (b (G.right e)) := by
            intro a ha
            exact hex ⟨a, ha⟩
          simp [hnone]
      _ = 1 := μ.mass_one
  change ∑ a, (μ.probNNReal (fun e => G.accept e a (b (G.right e))) : ℝ) ≤ 1
  exact_mod_cast hmass

/-- **Claim 2.3 of Dinur–Steurer**, squared, for partial projection constraints on hidden edges:
if every Bob answer is accepted with at most one Alice answer on each edge, then
`val(G)² ≤ collisionValueSq G ≤ val(G)`. -/
theorem value_collision_comparison (G : EdgeGame X Y A B E)
    [Nonempty A] [Nonempty B]
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a') :
    G.value ^ 2 ≤ collisionValueSq G ∧ collisionValueSq G ≤ G.value := by
  classical
  constructor
  · let : Nonempty X := FDist.nonempty_of_fdist (G.q.map G.left)
    obtain ⟨σ, _, hbest⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Strategy X Y A B)) G.winProb Finset.univ_nonempty
    have hvalue : G.value = G.winProb σ := le_antisymm
      (G.value_le_of_forall_strategy (fun σ' => hbest σ' (Finset.mem_univ _)))
      (G.strategyValue_le_value σ)
    calc
      G.value ^ 2 = G.winProb σ ^ 2 := by rw [hvalue]
      _ = (∑ x, ((G.q.map G.left).p x : ℝ) *
          collisionMass G σ.2 x (σ.1 x)) ^ 2 := by
        rw [winProb_eq_leftMarginal_collisionMass G σ.1 σ.2]
      _ ≤ ∑ x, ((G.q.map G.left).p x : ℝ) *
          collisionMass G σ.2 x (σ.1 x) ^ 2 :=
        DinurSteurer.weighted_average_sq_le_weighted_square _ _
      _ ≤ collisionSquareFor G σ.2 := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
        exact Finset.single_le_sum (fun a _ => sq_nonneg (collisionMass G σ.2 x a))
          (Finset.mem_univ (σ.1 x))
      _ ≤ collisionValueSq G := by
        exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨σ.2, Finset.mem_univ _, rfl⟩)
  · have hmass := collisionMass_sum_le_one G hproj
    unfold collisionValueSq
    apply Finset.max'_le
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    have hbest : ∀ x, ∃ a, ∀ a', collisionMass G b x a' ≤ collisionMass G b x a := by
      intro x
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image
        (Finset.univ : Finset A) (collisionMass G b x) Finset.univ_nonempty
      exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩
    choose a ha using hbest
    calc
      collisionSquareFor G b ≤
          ∑ x, ((G.q.map G.left).p x : ℝ) * collisionMass G b x (a x) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
        have hnonneg : ∀ a', 0 ≤ collisionMass G b x a' := by
          intro a'
          exact FDist.prob_nonneg _ _
        calc
          ∑ a', collisionMass G b x a' ^ 2 ≤
              ∑ a', collisionMass G b x (a x) * collisionMass G b x a' := by
            apply Finset.sum_le_sum
            intro a' _
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (ha x a') (hnonneg a')
          _ = collisionMass G b x (a x) * ∑ a', collisionMass G b x a' := by
            rw [Finset.mul_sum]
          _ ≤ collisionMass G b x (a x) * 1 :=
            mul_le_mul_of_nonneg_left (hmass b x) (hnonneg (a x))
          _ = collisionMass G b x (a x) := mul_one _
      _ = G.winProb (a, b) := (winProb_eq_leftMarginal_collisionMass G a b).symm
      _ ≤ G.value := G.strategyValue_le_value (a, b)

/-- The conditional accepted-label mass of a randomized Bob assignment `κ`, which answers
independently at each question. -/
def randomizedCollisionMass (G : EdgeGame X Y A B E) (κ : Y → FDist B)
    (x : X) (a : A) : ℝ := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  exact ∑ e, (((G.q.map fun e => (G.left e, e)).condFst x).p e : ℝ) *
    ∑ b, ((κ (G.right e)).p b : ℝ) * (if G.accept e a b then 1 else 0)

/-- Collision square of a coordinatewise randomized Bob assignment. -/
def randomizedCollisionSquareFor (G : EdgeGame X Y A B E) (κ : Y → FDist B) : ℝ :=
  ∑ x, ((G.q.map G.left).p x : ℝ) * ∑ a, randomizedCollisionMass G κ x a ^ 2

/-- A randomized conditional mass is the product-law average of deterministic masses. -/
theorem pi_expected_collisionMass (G : EdgeGame X Y A B E)
    [DecidableEq Y] [Nonempty B] (κ : Y → FDist B) (x : X) (a : A) :
    ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionMass G f x a =
      randomizedCollisionMass G κ x a := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  let : Nonempty Y := FDist.nonempty_of_fdist (G.q.map G.right)
  let μ := (G.q.map fun e => (G.left e, e)).condFst x
  have hdet (f : Y → B) : collisionMass G f x a =
      ∑ e, (μ.p e : ℝ) * (if G.accept e a (f (G.right e)) then 1 else 0) := by
    unfold collisionMass FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : G.accept e a (f (G.right e)) <;> simp [h, μ]
  calc
    ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionMass G f x a =
        ∑ e, (μ.p e : ℝ) * ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
          (if G.accept e a (f (G.right e)) then 1 else 0) := by
      simp_rw [hdet, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = randomizedCollisionMass G κ x a := by
      unfold randomizedCollisionMass
      apply Finset.sum_congr rfl
      intro e _
      rw [DinurSteurer.pi_expected_indicator κ (G.right e)]

/-- Randomized assignments do not exceed the deterministic collision maximum. -/
theorem randomizedCollisionSquareFor_le_collisionValueSq (G : EdgeGame X Y A B E)
    [Nonempty B] (κ : Y → FDist B) :
    randomizedCollisionSquareFor G κ ≤ collisionValueSq G := by
  classical
  have hjensen : ∀ x a, randomizedCollisionMass G κ x a ^ 2 ≤
      ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionMass G f x a ^ 2 := by
    intro x a
    rw [← pi_expected_collisionMass G κ x a]
    exact DinurSteurer.weighted_average_sq_le_weighted_square _ _
  calc
    randomizedCollisionSquareFor G κ ≤
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ a, ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionMass G f x a ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
      exact Finset.sum_le_sum (fun a _ => hjensen x a)
    _ = ∑ x, ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) *
        (((G.q.map G.left).p x : ℝ) * ∑ a, collisionMass G f x a ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionSquareFor G f := by
      rw [Finset.sum_comm]
      simp only [collisionSquareFor, Finset.mul_sum]
    _ ≤ ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) * collisionValueSq G := by
      apply Finset.sum_le_sum
      intro f _
      apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)
    _ = collisionValueSq G := by
      rw [← Finset.sum_mul]
      have hmass : ∑ f : Y → B, ((FDist.pi κ).p f : ℝ) = 1 := by
        exact_mod_cast (FDist.pi κ).mass_one
      rw [hmass, one_mul]

end

end Games.DinurSteurer.Edge
