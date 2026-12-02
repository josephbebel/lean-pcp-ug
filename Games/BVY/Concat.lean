import Games.BVY.EdgeSubstrategy

/-!
# Concatenated games and the induced-substrategy identity

This file defines concatenated games (Definition 1.1 of Bavarian–Vidick–Yuen [BVY], *Parallel
repetition via fortification: analytic view and the quantum case*, arXiv:1603.05349, after
Moshkovitz and Bhangale–Saptharishi–Varma–Venkat) and proves the classical half of Proposition 2.6:
the value of a substrategy in the concatenated game equals the value of its induced substrategy
(Definition 2.5) in the inner game.  Only the classical value is treated.

A *concatenated* game `G'` with inner game `G` is played like this: the verifier picks an inner
edge `(x, y) ∼ μ_G`, picks two independent random *indices* `r₁ ∼ ρ₁`, `r₂ ∼ ρ₂`, asks Alice the
outer question `leftQ x r₁` and Bob `rightQ y r₂`, reads inner answers `readA x r₁ a'` and
`readB y r₂ b'` out of the outer answers, and applies `G`'s constraint.  `ConcatData` is exactly
that data; `Games.Fortification.concatGame` is the instance where the outer questions are
neighbourhoods in a bi-regular incidence structure.

## The collapse identity

A weighting `Φ` of Alice's *outer* answers induces a weighting `collapseW Φ` of the *inner*
answers,

`collapseW Φ x a = E_{r₁ ∼ ρ₁} ∑_{a' : readA x r₁ a' = a} Φ (leftQ x r₁) a'`,

and every bilinear quantity attached to the concatenated game is the corresponding bilinear
quantity of the **inner** game evaluated at the collapsed weightings (`concat_wsum`).  This removes
the outer alphabet from the estimates, and is the identity on which Proposition 4.1 and
Theorem 3.4 of the paper rest.

The collapse of a substrategy is a substrategy (`collapseSub`), because the fibres
`{a' : readA x r₁ a' = a}` partition the outer alphabet.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## Elementary regroupings of finite sums -/

section Regroup

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

/-- Swapping two pairs of nested sums. -/
theorem sum_swap4 (G : A → B → A' → B' → ℝ) :
    (∑ a : A, ∑ b : B, ∑ a' : A', ∑ b' : B', G a b a' b') =
      ∑ a' : A', ∑ b' : B', ∑ a : A, ∑ b : B, G a b a' b' := by
  classical
  have h1 : (∑ a : A, ∑ b : B, ∑ a' : A', ∑ b' : B', G a b a' b') =
      ∑ p : A × B, ∑ r : A' × B', G p.1 p.2 r.1 r.2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [Fintype.sum_prod_type]
  have h2 : (∑ a' : A', ∑ b' : B', ∑ a : A, ∑ b : B, G a b a' b') =
      ∑ r : A' × B', ∑ p : A × B, G p.1 p.2 r.1 r.2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by
      rw [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

variable [DecidableEq A] [DecidableEq B]

/-- Splitting a double sum over the fibres of two maps. -/
theorem sum_pair_fiber (hA : A' → A) (hB : B' → B) (F : A → B → A' → B' → ℝ) :
    (∑ a' : A', ∑ b' : B', F (hA a') (hB b') a' b') =
      ∑ a : A, ∑ b : B, ∑ a' : A', ∑ b' : B',
        (if hA a' = a then (1 : ℝ) else 0) * (if hB b' = b then (1 : ℝ) else 0) * F a b a' b' := by
  classical
  rw [sum_swap4]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  have hb : ∀ a : A,
      (∑ b : B, (if hA a' = a then (1 : ℝ) else 0) * (if hB b' = b then (1 : ℝ) else 0) *
          F a b a' b') =
        (if hA a' = a then (1 : ℝ) else 0) * F a (hB b') a' b' := by
    intro a
    have hstep : ∀ b : B,
        ((if hA a' = a then (1 : ℝ) else 0) * (if hB b' = b then (1 : ℝ) else 0) * F a b a' b') =
          (if hB b' = b then ((if hA a' = a then (1 : ℝ) else 0) * F a b a' b') else 0) := by
      intro b
      by_cases h : hB b' = b <;> simp [h]
    rw [Finset.sum_congr rfl fun b _ => hstep b,
      Finset.sum_ite_eq (Finset.univ : Finset B) (hB b')
        (fun b => (if hA a' = a then (1 : ℝ) else 0) * F a b a' b')]
    simp
  rw [Finset.sum_congr rfl fun a _ => hb a]
  have hstep : ∀ a : A,
      ((if hA a' = a then (1 : ℝ) else 0) * F a (hB b') a' b') =
        (if hA a' = a then F a (hB b') a' b' else 0) := by
    intro a
    by_cases h : hA a' = a <;> simp [h]
  rw [Finset.sum_congr rfl fun a _ => hstep a,
    Finset.sum_ite_eq (Finset.univ : Finset A) (hA a') (fun a => F a (hB b') a' b')]
  simp

end Regroup

section Factor

variable {A' B' : Type*} [Fintype A'] [Fintype B']

/-- A double sum of a rank-one expression factors. -/
theorem sum_sum_mul_const (u : A' → ℝ) (v : B' → ℝ) (κ : ℝ) :
    (∑ a' : A', ∑ b' : B', u a' * v b' * κ) = κ * ((∑ a' : A', u a') * (∑ b' : B', v b')) := by
  calc (∑ a' : A', ∑ b' : B', u a' * v b' * κ)
      = ∑ a' : A', u a' * (κ * ∑ b' : B', v b') := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b' _ => by ring
    _ = (∑ a' : A', u a') * (κ * ∑ b' : B', v b') := by rw [Finset.sum_mul]
    _ = κ * ((∑ a' : A', u a') * (∑ b' : B', v b')) := by ring

end Factor

section ProdFactor

variable {R₁ R₂ A B : Type*} [Fintype R₁] [Fintype R₂] [Fintype A] [Fintype B]

/-- Factoring a double average of a bilinear expression: this is where the **independence** of
the two index laws is used. -/
theorem sum_prod_factor (u : R₁ → ℝ) (v : R₂ → ℝ) (V : A → B → ℝ)
    (P : R₁ → A → ℝ) (Q : R₂ → B → ℝ) :
    (∑ r₁ : R₁, ∑ r₂ : R₂, u r₁ * v r₂ * ∑ a : A, ∑ b : B, V a b * P r₁ a * Q r₂ b) =
      ∑ a : A, ∑ b : B, V a b * (∑ r₁ : R₁, u r₁ * P r₁ a) * (∑ r₂ : R₂, v r₂ * Q r₂ b) := by
  classical
  set f : (R₁ × R₂) → (A × B) → ℝ := fun r ab =>
    u r.1 * v r.2 * (V ab.1 ab.2 * P r.1 ab.1 * Q r.2 ab.2) with hf
  have hL : (∑ r₁ : R₁, ∑ r₂ : R₂, u r₁ * v r₂ * ∑ a : A, ∑ b : B, V a b * P r₁ a * Q r₂ b) =
      ∑ r : R₁ × R₂, ∑ ab : A × B, f r ab := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hR : (∑ a : A, ∑ b : B, V a b * (∑ r₁ : R₁, u r₁ * P r₁ a) * (∑ r₂ : R₂, v r₂ * Q r₂ b)) =
      ∑ ab : A × B, ∑ r : R₁ × R₂, f r ab := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    rw [show (V a b * (∑ r₁ : R₁, u r₁ * P r₁ a) * (∑ r₂ : R₂, v r₂ * Q r₂ b)) =
        (∑ r₁ : R₁, u r₁ * P r₁ a) * (∑ r₂ : R₂, v r₂ * Q r₂ b) * V a b by ring]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r₂ _ => by simp only [hf]; ring
  rw [hL, hR, Finset.sum_comm]

end ProdFactor

/-! ## Concatenation data -/

variable {X Y A B R₁ R₂ W Z A' B' : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype R₁] [Fintype R₂] [Fintype W] [Fintype Z] [Fintype A'] [Fintype B']

/-- **The data of a concatenation** with inner question/answer types `X, Y, A, B`.

`leftQ x r₁` is the outer question Alice sees when the inner question is `x` and her index is
`r₁`; `readA x r₁ a'` is the inner answer read out of her outer answer `a'`.  The two index laws
are independent of each other and of the inner edge; this independence is what makes the collapse
identity `concat_wsum` factor. -/
structure ConcatData (X Y A B R₁ R₂ W Z A' B' : Type*)
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype R₁] [Fintype R₂] [Fintype W] [Fintype Z] [Fintype A'] [Fintype B'] where
  /-- The law of Alice's index. -/
  ρ₁ : FDist R₁
  /-- The law of Bob's index. -/
  ρ₂ : FDist R₂
  /-- Alice's outer question. -/
  leftQ : X → R₁ → W
  /-- Bob's outer question. -/
  rightQ : Y → R₂ → Z
  /-- The inner answer read out of Alice's outer answer. -/
  readA : X → R₁ → A' → A
  /-- The inner answer read out of Bob's outer answer. -/
  readB : Y → R₂ → B' → B

namespace ConcatData

variable (c : ConcatData X Y A B R₁ R₂ W Z A' B')

/-- **The concatenated game.**  A hidden-edge game: the hidden edge is the inner edge together
with the two indices, and the constraint is the inner one applied to the read-out answers. -/
def game (G : Game X Y A B) : EGame ((X × Y) × (R₁ × R₂)) W Z A' B' where
  q := G.q.prod (c.ρ₁.prod c.ρ₂)
  left := fun ω => c.leftQ ω.1.1 ω.2.1
  right := fun ω => c.rightQ ω.1.2 ω.2.2
  accept := fun ω a' b' =>
    G.accept ω.1.1 ω.1.2 (c.readA ω.1.1 ω.2.1 a') (c.readB ω.1.2 ω.2.2 b')

@[simp] theorem game_left (G : Game X Y A B) (ω : (X × Y) × (R₁ × R₂)) :
    (c.game G).left ω = c.leftQ ω.1.1 ω.2.1 := rfl

@[simp] theorem game_right (G : Game X Y A B) (ω : (X × Y) × (R₁ × R₂)) :
    (c.game G).right ω = c.rightQ ω.1.2 ω.2.2 := rfl

@[simp] theorem game_q (G : Game X Y A B) : (c.game G).q = G.q.prod (c.ρ₁.prod c.ρ₂) := rfl

/-! ## The collapse -/

variable [DecidableEq A] [DecidableEq B]

/-- **Collapsing an outer weighting to an inner one**, on Alice's side. -/
def collapseW (Φ : W → A' → ℝ) : X → A → ℝ :=
  fun x a => ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) *
    ∑ a' : A', (if c.readA x r₁ a' = a then Φ (c.leftQ x r₁) a' else 0)

/-- Collapsing an outer weighting to an inner one, on Bob's side. -/
def collapseZ (Ψ : Z → B' → ℝ) : Y → B → ℝ :=
  fun y b => ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) *
    ∑ b' : B', (if c.readB y r₂ b' = b then Ψ (c.rightQ y r₂) b' else 0)

omit [DecidableEq B] in
theorem collapseW_nonneg {Φ : W → A' → ℝ} (hΦ : ∀ w a', 0 ≤ Φ w a') (x : X) (a : A) :
    0 ≤ c.collapseW Φ x a := by
  refine Finset.sum_nonneg fun r₁ _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  refine Finset.sum_nonneg fun a' _ => ?_
  split
  · exact hΦ _ _
  · exact le_rfl

omit [DecidableEq A] in
theorem collapseZ_nonneg {Ψ : Z → B' → ℝ} (hΨ : ∀ z b', 0 ≤ Ψ z b') (y : Y) (b : B) :
    0 ≤ c.collapseZ Ψ y b := by
  refine Finset.sum_nonneg fun r₂ _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  refine Finset.sum_nonneg fun b' _ => ?_
  split
  · exact hΨ _ _
  · exact le_rfl

omit [DecidableEq B] in
/-- The total inner weight at `x` is the `ρ₁`-average of the total outer weights: the fibres of
`readA` partition the outer alphabet. -/
theorem sum_collapseW (Φ : W → A' → ℝ) (x : X) :
    (∑ a : A, c.collapseW Φ x a) =
      ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) * ∑ a' : A', Φ (c.leftQ x r₁) a' := by
  classical
  unfold collapseW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_ite_eq (Finset.univ : Finset A) (c.readA x r₁ a')
    (fun _ => Φ (c.leftQ x r₁) a')]
  simp

omit [DecidableEq A] in
theorem sum_collapseZ (Ψ : Z → B' → ℝ) (y : Y) :
    (∑ b : B, c.collapseZ Ψ y b) =
      ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) * ∑ b' : B', Ψ (c.rightQ y r₂) b' := by
  classical
  unfold collapseZ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_ite_eq (Finset.univ : Finset B) (c.readB y r₂ b')
    (fun _ => Ψ (c.rightQ y r₂) b')]
  simp

omit [DecidableEq B] in
/-- The collapse is linear: it commutes with finite sums of weightings. -/
theorem collapseW_sum {ι : Type*} [Fintype ι] (Φ : ι → W → A' → ℝ) (x : X) (a : A) :
    c.collapseW (fun w a' => ∑ i : ι, Φ i w a') x a = ∑ i : ι, c.collapseW (Φ i) x a := by
  classical
  have hstep : ∀ (r₁ : R₁) (a' : A'),
      (if c.readA x r₁ a' = a then (∑ i : ι, Φ i (c.leftQ x r₁) a') else 0) =
        ∑ i : ι, (if c.readA x r₁ a' = a then Φ i (c.leftQ x r₁) a' else 0) := by
    intro r₁ a'
    by_cases h : c.readA x r₁ a' = a <;> simp [h]
  calc c.collapseW (fun w a' => ∑ i : ι, Φ i w a') x a
      = ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) *
          ∑ a' : A', ∑ i : ι, (if c.readA x r₁ a' = a then Φ i (c.leftQ x r₁) a' else 0) := by
        unfold collapseW
        exact Finset.sum_congr rfl fun r₁ _ => by
          congr 1
          exact Finset.sum_congr rfl fun a' _ => hstep r₁ a'
    _ = ∑ r₁ : R₁, ∑ i : ι, (c.ρ₁.p r₁ : ℝ) *
          ∑ a' : A', (if c.readA x r₁ a' = a then Φ i (c.leftQ x r₁) a' else 0) := by
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ i : ι, ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) *
          ∑ a' : A', (if c.readA x r₁ a' = a then Φ i (c.leftQ x r₁) a' else 0) :=
        Finset.sum_comm
    _ = ∑ i : ι, c.collapseW (Φ i) x a := rfl

omit [DecidableEq A] in
theorem collapseZ_sum {ι : Type*} [Fintype ι] (Ψ : ι → Z → B' → ℝ) (y : Y) (b : B) :
    c.collapseZ (fun z b' => ∑ i : ι, Ψ i z b') y b = ∑ i : ι, c.collapseZ (Ψ i) y b := by
  classical
  have hstep : ∀ (r₂ : R₂) (b' : B'),
      (if c.readB y r₂ b' = b then (∑ i : ι, Ψ i (c.rightQ y r₂) b') else 0) =
        ∑ i : ι, (if c.readB y r₂ b' = b then Ψ i (c.rightQ y r₂) b' else 0) := by
    intro r₂ b'
    by_cases h : c.readB y r₂ b' = b <;> simp [h]
  calc c.collapseZ (fun z b' => ∑ i : ι, Ψ i z b') y b
      = ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) *
          ∑ b' : B', ∑ i : ι, (if c.readB y r₂ b' = b then Ψ i (c.rightQ y r₂) b' else 0) := by
        unfold collapseZ
        exact Finset.sum_congr rfl fun r₂ _ => by
          congr 1
          exact Finset.sum_congr rfl fun b' _ => hstep r₂ b'
    _ = ∑ r₂ : R₂, ∑ i : ι, (c.ρ₂.p r₂ : ℝ) *
          ∑ b' : B', (if c.readB y r₂ b' = b then Ψ i (c.rightQ y r₂) b' else 0) := by
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ i : ι, ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) *
          ∑ b' : B', (if c.readB y r₂ b' = b then Ψ i (c.rightQ y r₂) b' else 0) :=
        Finset.sum_comm
    _ = ∑ i : ι, c.collapseZ (Ψ i) y b := rfl

/-- The collapse of a substrategy is a substrategy of the inner game: the induced substrategy of
Definition 2.5 of [BVY]. -/
def collapseSub (f : Substrategy W A') : Substrategy X A where
  w := c.collapseW f.w
  nonneg := fun x a => c.collapseW_nonneg (fun _ _ => f.nonneg _ _) x a
  mass_le_one := by
    intro x
    rw [show (∑ a : A, c.collapseW f.w x a) =
        ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) * ∑ a' : A', f.w (c.leftQ x r₁) a' from c.sum_collapseW f.w x]
    calc (∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) * ∑ a' : A', f.w (c.leftQ x r₁) a')
        ≤ ∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ) * 1 := by
          refine Finset.sum_le_sum fun r₁ _ => ?_
          exact mul_le_mul_of_nonneg_left (f.mass_le_one _) (NNReal.coe_nonneg _)
      _ = 1 := by
          simp only [mul_one]
          rw [show (∑ r₁ : R₁, (c.ρ₁.p r₁ : ℝ)) = ((∑ r₁ : R₁, c.ρ₁.p r₁ : NNReal) : ℝ) from
            (NNReal.coe_sum _ _).symm, c.ρ₁.mass_one]
          norm_num

/-- The collapse of a substrategy, on Bob's side. -/
def collapseSub' (g : Substrategy Z B') : Substrategy Y B where
  w := c.collapseZ g.w
  nonneg := fun y b => c.collapseZ_nonneg (fun _ _ => g.nonneg _ _) y b
  mass_le_one := by
    intro y
    rw [show (∑ b : B, c.collapseZ g.w y b) =
        ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) * ∑ b' : B', g.w (c.rightQ y r₂) b' from c.sum_collapseZ g.w y]
    calc (∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) * ∑ b' : B', g.w (c.rightQ y r₂) b')
        ≤ ∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ) * 1 := by
          refine Finset.sum_le_sum fun r₂ _ => ?_
          exact mul_le_mul_of_nonneg_left (g.mass_le_one _) (NNReal.coe_nonneg _)
      _ = 1 := by
          simp only [mul_one]
          rw [show (∑ r₂ : R₂, (c.ρ₂.p r₂ : ℝ)) = ((∑ r₂ : R₂, c.ρ₂.p r₂ : NNReal) : ℝ) from
            (NNReal.coe_sum _ _).symm, c.ρ₂.mass_one]
          norm_num

omit [DecidableEq B] in
@[simp] theorem collapseSub_w (f : Substrategy W A') : (c.collapseSub f).w = c.collapseW f.w := rfl

omit [DecidableEq A] in
@[simp] theorem collapseSub'_w (g : Substrategy Z B') :
    (c.collapseSub' g).w = c.collapseZ g.w := rfl

/-! ## The collapse identity -/

/-- **The collapse identity.**  Every bilinear quantity of a concatenated game is the
corresponding bilinear quantity of its **inner** game, evaluated at the collapsed weightings.

The weight `V` is arbitrary, so that the identity gives both the value (`V` the acceptance
indicator) and the mass (`V = 1`). -/
theorem concat_wsum (G : Game X Y A B) (V : X → Y → A → B → ℝ)
    (Φ : W → A' → ℝ) (Ψ : Z → B' → ℝ) :
    (∑ ω : (X × Y) × (R₁ × R₂), ((G.q.prod (c.ρ₁.prod c.ρ₂)).p ω : ℝ) *
        ∑ a' : A', ∑ b' : B',
          V ω.1.1 ω.1.2 (c.readA ω.1.1 ω.2.1 a') (c.readB ω.1.2 ω.2.2 b') *
            Φ (c.leftQ ω.1.1 ω.2.1) a' * Ψ (c.rightQ ω.1.2 ω.2.2) b') =
      wsum G.q V (c.collapseW Φ) (c.collapseZ Ψ) := by
  classical
  rw [Fintype.sum_prod_type]
  unfold wsum
  refine Finset.sum_congr rfl fun z _ => ?_
  -- Pull the inner-edge weight out of the index sum.
  have hq : ∀ r : R₁ × R₂, (((G.q.prod (c.ρ₁.prod c.ρ₂)).p (z, r) : NNReal) : ℝ) =
      (G.q.p z : ℝ) * ((c.ρ₁.p r.1 : ℝ) * (c.ρ₂.p r.2 : ℝ)) := by
    intro r
    rw [FDist.prod_apply, FDist.prod_apply]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun r _ => by rw [hq r, mul_assoc]]
  rw [← Finset.mul_sum]
  congr 1
  -- The pure regrouping, for the fixed inner edge `z`.
  set P : R₁ → A → ℝ := fun r₁ a =>
    ∑ a' : A', (if c.readA z.1 r₁ a' = a then Φ (c.leftQ z.1 r₁) a' else 0) with hP
  set Q : R₂ → B → ℝ := fun r₂ b =>
    ∑ b' : B', (if c.readB z.2 r₂ b' = b then Ψ (c.rightQ z.2 r₂) b' else 0) with hQ
  have hinner : ∀ (r₁ : R₁) (r₂ : R₂),
      (∑ a' : A', ∑ b' : B',
          V z.1 z.2 (c.readA z.1 r₁ a') (c.readB z.2 r₂ b') *
            Φ (c.leftQ z.1 r₁) a' * Ψ (c.rightQ z.2 r₂) b') =
        ∑ a : A, ∑ b : B, V z.1 z.2 a b * P r₁ a * Q r₂ b := by
    intro r₁ r₂
    rw [sum_pair_fiber (c.readA z.1 r₁) (c.readB z.2 r₂)
      (fun a b a' b' => V z.1 z.2 a b * Φ (c.leftQ z.1 r₁) a' * Ψ (c.rightQ z.2 r₂) b')]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hrw : ∀ (a' : A') (b' : B'),
        ((if c.readA z.1 r₁ a' = a then (1 : ℝ) else 0) *
            (if c.readB z.2 r₂ b' = b then (1 : ℝ) else 0) *
            (V z.1 z.2 a b * Φ (c.leftQ z.1 r₁) a' * Ψ (c.rightQ z.2 r₂) b')) =
          (if c.readA z.1 r₁ a' = a then Φ (c.leftQ z.1 r₁) a' else 0) *
            (if c.readB z.2 r₂ b' = b then Ψ (c.rightQ z.2 r₂) b' else 0) * V z.1 z.2 a b := by
      intro a' b'
      by_cases ha : c.readA z.1 r₁ a' = a <;> by_cases hb : c.readB z.2 r₂ b' = b <;>
        simp [ha, hb]; ring
    rw [Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => hrw a' b']
    rw [sum_sum_mul_const
      (fun a' => if c.readA z.1 r₁ a' = a then Φ (c.leftQ z.1 r₁) a' else 0)
      (fun b' => if c.readB z.2 r₂ b' = b then Ψ (c.rightQ z.2 r₂) b' else 0)
      (V z.1 z.2 a b)]
    rw [hP, hQ]
    ring
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by rw [hinner r₁ r₂]]
  rw [sum_prod_factor (fun r₁ => (c.ρ₁.p r₁ : ℝ)) (fun r₂ => (c.ρ₂.p r₂ : ℝ))
    (fun a b => V z.1 z.2 a b) P Q]
  rfl

/-! ## The two instances of the collapse identity -/

/-- **Value form**: the substrategy value of a concatenated game is the substrategy value of its
inner game at the collapsed weightings. -/
theorem wvalE_game (G : Game X Y A B) (Φ : W → A' → ℝ) (Ψ : Z → B' → ℝ) :
    wvalE (c.game G) Φ Ψ = wsum G.q (accW G) (c.collapseW Φ) (c.collapseZ Ψ) := by
  classical
  rw [← c.concat_wsum G (accW G) Φ Ψ]
  unfold wvalE
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hterm : ∀ (a' : A') (b' : B'),
      eaccW (c.game G) ω a' b' * Φ ((c.game G).left ω) a' * Ψ ((c.game G).right ω) b' =
        accW G ω.1.1 ω.1.2 (c.readA ω.1.1 ω.2.1 a') (c.readB ω.1.2 ω.2.2 b') *
          Φ (c.leftQ ω.1.1 ω.2.1) a' * Ψ (c.rightQ ω.1.2 ω.2.2) b' := by
    intro a' b'
    have hcg : (c.game G).accept ω a' b' ↔
        G.accept ω.1.1 ω.1.2 (c.readA ω.1.1 ω.2.1 a') (c.readB ω.1.2 ω.2.2 b') := Iff.rfl
    have h : eaccW (c.game G) ω a' b' =
        accW G ω.1.1 ω.1.2 (c.readA ω.1.1 ω.2.1 a') (c.readB ω.1.2 ω.2.2 b') := by
      unfold eaccW accW
      by_cases hh : G.accept ω.1.1 ω.1.2 (c.readA ω.1.1 ω.2.1 a') (c.readB ω.1.2 ω.2.2 b')
      · rw [ite_eq_left (hcg.mpr hh), ite_eq_left hh]
      · rw [ite_eq_right (fun hc => hh (hcg.mp hc)), ite_eq_right hh]
    rw [h]
    simp only [game_left, game_right]
  rw [Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => hterm a' b']
  simp only [game_q]

/-- **Mass form**: the mass of a substrategy pair against a concatenated game is the mass of the
collapsed pair against the inner game. -/
theorem massSubE_game (G : Game X Y A B) (f : Substrategy W A') (g : Substrategy Z B') :
    massSubE (c.game G) f g = massSub G (c.collapseSub f) (c.collapseSub' g) := by
  classical
  rw [massSub_eq_wsum, collapseSub_w, collapseSub'_w,
    ← c.concat_wsum G (fun _ _ _ _ => (1 : ℝ)) f.w g.w]
  unfold massSubE
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  rw [Substrategy.mass, Substrategy.mass, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by
    rw [one_mul]
    simp only [game_left, game_right]

/-- **Proposition 2.6 of [BVY]**, classical value identity: the value of a substrategy pair in a
concatenated game is the value of the induced (collapsed) pair in the inner game. -/
theorem valSubE_game (G : Game X Y A B) (f : Substrategy W A') (g : Substrategy Z B') :
    valSubE (c.game G) f g = valSub G (c.collapseSub f) (c.collapseSub' g) := by
  rw [valSub_eq_wsum, collapseSub_w, collapseSub'_w]
  exact c.wvalE_game G f.w g.w

end ConcatData

end

end Games.BVY
