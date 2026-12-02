import Games.DinurSteurer.Edge.Tensor
import Games.DinurSteurer.CorrelatedSampling
import Games.DinurSteurer.Relaxation

/-!
# The Dinur–Steurer relaxation and correlated sampling for hidden-edge games

The projection-game relaxation in `Games.DinurSteurer.Relaxation` conditions on a visible
question pair and uses a total projection map.  Section 2.1 of Dinur–Steurer, *Analytical
approach to parallel repetition* (arXiv:1305.1979), allows weighted parallel edges, and an
`EdgeGame` accepts by an arbitrary predicate on a hidden edge and the two answers.  This file
proves the corresponding results for hidden-edge games without exposing the hidden edge to either
prover: the conditional average is over the edge, and the per-edge projection property gives only
a subprobability bound.

It contains the vector norm inequality, Corollary 4.6 for the edge collision aggregate, the vector
assignment of the first game induced by the second game of a tensor product, and the
correlated-sampling bound in the paper's `φ` form
(`edge_vectorCollisionSquareFor_le_phi_collisionValueSq`).
-/

namespace Games.DinurSteurer

open scoped BigOperators

noncomputable section

namespace Edge
open Probability

open Games.DinurSteurer.Relaxation
open FDist.CorrProtocolApprox

variable {X Y A B E Ω : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]

/-- The law of the hidden edge conditioned on the left question `x` (an arbitrary fixed law
when `x` has probability zero). -/

noncomputable def edgeConditional
    (G : EdgeGame X Y A B E) (x : X) : FDist E := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  exact (G.q.map fun e => (G.left e, e)).condFst x

/-- Averaging `K (right e)` over the left question and then the conditional edge gives the
average of `K` over the right-question marginal. -/

theorem edge_condFst_weighted_eq_rightMarginal
    (G : EdgeGame X Y A B E) (K : Y → ℝ) :
    ∑ x, ((G.q.map G.left).p x : ℝ) *
      ∑ e, ((edgeConditional G x).p e : ℝ) * K (G.right e) =
      ∑ y, ((G.q.map G.right).p y : ℝ) * K y := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  let μ : FDist (X × E) := G.q.map (fun e => (G.left e, e))
  have hleft : μ.map Prod.fst = G.q.map G.left := by
    simp [μ, FDist.map_map]
  have hright : μ.map Prod.snd = G.q := by
    change (G.q.map (fun e => (G.left e, e))).map Prod.snd = G.q
    rw [FDist.map_map]
    exact FDist.map_id G.q
  have hweighted (x : X) (e : E) :
      ((G.q.map G.left).p x : ℝ) * ((μ.condFst x).p e : ℝ) =
        (μ.p (x, e) : ℝ) := by
    rw [← hleft]
    exact Games.DinurSteurer.Tensor.condFst_weighted_apply μ x e
  have hmap (y : Y) :
      ((G.q.map G.right).p y : ℝ) =
        ∑ e, (G.q.p e : ℝ) * (if G.right e = y then 1 else 0) := by
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : G.right e = y <;> simp [h]
  have hcond (x : X) (e : E) :
      ((edgeConditional G x).p e : ℝ) = ((μ.condFst x).p e : ℝ) := by
    rfl
  calc
    ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e, ((edgeConditional G x).p e : ℝ) * K (G.right e) =
      ∑ x, ∑ e,
        (((G.q.map G.left).p x : ℝ) * ((μ.condFst x).p e : ℝ)) *
          K (G.right e) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            rw [hcond]
            ring
    _ = ∑ x, ∑ e, (μ.p (x, e) : ℝ) * K (G.right e) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro e _
          rw [hweighted]
    _ = ∑ e, ∑ x, (μ.p (x, e) : ℝ) * K (G.right e) := by
          rw [Finset.sum_comm]
    _ = ∑ e, ((μ.map Prod.snd).p e : ℝ) * K (G.right e) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [FDist.map_snd_apply]
          rw [NNReal.coe_sum]
          rw [Finset.sum_mul]
    _ = ∑ e, (G.q.p e : ℝ) * K (G.right e) := by
          rw [hright]
    _ = ∑ e, ∑ y,
        (G.q.p e : ℝ) * (if G.right e = y then 1 else 0) * K y := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.sum_eq_single (G.right e)]
          · simp
          · intro y _ hne
            simp [Ne.symm hne]
          · intro hmem
            simp at hmem
    _ = ∑ y, ∑ e,
        (G.q.p e : ℝ) * (if G.right e = y then 1 else 0) * K y := by
          rw [Finset.sum_comm]
    _ = ∑ y, ((G.q.map G.right).p y : ℝ) * K y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hmap y]
          rw [Finset.sum_mul]

/-- The edge-conditioned collision mass of a vector assignment at left question `x`, left answer
`a` and slice `ω`: the conditional average over edges `e` of the mass `F` puts at `right e` on
labels `b` that `e` accepts together with `a`. -/

def edgeVectorCollisionMass
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω)
    (x : X) (a : A) (ω : Ω) : ℝ := by
  classical
  exact ∑ e, ((edgeConditional G x).p e : ℝ) *
    ∑ b, F.f (G.right e) b ω *
      (if G.accept e a b then 1 else 0)

/-- The edge collision square of a vector assignment: the left-question average of
`∑ a, ∑ ω, ρ(ω) · (edge collision mass)²`. -/
def edgeVectorCollisionSquareFor
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω) : ℝ := by
  classical
  exact ∑ x, ((G.q.map G.left).p x : ℝ) *
    ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
      (edgeVectorCollisionMass G F x a ω) ^ 2

/-- The squared norm of a vector assignment for a hidden-edge game:
`∑ y, q(y) · ∑ ω, ρ(ω) · (∑ b, F(y, b, ω))²`, with `q` the right-question marginal. -/
def edgeVectorNormSq
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω) : ℝ := by
  classical
  exact ∑ y, ((G.q.map G.right).p y : ℝ) *
    ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2

/-- The indicator that, on slice `ω`, the labels selected by `σ` at the right endpoints of edges
`e₁` and `e₂` are accepted together with a common left answer.  It appears in the edge form of
the Corollary 4.6 aggregate. -/

noncomputable def edgeCommonAcceptedIndicator
    (G : EdgeGame X Y A B E) (σ : Ω → Y → B)
    (e₁ e₂ : E) (ω : Ω) : ℝ := by
  classical
  exact if ∃ a, G.accept e₁ a (σ ω (G.right e₁)) ∧
      G.accept e₂ a (σ ω (G.right e₂)) then 1 else 0

/-- The `min` aggregate of Corollary 4.6 for a hidden-edge game, with the two edges `e₁, e₂`
drawn independently given the left question: the common-acceptance indicator times the `min` of
the two selected-label square masses. -/

def edgeVectorMinCollisionAggregate
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B) : ℝ := by
  classical
  exact ∑ x, ((G.q.map G.left).p x : ℝ) *
    ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
      ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeCommonAcceptedIndicator G σ e₁ e₂ ω *
            min ((F.f (G.right e₁) (σ ω (G.right e₁)) ω) ^ 2)
              ((F.f (G.right e₂) (σ ω (G.right e₂)) ω) ^ 2))

/-- The local operator inequality of Dinur–Steurer for a hidden-edge game with the projection
property: the edge collision square is at most the squared norm.  Rejected answer pairs only
decrease the left-hand side. -/

theorem edgeVectorCollisionSquareFor_le_edgeVectorNormSq
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a') :
    edgeVectorCollisionSquareFor G F ≤ edgeVectorNormSq G F := by
  classical
  let : Nonempty E := FDist.nonempty_of_fdist G.q
  let g : E → A → Ω → ℝ := fun e a ω =>
    ∑ b, F.f (G.right e) b ω * (if G.accept e a b then 1 else 0)
  have hsum_labels : ∀ (e : E) (ω : Ω),
      ∑ a, g e a ω ≤ ∑ b, F.f (G.right e) b ω := by
    intro e ω
    dsimp [g]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro b _
    rw [← Finset.mul_sum]
    have hcount : ∑ a : A, (if G.accept e a b then (1 : ℝ) else 0) ≤ 1 := by
      by_cases hex : ∃ a : A, G.accept e a b
      · obtain ⟨a, ha⟩ := hex
        have heq : ∀ a' : A, G.accept e a' b ↔ a' = a := by
          intro a'
          constructor
          · intro ha'
            exact hproj e b a' a ha' ha
          · rintro rfl
            exact ha
        simp [heq]
      · have hnone : ∀ a : A, ¬ G.accept e a b := by
          intro a ha
          exact hex ⟨a, ha⟩
        simp [hnone]
    simpa using mul_le_mul_of_nonneg_left hcount (F.nonneg (G.right e) b ω)
  have hlabel : ∀ (e : E) (ω : Ω),
      ∑ a, (g e a ω) ^ 2 ≤ (∑ b, F.f (G.right e) b ω) ^ 2 := by
    intro e ω
    have hnonneg : ∀ a : A, 0 ≤ g e a ω := by
      intro a
      dsimp [g]
      exact Finset.sum_nonneg (fun b _ =>
        mul_nonneg (F.nonneg (G.right e) b ω) (by split_ifs <;> norm_num))
    have hsum_nonneg : 0 ≤ ∑ a, g e a ω :=
      Finset.sum_nonneg (fun a _ => hnonneg a)
    have hFsum_nonneg : 0 ≤ ∑ b, F.f (G.right e) b ω :=
      Finset.sum_nonneg (fun b _ => F.nonneg (G.right e) b ω)
    calc
      ∑ a, (g e a ω) ^ 2 ≤ (∑ a, g e a ω) ^ 2 := by
        simpa [pow_two] using
          (Finset.sum_sq_le_sq_sum_of_nonneg
            (s := (Finset.univ : Finset A)) (f := fun a => g e a ω)
            (fun a _ => hnonneg a))
      _ ≤ (∑ b, F.f (G.right e) b ω) ^ 2 :=
        (sq_le_sq₀ hsum_nonneg hFsum_nonneg).2 (hsum_labels e ω)
  have hpoint : ∀ (x : X) (ω : Ω),
      ∑ a, (edgeVectorCollisionMass G F x a ω) ^ 2 ≤
        ∑ e, ((edgeConditional G x).p e : ℝ) *
          (∑ b, F.f (G.right e) b ω) ^ 2 := by
    intro x ω
    change ∑ a, (∑ e, ((edgeConditional G x).p e : ℝ) * g e a ω) ^ 2 ≤ _
    calc
      ∑ a, (∑ e, ((edgeConditional G x).p e : ℝ) * g e a ω) ^ 2 ≤
          ∑ a, ∑ e, ((edgeConditional G x).p e : ℝ) *
            (g e a ω) ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        exact DinurSteurer.weighted_average_sq_le_weighted_square
          (edgeConditional G x) (fun e => g e a ω)
      _ = ∑ e, ((edgeConditional G x).p e : ℝ) *
          ∑ a, (g e a ω) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.mul_sum]
      _ ≤ ∑ e, ((edgeConditional G x).p e : ℝ) *
          (∑ b, F.f (G.right e) b ω) ^ 2 := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left (hlabel e ω) (NNReal.coe_nonneg _)
  have hpoint' : ∀ (x : X),
      ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2 ≤
        ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ e, ((edgeConditional G x).p e : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2) := by
    intro x
    calc
      ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2 =
          ∑ ω, (F.ρ.p ω : ℝ) *
            ∑ a, (edgeVectorCollisionMass G F x a ω) ^ 2 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro ω _
              rw [Finset.mul_sum]
      _ ≤ ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ e, ((edgeConditional G x).p e : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2) := by
              apply Finset.sum_le_sum
              intro ω _
              exact mul_le_mul_of_nonneg_left (hpoint x ω) (NNReal.coe_nonneg _)
  have hswap : ∀ (x : X),
      ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ e, ((edgeConditional G x).p e : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2) =
        ∑ e, ((edgeConditional G x).p e : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2 := by
    intro x
    calc
      ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ e, ((edgeConditional G x).p e : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2) =
        ∑ ω, ∑ e, (F.ρ.p ω : ℝ) *
          (((edgeConditional G x).p e : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2) := by
              apply Finset.sum_congr rfl
              intro ω _
              rw [Finset.mul_sum]
      _ = ∑ e, ∑ ω, (F.ρ.p ω : ℝ) *
          (((edgeConditional G x).p e : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2) := by
              rw [Finset.sum_comm]
      _ = ∑ e, ((edgeConditional G x).p e : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2 := by
              apply Finset.sum_congr rfl
              intro e _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro ω _
              ring
  unfold edgeVectorCollisionSquareFor edgeVectorNormSq
  calc
    ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2 ≤
      ∑ x, ((G.q.map G.left).p x : ℝ) *
        (∑ ω, (F.ρ.p ω : ℝ) *
          (∑ e, ((edgeConditional G x).p e : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2)) := by
          apply Finset.sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left (hpoint' x) (NNReal.coe_nonneg _)
    _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
        (∑ e, ((edgeConditional G x).p e : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) *
            (∑ b, F.f (G.right e) b ω) ^ 2) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hswap x]
      _ = ∑ y, ((G.q.map G.right).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
          exact edge_condFst_weighted_eq_rightMarginal G
            (fun y => ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2)

/-- Corollary 4.6 for the hidden-edge collision aggregate: if the edge collision square is `ρ`
times the squared norm and `F` is supported on the labels `σ`, the `min` aggregate is at least
`(1 - √(1 - ρ²))` times the squared norm. -/
theorem edgeVectorMinCollisionAggregate_ge
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a')
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : edgeVectorCollisionSquareFor G F =
      ρ * edgeVectorNormSq G F) :
    edgeVectorMinCollisionAggregate G F σ ≥
      (1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F := by
  classical
  let q : X → E → ℝ := fun x e => (edgeConditional G x).p e
  let g : E → A → Ω → ℝ := fun e a ω =>
    F.f (G.right e) (σ ω (G.right e)) ω *
      (if G.accept e a (σ ω (G.right e)) then 1 else 0)
  let w : X × E × E × Ω → ℝ := fun i =>
    ((G.q.map G.left).p i.1 : ℝ) *
      ((edgeConditional G i.1).p i.2.1 : ℝ) *
        ((edgeConditional G i.1).p i.2.2.1 : ℝ) *
          (F.ρ.p i.2.2.2 : ℝ)
  let A' : X × E × E × Ω → ℝ := fun i =>
    (F.f (G.right i.2.1) (σ i.2.2.2 (G.right i.2.1)) i.2.2.2) ^ 2
  let B' : X × E × E × Ω → ℝ := fun i =>
    (F.f (G.right i.2.2.1) (σ i.2.2.2 (G.right i.2.2.1)) i.2.2.2) ^ 2
  let z : X × E × E × Ω → ℝ := fun i =>
    edgeCommonAcceptedIndicator G σ i.2.1 i.2.2.1 i.2.2.2
  have hq_nonneg : ∀ x e, 0 ≤ q x e := by
    intro x e
    exact NNReal.coe_nonneg _
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w]
    positivity
  have hA : ∀ i, 0 ≤ A' i := by
    intro i
    dsimp [A']
    exact sq_nonneg _
  have hB : ∀ i, 0 ≤ B' i := by
    intro i
    dsimp [B']
    exact sq_nonneg _
  have hz01 : ∀ i, z i = 0 ∨ z i = 1 := by
    intro i
    unfold z edgeCommonAcceptedIndicator
    split <;> norm_num
  have hsupport_sum : ∀ (ω : Ω) (y : Y),
      ∑ b, F.f y b ω = F.f y (σ ω y) ω := by
    intro ω y
    apply Finset.sum_eq_single (σ ω y)
    · intro b _hb hne
      have hz : F.f y b ω = 0 := by
        by_contra hnonzero
        exact hne (hsupp ω y b hnonzero)
      exact hz
    · simp
  have hmass : ∀ (x : X) (a : A) (ω : Ω),
      edgeVectorCollisionMass G F x a ω =
        ∑ e, q x e * g e a ω := by
    intro x a ω
    unfold edgeVectorCollisionMass q g
    apply Finset.sum_congr rfl
    intro e _he
    congr 1
    apply Finset.sum_eq_single (σ ω (G.right e))
    · intro b _hb hne
      have hz : F.f (G.right e) b ω = 0 := by
        by_contra hnonzero
        exact hne (hsupp ω (G.right e) b hnonzero)
      simp [hz]
    · simp
  have hcommon : ∀ (e₁ e₂ : E) (ω : Ω),
      (∑ a, (if G.accept e₁ a (σ ω (G.right e₁)) ∧
          G.accept e₂ a (σ ω (G.right e₂)) then (1 : ℝ) else 0)) =
        edgeCommonAcceptedIndicator G σ e₁ e₂ ω := by
    intro e₁ e₂ ω
    by_cases hex : ∃ a, G.accept e₁ a (σ ω (G.right e₁)) ∧
        G.accept e₂ a (σ ω (G.right e₂))
    · obtain ⟨a, ha₁, ha₂⟩ := hex
      have heq : ∀ a' : A,
          (G.accept e₁ a' (σ ω (G.right e₁)) ∧
            G.accept e₂ a' (σ ω (G.right e₂))) ↔ a' = a := by
        intro a'
        constructor
        · intro ha'
          exact hproj e₁ (σ ω (G.right e₁)) a' a ha'.1 ha₁
        · rintro rfl
          exact ⟨ha₁, ha₂⟩
      simp [edgeCommonAcceptedIndicator, heq]
    · have hnone : ∀ a : A,
          ¬ (G.accept e₁ a (σ ω (G.right e₁)) ∧
            G.accept e₂ a (σ ω (G.right e₂))) := by
        intro a ha
        exact hex ⟨a, ha⟩
      simp [edgeCommonAcceptedIndicator, hnone]
  have hpair : ∀ (e₁ e₂ : E) (ω : Ω),
      (∑ a, g e₁ a ω * g e₂ a ω) =
        F.f (G.right e₁) (σ ω (G.right e₁)) ω *
          F.f (G.right e₂) (σ ω (G.right e₂)) ω *
            edgeCommonAcceptedIndicator G σ e₁ e₂ ω := by
    intro e₁ e₂ ω
    calc
      (∑ a, g e₁ a ω * g e₂ a ω) =
          ∑ a,
            (F.f (G.right e₁) (σ ω (G.right e₁)) ω *
              F.f (G.right e₂) (σ ω (G.right e₂)) ω) *
              ((if G.accept e₁ a (σ ω (G.right e₁)) then (1 : ℝ) else 0) *
                (if G.accept e₂ a (σ ω (G.right e₂)) then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro a _ha
            dsimp [g]
            by_cases h₁ : G.accept e₁ a (σ ω (G.right e₁)) <;>
              by_cases h₂ : G.accept e₂ a (σ ω (G.right e₂)) <;>
              simp [h₁, h₂]
      _ = F.f (G.right e₁) (σ ω (G.right e₁)) ω *
            F.f (G.right e₂) (σ ω (G.right e₂)) ω *
              ∑ a, (if G.accept e₁ a (σ ω (G.right e₁)) ∧
                G.accept e₂ a (σ ω (G.right e₂)) then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _ha
            by_cases h₁ : G.accept e₁ a (σ ω (G.right e₁)) <;>
              by_cases h₂ : G.accept e₂ a (σ ω (G.right e₂)) <;>
              simp [h₁, h₂]
      _ = _ := by rw [hcommon e₁ e₂ ω]
  have hinner : ∀ (x : X) (ω : Ω),
      (∑ a, (∑ e, q x e * g e a ω) ^ 2) =
        ∑ e₁, q x e₁ * ∑ e₂, q x e₂ * ∑ a, g e₁ a ω * g e₂ a ω := by
    intro x ω
    calc
      (∑ a, (∑ e, q x e * g e a ω) ^ 2) =
          ∑ a, (∑ e₁, q x e₁ * g e₁ a ω) *
            (∑ e₂, q x e₂ * g e₂ a ω) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [pow_two]
      _ = ∑ a, ∑ e₁, (q x e₁ * g e₁ a ω) *
            (∑ e₂, q x e₂ * g e₂ a ω) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [Finset.sum_mul]
      _ = ∑ e₁, ∑ a, (q x e₁ * g e₁ a ω) *
            (∑ e₂, q x e₂ * g e₂ a ω) := by
              rw [Finset.sum_comm]
      _ = ∑ e₁, q x e₁ * ∑ a, g e₁ a ω *
            (∑ e₂, q x e₂ * g e₂ a ω) := by
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              calc
                (∑ a, (q x e₁ * g e₁ a ω) *
                    (∑ e₂, q x e₂ * g e₂ a ω)) =
                    ∑ a, q x e₁ *
                      (g e₁ a ω * (∑ e₂, q x e₂ * g e₂ a ω)) := by
                        apply Finset.sum_congr rfl
                        intro a _ha
                        ring
                _ = q x e₁ * ∑ a, g e₁ a ω *
                    (∑ e₂, q x e₂ * g e₂ a ω) := by
                        rw [Finset.mul_sum]
      _ = ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ a, g e₁ a ω * g e₂ a ω := by
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              congr 1
              calc
                ∑ a, g e₁ a ω * (∑ e₂, q x e₂ * g e₂ a ω) =
                    ∑ a, ∑ e₂, g e₁ a ω *
                      (q x e₂ * g e₂ a ω) := by
                        apply Finset.sum_congr rfl
                        intro a _ha
                        rw [Finset.mul_sum]
                _ = ∑ e₂, ∑ a, g e₁ a ω *
                    (q x e₂ * g e₂ a ω) := by
                        rw [Finset.sum_comm]
                _ = ∑ e₂, q x e₂ * ∑ a, g e₁ a ω * g e₂ a ω := by
                        apply Finset.sum_congr rfl
                        intro e₂ _he₂
                        calc
                          ∑ a, g e₁ a ω * (q x e₂ * g e₂ a ω) =
                              ∑ a, q x e₂ *
                                (g e₁ a ω * g e₂ a ω) := by
                                  apply Finset.sum_congr rfl
                                  intro a _ha
                                  ring
                          _ = q x e₂ * ∑ a, g e₁ a ω * g e₂ a ω := by
                                  rw [Finset.mul_sum]
  let pair : X → E → E → Ω → ℝ := fun x e₁ e₂ ω =>
    F.f (G.right e₁) (σ ω (G.right e₁)) ω *
      F.f (G.right e₂) (σ ω (G.right e₂)) ω *
        edgeCommonAcceptedIndicator G σ e₁ e₂ ω
  have hpoint : ∀ (x : X) (ω : Ω),
      ∑ a, (edgeVectorCollisionMass G F x a ω) ^ 2 =
        ∑ e₁, q x e₁ * ∑ e₂, q x e₂ * pair x e₁ e₂ ω := by
    intro x ω
    calc
      (∑ a, (edgeVectorCollisionMass G F x a ω) ^ 2) =
          ∑ a, (∑ e, q x e * g e a ω) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _ha
            rw [hmass x a ω]
      _ = ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ a, g e₁ a ω * g e₂ a ω := hinner x ω
      _ = ∑ e₁, q x e₁ * ∑ e₂, q x e₂ * pair x e₁ e₂ ω := by
            apply Finset.sum_congr rfl
            intro e₁ _he₁
            congr 1
            apply Finset.sum_congr rfl
            intro e₂ _he₂
            exact congrArg (fun t : ℝ => q x e₂ * t) (hpair e₁ e₂ ω)
  have hsupported :
      edgeVectorCollisionSquareFor G F =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ ω, (F.ρ.p ω : ℝ) * pair x e₁ e₂ ω := by
    unfold edgeVectorCollisionSquareFor
    calc
      (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
            (edgeVectorCollisionMass G F x a ω) ^ 2) =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) *
            ∑ a, (edgeVectorCollisionMass G F x a ω) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x _hx
              refine congrArg (fun t : ℝ => ((G.q.map G.left).p x : ℝ) * t) ?_
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro ω _hω
              rw [Finset.mul_sum]
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) *
            (∑ e₁, q x e₁ * ∑ e₂, q x e₂ * pair x e₁ e₂ ω) := by
              apply Finset.sum_congr rfl
              intro x _hx
              refine congrArg (fun t : ℝ => ((G.q.map G.left).p x : ℝ) * t) ?_
              apply Finset.sum_congr rfl
              intro ω _hω
              refine congrArg (fun t : ℝ => (F.ρ.p ω : ℝ) * t) ?_
              exact hpoint x ω
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ *
            ∑ ω, (F.ρ.p ω : ℝ) *
              (∑ e₂, q x e₂ * pair x e₁ e₂ ω) := by
              apply Finset.sum_congr rfl
              intro x _hx
              refine congrArg (fun t : ℝ => ((G.q.map G.left).p x : ℝ) * t) ?_
              exact dinurSteurer_sum_weighted_reindex
                (w := fun ω : Ω => (F.ρ.p ω : ℝ))
                (q := fun e₁ : E => q x e₁)
                (r := fun ω e₁ => ∑ e₂, q x e₂ * pair x e₁ e₂ ω)
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ ω, (F.ρ.p ω : ℝ) * pair x e₁ e₂ ω := by
              apply Finset.sum_congr rfl
              intro x _hx
              refine congrArg (fun t : ℝ => ((G.q.map G.left).p x : ℝ) * t) ?_
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              refine congrArg (fun t : ℝ => q x e₁ * t) ?_
              exact dinurSteurer_sum_weighted_reindex
                (w := fun ω : Ω => (F.ρ.p ω : ℝ))
                (q := fun e₂ : E => q x e₂)
                (r := fun ω e₂ => pair x e₁ e₂ ω)
  have hleft :
      (∑ i, w i * z i * Real.sqrt (A' i * B' i)) =
        edgeVectorCollisionSquareFor G F := by
    have hsq : ∀ (ω : Ω) (e₁ e₂ : E),
        Real.sqrt ((F.f (G.right e₁) (σ ω (G.right e₁)) ω) ^ 2 *
          (F.f (G.right e₂) (σ ω (G.right e₂)) ω) ^ 2) =
          F.f (G.right e₁) (σ ω (G.right e₁)) ω *
            F.f (G.right e₂) (σ ω (G.right e₂)) ω := by
      intro ω e₁ e₂
      rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (F.nonneg _ _ _), Real.sqrt_sq (F.nonneg _ _ _)]
    have hprod :
        (∑ i, w i * z i * Real.sqrt (A' i * B' i)) =
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
              ∑ ω, (F.ρ.p ω : ℝ) * pair x e₁ e₂ ω := by
      dsimp [w, z, A', B', pair]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [hsq]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _hx
      apply Finset.sum_congr rfl
      intro e₁ _he₁
      apply Finset.sum_congr rfl
      intro e₂ _he₂
      apply Finset.sum_congr rfl
      intro ω _hω
      ring
    calc
      (∑ i, w i * z i * Real.sqrt (A' i * B' i)) =
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
              ∑ ω, (F.ρ.p ω : ℝ) * pair x e₁ e₂ ω := hprod
      _ = edgeVectorCollisionSquareFor G F := hsupported.symm
  let v : E → Ω → ℝ := fun e ω =>
    (F.f (G.right e) (σ ω (G.right e)) ω) ^ 2
  have hqe : ∀ x : X, ∑ e : E, q x e = 1 := by
    intro x
    dsimp [q]
    exact_mod_cast (edgeConditional G x).mass_one
  have hnorm_selector :
      edgeVectorNormSq G F =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e, q x e * ∑ ω, (F.ρ.p ω : ℝ) * v e ω := by
    unfold edgeVectorNormSq
    calc
      (∑ y, ((G.q.map G.right).p y : ℝ) *
          ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) =
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e, q x e *
              (∑ ω, (F.ρ.p ω : ℝ) *
                (∑ b, F.f (G.right e) b ω) ^ 2) := by
            simpa [q] using
              (edge_condFst_weighted_eq_rightMarginal G
                (fun y => ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2)).symm
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e, q x e * ∑ ω, (F.ρ.p ω : ℝ) * v e ω := by
            apply Finset.sum_congr rfl
            intro x _hx
            refine congrArg (fun t : ℝ => ((G.q.map G.left).p x : ℝ) * t) ?_
            apply Finset.sum_congr rfl
            intro e _he
            refine congrArg (fun t : ℝ => q x e * t) ?_
            apply Finset.sum_congr rfl
            intro ω _hω
            dsimp [v]
            rw [hsupport_sum ω (G.right e)]
  have hfirst :
      (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ ω, (F.ρ.p ω : ℝ) * v e₁ ω) =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e, q x e * ∑ ω, (F.ρ.p ω : ℝ) * v e ω := by
    apply Finset.sum_congr rfl
    intro x _hx
    refine congrArg (fun t : ℝ => ((G.q.map G.left).p x : ℝ) * t) ?_
    apply Finset.sum_congr rfl
    intro e₁ _he₁
    refine congrArg (fun t : ℝ => q x e₁ * t) ?_
    rw [← Finset.sum_mul, hqe x]
    simp
  have hsecond :
      (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω) =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e, q x e * ∑ ω, (F.ρ.p ω : ℝ) * v e ω := by
    apply Finset.sum_congr rfl
    intro x _hx
    refine congrArg (fun t : ℝ => ((G.q.map G.left).p x : ℝ) * t) ?_
    calc
      (∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
          ∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω) =
          ∑ e₁, ∑ e₂, q x e₁ *
            (q x e₂ * ∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω) := by
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              rw [Finset.mul_sum]
      _ = ∑ e₂, ∑ e₁, q x e₁ *
            (q x e₂ * ∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω) := by
              rw [Finset.sum_comm]
      _ = ∑ e₂, q x e₂ *
            (∑ e₁, q x e₁ *
              (∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω)) := by
              apply Finset.sum_congr rfl
              intro e₂ _he₂
              calc
                (∑ e₁, q x e₁ *
                    (q x e₂ * ∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω)) =
                    ∑ e₁, q x e₂ *
                      (q x e₁ * ∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω) := by
                        apply Finset.sum_congr rfl
                        intro e₁ _he₁
                        ring
                _ = q x e₂ *
                    (∑ e₁, q x e₁ *
                      (∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω)) := by
                        rw [Finset.mul_sum]
      _ = ∑ e₂, q x e₂ *
            (∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω) := by
              apply Finset.sum_congr rfl
              intro e₂ _he₂
              refine congrArg (fun t : ℝ => q x e₂ * t) ?_
              rw [← Finset.sum_mul, hqe x]
              simp
  have hright :
      (∑ i, w i * ((A' i + B' i) / 2)) =
        edgeVectorNormSq G F := by
    have hpairAverage :
        (∑ i, w i * ((A' i + B' i) / 2)) =
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
              ∑ ω, (F.ρ.p ω : ℝ) *
                ((v e₁ ω + v e₂ ω) / 2) := by
      dsimp [w, A', B', v]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _hx
      apply Finset.sum_congr rfl
      intro e₁ _he₁
      apply Finset.sum_congr rfl
      intro e₂ _he₂
      apply Finset.sum_congr rfl
      intro ω _hω
      ring
    calc
      (∑ i, w i * ((A' i + B' i) / 2)) =
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
              ∑ ω, (F.ρ.p ω : ℝ) *
                ((v e₁ ω + v e₂ ω) / 2) := hpairAverage
      _ = (∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
              ∑ ω, (F.ρ.p ω : ℝ) * v e₁ ω) / 2 +
          (∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
              ∑ ω, (F.ρ.p ω : ℝ) * v e₂ ω) / 2 := by
            simp_rw [div_eq_mul_inv, ← mul_assoc, mul_add, add_mul]
            simp_rw [Finset.sum_add_distrib]
            simp_rw [← Finset.sum_mul]
            simp_rw [mul_add]
            simp_rw [Finset.sum_add_distrib]
            simp_rw [← mul_assoc]
            simp_rw [← Finset.sum_mul]
            simp_rw [mul_add]
            simp_rw [Finset.sum_add_distrib]
            simp_rw [← mul_assoc]
            simp_rw [← Finset.sum_mul]
            simp_rw [mul_add]
            simp_rw [Finset.sum_add_distrib]
            simp_rw [← mul_assoc]
            simp_rw [← Finset.sum_mul]
      _ = (∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e, q x e * ∑ ω, (F.ρ.p ω : ℝ) * v e ω) / 2 +
          (∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e, q x e * ∑ ω, (F.ρ.p ω : ℝ) * v e ω) / 2 := by
            rw [hfirst, hsecond]
      _ = edgeVectorNormSq G F := by
            rw [← hnorm_selector]
            ring
  have hcor_geom :
      (∑ i, w i * z i * Real.sqrt (A' i * B' i)) =
        ρ * (∑ i, w i * ((A' i + B' i) / 2)) := by
    calc
      (∑ i, w i * z i * Real.sqrt (A' i * B' i)) =
          edgeVectorCollisionSquareFor G F := hleft
      _ = ρ * edgeVectorNormSq G F := hgeom
      _ = ρ * (∑ i, w i * ((A' i + B' i) / 2)) := by rw [hright]
  have hcor := dinurSteurer_corollary_4_6 w A' B' z hw hA hB hz01 hρ0 hcor_geom
  have hmin :
      (∑ i, w i * z i * min (A' i) (B' i)) =
        edgeVectorMinCollisionAggregate G F σ := by
    dsimp [w, z, A', B', edgeVectorMinCollisionAggregate]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _hx
    apply Finset.sum_congr rfl
    intro e₁ _he₁
    apply Finset.sum_congr rfl
    intro e₂ _he₂
    apply Finset.sum_congr rfl
    intro ω _hω
    ring
  calc
    (1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F =
        (1 - Real.sqrt (1 - ρ ^ 2)) *
          (∑ i, w i * ((A' i + B' i) / 2)) := by rw [hright]
    _ ≤ ∑ i, w i * z i * min (A' i) (B' i) := hcor
    _ = edgeVectorMinCollisionAggregate G F σ := hmin

section EdgeTensorProjectedEnvironment

variable {X₁ Y₁ A₁ B₁ E₁ X₂ Y₂ A₂ B₂ E₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁] [Fintype E₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂] [Fintype E₂]
variable [Nonempty A₂] [Nonempty B₂]

/-- The second-label marginal of a joint Bob kernel, with the second edge still hidden. -/
def edgeTensorSecondMarginal
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) : Y₂ → FDist B₂ :=
  fun y₂ => (κ (y₁, y₂)).map Prod.snd

/-- The coefficient of the vector assignment of the first game induced by the second game `H`:
at question `y₁`, label `b₁` and slice `(x₂, a₂)`, it is `√|A₂|` times the probability, over an
edge `e₂` of `H` drawn given `x₂` and a joint label `(b, b₂) ∼ κ (y₁, right e₂)`, that `b = b₁`
and `e₂` accepts `(a₂, b₂)`. -/
def edgeTensorProjectedVectorCoeff
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) (b₁ : B₁) (ω : X₂ × A₂) : ℝ := by
  classical
  exact Real.sqrt (Fintype.card A₂ : ℝ) *
    ∑ e₂, ((edgeConditional H ω.1).p e₂ : ℝ) *
      ∑ b₂, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
        (if H.accept e₂ ω.2 b₂ then 1 else 0)

omit [Fintype Y₁] [Nonempty A₂] [Nonempty B₂] in
/-- Summing the retained first label recovers the randomized collision mass of the
second edge game. -/
theorem edgeTensorProjectedVectorCoeff_sum_left
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) (x₂ : X₂) (a₂ : A₂) :
    ∑ b₁, edgeTensorProjectedVectorCoeff H κ y₁ b₁ (x₂, a₂) =
      Real.sqrt (Fintype.card A₂ : ℝ) *
        randomizedCollisionMass H (edgeTensorSecondMarginal κ y₁) x₂ a₂ := by
  classical
  have hmap : ∀ (y₂ : Y₂) (b₂ : B₂),
      ((edgeTensorSecondMarginal κ y₁ y₂).p b₂ : ℝ) =
        ∑ b₁, ((κ (y₁, y₂)).p (b₁, b₂) : ℝ) := by
    intro y₂ b₂
    unfold edgeTensorSecondMarginal
    rw [FDist.map_snd_apply, NNReal.coe_sum]
  unfold edgeTensorProjectedVectorCoeff randomizedCollisionMass
  calc
    ∑ b₁, Real.sqrt (Fintype.card A₂ : ℝ) *
        ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₂, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if H.accept e₂ a₂ b₂ then 1 else 0) =
        Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ b₁, ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
            ∑ b₂, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
              (if H.accept e₂ a₂ b₂ then 1 else 0) := by
            rw [Finset.mul_sum]
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ e₂, ∑ b₁, ((edgeConditional H x₂).p e₂ : ℝ) *
            ∑ b₂, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
              (if H.accept e₂ a₂ b₂ then 1 else 0) := by
            congr 1
            exact Finset.sum_comm
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
            ∑ b₂, ∑ b₁, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
              (if H.accept e₂ a₂ b₂ then 1 else 0) := by
            refine congrArg (fun z : ℝ => Real.sqrt (Fintype.card A₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro e₂ _he₂
            calc
              (∑ b₁, ((edgeConditional H x₂).p e₂ : ℝ) *
                  ∑ b₂, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                    (if H.accept e₂ a₂ b₂ then 1 else 0)) =
                  ∑ b₁, ((edgeConditional H x₂).p e₂ : ℝ) *
                    (∑ b₂, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                      (if H.accept e₂ a₂ b₂ then 1 else 0)) := by
                    refine Finset.sum_congr rfl ?_
                    intro b₁ _hb₁
                    rfl
              _ = ((edgeConditional H x₂).p e₂ : ℝ) *
                    ∑ b₂, ∑ b₁, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                      (if H.accept e₂ a₂ b₂ then 1 else 0) := by
                    calc
                      ∑ b₁, ((edgeConditional H x₂).p e₂ : ℝ) *
                          ∑ b₂, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                            (if H.accept e₂ a₂ b₂ then 1 else 0) =
                          ∑ b₁, ∑ b₂, ((edgeConditional H x₂).p e₂ : ℝ) *
                            (((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                              (if H.accept e₂ a₂ b₂ then 1 else 0)) := by
                            refine Finset.sum_congr rfl ?_
                            intro b₁ _hb₁
                            rw [Finset.mul_sum]
                      _ = ∑ b₂, ∑ b₁, ((edgeConditional H x₂).p e₂ : ℝ) *
                            (((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                              (if H.accept e₂ a₂ b₂ then 1 else 0)) := by
                            exact Finset.sum_comm
                              (s := (Finset.univ : Finset B₁))
                              (t := (Finset.univ : Finset B₂))
                              (f := fun b₁ b₂ =>
                                ((edgeConditional H x₂).p e₂ : ℝ) *
                                  (((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                                    (if H.accept e₂ a₂ b₂ then 1 else 0)))
                      _ = ∑ b₂, ((edgeConditional H x₂).p e₂ : ℝ) *
                            ∑ b₁, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                              (if H.accept e₂ a₂ b₂ then 1 else 0) := by
                            refine Finset.sum_congr rfl ?_
                            intro b₂ _hb₂
                            rw [Finset.mul_sum]
                      _ = ((edgeConditional H x₂).p e₂ : ℝ) *
                            ∑ b₂, ∑ b₁, ((κ (y₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                              (if H.accept e₂ a₂ b₂ then 1 else 0) := by
                            rw [Finset.mul_sum]
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
            ∑ b₂, ((edgeTensorSecondMarginal κ y₁ (H.right e₂)).p b₂ : ℝ) *
              (if H.accept e₂ a₂ b₂ then 1 else 0) := by
            refine congrArg (fun z : ℝ => Real.sqrt (Fintype.card A₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro e₂ _he₂
            refine congrArg (fun z : ℝ => ((edgeConditional H x₂).p e₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro b₂ _hb₂
            rw [hmap]
            rw [Finset.sum_mul]

/-- The squared norm of the induced coefficient family at the first-game question `y₁`. -/
def edgeTensorProjectedVectorNorm
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) : ℝ :=
  ∑ ω : X₂ × A₂,
    (((H.q.map H.left).prod (FDist.uniform A₂)).p ω : ℝ) *
      (∑ b₁, edgeTensorProjectedVectorCoeff H κ y₁ b₁ ω) ^ 2

omit [Fintype Y₁] [Nonempty B₂] in
theorem edgeTensorProjectedVectorNorm_eq_randomizedCollisionSquare
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (y₁ : Y₁) :
    edgeTensorProjectedVectorNorm H κ y₁ =
      randomizedCollisionSquareFor H (edgeTensorSecondMarginal κ y₁) := by
  classical
  have hcard : (Fintype.card A₂ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A₂ ≠ 0)
  have hsqrt : (Real.sqrt (Fintype.card A₂ : ℝ)) ^ 2 =
      (Fintype.card A₂ : ℝ) := by
    exact Real.sq_sqrt (by positivity)
  unfold edgeTensorProjectedVectorNorm randomizedCollisionSquareFor
  rw [Fintype.sum_prod_type]
  simp_rw [FDist.prod_apply, FDist.uniform_apply, NNReal.coe_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  calc
    ∑ x₂, ∑ a₂,
        ((H.q.map H.left).p x₂ : ℝ) *
          (Fintype.card A₂ : ℝ)⁻¹ *
            (∑ b₁, edgeTensorProjectedVectorCoeff H κ y₁ b₁ (x₂, a₂)) ^ 2 =
        ∑ x₂, ∑ a₂,
          ((H.q.map H.left).p x₂ : ℝ) *
            (Fintype.card A₂ : ℝ)⁻¹ *
              (Real.sqrt (Fintype.card A₂ : ℝ) *
                randomizedCollisionMass H (edgeTensorSecondMarginal κ y₁)
                  x₂ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₂ _hx₂
            refine Finset.sum_congr rfl ?_
            intro a₂ _ha₂
            rw [edgeTensorProjectedVectorCoeff_sum_left]
    _ = ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
          ∑ a₂, (randomizedCollisionMass H
            (edgeTensorSecondMarginal κ y₁) x₂ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₂ _hx₂
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro a₂ _ha₂
            field_simp [hcard]
            ring_nf
            rw [hsqrt]
            ring
    _ = randomizedCollisionSquareFor H (edgeTensorSecondMarginal κ y₁) := by
            rfl

/-- The vector assignment of the first game induced by the second edge game `H` and the joint
kernel `κ`: slices are `(x₂, a₂)`, weighted by the left marginal of `H` times the uniform law on
`A₂`. -/
def edgeTensorProjectedVectorAssignment
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (hproj : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a') :
    VectorAssignment Y₁ B₁ (X₂ × A₂) where
  ρ := (H.q.map H.left).prod (FDist.uniform A₂)
  f := edgeTensorProjectedVectorCoeff H κ
  nonneg := by
    intro y₁ b₁ ω
    classical
    unfold edgeTensorProjectedVectorCoeff
    positivity
  normalized := by
    intro y₁
    change edgeTensorProjectedVectorNorm H κ y₁ ≤ 1
    calc
      edgeTensorProjectedVectorNorm H κ y₁ =
          randomizedCollisionSquareFor H (edgeTensorSecondMarginal κ y₁) :=
        edgeTensorProjectedVectorNorm_eq_randomizedCollisionSquare H κ y₁
      _ ≤ collisionValueSq H :=
        randomizedCollisionSquareFor_le_collisionValueSq H
          (edgeTensorSecondMarginal κ y₁)
      _ ≤ H.value := (value_collision_comparison H hproj).2
      _ ≤ 1 := H.value_le_one

/-- The collision mass of the product edge game, written with the conditional edge laws of the
two factors.  It is defined also for left questions of probability zero; the outer marginal
weights connect it to the tensor game. -/
def edgeTensorCollisionMass
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) (a₂ : A₂) : ℝ := by
  classical
  exact ∑ e₁, ((edgeConditional G x₁).p e₁ : ℝ) *
    ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
      ∑ b₁, ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
        (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0)

/-- The first-game collision mass of the projected assignment is the product
collision mass, with the usual square-root normalization. -/
theorem edgeVectorCollisionMass_edgeTensorProjectedVectorAssignment
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (hproj : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a')
    (x₁ : X₁) (a₁ : A₁) (x₂ : X₂) (a₂ : A₂) :
    edgeVectorCollisionMass G (edgeTensorProjectedVectorAssignment H κ hproj)
        x₁ a₁ (x₂, a₂) =
      Real.sqrt (Fintype.card A₂ : ℝ) *
        edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂ := by
  classical
  have hinner : ∀ (e₁ : E₁) (e₂ : E₂) (b₁ : B₁) (b₂ : B₂),
      ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
          (if H.accept e₂ a₂ b₂ then 1 else 0) *
            (if G.accept e₁ a₁ b₁ then 1 else 0) =
        ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
          (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0) := by
    intro e₁ e₂ b₁ b₂
    by_cases h₁ : G.accept e₁ a₁ b₁ <;>
      by_cases h₂ : H.accept e₂ a₂ b₂ <;>
      simp [h₁, h₂]
  have hblock : ∀ (e₁ : E₁),
      (∑ b₁, (∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if H.accept e₂ a₂ b₂ then 1 else 0)) *
          (if G.accept e₁ a₁ b₁ then 1 else 0)) =
        ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₁, ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0) := by
    intro e₁
    calc
      (∑ b₁, (∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if H.accept e₂ a₂ b₂ then 1 else 0)) *
          (if G.accept e₁ a₁ b₁ then 1 else 0)) =
          ∑ b₁, ∑ e₂, (((edgeConditional H x₂).p e₂ : ℝ) *
            ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
              (if H.accept e₂ a₂ b₂ then 1 else 0)) *
            (if G.accept e₁ a₁ b₁ then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro b₁ _hb₁
            rw [Finset.sum_mul]
      _ = ∑ e₂, ∑ b₁, (((edgeConditional H x₂).p e₂ : ℝ) *
            ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
              (if H.accept e₂ a₂ b₂ then 1 else 0)) *
            (if G.accept e₁ a₁ b₁ then 1 else 0) := by
            exact Finset.sum_comm
              (s := (Finset.univ : Finset B₁))
              (t := (Finset.univ : Finset E₂))
              (f := fun b₁ e₂ =>
                (((edgeConditional H x₂).p e₂ : ℝ) *
                  ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                    (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                  (if G.accept e₁ a₁ b₁ then 1 else 0))
      _ = ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₁, (∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if H.accept e₂ a₂ b₂ then 1 else 0)) *
            (if G.accept e₁ a₁ b₁ then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro e₂ _he₂
            calc
              (∑ b₁, (((edgeConditional H x₂).p e₂ : ℝ) *
                  ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                    (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                  (if G.accept e₁ a₁ b₁ then 1 else 0)) =
                  ∑ b₁, ((edgeConditional H x₂).p e₂ : ℝ) *
                    ((∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                      (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                      (if G.accept e₁ a₁ b₁ then 1 else 0)) := by
                    refine Finset.sum_congr rfl ?_
                    intro b₁ _hb₁
                    ring
              _ = ((edgeConditional H x₂).p e₂ : ℝ) *
                    ∑ b₁, (∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                      (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                      (if G.accept e₁ a₁ b₁ then 1 else 0) := by
                    rw [Finset.mul_sum]
      _ = ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₁, ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro e₂ _he₂
            refine congrArg (fun z : ℝ => ((edgeConditional H x₂).p e₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro b₁ _hb₁
            calc
              (∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                  (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                  (if G.accept e₁ a₁ b₁ then 1 else 0) =
                  ∑ b₂, (((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                    (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                    (if G.accept e₁ a₁ b₁ then 1 else 0) := by
                      rw [Finset.sum_mul]
              _ = ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                    (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0) := by
                      refine Finset.sum_congr rfl ?_
                      intro b₂ _hb₂
                      exact hinner e₁ e₂ b₁ b₂
  unfold edgeVectorCollisionMass edgeTensorProjectedVectorAssignment
    edgeTensorProjectedVectorCoeff
  calc
    ∑ e₁, ((edgeConditional G x₁).p e₁ : ℝ) *
        ∑ b₁, (Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
            ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
              (if H.accept e₂ a₂ b₂ then 1 else 0)) *
          (if G.accept e₁ a₁ b₁ then 1 else 0) =
        Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ e₁, ((edgeConditional G x₁).p e₁ : ℝ) *
            (∑ b₁, (∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
              ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                (if H.accept e₂ a₂ b₂ then 1 else 0)) *
              (if G.accept e₁ a₁ b₁ then 1 else 0)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro e₁ _he₁
            calc
              ((edgeConditional G x₁).p e₁ : ℝ) *
                    ∑ b₁, (Real.sqrt (Fintype.card A₂ : ℝ) *
                      ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
                        ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                          (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                      (if G.accept e₁ a₁ b₁ then 1 else 0) =
                  ((edgeConditional G x₁).p e₁ : ℝ) *
                    (Real.sqrt (Fintype.card A₂ : ℝ) *
                      ∑ b₁, (∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
                        ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                          (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                        (if G.accept e₁ a₁ b₁ then 1 else 0)) := by
                    congr 1
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro b₁ _hb₁
                    ring
              _ = Real.sqrt (Fintype.card A₂ : ℝ) *
                    (((edgeConditional G x₁).p e₁ : ℝ) *
                      (∑ b₁, (∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
                        ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                          (if H.accept e₂ a₂ b₂ then 1 else 0)) *
                        (if G.accept e₁ a₁ b₁ then 1 else 0))) := by
                    ring
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          ∑ e₁, ((edgeConditional G x₁).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
              ∑ b₁, ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
                (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0) := by
            refine congrArg (fun z : ℝ => Real.sqrt (Fintype.card A₂ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro e₁ _he₁
            refine congrArg (fun z : ℝ => ((edgeConditional G x₁).p e₁ : ℝ) * z) ?_
            exact hblock e₁
    _ = Real.sqrt (Fintype.card A₂ : ℝ) *
          edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂ := by
            rfl

/-- The collision square of the tensor product computed from `edgeTensorCollisionMass`. -/
def edgeTensorCollisionSquareFor
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) : ℝ :=
  ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
    ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
      ∑ a₁, ∑ a₂,
        (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2

/-- The edge collision square of the induced assignment equals the tensor collision square. -/
theorem edgeVectorCollisionSquareFor_edgeTensorProjectedVectorAssignment_eq_edgeTensorCollisionSquareFor
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (hproj : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a') :
    edgeVectorCollisionSquareFor G
        (edgeTensorProjectedVectorAssignment H κ hproj) =
      edgeTensorCollisionSquareFor G H κ := by
  classical
  have hcard : (Fintype.card A₂ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A₂ ≠ 0)
  have hsqrt : (Real.sqrt (Fintype.card A₂ : ℝ)) ^ 2 =
      (Fintype.card A₂ : ℝ) := by
    exact Real.sq_sqrt (by positivity)
  have hmass : ∀ (x₁ : X₁) (a₁ : A₁) (x₂ : X₂) (a₂ : A₂),
      edgeVectorCollisionMass G (edgeTensorProjectedVectorAssignment H κ hproj)
          x₁ a₁ (x₂, a₂) =
        Real.sqrt (Fintype.card A₂ : ℝ) *
          edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂ := by
    intro x₁ a₁ x₂ a₂
    exact edgeVectorCollisionMass_edgeTensorProjectedVectorAssignment
      G H κ hproj x₁ a₁ x₂ a₂
  unfold edgeVectorCollisionSquareFor edgeTensorProjectedVectorAssignment
    edgeTensorCollisionSquareFor
  change
    (∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
      ∑ a₁, ∑ ω : X₂ × A₂,
        (((H.q.map H.left).prod (FDist.uniform A₂)).p ω : ℝ) *
          (edgeVectorCollisionMass G
            (edgeTensorProjectedVectorAssignment H κ hproj)
            x₁ a₁ ω) ^ 2) =
      ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
        ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
          ∑ a₁, ∑ a₂,
            (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2
  simp_rw [Fintype.sum_prod_type]
  simp only [FDist.prod_apply, FDist.uniform_apply, NNReal.coe_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  calc
    ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
        ∑ a₁, ∑ x₂, ∑ a₂,
          ((H.q.map H.left).p x₂ : ℝ) *
            (Fintype.card A₂ : ℝ)⁻¹ *
              (edgeVectorCollisionMass G
                (edgeTensorProjectedVectorAssignment H κ hproj)
                x₁ a₁ (x₂, a₂)) ^ 2 =
      ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
        ∑ a₁, ∑ x₂, ∑ a₂,
          ((H.q.map H.left).p x₂ : ℝ) *
            (Fintype.card A₂ : ℝ)⁻¹ *
              (Real.sqrt (Fintype.card A₂ : ℝ) *
                edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₁ _hx₁
            refine congrArg (fun z : ℝ => ((G.q.map G.left).p x₁ : ℝ) * z) ?_
            refine Finset.sum_congr rfl ?_
            intro a₁ _ha₁
            refine Finset.sum_congr rfl ?_
            intro x₂ _hx₂
            refine Finset.sum_congr rfl ?_
            intro a₂ _ha₂
            rw [hmass]
    _ = ∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
          ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂,
              (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₁ _hx₁
            calc
              ((G.q.map G.left).p x₁ : ℝ) *
                  ∑ a₁, ∑ x₂, ∑ a₂,
                    ((H.q.map H.left).p x₂ : ℝ) *
                      (Fintype.card A₂ : ℝ)⁻¹ *
                        (Real.sqrt (Fintype.card A₂ : ℝ) *
                          edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2 =
                ((G.q.map G.left).p x₁ : ℝ) *
                  ∑ a₁, ∑ x₂, ∑ a₂,
                    ((H.q.map H.left).p x₂ : ℝ) *
                      (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2 := by
                    refine congrArg (fun z : ℝ =>
                      ((G.q.map G.left).p x₁ : ℝ) * z) ?_
                    refine Finset.sum_congr rfl ?_
                    intro a₁ _ha₁
                    refine Finset.sum_congr rfl ?_
                    intro x₂ _hx₂
                    refine Finset.sum_congr rfl ?_
                    intro a₂ _ha₂
                    field_simp [hcard]
                    ring_nf
                    rw [hsqrt]
                    ring
              _ = ((G.q.map G.left).p x₁ : ℝ) *
                    ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
                      ∑ a₁, ∑ a₂,
                        (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2 := by
                    rw [Finset.sum_comm]
                    refine congrArg (fun z : ℝ =>
                      ((G.q.map G.left).p x₁ : ℝ) * z) ?_
                    refine Finset.sum_congr rfl ?_
                    intro x₂ _hx₂
                    calc
                      ∑ a₁, ∑ a₂, ((H.q.map H.left).p x₂ : ℝ) *
                          (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2 =
                          ∑ a₁, ((H.q.map H.left).p x₂ : ℝ) *
                            ∑ a₂, (edgeTensorCollisionMass G H κ
                              x₁ x₂ a₁ a₂) ^ 2 := by
                            refine Finset.sum_congr rfl ?_
                            intro a₁ _ha₁
                            rw [Finset.mul_sum]
                      _ = ((H.q.map H.left).p x₂ : ℝ) *
                            ∑ a₁, ∑ a₂,
                              (edgeTensorCollisionMass G H κ
                                x₁ x₂ a₁ a₂) ^ 2 := by
                            rw [Finset.mul_sum]
    _ = _ := by
            rfl

omit [Nonempty A₂] [Nonempty B₂] in
/-- For left questions of positive probability, `edgeTensorCollisionMass` is the randomized
collision mass of the tensor edge game. -/
theorem edgeTensorCollisionMass_eq_randomizedCollisionMass_of_positive
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (x₁ : X₁) (x₂ : X₂) (a₁ : A₁) (a₂ : A₂)
    (h₁ : (G.q.map G.left).p x₁ ≠ 0)
    (h₂ : (H.q.map H.left).p x₂ ≠ 0) :
    edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂ =
      randomizedCollisionMass (G.tensor H) κ (x₁, x₂) (a₁, a₂) := by
  classical
  let : Nonempty E₁ := FDist.nonempty_of_fdist G.q
  let : Nonempty E₂ := FDist.nonempty_of_fdist H.q
  have hcond : ∀ (e₁ : E₁) (e₂ : E₂),
      ((edgeConditional (G.tensor H) (x₁, x₂)).p (e₁, e₂) : ℝ) =
        ((edgeConditional G x₁).p e₁ : ℝ) *
          ((edgeConditional H x₂).p e₂ : ℝ) := by
    intro e₁ e₂
    have h := congrArg
      (fun μ : FDist (E₁ × E₂) => (μ.p (e₁, e₂) : ℝ))
      (conditional_edges_tensor G H x₁ x₂ h₁ h₂)
    rw [FDist.prod_apply] at h
    exact h
  unfold edgeTensorCollisionMass randomizedCollisionMass
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro e₁ _he₁
  calc
    ((edgeConditional G x₁).p e₁ : ℝ) *
        ∑ e₂, ((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₁, ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0) =
      ∑ e₂, ((edgeConditional G x₁).p e₁ : ℝ) *
        (((edgeConditional H x₂).p e₂ : ℝ) *
          ∑ b₁, ∑ b₂, ((κ (G.right e₁, H.right e₂)).p (b₁, b₂) : ℝ) *
            (if G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂ then 1 else 0)) := by
          rw [Finset.mul_sum]
    _ = ∑ e₂,
        ((edgeConditional (G.tensor H) (x₁, x₂)).p (e₁, e₂) : ℝ) *
          ∑ b, ((κ ((G.tensor H).right (e₁, e₂))).p b : ℝ) *
            (if (G.tensor H).accept (e₁, e₂) (a₁, a₂) b then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro e₂ _he₂
          rw [hcond e₁ e₂]
          simp only [EdgeGame.tensor]
          rw [Fintype.sum_prod_type]
          simpa only [Prod.fst, Prod.snd] using (by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro b₁ _hb₁
            refine Finset.sum_congr rfl ?_
            intro b₂ _hb₂
            by_cases hacc : G.accept e₁ a₁ b₁ ∧ H.accept e₂ a₂ b₂
            · simp [hacc]; ring
            · simp [hacc])

omit [Nonempty A₂] [Nonempty B₂] in
/-- `edgeTensorCollisionSquareFor` is the randomized collision square of the tensor edge game. -/
theorem edgeTensorCollisionSquareFor_eq_randomizedCollisionSquareFor_tensor
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂)) :
    edgeTensorCollisionSquareFor G H κ =
      randomizedCollisionSquareFor (G.tensor H) κ := by
  classical
  have hprod (x₁ : X₁) (x₂ : X₂) :
      ((G.tensor H).q.map (G.tensor H).left).p (x₁, x₂) =
        (G.q.map G.left).p x₁ * (H.q.map H.left).p x₂ := by
    change ((G.q.prod H.q).map (fun e => (G.left e.1, H.left e.2))).p (x₁, x₂) = _
    rw [FDist.prod_map_pair, FDist.prod_apply]
  have hterm : ∀ (x₁ : X₁) (x₂ : X₂),
      ((G.q.map G.left).p x₁ : ℝ) *
          (((H.q.map H.left).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂,
              (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2) =
        (((G.tensor H).q.map (G.tensor H).left).p (x₁, x₂) : ℝ) *
          ∑ a₁, ∑ a₂,
            (randomizedCollisionMass (G.tensor H) κ
              (x₁, x₂) (a₁, a₂)) ^ 2 := by
    intro x₁ x₂
    by_cases h₁ : (G.q.map G.left).p x₁ = 0
    · change G.q.probNNReal (fun e => G.left e = x₁) = 0 at h₁
      rw [hprod]
      simp [h₁]
    · by_cases h₂ : (H.q.map H.left).p x₂ = 0
      · change H.q.probNNReal (fun e => H.left e = x₂) = 0 at h₂
        rw [hprod]
        simp [h₂]
      · rw [hprod]
        rw [NNReal.coe_mul]
        simp_rw [edgeTensorCollisionMass_eq_randomizedCollisionMass_of_positive
          G H κ x₁ x₂ _ _ h₁ h₂]
        ring
  unfold edgeTensorCollisionSquareFor randomizedCollisionSquareFor
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc
    (∑ x₁, ((G.q.map G.left).p x₁ : ℝ) *
        ∑ x₂, ((H.q.map H.left).p x₂ : ℝ) *
          ∑ a₁, ∑ a₂,
            (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2) =
        ∑ x₁, ∑ x₂, ((G.q.map G.left).p x₁ : ℝ) *
          (((H.q.map H.left).p x₂ : ℝ) *
            ∑ a₁, ∑ a₂,
              (edgeTensorCollisionMass G H κ x₁ x₂ a₁ a₂) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro x₁ _hx₁
            rw [Finset.mul_sum]
    _ = ∑ x₁, ∑ x₂,
          (((G.tensor H).q.map (G.tensor H).left).p (x₁, x₂) : ℝ) *
            ∑ a₁, ∑ a₂,
              (randomizedCollisionMass (G.tensor H) κ
                (x₁, x₂) (a₁, a₂)) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x₁ _hx₁
            refine Finset.sum_congr rfl ?_
            intro x₂ _hx₂
            exact hterm x₁ x₂

end EdgeTensorProjectedEnvironment

/-- The indicator that both edges `e₁` and `e₂` accept the left answer `a` together with the
labels the deterministic assignment `b` gives their right endpoints. -/
noncomputable def edgeCommonAcceptanceIndicator
    (G : EdgeGame X Y A B E) (b : Y → B) (e₁ e₂ : E) (a : A) : ℝ := by
  classical
  exact if G.accept e₁ a (b (G.right e₁)) ∧
      G.accept e₂ a (b (G.right e₂)) then 1 else 0

/-- The collision square of a deterministic assignment is the average, over a left question and
two conditionally independent edges, of the number of left answers accepted on both edges. -/
theorem collisionSquareFor_eq_conditional_acceptance_pair
    (G : EdgeGame X Y A B E) (b : Y → B) :
    collisionSquareFor G b =
      ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
          ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
            ∑ a, edgeCommonAcceptanceIndicator G b e₁ e₂ a := by
  classical
  let q : X → E → ℝ := fun x e => (edgeConditional G x).p e
  let I : X → E → A → ℝ := fun _ e a =>
    if G.accept e a (b (G.right e)) then 1 else 0
  have hmass : ∀ x a,
      collisionMass G b x a = ∑ e, q x e * I x e a := by
    intro x a
    unfold collisionMass q I FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro e _he
    by_cases h : G.accept e a (b (G.right e))
    · simp [h]
      rfl
    · simp [h]
  have hinner : ∀ x : X,
      (∑ a, (∑ e, q x e * I x e a) ^ 2) =
        ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
          ∑ a, I x e₁ a * I x e₂ a := by
    intro x
    calc
      (∑ a, (∑ e, q x e * I x e a) ^ 2) =
          ∑ a, (∑ e₁, q x e₁ * I x e₁ a) *
            (∑ e₂, q x e₂ * I x e₂ a) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [pow_two]
      _ = ∑ a, ∑ e₁, (q x e₁ * I x e₁ a) *
            (∑ e₂, q x e₂ * I x e₂ a) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [Finset.sum_mul]
      _ = ∑ e₁, ∑ a, (q x e₁ * I x e₁ a) *
            (∑ e₂, q x e₂ * I x e₂ a) := by
              rw [Finset.sum_comm]
      _ = ∑ e₁, q x e₁ * ∑ a, I x e₁ a *
            (∑ e₂, q x e₂ * I x e₂ a) := by
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              calc
                (∑ a, (q x e₁ * I x e₁ a) *
                    (∑ e₂, q x e₂ * I x e₂ a)) =
                    ∑ a, q x e₁ *
                      (I x e₁ a * (∑ e₂, q x e₂ * I x e₂ a)) := by
                        apply Finset.sum_congr rfl
                        intro a _ha
                        ring
                _ = q x e₁ * ∑ a, I x e₁ a *
                    (∑ e₂, q x e₂ * I x e₂ a) := by
                        rw [Finset.mul_sum]
      _ = ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ a, I x e₁ a * I x e₂ a := by
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              congr 1
              calc
                ∑ a, I x e₁ a * (∑ e₂, q x e₂ * I x e₂ a) =
                    ∑ a, ∑ e₂, I x e₁ a *
                      (q x e₂ * I x e₂ a) := by
                        apply Finset.sum_congr rfl
                        intro a _ha
                        rw [Finset.mul_sum]
                _ = ∑ e₂, ∑ a, I x e₁ a *
                    (q x e₂ * I x e₂ a) := by
                        rw [Finset.sum_comm]
                _ = ∑ e₂, q x e₂ * ∑ a, I x e₁ a * I x e₂ a := by
                        apply Finset.sum_congr rfl
                        intro e₂ _he₂
                        calc
                          ∑ a, I x e₁ a *
                              (q x e₂ * I x e₂ a) =
                              ∑ a, q x e₂ *
                                (I x e₁ a * I x e₂ a) := by
                                  apply Finset.sum_congr rfl
                                  intro a _ha
                                  ring
                          _ = q x e₂ * ∑ a, I x e₁ a * I x e₂ a := by
                                  rw [Finset.mul_sum]
  unfold collisionSquareFor
  calc
    (∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ a, collisionMass G b x a ^ 2) =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ a, (∑ e, q x e * I x e a) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply congrArg (fun z : ℝ => ((G.q.map G.left).p x : ℝ) * z)
            apply Finset.sum_congr rfl
            intro a _ha
            rw [hmass x a]
    _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
          (∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ a, I x e₁ a * I x e₂ a) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply congrArg (fun z : ℝ => ((G.q.map G.left).p x : ℝ) * z)
            exact hinner x
    _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ a, (if G.accept e₁ a (b (G.right e₁)) ∧
                  G.accept e₂ a (b (G.right e₂)) then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply congrArg (fun z : ℝ => ((G.q.map G.left).p x : ℝ) * z)
            refine Finset.sum_congr rfl ?_
            intro e₁ _he₁
            refine congrArg (fun z : ℝ => q x e₁ * z) ?_
            refine Finset.sum_congr rfl ?_
            intro e₂ _he₂
            refine congrArg (fun z : ℝ => q x e₂ * z) ?_
            apply Finset.sum_congr rfl
            intro a _ha
            by_cases h₁ : G.accept e₁ a (b (G.right e₁)) <;>
              by_cases h₂ : G.accept e₂ a (b (G.right e₂)) <;>
              simp [I, h₁, h₂]

/-- An event on the shared seed that forces a common accepted left answer on both edges has
probability, averaged over edge pairs, at most the squared collision value. -/
theorem edgeEvent_prob_le_collisionValueSq
    {R : Type*} [Fintype R]
    (G : EdgeGame X Y A B E) [Nonempty B]
    (ρ : FDist R) (b : R → Y → B)
    (Good : X × (E × (E × R)) → Prop) [DecidablePred Good]
    (hGood : ∀ r x e₁ e₂, Good (x, (e₁, (e₂, r))) →
      ∃ a, G.accept e₁ a (b r (G.right e₁)) ∧
        G.accept e₂ a (b r (G.right e₂))) :
    ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
          ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
            ρ.prob (fun r => Good (x, (e₁, (e₂, r)))) ≤
      collisionValueSq G := by
  classical
  let q : X → E → ℝ := fun x e => (edgeConditional G x).p e
  let J : R → E → E → ℝ := fun r e₁ e₂ =>
    ∑ a, edgeCommonAcceptanceIndicator G (b r) e₁ e₂ a
  have hJ0 : ∀ r e₁ e₂, 0 ≤ J r e₁ e₂ := by
    intro r e₁ e₂
    dsimp [J]
    apply Finset.sum_nonneg
    intro a _ha
    unfold edgeCommonAcceptanceIndicator
    split <;> norm_num
  have hprob : ∀ x e₁ e₂,
      ρ.prob (fun r => Good (x, (e₁, (e₂, r)))) ≤
        ∑ r, (ρ.p r : ℝ) * J r e₁ e₂ := by
    intro x e₁ e₂
    unfold FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    apply Finset.sum_le_sum
    intro r _hr
    by_cases hgood : Good (x, (e₁, (e₂, r)))
    · obtain ⟨a, ha₁, ha₂⟩ := hGood r x e₁ e₂ hgood
      have hnonneg : ∀ a' : A,
          0 ≤ edgeCommonAcceptanceIndicator G (b r) e₁ e₂ a' := by
        intro a'
        unfold edgeCommonAcceptanceIndicator
        split <;> norm_num
      have hsum : (1 : ℝ) ≤ J r e₁ e₂ := by
        calc
          (1 : ℝ) = edgeCommonAcceptanceIndicator G (b r) e₁ e₂ a := by
            unfold edgeCommonAcceptanceIndicator
            simp [ha₁, ha₂]
          _ ≤ ∑ a', edgeCommonAcceptanceIndicator G (b r) e₁ e₂ a' := by
            exact Finset.single_le_sum (fun a' _ha' => hnonneg a')
              (Finset.mem_univ a)
      have hmul := mul_le_mul_of_nonneg_left hsum
        (NNReal.coe_nonneg (ρ.p r))
      simpa [hgood, J] using hmul
    · have hnonneg := mul_nonneg (NNReal.coe_nonneg (ρ.p r)) (hJ0 r e₁ e₂)
      simpa [hgood] using hnonneg
  have hagg :
      (∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
          ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
            ρ.prob (fun r => Good (x, (e₁, (e₂, r))))) ≤
      ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
          ∑ r, (ρ.p r : ℝ) * J r e₁ e₂ := by
    apply Finset.sum_le_sum
    intro x _hx
    apply mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    apply Finset.sum_le_sum
    intro e₁ _he₁
    apply mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    apply Finset.sum_le_sum
    intro e₂ _he₂
    simpa [q, J] using
      (mul_le_mul_of_nonneg_left (hprob x e₁ e₂)
        (NNReal.coe_nonneg ((edgeConditional G x).p e₂)))
  have hreindex :
      (∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
          ∑ r, (ρ.p r : ℝ) * J r e₁ e₂) =
      ∑ r, (ρ.p r : ℝ) *
        (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ * ∑ e₂, q x e₂ * J r e₁ e₂) := by
    calc
      (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ r, (ρ.p r : ℝ) * J r e₁ e₂) =
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, q x e₁ *
              ∑ r, (ρ.p r : ℝ) * (∑ e₂, q x e₂ * J r e₁ e₂) := by
                apply Finset.sum_congr rfl
                intro x _hx
                apply congrArg (fun z : ℝ =>
                  ((G.q.map G.left).p x : ℝ) * z)
                apply Finset.sum_congr rfl
                intro e₁ _he₁
                refine congrArg (fun z : ℝ => q x e₁ * z) ?_
                exact dinurSteurer_sum_weighted_reindex
                  (fun e₂ => q x e₂)
                  (fun r => (ρ.p r : ℝ))
                  (fun e₂ r => J r e₁ e₂)
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ r, (ρ.p r : ℝ) *
              ∑ e₁, q x e₁ *
                (∑ e₂, q x e₂ * J r e₁ e₂) := by
                apply Finset.sum_congr rfl
                intro x _hx
                apply congrArg (fun z : ℝ =>
                  ((G.q.map G.left).p x : ℝ) * z)
                exact dinurSteurer_sum_weighted_reindex
                  (fun e₁ => q x e₁)
                  (fun r => (ρ.p r : ℝ))
                  (fun e₁ r =>
                    ∑ e₂, q x e₂ * J r e₁ e₂)
      _ = ∑ r, (ρ.p r : ℝ) *
            (∑ x, ((G.q.map G.left).p x : ℝ) *
              ∑ e₁, q x e₁ *
                (∑ e₂, q x e₂ * J r e₁ e₂)) := by
                exact dinurSteurer_sum_weighted_reindex
                  (fun x => ((G.q.map G.left).p x : ℝ))
                  (fun r => (ρ.p r : ℝ))
                  (fun x r =>
                    ∑ e₁, q x e₁ *
                      (∑ e₂, q x e₂ * J r e₁ e₂))
  have hcollision : ∀ r,
      (∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, q x e₁ * ∑ e₂, q x e₂ * J r e₁ e₂) =
        collisionSquareFor G (b r) := by
    intro r
    simpa [q, J] using
      (collisionSquareFor_eq_conditional_acceptance_pair G (b r)).symm
  have hmax : ∀ r, collisionSquareFor G (b r) ≤ collisionValueSq G := by
    intro r
    unfold collisionValueSq
    exact Finset.le_max' _ _
      (Finset.mem_image.mpr ⟨b r, Finset.mem_univ _, rfl⟩)
  calc
    (∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
          ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
            ρ.prob (fun r => Good (x, (e₁, (e₂, r))))) ≤
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, q x e₁ * ∑ e₂, q x e₂ *
            ∑ r, (ρ.p r : ℝ) * J r e₁ e₂ := hagg
    _ = ∑ r, (ρ.p r : ℝ) * collisionSquareFor G (b r) := by
      rw [hreindex]
      apply Finset.sum_congr rfl
      intro r _hr
      congr 1
      exact hcollision r
    _ ≤ ∑ r, (ρ.p r : ℝ) * collisionValueSq G := by
      apply Finset.sum_le_sum
      intro r _hr
      exact mul_le_mul_of_nonneg_left (hmax r) (NNReal.coe_nonneg _)
    _ = collisionValueSq G := by
      rw [← Finset.sum_mul]
      have hmass : ∑ r, (ρ.p r : ℝ) = 1 := by
        exact_mod_cast ρ.mass_one
      rw [hmass, one_mul]

/-- The edge-averaged first-hit bound for hidden-edge games: if each edge pair's event has
probability at least `(1 - γ)/(1 + γ) · s`, the squared collision value is at least
`(1 - E γ)/(1 + E γ) · s`. -/
theorem edge_global_firstUnion_collisionValueSq_ge_of_edge_bounds
    {R : Type*} [Fintype R]
    (G : EdgeGame X Y A B E) [Nonempty B]
    (ρ : FDist R) (b : R → Y → B)
    (Good : X × (E × (E × R)) → Prop) [DecidablePred Good]
    (hGood : ∀ r x e₁ e₂, Good (x, (e₁, (e₂, r))) →
      ∃ a, G.accept e₁ a (b r (G.right e₁)) ∧
        G.accept e₂ a (b r (G.right e₂)))
    (s : ℝ) (hs : 0 ≤ s)
    (γ : X → E → E → ℝ)
    (hγ0 : ∀ x e₁ e₂, 0 ≤ γ x e₁ e₂)
    (hprob : ∀ x e₁ e₂,
      ρ.prob (fun r => Good (x, (e₁, (e₂, r)))) ≥
        ((1 - γ x e₁ e₂) / (1 + γ x e₁ e₂)) * s) :
    collisionValueSq G ≥
      ((1 -
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * γ x e₁ e₂) /
        (1 +
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * γ x e₁ e₂)) * s := by
  classical
  let w : X × (E × E) → ℝ := fun i =>
    (G.q.map G.left).p i.1 *
      (edgeConditional G i.1).p i.2.1 *
      (edgeConditional G i.1).p i.2.2
  let g : X × (E × E) → ℝ := fun i => γ i.1 i.2.1 i.2.2
  have hqx : ∑ x : X, ((G.q.map G.left).p x : ℝ) = 1 := by
    exact_mod_cast (G.q.map G.left).mass_one
  have hqe : ∀ x : X, ∑ e : E, ((edgeConditional G x).p e : ℝ) = 1 := by
    intro x
    exact_mod_cast (edgeConditional G x).mass_one
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w]
    positivity
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    exact hγ0 i.1 i.2.1 i.2.2
  have hwsum : ∑ i : X × (E × E), w i = 1 := by
    simp_rw [Fintype.sum_prod_type]
    dsimp [w]
    calc
      (∑ x, ∑ e, ∑ e',
          ((G.q.map G.left).p x : ℝ) *
            ((edgeConditional G x).p e : ℝ) *
              ((edgeConditional G x).p e' : ℝ)) =
          ∑ x, ∑ e,
            ((G.q.map G.left).p x : ℝ) *
              ((edgeConditional G x).p e : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply Finset.sum_congr rfl
            intro e _he
            rw [← Finset.mul_sum, hqe x]
            ring
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [← Finset.mul_sum, hqe x]
            ring
      _ = 1 := hqx
  have hP :
      (∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
          ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
            ρ.prob (fun r => Good (x, (e₁, (e₂, r))))) ≤
      collisionValueSq G := by
    exact edgeEvent_prob_le_collisionValueSq G ρ b Good hGood
  have hPlower :
      s * (∑ i : X × (E × E), w i *
        ((1 - g i) / (1 + g i))) ≤
      (∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
          ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
            ρ.prob (fun r => Good (x, (e₁, (e₂, r))))) := by
    have htransport :
        s * (∑ i : X × (E × E), w i *
          ((1 - g i) / (1 + g i))) =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              (((1 - γ x e₁ e₂) / (1 + γ x e₁ e₂)) * s) := by
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      dsimp [w, g]
      ring_nf
    calc
      s * (∑ i : X × (E × E), w i *
        ((1 - g i) / (1 + g i))) =
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
                (((1 - γ x e₁ e₂) / (1 + γ x e₁ e₂)) * s) := htransport
      _ ≤
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
                ρ.prob (fun r => Good (x, (e₁, (e₂, r)))) := by
          apply Finset.sum_le_sum
          intro x _hx
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro e₁ _he₁
            apply mul_le_mul_of_nonneg_left
            · apply Finset.sum_le_sum
              intro e₂ _he₂
              exact mul_le_mul_of_nonneg_left
                (hprob x e₁ e₂)
                (NNReal.coe_nonneg _)
            · exact NNReal.coe_nonneg _
          · exact NNReal.coe_nonneg _
  have hconv := dinurSteurer_correlatedSampling_ratio_convexity
    (w := w) (γ := g) hw0 hwsum hg0
  have hratio :
      (1 - ∑ i : X × (E × E), w i * g i) /
        (1 + ∑ i : X × (E × E), w i * g i) * s ≤
      s * (∑ i : X × (E × E), w i *
        ((1 - g i) / (1 + g i))) := by
    have h := mul_le_mul_of_nonneg_right hconv hs
    nlinarith
  have hgamma :
      ∑ i : X × (E × E), w i * g i =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * γ x e₁ e₂ := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, g]
    ring_nf
  calc
    collisionValueSq G ≥
        (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ρ.prob (fun r => Good (x, (e₁, (e₂, r))))) := hP
    _ ≥ s * (∑ i : X × (E × E), w i *
        ((1 - g i) / (1 + g i))) := hPlower
    _ ≥ (1 - ∑ i : X × (E × E), w i * g i) /
        (1 + ∑ i : X × (E × E), w i * g i) * s := hratio
    _ = ((1 -
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * γ x e₁ e₂) /
        (1 +
          ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * γ x e₁ e₂)) * s := by
          rw [hgamma]

/-- The correlated-sampling bound for a hidden-edge game at `N` trials, for the equalized vector
assignment. -/
theorem edge_vector_equalized_correlatedSampling_endpoint_ge
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty Ω]
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a')
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : edgeVectorCollisionSquareFor G F =
      ρ * edgeVectorNormSq G F)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y =
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2)
    (N : ℕ) :
    let L : ℝ :=
      (1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F
    let s : ℝ :=
      1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N
    collisionValueSq G ≥ L / (2 - L) * s := by
  classical
  dsimp
  let F' : VectorAssignment Y B (Sum Ω Y) :=
    dinurSteurer_equalizedVectorAssignment F σ₀ c hc
  let σ' : Sum Ω Y → Y → B :=
    dinurSteurer_equalizedSelector σ σ₀
  let C := dinurSteurer_equalizedScale c
  let lam : ℝ := 1 / C
  have hlam : 0 < lam := by
    dsimp [lam, C]
    exact div_pos (by norm_num) (dinurSteurer_equalizedScale_pos c hc)
  have hcoverage : ∀ y : Y,
      ∑ z, (F'.ρ.p z : ℝ) * (F'.f y (σ' z y) z) ^ 2 = lam := by
    intro y
    simpa [F', σ', lam, C] using
      (dinurSteurer_equalizedVectorAssignment_selected_coverage
        F σ σ₀ c hc hcdef y)
  let : DecidableEq (FDist (Sum Ω Y)) := Classical.decEq _
  let D : Y → FDist (Sum Ω Y) := fun y =>
    dinurSteurer_thresholdSliceDist F' σ' hlam hcoverage y
  let Ds : Finset (FDist (Sum Ω Y)) := Finset.univ.image D
  let Dsub : Y → {D : FDist (Sum Ω Y) // D ∈ Ds} := fun y =>
    ⟨D y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  let Cuts : Finset ℝ := familyCuts Ds
  have h0cut : 0 ∈ Cuts := by
    exact zero_mem_familyCuts Ds
  have h1cut : 1 ∈ Cuts := by
    exact one_mem_familyCuts Ds
  have hCuts01 : ∀ t ∈ Cuts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    exact familyCuts_mem_Icc Ds t ht
  let ν : FDist (HistAtom (Sum Ω Y) Cuts) :=
    histTrial (Sum Ω Y) Cuts h0cut h1cut hCuts01
  let ρseed : FDist (HistSeed N (Sum Ω Y) Cuts Ds) :=
    histSeedDist Ds ν
  let Qxy : X → E → E → Sum Ω Y → Prop := fun x e₁ e₂ z =>
    ∃ a, G.accept e₁ a (σ' z (G.right e₁)) ∧
      G.accept e₂ a (σ' z (G.right e₂))
  let Hxy : X → E → E → HistAtom (Sum Ω Y) Cuts → Prop :=
    fun x e₁ e₂ a =>
      Qxy x e₁ e₂ a.1 ∧
        histHit (Dsub (G.right e₁)).val a ∧
        histHit (Dsub (G.right e₂)).val a
  let Event : X × (E × (E × HistSeed N (Sum Ω Y) Cuts Ds)) → Prop :=
    fun e =>
      dinurSteurer_firstUnionEvent
        (Dsub (G.right e.2.1)).val (Dsub (G.right e.2.2.1)).val
        (Hxy e.1 e.2.1 e.2.2.1) e.2.2.2.1
  let : DecidablePred Event := Classical.decPred _
  let M : X → E → E → ℝ := fun x e₁ e₂ =>
    ∑ z, (F'.ρ.p z : ℝ) *
      ((if Qxy x e₁ e₂ z then (1 : ℝ) else 0) *
        min ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
          ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2))
  let Mavg : ℝ :=
    ∑ x, ((G.q.map G.left).p x : ℝ) *
      ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
        ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * M x e₁ e₂
  let γxy : X → E → E → ℝ := fun x e₁ e₂ =>
    1 - M x e₁ e₂ / lam
  let Γ : ℝ :=
    ∑ x, ((G.q.map G.left).p x : ℝ) *
      ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
        ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * γxy x e₁ e₂
  let L : ℝ :=
    (1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F
  let s : ℝ :=
    1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N
  have hMle : ∀ x e₁ e₂, M x e₁ e₂ ≤ lam := by
    intro x e₁ e₂
    have hpoint : ∀ z : Sum Ω Y,
        (F'.ρ.p z : ℝ) *
            ((if Qxy x e₁ e₂ z then (1 : ℝ) else 0) *
              min ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
                ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2)) ≤
          (F'.ρ.p z : ℝ) *
            (F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2 := by
      intro z
      by_cases hQ : Qxy x e₁ e₂ z
      · have hmin := min_le_left
            ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
            ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2)
        simpa [hQ] using
          (mul_le_mul_of_nonneg_left hmin (NNReal.coe_nonneg (F'.ρ.p z)))
      · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
            (F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2 :=
          mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
        simpa [hQ] using hright
    calc
      M x e₁ e₂ ≤ ∑ z, (F'.ρ.p z : ℝ) *
          (F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2 := by
        dsimp [M]
        exact Finset.sum_le_sum (fun z _hz => hpoint z)
      _ = lam := hcoverage (G.right e₁)
  have hγ0 : ∀ x e₁ e₂, 0 ≤ γxy x e₁ e₂ := by
    intro x e₁ e₂
    change 0 ≤ 1 - M x e₁ e₂ / lam
    have hdiv : M x e₁ e₂ / lam ≤ 1 := by
      apply (div_le_iff₀ hlam).2
      simpa only [one_mul] using hMle x e₁ e₂
    linarith
  let w : X × (E × E) → ℝ := fun i =>
    ((G.q.map G.left).p i.1 : ℝ) *
      (edgeConditional G i.1).p i.2.1 *
        (edgeConditional G i.1).p i.2.2
  let mm : X × (E × E) → ℝ := fun i => M i.1 i.2.1 i.2.2
  let gg : X × (E × E) → ℝ := fun i => γxy i.1 i.2.1 i.2.2
  have hqx : ∑ x : X, ((G.q.map G.left).p x : ℝ) = 1 := by
    exact_mod_cast (G.q.map G.left).mass_one
  have hqe : ∀ x : X, ∑ e : E, ((edgeConditional G x).p e : ℝ) = 1 := by
    intro x
    exact_mod_cast (edgeConditional G x).mass_one
  have hwsum : ∑ i : X × (E × E), w i = 1 := by
    simp_rw [Fintype.sum_prod_type]
    dsimp [w]
    calc
      (∑ x, ∑ e, ∑ e',
          ((G.q.map G.left).p x : ℝ) *
            ((edgeConditional G x).p e : ℝ) *
              ((edgeConditional G x).p e' : ℝ)) =
          ∑ x, ∑ e,
            ((G.q.map G.left).p x : ℝ) *
              ((edgeConditional G x).p e : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            apply Finset.sum_congr rfl
            intro e _he
            rw [← Finset.mul_sum, hqe x]
            ring
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [← Finset.mul_sum, hqe x]
            ring
      _ = 1 := hqx
  have htransport :
      (∑ i : X × (E × E), w i * gg i) =
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) * γxy x e₁ e₂ := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, gg]
    ring_nf
  have htransportM :
      (∑ i : X × (E × E), w i * mm i) = Mavg := by
    dsimp [Mavg]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp [w, mm]
    ring_nf
  have hdivM :
      (∑ i : X × (E × E), w i * (mm i / lam)) =
        (∑ i, w i * mm i) / lam := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hΓformula : Γ = 1 - Mavg / lam := by
    calc
      Γ = ∑ i : X × (E × E), w i * gg i := htransport.symm
      _ = ∑ i, w i * (1 - mm i / lam) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rfl
      _ = (∑ i, w i) - ∑ i, w i * (mm i / lam) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            simp
      _ = (∑ i, w i) - (∑ i, w i * mm i) / lam := by rw [hdivM]
      _ = 1 - (∑ i, w i * mm i) / lam := by rw [hwsum]
      _ = 1 - Mavg / lam := by rw [htransportM]
  have hΓ0 : 0 ≤ Γ := by
    dsimp [Γ]
    apply Finset.sum_nonneg
    intro x _hx
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro e₁ _he₁
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        intro e₂ _he₂
        exact mul_nonneg (NNReal.coe_nonneg _) (hγ0 x e₁ e₂)
  have hEdge : lam * L ≤ Mavg := by
    let K : X → E → E → Ω → ℝ := fun x e₁ e₂ ω =>
      edgeCommonAcceptedIndicator G σ e₁ e₂ ω *
        min ((F.f (G.right e₁) (σ ω (G.right e₁)) ω) ^ 2)
          ((F.f (G.right e₂) (σ ω (G.right e₂)) ω) ^ 2)
    let K' : X → E → E → Sum Ω Y → ℝ := fun x e₁ e₂ z =>
      (if Qxy x e₁ e₂ z then (1 : ℝ) else 0) *
        min ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
          ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2)
    have hsplit_point : ∀ x e₁ e₂,
        (∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) * K' x e₁ e₂ z) =
          (∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) *
            K' x e₁ e₂ (Sum.inl ω)) +
            ∑ y' : Y, (F'.ρ.p (Sum.inr y') : ℝ) *
              K' x e₁ e₂ (Sum.inr y') := by
      intro x e₁ e₂
      exact dinurSteurer_sum_sum
        (fun z => (F'.ρ.p z : ℝ) * K' x e₁ e₂ z)
    have hsplit :
        (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) * K' x e₁ e₂ z) =
        (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) *
                K' x e₁ e₂ (Sum.inl ω)) +
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ y' : Y, (F'.ρ.p (Sum.inr y') : ℝ) *
                K' x e₁ e₂ (Sum.inr y') := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _hx
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e₁ _he₁
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e₂ _he₂
      rw [← mul_add]
      congr 1
      exact hsplit_point x e₁ e₂
    have hinl_point : ∀ x e₁ e₂ ω,
        (F'.ρ.p (Sum.inl ω) : ℝ) * K' x e₁ e₂ (Sum.inl ω) =
          ((F.ρ.p ω : ℝ) / C) * K x e₁ e₂ ω := by
      intro x e₁ e₂ ω
      change
        ((dinurSteurer_equalizedSliceDist F c hc).p (Sum.inl ω) : ℝ) *
            K' x e₁ e₂ (Sum.inl ω) =
          ((F.ρ.p ω : ℝ) / C) * K x e₁ e₂ ω
      rw [dinurSteurer_equalizedSliceDist_inl_apply]
      simp [F', σ', K', K, Qxy,
        dinurSteurer_equalizedVectorAssignment,
        dinurSteurer_equalizedAssignment,
        dinurSteurer_equalizedSelector, edgeCommonAcceptedIndicator, C]
      by_cases hacc : ∃ a,
          G.accept e₁ a (σ ω (G.right e₁)) ∧
            G.accept e₂ a (σ ω (G.right e₂))
      · simp [hacc]
      · simp [hacc]
    have hinl :
        (∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) *
                K' x e₁ e₂ (Sum.inl ω)) =
        (1 / C) *
          (∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
                ∑ ω : Ω, (F.ρ.p ω : ℝ) * K x e₁ e₂ ω) := by
      calc
        _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
                ∑ ω : Ω, ((F.ρ.p ω : ℝ) / C) * K x e₁ e₂ ω := by
              apply Finset.sum_congr rfl
              intro x _hx
              congr 1
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              congr 1
              apply Finset.sum_congr rfl
              intro e₂ _he₂
              congr 1
              apply Finset.sum_congr rfl
              intro ω _hω
              exact hinl_point x e₁ e₂ ω
        _ = _ := by
              simp [div_eq_mul_inv, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _hx
              apply Finset.sum_congr rfl
              intro e₁ _he₁
              apply Finset.sum_congr rfl
              intro e₂ _he₂
              apply Finset.sum_congr rfl
              intro ω _hω
              ring
    have hK'nonneg : ∀ x e₁ e₂ z,
        0 ≤ (F'.ρ.p z : ℝ) * K' x e₁ e₂ z := by
      intro x e₁ e₂ z
      apply mul_nonneg
      · exact NNReal.coe_nonneg _
      · dsimp [K']
        by_cases hQ : Qxy x e₁ e₂ z
        · rw [ite_eq_left hQ, one_mul]
          exact le_min
            (sq_nonneg (F'.f (G.right e₁) (σ' z (G.right e₁)) z))
            (sq_nonneg (F'.f (G.right e₂) (σ' z (G.right e₂)) z))
        · simp [hQ]
    have hinr :
        0 ≤ ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ y' : Y, (F'.ρ.p (Sum.inr y') : ℝ) *
                K' x e₁ e₂ (Sum.inr y') := by
      apply Finset.sum_nonneg
      intro x _hx
      apply mul_nonneg
      · exact NNReal.coe_nonneg _
      · apply Finset.sum_nonneg
        intro e₁ _he₁
        apply mul_nonneg
        · exact NNReal.coe_nonneg _
        · apply Finset.sum_nonneg
          intro e₂ _he₂
          apply mul_nonneg
          · exact NNReal.coe_nonneg _
          · apply Finset.sum_nonneg
            intro y' _hy'
            exact hK'nonneg x e₁ e₂ (Sum.inr y')
    have hmass :=
      edgeVectorMinCollisionAggregate_ge G F σ hproj hsupp hρ0 hgeom
    have hminK : L ≤
        ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ ω : Ω, (F.ρ.p ω : ℝ) * K x e₁ e₂ ω := by
      simpa [edgeVectorMinCollisionAggregate, K, L, mul_assoc] using hmass
    have hC0 : 0 ≤ 1 / C := by positivity
    change (1 / C) * L ≤ Mavg
    calc
      (1 / C) * L ≤ (1 / C) *
          (∑ x, ((G.q.map G.left).p x : ℝ) *
            ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
              ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
                ∑ ω : Ω, (F.ρ.p ω : ℝ) * K x e₁ e₂ ω) :=
        mul_le_mul_of_nonneg_left hminK hC0
      _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ ω : Ω, (F'.ρ.p (Sum.inl ω) : ℝ) *
                K' x e₁ e₂ (Sum.inl ω) := hinl.symm
      _ ≤ ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ e₁, ((edgeConditional G x).p e₁ : ℝ) *
            ∑ e₂, ((edgeConditional G x).p e₂ : ℝ) *
              ∑ z : Sum Ω Y, (F'.ρ.p z : ℝ) * K' x e₁ e₂ z := by
            rw [hsplit]
            exact le_add_of_nonneg_right hinr
      _ = Mavg := by
            rfl
  have hΓle : Γ ≤ 1 - L := by
    have hEL : L ≤ Mavg / lam := by
      apply (le_div_iff₀ hlam).2
      nlinarith [hEdge]
    rw [hΓformula]
    linarith
  have hratio : L / (2 - L) ≤ (1 - Γ) / (1 + Γ) := by
    have hL1 : L ≤ 1 := by linarith [hΓ0, hΓle]
    have hdenL : 0 < 2 - L := by linarith
    have hdenΓ : 0 < 1 + Γ := by linarith
    apply (div_le_div_iff₀ hdenL hdenΓ).2
    nlinarith [hΓle]
  have hs : 0 ≤ s := by
    dsimp [s]
    have hcard : 0 < (Fintype.card (Sum Ω Y) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcard1_nat : 1 ≤ Fintype.card (Sum Ω Y) := by
      exact Nat.succ_le_iff.mpr Fintype.card_pos
    have hcard1 : (1 : ℝ) ≤ (Fintype.card (Sum Ω Y) : ℝ) := by
      exact_mod_cast hcard1_nat
    have hinv : (1 / (Fintype.card (Sum Ω Y) : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ hcard).2
      nlinarith
    have hbase0 : 0 ≤ (1 : ℝ) - 1 / (Fintype.card (Sum Ω Y) : ℝ) :=
      sub_nonneg.mpr hinv
    have hbase1 : (1 : ℝ) - 1 / (Fintype.card (Sum Ω Y) : ℝ) ≤ 1 := by
      have hinv0 : 0 ≤ (1 / (Fintype.card (Sum Ω Y) : ℝ)) := by positivity
      linarith
    have hpow :
        (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N ≤ (1 : ℝ) ^ N := by
      apply pow_le_pow_left₀
      · exact hbase0
      · exact hbase1
    simpa using (sub_nonneg.mpr hpow)
  let b : HistSeed N (Sum Ω Y) Cuts Ds → Y → B := fun r y =>
    σ' (histSeedSample (Dsub y) r) y
  have hGood : ∀ r x e₁ e₂, Event (x, (e₁, (e₂, r))) →
      ∃ a, G.accept e₁ a (b r (G.right e₁)) ∧
        G.accept e₂ a (b r (G.right e₂)) := by
    intro r x e₁ e₂ hfirst
    have hfirst' :
        dinurSteurer_firstUnionEvent
          (Dsub (G.right e₁)).val (Dsub (G.right e₂)).val
          (Hxy x e₁ e₂) r.1 := by
      simpa [Event] using hfirst
    rcases hfirst' with ⟨k, hkH, hkprev⟩
    have hkH' :
        Qxy x e₁ e₂ (r.1 k).1 ∧
          histHit (Dsub (G.right e₁)).val (r.1 k) ∧
          histHit (Dsub (G.right e₂)).val (r.1 k) := by
      simpa [Hxy] using hkH
    obtain ⟨a, ha₁, ha₂⟩ := hkH'.1
    have hkD :
        histFirstHit? (Dsub (G.right e₁)).val r.1 = some k := by
      apply (histFirstHit?_eq_some_iff_first
        (Dsub (G.right e₁)).val r.1 k).mpr
      refine ⟨hkH'.2.1, ?_⟩
      intro l hlt hhit
      exact hkprev l hlt (Or.inl hhit)
    have hkE :
        histFirstHit? (Dsub (G.right e₂)).val r.1 = some k := by
      apply (histFirstHit?_eq_some_iff_first
        (Dsub (G.right e₂)).val r.1 k).mpr
      refine ⟨hkH'.2.2, ?_⟩
      intro l hlt hhit
      exact hkprev l hlt (Or.inr hhit)
    have hsampleD :
        histSeedSample (Dsub (G.right e₁)) r = (r.1 k).1 := by
      simp [histSeedSample, hkD]
    have hsampleE :
        histSeedSample (Dsub (G.right e₂)) r = (r.1 k).1 := by
      simp [histSeedSample, hkE]
    refine ⟨a, ?_, ?_⟩
    · dsimp [b]
      rw [hsampleD]
      exact ha₁
    · dsimp [b]
      rw [hsampleE]
      exact ha₂
  have hprob : ∀ x e₁ e₂,
      ρseed.prob (fun r => Event (x, (e₁, (e₂, r)))) ≥
        ((1 - γxy x e₁ e₂) / (1 + γxy x e₁ e₂)) * s := by
    intro x e₁ e₂
    let D₁ := (Dsub (G.right e₁)).val
    let D₂ := (Dsub (G.right e₂)).val
    let Q := Qxy x e₁ e₂
    let : DecidablePred Q := Classical.decPred _
    let H := Hxy x e₁ e₂
    let U : HistAtom (Sum Ω Y) Cuts → Prop := fun a =>
      histUnionHit D₁ D₂ a
    let M₀ : ℝ :=
      ∑ z, (F'.ρ.p z : ℝ) *
        ((if Q z then (1 : ℝ) else 0) *
          min ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
            ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2))
    let γ : ℝ := 1 - M₀ / lam
    let : DecidablePred H := Classical.decPred _
    let : DecidablePred U := Classical.decPred _
    have hcuts₁ : ∀ z : Sum Ω Y, (D₁.p z : ℝ) ∈ Cuts := by
      intro z
      change ((Dsub (G.right e₁)).val.p z : ℝ) ∈ Cuts
      exact pointMass_mem_familyCuts (Ds := Ds)
        (D := Dsub (G.right e₁)) (Dsub (G.right e₁)).property z
    have hcuts₂ : ∀ z : Sum Ω Y, (D₂.p z : ℝ) ∈ Cuts := by
      intro z
      change ((Dsub (G.right e₂)).val.p z : ℝ) ∈ Cuts
      exact pointMass_mem_familyCuts (Ds := Ds)
        (D := Dsub (G.right e₂)) (Dsub (G.right e₂)).property z
    have hmain :=
      dinurSteurer_thresholdSlice_firstUnion_prob_ge_of_coverage
        F' σ' hlam hcoverage (G.right e₁) (G.right e₂)
          hcuts₁ hcuts₂ h0cut h1cut hCuts01 Q N
    have hM0nonneg : 0 ≤ M₀ := by
      dsimp [M₀]
      apply Finset.sum_nonneg
      intro z _hz
      by_cases hQ : Q z
      · have hmin : 0 ≤ min
            ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
            ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2) :=
          le_min (sq_nonneg _) (sq_nonneg _)
        simpa [hQ] using
          (mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) hmin)
      · simp [hQ]
    have hM0le : M₀ ≤ lam := by
      have hpoint : ∀ z : Sum Ω Y,
          (F'.ρ.p z : ℝ) *
              ((if Q z then (1 : ℝ) else 0) *
                min ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
                  ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2)) ≤
            (F'.ρ.p z : ℝ) *
              (F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2 := by
        intro z
        by_cases hQ : Q z
        · have hmin := min_le_left
              ((F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2)
              ((F'.f (G.right e₂) (σ' z (G.right e₂)) z) ^ 2)
          simpa [hQ] using
            (mul_le_mul_of_nonneg_left hmin
              (NNReal.coe_nonneg (F'.ρ.p z)))
        · have hright : 0 ≤ (F'.ρ.p z : ℝ) *
              (F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2 :=
            mul_nonneg (NNReal.coe_nonneg (F'.ρ.p z)) (sq_nonneg _)
          simpa [hQ] using hright
      calc
        M₀ ≤ ∑ z, (F'.ρ.p z : ℝ) *
            (F'.f (G.right e₁) (σ' z (G.right e₁)) z) ^ 2 := by
          dsimp [M₀]
          exact Finset.sum_le_sum (fun z _hz => by simpa [Q] using hpoint z)
        _ = lam := hcoverage (G.right e₁)
    have hγ0' : 0 ≤ γ := by
      dsimp [γ]
      have hdiv : M₀ / lam ≤ 1 := by
        apply (div_le_iff₀ hlam).2
        simpa only [one_mul] using hM0le
      linarith
    have hγ1' : γ ≤ 1 := by
      dsimp [γ]
      have hdiv : 0 ≤ M₀ / lam := div_nonneg hM0nonneg hlam.le
      linarith
    have hmain' :
        (FDist.iid ν N).prob
            (dinurSteurer_firstUnionEvent D₁ D₂ H) ≥
          ((1 - γ) / (1 + γ)) *
            (1 - (1 - ν.prob U) ^ N) := by
      simpa [ν, D, D₁, D₂, Q, H, U, M₀, γ] using hmain
    have hcuts₁' : ∀ z : Sum Ω Y, (D₁.p z : ℝ) ∈ Cuts := by
      exact fun z => pointMass_mem_familyCuts (Ds := Ds)
        (D := Dsub (G.right e₁)) (Dsub (G.right e₁)).property z
    have hunion : 1 / (Fintype.card (Sum Ω Y) : ℝ) ≤ ν.prob U := by
      dsimp [ν, U]
      exact histTrial_union_prob_ge D₁ D₂ hcuts₁' h0cut h1cut hCuts01
    have hU0 : 0 ≤ ν.prob U := ν.prob_nonneg U
    have hU1 : ν.prob U ≤ 1 := ν.prob_le_one U
    have hpow :
        (1 - ν.prob U) ^ N ≤
          (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N := by
      apply pow_le_pow_left₀
      · linarith
      · linarith [hunion]
    have hsuccess :
        1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N ≤
          1 - (1 - ν.prob U) ^ N := by
      linarith
    have hratio0 : 0 ≤ (1 - γ) / (1 + γ) := by
      apply div_nonneg
      · linarith
      · linarith
    have hseed :
        ρseed.prob (fun r => Event (x, (e₁, (e₂, r)))) =
          (FDist.iid ν N).prob
            (dinurSteurer_firstUnionEvent D₁ D₂ H) := by
      have heq :=
        histSeedDist_prob_trials_event (N := N) Ds ν
          (fun trials => dinurSteurer_firstUnionEvent D₁ D₂ H trials)
      calc
        ρseed.prob (fun r => Event (x, (e₁, (e₂, r)))) =
            ρseed.prob
              (fun r => dinurSteurer_firstUnionEvent D₁ D₂ H r.1) := by
                apply FDist.prob_congr
                intro r
                simp [Event, Dsub, D₁, D₂, H, Hxy, Qxy]
        _ = (FDist.iid ν N).prob
            (dinurSteurer_firstUnionEvent D₁ D₂ H) := by
              simpa [ρseed] using heq
    calc
      ρseed.prob (fun r => Event (x, (e₁, (e₂, r)))) =
          (FDist.iid ν N).prob
            (dinurSteurer_firstUnionEvent D₁ D₂ H) := hseed
      _ ≥ ((1 - γ) / (1 + γ)) *
            (1 - (1 - ν.prob U) ^ N) := hmain'
      _ ≥ ((1 - γ) / (1 + γ)) *
            (1 - (1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)) ^ N) :=
        mul_le_mul_of_nonneg_left hsuccess hratio0
      _ = ((1 - γxy x e₁ e₂) / (1 + γxy x e₁ e₂)) * s := by
        have hM₀ : M₀ = M x e₁ e₂ := by
          unfold M₀ M
          apply Finset.sum_congr rfl
          intro z _hz
          by_cases hQ : Qxy x e₁ e₂ z
          · simp [Q, hQ]
          · simp [Q, hQ]
        have hγ : γ = γxy x e₁ e₂ := by
          unfold γ γxy
          rw [hM₀]
        rw [hγ]
  have hvalue : collisionValueSq G ≥ (1 - Γ) / (1 + Γ) * s := by
    exact edge_global_firstUnion_collisionValueSq_ge_of_edge_bounds
      G ρseed b Event hGood s hs γxy hγ0 hprob
  calc
    collisionValueSq G ≥ (1 - Γ) / (1 + Γ) * s := hvalue
    _ ≥ L / (2 - L) * s := mul_le_mul_of_nonneg_right hratio hs

/-- Lemma 4.4 for hidden-edge games: letting the number of trials tend to infinity,
`‖G‖² ≥ ψ N / (2 - ψ N)` with `ψ = 1 - √(1 - ρ²)` and `N` the squared norm. -/
theorem edge_vector_equalized_correlatedSampling_collisionValueSq_ge
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty Ω]
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a')
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgeom : edgeVectorCollisionSquareFor G F =
      ρ * edgeVectorNormSq G F)
    (σ₀ : Y → B)
    (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y =
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) :
    collisionValueSq G ≥
      ((1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F) /
        (2 - (1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F) := by
  classical
  let q : ℝ := 1 - 1 / (Fintype.card (Sum Ω Y) : ℝ)
  let K : ℝ :=
    ((1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F) /
      (2 - (1 - Real.sqrt (1 - ρ ^ 2)) * edgeVectorNormSq G F)
  have hcard0 : 0 < (Fintype.card (Sum Ω Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcard1 : (1 : ℝ) ≤ (Fintype.card (Sum Ω Y) : ℝ) := by
    have hcard1_nat : 1 ≤ Fintype.card (Sum Ω Y) :=
      Nat.succ_le_iff.mpr Fintype.card_pos
    exact_mod_cast hcard1_nat
  have hinv : 1 / (Fintype.card (Sum Ω Y) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hcard0).2
    nlinarith
  have hq0 : 0 ≤ q := by
    dsimp [q]
    linarith
  have hq1 : q < 1 := by
    dsimp [q]
    have hinvpos : 0 < 1 / (Fintype.card (Sum Ω Y) : ℝ) := by
      positivity
    linarith
  have hfinite : ∀ N : ℕ,
      K * (1 - q ^ N) ≤ collisionValueSq G := by
    intro N
    have hN :=
      edge_vector_equalized_correlatedSampling_endpoint_ge
        G F σ hproj hsupp hρ0 hgeom σ₀ c hc hcdef N
    simpa [K, q] using hN
  have hpow_tendsto :
      Filter.Tendsto (fun N : ℕ => q ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hfactor_tendsto :
      Filter.Tendsto (fun N : ℕ => K * (1 - q ^ N))
        Filter.atTop (nhds K) := by
    have hsub :
        Filter.Tendsto (fun N : ℕ => (1 : ℝ) - q ^ N)
          Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub hpow_tendsto)
    simpa using hsub.const_mul K
  exact le_of_tendsto' hfactor_tendsto hfinite

/-- The correlated-sampling bound for hidden-edge games in the paper's `φ` form: a vector
assignment supported on `σ`, with collision ratio `ρ ∈ [0, 1]` and squared norm at most `1`, has
edge collision square at most `φ(‖G‖²) = 2‖G‖ / (1 + ‖G‖²)`. -/
theorem edge_vectorCollisionSquareFor_le_phi_collisionValueSq
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty Ω]
    (G : EdgeGame X Y A B E)
    (F : VectorAssignment Y B Ω)
    (σ : Ω → Y → B)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a')
    (hsupp : ∀ z y b, F.f y b z ≠ 0 → b = σ z y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hgeom : edgeVectorCollisionSquareFor G F =
      ρ * edgeVectorNormSq G F)
    (hnorm : edgeVectorNormSq G F ≤ 1)
    (σ₀ : Y → B) (c : Y → ℝ) (hc : ∀ y, c y ≤ 1)
    (hcdef : ∀ y, c y =
      ∑ ω, (F.ρ.p ω : ℝ) * (F.f y (σ ω y) ω) ^ 2) :
    edgeVectorCollisionSquareFor G F ≤
      2 * Real.sqrt (collisionValueSq G) /
        (1 + collisionValueSq G) := by
  classical
  have hN0 : 0 ≤ edgeVectorNormSq G F := by
    unfold edgeVectorNormSq
    positivity
  have hsquare : ∀ b : Y → B, collisionSquareFor G b ≤ 1 := by
    intro b
    have hpoint : ∀ x : X,
        ∑ a, collisionMass G b x a ^ 2 ≤ 1 := by
      intro x
      have hsum0 : 0 ≤ ∑ a, collisionMass G b x a := by
        exact Finset.sum_nonneg (fun a _ => FDist.prob_nonneg _ _)
      calc
        ∑ a, collisionMass G b x a ^ 2 ≤
            (∑ a, collisionMass G b x a) ^ 2 := by
          simpa [pow_two] using
            (Finset.sum_sq_le_sq_sum_of_nonneg
              (s := (Finset.univ : Finset A))
              (f := fun a => collisionMass G b x a)
              (fun a _ => FDist.prob_nonneg _ _))
        _ ≤ 1 := by
          simpa only [one_pow] using
            (sq_le_sq₀ hsum0 (by norm_num)).2
              (collisionMass_sum_le_one G hproj b x)
    unfold collisionSquareFor
    calc
      ∑ x, ((G.q.map G.left).p x : ℝ) *
          ∑ a, collisionMass G b x a ^ 2 ≤
          ∑ x, ((G.q.map G.left).p x : ℝ) * 1 := by
            apply Finset.sum_le_sum
            intro x _hx
            exact mul_le_mul_of_nonneg_left (hpoint x) (NNReal.coe_nonneg _)
      _ = 1 := by
            simp only [mul_one]
            exact_mod_cast (G.q.map G.left).mass_one
  have hδ0 : 0 ≤ collisionValueSq G := by
    let b : Y → B := fun _ => Classical.choice (inferInstance : Nonempty B)
    have hsq0 : 0 ≤ collisionSquareFor G b := by
      unfold collisionSquareFor
      apply Finset.sum_nonneg
      intro x _hx
      exact mul_nonneg (NNReal.coe_nonneg _)
        (Finset.sum_nonneg (fun a _ => sq_nonneg _))
    unfold collisionValueSq
    exact le_trans hsq0
      (Finset.le_max' _ _
        (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))
  have hδ1 : collisionValueSq G ≤ 1 := by
    unfold collisionValueSq
    apply Finset.max'_le
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    exact hsquare b
  have hendpoint :=
    edge_vector_equalized_correlatedSampling_collisionValueSq_ge
      G F σ hproj hsupp hρ0 hgeom σ₀ c hc hcdef
  calc
    edgeVectorCollisionSquareFor G F = ρ * edgeVectorNormSq G F := hgeom
    _ ≤ 2 * Real.sqrt (collisionValueSq G) /
        (1 + collisionValueSq G) :=
      dinurSteurer_collision_endpoint_le_phi hρ0 hρ1 hN0 hnorm hδ0 hδ1 hendpoint


end Edge

end

end Games.DinurSteurer
