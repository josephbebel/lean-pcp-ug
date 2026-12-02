import Games.DinurSteurer.Edge.Relaxation

/-!
# The Dinur–Steurer tensor bound for hidden-edge games

This file proves Theorem 1.8 of Dinur–Steurer, *Analytical approach to parallel repetition*
(arXiv:1305.1979), for hidden-edge games (`EdgeGame`): the verifier samples a hidden edge `e`,
sends the questions `left e` and `right e`, and accepts by an arbitrary predicate on `e` and the
two answers.  It adapts the two steps used for projection games in
`Games.DinurSteurer.CorrelatedSampling`, the vector assignment induced by the second game and the
determinization of its slices (Lemma 4.1), to this model; rejection is kept inside the
edge-conditioned collision mass throughout.  The main result is
`collisionValueSq_tensor_le_phi`: `‖G ⊗ H‖² ≤ φ(‖G‖²) · ‖H‖²` with `φ(x) = 2√x / (1 + x)`.
-/

namespace Games.DinurSteurer

open scoped BigOperators

noncomputable section

namespace Edge
open Probability

open Games.DinurSteurer.Relaxation
open FDist.CorrProtocolApprox

/-- The vector assignment of the first game induced by the second game `H` and a kernel `κ` has
squared norm at most `‖H‖²`, the squared collision value of `H`. -/

theorem edgeTensorProjectedVectorNormSq_le_collisionValueSq
    {X₁ Y₁ A₁ B₁ E₁ X₂ Y₂ A₂ B₂ E₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁] [Fintype E₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂] [Fintype E₂]
    [Nonempty A₂] [Nonempty B₂]
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (hproj : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a') :
    edgeVectorNormSq G (edgeTensorProjectedVectorAssignment H κ hproj) ≤
      collisionValueSq H := by
  classical
  unfold edgeVectorNormSq
  calc
    ∑ y₁, ((G.q.map G.right).p y₁ : ℝ) *
        ∑ ω, ((edgeTensorProjectedVectorAssignment H κ hproj).ρ.p ω : ℝ) *
          (∑ b₁, (edgeTensorProjectedVectorAssignment H κ hproj).f y₁ b₁ ω)^2 =
      ∑ y₁, ((G.q.map G.right).p y₁ : ℝ) *
        edgeTensorProjectedVectorNorm H κ y₁ := by
          apply Finset.sum_congr rfl
          intro y₁ _hy₁
          rfl
    _ = ∑ y₁, ((G.q.map G.right).p y₁ : ℝ) *
        randomizedCollisionSquareFor H
          (edgeTensorSecondMarginal κ y₁) := by
          apply Finset.sum_congr rfl
          intro y₁ _hy₁
          rw [edgeTensorProjectedVectorNorm_eq_randomizedCollisionSquare]
    _ ≤ ∑ y₁, ((G.q.map G.right).p y₁ : ℝ) *
        collisionValueSq H := by
          apply Finset.sum_le_sum
          intro y₁ _hy₁
          exact mul_le_mul_of_nonneg_left
            (randomizedCollisionSquareFor_le_collisionValueSq H
              (edgeTensorSecondMarginal κ y₁))
            (NNReal.coe_nonneg _)
    _ = collisionValueSq H := by
          rw [← Finset.sum_mul]
          have hmass : ∑ y₁, ((G.q.map G.right).p y₁ : ℝ) = 1 := by
            exact_mod_cast (G.q.map G.right).mass_one
          rw [hmass]
          ring

/-- Averaging over the random labels of slice determinization gives back the edge-conditioned
collision mass of the original slice. -/

theorem edge_vectorSliceDeterminization_mass
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq Y] [DecidableEq B]
    (G : EdgeGame X Y A B E) (F : VectorAssignment Y B Ω)
    (x : X) (a : A) (ω : Ω) :
    ∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          edgeVectorCollisionMass G
            (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ) =
      edgeVectorCollisionMass G F x a ω := by
  classical
  have hlabel : ∀ (y : Y) (b : B),
      (∑ b', F.f y b' ω) *
          (dinurSteurer_vectorSliceLabelDist F ω y).p b =
        F.f y b ω := by
    intro y b
    let s : ℝ := ∑ b', F.f y b' ω
    by_cases hs : s = 0
    · have hsum0 : (∑ b', F.f y b' ω) = 0 := by
        simpa [s] using hs
      have hle : F.f y b ω ≤ ∑ b', F.f y b' ω :=
        Finset.single_le_sum
          (fun b' _hb' => F.nonneg y b' ω) (Finset.mem_univ b)
      have hb0 : F.f y b ω = 0 := by
        apply le_antisymm
        · simpa [hsum0] using hle
        · exact F.nonneg y b ω
      change s * (dinurSteurer_vectorSliceLabelDist F ω y).p b = _
      rw [hs, hb0]
      norm_num
    · have hspos : 0 < s := by
        dsimp [s]
        exact lt_of_le_of_ne
          (Finset.sum_nonneg (fun b' _hb' => F.nonneg y b' ω)) (Ne.symm hs)
      change s * (dinurSteurer_vectorSliceLabelDist F ω y).p b = _
      simp [dinurSteurer_vectorSliceLabelDist, hs, s]
      rw [max_eq_left (div_nonneg (F.nonneg y b ω)
        (le_of_lt hspos))]
      field_simp
      ring
  have hmass : ∀ (y : Y) (b : B),
      ∑ σ : Y → B,
          ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            ((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) =
        F.f y b ω := by
    intro y b
    calc
      _ = ∑ σ : Y → B,
        (∑ b', F.f y b' ω) *
          (((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (if σ y = b then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro σ _hσ
          ring
      _ = (∑ b', F.f y b' ω) *
          ∑ σ : Y → B,
            ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
              (if σ y = b then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
      _ = F.f y b ω := by
          rw [dinurSteurer_vectorSliceLabelDist_fiber]
          exact hlabel y b
  have hinner : ∀ (e : E) (y : Y) (b : B),
      ∑ σ : Y → B,
          ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (((∑ b', F.f y b' ω) *
              (if σ y = b then (1 : ℝ) else 0)) *
              (if G.accept e a b then (1 : ℝ) else 0)) =
        F.f y b ω * (if G.accept e a b then 1 else 0) := by
    intro e y b
    let p : (Y → B) → ℝ :=
      fun σ => ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ)
    let s : ℝ := ∑ b', F.f y b' ω
    let i : (Y → B) → ℝ := fun σ => if σ y = b then 1 else 0
    let j : ℝ := if G.accept e a b then 1 else 0
    have hmass' : ∑ σ, p σ * (s * i σ) = F.f y b ω := by
      simpa [p, s, i] using hmass y b
    have h := congrArg (fun z : ℝ => z * j) hmass'
    calc
      ∑ σ, p σ * ((s * i σ) * j) =
          ∑ σ, (p σ * (s * i σ)) * j := by
            apply Finset.sum_congr rfl
            intro σ _hσ
            ring
      _ = (∑ σ, p σ * (s * i σ)) * j := by
            symm
            exact Finset.sum_mul (Finset.univ : Finset (Y → B))
              (fun σ => p σ * (s * i σ)) j
      _ = F.f y b ω * j := h
      _ = F.f y b ω * (if G.accept e a b then 1 else 0) := by rfl
  unfold edgeVectorCollisionMass
  simp_rw [dinurSteurer_determinizedVectorAssignment]
  calc
    (∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          ∑ e, ((edgeConditional G x).p e : ℝ) *
            ∑ b, ((∑ b', F.f (G.right e) b' ω) *
              (if σ (G.right e) = b then 1 else 0)) *
              (if G.accept e a b then 1 else 0)) =
      ∑ e, ((edgeConditional G x).p e : ℝ) *
        ∑ b, ∑ σ : Y → B,
          ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (((∑ b', F.f (G.right e) b' ω) *
              (if σ (G.right e) = b then 1 else 0)) *
              (if G.accept e a b then 1 else 0)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro e _he
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _hb
            apply Finset.sum_congr rfl
            intro σ _hσ
            ring
    _ = ∑ e, ((edgeConditional G x).p e : ℝ) *
        ∑ b, F.f (G.right e) b ω *
          (if G.accept e a b then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro e _he
            apply congrArg (fun z : ℝ => ((edgeConditional G x).p e : ℝ) * z)
            apply Finset.sum_congr rfl
            intro b _hb
            rw [hinner e (G.right e) b]
    _ = edgeVectorCollisionMass G F x a ω := by
            rfl

/-- Determinization preserves the squared norm `edgeVectorNormSq`. -/

theorem edge_determinized_vectorNormSq_eq_vectorNormSq
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq Y] [DecidableEq B]
    (G : EdgeGame X Y A B E) (F : VectorAssignment Y B Ω) :
    edgeVectorNormSq G (dinurSteurer_determinizedVectorAssignment F) =
      edgeVectorNormSq G F := by
  classical
  unfold edgeVectorNormSq
  apply Finset.sum_congr rfl
  intro y _hy
  rw [dinurSteurer_determinized_coverage_eq]

/-- Slice determinization does not decrease the edge collision square (by Jensen's inequality), as
in Lemma 4.1. -/

theorem edge_vectorSliceDeterminization_collisionSquare_ge
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty Y] [Nonempty B] [DecidableEq Y] [DecidableEq B]
    (G : EdgeGame X Y A B E) (F : VectorAssignment Y B Ω) :
    edgeVectorCollisionSquareFor G F ≤
      edgeVectorCollisionSquareFor G
        (dinurSteurer_determinizedVectorAssignment F) := by
  classical
  have hjensen : ∀ (x : X) (a : A) (ω : Ω),
      (∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          edgeVectorCollisionMass G
            (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ)) ^ 2 ≤
      ∑ σ : Y → B,
        ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (edgeVectorCollisionMass G
            (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ)) ^ 2 := by
    intro x a ω
    exact DinurSteurer.weighted_average_sq_le_weighted_square
      (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y))
      (fun σ : Y → B =>
        edgeVectorCollisionMass G
          (dinurSteurer_determinizedVectorAssignment F)
          x a (ω, σ))
  unfold edgeVectorCollisionSquareFor
  simp only [Fintype.sum_prod_type]
  change
    (∑ x, ((G.q.map G.left).p x : ℝ) *
      ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
        (edgeVectorCollisionMass G F x a ω) ^ 2) ≤
    ∑ x, ((G.q.map G.left).p x : ℝ) *
      ∑ a, ∑ ω, ∑ σ : Y → B,
        ((F.ρ.p ω) *
          (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
          (edgeVectorCollisionMass G
            (dinurSteurer_determinizedVectorAssignment F)
            x a (ω, σ)) ^ 2
  refine Finset.sum_le_sum ?_
  intro x _hx
  apply mul_le_mul_of_nonneg_left
  · refine Finset.sum_le_sum ?_
    intro a _ha
    refine Finset.sum_le_sum ?_
    intro ω _hω
    calc
      (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2 =
        (F.ρ.p ω : ℝ) *
          (∑ σ : Y → B,
            ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
              edgeVectorCollisionMass G
                (dinurSteurer_determinizedVectorAssignment F)
                x a (ω, σ)) ^ 2 := by
                  rw [← edge_vectorSliceDeterminization_mass G F x a ω]
      _ ≤ (F.ρ.p ω : ℝ) *
          ∑ σ : Y → B,
            ((FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
              (edgeVectorCollisionMass G
                (dinurSteurer_determinizedVectorAssignment F)
                x a (ω, σ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hjensen x a ω) (NNReal.coe_nonneg _)
      _ = ∑ σ : Y → B,
          ((F.ρ.p ω : ℝ) *
            (FDist.pi (fun y => dinurSteurer_vectorSliceLabelDist F ω y)).p σ : ℝ) *
            (edgeVectorCollisionMass G
              (dinurSteurer_determinizedVectorAssignment F)
              x a (ω, σ)) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro σ _hσ
            ring
  · exact NNReal.coe_nonneg _

/-- Scaling the assignment by `r` scales the edge collision square by `r²`. -/

theorem edge_vectorCollisionSquareFor_scaled
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty Y]
    (G : EdgeGame X Y A B E) (F : VectorAssignment Y B Ω)
    (r : ℝ) (hr0 : 0 ≤ r)
    (hrnorm : ∀ y, r ^ 2 *
      (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) ≤ 1) :
    edgeVectorCollisionSquareFor G
        (dinurSteurer_scaledVectorAssignment F r hr0 hrnorm) =
      r ^ 2 * edgeVectorCollisionSquareFor G F := by
  classical
  have hmass : ∀ x a ω,
      edgeVectorCollisionMass G
          (dinurSteurer_scaledVectorAssignment F r hr0 hrnorm) x a ω =
        r * edgeVectorCollisionMass G F x a ω := by
    intro x a ω
    simp only [edgeVectorCollisionMass, dinurSteurer_scaledVectorAssignment]
    calc
      (∑ e, ((edgeConditional G x).p e : ℝ) *
          ∑ b, (r * F.f (G.right e) b ω) *
            (if G.accept e a b then 1 else 0)) =
        ∑ e, ((edgeConditional G x).p e : ℝ) *
          (r * ∑ b, F.f (G.right e) b ω *
            (if G.accept e a b then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro e _he
              apply congrArg (fun z : ℝ =>
                ((edgeConditional G x).p e : ℝ) * z)
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _hb
              ring
      _ = r * (∑ e, ((edgeConditional G x).p e : ℝ) *
          ∑ b, F.f (G.right e) b ω *
            (if G.accept e a b then 1 else 0)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro e _he
              ring
  unfold edgeVectorCollisionSquareFor
  simp_rw [hmass]
  simp only [dinurSteurer_scaledVectorAssignment]
  calc
    ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (r * edgeVectorCollisionMass G F x a ω) ^ 2 =
      ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ a, ∑ ω, r ^ 2 *
          ((F.ρ.p ω : ℝ) * (edgeVectorCollisionMass G F x a ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _hx
            congr 1
            apply Finset.sum_congr rfl
            intro a _ha
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
    _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ a, r ^ 2 * ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x _hx
            congr 1
            apply Finset.sum_congr rfl
            intro a _ha
            rw [Finset.mul_sum]
    _ = ∑ x, ((G.q.map G.left).p x : ℝ) *
        (r ^ 2 * ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _hx
            congr 1
            rw [Finset.mul_sum]
    _ = ∑ x, r ^ 2 * (((G.q.map G.left).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _hx
            ring
    _ = r ^ 2 * ∑ x, ((G.q.map G.left).p x : ℝ) *
        ∑ a, ∑ ω, (F.ρ.p ω : ℝ) *
          (edgeVectorCollisionMass G F x a ω) ^ 2 := by
            rw [Finset.mul_sum]

/-- Scaling the assignment by `r` scales the squared norm `edgeVectorNormSq` by `r²`. -/

theorem edge_vectorNormSq_scaled
    {X Y A B E Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype Ω]
    [Nonempty Y]
    (G : EdgeGame X Y A B E) (F : VectorAssignment Y B Ω)
    (r : ℝ) (hr0 : 0 ≤ r)
    (hrnorm : ∀ y, r ^ 2 *
      (∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) ≤ 1) :
    edgeVectorNormSq G
        (dinurSteurer_scaledVectorAssignment F r hr0 hrnorm) =
      r ^ 2 * edgeVectorNormSq G F := by
  classical
  unfold edgeVectorNormSq
  simp only [dinurSteurer_scaledVectorAssignment]
  have hsum : ∀ y ω, ∑ b, r * F.f y b ω =
      r * ∑ b, F.f y b ω := by
    intro y ω
    rw [Finset.mul_sum]
  calc
    ∑ y, ((G.q.map G.right).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, r * F.f y b ω) ^ 2 =
      ∑ y, ((G.q.map G.right).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (r * ∑ b, F.f y b ω) ^ 2 := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            apply Finset.sum_congr rfl
            intro ω _hω
            rw [hsum]
    _ = ∑ y, ((G.q.map G.right).p y : ℝ) *
        ∑ ω, r ^ 2 * ((F.ρ.p ω : ℝ) *
          (∑ b, F.f y b ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            apply Finset.sum_congr rfl
            intro ω _hω
            ring
    _ = ∑ y, ((G.q.map G.right).p y : ℝ) *
        (r ^ 2 * ∑ ω, (F.ρ.p ω : ℝ) *
          (∑ b, F.f y b ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro y _hy
            congr 1
            rw [Finset.mul_sum]
    _ = ∑ y, r ^ 2 * (((G.q.map G.right).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2) := by
            apply Finset.sum_congr rfl
            intro y _hy
            ring
    _ = r ^ 2 * ∑ y, ((G.q.map G.right).p y : ℝ) *
        ∑ ω, (F.ρ.p ω : ℝ) * (∑ b, F.f y b ω) ^ 2 := by
            rw [Finset.mul_sum]

/-- The tensor `φ` bound for hidden-edge games with the projection property: for every kernel `κ`
on the right questions of `G ⊗ H`, its tensor collision square is at most
`φ(‖G‖²) · ‖H‖²`. -/

theorem edgeTensorCollisionSquareFor_le_phi_collisionValueSq
    {X₁ Y₁ A₁ B₁ E₁ X₂ Y₂ A₂ B₂ E₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁] [Fintype E₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂] [Fintype E₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
    [Nonempty X₂] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq Y₁] [DecidableEq B₁]
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (κ : (Y₁ × Y₂) → FDist (B₁ × B₂))
    (hprojG : ∀ (e : E₁) (b : B₁) (a a' : A₁),
      G.accept e a b → G.accept e a' b → a = a')
    (hprojH : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a') :
    edgeTensorCollisionSquareFor G H κ ≤
      (2 * Real.sqrt (collisionValueSq G) /
        (1 + collisionValueSq G)) * collisionValueSq H := by
  classical
  let δ₂ : ℝ := collisionValueSq H
  let F₀ : VectorAssignment Y₁ B₁ (X₂ × A₂) :=
    edgeTensorProjectedVectorAssignment H κ hprojH
  let F₁ : VectorAssignment Y₁ B₁ ((X₂ × A₂) × (Y₁ → B₁)) :=
    dinurSteurer_determinizedVectorAssignment F₀
  let σ₁ : ((X₂ × A₂) × (Y₁ → B₁)) → Y₁ → B₁ :=
    fun z y => z.2 y
  have hδ₂0 : 0 ≤ δ₂ := by
    dsimp [δ₂]
    exact le_trans (sq_nonneg H.value)
      (value_collision_comparison H hprojH).1
  have hcoverage₀ : ∀ y : Y₁,
      ∑ ω, (F₀.ρ.p ω : ℝ) * (∑ b, F₀.f y b ω) ^ 2 ≤ δ₂ := by
    intro y
    change edgeTensorProjectedVectorNorm H κ y ≤ δ₂
    rw [edgeTensorProjectedVectorNorm_eq_randomizedCollisionSquare]
    exact randomizedCollisionSquareFor_le_collisionValueSq H
      (edgeTensorSecondMarginal κ y)
  have hnorm₀bound : edgeVectorNormSq G F₀ ≤ δ₂ := by
    simpa [F₀, δ₂] using
      (edgeTensorProjectedVectorNormSq_le_collisionValueSq G H κ hprojH)
  have hnorm₀nonneg : 0 ≤ edgeVectorNormSq G F₀ := by
    unfold edgeVectorNormSq
    positivity
  have hcollision₀le : edgeVectorCollisionSquareFor G F₀ ≤
      edgeVectorNormSq G F₀ :=
    edgeVectorCollisionSquareFor_le_edgeVectorNormSq G F₀ hprojG
  have htensor : edgeTensorCollisionSquareFor G H κ =
      edgeVectorCollisionSquareFor G F₀ := by
    simpa [F₀] using
      (edgeVectorCollisionSquareFor_edgeTensorProjectedVectorAssignment_eq_edgeTensorCollisionSquareFor
        G H κ hprojH).symm
  have hcollision₀leδ₂ : edgeVectorCollisionSquareFor G F₀ ≤ δ₂ := by
    calc
      edgeVectorCollisionSquareFor G F₀ ≤ edgeVectorNormSq G F₀ := hcollision₀le
      _ ≤ δ₂ := hnorm₀bound
  by_cases hδ₂zero : δ₂ = 0
  · calc
      edgeTensorCollisionSquareFor G H κ = edgeVectorCollisionSquareFor G F₀ := htensor
      _ ≤ 0 := by simpa [hδ₂zero] using hcollision₀leδ₂
      _ = (2 * Real.sqrt (collisionValueSq G) /
            (1 + collisionValueSq G)) * collisionValueSq H := by
              simp [δ₂, hδ₂zero]
  · have hδ₂pos : 0 < δ₂ := lt_of_le_of_ne hδ₂0 (Ne.symm hδ₂zero)
    let r₂ : ℝ := 1 / Real.sqrt δ₂
    have hsqrtδ₂pos : 0 < Real.sqrt δ₂ := Real.sqrt_pos.2 hδ₂pos
    have hr₂0 : 0 ≤ r₂ := by
      dsimp [r₂]
      positivity
    have hr₂sq : r₂ ^ 2 * δ₂ = 1 := by
      dsimp [r₂]
      field_simp [ne_of_gt hsqrtδ₂pos, Real.sq_sqrt hδ₂pos.le]
      exact (Real.sq_sqrt hδ₂pos.le).symm
    have hnorm₁eq : edgeVectorNormSq G F₁ =
        edgeVectorNormSq G F₀ := by
      simpa [F₁] using
        (edge_determinized_vectorNormSq_eq_vectorNormSq G F₀)
    have hnorm₁bound : edgeVectorNormSq G F₁ ≤ δ₂ := by
      rw [hnorm₁eq]
      exact hnorm₀bound
    have hcollision₀le₁' : edgeVectorCollisionSquareFor G F₀ ≤
        edgeVectorCollisionSquareFor G F₁ := by
      simpa [F₁] using
        (edge_vectorSliceDeterminization_collisionSquare_ge G F₀)
    have hsupp₁ : ∀ z y b, F₁.f y b z ≠ 0 → b = σ₁ z y := by
      intro z y b hb
      by_cases hzb : z.2 y = b
      · exact hzb.symm
      · simp [F₁, dinurSteurer_determinizedVectorAssignment, hzb] at hb
    have hsum₁ : ∀ (z : (X₂ × A₂) × (Y₁ → B₁)) (y : Y₁),
        ∑ b, F₁.f y b z = F₁.f y (σ₁ z y) z := by
      intro z y
      apply Finset.sum_eq_single_of_mem (σ₁ z y) (by simp)
      intro b _hb hne
      have hb0 : F₁.f y b z = 0 := by
        by_contra hnonzero
        exact hne (hsupp₁ z y b hnonzero)
      exact hb0
    let c₁ : Y₁ → ℝ := fun y =>
      ∑ z, (F₁.ρ.p z : ℝ) * (F₁.f y (σ₁ z y) z) ^ 2
    have hselected₁ : ∀ y,
        (∑ z, (F₁.ρ.p z : ℝ) * (∑ b, F₁.f y b z) ^ 2) = c₁ y := by
      intro y
      dsimp [c₁]
      apply Finset.sum_congr rfl
      intro z _hz
      rw [hsum₁ z y]
    have hcoverage₁ : ∀ y, c₁ y =
        ∑ ω, (F₀.ρ.p ω : ℝ) * (∑ b, F₀.f y b ω) ^ 2 := by
      intro y
      calc
        c₁ y = ∑ z, (F₁.ρ.p z : ℝ) *
            (∑ b, F₁.f y b z) ^ 2 := (hselected₁ y).symm
        _ = ∑ ω, (F₀.ρ.p ω : ℝ) *
            (∑ b, F₀.f y b ω) ^ 2 := by
              simpa [F₁] using (dinurSteurer_determinized_coverage_eq F₀ y)
    have hc₁ : ∀ y, c₁ y ≤ 1 := by
      intro y
      calc
        c₁ y = ∑ z, (F₁.ρ.p z : ℝ) *
            (∑ b, F₁.f y b z) ^ 2 := (hselected₁ y).symm
        _ ≤ 1 := F₁.normalized y
    have hrnorm : ∀ y,
        r₂ ^ 2 * (∑ z, (F₁.ρ.p z : ℝ) *
          (∑ b, F₁.f y b z) ^ 2) ≤ 1 := by
      intro y
      calc
        r₂ ^ 2 * (∑ z, (F₁.ρ.p z : ℝ) *
            (∑ b, F₁.f y b z) ^ 2) = r₂ ^ 2 * c₁ y := by
              rw [hselected₁ y]
        _ = r₂ ^ 2 * (∑ ω, (F₀.ρ.p ω : ℝ) *
            (∑ b, F₀.f y b ω) ^ 2) := by rw [hcoverage₁ y]
        _ ≤ r₂ ^ 2 * δ₂ := by
              exact mul_le_mul_of_nonneg_left (hcoverage₀ y) (sq_nonneg _)
        _ = 1 := hr₂sq
    let F₂ : VectorAssignment Y₁ B₁ ((X₂ × A₂) × (Y₁ → B₁)) :=
      dinurSteurer_scaledVectorAssignment F₁ r₂ hr₂0 hrnorm
    have hcollision₂scale : edgeVectorCollisionSquareFor G F₂ =
        r₂ ^ 2 * edgeVectorCollisionSquareFor G F₁ := by
      simpa [F₂] using
        (edge_vectorCollisionSquareFor_scaled G F₁ r₂ hr₂0 hrnorm)
    have hnorm₂scale : edgeVectorNormSq G F₂ =
        r₂ ^ 2 * edgeVectorNormSq G F₁ := by
      simpa [F₂] using
        (edge_vectorNormSq_scaled G F₁ r₂ hr₂0 hrnorm)
    have hnorm₂bound : edgeVectorNormSq G F₂ ≤ 1 := by
      calc
        edgeVectorNormSq G F₂ = r₂ ^ 2 * edgeVectorNormSq G F₁ := hnorm₂scale
        _ ≤ r₂ ^ 2 * δ₂ :=
          mul_le_mul_of_nonneg_left hnorm₁bound (sq_nonneg _)
        _ = 1 := hr₂sq
    have hcollision₁nonneg : 0 ≤ edgeVectorCollisionSquareFor G F₁ := by
      unfold edgeVectorCollisionSquareFor
      apply Finset.sum_nonneg
      intro x _hx
      apply mul_nonneg
      · exact NNReal.coe_nonneg _
      · apply Finset.sum_nonneg
        intro a _ha
        apply Finset.sum_nonneg
        intro z _hz
        exact mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
    have hcollision₁le : edgeVectorCollisionSquareFor G F₁ ≤
        edgeVectorNormSq G F₁ :=
      edgeVectorCollisionSquareFor_le_edgeVectorNormSq G F₁ hprojG
    have hnorm₁nonneg : 0 ≤ edgeVectorNormSq G F₁ := by
      rw [hnorm₁eq]
      exact hnorm₀nonneg
    by_cases hnorm₁zero : edgeVectorNormSq G F₁ = 0
    · have hcollision₁zero : edgeVectorCollisionSquareFor G F₁ = 0 := by
        exact le_antisymm (by simpa [hnorm₁zero] using hcollision₁le)
          hcollision₁nonneg
      calc
        edgeTensorCollisionSquareFor G H κ = edgeVectorCollisionSquareFor G F₀ := htensor
        _ ≤ edgeVectorCollisionSquareFor G F₁ := hcollision₀le₁'
        _ = 0 := hcollision₁zero
        _ ≤ (2 * Real.sqrt (collisionValueSq G) /
              (1 + collisionValueSq G)) * collisionValueSq H := by
                have hδ₁0 : 0 ≤ collisionValueSq G := by
                  exact le_trans (sq_nonneg G.value)
                    (value_collision_comparison G hprojG).1
                have hden : 0 < 1 + collisionValueSq G := by
                  linarith
                have hphi0 : 0 ≤
                    2 * Real.sqrt (collisionValueSq G) /
                      (1 + collisionValueSq G) := by
                  exact div_nonneg (by positivity) hden.le
                have hδ₂pos' : 0 < collisionValueSq H := by
                  simpa [δ₂] using hδ₂pos
                exact mul_nonneg hphi0 hδ₂pos'.le
    · have hnorm₁pos : 0 < edgeVectorNormSq G F₁ :=
        lt_of_le_of_ne hnorm₁nonneg (Ne.symm hnorm₁zero)
      let ρ₁ : ℝ :=
        edgeVectorCollisionSquareFor G F₁ / edgeVectorNormSq G F₁
      have hρ₁0 : 0 ≤ ρ₁ := by
        dsimp [ρ₁]
        exact div_nonneg hcollision₁nonneg hnorm₁nonneg
      have hρ₁1 : ρ₁ ≤ 1 := by
        dsimp [ρ₁]
        exact (div_le_iff₀ hnorm₁pos).2 (by simpa using hcollision₁le)
      have hgeom₂ : edgeVectorCollisionSquareFor G F₂ =
          ρ₁ * edgeVectorNormSq G F₂ := by
        have hgeom₁ : edgeVectorCollisionSquareFor G F₁ =
            ρ₁ * edgeVectorNormSq G F₁ := by
          dsimp [ρ₁]
          field_simp [ne_of_gt hnorm₁pos]
        calc
          edgeVectorCollisionSquareFor G F₂ =
              r₂ ^ 2 * edgeVectorCollisionSquareFor G F₁ := hcollision₂scale
          _ = r₂ ^ 2 * (ρ₁ * edgeVectorNormSq G F₁) := by
                rw [hgeom₁]
          _ = ρ₁ * (r₂ ^ 2 * edgeVectorNormSq G F₁) := by ring
          _ = ρ₁ * edgeVectorNormSq G F₂ := by
                rw [hnorm₂scale]
      let σ₂ : ((X₂ × A₂) × (Y₁ → B₁)) → Y₁ → B₁ :=
        fun z y => z.2 y
      have hsupp₂ : ∀ z y b, F₂.f y b z ≠ 0 → b = σ₂ z y := by
        intro z y b hb
        by_cases hzb : z.2 y = b
        · exact hzb.symm
        · have hF₁ : F₁.f y b z ≠ 0 := by
            intro hzero
            apply hb
            change r₂ * F₁.f y b z = 0
            rw [hzero, mul_zero]
          exact hsupp₁ z y b hF₁
      have hsum₂ : ∀ (z : (X₂ × A₂) × (Y₁ → B₁)) (y : Y₁),
          ∑ b, F₂.f y b z = F₂.f y (σ₂ z y) z := by
        intro z y
        apply Finset.sum_eq_single_of_mem (σ₂ z y) (by simp)
        intro b _hb hne
        have hb0 : F₂.f y b z = 0 := by
          by_contra hnonzero
          exact hne (hsupp₂ z y b hnonzero)
        exact hb0
      let c₂ : Y₁ → ℝ := fun y =>
        ∑ z, (F₂.ρ.p z : ℝ) * (F₂.f y (σ₂ z y) z) ^ 2
      have hc₂ : ∀ y, c₂ y ≤ 1 := by
        intro y
        calc
          c₂ y = ∑ z, (F₂.ρ.p z : ℝ) *
              (∑ b, F₂.f y b z) ^ 2 := by
                dsimp [c₂]
                apply Finset.sum_congr rfl
                intro z _hz
                rw [hsum₂ z y]
          _ ≤ 1 := F₂.normalized y
      have hcdef₂ : ∀ y, c₂ y =
          ∑ ω, (F₂.ρ.p ω : ℝ) * (F₂.f y (σ₂ ω y) ω) ^ 2 := by
        intro y
        rfl
      let σ₀ : Y₁ → B₁ := fun _ =>
        Classical.choice (inferInstance : Nonempty B₁)
      have hendpoint₂ :=
        edge_vectorCollisionSquareFor_le_phi_collisionValueSq
          G F₂ σ₂ hprojG hsupp₂ hρ₁0 hρ₁1 hgeom₂ hnorm₂bound
            σ₀ c₂ hc₂ hcdef₂
      have hundo : collisionValueSq H *
          edgeVectorCollisionSquareFor G F₂ =
          edgeVectorCollisionSquareFor G F₁ := by
        calc
          collisionValueSq H * edgeVectorCollisionSquareFor G F₂ =
              δ₂ * edgeVectorCollisionSquareFor G F₂ := by rfl
          _ = δ₂ * (r₂ ^ 2 * edgeVectorCollisionSquareFor G F₁) := by
                rw [hcollision₂scale]
          _ = (r₂ ^ 2 * δ₂) * edgeVectorCollisionSquareFor G F₁ := by ring
          _ = edgeVectorCollisionSquareFor G F₁ := by rw [hr₂sq, one_mul]
      have hcollision₁bound : edgeVectorCollisionSquareFor G F₁ ≤
          (2 * Real.sqrt (collisionValueSq G) /
            (1 + collisionValueSq G)) * collisionValueSq H := by
        calc
          edgeVectorCollisionSquareFor G F₁ =
              collisionValueSq H * edgeVectorCollisionSquareFor G F₂ :=
            hundo.symm
          _ ≤ collisionValueSq H *
              (2 * Real.sqrt (collisionValueSq G) /
                (1 + collisionValueSq G)) := by
            exact mul_le_mul_of_nonneg_left hendpoint₂ hδ₂pos.le
          _ = (2 * Real.sqrt (collisionValueSq G) /
              (1 + collisionValueSq G)) * collisionValueSq H := by
                dsimp [δ₂] at hδ₂pos ⊢
                ring
      calc
        edgeTensorCollisionSquareFor G H κ =
            edgeVectorCollisionSquareFor G F₀ := htensor
        _ ≤ edgeVectorCollisionSquareFor G F₁ := hcollision₀le₁'
        _ ≤ (2 * Real.sqrt (collisionValueSq G) /
              (1 + collisionValueSq G)) * collisionValueSq H :=
          hcollision₁bound

/-- The randomized collision mass of a kernel of point masses is the collision mass of the
corresponding deterministic assignment. -/

theorem randomizedCollisionMass_pure
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty B]
    (G : EdgeGame X Y A B E) (b : Y → B) (x : X) (a : A) :
    randomizedCollisionMass G (fun y => FDist.pure (b y)) x a =
      collisionMass G b x a := by
  classical
  unfold randomizedCollisionMass collisionMass
  unfold FDist.prob FDist.probNNReal
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro e _he
  rw [Finset.sum_eq_single (b (G.right e))]
  · by_cases hacc : G.accept e a (b (G.right e)) <;>
      simp [hacc]
  · intro b' _hb' hne
    rw [FDist.pure_apply_ne hne]
    simp
  · intro hmem
    simp at hmem

theorem randomizedCollisionSquareFor_pure
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty B]
    (G : EdgeGame X Y A B E) (b : Y → B) :
    randomizedCollisionSquareFor G (fun y => FDist.pure (b y)) =
      collisionSquareFor G b := by
  classical
  unfold randomizedCollisionSquareFor collisionSquareFor
  apply Finset.sum_congr rfl
  intro x _hx
  congr 1
  apply Finset.sum_congr rfl
  intro a _ha
  rw [randomizedCollisionMass_pure]

/-- **Theorem 1.8 of Dinur–Steurer, for hidden-edge games.** If `G` and `H` have the projection
property (for each edge and right answer at most one left answer is accepted), then
`‖G ⊗ H‖² ≤ φ(‖G‖²) · ‖H‖²`.  It follows from
`edgeTensorCollisionSquareFor_le_phi_collisionValueSq` by maximizing over deterministic
assignments. -/

theorem collisionValueSq_tensor_le_phi
    {X₁ Y₁ A₁ B₁ E₁ X₂ Y₂ A₂ B₂ E₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁] [Fintype E₁]
    [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂] [Fintype E₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty A₁] [Nonempty B₁]
    [Nonempty X₂] [Nonempty Y₂] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq Y₁] [DecidableEq B₁]
    (G : EdgeGame X₁ Y₁ A₁ B₁ E₁)
    (H : EdgeGame X₂ Y₂ A₂ B₂ E₂)
    (hprojG : ∀ (e : E₁) (b : B₁) (a a' : A₁),
      G.accept e a b → G.accept e a' b → a = a')
    (hprojH : ∀ (e : E₂) (b : B₂) (a a' : A₂),
      H.accept e a b → H.accept e a' b → a = a') :
    collisionValueSq (G.tensor H) ≤
      (2 * Real.sqrt (collisionValueSq G) /
        (1 + collisionValueSq G)) * collisionValueSq H := by
  classical
  unfold collisionValueSq
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨b, _hb, rfl⟩
  let κ : (Y₁ × Y₂) → FDist (B₁ × B₂) :=
    fun y => FDist.pure (b y)
  have h := edgeTensorCollisionSquareFor_le_phi_collisionValueSq
    G H κ hprojG hprojH
  rw [← randomizedCollisionSquareFor_pure (G.tensor H) b]
  rw [← edgeTensorCollisionSquareFor_eq_randomizedCollisionSquareFor_tensor
    G H κ]
  exact h

end Edge

end

end Games.DinurSteurer
