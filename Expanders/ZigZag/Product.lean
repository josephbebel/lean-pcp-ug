import Expanders.ZigZag.Basic
import Expanders.ZigZag.TensorSpectral

/-!
# Squaring and the zig-zag product of rotation graphs (RVW §2.3, §3.1)

Building on `Expanders.ZigZag.Basic`, this file defines the two graph operations used in the
expander construction of Reingold, Vadhan and Wigderson (RVW, "Entropy waves, the zig-zag graph
product, and new constant-degree expanders"), and proves their rotation-map and operator
identities and their eigenvalue bounds.

## Squaring `G²` (RVW §2.3)
`sq G` is the `D²`-regular graph whose rotation map runs `G` twice:
`Rot_{G²}(v,(k₁,k₂)) = (v₂,(ℓ₂,ℓ₁))` where `(v₁,ℓ₁)=Rot_G(v,k₁)`, `(v₂,ℓ₂)=Rot_G(v₁,k₂)`.

* `sqRotPair_involutive` / `sq` : `sq G` is a `RotationGraph V (D*D)`;
* `normalizedOp_sq` : the operator identity `M_{G²} = M_G ∘ M_G` (RVW Proposition 2.4).

## The zig-zag product `G₁ ⓩ G₂` (RVW §3.1)
For `G₁` a `D₁`-regular graph on `V₁` and `G₂` a `D₂`-regular graph on `[D₁] = Fin D₁`,
`zigzag G₁ G₂` is the `D₂²`-regular graph on `V₁ × Fin D₁` defined by the
four-step rotation map of RVW Definition 3.2:
`Rot((v,k),(i,j))`: (1) `(k',i')=Rot_{G₂}(k,i)`; (2) `(w,ℓ')=Rot_{G₁}(v,k')`;
(3) `(ℓ,j')=Rot_{G₂}(ℓ',j)`; (4) output `((w,ℓ),(j',i'))`.

* `zigzagRotPair_involutive` / `zigzag` : the four-step map is an involution, so
  `zigzag G₁ G₂` is a `RotationGraph (V₁ × Fin D₁) (D₂*D₂)`;
* `zigzag_card` : the vertex count is `|V₁| · D₁`; the degree `D₂²` is in the type.

## Spectral bounds (RVW §4)
* `lambda2_sq_le`        : `λ(G²) ≤ λ(G)²` (follows from `M_{G²}=M_G²`);
* `zigzag_lambda2_bound` : the main bound `λ(G₁ ⓩ G₂) ≤ λ₁ + λ₂ + λ₂²`
  (RVW Theorem 3.3).
Both use the operator-norm bound `normalizedOp_norm_le_lambda2` in `Expanders.ZigZag.Basic`.
The zig-zag estimate combines the factorization `M = B̃ Ã B̃`, the identity relating the
permutation `Ã` on the parallel part to the walk `A` on the cloud marginal, and a four-term
Cauchy–Schwarz/AM–GM bound.
-/

open scoped BigOperators

namespace Expanders.ZigZag

/-! ### Squaring `G²` (RVW §2.3) -/

/-- The squaring rotation map in pair coordinates: run `G` twice and swap the two
returned edge labels.  `(v,(k₁,k₂)) ↦ (v₂,(ℓ₂,ℓ₁))` with `(v₁,ℓ₁)=Rot_G(v,k₁)` and
`(v₂,ℓ₂)=Rot_G(v₁,k₂)`. -/
noncomputable def sqRotPair {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) : V × (Fin D × Fin D) → V × (Fin D × Fin D) :=
  fun p =>
    let v := p.1
    let k₁ := p.2.1
    let k₂ := p.2.2
    let r₁ := G.rot (v, k₁)
    let r₂ := G.rot (r₁.1, k₂)
    (r₂.1, (r₂.2, r₁.2))

/-- The squaring rotation map is an involution (composition of two involutive steps,
with the label-swap making the round trip cancel). -/
lemma sqRotPair_involutive {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) : Function.Involutive (sqRotPair G) := by
  intro p
  obtain ⟨v, k₁, k₂⟩ := p
  -- name the two rotation outputs and their defining equations
  obtain ⟨w, l₁, h₁⟩ : ∃ w l₁, G.rot (v, k₁) = (w, l₁) :=
    ⟨_, _, by rw [Prod.mk.eta]⟩
  obtain ⟨u, l₂, h₂⟩ : ∃ u l₂, G.rot (w, k₂) = (u, l₂) :=
    ⟨_, _, by rw [Prod.mk.eta]⟩
  -- involutivity facts
  have inv₁ : G.rot (w, l₁) = (v, k₁) := by
    have := G.rot_involutive (v, k₁); rwa [h₁] at this
  have inv₂ : G.rot (u, l₂) = (w, k₂) := by
    have := G.rot_involutive (w, k₂); rwa [h₂] at this
  simp only [sqRotPair, h₁, h₂, inv₁, inv₂]

/-- Transporting an involution along an equivalence (by conjugation) is again an
involution.  Used to move `Fin D × Fin D`-indexed rotation maps to `Fin (D*D)`. -/
lemma involutive_conj {A B : Type*} (e : A ≃ B) {f : A → A}
    (hf : Function.Involutive f) :
    Function.Involutive (fun b => e (f (e.symm b))) := by
  intro b
  show e (f (e.symm (e (f (e.symm b))))) = b
  rw [Equiv.symm_apply_apply, hf, Equiv.apply_symm_apply]

/-- **The squared graph `G²`** (RVW §2.3): a `D²`-regular `RotationGraph` on the same
vertex set, obtained by transporting `sqRotPair` along `finProdFinEquiv`. -/
noncomputable def sq {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) : RotationGraph V (D * D) where
  rot := fun p =>
    let e := (Equiv.refl V).prodCongr finProdFinEquiv
    e (sqRotPair G (e.symm p))
  rot_involutive :=
    involutive_conj ((Equiv.refl V).prodCongr finProdFinEquiv) (sqRotPair_involutive G)

/-- The first (vertex) component of the squared rotation, expressed in terms of `G`. -/
lemma sq_rot_fst {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (v : V) (m : Fin (D * D)) :
    ((sq G).rot (v, m)).1
      = (G.rot (((G.rot (v, (finProdFinEquiv.symm m).1)).1), (finProdFinEquiv.symm m).2)).1 := by
  rfl

/-- **Operator identity `M_{G²} = M_G ∘ M_G`** (RVW Proposition 2.4): the normalized
adjacency operator of the square is the square of the operator. -/
lemma normalizedOp_sq {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) :
    normalizedOp (sq G) = (normalizedOp G) ∘ₗ (normalizedOp G) := by
  ext f v
  simp only [LinearMap.comp_apply, normalizedOp_apply]
  -- reindex m over finProdFinEquiv first (while still a single inner sum)
  rw [← Equiv.sum_comp finProdFinEquiv
      (fun m => f (((sq G).rot (v, m)).1))]
  rw [Fintype.sum_prod_type]
  -- fully distribute both sides into double sums and match termwise
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k₁ _
  apply Finset.sum_congr rfl
  intro k₂ _
  rw [sq_rot_fst]
  simp only [Equiv.symm_apply_apply]
  push_cast
  ring

/-! ### The zig-zag product `G₁ ⓩ G₂` (RVW §3.1) -/

/-- The zig-zag product rotation map in pair coordinates (RVW Definition 3.2),
on vertices `V₁ × Fin D₁` with edge labels `Fin D₂ × Fin D₂`.
`((v,k),(i,j))`: (1) `(k',i')=Rot_{G₂}(k,i)`; (2) `(w,ℓ')=Rot_{G₁}(v,k')`;
(3) `(ℓ,j')=Rot_{G₂}(ℓ',j)`; (4) output `((w,ℓ),(j',i'))`. -/
noncomputable def zigzagRotPair {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂) :
    (V₁ × Fin D₁) × (Fin D₂ × Fin D₂) → (V₁ × Fin D₁) × (Fin D₂ × Fin D₂) :=
  fun p =>
    let v := p.1.1
    let k := p.1.2
    let i := p.2.1
    let j := p.2.2
    let s₁ := G₂.rot (k, i)      -- (k', i')
    let s₂ := G₁.rot (v, s₁.1)   -- (w, l')
    let s₃ := G₂.rot (s₂.2, j)   -- (l, j')
    ((s₂.1, s₃.1), (s₃.2, s₁.2))

/-- **The four-step zig-zag rotation map is an involution.**
This is what makes `G₁ ⓩ G₂` an undirected graph:
applying the map twice reverses each of the three rotation steps (using involutivity
of `Rot_{G₁}` and `Rot_{G₂}`), returning to the original `((v,k),(i,j))`. -/
lemma zigzagRotPair_involutive {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂) :
    Function.Involutive (zigzagRotPair G₁ G₂) := by
  intro p
  obtain ⟨⟨v, k⟩, i, j⟩ := p
  -- name the three rotations of the first application and their equations
  obtain ⟨k', i', e1⟩ : ∃ k' i', G₂.rot (k, i) = (k', i') := ⟨_, _, rfl⟩
  obtain ⟨w, l', e2⟩ : ∃ w l', G₁.rot (v, k') = (w, l') := ⟨_, _, rfl⟩
  obtain ⟨l, j', e3⟩ : ∃ l j', G₂.rot (l', j) = (l, j') := ⟨_, _, rfl⟩
  -- involutivity facts for the second application
  have inv1 : G₂.rot (l, j') = (l', j) := by
    have := G₂.rot_involutive (l', j); rwa [e3] at this
  have inv2 : G₁.rot (w, l') = (v, k') := by
    have := G₁.rot_involutive (v, k'); rwa [e2] at this
  have inv3 : G₂.rot (k', i') = (k, i) := by
    have := G₂.rot_involutive (k, i); rwa [e1] at this
  simp only [zigzagRotPair, e1, e2, e3, inv1, inv2, inv3]

/-- **The zig-zag product `G₁ ⓩ G₂`** (RVW Definition 3.2): a `D₂²`-regular
`RotationGraph` on `V₁ × Fin D₁`, obtained by transporting `zigzagRotPair` along
`finProdFinEquiv`. -/
noncomputable def zigzag {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂) :
    RotationGraph (V₁ × Fin D₁) (D₂ * D₂) where
  rot := fun p =>
    let e := (Equiv.refl (V₁ × Fin D₁)).prodCongr finProdFinEquiv
    e (zigzagRotPair G₁ G₂ (e.symm p))
  rot_involutive :=
    involutive_conj ((Equiv.refl (V₁ × Fin D₁)).prodCongr finProdFinEquiv)
      (zigzagRotPair_involutive G₁ G₂)

/-- The number of vertices of the zig-zag product is `|V₁| · D₁` (RVW §3.1); the degree
`D₂²` is recorded in the type `RotationGraph (V₁ × Fin D₁) (D₂*D₂)`. -/
lemma zigzag_card (V₁ : Type*) [Fintype V₁] [DecidableEq V₁] (D₁ : ℕ) :
    Fintype.card (V₁ × Fin D₁) = Fintype.card V₁ * D₁ := by
  simp [Fintype.card_prod]

/-! ### The second eigenvalue of the square: `λ(G²) ≤ λ(G)²` -/

/-- The quadratic form of `sq G` is the squared norm of `M_G x`: `⟪x, M_{G²} x⟫ = ‖M_G x‖²`. -/
lemma inner_sq_eq_norm_sq {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (x : EuclideanSpace ℝ V) :
    (inner ℝ x (normalizedOp (sq G) x) : ℝ) = ‖normalizedOp G x‖ ^ 2 := by
  rw [normalizedOp_sq, LinearMap.comp_apply]
  rw [← normalizedOp_selfAdjoint G x (normalizedOp G x)]
  rw [real_inner_self_eq_norm_sq]

/-- The Rayleigh quotient of `sq G` at `x ⟂ 𝟙` is `≤ lambda2 G ^ 2`. -/
lemma rayleigh_sq_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V)
    (hx : (inner ℝ x (allOnes V) : ℝ) = 0) :
    rayleigh (sq G) x ≤ lambda2 G ^ 2 := by
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0
    unfold rayleigh
    simp
    positivity
  · have hnpos : (0:ℝ) < ‖x‖ ^ 2 := by positivity
    have hMx : ‖normalizedOp G x‖ ≤ lambda2 G * ‖x‖ :=
      normalizedOp_norm_le_lambda2 hD G x hx
    have hMxnn : (0:ℝ) ≤ ‖normalizedOp G x‖ := norm_nonneg _
    have hlam : 0 ≤ lambda2 G := lambda2_nonneg G
    have hsq : ‖normalizedOp G x‖ ^ 2 ≤ (lambda2 G) ^ 2 * ‖x‖ ^ 2 := by
      have : ‖normalizedOp G x‖ ^ 2 ≤ (lambda2 G * ‖x‖) ^ 2 := by
        apply sq_le_sq'
        · nlinarith [mul_nonneg hlam (norm_nonneg x)]
        · exact hMx
      nlinarith [this]
    unfold rayleigh
    rw [inner_sq_eq_norm_sq]
    rw [div_le_iff₀ hnpos]
    have habs : |‖normalizedOp G x‖ ^ 2| = ‖normalizedOp G x‖ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
    rw [habs]
    nlinarith [hsq]

/-- **`λ(G²) ≤ λ(G)²`** (RVW Proposition 2.4): the second eigenvalue of the square is at
most the square of the second eigenvalue. -/
lemma lambda2_sq_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) :
    lambda2 (sq G) ≤ lambda2 G ^ 2 := by
  apply Real.sSup_le
  · rintro r ⟨x, _, hx, rfl⟩
    exact rayleigh_sq_le hD G x hx
  · positivity

/-! ### The factorization `M = B̃ Ã B̃` (RVW §4.1) -/

/-- The first (vertex) component of the zig-zag rotation, expressed in terms of `G₁, G₂`
and the two edge labels `finProdFinEquiv.symm m`. -/
lemma zigzag_rot_fst {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (v : V₁) (k : Fin D₁) (m : Fin (D₂ * D₂)) :
    ((zigzag G₁ G₂).rot ((v, k), m)).1
      = ((G₁.rot (v, (G₂.rot (k, (finProdFinEquiv.symm m).1)).1)).1,
          (G₂.rot ((G₁.rot (v, (G₂.rot (k, (finProdFinEquiv.symm m).1)).1)).2,
            (finProdFinEquiv.symm m).2)).1) := rfl

/-- **Factorization of the zig-zag operator** (RVW §4.1):
`M_{G₁ⓩG₂} = B̃ · Ã · B̃`, where `B̃ = I_{V₁} ⊗ M_{G₂} = liftB (normalizedOp G₂)` is the
within-cloud step and `Ã = P_{Rot_{G₁}} = permOp (rotEquiv G₁)` is the inter-cloud
permutation. -/
lemma normalizedOp_zigzag_factor {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂) :
    normalizedOp (zigzag G₁ G₂)
      = (liftB (normalizedOp G₂)) ∘ₗ (permOp (rotEquiv G₁)) ∘ₗ (liftB (normalizedOp G₂)) := by
  ext f p
  obtain ⟨v, k⟩ := p
  simp only [LinearMap.comp_apply, liftB_apply, permOp_apply, normalizedOp_apply, fiber_apply]
  -- reindex the LHS single sum over `m : Fin (D₂*D₂)` through `finProdFinEquiv`
  rw [← Equiv.sum_comp finProdFinEquiv
      (fun m => f (((zigzag G₁ G₂).rot ((v, k), m)).1))]
  rw [Fintype.sum_prod_type]
  -- distribute the scalars into the double sums and match termwise
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [zigzag_rot_fst]
  simp only [Equiv.symm_apply_apply, rotEquiv, Function.Involutive.coe_toPerm]
  push_cast
  ring

/-! ### Relating `Ã` to `A` on the parallel part (RVW §4.1) -/

/-- `‖α^∥‖² = ‖Clouds α‖² / D₁` (here `W = Fin D₁`, so `card W = D₁`).
Follows from `α^∥ = Clouds α ⊗ 𝟙 / D₁`. -/
lemma norm_sq_parPart {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ : ℕ}
    (hD₁ : 0 < D₁) (α : EuclideanSpace ℝ (V₁ × Fin D₁)) :
    ‖parPart α‖ ^ 2 = ‖Clouds α‖ ^ 2 / (D₁ : ℝ) := by
  have hcard : (Fintype.card (Fin D₁) : ℝ) = (D₁ : ℝ) := by simp
  have hD : (0:ℝ) < D₁ := by exact_mod_cast hD₁
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  rw [Fintype.sum_prod_type]
  simp only [parPart_apply, Clouds_apply, hcard]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The cloud identity** (RVW §4.1): the permutation operator `Ã = P_{Rot_{G₁}}` acting on
the parallel part reproduces the `G₁` random walk on the cloud marginal:
`⟪Ã α^∥, α^∥⟫ = ⟪A (Clouds α), Clouds α⟫ / D₁`. -/
lemma inner_permOp_parPart {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ : ℕ}
    (hD₁ : 0 < D₁) (G₁ : RotationGraph V₁ D₁) (α : EuclideanSpace ℝ (V₁ × Fin D₁)) :
    (inner ℝ (permOp (rotEquiv G₁) (parPart α)) (parPart α) : ℝ)
      = (inner ℝ (normalizedOp G₁ (Clouds α)) (Clouds α) : ℝ) / (D₁ : ℝ) := by
  have hD : (0:ℝ) < D₁ := by exact_mod_cast hD₁
  rw [inner_eq_sum, inner_eq_sum]
  rw [Fintype.sum_prod_type]
  simp only [permOp_apply, parPart_apply, normalizedOp_apply, Clouds_apply, rotEquiv,
    Function.Involutive.coe_toPerm]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  have hcard : (Fintype.card (Fin D₁) : ℝ) = (D₁ : ℝ) := by simp
  simp only [hcard]
  rw [← Finset.sum_mul]
  rw [← Finset.sum_div]
  field_simp

/-- `allOnes` and `fiberOnes` coincide on `EuclideanSpace ℝ V`. -/
lemma allOnes_eq_fiberOnes {V : Type*} [Fintype V] [DecidableEq V] :
    (allOnes V : EuclideanSpace ℝ V) = (fiberOnes : EuclideanSpace ℝ V) := rfl

/-- If `α ⟂ 𝟙_{V₁×Fin D₁}` then `Clouds α ⟂ 𝟙_{V₁}`. -/
lemma inner_clouds_allOnes {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ : ℕ}
    (α : EuclideanSpace ℝ (V₁ × Fin D₁))
    (hα : (inner ℝ α (allOnes (V₁ × Fin D₁)) : ℝ) = 0) :
    (inner ℝ (Clouds α) (allOnes V₁) : ℝ) = 0 := by
  have hα' : (inner ℝ (fiberOnes : EuclideanSpace ℝ (V₁ × Fin D₁)) α : ℝ) = 0 := by
    rw [real_inner_comm, ← allOnes_eq_fiberOnes]; exact hα
  have := inner_fiberOnes_clouds α hα'
  rw [real_inner_comm, ← allOnes_eq_fiberOnes] at this
  exact this

/-- **The bound on `Ã` from `A`** (RVW §4.1):
`|⟪Ã α^∥, α^∥⟫| ≤ lambda2 G₁ · ‖α^∥‖²` whenever `α ⟂ 𝟙`. -/
lemma abs_inner_permOp_parPart_le {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ : ℕ}
    (hD₁ : 0 < D₁) (G₁ : RotationGraph V₁ D₁) (α : EuclideanSpace ℝ (V₁ × Fin D₁))
    (hα : (inner ℝ α (allOnes (V₁ × Fin D₁)) : ℝ) = 0) :
    |(inner ℝ (permOp (rotEquiv G₁) (parPart α)) (parPart α) : ℝ)|
      ≤ lambda2 G₁ * ‖parPart α‖ ^ 2 := by
  have hD : (0:ℝ) < D₁ := by exact_mod_cast hD₁
  have hbridge := inner_permOp_parPart hD₁ G₁ α
  have hclouds : (inner ℝ (Clouds α) (allOnes V₁) : ℝ) = 0 := inner_clouds_allOnes α hα
  have hA2 := abs_inner_le_lambda2_mul_norm_sq hD₁ G₁ (Clouds α) hclouds
  rw [hbridge, abs_div, abs_of_pos hD]
  rw [norm_sq_parPart hD₁]
  rw [div_le_iff₀ hD]
  calc |(inner ℝ (normalizedOp G₁ (Clouds α)) (Clouds α) : ℝ)|
      = |(inner ℝ (Clouds α) (normalizedOp G₁ (Clouds α)) : ℝ)| := by rw [real_inner_comm]
    _ ≤ lambda2 G₁ * ‖Clouds α‖ ^ 2 := hA2
    _ = lambda2 G₁ * (‖Clouds α‖ ^ 2 / (D₁:ℝ)) * (D₁:ℝ) := by field_simp

/-! ### Combining the estimates (RVW Theorem 3.3) -/

/-- The final quadratic bound of RVW §4.1:
`λ₁ a² + 2 λ₂ a b + λ₂² b² ≤ (λ₁ + λ₂ + λ₂²)(a² + b²)` for all real `a, b` when
`0 ≤ λ₁, 0 ≤ λ₂`.  This is the AM–GM step `2ab ≤ a² + b²`. -/
lemma zigzag_quadratic_bound {a b lam₁ lam₂ : ℝ}
    (hl₁ : 0 ≤ lam₁) (hl₂ : 0 ≤ lam₂) :
    lam₁ * a ^ 2 + 2 * lam₂ * a * b + lam₂ ^ 2 * b ^ 2
      ≤ (lam₁ + lam₂ + lam₂ ^ 2) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg hl₂ (sq_nonneg (a - b)),
    mul_nonneg hl₁ (sq_nonneg b), mul_nonneg (sq_nonneg a) hl₂]

/-- `normalizedOp G₂` fixes `fiberOnes` (the within-cloud all-ones), provided `0 < D₂`. -/
lemma normalizedOp_fiberOnes {D₁ D₂ : ℕ} (hD₂ : 0 < D₂)
    (G₂ : RotationGraph (Fin D₁) D₂) :
    normalizedOp G₂ (fiberOnes : EuclideanSpace ℝ (Fin D₁)) = fiberOnes := by
  rw [← allOnes_eq_fiberOnes]; exact normalizedOp_allOnes hD₂ G₂

/-- `‖M_{G₂} y‖ ≤ λ(G₂) ‖y‖` for `y ⟂ fiberOnes`: the operator-norm bound
`normalizedOp_norm_le_lambda2` for `G₂`, stated with `fiberOnes` in place of `allOnes`. -/
lemma normalizedOp_contract_fiberOnes {D₁ D₂ : ℕ} (hD₂ : 0 < D₂)
    (G₂ : RotationGraph (Fin D₁) D₂) (y : EuclideanSpace ℝ (Fin D₁))
    (hy : (inner ℝ (fiberOnes : EuclideanSpace ℝ (Fin D₁)) y : ℝ) = 0) :
    ‖normalizedOp G₂ y‖ ≤ lambda2 G₂ * ‖y‖ := by
  apply normalizedOp_norm_le_lambda2 hD₂ G₂
  rw [allOnes_eq_fiberOnes, real_inner_comm]; exact hy

/-- The within-cloud operator `B̃ = liftB (normalizedOp G₂)` fixes the parallel part:
`B̃ α^∥ = α^∥`. -/
lemma liftB_normalizedOp_parPart {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₂ : 0 < D₂) (G₂ : RotationGraph (Fin D₁) D₂) (α : EuclideanSpace ℝ (V₁ × Fin D₁)) :
    liftB (V := V₁) (normalizedOp G₂) (parPart α) = parPart α :=
  liftB_parPart (normalizedOp G₂) (normalizedOp_fiberOnes hD₂ G₂) α

/-- `B̃ α = α^∥ + B̃ α^⊥`, the reflection step of RVW §4.1. -/
lemma liftB_normalizedOp_decomp {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₂ : 0 < D₂) (G₂ : RotationGraph (Fin D₁) D₂) (α : EuclideanSpace ℝ (V₁ × Fin D₁)) :
    liftB (V := V₁) (normalizedOp G₂) α
      = parPart α + liftB (V := V₁) (normalizedOp G₂) (perpPart α) := by
  conv_lhs => rw [← add_decomp α]
  rw [map_add, liftB_normalizedOp_parPart hD₂ G₂]

/-- `‖B̃ α^⊥‖ ≤ λ₂ ‖α^⊥‖` (RVW §4.1, from `normalizedOp_contract_fiberOnes` on each cloud). -/
lemma norm_liftB_perpPart_le {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₂ : 0 < D₂) (G₂ : RotationGraph (Fin D₁) D₂) (α : EuclideanSpace ℝ (V₁ × Fin D₁)) :
    ‖liftB (V := V₁) (normalizedOp G₂) (perpPart α)‖ ≤ lambda2 G₂ * ‖perpPart α‖ := by
  by_cases hne : Nonempty (Fin D₁)
  · exact liftB_perpPart_norm_le (normalizedOp G₂) (lambda2_nonneg G₂)
      (fun y hy => normalizedOp_contract_fiberOnes hD₂ G₂ y hy) α
  · -- `Fin D₁` empty: the product type is empty, every vector is `0`
    have : IsEmpty (V₁ × Fin D₁) := by
      rw [not_nonempty_iff] at hne; exact ⟨fun p => hne.elim p.2⟩
    have h0 : liftB (V := V₁) (normalizedOp G₂) (perpPart α) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact mul_nonneg (lambda2_nonneg G₂) (norm_nonneg _)

/-- `⟪M α, α⟫ = ⟪Ã (α^∥ + B̃ α^⊥), α^∥ + B̃ α^⊥⟫` (RVW §4.1, the reflection identity):
the symmetrization of the factorization using `B̃` self-adjoint and `B̃ α^∥ = α^∥`. -/
lemma inner_zigzag_reflect {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₂ : 0 < D₂) (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (α : EuclideanSpace ℝ (V₁ × Fin D₁)) :
    (inner ℝ (normalizedOp (zigzag G₁ G₂) α) α : ℝ)
      = (inner ℝ (permOp (rotEquiv G₁)
          (parPart α + liftB (normalizedOp G₂) (perpPart α)))
          (parPart α + liftB (normalizedOp G₂) (perpPart α)) : ℝ) := by
  have hBsymm : (liftB (V := V₁) (normalizedOp G₂)).IsSymmetric :=
    liftB_isSymmetric (normalizedOp G₂) (normalizedOp_isSymmetric G₂)
  rw [normalizedOp_zigzag_factor G₁ G₂]
  simp only [LinearMap.comp_apply]
  -- ⟪B̃ (Ã (B̃ α)), α⟫ = ⟪Ã (B̃ α), B̃ α⟫
  rw [hBsymm (permOp (rotEquiv G₁) (liftB (normalizedOp G₂) α)) α]
  rw [liftB_normalizedOp_decomp hD₂ G₂ α]

/-- Cauchy–Schwarz with the norm-preserving permutation `Ã`:
`|⟪Ã a, b⟫| ≤ ‖a‖ ‖b‖`. -/
lemma abs_inner_permOp_le {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι)
    (a b : EuclideanSpace ℝ ι) :
    |(inner ℝ (permOp σ a) b : ℝ)| ≤ ‖a‖ * ‖b‖ := by
  calc |(inner ℝ (permOp σ a) b : ℝ)|
      ≤ ‖permOp σ a‖ * ‖b‖ := abs_real_inner_le_norm _ _
    _ = ‖a‖ * ‖b‖ := by rw [permOp_norm]

/-- **The four-term bound** (RVW §4.1):
`|⟪M α, α⟫| ≤ λ₁ ‖α^∥‖² + 2 λ₂ ‖α^∥‖ ‖α^⊥‖ + λ₂² ‖α^⊥‖²` for `α ⟂ 𝟙`. -/
lemma abs_inner_zigzag_le {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (α : EuclideanSpace ℝ (V₁ × Fin D₁))
    (hα : (inner ℝ α (allOnes (V₁ × Fin D₁)) : ℝ) = 0) :
    |(inner ℝ (normalizedOp (zigzag G₁ G₂) α) α : ℝ)|
      ≤ lambda2 G₁ * ‖parPart α‖ ^ 2
        + 2 * lambda2 G₂ * ‖parPart α‖ * ‖perpPart α‖
        + lambda2 G₂ ^ 2 * ‖perpPart α‖ ^ 2 := by
  classical
  set Btil := liftB (V := V₁) (normalizedOp G₂) with hBtil
  set σ := rotEquiv G₁ with hσ
  set u := parPart α with hu
  set w := Btil (perpPart α) with hw
  -- the reflection identity
  rw [inner_zigzag_reflect hD₂ G₁ G₂ α]
  -- expand ⟪Ã(u+w), u+w⟫ into four terms
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  -- bound on the four terms
  have hUU : |(inner ℝ (permOp σ u) u : ℝ)| ≤ lambda2 G₁ * ‖u‖ ^ 2 :=
    abs_inner_permOp_parPart_le hD₁ G₁ α hα
  have hw_le : ‖w‖ ≤ lambda2 G₂ * ‖perpPart α‖ := norm_liftB_perpPart_le hD₂ G₂ α
  have hl₂ : 0 ≤ lambda2 G₂ := lambda2_nonneg G₂
  have hupos : 0 ≤ ‖u‖ := norm_nonneg _
  have hwpos : 0 ≤ ‖w‖ := norm_nonneg _
  have hUW : |(inner ℝ (permOp σ u) w : ℝ)| ≤ ‖u‖ * (lambda2 G₂ * ‖perpPart α‖) := by
    refine le_trans (abs_inner_permOp_le σ u w) ?_
    exact mul_le_mul_of_nonneg_left hw_le hupos
  have hWU : |(inner ℝ (permOp σ w) u : ℝ)| ≤ (lambda2 G₂ * ‖perpPart α‖) * ‖u‖ := by
    refine le_trans (abs_inner_permOp_le σ w u) ?_
    exact mul_le_mul_of_nonneg_right hw_le hupos
  have hWW : |(inner ℝ (permOp σ w) w : ℝ)| ≤ (lambda2 G₂ * ‖perpPart α‖) ^ 2 := by
    refine le_trans (abs_inner_permOp_le σ w w) ?_
    calc ‖w‖ * ‖w‖ ≤ (lambda2 G₂ * ‖perpPart α‖) * (lambda2 G₂ * ‖perpPart α‖) :=
          mul_le_mul hw_le hw_le hwpos (by positivity)
      _ = (lambda2 G₂ * ‖perpPart α‖) ^ 2 := by ring
  -- triangle inequality across the four terms
  have htri : |(inner ℝ (permOp σ u) u : ℝ) + (inner ℝ (permOp σ u) w : ℝ)
      + ((inner ℝ (permOp σ w) u : ℝ) + (inner ℝ (permOp σ w) w : ℝ))|
      ≤ |(inner ℝ (permOp σ u) u : ℝ)| + |(inner ℝ (permOp σ u) w : ℝ)|
        + (|(inner ℝ (permOp σ w) u : ℝ)| + |(inner ℝ (permOp σ w) w : ℝ)|) := by
    exact (abs_add_le _ _).trans (by gcongr <;> exact abs_add_le _ _)
  refine htri.trans ?_
  have hue : ‖u‖ ^ 2 = ‖parPart α‖ ^ 2 := rfl
  rw [hue]
  nlinarith [hUU, hUW, hWU, hWW, mul_nonneg hl₂ (norm_nonneg (perpPart α)),
    norm_nonneg (perpPart α)]

/-- The combination step: bound the four-term expression by `(λ₁+λ₂+λ₂²)‖α‖²`
using the quadratic AM–GM bound and Pythagoras. -/
lemma abs_inner_zigzag_le_norm_sq {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (α : EuclideanSpace ℝ (V₁ × Fin D₁))
    (hα : (inner ℝ α (allOnes (V₁ × Fin D₁)) : ℝ) = 0) :
    |(inner ℝ (normalizedOp (zigzag G₁ G₂) α) α : ℝ)|
      ≤ (lambda2 G₁ + lambda2 G₂ + lambda2 G₂ ^ 2) * ‖α‖ ^ 2 := by
  have : Nonempty (Fin D₁) := ⟨⟨0, hD₁⟩⟩
  have hfour := abs_inner_zigzag_le hD₁ hD₂ G₁ G₂ α hα
  have hquad := zigzag_quadratic_bound (a := ‖parPart α‖) (b := ‖perpPart α‖)
    (lam₁ := lambda2 G₁) (lam₂ := lambda2 G₂) (lambda2_nonneg G₁) (lambda2_nonneg G₂)
  have hpyth : ‖α‖ ^ 2 = ‖parPart α‖ ^ 2 + ‖perpPart α‖ ^ 2 := norm_sq_decomp α
  rw [hpyth]
  refine hfour.trans (hquad.trans_eq ?_)
  ring

/-- **The zig-zag Rayleigh bound** at `α ⟂ 𝟙`:
`rayleigh (zigzag G₁ G₂) α ≤ lam₁ + lam₂ + lam₂²`. -/
lemma rayleigh_zigzag_le {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    {lam₁ lam₂ : ℝ} (h₁ : lambda2 G₁ ≤ lam₁) (h₂ : lambda2 G₂ ≤ lam₂)
    (α : EuclideanSpace ℝ (V₁ × Fin D₁))
    (hα : (inner ℝ α (allOnes (V₁ × Fin D₁)) : ℝ) = 0) :
    rayleigh (zigzag G₁ G₂) α ≤ lam₁ + lam₂ + lam₂ ^ 2 := by
  rcases eq_or_ne α 0 with hα0 | hα0
  · subst hα0
    unfold rayleigh
    simp only [norm_zero]
    rw [show ((0:ℝ)) ^ 2 = 0 by ring]
    rw [div_zero]
    have hl₂ : 0 ≤ lam₂ := le_trans (lambda2_nonneg G₂) h₂
    have hl₁ : 0 ≤ lam₁ := le_trans (lambda2_nonneg G₁) h₁
    positivity
  · have hnpos : (0:ℝ) < ‖α‖ ^ 2 := by positivity
    have hl₂nn : 0 ≤ lambda2 G₂ := lambda2_nonneg G₂
    have hl₂' : 0 ≤ lam₂ := le_trans hl₂nn h₂
    have hcoef : lambda2 G₁ + lambda2 G₂ + lambda2 G₂ ^ 2 ≤ lam₁ + lam₂ + lam₂ ^ 2 := by
      have : lambda2 G₂ ^ 2 ≤ lam₂ ^ 2 := by nlinarith [hl₂nn, h₂]
      linarith
    have hkey := abs_inner_zigzag_le_norm_sq hD₁ hD₂ G₁ G₂ α hα
    -- rayleigh uses ⟪α, Mα⟫; convert via self-adjointness
    have hself : (inner ℝ α (normalizedOp (zigzag G₁ G₂) α) : ℝ)
        = (inner ℝ (normalizedOp (zigzag G₁ G₂) α) α : ℝ) := by
      rw [real_inner_comm]
    unfold rayleigh
    rw [hself, div_le_iff₀ hnpos]
    calc |(inner ℝ (normalizedOp (zigzag G₁ G₂) α) α : ℝ)|
        ≤ (lambda2 G₁ + lambda2 G₂ + lambda2 G₂ ^ 2) * ‖α‖ ^ 2 := hkey
      _ ≤ (lam₁ + lam₂ + lam₂ ^ 2) * ‖α‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- **The zig-zag eigenvalue bound** (RVW Theorem 3.3):
`λ(G₁ ⓩ G₂) ≤ lam₁ + lam₂ + lam₂²` whenever `λ(G₁) ≤ lam₁` and `λ(G₂) ≤ lam₂`. -/
lemma zigzag_lambda2_bound {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    {lam₁ lam₂ : ℝ} (h₁ : lambda2 G₁ ≤ lam₁) (h₂ : lambda2 G₂ ≤ lam₂) :
    lambda2 (zigzag G₁ G₂) ≤ lam₁ + lam₂ + lam₂ ^ 2 := by
  apply Real.sSup_le
  · rintro r ⟨α, _, hα, rfl⟩
    exact rayleigh_zigzag_le hD₁ hD₂ G₁ G₂ h₁ h₂ α hα
  · have hl₂ : 0 ≤ lam₂ := le_trans (lambda2_nonneg G₂) h₂
    have hl₁ : 0 ≤ lam₁ := le_trans (lambda2_nonneg G₁) h₁
    positivity
end Expanders.ZigZag
