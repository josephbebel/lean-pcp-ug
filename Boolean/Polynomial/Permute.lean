import Slice.Harmonic.Polynomial.OperatorSurjective
open Finset

/-!
# Permutation operations on multilinear polynomials

This file defines the action of coordinate permutations on `MultilinearPoly` and proves that it
commutes with evaluation and with the harmonic operator.

The transposition induction in the Filmus–Mossel proof of Dunkl uniqueness
(`Slice.Harmonic.Dunkl.FilmusUniqueness`) uses that permuting coordinates commutes with
evaluation and with the harmonic operator. The action is defined on coefficients, and the
two-coordinate expansion `eval_sub_eval_swap_eq_mul` gives the transposition step.

## Main definitions

- `MultilinearPoly.permute`: permute the coordinates of a multilinear polynomial

## Main results

- `hasDegreeAtMost_permute`, `hasPureDegree_permute`: permutation preserves degree bounds and
  pure degree
- `eval_permute`: evaluation commutes with permutation
- `eval_sub_eval_swap_eq_mul`: `p(x) - p(x ∘ (i j))` is `(xᵢ - xⱼ)` times a difference of two
  evaluations of `p`
- `harmonicOp_permute`: the harmonic operator commutes with permutation
-/

namespace Boolean

open BigOperators Real

variable {n r : ℕ}

namespace MultilinearPoly
open Slice

open scoped BigOperators

/-- The polynomial `p` with its coordinates permuted by `σ`:
`(permute σ p).coeff S = p.coeff (σ⁻¹ S)`, so that `(permute σ p).eval x = p.eval (x ∘ σ)`
(`eval_permute`). -/
noncomputable def permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) : MultilinearPoly n :=
  ⟨fun S => p.coeff (S.image σ.symm)⟩

@[simp] lemma coeff_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n)
    (S : Finset (Fin n)) :
    (permute σ p).coeff S = p.coeff (S.image σ.symm) := rfl

@[simp] lemma permute_one {n : ℕ} (p : MultilinearPoly n) :
    permute (1 : Equiv.Perm (Fin n)) p = p := by
  ext S
  simp only [permute, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, image_id]

lemma permute_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    permute (σ₁ * σ₂) p = permute σ₁ (permute σ₂ p) := by
  classical
  ext S
  have hsymm : (σ₁ * σ₂).symm = σ₂.symm * σ₁.symm := by
    -- `((σ₁ * σ₂)⁻¹) = σ₂⁻¹ * σ₁⁻¹`
    change (σ₁ * σ₂)⁻¹ = σ₂⁻¹ * σ₁⁻¹
    simp only [mul_inv_rev]
  simp only [permute, hsymm, Equiv.Perm.coe_mul, image_image]

lemma permute_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    permute σ⁻¹ (permute σ p) = p := by
  -- Use the multiplication lemma and `σ⁻¹ * σ = 1`.
  calc
    permute σ⁻¹ (permute σ p)
        = permute (σ⁻¹ * σ) p := by
            symm
            simpa using (permute_mul (σ₁ := σ⁻¹) (σ₂ := σ) (p := p))
    _ = permute (1 : Equiv.Perm (Fin n)) p := by simp
    _ = p := permute_one p

lemma card_image_perm {n : ℕ} [DecidableEq (Fin n)] (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (S.image σ).card = S.card := by
  classical
  simpa using (Finset.card_image_of_injective S σ.injective)

lemma hasDegreeAtMost_permute {n d : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) (hp : p.hasDegreeAtMost d) :
    (permute σ p).hasDegreeAtMost d := by
  intro S hS
  -- Reduce to the corresponding coefficient of `p` on the permuted set.
  have hcard : d < (S.image σ.symm).card := by
    -- `card` is preserved by permutation.
    simpa [card_image_perm (σ := σ.symm) (S := S)] using hS
  -- Align `DecidableEq` instances used by `Finset.image`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  cases hinst
  simpa [coeff_permute] using hp (S.image σ.symm) hcard

lemma hasPureDegree_permute {n d : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) (hp : MultilinearPoly.hasPureDegree p d) :
    MultilinearPoly.hasPureDegree (permute σ p) d := by
  intro S hS
  have hcard : (S.image σ.symm).card ≠ d := by
    -- `card` is preserved by permutation.
    have : (S.image σ.symm).card = S.card := card_image_perm (σ := σ.symm) (S := S)
    simpa [this] using hS
  -- Align `DecidableEq` instances used by `Finset.image`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  cases hinst
  simpa [coeff_permute] using hp (S.image σ.symm) hcard

/-- The bijection `s ↦ σ s` of finite sets induced by a permutation `σ`. -/
private def finsetPermEquiv {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) : Finset α ≃ Finset α where
  toFun s := s.image σ
  invFun s := s.image σ.symm
  left_inv s := by
    classical
    -- `image σ.symm (image σ s) = s`
    simp [Finset.image_image]
  right_inv s := by
    classical
    -- `image σ (image σ.symm s) = s`
    simp only [image_image, Equiv.self_comp_symm, image_id]

/-- Evaluation commutes with permutation: `(permute σ p)(x) = p(x ∘ σ)`. -/
lemma eval_permute {n : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) (x : Fin n → ℝ) :
    (permute σ p).eval x = p.eval (fun i => x (σ i)) := by
  classical
  unfold MultilinearPoly.eval
  -- Use `Fintype.sum_equiv` with the substitution `T := S.image σ.symm`.
  have hsum :
      (∑ S : Finset (Fin n), (permute σ p).coeff S * ∏ i ∈ S, x i) =
        ∑ T : Finset (Fin n), p.coeff T * ∏ i ∈ T, x (σ i) := by
    -- Equivalence `S ↦ S.image σ.symm`.
    refine Fintype.sum_equiv (finsetPermEquiv (α := Fin n) σ.symm)
      (f := fun S : Finset (Fin n) => (permute σ p).coeff S * ∏ i ∈ S, x i)
      (g := fun T : Finset (Fin n) => p.coeff T * ∏ i ∈ T, x (σ i)) ?_
    intro S
    -- After mapping by `σ.symm`, the coefficient becomes `p.coeff (S.image σ.symm)`.
    -- The product becomes `∏ i∈S.image σ.symm, x(σ i) = ∏ i∈S, x i`.
    have hinj : Set.InjOn σ.symm (↑S : Set (Fin n)) := fun a _ b _ hab => σ.symm.injective hab
    have hprod :
        (∏ i ∈ S.image σ.symm, x (σ i)) = ∏ i ∈ S, x i := by
      -- `prod_image` with `g := σ.symm` and `f := fun i => x (σ i)`.
      -- The RHS simplifies since `σ (σ.symm i) = i`.
      simp only [EmbeddingLike.apply_eq_iff_eq, implies_true, Set.injOn_of_eq_iff_eq, prod_image,
        Equiv.apply_symm_apply]
    calc
      (permute σ p).coeff S * ∏ i ∈ S, x i
          = p.coeff (S.image σ.symm) * ∏ i ∈ S, x i := by
              rw [coeff_permute]
              -- Avoid definitional equality issues from different `DecidableEq` instances.
              have hinst : instDecidableEqFin n = (inferInstance : DecidableEq (Fin n)) := by
                exact Subsingleton.elim _ _
              cases hinst
              rfl
      _ = p.coeff (S.image σ.symm) * (∏ i ∈ S.image σ.symm, x (σ i)) := by
            rw [← hprod]
      _ = p.coeff (S.image σ.symm) * ∏ i ∈ S.image σ.symm, x (σ i) := by rfl
  simpa only [coeff_permute]

/-! #### Two-coordinate expansion (transposition step)

This is the algebraic core of the Filmus–Mossel “transposition trick”: a multilinear polynomial
is affine in each coordinate, so in two fixed coordinates `(i,j)` it has the form
`A + xᵢ B + xⱼ C + xᵢ xⱼ D`. Swapping `i` and `j` cancels the `A` and `D` parts, leaving
`(xᵢ - xⱼ) (B - C)`.
-/

lemma eval_sub_eval_swap_eq_mul {n : ℕ} [DecidableEq (Fin n)]
    (p : MultilinearPoly n) (x : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    p.eval x - p.eval (fun k => x (Equiv.swap i j k)) =
      (x i - x j) *
        (p.eval (Function.update (Function.update x i 1) j 0) -
          p.eval (Function.update (Function.update x i 0) j 1)) := by
  classical
  -- Align `DecidableEq` instances that can appear through `Function.update`.
  have hinst : instDecidableEqFin n = (inferInstance : DecidableEq (Fin n)) := by
    exact Subsingleton.elim _ _
  cases hinst
  -- Shorthand for the four {0,1}-evaluations in coordinates i,j.
  let x00 := Function.update (Function.update x i 0) j 0
  let x10 := Function.update (Function.update x i 1) j 0
  let x01 := Function.update (Function.update x i 0) j 1
  let x11 := Function.update (Function.update x i 1) j 1
  have hx :
      p.eval x =
        (1 - x i) * ((1 - x j) * p.eval x00 + x j * p.eval x01) +
          x i * ((1 - x j) * p.eval x10 + x j * p.eval x11) := by
    -- Expand in i, then in j.
    have hi :
        p.eval x =
          (1 - x i) * p.eval (Function.update x i 0) +
            x i * p.eval (Function.update x i 1) := by
      -- `update x i (x i) = x`.
      simpa [Function.update_eq_self] using (Slice.MultilinearPoly.eval_update p x i (x i))
    have hj0 :
        p.eval (Function.update x i 0) =
          (1 - x j) * p.eval x00 + x j * p.eval x01 := by
      -- Apply `eval_update` in coordinate j to `update x i 0`.
      -- `update (update x i 0) j (x j) = update x i 0` since `i ≠ j`.
      have hj :=
        Slice.MultilinearPoly.eval_update p (Function.update x i 0) j (x j)
      have hfix :
          Function.update (Function.update x i 0) j (x j) = Function.update x i 0 := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp only [Function.update_self, Function.update_of_ne hij.symm]
        · simp only [Function.update_of_ne hk]
      -- Identify the two endpoints.
      simpa [x00, x01, hfix] using hj
    have hj1 :
        p.eval (Function.update x i 1) =
          (1 - x j) * p.eval x10 + x j * p.eval x11 := by
      have hj :=
        Slice.MultilinearPoly.eval_update p (Function.update x i 1) j (x j)
      have hfix :
          Function.update (Function.update x i 1) j (x j) = Function.update x i 1 := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp only [Function.update_self, Function.update_of_ne hij.symm]
        · simp only [Function.update_of_ne hk]
      simpa [x10, x11, hfix] using hj
    rw [hi, hj0, hj1]
  -- Same expansion for the swapped input `y`.
  let y : Fin n → ℝ := fun k => x (Equiv.swap i j k)
  have hy00 : Function.update (Function.update y i 0) j 0 = x00 := by
    ext k
    by_cases hk0 : k = i
    · subst hk0; simp only [Function.update_of_ne hij, Function.update_self, y, x00]
    by_cases hk1 : k = j
    · subst hk1; simp only [Function.update_self, y, x00]
    · simp [y, x00, Function.update_of_ne hk0, Function.update_of_ne hk1, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  have hy10 : Function.update (Function.update y i 1) j 0 = x10 := by
    ext k
    by_cases hk0 : k = i
    · subst hk0; simp only [Function.update_of_ne hij, Function.update_self, y, x10]
    by_cases hk1 : k = j
    · subst hk1; simp only [Function.update_self, y, x10]
    · simp only [Function.update_of_ne hk1, Function.update_of_ne hk0,
      Equiv.swap_apply_of_ne_of_ne hk0 hk1, y, x10]
  have hy01 : Function.update (Function.update y i 0) j 1 = x01 := by
    ext k
    by_cases hk0 : k = i
    · subst hk0; simp [y, x01, Function.update_self, Function.update_of_ne hij]
    by_cases hk1 : k = j
    · subst hk1; simp [y, x01, Function.update_self]
    · simp [y, x01, Function.update_of_ne hk0, Function.update_of_ne hk1, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  have hy11 : Function.update (Function.update y i 1) j 1 = x11 := by
    ext k
    by_cases hk0 : k = i
    · subst hk0; simp [y, x11, Function.update_self, Function.update_of_ne hij]
    by_cases hk1 : k = j
    · subst hk1; simp [y, x11, Function.update_self]
    · simp [y, x11, Function.update_of_ne hk0, Function.update_of_ne hk1, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  have hy :
      p.eval y =
        (1 - y i) * ((1 - y j) * p.eval x00 + y j * p.eval x01) +
          y i * ((1 - y j) * p.eval x10 + y j * p.eval x11) := by
    -- Same derivation as `hx`, but use the identities `hy00` etc. to reuse `x00..x11`.
    have hi :
        p.eval y =
          (1 - y i) * p.eval (Function.update y i 0) +
            y i * p.eval (Function.update y i 1) := by
      simpa [Function.update_eq_self] using (Slice.MultilinearPoly.eval_update p y i (y i))
    have hj0 :
        p.eval (Function.update y i 0) =
          (1 - y j) * p.eval x00 + y j * p.eval x01 := by
      have hj := Slice.MultilinearPoly.eval_update p (Function.update y i 0) j (y j)
      have hfix :
          Function.update (Function.update y i 0) j (y j) = Function.update y i 0 := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp [Function.update_self, Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne hk]
      -- Rewrite the endpoints.
      simpa [hy00, hy01, hfix] using hj
    have hj1 :
        p.eval (Function.update y i 1) =
          (1 - y j) * p.eval x10 + y j * p.eval x11 := by
      have hj := Slice.MultilinearPoly.eval_update p (Function.update y i 1) j (y j)
      have hfix :
          Function.update (Function.update y i 1) j (y j) = Function.update y i 1 := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp [Function.update_self, Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne hk]
      simpa [hy10, hy11, hfix] using hj
    rw [hi, hj0, hj1]
  -- Evaluate y at i,j.
  have hyi : y i = x j := by simp [y, Equiv.swap_apply_left]
  have hyj : y j = x i := by simp [y, Equiv.swap_apply_right]
  rw [hx, hy, hyi, hyj]
  ring

/-- The harmonic operator commutes with permuting coordinates. -/
lemma harmonicOp_permute {n : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    MultilinearPoly.harmonicOp (permute σ p) = permute σ (MultilinearPoly.harmonicOp p) := by
  classical
  -- Align `DecidableEq` instances that may appear in `harmonicOp_coeff`.
  have hinst : instDecidableEqFin n = (inferInstance : DecidableEq (Fin n)) := by
    exact Subsingleton.elim _ _
  cases hinst
  ext S
  -- Compare coefficients using the coefficient formula for `harmonicOp`.
  simp only [coeff_permute, MultilinearPoly.harmonicOp_coeff]
  -- Use `Fintype.sum_equiv` with the substitution `i := σ.symm x`.
  refine (Fintype.sum_equiv σ.symm
    (f := fun x : Fin n =>
      if x ∈ S then 0 else p.coeff ((insert x S).image σ.symm))
    (g := fun i : Fin n =>
      if i ∈ S.image σ.symm then 0 else p.coeff (insert i (S.image σ.symm)))
    ?_)
  intro x
  by_cases hx : x ∈ S
  · -- Both sides are 0.
    have hx' : σ.symm x ∈ S.image σ.symm := by
      refine Finset.mem_image.mpr ?_
      exact ⟨x, hx, by simp⟩
    simp [hx, hx']
  · -- Both sides are the corresponding coefficient.
    have hx' : σ.symm x ∉ S.image σ.symm := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hyS, hy⟩
      have : x = y := by
        have := congrArg σ hy
        simpa only [Equiv.apply_symm_apply] using this.symm
      exact hx (this ▸ hyS)
    -- Image distributes over insert.
    have himage : (insert x S).image σ.symm = insert (σ.symm x) (S.image σ.symm) := by
      simp only [image_insert]
    simp only [hx, ↓reduceIte, himage, hx']


end MultilinearPoly

end Boolean
