import UniqueGames.Walk.Mixed
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Dictator frequency subspaces and contraction kernels

Dictator-frequency subspaces in the concrete tensor model of `UniqueGames.Walk.Mixed`.

For `G = V1 ⊗ W` and `y : W`, we define the dictator-frequency subspace

`Lambda y := { a ⊗ y : a ∈ V1 } ⊆ G`

and show (`orthogonal_Lambda_eq_ker_contract`) that its orthogonal complement for the standard
dot-product pairing is exactly the kernel of the contraction-by-`y` map `G → V1`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

/-! ## Dot-product pairing on function spaces -/

section Dot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dot product on `ι → F2`. -/
noncomputable def dot (x y : ι → F2) : F2 :=
  ∑ i : ι, x i * y i

/-- The dot product as an `F₂`-bilinear form. -/
noncomputable def dotPairing : Pairing (ι → F2) :=
  LinearMap.mk₂ F2 (fun x y => dot (ι := ι) x y)
    (by
      intro x₁ x₂ y
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      -- scalar multiplication on `F2` is multiplication
      simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by
      intro x y₁ y₂
      simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [dot, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

omit [DecidableEq ι] in
@[simp] lemma dotPairing_apply (x y : ι → F2) :
    dotPairing (ι := ι) x y = dot (ι := ι) x y := by
  simp [dotPairing]
  rfl

lemma dot_indicator_left (v : ι → F2) (i : ι) :
    dot (ι := ι) (fun j : ι => if j = i then (1 : F2) else 0) v = v i := by
  classical
  unfold dot
  -- Only the `j = i` term contributes.
  have :
      (∑ j : ι, (if j = i then (1 : F2) else 0) * v j)
        =
      (if i = i then (1 : F2) else 0) * v i := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma dot_eq_zero_of_forall_left (v : ι → F2) (h : ∀ a : ι → F2, dot (ι := ι) a v = 0) :
    v = 0 := by
  funext i
  have := h (fun j : ι => if j = i then (1 : F2) else 0)
  -- This dot product equals `v i`.
  simp [dot_indicator_left (ι := ι) (v := v) (i := i)] at this
  simpa using this

end Dot

/-! ## Dictator subspaces in the tensor model -/

section Dictator

variable (n1 : ℕ) (tailDims : List ℕ)

-- Local instances: treat `Tensor dims` transparently as a function space.
-- These instances exist globally, but making them local here avoids typeclass issues with
-- `abbrev`s.
local instance : AddCommGroup (Tensor (n1 :: tailDims)) :=
  instAddCommGroupTensor (dims := (n1 :: tailDims))

local instance : Module F2 (Tensor (n1 :: tailDims)) :=
  instModuleTensor (dims := (n1 :: tailDims))

local instance : AddCommGroup (Tensor tailDims) :=
  instAddCommGroupTensor (dims := tailDims)

local instance : Module F2 (Tensor tailDims) :=
  instModuleTensor (dims := tailDims)

/-- The dot-product pairing on `Tensor (n1 :: tailDims)`, viewed as functions on its index set. -/
noncomputable def tensorPairing :
    @Pairing (G := Tensor (n1 :: tailDims))
      (instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (instModuleTensor (dims := (n1 :: tailDims))) := by
  classical
  -- Unfold the ambient aliases so we can apply the generic dot pairing on a function space.
  dsimp [Pairing, Tensor]
  exact dotPairing (ι := Idx (n1 :: tailDims))

@[simp] lemma tensorPairing_apply (x y : Tensor (n1 :: tailDims)) :
    tensorPairing n1 tailDims x y = ∑ i : Idx (n1 :: tailDims), x i * y i := by
  classical
  dsimp [tensorPairing, Pairing, Tensor]
  change dotPairing (ι := Idx (n1 :: tailDims)) x y = ∑ i : Idx (n1 :: tailDims), x i * y i
  simp [dotPairing_apply, dot]

/-- The linear map `V1 → G`, `a ↦ a ⊗ y`. -/
noncomputable def tensorHeadLinear (y : Tensor tailDims) : Vec n1 →ₗ[F2] Tensor (n1 :: tailDims) where
  toFun a := tensorHead (n := n1) (dims := tailDims) a y
  map_add' a₁ a₂ := by
    ext idx
    rcases idx with ⟨i, widx⟩
    simp [tensorHead, add_mul]
    rfl
  map_smul' c a := by
    ext idx
    rcases idx with ⟨i, widx⟩
    -- Pointwise scalar multiplication in `Tensor`/`Vec` is multiplication in `F2`.
    change
        tensorHead (n := n1) (dims := tailDims) (c • a) y (i, widx) =
          ((RingHom.id F2) c •
              (tensorHead (n := n1) (dims := tailDims) a y : Idx (n1 :: tailDims) → F2)) (i, widx)
    simp [Pi.smul_apply, tensorHead, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rfl

/-- Dictator-frequency subspace `Λ_y = { a ⊗ y : a ∈ V1 }`. -/
noncomputable def Lambda (y : Tensor tailDims) : Submodule F2 (Tensor (n1 :: tailDims)) :=
  (tensorHeadLinear (n1 := n1) (tailDims := tailDims) y).range

/-- Contraction by `y`: the `V1`-valued map `x(·,y)`. -/
noncomputable def contract (y : Tensor tailDims) (x : Tensor (n1 :: tailDims)) : Vec n1 :=
  fun i : Fin n1 => ∑ widx : Idx tailDims, x (i, widx) * y widx

/-- Contraction by `y` as an `F₂`-linear map. -/
noncomputable def contractLinear (y : Tensor tailDims) : Tensor (n1 :: tailDims) →ₗ[F2] Vec n1 where
  toFun x := contract (n1 := n1) (tailDims := tailDims) y x
  map_add' x₁ x₂ := by
    ext i
    classical
    unfold contract
    change (∑ widx : Idx tailDims, (x₁ + x₂) (i, widx) * y widx) =
      (∑ widx : Idx tailDims, x₁ (i, widx) * y widx) +
        ∑ widx : Idx tailDims, x₂ (i, widx) * y widx
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro widx _hwidx
    change (x₁ (i, widx) + x₂ (i, widx)) * y widx =
      x₁ (i, widx) * y widx + x₂ (i, widx) * y widx
    rw [add_mul]
  map_smul' c x := by
    ext i
    classical
    unfold contract
    -- Factor `c` out of the finite sum.
    have hfactor :
        (∑ widx : Idx tailDims, c * (x (i, widx) * y widx))
          =
        c * (∑ widx : Idx tailDims, x (i, widx) * y widx) := by
      simpa using
        (Finset.mul_sum (s := (Finset.univ : Finset (Idx tailDims)))
          (f := fun widx : Idx tailDims => x (i, widx) * y widx) (a := c)).symm
    calc
      (∑ widx : Idx tailDims, (c • x) (i, widx) * y widx)
          =
        ∑ widx : Idx tailDims, c * x (i, widx) * y widx := by
          -- pointwise scalar multiplication on tensors is pointwise multiplication in `F2`
          refine Fintype.sum_congr _ _ ?_
          intro widx
          change (c * x (i, widx)) * y widx = c * x (i, widx) * y widx
          rfl
      _ = ∑ widx : Idx tailDims, c * (x (i, widx) * y widx) := by
          refine Fintype.sum_congr (fun widx : Idx tailDims => c * x (i, widx) * y widx)
            (fun widx : Idx tailDims => c * (x (i, widx) * y widx)) ?_
          intro widx
          simp [mul_assoc]
      _ = c * (∑ widx : Idx tailDims, x (i, widx) * y widx) := hfactor
      _ = (c • fun i : Fin n1 => ∑ widx : Idx tailDims, x (i, widx) * y widx) i := by
        simp [Pi.smul_apply, smul_eq_mul]

lemma tensorPairing_tensorHead (a : Vec n1) (y : Tensor tailDims) (x : Tensor (n1 :: tailDims)) :
    tensorPairing n1 tailDims (tensorHead (n := n1) (dims := tailDims) a y) x
      =
    dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) y x) := by
  classical
  -- Expand the pairing, unfold `Idx (n1 :: tailDims)` to a product, then Fubini the sum.
  have hfactor (i : Fin n1) :
      (∑ widx : Idx tailDims, a i * (x (i, widx) * y widx))
        =
      a i * (∑ widx : Idx tailDims, x (i, widx) * y widx) := by
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset (Idx tailDims)))
        (f := fun widx : Idx tailDims => x (i, widx) * y widx) (a := a i)).symm
  calc
    tensorPairing n1 tailDims (tensorHead (n := n1) (dims := tailDims) a y) x
        =
      ∑ idx : Idx (n1 :: tailDims),
        tensorHead (n := n1) (dims := tailDims) a y idx * x idx := by
      simp [tensorPairing_apply]
    _ = ∑ p : Fin n1 × Idx tailDims, (a p.1 * y p.2) * x p := by
      simp [tensorHead, Idx]
    _ = ∑ i : Fin n1, ∑ widx : Idx tailDims, (a i * y widx) * x (i, widx) := by
      simpa using
        (Fintype.sum_prod_type (f := fun p : Fin n1 × Idx tailDims => (a p.1 * y p.2) * x p))
    _ = ∑ i : Fin n1, ∑ widx : Idx tailDims, a i * (x (i, widx) * y widx) := by
      refine Fintype.sum_congr _ _ ?_
      intro i
      refine Fintype.sum_congr _ _ ?_
      intro widx
      simp only [mul_assoc, mul_comm]
    _ = ∑ i : Fin n1, a i * ∑ widx : Idx tailDims, x (i, widx) * y widx := by
      refine Fintype.sum_congr _ _ ?_
      intro i
      exact hfactor i
    _ = dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) y x) := by
      simp [dot, contract]

/-- `R y` is the orthogonal complement of `Λ_y` with respect to `tensorPairing`. -/
noncomputable abbrev R (y : Tensor tailDims) : Submodule F2 (Tensor (n1 :: tailDims)) :=
  @LinearMap.BilinForm.orthogonal F2 (Tensor (n1 :: tailDims))
    (by infer_instance) (by infer_instance) (instModuleTensor (dims := (n1 :: tailDims)))
    (tensorPairing n1 tailDims) (Lambda (n1 := n1) (tailDims := tailDims) y)

/-- The orthogonal complement `R_y = Λ_y^⊥` equals the kernel of contraction by `y`. -/
theorem orthogonal_Lambda_eq_ker_contract (y : Tensor tailDims) :
    R (n1 := n1) (tailDims := tailDims) y
      =
    LinearMap.ker (contractLinear (n1 := n1) (tailDims := tailDims) y) := by
  classical
  ext x
  constructor
  · intro hx
    -- Show `contract y x = 0` by dot-product nondegeneracy on `V1`.
    apply (dot_eq_zero_of_forall_left (ι := Fin n1) (v := contract (n1 := n1) (tailDims := tailDims) y x))
    intro a
    -- Use orthogonality with `a ⊗ y ∈ Λ_y`.
    have hmem : tensorHead (n := n1) (dims := tailDims) a y ∈ Lambda (n1 := n1) (tailDims := tailDims) y := by
      refine ⟨a, rfl⟩
    have hx' : ∀ n ∈ Lambda (n1 := n1) (tailDims := tailDims) y, tensorPairing n1 tailDims n x = 0 := by
      change ∀ n ∈ Lambda (n1 := n1) (tailDims := tailDims) y,
        tensorPairing n1 tailDims n x = 0 at hx
      exact hx
    have horth : tensorPairing n1 tailDims (tensorHead (n := n1) (dims := tailDims) a y) x = 0 :=
      hx' _ hmem
    -- Rewrite the pairing as a dot-product against the contraction.
    simpa [tensorPairing_tensorHead (n1 := n1) (tailDims := tailDims)] using horth
  · intro hx
    -- If contraction is zero, then everything in `Λ_y` pairs to zero.
    have hcontract : contract (n1 := n1) (tailDims := tailDims) y x = 0 := by
      simpa [LinearMap.mem_ker, contractLinear] using hx
    change ∀ n ∈ Lambda (n1 := n1) (tailDims := tailDims) y,
      tensorPairing n1 tailDims n x = 0
    intro n hn
    rcases hn with ⟨a, rfl⟩
    -- Since `contract y x = 0`, this dot-product is `0`.
    calc
      tensorPairing n1 tailDims ((tensorHeadLinear (n1 := n1) (tailDims := tailDims) y) a) x
          =
        dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) y x) := by
        simpa [tensorHeadLinear] using
          (tensorPairing_tensorHead (n1 := n1) (tailDims := tailDims) (a := a) (y := y) (x := x))
      _ = 0 := by
        simp [hcontract, dot]

end Dictator

end
