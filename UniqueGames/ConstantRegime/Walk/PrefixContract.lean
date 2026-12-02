import UniqueGames.Walk.Mixed
import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# ConstantRegime: prefix contraction for concatenated tensor dimensions

This file provides small utilities for working with tensors on concatenated dimension lists
`dims₁ ++ dims₂`:

* an explicit constructor `appendIdx` inverse to `splitIdx`,
* an `Equiv` between `Idx (dims₁ ++ dims₂)` and `Idx dims₁ × Idx dims₂`,
* a "prefix contraction" operator

`prefixContract dims₁ dims₂ p s : Tensor dims₂`

which contracts `s : Tensor (dims₁ ++ dims₂)` against a prefix tensor `p : Tensor dims₁`,
and a basic pairing identity with `tensorConcat`.

This is used in the `C_j` component analysis (to turn `dot`/contraction expressions into tail
`pureBias` statements on the suffix).
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable (dims₁ dims₂ : List ℕ)

/-- Append indices for concatenated dimension lists (inverse to `splitIdx`). -/
def appendIdx : (dims₁ dims₂ : List ℕ) → Idx dims₁ → Idx dims₂ → Idx (dims₁ ++ dims₂)
  | [], _dims₂, _idx₁, idx₂ => idx₂
  | _n :: ns, dims₂, idx₁, idx₂ => (idx₁.1, appendIdx ns dims₂ idx₁.2 idx₂)

@[simp] lemma splitIdx_appendIdx (idx₁ : Idx dims₁) (idx₂ : Idx dims₂) :
    splitIdx dims₁ dims₂ (appendIdx dims₁ dims₂ idx₁ idx₂) = (idx₁, idx₂) := by
  induction dims₁ with
  | nil =>
      cases idx₁
      simp [appendIdx, splitIdx]
  | cons n ns ih =>
      cases idx₁ with
      | mk i idx₁ =>
          simp [appendIdx, splitIdx, ih]

@[simp] lemma appendIdx_splitIdx (idx : Idx (dims₁ ++ dims₂)) :
    appendIdx dims₁ dims₂ (splitIdx dims₁ dims₂ idx).1 (splitIdx dims₁ dims₂ idx).2 = idx := by
  induction dims₁ with
  | nil =>
      simp [appendIdx, splitIdx]
  | cons n ns ih =>
      cases idx with
      | mk i idx =>
          simp [appendIdx, splitIdx, ih]
          rfl

/-- Equivalence between `Idx (dims₁ ++ dims₂)` and `Idx dims₁ × Idx dims₂`. -/
noncomputable def splitIdxEquiv : Idx (dims₁ ++ dims₂) ≃ Idx dims₁ × Idx dims₂ where
  toFun idx := splitIdx dims₁ dims₂ idx
  invFun p := appendIdx dims₁ dims₂ p.1 p.2
  left_inv idx := by
    simp [appendIdx_splitIdx (dims₁ := dims₁) (dims₂ := dims₂)]
  right_inv p := by
    rcases p with ⟨idx₁, idx₂⟩
    simp [splitIdx_appendIdx (dims₁ := dims₁) (dims₂ := dims₂)]

@[simp] lemma splitIdxEquiv_symm_apply (idx₁ : Idx dims₁) (idx₂ : Idx dims₂) :
    (splitIdxEquiv (dims₁ := dims₁) (dims₂ := dims₂)).symm (idx₁, idx₂) =
      appendIdx dims₁ dims₂ idx₁ idx₂ := by
  rfl

/-- Contract a tensor on `dims₁ ++ dims₂` against a prefix tensor on `dims₁`, yielding a suffix
tensor on `dims₂`. -/
noncomputable def prefixContract (p : Tensor dims₁) (s : Tensor (dims₁ ++ dims₂)) : Tensor dims₂ :=
  fun idx₂ : Idx dims₂ =>
    ∑ idx₁ : Idx dims₁, p idx₁ * s (appendIdx dims₁ dims₂ idx₁ idx₂)

lemma prefixContract_add (p : Tensor dims₁) (s₁ s₂ : Tensor (dims₁ ++ dims₂)) :
    prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p (s₁ + s₂)
      =
    prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p s₁ +
      prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p s₂ := by
  classical
  funext idx₂
  simp [prefixContract, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma prefixContract_smul (p : Tensor dims₁) (c : F2) (s : Tensor (dims₁ ++ dims₂)) :
    prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p (c • s)
      =
    c • prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p s := by
  classical
  funext idx₂
  -- Expand, rewrite pointwise, then pull `c` out of the sum.
  unfold prefixContract
  -- First rewrite each summand as `c * (...)`.
  have hrew :
      (∑ idx₁ : Idx dims₁, p idx₁ * (c • s) (appendIdx dims₁ dims₂ idx₁ idx₂))
        =
      ∑ idx₁ : Idx dims₁, c * (p idx₁ * s (appendIdx dims₁ dims₂ idx₁ idx₂)) := by
    refine Finset.sum_congr rfl ?_
    intro idx₁ _hidx₁
    -- `c • s = c * s` pointwise, and commute/associate in `F2`.
    simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [hrew]
  -- Now use `mul_sum` in reverse.
  simpa [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    (Finset.mul_sum (s := (Finset.univ : Finset (Idx dims₁)))
      (f := fun idx₁ : Idx dims₁ => p idx₁ * s (appendIdx dims₁ dims₂ idx₁ idx₂)) (a := c)).symm

noncomputable def prefixContractLinear (p : Tensor dims₁) : Tensor (dims₁ ++ dims₂) →ₗ[F2] Tensor dims₂ where
  toFun s := prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p s
  map_add' s₁ s₂ := by
    ext idx₂
    simp [prefixContract_add (dims₁ := dims₁) (dims₂ := dims₂)]
  map_smul' c s := by
    ext idx₂
    -- Apply the functional identity at `idx₂`.
    change prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p (c • s) idx₂ =
      c * prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p s idx₂
    simpa using
      congrArg (fun f : Tensor dims₂ => f idx₂)
        (prefixContract_smul (dims₁ := dims₁) (dims₂ := dims₂) (p := p) (c := c) (s := s))

lemma tensorConcat_appendIdx (p : Tensor dims₁) (t : Tensor dims₂) (idx₁ : Idx dims₁) (idx₂ : Idx dims₂) :
    tensorConcat dims₁ dims₂ p t (appendIdx dims₁ dims₂ idx₁ idx₂) = p idx₁ * t idx₂ := by
  simp [tensorConcat, splitIdx_appendIdx (dims₁ := dims₁) (dims₂ := dims₂)]

lemma fintype_sum_mul_right {R ι : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι]
    (f : ι → R) (a : R) :
    (∑ i, f i) * a = ∑ i, f i * a := by
  classical
  simpa using (Finset.sum_mul (s := (Finset.univ : Finset ι)) (f := f) (a := a))

lemma fintype_sum_sum_swap {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) :
    (∑ a, ∑ b, f a b) = ∑ b, ∑ a, f a b := by
  classical
  -- Convert to a sum over a product type and reindex via `Equiv.prodComm`.
  have h₁ :
      (∑ a, ∑ b, f a b) = ∑ p : α × β, f p.1 p.2 := by
    simpa using (Fintype.sum_prod_type (fun p : α × β => f p.1 p.2)).symm
  have h₂ :
      (∑ p : α × β, f p.1 p.2) = ∑ p : β × α, f p.2 p.1 := by
    simpa using
      (Equiv.sum_comp (Equiv.prodComm α β).symm (g := fun p : α × β => f p.1 p.2)).symm
  have h₃ :
      (∑ p : β × α, f p.2 p.1) = ∑ b, ∑ a, f a b := by
    simpa using (Fintype.sum_prod_type (fun p : β × α => f p.2 p.1))
  exact h₁.trans (h₂.trans h₃)

theorem tensorPairingDims_tensorConcat_eq_tensorPairingDims_prefixContract
    (p : Tensor dims₁) (s : Tensor (dims₁ ++ dims₂)) (t : Tensor dims₂) :
    tensorPairingDims (dims₁ ++ dims₂) s (tensorConcat dims₁ dims₂ p t)
      =
    tensorPairingDims dims₂ (prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p s) t := by
  classical
  -- Expand both pairings.
  simp [tensorPairingDims_apply, prefixContract]
  -- Reindex the sum over `Idx (dims₁ ++ dims₂)` as a sum over `Idx dims₁ × Idx dims₂`.
  let e : (Idx dims₁ × Idx dims₂) ≃ Idx (dims₁ ++ dims₂) :=
    (splitIdxEquiv (dims₁ := dims₁) (dims₂ := dims₂)).symm
  have hsum :
      (∑ idx : Idx (dims₁ ++ dims₂), s idx * tensorConcat dims₁ dims₂ p t idx)
        =
      ∑ pr : Idx dims₁ × Idx dims₂,
        s (e pr) * tensorConcat dims₁ dims₂ p t (e pr) := by
    simpa [e] using (Equiv.sum_comp e (g := fun idx => s idx * tensorConcat dims₁ dims₂ p t idx)).symm
  rw [hsum]
  -- Expand `tensorConcat` on appended indices and regroup.
  simp [e, tensorConcat_appendIdx (dims₁ := dims₁) (dims₂ := dims₂), mul_left_comm, mul_comm,
    Fintype.sum_prod_type]
  -- Distribute the left multiplication by `t idx₂` over the inner sum.
  have hdist :
      (∑ idx₂ : Idx dims₂, t idx₂ * ∑ idx₁ : Idx dims₁,
          p idx₁ * s (appendIdx dims₁ dims₂ idx₁ idx₂))
        =
      (∑ idx₂ : Idx dims₂, ∑ idx₁ : Idx dims₁,
          t idx₂ * (p idx₁ * s (appendIdx dims₁ dims₂ idx₁ idx₂))) := by
    refine Fintype.sum_congr _ _ ?_
    intro idx₂
    -- `a * ∑ i, f i = ∑ i, a * f i`.
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset (Idx dims₁)))
        (f := fun idx₁ : Idx dims₁ =>
          p idx₁ * s (appendIdx dims₁ dims₂ idx₁ idx₂))
        (a := t idx₂))
  rw [hdist]
  -- Swap the order of summation to match the left-hand side.
  have hswap := fintype_sum_sum_swap (f := fun idx₂ : Idx dims₂ => fun idx₁ : Idx dims₁ =>
    t idx₂ * (p idx₁ * s (appendIdx dims₁ dims₂ idx₁ idx₂)))
  -- Finish by commutativity/associativity.
  simpa [mul_assoc, mul_left_comm, mul_comm] using hswap.symm

end

end

end UniqueGames.ConstantRegime
