import Boolean.FiniteGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Abel

/-!
# Coset averaging utilities

This file provides a decomposition of `Probability.avg` over cosets of an `AddSubgroup`.

For a finite additive commutative group `G` and a subgroup `R ≤ G`, we choose a representative
`repr : G ⧸ R → G` and define a coordinate `coord : G → R` such that

`repr (mk x) + coord x = x`.

This yields an equivalence `(G ⧸ R) × R ≃ G`, and therefore:

`E_x[h x] = E_q E_z [ h (repr q + z) ]`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace UST

/-- The uniform average is invariant under reindexing along an equivalence. -/
lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    Probability.avg f = Probability.avg (fun a : α => f (e a)) := by
  classical
  unfold Probability.avg
  have hsum : (∑ x : β, f x) = ∑ a : α, f (e a) := by
    simpa using (Equiv.sum_comp e (g := f)).symm
  have hcard : (Fintype.card β : ℝ) = (Fintype.card α : ℝ) := by
    have : (Fintype.card α : ℝ) = (Fintype.card β : ℝ) := by
      simpa using congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_congr e)
    simpa using this.symm
  simp [hsum, hcard]

/-- The uniform average over a product is the iterated average. -/
lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    Probability.avg f = Probability.avg (fun a : α => Probability.avg (fun b : β => f (a, b))) := by
  classical
  unfold Probability.avg
  simp only [Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  have hsumDiv :
      (∑ a : α, (∑ b : β, f (a, b)) / (Fintype.card β : ℝ))
        =
      (∑ a : α, ∑ b : β, f (a, b)) / (Fintype.card β : ℝ) := by
    simpa using
      (Finset.sum_div (s := (Finset.univ : Finset α))
        (f := fun a : α => (∑ b : β, f (a, b))) (a := (Fintype.card β : ℝ))).symm
  rw [hsumDiv]
  simp [div_div]
  rw [mul_comm (↑(Fintype.card β) : ℝ) (↑(Fintype.card α) : ℝ)]

end UST

section

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable (R : AddSubgroup G)

local notation "Q" => G ⧸ R

-- Instances on `R` as a subtype.
local instance : DecidablePred (fun x : G => x ∈ R) := Classical.decPred _
local instance : Fintype R := by
  classical
  infer_instance

/-- A noncomputable representative for a coset. -/
noncomputable def repr (q : Q) : G := Quotient.out q

omit [Fintype G] in
@[simp] lemma mk_repr (q : Q) : (QuotientAddGroup.mk (repr (R := R) q) : Q) = q := by
  simp [repr]

omit [Fintype G] in
lemma mk_repr_add (q : Q) (z : R) : (QuotientAddGroup.mk (repr (R := R) q + z) : Q) = q := by
  -- Adding an element of `R` does not change the coset.
  have hsub : (repr (R := R) q + z) - repr (R := R) q ∈ R := by
    simp only [add_sub_cancel_left, SetLike.coe_mem]
  have : (QuotientAddGroup.mk (repr (R := R) q + z) : Q) =
      QuotientAddGroup.mk (repr (R := R) q) := by
    exact (QuotientAddGroup.eq_iff_sub_mem (N := R)).2 (by
      simp only [add_comm, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero, SetLike.coe_mem])
  simp only [SetLike.coe_mem, QuotientAddGroup.mk_add_of_mem, mk_repr (R := R) q]

/-- The coordinate of `x` in its coset: `x - repr(mk x)` viewed as an element of `R`. -/
noncomputable def coord (x : G) : R := by
  classical
  let q : Q := QuotientAddGroup.mk x
  refine ⟨x - repr (R := R) q, ?_⟩
  have : (QuotientAddGroup.mk x : Q) = QuotientAddGroup.mk (repr (R := R) q) := by
    simp only [mk_repr, q]
  exact (QuotientAddGroup.eq_iff_sub_mem (N := R)).1 this

omit [Fintype G] in
lemma repr_add_coord (x : G) :
    repr (R := R) (QuotientAddGroup.mk x) + (coord (R := R) x : G) = x := by
  classical
  unfold coord
  simp only [repr, sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]

omit [Fintype G] in
lemma coord_repr_add (q : Q) (z : R) :
    coord (R := R) (repr (R := R) q + z) = z := by
  classical
  ext
  -- `coord x = x - repr(mk x)`, and `mk (repr q + z) = q`.
  have hmk : (QuotientAddGroup.mk (repr (R := R) q + z) : Q) = q := mk_repr_add (R := R) q z
  have hre :
      repr (R := R) (QuotientAddGroup.mk (repr (R := R) q + z) : Q) = repr (R := R) q :=
    congrArg (fun q' : Q => repr (R := R) q') hmk
  change (repr (R := R) q + (z : G)) - repr (R := R) (QuotientAddGroup.mk (repr (R := R) q + z) : Q) = z
  simp only [SetLike.coe_mem, QuotientAddGroup.mk_add_of_mem, mk_repr, add_sub_cancel_left]

/-- The coset decomposition equivalence `(G ⧸ R) × R ≃ G`. -/
noncomputable def decompEquiv : (Q × R) ≃ G :=
  { toFun := fun qr => repr (R := R) qr.1 + qr.2
    invFun := fun x => (QuotientAddGroup.mk x, coord (R := R) x)
    left_inv := by
      classical
      rintro ⟨q, z⟩
      apply Prod.ext
      · -- Coset component.
        exact mk_repr_add (R := R) q z
      · -- Coordinate component.
        exact coord_repr_add (R := R) q z
    right_inv := by
      classical
      intro x
      -- `repr(mk x) + coord x = x`.
      simpa using (repr_add_coord (R := R) x) }

/-- **Averaging over cosets.**  The average of `h` over `G` is the average over cosets `q` of `R` of
the average of `h (repr q + z)` over `z ∈ R`. -/
lemma avg_eq_avg_coset (h : G → ℝ) :
    Probability.avg h =
      Probability.avg (fun q : Q => Probability.avg (fun z : R => h (repr (R := R) q + z))) := by
  classical
  -- reindex `avg` along `decompEquiv`, then average over the product
  calc
    Probability.avg h
        =
      Probability.avg (fun qr : Q × R => h (decompEquiv (R := R) qr)) := by
        simpa using (UST.avg_equiv (e := decompEquiv (R := R)) (f := h))
    _ =
      Probability.avg (fun q : Q => Probability.avg (fun z : R => h (repr (R := R) q + z))) := by
        simp [decompEquiv, UST.avg_prod]

end

end

end
end UniqueGames
