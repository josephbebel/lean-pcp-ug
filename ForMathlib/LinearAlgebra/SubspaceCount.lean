import ForMathlib.LinearAlgebra.SpanningTuples

/-!
# Counting subspaces over a finite field

Group ordered tuples by their span. At the dimension of the span the fiber
counts are counts of ordered bases, giving the product formula for the
number of subspaces of fixed dimension.
-/

namespace ForMathlib

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A tuple with a prescribed span dimension determines the submodule that
it spans and an element of that exact-span fiber. -/
def spanRankTuplesEquiv (ι : Type*) (r : ℕ) :
    {y : ι → E // Module.finrank K (Submodule.span K (Set.range y)) = r} ≃
      (Σ M : {M : Submodule K E // Module.finrank K M = r},
        {y : ι → E // Submodule.span K (Set.range y) = M.val}) where
  toFun y := ⟨⟨Submodule.span K (Set.range y.val), y.property⟩, ⟨y.val, rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨M, _⟩, ⟨y, hy⟩⟩
    change Submodule.span K (Set.range y) = M at hy
    subst M
    rfl

variable [Fintype K] [Finite E]

/-- Count tuples of fixed span dimension as the number of such submodules
times the common count of tuples spanning one of them. -/
theorem natCard_spanRankTuples (b r : ℕ) :
    Nat.card {y : Fin b → E // Module.finrank K (Submodule.span K (Set.range y)) = r} =
      Nat.card {M : Submodule K E // Module.finrank K M = r} *
        ∏ i : Fin r, (Fintype.card K ^ b - Fintype.card K ^ i.val) := by
  classical
  let _ : Finite (Submodule K E) :=
    Finite.of_injective (fun M : Submodule K E => (M : Set E)) SetLike.coe_injective
  let _ := Fintype.ofFinite {M : Submodule K E // Module.finrank K M = r}
  rw [Nat.card_congr (spanRankTuplesEquiv (K := K) (E := E) (Fin b) r), Nat.card_sigma]
  have hf (M : {M : Submodule K E // Module.finrank K M = r}) :
      Nat.card {y : Fin b → E // Submodule.span K (Set.range y) = M.val} =
        ∏ i : Fin r, (Fintype.card K ^ b - Fintype.card K ^ i.val) := by
    exact (natCard_spanningTuples M.val b).trans
      (congrArg (fun d => ∏ i : Fin d, (Fintype.card K ^ b - Fintype.card K ^ i.val)) M.property)
  simp only [hf, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- Counting independent tuples by their span gives the Gaussian binomial
product identity, with the common ordered-basis factor on the left. -/
theorem natCard_submodule_finrank_mul (r : ℕ) :
    Nat.card {M : Submodule K E // Module.finrank K M = r} *
        (∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val)) =
      ∏ i : Fin r, (Fintype.card K ^ Module.finrank K E - Fintype.card K ^ i.val) := by
  rw [← natCard_spanRankTuples (K := K) (E := E) r r,
    ← natCard_independentTuples (K := K) (E := E) r]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun y => by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact eq_comm))

/-- The number of subspaces of dimension `r` in a finite vector space. -/
theorem natCard_submodule_finrank (r : ℕ) :
    Nat.card {M : Submodule K E // Module.finrank K M = r} =
      (∏ i : Fin r, (Fintype.card K ^ Module.finrank K E - Fintype.card K ^ i.val)) /
        ∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) := by
  have hp : 0 < ∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) :=
    Finset.prod_pos fun i _ =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card i.isLt)
  exact (Nat.div_eq_of_eq_mul_left hp (natCard_submodule_finrank_mul (K := K) (E := E) r).symm).symm

end ForMathlib
