import ForMathlib.LinearAlgebra.SubspaceCount

/-!
# The rank distribution of rectangular matrices over a finite field

A matrix of rank `r` is a tuple of rows spanning an `r`-dimensional
subspace. Count the row spaces and the spanning tuples in each space.
-/

namespace Matrix

variable (K : Type*) [Field K] [Fintype K]

/-- The rank-class count is the product of the row-space count and the
common number of spanning row tuples. -/
theorem natCard_rank_eq_rowSpace (a b r : ℕ) :
    Nat.card {M : Matrix (Fin a) (Fin b) K // M.rank = r} =
      Nat.card {W : Submodule K (Fin b → K) // Module.finrank K W = r} *
        ∏ i : Fin r, (Fintype.card K ^ a - Fintype.card K ^ i.val) := by
  let e : {M : Matrix (Fin a) (Fin b) K // M.rank = r} ≃
      {y : Fin a → Fin b → K // Module.finrank K (Submodule.span K (Set.range y)) = r} :=
    Equiv.subtypeEquivRight (fun M => by rw [Matrix.rank_eq_finrank_span_row]; rfl)
  exact (Nat.card_congr e).trans (ForMathlib.natCard_spanRankTuples (K := K) (E := Fin b → K) a r)

/-- The number of matrices of rank `r` over a finite field, for all
rectangular shapes and all `r`. An impossible rank gives a zero factor. -/
theorem natCard_rank_eq_prod (a b r : ℕ) :
    Nat.card {M : Matrix (Fin a) (Fin b) K // M.rank = r} =
      ((∏ i : Fin r, (Fintype.card K ^ a - Fintype.card K ^ i.val)) *
        (∏ i : Fin r, (Fintype.card K ^ b - Fintype.card K ^ i.val))) /
        ∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) := by
  rw [natCard_rank_eq_rowSpace]
  have hspace := ForMathlib.natCard_submodule_finrank_mul (K := K) (E := Fin b → K) r
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hspace
  have hp : 0 < ∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) :=
    Finset.prod_pos fun i _ =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card i.isLt)
  symm
  apply Nat.div_eq_of_eq_mul_left hp
  rw [← hspace]
  ac_rfl

end Matrix
