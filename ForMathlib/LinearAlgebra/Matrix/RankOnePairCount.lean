import ForMathlib.LinearAlgebra.Matrix.RankCount
import ForMathlib.LinearAlgebra.Matrix.RankOneSubspaces

/-!
# The rank-one addition fibers

For a fixed rank-one output the first summand can run through two linear
families of outer products, with a common line of scalar multiples. Remove
the zero matrix and the output from their union.
-/

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- An ordered two-summand decomposition is determined by its first term. -/
def rankOneTwoSumsEquiv (A : Matrix m n K) :
    {B : Fin 2 → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A} ≃
      {B : Matrix m n K // B.rank = 1 ∧ (A - B).rank = 1} where
  toFun B := ⟨(B.val 0).val, (B.val 0).property, by
    have h := B.property
    rw [Fin.sum_univ_two] at h
    have hc := congrArg (· - (B.val 0).val) h
    rw [add_sub_cancel_left] at hc
    exact hc ▸ (B.val 1).property⟩
  invFun B := ⟨![⟨B.val, B.property.1⟩, ⟨A - B.val, B.property.2⟩], by
    rw [Fin.sum_univ_two]
    exact add_sub_cancel B.val A⟩
  left_inv B := by
    apply Subtype.ext
    have h := B.property
    rw [Fin.sum_univ_two] at h
    funext i
    fin_cases i
    · rfl
    · apply Subtype.ext
      change A - (B.val 0).val = (B.val 1).val
      have hc := congrArg (· - (B.val 0).val) h.symm
      rwa [add_sub_cancel_left] at hc
  right_inv _ := rfl

/-- Exact number of ordered decompositions of a rank-one matrix into
two rank-one matrices over a finite field. -/
theorem natCard_rankOneTwoSums_of_rank_one [Fintype K] (A : Matrix m n K) (hA : A.rank = 1) :
    Nat.card {B : Fin 2 → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A} =
      Fintype.card K ^ Fintype.card m + Fintype.card K ^ Fintype.card n - Fintype.card K - 2 := by
  classical
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_vecMulVec_eq_of_rank_one hA
  let L : Finset (Matrix m n K) := Finset.univ.filter (· ∈ fixedLeftFactor u)
  let R : Finset (Matrix m n K) := Finset.univ.filter (· ∈ fixedRightFactor v)
  let D := ((L ∪ R).erase (vecMulVec u v)).erase 0
  have hA0 : vecMulVec u v ≠ 0 := by simp [hu, hv]
  have hL0 : (0 : Matrix m n K) ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fixedLeftFactor u).zero_mem⟩
  have hLA : vecMulVec u v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, rfl⟩⟩
  have hD (B : Matrix m n K) :
      B.rank = 1 ∧ (vecMulVec u v - B).rank = 1 ↔ B ∈ D := by
    rw [rankOnePair_iff hu hv B]
    simp only [D, L, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  have hcard (S : Submodule K (Matrix m n K)) :
      (Finset.univ.filter (· ∈ S)).card = Fintype.card K ^ Module.finrank K S := by
    rw [← Fintype.card_subtype]
    exact Module.card_eq_pow_finrank
  have hI : (L ∩ R).card = Fintype.card K := by
    have hset : L ∩ R = Finset.univ.filter (· ∈ fixedLeftFactor u ⊓ fixedRightFactor v) := by
      ext B
      simp [L, R]
    rw [hset, hcard, fixedLeftFactor_inf_fixedRightFactor _ _ hu, finrank_span_singleton hA0,
      pow_one]
  have hU := Finset.card_union_add_card_inter L R
  have hL : L.card = Fintype.card K ^ Fintype.card n :=
    (hcard (fixedLeftFactor u)).trans (by rw [finrank_fixedLeftFactor hu])
  have hR : R.card = Fintype.card K ^ Fintype.card m :=
    (hcard (fixedRightFactor v)).trans (by rw [finrank_fixedRightFactor hv])
  rw [hI, hL, hR] at hU
  have h0 : (0 : Matrix m n K) ∈ (L ∪ R).erase (vecMulVec u v) :=
    Finset.mem_erase.mpr ⟨hA0.symm, Finset.mem_union_left R hL0⟩
  rw [Nat.card_congr (rankOneTwoSumsEquiv _), Nat.card_congr (Equiv.subtypeEquivRight hD),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  dsimp only [D]
  rw [Finset.card_erase_of_mem h0,
    Finset.card_erase_of_mem (Finset.mem_union_left R hLA)]
  omega

/-- Two rank-one matrices cannot sum to a matrix of rank above two. -/
theorem natCard_rankOneTwoSums_of_two_lt_rank
    (A : Matrix m n K) (hA : 2 < A.rank) :
    Nat.card {B : Fin 2 → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A} = 0 := by
  have hempty : IsEmpty {B : Fin 2 → {M : Matrix m n K // M.rank = 1} //
      ∑ i, (B i).val = A} := by
    refine ⟨fun B => hA.not_ge ?_⟩
    obtain ⟨u, v, _, _, hu⟩ := exists_vecMulVec_eq_of_rank_one (B.val 0).property
    obtain ⟨x, y, _, _, hx⟩ := exists_vecMulVec_eq_of_rank_one (B.val 1).property
    have hB := B.property
    rw [Fin.sum_univ_two] at hB
    have hsum : vecMulVec u v + vecMulVec x y = A := (congrArg₂ (· + ·) hu hx).trans hB
    have hle := rank_sum_vecMulVec_le (![u, x] : Fin 2 → m → K) (![v, y] : Fin 2 → n → K)
    rw [Fin.sum_univ_two] at hle
    change (vecMulVec u v + vecMulVec x y).rank ≤ 2 at hle
    rwa [hsum] at hle
  exact Nat.card_of_isEmpty

/-- The fiber at zero is determined by the first summand, since the
second is its negative. -/
theorem natCard_rankOneTwoSums_zero [Fintype K] :
    Nat.card {B : Fin 2 → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = 0} =
      ((Fintype.card K ^ Fintype.card m - 1) * (Fintype.card K ^ Fintype.card n - 1)) /
        (Fintype.card K - 1) := by
  classical
  rw [Nat.card_congr (rankOneTwoSumsEquiv (0 : Matrix m n K))]
  have hneg (B : Matrix m n K) : (-B).rank = B.rank := by
    rw [← neg_one_smul K B]
    exact rank_smul_of_mem_nonZeroDivisors B (by simp)
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun B => B.rank = 1)
    (fun B : Matrix m n K => by simp [hneg]))]
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let e : Matrix m n K ≃ Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) K := reindex em en
  rw [Nat.card_congr (e.subtypeEquiv (p := fun B => B.rank = 1)
    (q := fun B => B.rank = 1) (fun B => by
      change _ ↔ (reindex em en B).rank = 1
      rw [rank_reindex])),
    natCard_rank_eq_prod, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
  simp

/-- Size of the ordered rank-one addition fiber at rank r in a-by-b
matrices over a field of cardinality q. -/
def rankOneTwoSumsFiberSize (q a b r : ℕ) : ℕ :=
  if r = 0 then ((q ^ a - 1) * (q ^ b - 1)) / (q - 1)
  else if r = 1 then q ^ a + q ^ b - q - 2
  else if r = 2 then q * (q + 1)
  else 0

/-- Exact sizes of all fibers of addition on ordered rank-one matrices
over a finite field. -/
theorem natCard_rankOneTwoSums [Fintype K] (A : Matrix m n K) :
    Nat.card {B : Fin 2 → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A} =
      rankOneTwoSumsFiberSize (Fintype.card K) (Fintype.card m) (Fintype.card n) A.rank := by
  unfold rankOneTwoSumsFiberSize
  split_ifs with h0 h1 h2
  · obtain rfl := (rank_eq_zero_iff_eq_zero A).mp h0
    exact natCard_rankOneTwoSums_zero
  · exact natCard_rankOneTwoSums_of_rank_one A h1
  · exact natCard_rankOneSums_rank_two A h2
  · exact natCard_rankOneTwoSums_of_two_lt_rank A (by omega)

end Matrix
