import ForMathlib.Algebra.BigOperators.NonzeroPairs
import ForMathlib.LinearAlgebra.Matrix.RankOneSum
import ForMathlib.LinearAlgebra.Matrix.RankOneWalk
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# The bilinear-forms graph over a finite field

The neighbors of a matrix are its translates by rank-one matrices.
Every rank-one increment has q − 1 nonzero outer-product factorizations.
Removing the zero row and column from the outer-product walk yields the
adjacency spectrum, including the case of an empty row or column set.
-/

open Classical
open scoped BigOperators

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype K] [Fintype m] [Fintype n]

/-- Group a sum over pairs of nonzero vectors by their outer product.
Each rank-one matrix occurs exactly q − 1 times. -/
theorem sum_nonzero_vecMulVec {M : Type*} [AddCommMonoid M] (f : Matrix m n K → M) :
    (∑ u : {u : m → K // u ≠ 0}, ∑ v : {v : n → K // v ≠ 0},
      f (vecMulVec u.val v.val)) =
        (Fintype.card K - 1) • ∑ A : {A : Matrix m n K // A.rank = 1}, f A.val := by
  let output (uv : {u : m → K // u ≠ 0} × {v : n → K // v ≠ 0}) :
      {A : Matrix m n K // A.rank = 1} :=
    ⟨vecMulVec uv.1.val uv.2.val, rank_vecMulVec_of_ne_zero uv.1.property uv.2.property⟩
  have hcard (A : {A : Matrix m n K // A.rank = 1}) :
      (Finset.univ.filter (fun uv => output uv = A)).card = Fintype.card K - 1 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have e := Equiv.subtypeEquivRight (fun uv => Subtype.ext_iff (a1 := output uv) (a2 := A))
    exact (Nat.card_congr e).trans (natCard_vecMulVec_eq A.val A.property)
  rw [← Fintype.sum_prod_type (f := fun uv => f (output uv).val), Finset.smul_sum]
  change (∑ uv, f (output uv).val) = _
  rw [← Finset.sum_fiberwise (Finset.univ) output (fun uv => f (output uv).val)]
  apply Finset.sum_congr rfl
  intro A _
  calc
    _ = ∑ uv ∈ Finset.univ.filter (fun uv => output uv = A), f A.val := by
      apply Finset.sum_congr rfl
      intro uv h
      rw [(Finset.mem_filter.mp h).2]
    _ = _ := by rw [Finset.sum_const, hcard]

/-- Difference of rank one defines the bilinear-forms graph. -/
def rankOneGraph : SimpleGraph (Matrix m n K) where
  Adj A B := (B - A).rank = 1
  symm := ⟨by
    intro A B h
    have hneg : (-(B - A)).rank = (B - A).rank := by
      rw [← neg_one_smul K (B - A)]
      exact rank_smul_of_mem_nonZeroDivisors _ (by simp)
    rw [neg_sub] at hneg
    exact hneg.trans h⟩
  loopless := ⟨by intro A h; change (A - A).rank = 1 at h; simp at h⟩

/-- Translating rank-one increments by the center lists its neighbors
without repetitions. -/
def rankOneGraphNeighborEquiv (T : Matrix m n K) :
    {A : Matrix m n K // A.rank = 1} ≃ (rankOneGraph (K := K)).neighborSet T where
  toFun A := ⟨T + A.val, by
    change (T + A.val - T).rank = 1
    simpa only [add_sub_cancel_left] using A.property⟩
  invFun U := ⟨U.val - T, U.property⟩
  left_inv A := Subtype.ext (add_sub_cancel_left T A.val)
  right_inv U := Subtype.ext (add_sub_cancel T U.val)

/-- The number of rank-one matrices over a field of size q is
`(q^a - 1) (q^b - 1) / (q - 1)`. -/
theorem card_rank_eq_one :
    Fintype.card {A : Matrix m n K // A.rank = 1} =
      ((Fintype.card K ^ Fintype.card m - 1) * (Fintype.card K ^ Fintype.card n - 1)) /
        (Fintype.card K - 1) := by
  have h := sum_nonzero_vecMulVec (fun _ : Matrix m n K => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one,
    Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fun] at h
  rw [h, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt Fintype.one_lt_card)]

/-- The bilinear-forms graph is regular, with degree equal to the number of rank-one matrices. -/
theorem rankOneGraph_degree (T : Matrix m n K)
    [Fintype ((rankOneGraph (K := K)).neighborSet T)] :
    (rankOneGraph (K := K)).degree T = Fintype.card {A : Matrix m n K // A.rank = 1} := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (rankOneGraphNeighborEquiv T).symm

variable {R : Type*} [Field R]

/-- The unnormalized rank-one adjacency operator. -/
noncomputable def rankOneAdjacency : (Matrix m n K → R) →ₗ[R] Matrix m n K → R where
  toFun f T := ∑ A : {A : Matrix m n K // A.rank = 1}, f (T + A.val)
  map_add' f g := by
    funext T
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The operator agrees with multiplication by the simple graph's adjacency matrix. -/
theorem rankOneAdjacency_eq_adjMatrix_mulVec
    [DecidableRel (rankOneGraph (K := K) (m := m) (n := n)).Adj]
    (f : Matrix m n K → R) (T : Matrix m n K) :
    rankOneAdjacency f T = ((rankOneGraph (K := K) (m := m) (n := n)).adjMatrix R *ᵥ f) T := by
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  rw [Finset.sum_subtype _ (fun U => SimpleGraph.mem_neighborFinset _ _ _)]
  exact (rankOneGraphNeighborEquiv T).sum_comp (fun U => f U.val)

/-- Average over the neighbors in the bilinear-forms graph.
When its degree is zero this is the zero operator. -/
noncomputable def rankOneNeighborWalk : (Matrix m n K → R) →ₗ[R] Matrix m n K → R :=
  ((Fintype.card {A : Matrix m n K // A.rank = 1} : R)⁻¹) • rankOneAdjacency

variable [CharZero R]

/-- The normalized operator averages over the rank-one increments. -/
theorem rankOneNeighborWalk_apply (f : Matrix m n K → R) (T : Matrix m n K) :
    rankOneNeighborWalk f T = 𝔼 A : {A : Matrix m n K // A.rank = 1}, f (T + A.val) := by
  unfold rankOneNeighborWalk
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rfl

/-- The unnormalized bilinear-forms graph eigenvalue. Here q is the
field size, a and b are the matrix dimensions, and r is the frequency rank. -/
def rankOneAdjacencyEigenvalue (q a b r : ℕ) : R :=
  ((q : R) ^ a * (q : R) ^ b * ((q : R) ^ r)⁻¹ - (q : R) ^ a - (q : R) ^ b + 1) / ((q : R) - 1)

/-- The character sum over all rank-one matrices is the corresponding adjacency eigenvalue. -/
theorem sum_frobeniusChar_rankOne (ψ : AddChar K R) (hψ : ψ ≠ 0) (A : Matrix m n K) :
    (∑ B : {B : Matrix m n K // B.rank = 1}, frobeniusChar ψ A B.val) =
      rankOneAdjacencyEigenvalue (Fintype.card K) (Fintype.card m) (Fintype.card n) A.rank := by
  let q : R := Fintype.card K
  have hq : q - 1 ≠ 0 := by
    rw [sub_ne_zero]
    change (Fintype.card K : R) ≠ 1
    exact_mod_cast Fintype.one_lt_card (α := K) |>.ne'
  have hsum := sum_nonzero_vecMulVec (frobeniusChar ψ A)
  have hout := rankOneOuterWalk_frobeniusChar ψ hψ A (0 : Matrix m n K)
  change (𝔼 v : n → K, 𝔼 u : m → K, frobeniusChar ψ A (0 + vecMulVec u v)) = _ at hout
  simp only [zero_add, AddChar.map_zero_eq_one, mul_one, Fintype.expect_eq_sum_div_card,
    ← Finset.sum_div, div_div, Fintype.card_fun, Nat.cast_pow] at hout
  have hnonzero := ForMathlib.sum_nonzero_pairs
    (fun (u : m → K) (v : n → K) => frobeniusChar ψ A (vecMulVec u v)) 1
    (fun _ => by simp) (fun _ => by simp)
  rw [hsum, Finset.sum_comm] at hnonzero
  simp only [nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow, mul_one,
    Nat.cast_sub (Nat.le_of_lt Fintype.one_lt_card), Nat.cast_one] at hnonzero
  have hcardM : q ^ Fintype.card m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hcardN : q ^ Fintype.card n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have htotal := (div_eq_iff (mul_ne_zero hcardM hcardN)).mp hout
  rw [htotal] at hnonzero
  unfold rankOneAdjacencyEigenvalue
  apply (eq_div_iff hq).mpr
  rw [mul_comm]
  exact hnonzero.trans (by ring)

/-- The exact unnormalized eigenvalue for every character of the graph. -/
theorem rankOneAdjacency_frobeniusChar (ψ : AddChar K R) (hψ : ψ ≠ 0) (A T : Matrix m n K) :
    rankOneAdjacency (frobeniusChar ψ A) T =
      rankOneAdjacencyEigenvalue (Fintype.card K) (Fintype.card m) (Fintype.card n) A.rank *
        frobeniusChar ψ A T := by
  change (∑ B : {B : Matrix m n K // B.rank = 1}, frobeniusChar ψ A (T + B.val)) = _
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [sum_frobeniusChar_rankOne ψ hψ A, mul_comm]

/-- In the uniform neighbor walk the adjacency eigenvalue is divided by the graph degree. -/
theorem rankOneNeighborWalk_frobeniusChar (ψ : AddChar K R) (hψ : ψ ≠ 0)
    (A T : Matrix m n K) :
    rankOneNeighborWalk (frobeniusChar ψ A) T =
      (rankOneAdjacencyEigenvalue (Fintype.card K) (Fintype.card m) (Fintype.card n) A.rank /
        Fintype.card {B : Matrix m n K // B.rank = 1}) * frobeniusChar ψ A T := by
  unfold rankOneNeighborWalk
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, rankOneAdjacency_frobeniusChar ψ hψ]
  rw [div_eq_inv_mul, mul_assoc]

/-- In the basis of matrix characters the adjacency operator is diagonal. -/
theorem rankOneAdjacency_toMatrix (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    LinearMap.toMatrix (frobeniusCharBasis ψ hψ) (frobeniusCharBasis ψ hψ) (rankOneAdjacency (R := ℂ)) =
      diagonal (fun A : Matrix m n K =>
        rankOneAdjacencyEigenvalue (R := ℂ) (Fintype.card K) (Fintype.card m) (Fintype.card n) A.rank) := by
  ext A B
  have hB : rankOneAdjacency (frobeniusCharBasis ψ hψ B) =
      rankOneAdjacencyEigenvalue (R := ℂ) (Fintype.card K) (Fintype.card m) (Fintype.card n) B.rank •
        frobeniusCharBasis ψ hψ B := by
    funext T
    simp only [frobeniusCharBasis_apply, Pi.smul_apply, smul_eq_mul, rankOneAdjacency_frobeniusChar ψ hψ]
  rw [LinearMap.toMatrix_apply, hB, map_smul, Module.Basis.repr_self]
  by_cases h : A = B
  · subst A
    simp
  · simp [diagonal_apply_ne _ h, Ne.symm h]

/-- The characteristic polynomial of rank-one adjacency has one factor per rank,
with multiplicity given by the number of matrices of that rank. -/
theorem rankOneAdjacency_charpoly_rank (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    (rankOneAdjacency (K := K) (m := m) (n := n) (R := ℂ)).charpoly =
      ∏ r ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
        (Polynomial.X - Polynomial.C
          (rankOneAdjacencyEigenvalue (Fintype.card K) (Fintype.card m) (Fintype.card n) r)) ^
          Nat.card {A : Matrix m n K // A.rank = r} := by
  rw [← LinearMap.charpoly_toMatrix _ (frobeniusCharBasis ψ hψ), rankOneAdjacency_toMatrix ψ hψ,
    charpoly_diagonal]
  symm
  let t := Finset.range (min (Fintype.card m) (Fintype.card n) + 1)
  have hmap (A : Matrix m n K) : A.rank ∈ t :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min A.rank_le_card_height A.rank_le_card_width))
  let factor (r : ℕ) : Polynomial ℂ := Polynomial.X - Polynomial.C
    (rankOneAdjacencyEigenvalue (Fintype.card K) (Fintype.card m) (Fintype.card n) r)
  have h := Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (g := fun A : Matrix m n K => A.rank)
    (fun A _ => hmap A) factor
  refine Eq.trans ?_ h
  apply Finset.prod_congr rfl
  intro r _
  rw [Finset.prod_const]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end Matrix
