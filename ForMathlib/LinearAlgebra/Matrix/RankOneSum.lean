import ForMathlib.LinearAlgebra.Matrix.RankFactorization

/-!
# Minimal ordered sums of rank-one matrices

A rank-one matrix has exactly one vector factorization per choice of a
nonzero scale. Quotienting the full rank factorization count by these
independent choices counts tuples of the matrix summands themselves.
-/

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- The outer product of two nonzero vectors has rank one. -/
theorem rank_vecMulVec_of_ne_zero {u : m → K} {v : n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (vecMulVec u v).rank = 1 := by
  refine le_antisymm (rank_vecMulVec_le u v) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  rw [Nat.succ_le_iff, ← Matrix.finrank_span_range_col, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨(vecMulVec u v).col j, Submodule.subset_span (Set.mem_range_self j)⟩, ?_⟩
  intro h
  have hz := congrFun (congrArg Subtype.val h) i
  exact mul_ne_zero hi hj hz

/-- The number of ways to write a rank-one matrix as the outer product of
two nonzero vectors is the number of nonzero scalars. -/
theorem natCard_vecMulVec_eq [Fintype K] (B : Matrix m n K) (hB : B.rank = 1) :
    Nat.card {x : {u : m → K // u ≠ 0} × {v : n → K // v ≠ 0} //
      vecMulVec x.1.val x.2.val = B} = Fintype.card K - 1 := by
  let e := Equiv.funUnique (Fin 1) ({u : m → K // u ≠ 0} × {v : n → K // v ≠ 0})
  have h := natCard_rankOneVectorFactorizations B 1 hB
  rw [Fin.prod_univ_one] at h
  refine (Nat.card_congr (e.subtypeEquiv
    (p := fun x => ∑ i, vecMulVec (x i).1.val (x i).2.val = B)
    (fun x => ?_)).symm).trans ?_
  · simp only [Fin.sum_univ_one]
    rfl
  · simpa using h

/-- Group the vector factorizations by their list of outer-product matrices.
Each list fiber consists of independent choices of a vector factorization
for each summand. -/
def rankOneVectorFactorizationsEquivSigma (A : Matrix m n K) (r : ℕ) :
    {v : Fin r → {u : m → K // u ≠ 0} × {w : n → K // w ≠ 0} //
      ∑ i, vecMulVec (v i).1.val (v i).2.val = A} ≃
      (Σ B : {B : Fin r → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A},
        (i : Fin r) → {x : {u : m → K // u ≠ 0} × {w : n → K // w ≠ 0} //
          vecMulVec x.1.val x.2.val = (B.val i).val}) where
  toFun v := ⟨⟨fun i => ⟨vecMulVec (v.val i).1.val (v.val i).2.val,
      rank_vecMulVec_of_ne_zero (v.val i).1.property (v.val i).2.property⟩, v.property⟩,
    fun i => ⟨v.val i, rfl⟩⟩
  invFun p := ⟨fun i => (p.2 i).val, by
    calc
      _ = ∑ i, (p.1.val i).val := Finset.sum_congr rfl (fun i _ => (p.2 i).property)
      _ = A := p.1.property⟩
  left_inv _ := rfl
  right_inv p := by
    apply Sigma.ext
    · apply Subtype.ext
      funext i
      exact Subtype.ext (p.2 i).property
    · have fiber_heq {a b : Matrix m n K} (h : a = b)
          (x : {x : {u : m → K // u ≠ 0} × {w : n → K // w ≠ 0} //
            vecMulVec x.1.val x.2.val = a})
          (y : {x : {u : m → K // u ≠ 0} × {w : n → K // w ≠ 0} //
            vecMulVec x.1.val x.2.val = b}) (hxy : x.val = y.val) : HEq x y := by
        subst b
        exact heq_of_eq (Subtype.ext hxy)
      apply Function.hfunext rfl
      intro i j h
      cases h
      exact fiber_heq (p.2 i).property _ _ rfl

/-- A rank-r matrix has exactly this many ordered decompositions into r
rank-one matrices. The order of the summands is retained. -/
theorem natCard_rankOneSums [Fintype K]
    (A : Matrix m n K) (r : ℕ) (hr : A.rank = r) :
    Nat.card {B : Fin r → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A} =
      (∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val)) /
        (Fintype.card K - 1) ^ r := by
  classical
  let D := {B : Fin r → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A}
  let _ := Fintype.ofFinite D
  have hf (B : D) (i : Fin r) :
      Nat.card {x : {u : m → K // u ≠ 0} × {w : n → K // w ≠ 0} //
        vecMulVec x.1.val x.2.val = (B.val i).val} = Fintype.card K - 1 :=
    natCard_vecMulVec_eq _ (B.val i).property
  have h := natCard_rankOneVectorFactorizations A r hr
  rw [Nat.card_congr (rankOneVectorFactorizationsEquivSigma A r), Nat.card_sigma] at h
  simp only [Nat.card_pi, hf,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Nat.nsmul_eq_mul] at h
  have hp : 0 < (Fintype.card K - 1) ^ r :=
    pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) _
  rw [← Nat.card_eq_fintype_card (α := D)] at h
  exact (Nat.div_eq_of_eq_mul_left hp h.symm).symm

/-- A rank-two matrix over a field of size q has q(q+1) ordered
decompositions into two rank-one matrices. -/
theorem natCard_rankOneSums_rank_two [Fintype K]
    (A : Matrix m n K) (hA : A.rank = 2) :
    Nat.card {B : Fin 2 → {M : Matrix m n K // M.rank = 1} // ∑ i, (B i).val = A} =
      Fintype.card K * (Fintype.card K + 1) := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hs : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
  have hl : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    apply Nat.sub_eq_of_eq_add
    calc
      q ^ 2 = (q - 1 + 1) ^ 2 := congrArg (fun t : ℕ => t ^ 2) hs.symm
      _ = (q - 1) * ((q - 1 + 1) + 1) + 1 := by ring
      _ = (q - 1) * (q + 1) + 1 := by rw [hs]
  have hr : q ^ 2 - q = (q - 1) * q := by rw [Nat.sub_mul, one_mul, pow_two]
  rw [natCard_rankOneSums A 2 hA, Fin.prod_univ_two]
  change (q ^ 2 - 1) * (q ^ 2 - q ^ 1) / (q - 1) ^ 2 = q * (q + 1)
  rw [pow_one, hl, hr]
  apply Nat.div_eq_of_eq_mul_left (pow_pos (Nat.sub_pos_of_lt hq) _)
  ring

end Matrix
