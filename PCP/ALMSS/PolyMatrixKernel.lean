import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Wide polynomial-matrix kernel

A wide matrix `M : Matrix (Fin s) (Fin (s+1)) R` (one more column than rows) has a
canonical kernel vector, the signed maximal minors (`cofactorKernel`), by the two-equal-rows
Laplace identity. Over `Polynomial F` the kernel entries have a degree bound, and
`exists_degree_bounded_kernel` gives a nonzero kernel vector with that degree bound for every
wide matrix, whatever its rank.

This is the linear algebra behind the bivariate stitching step of the low-degree test of
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS)
(module `PCP.ALMSS.BivariateStitch`): with `N = 5r+1` selected columns, the symbolic
Berlekamp–Welch system for the certificate `(C, E)` has `5r+2` unknowns and `5r+1` equations,
and `exists_col_bw_cert` produces a degree-bounded solution with `E ≠ 0`.
-/

namespace PCP.ALMSS
section

open Matrix

section CofactorKernel

variable {R : Type*} [CommRing R] {s : ℕ}

/-- The signed maximal-minor (cofactor) vector of a wide matrix:
`u j = (-1)^j · det (M with column j deleted)`. -/
def cofactorKernel (M : Matrix (Fin s) (Fin (s + 1)) R) : Fin (s + 1) → R :=
  fun j => (-1) ^ (j : ℕ) * (M.submatrix id j.succAbove).det

/-- **The cofactor vector is a kernel vector.**  `M · cofactorKernel M = 0`, via the
Laplace expansion of the determinant of `M` with row `i` prepended (which vanishes
because that row then appears twice). -/
theorem mulVec_cofactorKernel (M : Matrix (Fin s) (Fin (s + 1)) R) :
    M.mulVec (cofactorKernel M) = 0 := by
  funext i
  let A : Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
    fun k => Fin.cons (α := fun _ => Fin (s + 1) → R) (M i) M k
  have hsub : ∀ j : Fin (s + 1),
      Matrix.submatrix A Fin.succ j.succAbove
        = M.submatrix id j.succAbove := by
    intro j
    ext k l
    change
      Fin.cons (α := fun _ => Fin (s + 1) → R) (M i) M k.succ (j.succAbove l) =
        M k (j.succAbove l)
    exact congrFun
      (Fin.cons_succ (α := fun _ => Fin (s + 1) → R) (M i) M k)
      (j.succAbove l)
  have hrow : A 0 = A i.succ := by
    exact
      (Fin.cons_zero (α := fun _ => Fin (s + 1) → R) (M i) M).trans
        (Fin.cons_succ (α := fun _ => Fin (s + 1) → R) (M i) M i).symm
  have hrowZero : A 0 = M i :=
    Fin.cons_zero (α := fun _ => Fin (s + 1) → R) (M i) M
  have hdet0 : Matrix.det A = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm hrow
  have key : Matrix.det A
      = ∑ j, M i j * cofactorKernel M j := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsub j]
    rw [hrowZero]
    simp only [cofactorKernel]
    ring
  rw [Pi.zero_apply]
  show ∑ j, M i j * cofactorKernel M j = 0
  rw [← key, hdet0]

theorem cofactorKernel_ne_zero_of_minor_ne_zero (M : Matrix (Fin s) (Fin (s + 1)) R)
    {j : Fin (s + 1)} (hj : (M.submatrix id j.succAbove).det ≠ 0) :
    cofactorKernel M ≠ 0 := by
  intro hzero
  have hj0 : cofactorKernel M j = 0 := congrFun hzero j
  rw [cofactorKernel] at hj0
  have hunit : IsUnit ((-1 : R) ^ (j : ℕ)) := (isUnit_one.neg).pow (j : ℕ)
  exact hj (hunit.mul_right_eq_zero.mp hj0)

/-- **A wide matrix over an integral domain has a nonzero kernel vector** (one more
column than rows).  Proved by appending a zero row to make a square singular matrix
and applying `Matrix.exists_mulVec_eq_zero_iff`. -/
theorem exists_nonzero_mulVec_eq_zero {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}
    (M : Matrix (Fin s) (Fin (s + 1)) R) :
    ∃ v : Fin (s + 1) → R, v ≠ 0 ∧ M.mulVec v = 0 := by
  classical
  set M' : Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
    Matrix.of (Fin.snoc (α := fun _ => Fin (s + 1) → R) M 0) with hM'
  have hlast : M' (Fin.last s) = 0 := by
    calc
      M' (Fin.last s) =
          Fin.snoc (α := fun _ => Fin (s + 1) → R) M 0 (Fin.last s) :=
        congrFun hM' (Fin.last s)
      _ = 0 := Fin.snoc_last (α := fun _ => Fin (s + 1) → R) 0 M
  have hdet : M'.det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last s) (fun j => ?_)
    exact congrFun hlast j
  obtain ⟨v, hv0, hvM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, ?_⟩
  funext i
  have hrow : (M' : Matrix (Fin (s + 1)) (Fin (s + 1)) R) i.castSucc = M i := by
    calc
      M' i.castSucc =
          Fin.snoc (α := fun _ => Fin (s + 1) → R) M 0 i.castSucc :=
        congrFun hM' i.castSucc
      _ = M i := Fin.snoc_castSucc (α := fun _ => Fin (s + 1) → R) 0 M i
  have h := congrFun hvM i.castSucc
  simp only [Pi.zero_apply] at h ⊢
  rw [← h]
  show (M i) ⬝ᵥ v = (M' i.castSucc) ⬝ᵥ v
  rw [hrow]

/-- A polynomial over an integral domain vanishing at more distinct points than its
degree is zero.  Used to derive `E ≠ 0` in the Berlekamp--Welch certificate (a
nonzero `C` of `Y`-degree `≤ 3r` cannot vanish at `5r+1 > 3r` columns). -/
theorem eq_zero_of_eval_eq_zero_of_card_gt {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial R) (s : Finset R) (hs : p.natDegree < s.card)
    (heval : ∀ a ∈ s, p.eval a = 0) : p = 0 := by
  classical
  by_contra hp
  have hsub : s ⊆ p.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact heval a ha
  have h1 : s.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : (p.roots.toFinset.card : ℕ) ≤ Multiset.card p.roots := p.roots.toFinset_card_le
  have h3 : Multiset.card p.roots ≤ p.natDegree := p.card_roots'
  omega

end CofactorKernel

section Degree

variable {F : Type*} [Field F] {n : ℕ}

/-- The determinant of a matrix with entries of degree `≤ D` has degree `≤ n·D`. -/
theorem det_natDegree_le (M : Matrix (Fin n) (Fin n) (Polynomial F)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ n * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun i _ => h (σ i) i)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- The cofactor kernel entries have degree `≤ s·D` when the matrix entries have
degree `≤ D`. -/
theorem cofactorKernel_natDegree_le {s : ℕ}
    (M : Matrix (Fin s) (Fin (s + 1)) (Polynomial F)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) (j : Fin (s + 1)) :
    (cofactorKernel M j).natDegree ≤ s * D := by
  rw [cofactorKernel]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have hpow : ((-1 : Polynomial F) ^ (j : ℕ)).natDegree = 0 := by
    rw [Polynomial.natDegree_pow]; simp
  rw [hpow, zero_add]
  exact det_natDegree_le _ D (fun k l => h k (j.succAbove l))

end Degree

section BWCertificate

variable {F : Type*} [Field F]

/-- **Symbolic Berlekamp--Welch certificate (existence).**  For `5r+1` selected
columns `a` and column polynomials `S`, there is a nonzero coefficient vector `u`
over `F[X]` (packing the `3r+1` coefficients of `C` and the `2r+1` coefficients of
`E`) annihilating the symbolic BW system
`∑_{j≤3r} a_i^j·u_j  =  S_i·∑_{k≤2r} a_i^k·u_{3r+1+k}`. -/
theorem exists_bw_certificate (r : ℕ) (a : Fin (5 * r + 1) → F)
    (S : Fin (5 * r + 1) → Polynomial F) :
    ∃ u : Fin (5 * r + 1 + 1) → Polynomial F, u ≠ 0 ∧
      ∀ i : Fin (5 * r + 1),
        ∑ j : Fin (5 * r + 1 + 1),
          (if (j : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (j : ℕ))
            else -Polynomial.C ((a i) ^ ((j : ℕ) - (3 * r + 1))) * S i) * u j = 0 := by
  obtain ⟨u, hu0, huM⟩ := exists_nonzero_mulVec_eq_zero
    (M := fun (i : Fin (5 * r + 1)) (j : Fin (5 * r + 1 + 1)) =>
      if (j : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (j : ℕ))
      else -Polynomial.C ((a i) ^ ((j : ℕ) - (3 * r + 1))) * S i)
  refine ⟨u, hu0, fun i => ?_⟩
  have h := congrFun huM i
  simp only [Pi.zero_apply] at h
  exact h

end BWCertificate

section DegreeBoundedKernel

variable {F : Type*} [Field F]

/-- **Degree-bounded wide kernel.**  A wide matrix `M : Fin s × Fin (s+1)` over
`F[X]` with entries of degree `≤ D` has a nonzero kernel vector whose entries have
degree `≤ s·D`, whatever the rank of `M`.

When the cofactor vector is nonzero it is such a vector. Otherwise the proof inducts on `s`:
delete the last column to get a square singular `M₀`, take a left null vector `u` of `M₀`
(`exists_vecMul_eq_zero_iff`), drop a row `i₀` in the support of `u`, recurse on the smaller
wide matrix, and lift the kernel back. The dropped row's equation then vanishes because `u`
annihilates the columns the lifted vector is supported on, and `u i₀ ≠ 0` can be cancelled in
the domain. -/
theorem exists_degree_bounded_kernel (D : ℕ) :
    ∀ {s : ℕ} (M : Matrix (Fin s) (Fin (s + 1)) (Polynomial F)),
      (∀ i j, (M i j).natDegree ≤ D) →
      ∃ v : Fin (s + 1) → Polynomial F, v ≠ 0 ∧ M.mulVec v = 0 ∧
        ∀ j, (v j).natDegree ≤ s * D := by
  intro s
  induction s with
  | zero =>
    intro M _
    refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · funext i; exact i.elim0
    · intro j; simp
  | succ t IH =>
    intro M hM
    by_cases hcof : cofactorKernel M = 0
    · -- The cofactor vector vanishes; in particular `det M₀ = 0`.
      set M₀ : Matrix (Fin (t + 1)) (Fin (t + 1)) (Polynomial F) :=
        M.submatrix id Fin.castSucc with hM₀
      have hlast := congrFun hcof (Fin.last (t + 1))
      rw [cofactorKernel, Fin.succAbove_last] at hlast
      have hunit : IsUnit ((-1 : Polynomial F) ^ ((Fin.last (t + 1) : Fin (t + 2)) : ℕ)) :=
        (isUnit_one.neg).pow _
      have hdet0 : M₀.det = 0 := hunit.mul_right_eq_zero.mp hlast
      obtain ⟨u, hu0, huM₀⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
      rw [Pi.zero_apply] at hi₀
      set M'' : Matrix (Fin t) (Fin (t + 1)) (Polynomial F) :=
        M.submatrix i₀.succAbove Fin.castSucc with hM''
      obtain ⟨w, hw0, hwM'', hwdeg⟩ := IH M'' (fun i j => hM _ _)
      set v : Fin (t + 2) → Polynomial F := Fin.snoc w 0 with hv
      -- Each row of `M.mulVec v` only sees the first `t+1` columns (last entry of `v` is 0).
      have hmulrow : ∀ i', (M.mulVec v) i'
          = ∑ j : Fin (t + 1), M i' (Fin.castSucc j) * w j := by
        intro i'
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hv, Fin.snoc_last,
          mul_zero, add_zero]
        exact Finset.sum_congr rfl (fun j _ => by rw [Fin.snoc_castSucc])
      -- Rows other than `i₀` vanish by the inductive kernel.
      have hother : ∀ i', i' ≠ i₀ → (M.mulVec v) i' = 0 := by
        intro i' hi'
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi'
        rw [← hk, hmulrow]
        have : ∑ j : Fin (t + 1), M (i₀.succAbove k) (Fin.castSucc j) * w j
            = (M''.mulVec w) k := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl (fun j _ => by rw [hM'', Matrix.submatrix_apply])
        rw [this, hwM'', Pi.zero_apply]
      refine ⟨v, ?_, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
        rw [Pi.zero_apply] at hj
        intro hvz
        apply hj
        have hcong := congrFun hvz (Fin.castSucc j)
        rwa [hv, Fin.snoc_castSucc, Pi.zero_apply] at hcong
      · have hi0zero : (M.mulVec v) i₀ = 0 := by
          -- Domain cancellation: `u` kills the first `t+1` columns.
          have hsum : ∑ i', u i' * (M.mulVec v) i' = 0 := by
            simp_rw [hmulrow, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero (fun j _ => ?_)
            have huj : ∑ i', u i' * M i' (Fin.castSucc j) = 0 := by
              have hc := congrFun huM₀ j
              rw [Matrix.vecMul, dotProduct, Pi.zero_apply] at hc
              simpa [hM₀, Matrix.submatrix_apply] using hc
            calc ∑ i', u i' * (M i' (Fin.castSucc j) * w j)
                = (∑ i', u i' * M i' (Fin.castSucc j)) * w j := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i' _ => by ring)
              _ = 0 := by rw [huj, zero_mul]
          have hiso : ∑ i', u i' * (M.mulVec v) i' = u i₀ * (M.mulVec v) i₀ := by
            rw [Finset.sum_eq_single i₀ (fun b _ hb => by rw [hother b hb, mul_zero])
              (fun h => absurd (Finset.mem_univ i₀) h)]
          rw [hiso] at hsum
          exact (mul_eq_zero.mp hsum).resolve_left hi₀
        funext i
        by_cases hi : i = i₀
        · rw [hi, Pi.zero_apply]; exact hi0zero
        · rw [Pi.zero_apply]; exact hother i hi
      · intro j
        rw [hv]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [Fin.snoc_last]; simp
        · rw [Fin.snoc_castSucc]
          exact le_trans (hwdeg k) (Nat.mul_le_mul_right D (Nat.le_succ t))
    · exact ⟨cofactorKernel M, hcof, mulVec_cofactorKernel M, cofactorKernel_natDegree_le M D hM⟩

/-- **Column Berlekamp–Welch certificate.**  For `5r+1` distinct columns `a` and
column polynomials `S` of degree `≤ r`, there is a nonzero coefficient vector `v`
over `F[X]` of degree `≤ (5r+1)·r`, nonzero on some `E`-coefficient (index `≥ 3r+1`),
annihilating the symbolic BW system.  The degree bound comes from
`exists_degree_bounded_kernel`; `E ≠ 0` from root-counting (if every `E`-coefficient
vanished, `C` would vanish at `5r+1 > 3r` columns, forcing the whole vector to zero). -/
theorem exists_col_bw_cert (r : ℕ) (a : Fin (5 * r + 1) → F) (hinj : Function.Injective a)
    (S : Fin (5 * r + 1) → Polynomial F) (hS : ∀ i, (S i).natDegree ≤ r) :
    ∃ v : Fin (5 * r + 1 + 1) → Polynomial F,
      (∀ col, (v col).natDegree ≤ (5 * r + 1) * r) ∧
      (∃ col : Fin (5 * r + 1 + 1), 3 * r + 1 ≤ (col : ℕ) ∧ v col ≠ 0) ∧
      ∀ i : Fin (5 * r + 1),
        ∑ col : Fin (5 * r + 1 + 1),
          (if (col : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (col : ℕ))
            else -Polynomial.C ((a i) ^ ((col : ℕ) - (3 * r + 1))) * S i) * v col = 0 := by
  classical
  set M : Matrix (Fin (5 * r + 1)) (Fin (5 * r + 1 + 1)) (Polynomial F) :=
    fun i col => if (col : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (col : ℕ))
      else -Polynomial.C ((a i) ^ ((col : ℕ) - (3 * r + 1))) * S i with hM
  have hMdeg : ∀ i col, (M i col).natDegree ≤ r := by
    intro i col
    rw [hM]
    by_cases h : (col : ℕ) ≤ 3 * r
    · simp only [h, ite_true, Polynomial.natDegree_C]; exact Nat.zero_le _
    · simp only [h, ite_false]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, zero_add]; exact hS i
  obtain ⟨v, hv0, hvM, hvdeg⟩ := exists_degree_bounded_kernel r M hMdeg
  -- The BW equation (third conclusion), reused below.
  have hbw : ∀ i : Fin (5 * r + 1), ∑ col : Fin (5 * r + 1 + 1), M i col * v col = 0 := by
    intro i
    have h := congrFun hvM i
    rwa [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
  refine ⟨v, hvdeg, ?_, fun i => hbw i⟩
  -- `E ≠ 0`.
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  apply hv0
  set P : Polynomial (Polynomial F) :=
    ∑ col : Fin (5 * r + 1 + 1), Polynomial.monomial (col : ℕ) (v col) with hP
  have hPdeg : P.natDegree ≤ 3 * r := by
    rw [hP]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun col _ => ?_)
    by_cases h : (col : ℕ) ≤ 3 * r
    · exact le_trans (Polynomial.natDegree_monomial_le _) h
    · rw [hcon col (by omega), Polynomial.monomial_zero_right, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hP0 : P = 0 := by
    refine eq_zero_of_eval_eq_zero_of_card_gt P
      (Finset.univ.image (fun i => Polynomial.C (a i))) ?_ ?_
    · rw [Finset.card_image_of_injective _ (fun x y h => hinj (Polynomial.C_injective h)),
        Finset.card_univ, Fintype.card_fin]
      omega
    · intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨i, _, rfl⟩ := hb
      have heq : ∀ col : Fin (5 * r + 1 + 1),
          v col * (Polynomial.C (a i)) ^ (col : ℕ) = M i col * v col := by
        intro col
        by_cases h : (col : ℕ) ≤ 3 * r
        · rw [hM]; simp only [h, ite_true, ← Polynomial.C_pow]; ring
        · rw [hcon col (by omega), zero_mul, mul_zero]
      rw [hP, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_monomial]
      rw [Finset.sum_congr rfl (fun col _ => heq col), hbw i]
  -- `P = 0` forces every coefficient — hence every `c`-block entry — to vanish.
  funext col
  rw [Pi.zero_apply]
  by_cases h : (col : ℕ) ≤ 3 * r
  · have hcoeff : P.coeff (col : ℕ) = v col := by
      rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single col]
      · exact Polynomial.coeff_monomial_same _ _
      · intro b _ hb
        rw [Polynomial.coeff_monomial_apply, ite_eq_right (fun hbc => hb (Fin.val_injective hbc.symm))]
      · intro hcontra; exact absurd (Finset.mem_univ col) hcontra
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  · exact hcon col (by omega)

end DegreeBoundedKernel

end
end PCP.ALMSS
